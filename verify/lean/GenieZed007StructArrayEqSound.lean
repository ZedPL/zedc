/-
  Wave 66 — ZED-007: Derived Structural Equality on Arrays of Finite-Eq Structs
  (`verify/lean/GenieZed007StructArrayEqSound.lean`).
  Standalone zero-trust Lean 4.36.0 proof (pure `Init`, zero Mathlib, zero
  `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`):
  models typed struct schemas (`FieldTy`, `StructSchema`), runtime values (`FieldVal`,
  `StructVal`), schema conformance, derived structural equality (`structEq`, `arrayStructEq`),
  and compiled index-loop equality (`arrayStructEqLoop`); proves reflexivity, symmetry,
  transitivity, reflection (`= true ↔ =`), constructive `DecidableEq`, and `Equivalence`
  on arrays of finite-Eq structs, plus executable counterexamples (`CE1`–`CE7`) and
  `#guard_msgs in #print axioms` audits.
-/
namespace Zed007Eq

/-! ## 1. Finite-Eq Field Types, Struct Schemas & Runtime Values (ZED-007) -/
inductive FieldTy where
  | tyInt | tyBool | tyAtom | tyTag (bound : Nat) | tyF64 | tyOpaque
  deriving DecidableEq, Repr

/-- Compile-time `FiniteEq` trait gate: `tyF64` (`NaN != NaN`) and `tyOpaque` are excluded. -/
def FieldTy.hasFiniteEq : FieldTy → Bool
  | .tyInt | .tyBool | .tyAtom | .tyTag _ => true
  | .tyF64 | .tyOpaque                    => false

structure FieldDecl where
  fieldId : Nat
  ty      : FieldTy
  deriving DecidableEq, Repr

structure StructSchema where
  typeId : Nat
  fields : List FieldDecl
  deriving DecidableEq, Repr

def StructSchema.isFiniteEq (sch : StructSchema) : Bool :=
  sch.fields.all fun d => d.ty.hasFiniteEq

inductive F64Val where
  | finite (bits : Int) | nan
  deriving DecidableEq, Repr

/-- IEEE-754 `==` on `F64Val`: `NaN == NaN` evaluates to `false`. -/
def F64Val.ieeeEq : F64Val → F64Val → Bool
  | .finite a, .finite b => a == b
  | .nan, _ | _, .nan    => false

inductive FieldVal where
  | vInt (n : Int) | vBool (b : Bool) | vAtom (id : Nat)
  | vTag (bound : Nat) (tag : Nat) | vF64 (f : F64Val) | vOpaque (handle : Nat)
  deriving DecidableEq, Repr

def FieldVal.isFiniteEqVal : FieldVal → Bool
  | .vInt _ | .vBool _ | .vAtom _ | .vTag _ _ => true
  | .vF64 _ | .vOpaque _                      => false

def FieldVal.hasType : FieldVal → FieldTy → Bool
  | .vInt _, .tyInt       => true
  | .vBool _, .tyBool     => true
  | .vAtom _, .tyAtom     => true
  | .vTag b t, .tyTag b'  => (b == b') && decide (t < b)
  | .vF64 _, .tyF64       => true
  | .vOpaque _, .tyOpaque => true
  | _, _                  => false

structure StructVal where
  typeId : Nat
  fields : List (Nat × FieldVal)
  deriving DecidableEq, Repr

def StructVal.isFiniteEq (s : StructVal) : Bool :=
  s.fields.all fun kv => kv.2.isFiniteEqVal

def fieldsConform : List FieldDecl → List (Nat × FieldVal) → Bool
  | [], []                    => true
  | d :: ds, (fid, fv) :: fvs => (d.fieldId == fid) && fv.hasType d.ty && fieldsConform ds fvs
  | _, _                      => false

def StructVal.conforms (sch : StructSchema) (s : StructVal) : Bool :=
  (s.typeId == sch.typeId) && fieldsConform sch.fields s.fields

/-! ## 2. Derived Structural Equality & Compiled Index-Loop Evaluator -/
def fieldEq : FieldVal → FieldVal → Bool
  | .vInt a, .vInt b         => a == b
  | .vBool a, .vBool b       => a == b
  | .vAtom a, .vAtom b       => a == b
  | .vTag b1 t1, .vTag b2 t2 => (b1 == b2) && (t1 == t2)
  | .vF64 a, .vF64 b         => a.ieeeEq b
  | .vOpaque _, .vOpaque _   => false
  | _, _                     => false

def fieldsEq : List (Nat × FieldVal) → List (Nat × FieldVal) → Bool
  | [], []                         => true
  | (k1, v1) :: r1, (k2, v2) :: r2 => (k1 == k2) && fieldEq v1 v2 && fieldsEq r1 r2
  | _, _                           => false

def structEq (s1 s2 : StructVal) : Bool :=
  (s1.typeId == s2.typeId) && fieldsEq s1.fields s2.fields

def listStructEq : List StructVal → List StructVal → Bool
  | [], []           => true
  | x :: xs, y :: ys => structEq x y && listStructEq xs ys
  | _, _             => false

def arrayStructEq (a b : Array StructVal) : Bool :=
  (a.size == b.size) && listStructEq a.toList b.toList

/-- Structurally recursive compiled ZED-007 index loop over `rem` remaining elements. -/
def arrayStructEqLoopAux (a b : Array StructVal) (idx : Nat) : Nat → Bool
  | 0       => true
  | rem + 1 =>
      if h : idx < a.size ∧ idx < b.size then
        structEq (a[idx]'h.1) (b[idx]'h.2) && arrayStructEqLoopAux a b (idx + 1) rem
      else
        false

/-- Top-level compiled ZED-007 array equality: O(1) length guard + linear index loop. -/
def arrayStructEqLoop (a b : Array StructVal) : Bool :=
  if a.size == b.size then arrayStructEqLoopAux a b 0 a.size else false

/-! ## 3. Schema Conformance Lifting & Field/Struct Equivalence Laws -/
private theorem beq_symm {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]

theorem fieldVal_finiteEq_of_hasType {v : FieldVal} {t : FieldTy}
    (ht : v.hasType t = true) (hf : t.hasFiniteEq = true) : v.isFiniteEqVal = true := by
  cases v <;> cases t <;> simp_all [FieldVal.hasType, FieldTy.hasFiniteEq, FieldVal.isFiniteEqVal]

theorem fieldsConform_implies_all_finiteEq :
    ∀ {ds : List FieldDecl} {fvs : List (Nat × FieldVal)},
      ds.all (fun d => d.ty.hasFiniteEq) = true → fieldsConform ds fvs = true →
      fvs.all (fun kv => kv.2.isFiniteEqVal) = true
  | [], [], _, _ => rfl
  | [], _ :: _, _, hc | _ :: _, [], _, hc => by simp [fieldsConform] at hc
  | d :: ds, (_, fv) :: fvs, hfe, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hfe ⊢
    simp only [fieldsConform, Bool.and_eq_true] at hc
    exact ⟨fieldVal_finiteEq_of_hasType hc.1.2 hfe.1, fieldsConform_implies_all_finiteEq hfe.2 hc.2⟩

theorem structVal_finiteEq_of_conforms {sch : StructSchema} {s : StructVal}
    (hsch : sch.isFiniteEq = true) (hconf : s.conforms sch = true) : s.isFiniteEq = true := by
  simp only [StructVal.conforms, Bool.and_eq_true] at hconf
  exact fieldsConform_implies_all_finiteEq hsch hconf.2

theorem fieldEq_refl {v : FieldVal} (hf : v.isFiniteEqVal = true) : fieldEq v v = true := by
  cases v <;> simp_all [FieldVal.isFiniteEqVal, fieldEq]

theorem fieldEq_symm (v1 v2 : FieldVal) : fieldEq v1 v2 = fieldEq v2 v1 := by
  cases v1 <;> cases v2 <;> simp only [fieldEq]
  · exact beq_symm _ _
  · exact beq_symm _ _
  · exact beq_symm _ _
  · rename_i b1 t1 b2 t2; rw [beq_symm b1 b2, beq_symm t1 t2]
  · rename_i f1 f2; cases f1 <;> cases f2 <;> simp only [F64Val.ieeeEq]; exact beq_symm _ _

theorem fieldEq_trans {v1 v2 v3 : FieldVal}
    (h12 : fieldEq v1 v2 = true) (h23 : fieldEq v2 v3 = true) : fieldEq v1 v3 = true := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all [fieldEq]
  rename_i f1 f2 f3; cases f1 <;> cases f2 <;> cases f3 <;> simp_all [F64Val.ieeeEq]

theorem fieldEq_iff_eq {v1 v2 : FieldVal} (hf : v1.isFiniteEqVal = true) :
    fieldEq v1 v2 = true ↔ v1 = v2 := by
  cases v1 <;> cases v2 <;> simp_all [FieldVal.isFiniteEqVal, fieldEq]

theorem fieldsEq_refl : ∀ {fvs : List (Nat × FieldVal)},
    fvs.all (fun kv => kv.2.isFiniteEqVal) = true → fieldsEq fvs fvs = true
  | [], _ => rfl
  | (_, v) :: rest, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp [fieldsEq, fieldEq_refl hf.1, fieldsEq_refl hf.2]

theorem fieldsEq_symm : ∀ (f1 f2 : List (Nat × FieldVal)), fieldsEq f1 f2 = fieldsEq f2 f1
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | (k1, v1) :: r1, (k2, v2) :: r2 => by
    simp only [fieldsEq, beq_symm k1 k2, fieldEq_symm v1 v2, fieldsEq_symm r1 r2]

theorem fieldsEq_trans : ∀ {f1 f2 f3 : List (Nat × FieldVal)},
    fieldsEq f1 f2 = true → fieldsEq f2 f3 = true → fieldsEq f1 f3 = true
  | [], [], [], _, _ => rfl
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, h12, h23 => by
    simp only [fieldsEq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
    exact ⟨⟨h12.1.1.trans h23.1.1, fieldEq_trans h12.1.2 h23.1.2⟩, fieldsEq_trans h12.2 h23.2⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => by simp [fieldsEq] at h12
  | _ :: _, _ :: _, [], _, h23 => by simp [fieldsEq] at h23

theorem fieldsEq_iff_eq : ∀ {f1 f2 : List (Nat × FieldVal)},
    f1.all (fun kv => kv.2.isFiniteEqVal) = true → (fieldsEq f1 f2 = true ↔ f1 = f2)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [fieldsEq]
  | (k1, v1) :: r1, (k2, v2) :: r2, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [fieldsEq, Bool.and_eq_true, beq_iff_eq, fieldEq_iff_eq hf.1,
      fieldsEq_iff_eq hf.2, List.cons.injEq, Prod.mk.injEq]

theorem structEq_refl {s : StructVal} (hf : s.isFiniteEq = true) : structEq s s = true := by
  simp [structEq, fieldsEq_refl hf]

theorem structEq_symm (s1 s2 : StructVal) : structEq s1 s2 = structEq s2 s1 := by
  simp only [structEq, beq_symm s1.typeId s2.typeId, fieldsEq_symm]

theorem structEq_trans {s1 s2 s3 : StructVal}
    (h12 : structEq s1 s2 = true) (h23 : structEq s2 s3 = true) : structEq s1 s3 = true := by
  simp only [structEq, Bool.and_eq_true, beq_iff_eq] at h12 h23 ⊢
  exact ⟨h12.1.trans h23.1, fieldsEq_trans h12.2 h23.2⟩

theorem structEq_iff_eq {s1 s2 : StructVal} (hf : s1.isFiniteEq = true) :
    structEq s1 s2 = true ↔ s1 = s2 := by
  cases s1; cases s2
  simp only [structEq, Bool.and_eq_true, beq_iff_eq, fieldsEq_iff_eq hf, StructVal.mk.injEq]

/-! ## 4. Array-Level Equivalence, Loop Soundness & Constructive `DecidableEq` -/
theorem listStructEq_refl : ∀ {xs : List StructVal},
    (∀ s ∈ xs, s.isFiniteEq = true) → listStructEq xs xs = true
  | [], _ => rfl
  | x :: xs, hf => by
    simp only [listStructEq, Bool.and_eq_true]
    exact ⟨structEq_refl (hf x (List.mem_cons_self ..)),
      listStructEq_refl (fun s hs => hf s (List.mem_cons_of_mem x hs))⟩

theorem listStructEq_symm : ∀ (xs ys : List StructVal), listStructEq xs ys = listStructEq ys xs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [listStructEq, structEq_symm x y, listStructEq_symm xs ys]

theorem listStructEq_trans : ∀ {xs ys zs : List StructVal},
    listStructEq xs ys = true → listStructEq ys zs = true → listStructEq xs zs = true
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h12, h23 => by
    simp only [listStructEq, Bool.and_eq_true] at h12 h23 ⊢
    exact ⟨structEq_trans h12.1 h23.1, listStructEq_trans h12.2 h23.2⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => by simp [listStructEq] at h12
  | _ :: _, _ :: _, [], _, h23 => by simp [listStructEq] at h23

theorem listStructEq_iff_eq : ∀ {xs ys : List StructVal},
    (∀ s ∈ xs, s.isFiniteEq = true) → (listStructEq xs ys = true ↔ xs = ys)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [listStructEq]
  | x :: xs, y :: ys, hf => by
    have hx := hf x (List.mem_cons_self ..)
    have hxs := fun s hs => hf s (List.mem_cons_of_mem x hs)
    simp only [listStructEq, Bool.and_eq_true, structEq_iff_eq hx,
      listStructEq_iff_eq hxs, List.cons.injEq]

private theorem arrayStructEqLoopAux_eq_drop (a b : Array StructVal) (hlen : a.size = b.size) :
    ∀ rem idx : Nat, idx + rem = a.size →
      arrayStructEqLoopAux a b idx rem = listStructEq (a.toList.drop idx) (b.toList.drop idx) := by
  intro rem; induction rem with
  | zero =>
    intro idx hsum
    have hge1 : a.toList.length ≤ idx := by simp only [Array.length_toList]; omega
    have hge2 : b.toList.length ≤ idx := by simp only [Array.length_toList]; omega
    simp [arrayStructEqLoopAux, List.drop_eq_nil_of_le hge1, List.drop_eq_nil_of_le hge2,
      listStructEq]
  | succ r ih =>
    intro idx hsum
    have h1 : idx < a.size := by omega
    have h2 : idx < b.size := by omega
    have hl1 : idx < a.toList.length := by simpa using h1
    have hl2 : idx < b.toList.length := by simpa using h2
    simp only [arrayStructEqLoopAux, h1, h2, and_self, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hl1, List.drop_eq_getElem_cons hl2]
    simp only [listStructEq]; rw [ih (idx + 1) (by omega)]; rfl

/-- Compiled index-loop equality `arrayStructEqLoop` agrees bit-for-bit with `arrayStructEq`. -/
theorem arrayStructEqLoop_eq_arrayStructEq (a b : Array StructVal) :
    arrayStructEqLoop a b = arrayStructEq a b := by
  unfold arrayStructEqLoop arrayStructEq
  by_cases h : a.size = b.size
  · simp only [h, beq_self_eq_true, ↓reduceIte, Bool.true_and]
    simpa [h] using arrayStructEqLoopAux_eq_drop a b h a.size 0 (Nat.zero_add _)
  · simp [beq_false_of_ne h]

theorem arrayStructEq_refl {a : Array StructVal} (hf : ∀ s ∈ a.toList, s.isFiniteEq = true) :
    arrayStructEq a a = true := by simp [arrayStructEq, listStructEq_refl hf]

theorem arrayStructEq_symm (a b : Array StructVal) : arrayStructEq a b = arrayStructEq b a := by
  simp only [arrayStructEq, beq_symm a.size b.size, listStructEq_symm]

theorem arrayStructEq_trans {a b c : Array StructVal}
    (hab : arrayStructEq a b = true) (hbc : arrayStructEq b c = true) :
    arrayStructEq a c = true := by
  simp only [arrayStructEq, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, listStructEq_trans hab.2 hbc.2⟩

theorem arrayStructEq_iff_eq {a b : Array StructVal}
    (hf : ∀ s ∈ a.toList, s.isFiniteEq = true) : arrayStructEq a b = true ↔ a = b := by
  constructor
  · intro h; simp only [arrayStructEq, Bool.and_eq_true] at h
    exact Array.ext' ((listStructEq_iff_eq hf).mp h.2)
  · rintro rfl; exact arrayStructEq_refl hf

abbrev FiniteEqStructArray (sch : StructSchema) :=
  { a : Array StructVal // ∀ s ∈ a.toList, s.conforms sch = true }

def finiteEqRel (sch : StructSchema) (a b : FiniteEqStructArray sch) : Prop :=
  arrayStructEqLoop a.1 b.1 = true

/-- Master Theorem (ZED-007): For any `FiniteEq` schema `sch`, `arrayStructEqLoop` is
    reflexive, symmetric, transitive, an `Equivalence`, and reflects `a = b`. -/
theorem zed007_struct_array_eq_sound (sch : StructSchema) (hsch : sch.isFiniteEq = true) :
    (∀ a : FiniteEqStructArray sch, arrayStructEqLoop a.1 a.1 = true) ∧
    (∀ a b : FiniteEqStructArray sch, arrayStructEqLoop a.1 b.1 = arrayStructEqLoop b.1 a.1) ∧
    (∀ a b c : FiniteEqStructArray sch,
      arrayStructEqLoop a.1 b.1 = true → arrayStructEqLoop b.1 c.1 = true →
      arrayStructEqLoop a.1 c.1 = true) ∧
    (∀ a b : FiniteEqStructArray sch, arrayStructEqLoop a.1 b.1 = true ↔ a = b) ∧
    Equivalence (finiteEqRel sch) := by
  have hfin : ∀ a : FiniteEqStructArray sch, ∀ s ∈ a.1.toList, s.isFiniteEq = true :=
    fun a s hs => structVal_finiteEq_of_conforms hsch (a.2 s hs)
  have hrefl : ∀ a : FiniteEqStructArray sch, arrayStructEqLoop a.1 a.1 = true := fun a => by
    rw [arrayStructEqLoop_eq_arrayStructEq]; exact arrayStructEq_refl (hfin a)
  have hsymm : ∀ a b : FiniteEqStructArray sch,
      arrayStructEqLoop a.1 b.1 = arrayStructEqLoop b.1 a.1 := fun a b => by
    rw [arrayStructEqLoop_eq_arrayStructEq, arrayStructEqLoop_eq_arrayStructEq]
    exact arrayStructEq_symm a.1 b.1
  have htrans : ∀ a b c : FiniteEqStructArray sch,
      arrayStructEqLoop a.1 b.1 = true → arrayStructEqLoop b.1 c.1 = true →
      arrayStructEqLoop a.1 c.1 = true := fun a b c h1 h2 => by
    rw [arrayStructEqLoop_eq_arrayStructEq] at h1 h2 ⊢; exact arrayStructEq_trans h1 h2
  have hiff : ∀ a b : FiniteEqStructArray sch, arrayStructEqLoop a.1 b.1 = true ↔ a = b := by
    intro a b; rw [arrayStructEqLoop_eq_arrayStructEq, arrayStructEq_iff_eq (hfin a)]
    exact Subtype.ext_iff.symm
  refine ⟨hrefl, hsymm, htrans, hiff,
    ⟨hrefl, fun h => by dsimp only [finiteEqRel] at h ⊢; rwa [hsymm],
     fun h1 h2 => htrans _ _ _ h1 h2⟩⟩

/-- Constructive `DecidableEq` decision procedure for `FiniteEqStructArray sch`
    directly backed by the compiled ZED-007 loop `arrayStructEqLoop`. -/
def decideFiniteEqStructArray (sch : StructSchema) (hsch : sch.isFiniteEq = true)
    (a b : FiniteEqStructArray sch) : Decidable (a = b) :=
  let hiff := (zed007_struct_array_eq_sound sch hsch).2.2.2.1 a b
  match h : arrayStructEqLoop a.1 b.1 with
  | true  => isTrue (hiff.mp h)
  | false => isFalse fun heq => by
      have ht := hiff.mpr heq; rw [h] at ht; exact Bool.false_ne_true ht

/-- Congruence: `Array.push` preserves derived structural equality on `FiniteEq` arrays. -/
theorem arrayStructEqLoop_push_congr {a1 a2 : Array StructVal} {x1 x2 : StructVal}
    (ha : ∀ s ∈ a1.toList, s.isFiniteEq = true) (hx : x1.isFiniteEq = true)
    (heqA : arrayStructEqLoop a1 a2 = true) (heqX : structEq x1 x2 = true) :
    arrayStructEqLoop (a1.push x1) (a2.push x2) = true := by
  rw [arrayStructEqLoop_eq_arrayStructEq] at heqA ⊢
  have hA : a1 = a2 := (arrayStructEq_iff_eq ha).mp heqA
  have hX : x1 = x2 := (structEq_iff_eq hx).mp heqX
  subst hA; subst hX; apply arrayStructEq_refl
  intro s hs; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs
  rcases hs with h1 | rfl; · exact ha s h1
  · exact hx

/-! ## 5. Executable Counterexample & Refutation Theorems (`CE1`–`CE7`) -/
def prefixOnlyListEq : List StructVal → List StructVal → Bool
  | [], _            => true
  | _ :: _, []       => false
  | x :: xs, y :: ys => structEq x y && prefixOnlyListEq xs ys

def prefixOnlyArrayEq (a b : Array StructVal) : Bool := prefixOnlyListEq a.toList b.toList
def epsIntEq (tol : Int) (a b : Int) : Bool := decide ((a - b).natAbs ≤ tol.natAbs)
structure HeapBox where
  addr    : Nat
  payload : Array StructVal
  deriving DecidableEq, Repr
def ptrIdEq (b1 b2 : HeapBox) : Bool := b1.addr == b2.addr

/-- CE1: `F64.nan` field fails `isFiniteEq` and refutes reflexivity of `structEq`/`arrayStructEqLoop`. -/
theorem ce1_f64_nan_breaks_reflexivity :
    let sch : StructSchema := ⟨10, [⟨0, .tyF64⟩]⟩
    let s : StructVal := ⟨10, [(0, .vF64 .nan)]⟩
    sch.isFiniteEq = false ∧ s.conforms sch = true ∧
    structEq s s = false ∧ arrayStructEqLoop #[s] #[s] = false := by decide

/-- CE2: `tyOpaque` field fails `isFiniteEq` and refutes reflexivity. -/
theorem ce2_opaque_field_breaks_reflexivity :
    let sch : StructSchema := ⟨11, [⟨0, .tyOpaque⟩]⟩
    let s : StructVal := ⟨11, [(0, .vOpaque 42)]⟩
    sch.isFiniteEq = false ∧ s.conforms sch = true ∧
    structEq s s = false ∧ arrayStructEqLoop #[s] #[s] = false := by decide

/-- CE3: Omitting the array length check (`prefixOnlyArrayEq`) breaks symmetry and soundness. -/
theorem ce3_missing_len_guard_breaks_symmetry :
    let s1 : StructVal := ⟨1, [(0, .vInt 7)]⟩
    let s2 : StructVal := ⟨1, [(0, .vInt 9)]⟩
    prefixOnlyArrayEq #[s1] #[s1, s2] = true ∧
    prefixOnlyArrayEq #[s1, s2] #[s1] = false ∧
    arrayStructEqLoop #[s1] #[s1, s2] = false := by decide

/-- CE4: Tolerance-based equality (`epsIntEq 1`) is reflexive & symmetric, yet breaks transitivity. -/
theorem ce4_tolerance_eq_breaks_transitivity :
    epsIntEq 1 0 1 = true ∧ epsIntEq 1 1 2 = true ∧ epsIntEq 1 0 2 = false := by decide

/-- CE5: Pointer-identity equality rejects distinct allocations with identical `FiniteEq` structs. -/
theorem ce5_ptr_identity_breaks_structural_eq :
    let s : StructVal := ⟨1, [(0, .vInt 42), (1, .vBool true)]⟩
    let b1 : HeapBox := ⟨1000, #[s]⟩
    let b2 : HeapBox := ⟨2000, #[s]⟩
    ptrIdEq b1 b2 = false ∧ arrayStructEqLoop b1.payload b2.payload = true := by decide

/-- CE6: Nominal `typeId` mismatch is rejected even when all field values match. -/
theorem ce6_nominal_typeId_mismatch_rejected :
    let s1 : StructVal := ⟨1, [(0, .vInt 7)]⟩
    let s2 : StructVal := ⟨2, [(0, .vInt 7)]⟩
    structEq s1 s2 = false ∧ arrayStructEqLoop #[s1] #[s2] = false := by decide

/-- CE7: Field-id permutation mismatch is rejected; valid multi-element `FiniteEq` arrays succeed. -/
theorem ce7_field_order_mismatch_and_positive_witness :
    let sch : StructSchema := ⟨3, [⟨0, .tyInt⟩, ⟨1, .tyAtom⟩, ⟨2, .tyTag 4⟩]⟩
    let a : StructVal := ⟨3, [(0, .vInt 10), (1, .vAtom 5), (2, .vTag 4 2)]⟩
    let b : StructVal := ⟨3, [(0, .vInt 20), (1, .vAtom 8), (2, .vTag 4 3)]⟩
    let perm : StructVal := ⟨3, [(1, .vInt 10), (0, .vAtom 5), (2, .vTag 4 2)]⟩
    sch.isFiniteEq = true ∧ a.conforms sch = true ∧ b.conforms sch = true ∧
    arrayStructEqLoop #[a, b] #[a, b] = true ∧
    arrayStructEqLoop #[a, b] #[b, a] = false ∧
    arrayStructEqLoop #[a] #[perm] = false := by decide

/-! ## 6. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/--
info: 'Zed007Eq.fieldEq_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fieldEq_iff_eq
/--
info: 'Zed007Eq.structEq_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms structEq_iff_eq
/--
info: 'Zed007Eq.arrayStructEqLoop_eq_arrayStructEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms arrayStructEqLoop_eq_arrayStructEq
/--
info: 'Zed007Eq.zed007_struct_array_eq_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms zed007_struct_array_eq_sound
/--
info: 'Zed007Eq.decideFiniteEqStructArray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms decideFiniteEqStructArray
/--
info: 'Zed007Eq.arrayStructEqLoop_push_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms arrayStructEqLoop_push_congr
/--
info: 'Zed007Eq.ce1_f64_nan_breaks_reflexivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ce1_f64_nan_breaks_reflexivity
end Zed007Eq
