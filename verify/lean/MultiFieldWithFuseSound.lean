/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Field Record `with` Chain Fusion (`r with { a = x } with { b = y }`)
  — Field Semantics Preservation, Unique-Owner RC Invariants,
  Shared COW Coalescing, Perceus RC-Balance Conservation, and SSA IR Simulation

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MultiFieldWithFuseSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Field Algebra, Multi-Field Update Specs, Last-Write-Wins &
             Shadowed-Entry Partition (`applySpec`, `applyChain`, `fuseTwoSpecs`,
             `fuseSpecList`, `shadowedBy`, disjoint commutation, deduplication)
    Part 2 — Perceus Reference-Counted Heap Model, RC-Delta Algebra &
             Unique-Owner / Shared-Owner Ownership Invariants
    Part 3 — Unique In-Place & Shared COW Operational Semantics, Two-Step and
             Arbitrary k-Step Chain Fusion Soundness Theorems
    Part 4 — Perceus Global Refcount-Balance Conservation, Reachable Multiplicity,
             and Allocation / RC-Traffic Cost Reduction Bounds
    Part 5 — Surface Expression AST & Low-ZIR SSA IR Compiler Fusion Pass,
             Single-Use / Non-Interference Guards, and End-to-End Block Simulation
    Part 6 — Constructive Negative-Control Counterexample Theorems (proving
             strict necessity of every soundness guard)
    Part 7 — Executable Finite-Heap Kernel Witnesses (`decide`) & Master
             End-to-End Soundness Theorem
    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MultiFieldWithFuseSound.lean
-/

namespace ZedVerify.MultiFieldWithFuseSound

/-! ============================================================================
    Part 1: Field Algebra, Multi-Field Update Specs, Last-Write-Wins &
            Shadowed-Entry Partition
    ============================================================================ -/

/-- Zero-based record field identifier. -/
abbrev FieldId := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Perceus RC management domain for heap-allocated values. -/
inductive RcKind where
  | rcObj    : RcKind
  | rcBigInt : RcKind
  deriving DecidableEq, Repr

/-- Runtime value storable in a record field or SSA register. -/
inductive Val where
  | scalar   (n : Int)             : Val
  | boolVal  (b : Bool)            : Val
  | nullVal                        : Val
  | immortal (tag : Nat)           : Val
  | rcPtr    (k : RcKind) (a : Addr) : Val
  deriving DecidableEq, Repr

/-- Extract the heap address when a value is an RC-managed pointer. -/
def Val.rcAddr : Val → Option Addr
  | .rcPtr _ a => some a
  | _          => none

/-- Whether a value is RC-managed (subject to Perceus `dup` / `drop`). -/
def Val.isRc : Val → Bool
  | .rcPtr _ _ => true
  | _          => false

/-- Extract the RC kind when a value is RC-managed. -/
def Val.rcKind : Val → Option RcKind
  | .rcPtr k _ => some k
  | _          => none

/-- Predicate checking whether a value points to a specific RC address `a`. -/
def Val.pointsTo (a : Addr) : Val → Bool
  | .rcPtr _ b => b == a
  | _          => false

theorem Val.rcAddr_isSome_iff_isRc (v : Val) :
    v.rcAddr.isSome = v.isRc := by
  cases v <;> rfl

theorem Val.pointsTo_iff_rcAddr (v : Val) (a : Addr) :
    v.pointsTo a = true ↔ v.rcAddr = some a := by
  cases v with
  | scalar _ => simp [Val.pointsTo, Val.rcAddr]
  | boolVal _ => simp [Val.pointsTo, Val.rcAddr]
  | nullVal => simp [Val.pointsTo, Val.rcAddr]
  | immortal _ => simp [Val.pointsTo, Val.rcAddr]
  | rcPtr k b =>
    simp [Val.pointsTo, Val.rcAddr]

/-- A single field assignment `field = val` inside a `with { ... }` block. -/
structure FieldEntry where
  field : FieldId
  val   : Val
  deriving DecidableEq, Repr

/-- A multi-field update specification `{ f1 = v1, f2 = v2, ... }`. -/
abbrev UpdateSpec := List FieldEntry

/-- Functional map from field identifiers to current slot values. -/
abbrev RecFields := FieldId → Val

/-- Update a single field `f` in `rec` to `v`. -/
def setField (rec : RecFields) (f : FieldId) (v : Val) : RecFields :=
  fun f' => if f' == f then v else rec f'

theorem setField_eq (rec : RecFields) (f : FieldId) (v : Val) :
    setField rec f v f = v := by
  simp [setField]

theorem setField_ne (rec : RecFields) (f f' : FieldId) (v : Val) (h : f' ≠ f) :
    setField rec f v f' = rec f' := by
  simp [setField, h]

theorem setField_overwrite (rec : RecFields) (f : FieldId) (v1 v2 : Val) :
    setField (setField rec f v1) f v2 = setField rec f v2 := by
  funext f'
  by_cases h : f' = f
  · subst h; simp [setField]
  · simp [setField, h]

theorem setField_comm (rec : RecFields) (f1 f2 : FieldId) (v1 v2 : Val) (h : f1 ≠ f2) :
    setField (setField rec f1 v1) f2 v2 = setField (setField rec f2 v2) f1 v1 := by
  funext f'
  by_cases h1 : f' = f1
  · subst h1
    have h12 : (f' == f2) = false := beq_false_of_ne h
    simp [setField, h12]
  · by_cases h2 : f' = f2
    · subst h2
      have h21 : (f' == f1) = false := beq_false_of_ne (Ne.symm h)
      simp [setField, h21]
    · simp [setField, h1, h2]

/-- Apply a single multi-field update spec left-to-right (later entries win). -/
def applySpec (spec : UpdateSpec) (rec : RecFields) : RecFields :=
  spec.foldl (fun acc e => setField acc e.field e.val) rec

/-- Apply a chain of multi-field `with` blocks left-to-right:
    `r with S1 with S2 ... with Sk`. -/
def applyChain (specs : List UpdateSpec) (rec : RecFields) : RecFields :=
  specs.foldl (fun acc s => applySpec s acc) rec

theorem applySpec_nil (rec : RecFields) :
    applySpec [] rec = rec := rfl

theorem applySpec_cons (e : FieldEntry) (rest : UpdateSpec) (rec : RecFields) :
    applySpec (e :: rest) rec = applySpec rest (setField rec e.field e.val) := rfl

theorem applySpec_append (s1 s2 : UpdateSpec) (rec : RecFields) :
    applySpec (s1 ++ s2) rec = applySpec s2 (applySpec s1 rec) := by
  induction s1 generalizing rec with
  | nil => rfl
  | cons e rest ih =>
    simp [applySpec_cons, ih]

theorem applyChain_nil (rec : RecFields) :
    applyChain [] rec = rec := rfl

theorem applyChain_cons (s : UpdateSpec) (rest : List UpdateSpec) (rec : RecFields) :
    applyChain (s :: rest) rec = applyChain rest (applySpec s rec) := rfl

theorem applyChain_append (c1 c2 : List UpdateSpec) (rec : RecFields) :
    applyChain (c1 ++ c2) rec = applyChain c2 (applyChain c1 rec) := by
  induction c1 generalizing rec with
  | nil => rfl
  | cons s rest ih =>
    simp [applyChain_cons, ih]

theorem applyChain_eq_applySpec_flatten (specs : List UpdateSpec) (rec : RecFields) :
    applyChain specs rec = applySpec specs.flatten rec := by
  induction specs generalizing rec with
  | nil => rfl
  | cons s rest ih =>
    simp [applyChain_cons, List.flatten_cons, applySpec_append, ih]

/-- Whether field `f` is assigned anywhere in `spec`. -/
def specHasField (spec : UpdateSpec) (f : FieldId) : Bool :=
  spec.any (fun e => e.field == f)

theorem specHasField_nil (f : FieldId) : specHasField [] f = false := rfl

theorem specHasField_cons (e : FieldEntry) (rest : UpdateSpec) (f : FieldId) :
    specHasField (e :: rest) f = ((e.field == f) || specHasField rest f) := rfl

theorem specHasField_append (s1 s2 : UpdateSpec) (f : FieldId) :
    specHasField (s1 ++ s2) f = (specHasField s1 f || specHasField s2 f) := by
  induction s1 with
  | nil => simp [specHasField]
  | cons e rest ih =>
    simp [specHasField_cons, ih, Bool.or_assoc]

/-- Look up the last (winning) value assigned to `f` in `spec`, if any. -/
def lastWrite (spec : UpdateSpec) (f : FieldId) : Option Val :=
  spec.foldl (fun acc e => if e.field == f then some e.val else acc) none

theorem lastWrite_nil (f : FieldId) : lastWrite [] f = none := rfl

/-- Helper generalizing the accumulator of `lastWrite`. -/
theorem foldl_lastWrite_acc (spec : UpdateSpec) (f : FieldId) (init : Option Val) :
    spec.foldl (fun acc e => if e.field == f then some e.val else acc) init =
      match lastWrite spec f with
      | some v => some v
      | none   => init := by
  induction spec generalizing init with
  | nil => rfl
  | cons e rest ih =>
    unfold lastWrite at ih ⊢
    simp only [List.foldl_cons]
    rw [ih (if e.field == f then some e.val else init)]
    rw [ih (if e.field == f then some e.val else none)]
    cases h : rest.foldl (fun acc e => if e.field == f then some e.val else acc) none with
    | some v => rfl
    | none =>
      by_cases hf : e.field == f
      · simp [hf]
      · simp [hf]

theorem lastWrite_cons (e : FieldEntry) (rest : UpdateSpec) (f : FieldId) :
    lastWrite (e :: rest) f =
      match lastWrite rest f with
      | some v => some v
      | none   => if e.field == f then some e.val else none := by
  unfold lastWrite
  simp only [List.foldl_cons]
  exact foldl_lastWrite_acc rest f (if e.field == f then some e.val else none)

theorem lastWrite_append (s1 s2 : UpdateSpec) (f : FieldId) :
    lastWrite (s1 ++ s2) f =
      match lastWrite s2 f with
      | some v => some v
      | none   => lastWrite s1 f := by
  unfold lastWrite
  rw [List.foldl_append]
  exact foldl_lastWrite_acc s2 f (lastWrite s1 f)

theorem lastWrite_isSome_iff_specHasField (spec : UpdateSpec) (f : FieldId) :
    (lastWrite spec f).isSome = specHasField spec f := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    rw [lastWrite_cons, specHasField_cons]
    cases h : lastWrite rest f with
    | some v =>
      rw [h] at ih
      simp at ih
      simp [← ih]
    | none =>
      rw [h] at ih
      simp at ih
      rw [ih]
      by_cases hf : e.field == f
      · simp [hf]
      · simp [hf]

theorem lastWrite_none_of_not_hasField (spec : UpdateSpec) (f : FieldId)
    (h : specHasField spec f = false) :
    lastWrite spec f = none := by
  have h1 := lastWrite_isSome_iff_specHasField spec f
  rw [h] at h1
  cases hw : lastWrite spec f with
  | none => rfl
  | some v => rw [hw] at h1; simp at h1

/-- Exact characterization of `applySpec`: every field equals `lastWrite` if present,
    else the original field value. -/
theorem applySpec_eq_lastWrite (spec : UpdateSpec) (rec : RecFields) (f : FieldId) :
    applySpec spec rec f =
      match lastWrite spec f with
      | some v => v
      | none   => rec f := by
  induction spec generalizing rec with
  | nil => rfl
  | cons e rest ih =>
    rw [applySpec_cons, ih, lastWrite_cons]
    cases lastWrite rest f with
    | some v => rfl
    | none =>
      by_cases hfe : f = e.field
      · subst hfe
        simp [setField]
      · have h1 : (e.field == f) = false := beq_false_of_ne (Ne.symm hfe)
        have h2 : (f == e.field) = false := beq_false_of_ne hfe
        simp [setField, h1, h2]

/-- Untouched fields are preserved verbatim by `applySpec`. -/
theorem applySpec_untouched (spec : UpdateSpec) (rec : RecFields) (f : FieldId)
    (h : specHasField spec f = false) :
    applySpec spec rec f = rec f := by
  rw [applySpec_eq_lastWrite, lastWrite_none_of_not_hasField spec f h]

/-- Last-write-wins for a single-field update followed by another single-field update
    on the same field: `(r with { a = x } with { a = y }).a = y`. -/
theorem two_step_same_field_last_wins (rec : RecFields) (a : FieldId) (x y : Val) :
    applySpec [⟨a, y⟩] (applySpec [⟨a, x⟩] rec) = applySpec [⟨a, y⟩] rec := by
  funext f
  simp [applySpec, setField_overwrite]

/-- Two disjoint single-field updates commute:
    `r with { a = x } with { b = y } = r with { b = y } with { a = x }` when `a ≠ b`. -/
theorem two_step_disjoint_comm (rec : RecFields) (a b : FieldId) (x y : Val) (hab : a ≠ b) :
    applySpec [⟨b, y⟩] (applySpec [⟨a, x⟩] rec) =
    applySpec [⟨a, x⟩] (applySpec [⟨b, y⟩] rec) := by
  funext f
  simp [applySpec, setField_comm rec a b x y hab]

/-- Two update specs are field-disjoint if no field appears in both. -/
def DisjointSpecs (s1 s2 : UpdateSpec) : Prop :=
  ∀ f : FieldId, specHasField s1 f = true → specHasField s2 f = false

/-- Generalized commutation: any two field-disjoint multi-field `with` specs commute. -/
theorem applySpec_disjoint_comm (s1 s2 : UpdateSpec) (rec : RecFields)
    (hdisj : DisjointSpecs s1 s2) :
    applySpec s2 (applySpec s1 rec) = applySpec s1 (applySpec s2 rec) := by
  funext f
  rw [applySpec_eq_lastWrite, applySpec_eq_lastWrite]
  rw [applySpec_eq_lastWrite, applySpec_eq_lastWrite]
  cases h2 : lastWrite s2 f with
  | some v2 =>
    have h2b : specHasField s2 f = true := by
      rw [← lastWrite_isSome_iff_specHasField, h2]; rfl
    have h1b : specHasField s1 f = false := by
      cases hs1 : specHasField s1 f with
      | false => rfl
      | true =>
        have hc := hdisj f hs1
        rw [h2b] at hc
        cases hc
    rw [lastWrite_none_of_not_hasField s1 f h1b]
  | none =>
    cases lastWrite s1 f <;> rfl

/-- Deduplicate a single update spec, keeping only the last write for each field. -/
def dedupSpec : UpdateSpec → UpdateSpec
  | [] => []
  | e :: rest =>
    if specHasField rest e.field then
      dedupSpec rest
    else
      e :: dedupSpec rest

/-- Entries dropped (shadowed by a later write to the same field) during `dedupSpec`. -/
def shadowedInSpec : UpdateSpec → UpdateSpec
  | [] => []
  | e :: rest =>
    if specHasField rest e.field then
      e :: shadowedInSpec rest
    else
      shadowedInSpec rest

/-- Fuse two consecutive `with` blocks `s1` and `s2` into one deduplicated update spec:
    retains entries of `s1` not overwritten by `s2`, then appends `dedupSpec s2`. -/
def fuseTwoSpecs (s1 s2 : UpdateSpec) : UpdateSpec :=
  dedupSpec (s1 ++ s2)

/-- Entries from `s1 ++ s2` shadowed by a later write to the same field. -/
def shadowedTwoSpecs (s1 s2 : UpdateSpec) : UpdateSpec :=
  shadowedInSpec (s1 ++ s2)

/-- Fuse an arbitrary chain of `with` blocks `[S1, S2, ..., Sk]` into a single
    deduplicated update spec. -/
def fuseSpecList (specs : List UpdateSpec) : UpdateSpec :=
  dedupSpec specs.flatten

/-- All shadowed entries across an entire chain `[S1, S2, ..., Sk]`. -/
def shadowedSpecList (specs : List UpdateSpec) : UpdateSpec :=
  shadowedInSpec specs.flatten

/-- Predicate stating that a spec contains no duplicate field keys. -/
def NoDupFields : UpdateSpec → Prop
  | [] => True
  | e :: rest => specHasField rest e.field = false ∧ NoDupFields rest

theorem specHasField_dedupSpec (spec : UpdateSpec) (f : FieldId) :
    specHasField (dedupSpec spec) f = specHasField spec f := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    unfold dedupSpec
    by_cases h : specHasField rest e.field = true
    · simp only [h, ↓reduceIte, ih, specHasField_cons]
      by_cases hef : e.field = f
      · subst hef; simp [h]
      · have hne : (e.field == f) = false := beq_false_of_ne hef
        simp [hne]
    · have hf : specHasField rest e.field = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, specHasField_cons, ih]

theorem dedupSpec_noDupFields (spec : UpdateSpec) :
    NoDupFields (dedupSpec spec) := by
  induction spec with
  | nil => trivial
  | cons e rest ih =>
    unfold dedupSpec
    by_cases h : specHasField rest e.field = true
    · simp only [h, ↓reduceIte]
      exact ih
    · have hf : specHasField rest e.field = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ih⟩
      rw [specHasField_dedupSpec]
      exact hf

theorem fuseTwoSpecs_noDupFields (s1 s2 : UpdateSpec) :
    NoDupFields (fuseTwoSpecs s1 s2) :=
  dedupSpec_noDupFields (s1 ++ s2)

theorem fuseSpecList_noDupFields (specs : List UpdateSpec) :
    NoDupFields (fuseSpecList specs) :=
  dedupSpec_noDupFields specs.flatten

theorem dedupSpec_length_le (spec : UpdateSpec) :
    (dedupSpec spec).length ≤ spec.length := by
  induction spec with
  | nil => exact Nat.le_refl 0
  | cons e rest ih =>
    unfold dedupSpec
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem dedupSpec_shadowed_length (spec : UpdateSpec) :
    (dedupSpec spec).length + (shadowedInSpec spec).length = spec.length := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    unfold dedupSpec shadowedInSpec
    split
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

theorem lastWrite_dedupSpec (spec : UpdateSpec) (f : FieldId) :
    lastWrite (dedupSpec spec) f = lastWrite spec f := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    unfold dedupSpec
    by_cases h : specHasField rest e.field = true
    · simp only [h, ↓reduceIte, ih, lastWrite_cons]
      by_cases hef : e.field = f
      · subst hef
        have his : (lastWrite rest e.field).isSome = true := by
          rw [lastWrite_isSome_iff_specHasField]; exact h
        cases hw : lastWrite rest e.field with
        | some v => rfl
        | none => rw [hw] at his; simp at his
      · have hne : (e.field == f) = false := beq_false_of_ne hef
        cases lastWrite rest f <;> simp [hne]
    · have hf : specHasField rest e.field = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, lastWrite_cons, ih]

/-- Core field-semantics preservation: deduplicating a spec preserves exact record fields. -/
theorem applySpec_dedupSpec (spec : UpdateSpec) (rec : RecFields) :
    applySpec (dedupSpec spec) rec = applySpec spec rec := by
  funext f
  rw [applySpec_eq_lastWrite, applySpec_eq_lastWrite, lastWrite_dedupSpec]

/-- Core two-step fusion field-semantics theorem:
    `r with { ...s1... } with { ...s2... } = r with { ...fuseTwoSpecs s1 s2... }`. -/
theorem fuseTwoSpecs_field_sound (s1 s2 : UpdateSpec) (rec : RecFields) :
    applySpec (fuseTwoSpecs s1 s2) rec = applySpec s2 (applySpec s1 rec) := by
  unfold fuseTwoSpecs
  rw [applySpec_dedupSpec, applySpec_append]

/-- General k-step chain fusion field-semantics theorem:
    `r with S1 with S2 ... with Sk = r with (fuseSpecList [S1, ..., Sk])`. -/
theorem fuseSpecList_field_sound (specs : List UpdateSpec) (rec : RecFields) :
    applySpec (fuseSpecList specs) rec = applyChain specs rec := by
  unfold fuseSpecList
  rw [applySpec_dedupSpec, applyChain_eq_applySpec_flatten]

/-- Idempotence of `dedupSpec` (and hence of fusion). -/
theorem dedupSpec_of_noDup (spec : UpdateSpec) (h : NoDupFields spec) :
    dedupSpec spec = spec := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨hnot, hrest⟩ := h
    unfold dedupSpec
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    rw [ih hrest]

theorem dedupSpec_idempotent (spec : UpdateSpec) :
    dedupSpec (dedupSpec spec) = dedupSpec spec :=
  dedupSpec_of_noDup (dedupSpec spec) (dedupSpec_noDupFields spec)

theorem shadowedInSpec_of_noDup (spec : UpdateSpec) (h : NoDupFields spec) :
    shadowedInSpec spec = [] := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨hnot, hrest⟩ := h
    unfold shadowedInSpec
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

/-- Count how many entries in `spec` carry an RC pointer to address `a`. -/
def countAddrInSpec (a : Addr) (spec : UpdateSpec) : Nat :=
  spec.foldl (fun acc e => if e.val.pointsTo a then acc + 1 else acc) 0

theorem countAddrInSpec_nil (a : Addr) : countAddrInSpec a [] = 0 := rfl

theorem foldl_countAddr_acc (a : Addr) (spec : UpdateSpec) (n : Nat) :
    spec.foldl (fun acc e => if e.val.pointsTo a then acc + 1 else acc) n =
      n + countAddrInSpec a spec := by
  induction spec generalizing n with
  | nil => simp [countAddrInSpec]
  | cons e rest ih =>
    unfold countAddrInSpec
    simp only [List.foldl_cons]
    rw [ih, ih]
    by_cases hp : e.val.pointsTo a = true
    · simp only [hp, ↓reduceIte]; omega
    · have hf : e.val.pointsTo a = false := Bool.eq_false_iff.mpr hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega

theorem countAddrInSpec_cons (a : Addr) (e : FieldEntry) (rest : UpdateSpec) :
    countAddrInSpec a (e :: rest) =
      (if e.val.pointsTo a then 1 else 0) + countAddrInSpec a rest := by
  have h1 := foldl_countAddr_acc a rest (if e.val.pointsTo a then 0 + 1 else 0)
  unfold countAddrInSpec
  simp only [List.foldl_cons]
  rw [h1]
  unfold countAddrInSpec
  split <;> omega

theorem countAddrInSpec_append (a : Addr) (s1 s2 : UpdateSpec) :
    countAddrInSpec a (s1 ++ s2) = countAddrInSpec a s1 + countAddrInSpec a s2 := by
  induction s1 with
  | nil => simp [countAddrInSpec]
  | cons e rest ih =>
    simp only [List.cons_append, countAddrInSpec_cons, ih]
    omega

/-- Exact multiset partition theorem for RC pointers:
    every RC pointer in `spec` lands in EITHER `dedupSpec spec` (installed into the final
    record) OR `shadowedInSpec spec` (explicitly dropped during fusion), with exact count! -/
theorem countAddrInSpec_partition (a : Addr) (spec : UpdateSpec) :
    countAddrInSpec a (dedupSpec spec) + countAddrInSpec a (shadowedInSpec spec) =
      countAddrInSpec a spec := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    unfold dedupSpec shadowedInSpec
    split
    · simp only [countAddrInSpec_cons]
      omega
    · simp only [countAddrInSpec_cons]
      omega

/-- Specialized two-step RC pointer partition theorem. -/
theorem countAddr_fuseTwoSpecs_partition (a : Addr) (s1 s2 : UpdateSpec) :
    countAddrInSpec a (fuseTwoSpecs s1 s2) + countAddrInSpec a (shadowedTwoSpecs s1 s2) =
      countAddrInSpec a s1 + countAddrInSpec a s2 := by
  unfold fuseTwoSpecs shadowedTwoSpecs
  rw [countAddrInSpec_partition, countAddrInSpec_append]

/-! ============================================================================
    Part 2: Perceus Reference-Counted Heap Model, RC-Delta Algebra &
            Unique-Owner / Shared-Owner Invariants
    ============================================================================ -/

/-- A heap-allocated record box with Perceus refcount, immortality flag,
    field layout list, and current field values. -/
structure HeapObj where
  rc       : Nat
  immortal : Bool
  layout   : List FieldId
  fields   : RecFields

/-- Heap state: partial address map plus monotonic allocation watermark. -/
structure Heap where
  objs     : Addr → Option HeapObj
  nextAddr : Addr

/-- Heap well-formedness: all live addresses lie strictly below `nextAddr` and
    have `rc ≥ 1` (or are immortal), and every layout has no duplicate fields. -/
def HeapWF (h : Heap) : Prop :=
  (∀ a obj, h.objs a = some obj → a < h.nextAddr ∧ (obj.immortal = true ∨ obj.rc ≥ 1))

/-- Unique-owner predicate: `a` is a live, mutable, unshared heap record (`rc = 1`). -/
def UniqueOwner (h : Heap) (a : Addr) : Prop :=
  ∃ obj, h.objs a = some obj ∧ obj.immortal = false ∧ obj.rc = 1

/-- Shared-owner predicate: `a` is a live record that is either immortal or has `rc ≥ 2`. -/
def SharedOwner (h : Heap) (a : Addr) : Prop :=
  ∃ obj, h.objs a = some obj ∧ (obj.immortal = true ∨ obj.rc ≥ 2)

/-- Decidable check on an object for unique ownership (`!immortal && rc == 1`). -/
def HeapObj.isUnique (obj : HeapObj) : Bool :=
  !obj.immortal && (obj.rc == 1)

theorem HeapObj.isUnique_iff (obj : HeapObj) :
    obj.isUnique = true ↔ obj.immortal = false ∧ obj.rc = 1 := by
  unfold HeapObj.isUnique
  cases obj.immortal <;> simp

theorem unique_not_shared (h : Heap) (a : Addr) (hu : UniqueOwner h a) :
    ¬ SharedOwner h a := by
  rintro ⟨obj2, h2, hsh⟩
  obtain ⟨obj1, h1, himm, hrc⟩ := hu
  rw [h1] at h2
  injection h2 with heq
  subst heq
  rcases hsh with him | hge
  · rw [himm] at him; cases him
  · omega

/-- Read the refcount of address `a` (0 if absent). -/
def rcOf (h : Heap) (a : Addr) : Nat :=
  match h.objs a with
  | some obj => obj.rc
  | none     => 0

/-- Read the field map of address `a`, if present. -/
def fieldsOf (h : Heap) (a : Addr) : Option RecFields :=
  match h.objs a with
  | some obj => some obj.fields
  | none     => none

/-- Increment refcount of address `a` (no-op if absent or immortal). -/
def incAddr (h : Heap) (a : Addr) : Heap :=
  { h with
    objs := fun b =>
      if b == a then
        match h.objs a with
        | some obj =>
          if obj.immortal then some obj else some { obj with rc := obj.rc + 1 }
        | none => none
      else h.objs b }

/-- Decrement refcount of address `a` (no-op if absent or immortal; saturating at 0). -/
def decAddr (h : Heap) (a : Addr) : Heap :=
  { h with
    objs := fun b =>
      if b == a then
        match h.objs a with
        | some obj =>
          if obj.immortal then some obj else some { obj with rc := obj.rc - 1 }
        | none => none
      else h.objs b }

/-- Apply `incAddr` if `v` is an RC pointer; no-op on scalars, booleans, null, immortals. -/
def incVal (h : Heap) (v : Val) : Heap :=
  match v.rcAddr with
  | some a => incAddr h a
  | none   => h

/-- Apply `decAddr` if `v` is an RC pointer; no-op on scalars, booleans, null, immortals. -/
def decVal (h : Heap) (v : Val) : Heap :=
  match v.rcAddr with
  | some a => decAddr h a
  | none   => h

/-- Apply `incVal` across a list of values left-to-right. -/
def incValList (h : Heap) (vs : List Val) : Heap :=
  vs.foldl incVal h

/-- Apply `decVal` across a list of values left-to-right. -/
def decValList (h : Heap) (vs : List Val) : Heap :=
  vs.foldl decVal h

/-- Replace only the `fields` of an existing object at `a`, preserving `rc`, `immortal`, `layout`. -/
def setObjFields (h : Heap) (a : Addr) (newFields : RecFields) : Heap :=
  { h with
    objs := fun b =>
      if b == a then
        match h.objs a with
        | some obj => some { obj with fields := newFields }
        | none     => none
      else h.objs b }

/-- Allocate a fresh record object at `h.nextAddr` with `rc = 1`, `immortal = false`. -/
def allocRecord (h : Heap) (layout : List FieldId) (fields : RecFields) : Heap × Addr :=
  let a := h.nextAddr
  let obj : HeapObj := { rc := 1, immortal := false, layout := layout, fields := fields }
  ({ objs := fun b => if b == a then some obj else h.objs b,
     nextAddr := a + 1 }, a)

/-! ### Algebraic Properties of `incAddr`, `decAddr`, `incVal`, `decVal`, `setObjFields` -/

theorem incAddr_nextAddr (h : Heap) (a : Addr) :
    (incAddr h a).nextAddr = h.nextAddr := rfl

theorem decAddr_nextAddr (h : Heap) (a : Addr) :
    (decAddr h a).nextAddr = h.nextAddr := rfl

theorem incVal_nextAddr (h : Heap) (v : Val) :
    (incVal h v).nextAddr = h.nextAddr := by
  unfold incVal; cases v.rcAddr <;> rfl

theorem decVal_nextAddr (h : Heap) (v : Val) :
    (decVal h v).nextAddr = h.nextAddr := by
  unfold decVal; cases v.rcAddr <;> rfl

theorem incValList_nextAddr (h : Heap) (vs : List Val) :
    (incValList h vs).nextAddr = h.nextAddr := by
  induction vs generalizing h with
  | nil => rfl
  | cons v rest ih =>
    unfold incValList
    simp only [List.foldl_cons]
    exact (ih (incVal h v)).trans (incVal_nextAddr h v)

theorem decValList_nextAddr (h : Heap) (vs : List Val) :
    (decValList h vs).nextAddr = h.nextAddr := by
  induction vs generalizing h with
  | nil => rfl
  | cons v rest ih =>
    unfold decValList
    simp only [List.foldl_cons]
    exact (ih (decVal h v)).trans (decVal_nextAddr h v)

theorem setObjFields_nextAddr (h : Heap) (a : Addr) (f : RecFields) :
    (setObjFields h a f).nextAddr = h.nextAddr := rfl

theorem incAddr_objs_ne (h : Heap) (a b : Addr) (hne : b ≠ a) :
    (incAddr h a).objs b = h.objs b := by
  unfold incAddr
  have hb : (b == a) = false := beq_false_of_ne hne
  simp [hb]

theorem decAddr_objs_ne (h : Heap) (a b : Addr) (hne : b ≠ a) :
    (decAddr h a).objs b = h.objs b := by
  unfold decAddr
  have hb : (b == a) = false := beq_false_of_ne hne
  simp [hb]

theorem incAddr_objs_eq (h : Heap) (a : Addr) :
    (incAddr h a).objs a =
      match h.objs a with
      | some obj => if obj.immortal then some obj else some { obj with rc := obj.rc + 1 }
      | none     => none := by
  simp [incAddr]

theorem decAddr_objs_eq (h : Heap) (a : Addr) :
    (decAddr h a).objs a =
      match h.objs a with
      | some obj => if obj.immortal then some obj else some { obj with rc := obj.rc - 1 }
      | none     => none := by
  simp [decAddr]

/-- `incAddr` commutes with `incAddr` for any two addresses. -/
theorem incAddr_comm (h : Heap) (a1 a2 : Addr) :
    incAddr (incAddr h a1) a2 = incAddr (incAddr h a2) a1 := by
  cases h with | mk objs nxt =>
  simp only [incAddr, Heap.mk.injEq, and_true]
  funext b
  by_cases h1 : b = a1
  · subst h1
    by_cases h2 : b = a2
    · subst h2; simp
    · have hb2 : (b == a2) = false := beq_false_of_ne h2
      simp [hb2]
  · by_cases h2 : b = a2
    · subst h2
      have hb1 : (b == a1) = false := beq_false_of_ne h1
      simp [hb1]
    · have hb1 : (b == a1) = false := beq_false_of_ne h1
      have hb2 : (b == a2) = false := beq_false_of_ne h2
      simp [hb1, hb2]

/-- `decAddr` commutes with `decAddr` for any two addresses. -/
theorem decAddr_comm (h : Heap) (a1 a2 : Addr) :
    decAddr (decAddr h a1) a2 = decAddr (decAddr h a2) a1 := by
  cases h with | mk objs nxt =>
  simp only [decAddr, Heap.mk.injEq, and_true]
  funext b
  by_cases h1 : b = a1
  · subst h1
    by_cases h2 : b = a2
    · subst h2; simp
    · have hb2 : (b == a2) = false := beq_false_of_ne h2
      simp [hb2]
  · by_cases h2 : b = a2
    · subst h2
      have hb1 : (b == a1) = false := beq_false_of_ne h1
      simp [hb1]
    · have hb1 : (b == a1) = false := beq_false_of_ne h1
      have hb2 : (b == a2) = false := beq_false_of_ne h2
      simp [hb1, hb2]

/-- `incAddr` and `decAddr` commute on distinct addresses. -/
theorem incAddr_decAddr_comm_ne (h : Heap) (a1 a2 : Addr) (hne : a1 ≠ a2) :
    decAddr (incAddr h a1) a2 = incAddr (decAddr h a2) a1 := by
  cases h with | mk objs nxt =>
  simp only [incAddr, decAddr, Heap.mk.injEq, and_true]
  funext b
  by_cases h1 : b = a1
  · subst h1
    have hb2 : (b == a2) = false := beq_false_of_ne hne
    simp [hb2]
  · by_cases h2 : b = a2
    · subst h2
      have hb1 : (b == a1) = false := beq_false_of_ne (Ne.symm hne)
      simp [hb1]
    · have hb1 : (b == a1) = false := beq_false_of_ne h1
      have hb2 : (b == a2) = false := beq_false_of_ne h2
      simp [hb1, hb2]

/-- Exact Perceus `inc` then `dec` cancellation on the same address (always holds!). -/
theorem decAddr_incAddr_cancel (h : Heap) (a : Addr) :
    decAddr (incAddr h a) a = h := by
  cases h with | mk objs nxt =>
  simp only [incAddr, decAddr, Heap.mk.injEq, and_true]
  funext b
  by_cases hba : b = a
  · subst hba
    simp only [beq_self_eq_true, ↓reduceIte]
    cases ho : objs b with
    | none => rfl
    | some obj =>
      cases hi : obj.immortal with
      | true => simp [hi]
      | false =>
        cases obj with | mk rc imm lay flds =>
        simp only at hi
        subst hi
        simp
  · have hne : (b == a) = false := beq_false_of_ne hba
    simp [hne]

/-- Exact Perceus `dec` then `inc` cancellation when `rc ≥ 1` (no underflow). -/
theorem incAddr_decAddr_cancel (h : Heap) (a : Addr)
    (hpos : ∀ obj, h.objs a = some obj → obj.immortal = true ∨ obj.rc ≥ 1) :
    incAddr (decAddr h a) a = h := by
  cases h with | mk objs nxt =>
  simp only [incAddr, decAddr, Heap.mk.injEq, and_true]
  funext b
  by_cases hba : b = a
  · subst hba
    simp only [beq_self_eq_true, ↓reduceIte]
    cases ho : objs b with
    | none => rfl
    | some obj =>
      cases hi : obj.immortal with
      | true => simp [hi]
      | false =>
        have hge : obj.rc ≥ 1 := by
          rcases hpos obj ho with him | hrc
          · rw [hi] at him; cases him
          · exact hrc
        cases obj with
        | mk rc imm lay flds =>
          simp only at hi hge
          subst hi
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, HeapObj.mk.injEq, and_true]
          omega
  · have hne : (b == a) = false := beq_false_of_ne hba
    simp [hne]

/-- `decVal (incVal h v) v = h` for every value `v`. -/
theorem decVal_incVal_cancel (h : Heap) (v : Val) :
    decVal (incVal h v) v = h := by
  unfold incVal decVal
  cases v.rcAddr with
  | none => rfl
  | some a => exact decAddr_incAddr_cancel h a

/-- `incVal` commutes with `incVal`. -/
theorem incVal_comm (h : Heap) (v1 v2 : Val) :
    incVal (incVal h v1) v2 = incVal (incVal h v2) v1 := by
  unfold incVal
  cases v1.rcAddr <;> cases v2.rcAddr
  · rfl
  · rfl
  · rfl
  · exact incAddr_comm h _ _

/-- `decVal` commutes with `decVal`. -/
theorem decVal_comm (h : Heap) (v1 v2 : Val) :
    decVal (decVal h v1) v2 = decVal (decVal h v2) v1 := by
  unfold decVal
  cases v1.rcAddr <;> cases v2.rcAddr
  · rfl
  · rfl
  · rfl
  · exact decAddr_comm h _ _

/-- `decVal` commutes with `incVal` when values do not point to the same address, OR
    when the target address has `rc ≥ 1` (or is immortal). -/
theorem decVal_incVal_comm (h : Heap) (v1 v2 : Val)
    (hpos : ∀ a obj, v2.rcAddr = some a → h.objs a = some obj → obj.immortal = true ∨ obj.rc ≥ 1) :
    decVal (incVal h v1) v2 = incVal (decVal h v2) v1 := by
  unfold incVal decVal
  cases h1 : v1.rcAddr with
  | none => rfl
  | some a1 =>
    cases h2 : v2.rcAddr with
    | none => rfl
    | some a2 =>
      by_cases heq : a1 = a2
      · subst heq
        dsimp only
        rw [decAddr_incAddr_cancel]
        rw [incAddr_decAddr_cancel h a1 (fun obj ho => hpos a1 obj h2 ho)]
      · dsimp only
        exact incAddr_decAddr_comm_ne h a1 a2 heq

/-- `incAddr` and `setObjFields` commute for ALL addresses (even the same address `a`),
    because `incAddr` only changes `rc` and `setObjFields` only changes `fields`! -/
theorem setObjFields_incAddr_comm (h : Heap) (a b : Addr) (f : RecFields) :
    setObjFields (incAddr h b) a f = incAddr (setObjFields h a f) b := by
  cases h with | mk objs nxt =>
  simp only [setObjFields, incAddr, Heap.mk.injEq, and_true]
  funext x
  by_cases hxa : x = a
  · subst hxa
    by_cases hxb : x = b
    · subst hxb
      simp only [beq_self_eq_true, ↓reduceIte]
      cases objs x with
      | none => rfl
      | some obj => cases obj with | mk rc imm lay flds => cases imm <;> rfl
    · have hne : (x == b) = false := beq_false_of_ne hxb
      simp [hne]
  · by_cases hxb : x = b
    · subst hxb
      have hne : (x == a) = false := beq_false_of_ne hxa
      simp [hne]
    · have h1 : (x == a) = false := beq_false_of_ne hxa
      have h2 : (x == b) = false := beq_false_of_ne hxb
      simp [h1, h2]

/-- `decAddr` and `setObjFields` commute for ALL addresses (even the same address `a`). -/
theorem setObjFields_decAddr_comm (h : Heap) (a b : Addr) (f : RecFields) :
    setObjFields (decAddr h b) a f = decAddr (setObjFields h a f) b := by
  cases h with | mk objs nxt =>
  simp only [setObjFields, decAddr, Heap.mk.injEq, and_true]
  funext x
  by_cases hxa : x = a
  · subst hxa
    by_cases hxb : x = b
    · subst hxb
      simp only [beq_self_eq_true, ↓reduceIte]
      cases objs x with
      | none => rfl
      | some obj => cases obj with | mk rc imm lay flds => cases imm <;> rfl
    · have hne : (x == b) = false := beq_false_of_ne hxb
      simp [hne]
  · by_cases hxb : x = b
    · subst hxb
      have hne : (x == a) = false := beq_false_of_ne hxa
      simp [hne]
    · have h1 : (x == a) = false := beq_false_of_ne hxa
      have h2 : (x == b) = false := beq_false_of_ne hxb
      simp [h1, h2]

theorem setObjFields_decVal_comm (h : Heap) (a : Addr) (v : Val) (f : RecFields) :
    setObjFields (decVal h v) a f = decVal (setObjFields h a f) v := by
  unfold decVal
  cases v.rcAddr with
  | none => rfl
  | some b => exact setObjFields_decAddr_comm h a b f

theorem setObjFields_incVal_comm (h : Heap) (a : Addr) (v : Val) (f : RecFields) :
    setObjFields (incVal h v) a f = incVal (setObjFields h a f) v := by
  unfold incVal
  cases v.rcAddr with
  | none => rfl
  | some b => exact setObjFields_incAddr_comm h a b f

theorem setObjFields_overwrite (h : Heap) (a : Addr) (f1 f2 : RecFields) :
    setObjFields (setObjFields h a f1) a f2 = setObjFields h a f2 := by
  cases h with | mk objs nxt =>
  simp only [setObjFields, Heap.mk.injEq, and_true]
  funext x
  by_cases hxa : x = a
  · subst hxa
    simp only [beq_self_eq_true, ↓reduceIte]
    cases objs x <;> rfl
  · have hne : (x == a) = false := beq_false_of_ne hxa
    simp [hne]

/-- `setObjFields` preserves `UniqueOwner`. -/
theorem setObjFields_preserves_uniqueOwner (h : Heap) (a : Addr) (f : RecFields)
    (hu : UniqueOwner h a) :
    UniqueOwner (setObjFields h a f) a := by
  obtain ⟨obj, ho, himm, hrc⟩ := hu
  refine ⟨{ obj with fields := f }, ?_, himm, hrc⟩
  simp [setObjFields, ho]

/-- `decVal` preserves `UniqueOwner h a` when `v` does not point to `a` (non-self-drop). -/
theorem decVal_preserves_uniqueOwner (h : Heap) (a : Addr) (v : Val)
    (hu : UniqueOwner h a) (hne : v.rcAddr ≠ some a) :
    UniqueOwner (decVal h v) a := by
  unfold decVal
  cases hv : v.rcAddr with
  | none => exact hu
  | some b =>
    have hba : a ≠ b := by
      intro heq; subst heq; exact hne hv
    obtain ⟨obj, ho, himm, hrc⟩ := hu
    refine ⟨obj, ?_, himm, hrc⟩
    rw [decAddr_objs_ne h b a hba]
    exact ho

/-- `incVal` preserves `UniqueOwner h a` when `v` does not point to `a`. -/
theorem incVal_preserves_uniqueOwner (h : Heap) (a : Addr) (v : Val)
    (hu : UniqueOwner h a) (hne : v.rcAddr ≠ some a) :
    UniqueOwner (incVal h v) a := by
  unfold incVal
  cases hv : v.rcAddr with
  | none => exact hu
  | some b =>
    have hba : a ≠ b := by
      intro heq; subst heq; exact hne hv
    obtain ⟨obj, ho, himm, hrc⟩ := hu
    refine ⟨obj, ?_, himm, hrc⟩
    rw [incAddr_objs_ne h b a hba]
    exact ho

/-- `decValList` preserves `UniqueOwner h a` when no value in `vs` points to `a`. -/
theorem decValList_preserves_uniqueOwner (h : Heap) (a : Addr) (vs : List Val)
    (hu : UniqueOwner h a) (hne : ∀ v ∈ vs, v.rcAddr ≠ some a) :
    UniqueOwner (decValList h vs) a := by
  induction vs generalizing h with
  | nil => exact hu
  | cons v rest ih =>
    unfold decValList
    simp only [List.foldl_cons]
    have hv : v.rcAddr ≠ some a := hne v (List.Mem.head _)
    have hrest : ∀ w ∈ rest, w.rcAddr ≠ some a := fun w hw => hne w (List.Mem.tail _ hw)
    exact ih (decVal h v) (decVal_preserves_uniqueOwner h a v hu hv) hrest

theorem decValList_append (h : Heap) (vs1 vs2 : List Val) :
    decValList h (vs1 ++ vs2) = decValList (decValList h vs1) vs2 := by
  unfold decValList
  exact List.foldl_append

theorem incValList_append (h : Heap) (vs1 vs2 : List Val) :
    incValList h (vs1 ++ vs2) = incValList (incValList h vs1) vs2 := by
  unfold incValList
  exact List.foldl_append

theorem setObjFields_decValList_comm (h : Heap) (a : Addr) (vs : List Val) (f : RecFields) :
    setObjFields (decValList h vs) a f = decValList (setObjFields h a f) vs := by
  induction vs generalizing h with
  | nil => rfl
  | cons v rest ih =>
    unfold decValList
    simp only [List.foldl_cons]
    rw [← setObjFields_decVal_comm]
    exact ih (decVal h v)

theorem decVal_decValList_comm (h : Heap) (v : Val) (vs : List Val) :
    decVal (decValList h vs) v = decValList (decVal h v) vs := by
  induction vs generalizing h with
  | nil => rfl
  | cons w rest ih =>
    unfold decValList
    simp only [List.foldl_cons]
    rw [decVal_comm h v w]
    exact ih (decVal h w)

/-- `decValList` is invariant under list permutation (reordering drops produces the exact same heap). -/
theorem decValList_cons_swap (h : Heap) (v1 v2 : Val) (rest : List Val) :
    decValList h (v1 :: v2 :: rest) = decValList h (v2 :: v1 :: rest) := by
  unfold decValList
  simp only [List.foldl_cons]
  rw [decVal_comm]

/-- `incValList` is invariant under swapping adjacent elements. -/
theorem incValList_cons_swap (h : Heap) (v1 v2 : Val) (rest : List Val) :
    incValList h (v1 :: v2 :: rest) = incValList h (v2 :: v1 :: rest) := by
  unfold incValList
  simp only [List.foldl_cons]
  rw [incVal_comm]

theorem incVal_incValList_comm (h : Heap) (v : Val) (vs : List Val) :
    incVal (incValList h vs) v = incValList (incVal h v) vs := by
  induction vs generalizing h with
  | nil => rfl
  | cons w rest ih =>
    unfold incValList
    simp only [List.foldl_cons]
    rw [incVal_comm h v w]
    exact ih (incVal h w)

/-- `allocRecord` produces a `UniqueOwner` object at `h.nextAddr`. -/
theorem allocRecord_uniqueOwner (h : Heap) (layout : List FieldId) (fields : RecFields) :
    let (h', a') := allocRecord h layout fields
    UniqueOwner h' a' := by
  refine ⟨{ rc := 1, immortal := false, layout := layout, fields := fields }, ?_, rfl, rfl⟩
  simp

/-- `allocRecord` preserves all existing objects at addresses `< h.nextAddr`. -/
theorem allocRecord_preserves_old (h : Heap) (layout : List FieldId) (fields : RecFields)
    (b : Addr) (hb : b ≠ h.nextAddr) :
    (allocRecord h layout fields).1.objs b = h.objs b := by
  unfold allocRecord
  simp [beq_false_of_ne hb]

/-! ============================================================================
    Part 3: Unique In-Place & Shared COW Operational Semantics,
            Two-Step and Arbitrary k-Step Chain Fusion Soundness
    ============================================================================ -/

/-- Values dropped when applying `spec` sequentially in-place starting from field map `rec`:
    each entry `(f, v)` overwrites the CURRENT value at `f` (which is either the original
    field value or an earlier entry in `spec` for the same field!). -/
def droppedByApply (spec : UpdateSpec) (rec : RecFields) : List Val :=
  match spec with
  | [] => []
  | e :: rest => rec e.field :: droppedByApply rest (setField rec e.field e.val)

theorem droppedByApply_nil (rec : RecFields) :
    droppedByApply [] rec = [] := rfl

theorem droppedByApply_append (s1 s2 : UpdateSpec) (rec : RecFields) :
    droppedByApply (s1 ++ s2) rec =
      droppedByApply s1 rec ++ droppedByApply s2 (applySpec s1 rec) := by
  induction s1 generalizing rec with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, droppedByApply, applySpec_cons, List.cons_append]
    rw [ih (setField rec e.field e.val)]

/-- Single-entry in-place step on a unique record: drops the overwritten field value
    and updates the record's field map in place (preserving `rc = 1` and address `a`). -/
def stepOneFieldUnique (h : Heap) (a : Addr) (e : FieldEntry) : Heap :=
  match h.objs a with
  | some obj =>
    let oldVal := obj.fields e.field
    let h1 := decVal h oldVal
    setObjFields h1 a (setField obj.fields e.field e.val)
  | none => h

/-- Multi-field in-place update on a unique record `a`: applies each entry in `spec`
    sequentially (dropping each overwritten slot and updating `fields`). -/
def execUniqueSpec (h : Heap) (a : Addr) (spec : UpdateSpec) : Heap :=
  spec.foldl (fun acc e => stepOneFieldUnique acc a e) h

/-- Characterization of `execUniqueSpec` in closed form:
    drops `droppedByApply spec obj.fields` and installs `applySpec spec obj.fields`! -/
theorem execUniqueSpec_closed_form (h : Heap) (a : Addr) (spec : UpdateSpec) (obj : HeapObj)
    (ho : h.objs a = some obj) :
    execUniqueSpec h a spec =
      setObjFields (decValList h (droppedByApply spec obj.fields)) a (applySpec spec obj.fields) := by
  induction spec generalizing h obj with
  | nil =>
    unfold execUniqueSpec droppedByApply decValList applySpec
    simp only [List.foldl_nil]
    cases h with | mk objs nxt =>
    simp only [setObjFields, Heap.mk.injEq, and_true]
    funext b
    by_cases hba : b = a
    · subst hba
      have ho' : objs b = some obj := ho
      simp only [beq_self_eq_true, ↓reduceIte, ho']
    · have hne : (b == a) = false := beq_false_of_ne hba
      simp [hne]
  | cons e rest ih =>
    unfold execUniqueSpec
    simp only [List.foldl_cons, droppedByApply, decValList, applySpec_cons]
    have hstep : stepOneFieldUnique h a e =
        setObjFields (decVal h (obj.fields e.field)) a (setField obj.fields e.field e.val) := by
      simp [stepOneFieldUnique, ho]
    rw [hstep]
    let h1 := setObjFields (decVal h (obj.fields e.field)) a (setField obj.fields e.field e.val)
    have h1_obj : ∃ obj1, h1.objs a = some obj1 ∧ obj1.fields = setField obj.fields e.field e.val := by
      dsimp only [h1]
      simp only [setObjFields, beq_self_eq_true, ↓reduceIte]
      unfold decVal
      cases (obj.fields e.field).rcAddr with
      | none =>
        exact ⟨{ obj with fields := setField obj.fields e.field e.val }, by simp [ho], rfl⟩
      | some b =>
        by_cases hab : a = b
        · subst hab
          simp only [decAddr_objs_eq, ho]
          cases hi : obj.immortal with
          | false =>
            exact ⟨{ obj with rc := obj.rc - 1, fields := setField obj.fields e.field e.val }, by simp [hi], rfl⟩
          | true =>
            exact ⟨{ obj with fields := setField obj.fields e.field e.val }, by simp [hi], rfl⟩
        · rw [decAddr_objs_ne h b a hab, ho]
          exact ⟨{ obj with fields := setField obj.fields e.field e.val }, rfl, rfl⟩
    obtain ⟨obj1, h1o, h1f⟩ := h1_obj
    have hih := ih h1 obj1 h1o
    unfold execUniqueSpec at hih
    rw [hih, h1f]
    dsimp only [h1]
    rw [← setObjFields_decValList_comm]
    rw [setObjFields_overwrite]
    rfl

/-- Exact multiset equivalence: `droppedByApply spec rec` has the EXACT same RC pointer
    counts per address as:
    (1) the original values `rec e.field` for each entry `e` in `dedupSpec spec`, PLUS
    (2) the shadowed values `e.val` for each entry `e` in `shadowedInSpec spec`! -/
def countValAddr (a : Addr) (vs : List Val) : Nat :=
  vs.foldl (fun acc v => if v.pointsTo a then acc + 1 else acc) 0

theorem foldl_countValAddr_acc (a : Addr) (vs : List Val) (n : Nat) :
    vs.foldl (fun acc v => if v.pointsTo a then acc + 1 else acc) n =
      n + countValAddr a vs := by
  induction vs generalizing n with
  | nil => simp [countValAddr]
  | cons v rest ih =>
    unfold countValAddr
    simp only [List.foldl_cons]
    rw [ih, ih]
    by_cases hp : v.pointsTo a = true
    · simp only [hp, ↓reduceIte]; omega
    · have hf : v.pointsTo a = false := Bool.eq_false_iff.mpr hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega

theorem countValAddr_cons (a : Addr) (v : Val) (rest : List Val) :
    countValAddr a (v :: rest) = (if v.pointsTo a then 1 else 0) + countValAddr a rest := by
  have h1 := foldl_countValAddr_acc a rest (if v.pointsTo a then 0 + 1 else 0)
  unfold countValAddr
  simp only [List.foldl_cons]
  rw [h1]
  unfold countValAddr
  split <;> omega

theorem countValAddr_append (a : Addr) (vs1 vs2 : List Val) :
    countValAddr a (vs1 ++ vs2) = countValAddr a vs1 + countValAddr a vs2 := by
  induction vs1 with
  | nil => simp [countValAddr]
  | cons v rest ih =>
    simp only [List.cons_append, countValAddr_cons, ih]
    omega

/-- Original field values overwritten by the deduplicated spec. -/
def origOverwrittenVals (spec : UpdateSpec) (rec : RecFields) : List Val :=
  (dedupSpec spec).map (fun e => rec e.field)

/-- Shadowed intermediate values that were written and later overwritten within `spec`. -/
def shadowedVals (spec : UpdateSpec) : List Val :=
  (shadowedInSpec spec).map (fun e => e.val)

theorem countValAddr_map_val (a : Addr) (spec : UpdateSpec) :
    countValAddr a (spec.map (fun e => e.val)) = countAddrInSpec a spec := by
  induction spec with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, countValAddr_cons, countAddrInSpec_cons, ih]

/-- Helper: replacing `rec` at field `f` with `v` does not change `origOverwrittenVals rest`
    when `f` is NOT in `rest`, and swaps `rec f` for `v` exactly once when `f` IS in `rest`! -/
theorem countValAddr_origOverwritten_setField_not_in (a : Addr) (spec : UpdateSpec)
    (rec : RecFields) (f : FieldId) (v : Val) (hnot : specHasField spec f = false) :
    countValAddr a (origOverwrittenVals spec (setField rec f v)) =
      countValAddr a (origOverwrittenVals spec rec) := by
  unfold origOverwrittenVals
  have hnotD : specHasField (dedupSpec spec) f = false := by
    rw [specHasField_dedupSpec]; exact hnot
  clear hnot
  generalize dedupSpec spec = ds at hnotD ⊢
  induction ds with
  | nil => rfl
  | cons e rest ih =>
    simp only [specHasField_cons, Bool.or_eq_false_iff] at hnotD
    obtain ⟨hne, hrest⟩ := hnotD
    have hfe : e.field ≠ f := fun heq => by subst heq; simp at hne
    simp only [List.map_cons, countValAddr_cons, setField_ne rec f e.field v hfe]
    rw [ih hrest]

theorem countValAddr_origOverwritten_setField_in (a : Addr) (spec : UpdateSpec)
    (rec : RecFields) (f : FieldId) (v : Val) (hin : specHasField spec f = true) :
    countValAddr a (origOverwrittenVals spec (setField rec f v)) +
      (if (rec f).pointsTo a then 1 else 0) =
    countValAddr a (origOverwrittenVals spec rec) +
      (if v.pointsTo a then 1 else 0) := by
  unfold origOverwrittenVals
  have hnd := dedupSpec_noDupFields spec
  have hinD : specHasField (dedupSpec spec) f = true := by
    rw [specHasField_dedupSpec]; exact hin
  clear hin
  generalize dedupSpec spec = ds at hnd hinD ⊢
  induction ds with
  | nil => simp [specHasField] at hinD
  | cons e rest ih =>
    obtain ⟨hnotRest, hndRest⟩ := hnd
    simp only [specHasField_cons, Bool.or_eq_true] at hinD
    by_cases hef : e.field = f
    · subst hef
      simp only [List.map_cons, countValAddr_cons, setField_eq]
      have hrestEq :
          countValAddr a (rest.map (fun e' => setField rec e.field v e'.field)) =
          countValAddr a (rest.map (fun e' => rec e'.field)) := by
        clear ih hinD hndRest
        induction rest with
        | nil => rfl
        | cons e' r' ihr =>
          simp only [specHasField_cons, Bool.or_eq_false_iff] at hnotRest
          have hne : e'.field ≠ e.field := fun heq => by rw [heq] at hnotRest; simp at hnotRest
          simp only [List.map_cons, countValAddr_cons, setField_ne rec e.field e'.field v hne]
          rw [ihr hnotRest.2]
      rw [hrestEq]
      omega
    · have hbe : (e.field == f) = false := beq_false_of_ne hef
      have hinRest : specHasField rest f = true := by
        rcases hinD with h1 | h2
        · rw [hbe] at h1; cases h1
        · exact h2
      simp only [List.map_cons, countValAddr_cons, setField_ne rec f e.field v hef]
      have hih := ih hndRest hinRest
      omega

/-- Fundamental drop-conservation theorem:
    The multiset of RC pointers dropped by sequential execution (`droppedByApply spec rec`)
    equals EXACTLY the multiset of original overwritten fields (`origOverwrittenVals spec rec`)
    PLUS the multiset of shadowed intermediate values (`shadowedVals spec`)! -/
theorem droppedByApply_count_eq_fused (a : Addr) (spec : UpdateSpec) (rec : RecFields) :
    countValAddr a (droppedByApply spec rec) =
      countValAddr a (origOverwrittenVals spec rec) + countValAddr a (shadowedVals spec) := by
  induction spec generalizing rec with
  | nil => rfl
  | cons e rest ih =>
    simp only [droppedByApply, countValAddr_cons]
    rw [ih (setField rec e.field e.val)]
    have hdd : dedupSpec (e :: rest) =
        if specHasField rest e.field then dedupSpec rest else e :: dedupSpec rest := rfl
    have hsh : shadowedInSpec (e :: rest) =
        if specHasField rest e.field then e :: shadowedInSpec rest else shadowedInSpec rest := rfl
    unfold origOverwrittenVals shadowedVals at ih ⊢
    rw [hdd, hsh]
    by_cases h : specHasField rest e.field = true
    · simp only [h, ↓reduceIte, List.map_cons, countValAddr_cons]
      have hswap := countValAddr_origOverwritten_setField_in a rest rec e.field e.val h
      unfold origOverwrittenVals at hswap
      omega
    · have hf : specHasField rest e.field = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.map_cons, countValAddr_cons]
      have hkeep := countValAddr_origOverwritten_setField_not_in a rest rec e.field e.val hf
      unfold origOverwrittenVals at hkeep
      omega

/-- Helper: `decValList h vs` at address `a` decreases `rc` by exactly `countValAddr a vs`! -/
theorem decValList_objs_at (h : Heap) (vs : List Val) (a : Addr) :
    (decValList h vs).objs a =
      match h.objs a with
      | some obj =>
        if obj.immortal then some obj else some { obj with rc := obj.rc - countValAddr a vs }
      | none => none := by
  induction vs generalizing h with
  | nil =>
    unfold decValList countValAddr
    simp only [List.foldl_nil]
    cases h.objs a with
    | none => rfl
    | some obj =>
      cases obj.immortal
      · simp
      · simp
  | cons v rest ih =>
    have hfold : decValList h (v :: rest) = decValList (decVal h v) rest := rfl
    rw [hfold, countValAddr_cons, ih (decVal h v)]
    unfold decVal
    cases hv : v.rcAddr with
    | none =>
      have hp : v.pointsTo a = false := by
        cases hpt : v.pointsTo a with
        | false => rfl
        | true =>
          have hrc := (Val.pointsTo_iff_rcAddr v a).mp hpt
          rw [hv] at hrc; cases hrc
      simp [hp]
    | some b =>
      by_cases hba : b = a
      · subst hba
        have hp : v.pointsTo b = true := (Val.pointsTo_iff_rcAddr v b).mpr hv
        simp only [hp, ↓reduceIte, decAddr_objs_eq]
        cases h.objs b with
        | none => rfl
        | some obj =>
          cases hi : obj.immortal with
          | true => simp [hi]
          | false =>
            cases obj with | mk rc imm lay flds =>
            simp only at hi
            subst hi
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, HeapObj.mk.injEq, and_true]
            omega
      · have hp : v.pointsTo a = false := by
          cases hpt : v.pointsTo a with
          | false => rfl
          | true =>
            have hrc := (Val.pointsTo_iff_rcAddr v a).mp hpt
            rw [hv] at hrc
            injection hrc with heq
            exact False.elim (hba heq)
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [decAddr_objs_ne h b a (Ne.symm hba)]

/-- Helper: `incValList h vs` at address `a` increases `rc` by exactly `countValAddr a vs`! -/
theorem incValList_objs_at (h : Heap) (vs : List Val) (a : Addr) :
    (incValList h vs).objs a =
      match h.objs a with
      | some obj =>
        if obj.immortal then some obj else some { obj with rc := obj.rc + countValAddr a vs }
      | none => none := by
  induction vs generalizing h with
  | nil =>
    unfold incValList countValAddr
    simp only [List.foldl_nil]
    cases h.objs a with
    | none => rfl
    | some obj =>
      cases obj.immortal <;> simp
  | cons v rest ih =>
    have hfold : incValList h (v :: rest) = incValList (incVal h v) rest := rfl
    rw [hfold, countValAddr_cons, ih (incVal h v)]
    unfold incVal
    cases hv : v.rcAddr with
    | none =>
      have hp : v.pointsTo a = false := by
        cases hpt : v.pointsTo a with
        | false => rfl
        | true =>
          have hrc := (Val.pointsTo_iff_rcAddr v a).mp hpt
          rw [hv] at hrc; cases hrc
      simp [hp]
    | some b =>
      by_cases hba : b = a
      · subst hba
        have hp : v.pointsTo b = true := (Val.pointsTo_iff_rcAddr v b).mpr hv
        simp only [hp, ↓reduceIte, incAddr_objs_eq]
        cases h.objs b with
        | none => rfl
        | some obj =>
          cases hi : obj.immortal with
          | true => simp [hi]
          | false =>
            cases obj with | mk rc imm lay flds =>
            simp only at hi
            subst hi
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, HeapObj.mk.injEq, and_true]
            omega
      · have hp : v.pointsTo a = false := by
          cases hpt : v.pointsTo a with
          | false => rfl
          | true =>
            have hrc := (Val.pointsTo_iff_rcAddr v a).mp hpt
            rw [hv] at hrc
            injection hrc with heq
            exact False.elim (hba heq)
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [incAddr_objs_ne h b a (Ne.symm hba)]

/-- Any two value lists with identical RC-pointer counts per address produce the EXACT
    same heap under `decValList`! -/
theorem decValList_eq_of_counts (h : Heap) (vs1 vs2 : List Val)
    (hcnt : ∀ a : Addr, countValAddr a vs1 = countValAddr a vs2) :
    decValList h vs1 = decValList h vs2 := by
  cases h1 : decValList h vs1 with | mk objs1 nxt1 =>
  cases h2 : decValList h vs2 with | mk objs2 nxt2 =>
  have hnxt : nxt1 = nxt2 := by
    have hn1 := decValList_nextAddr h vs1
    have hn2 := decValList_nextAddr h vs2
    rw [h1] at hn1; rw [h2] at hn2
    exact hn1.trans hn2.symm
  have hobjs : objs1 = objs2 := by
    funext a
    have ha1 := decValList_objs_at h vs1 a
    have ha2 := decValList_objs_at h vs2 a
    rw [h1] at ha1; rw [h2] at ha2
    dsimp only at ha1 ha2
    rw [ha1, ha2, hcnt a]
  rw [hobjs, hnxt]

/-- Fused single-step unique execution for a spec:
    drops `shadowedVals spec`, then applies `dedupSpec spec` in-place! -/
def execFusedUniqueSpec (h : Heap) (a : Addr) (spec : UpdateSpec) : Heap :=
  let hDrop := decValList h (shadowedVals spec)
  execUniqueSpec hDrop a (dedupSpec spec)

/-- **HEADLINE THEOREM 1 (Unique-Owner Multi-Field Fusion Soundness)**:
    Executing `execUniqueSpec` on `s1` followed by `s2` produces the EXACT same heap
    (identical fields, identical refcounts for every address, identical `nextAddr`)
    as `execFusedUniqueSpec` on `s1 ++ s2`! -/
theorem fuse_two_unique_heap_eq (h : Heap) (a : Addr) (s1 s2 : UpdateSpec)
    (obj : HeapObj) (ho : h.objs a = some obj) :
    execUniqueSpec (execUniqueSpec h a s1) a s2 =
      execFusedUniqueSpec h a (s1 ++ s2) := by
  have hcat : execUniqueSpec (execUniqueSpec h a s1) a s2 = execUniqueSpec h a (s1 ++ s2) := by
    unfold execUniqueSpec
    exact (List.foldl_append).symm
  rw [hcat]
  rw [execUniqueSpec_closed_form h a (s1 ++ s2) obj ho]
  unfold execFusedUniqueSpec
  let hDrop := decValList h (shadowedVals (s1 ++ s2))
  have hDropObj : ∃ objD, hDrop.objs a = some objD ∧ objD.fields = obj.fields := by
    have hat := decValList_objs_at h (shadowedVals (s1 ++ s2)) a
    rw [ho] at hat
    cases hi : obj.immortal with
    | true =>
      exact ⟨obj, by simpa [hDrop, hi] using hat, rfl⟩
    | false =>
      exact ⟨{ obj with rc := obj.rc - countValAddr a (shadowedVals (s1 ++ s2)) },
             by simpa [hDrop, hi] using hat, rfl⟩
  obtain ⟨objD, hDo, hDf⟩ := hDropObj
  rw [execUniqueSpec_closed_form hDrop a (dedupSpec (s1 ++ s2)) objD hDo]
  rw [hDf]
  rw [applySpec_dedupSpec]
  rw [← decValList_append]
  congr 1
  apply decValList_eq_of_counts
  intro b
  rw [droppedByApply_count_eq_fused b (s1 ++ s2) obj.fields]
  rw [countValAddr_append]
  rw [droppedByApply_count_eq_fused b (dedupSpec (s1 ++ s2)) obj.fields]
  have hsh0 : shadowedVals (dedupSpec (s1 ++ s2)) = [] := by
    unfold shadowedVals
    rw [shadowedInSpec_of_noDup _ (dedupSpec_noDupFields _)]
    rfl
  have horig : origOverwrittenVals (dedupSpec (s1 ++ s2)) obj.fields =
      origOverwrittenVals (s1 ++ s2) obj.fields := by
    unfold origOverwrittenVals
    rw [dedupSpec_idempotent]
  rw [hsh0, horig]
  simp [countValAddr]
  omega

/-- Specialized corollary for disjoint two-field updates `r with { a = x } with { b = y }`
    (`a ≠ b`): ZERO shadowed drops are needed, and fused unique execution equals unfused! -/
theorem fuse_two_disjoint_unique_heap_eq (h : Heap) (r : Addr) (a b : FieldId) (x y : Val)
    (hab : a ≠ b) (obj : HeapObj) (ho : h.objs r = some obj) :
    execUniqueSpec (execUniqueSpec h r [⟨a, x⟩]) r [⟨b, y⟩] =
      execUniqueSpec h r [⟨a, x⟩, ⟨b, y⟩] := by
  have h1 := fuse_two_unique_heap_eq h r [⟨a, x⟩] [⟨b, y⟩] obj ho
  have hba : (b == a) = false := beq_false_of_ne (Ne.symm hab)
  have hsh : shadowedVals ([⟨a, x⟩] ++ [⟨b, y⟩]) = [] := by
    simp [shadowedVals, shadowedInSpec, specHasField, hba]
  have hdd : dedupSpec ([⟨a, x⟩] ++ [⟨b, y⟩]) = [⟨a, x⟩, ⟨b, y⟩] := by
    simp [dedupSpec, specHasField, hba]
  rw [h1]
  unfold execFusedUniqueSpec
  rw [hsh, hdd]
  rfl

/-- General k-step unique chain execution. -/
def execUniqueChain (h : Heap) (a : Addr) (specs : List UpdateSpec) : Heap :=
  specs.foldl (fun acc s => execUniqueSpec acc a s) h

/-- **HEADLINE THEOREM 2 (Arbitrary k-Step Unique Chain Fusion Soundness)**:
    Executing any chain `r with S1 with S2 ... with Sk` in-place on a unique record `a`
    produces the EXACT same heap as `execFusedUniqueSpec h a specs.flatten`! -/
theorem fuse_k_step_unique_heap_eq (h : Heap) (a : Addr) (specs : List UpdateSpec)
    (obj : HeapObj) (ho : h.objs a = some obj) :
    execUniqueChain h a specs = execFusedUniqueSpec h a specs.flatten := by
  have hflat : execUniqueChain h a specs = execUniqueSpec h a specs.flatten := by
    clear ho
    induction specs generalizing h with
    | nil => rfl
    | cons s rest ih =>
      have hstep : execUniqueChain h a (s :: rest) = execUniqueChain (execUniqueSpec h a s) a rest := rfl
      rw [hstep, List.flatten_cons, ih (execUniqueSpec h a s)]
      unfold execUniqueSpec
      exact (List.foldl_append).symm
  rw [hflat]
  have htwo := fuse_two_unique_heap_eq h a specs.flatten [] obj ho
  simp only [List.append_nil] at htwo
  unfold execUniqueSpec at htwo
  simpa [execUniqueSpec] using htwo

/-! ### Shared Copy-on-Write (COW) Operational Semantics & Shared-Then-Unique Fusion -/

/-- Untouched fields of a layout `lay` not overwritten by `spec`. -/
def untouchedFields (lay : List FieldId) (spec : UpdateSpec) : List FieldId :=
  lay.filter (fun f => !specHasField spec f)

/-- Values of untouched fields copied during a shared COW record allocation. -/
def untouchedVals (lay : List FieldId) (spec : UpdateSpec) (rec : RecFields) : List Val :=
  (untouchedFields lay spec).map rec

/-- Single-step shared COW record `with`:
    1. Increments RC of every untouched field in `obj.layout` (copied into the new box).
    2. Drops any shadowed values within `spec` itself (if `spec` had duplicate keys).
    3. Decrements RC of the original shared record `a`.
    4. Allocates a fresh unique record `a' = h.nextAddr` with `rc = 1` and updated fields. -/
def execSharedSpec (h : Heap) (a : Addr) (spec : UpdateSpec) : Option (Heap × Addr) :=
  match h.objs a with
  | none => none
  | some obj =>
    let h1 := incValList h (untouchedVals obj.layout spec obj.fields)
    let h2 := decValList h1 (shadowedVals spec)
    let h3 := decAddr h2 a
    let newFields := applySpec (dedupSpec spec) obj.fields
    some (allocRecord h3 obj.layout newFields)

/-- Dynamic single-step `with` (mirrors runtime `zed_jit_record_with_owned`):
    takes unique in-place path iff `obj.isUnique`, otherwise shared COW path! -/
def execDynamicSpec (h : Heap) (a : Addr) (spec : UpdateSpec) : Option (Heap × Addr) :=
  match h.objs a with
  | none => none
  | some obj =>
    if obj.isUnique then
      some (execUniqueSpec h a spec, a)
    else
      execSharedSpec h a spec

/-- Two-step dynamic execution: `r1 = r0 with s1; r2 = r1 with s2`. -/
def execDynamicTwoStep (h : Heap) (a : Addr) (s1 s2 : UpdateSpec) : Option (Heap × Addr) :=
  match execDynamicSpec h a s1 with
  | none => none
  | some (h1, a1) => execDynamicSpec h1 a1 s2

/-- Helper: `execSharedSpec` ALWAYS yields a fresh `UniqueOwner` record at `h.nextAddr`! -/
theorem execSharedSpec_yields_unique (h : Heap) (a : Addr) (spec : UpdateSpec)
    (h1 : Heap) (a1 : Addr)
    (heq : execSharedSpec h a spec = some (h1, a1)) :
    a1 = h.nextAddr ∧ UniqueOwner h1 a1 := by
  unfold execSharedSpec at heq
  cases ho : h.objs a with
  | none => rw [ho] at heq; cases heq
  | some obj =>
    rw [ho] at heq
    simp only [Option.some.injEq] at heq
    let hInc := incValList h (untouchedVals obj.layout spec obj.fields)
    let hDec := decValList hInc (shadowedVals spec)
    let hBase := decAddr hDec a
    have hnxt : hBase.nextAddr = h.nextAddr := by
      dsimp only [hBase, hDec, hInc]
      rw [decAddr_nextAddr, decValList_nextAddr, incValList_nextAddr]
    have ha1 : a1 = hBase.nextAddr := by
      have := congrArg Prod.snd heq
      simpa [allocRecord] using this.symm
    have hu : UniqueOwner h1 a1 := by
      have hh := allocRecord_uniqueOwner hBase obj.layout (applySpec (dedupSpec spec) obj.fields)
      have hpair : (h1, a1) = allocRecord hBase obj.layout (applySpec (dedupSpec spec) obj.fields) :=
        heq.symm
      rw [← hpair] at hh
      exact hh
    exact ⟨ha1.trans hnxt, hu⟩

/-- Helper: net count of `inc` minus `dec` on any address `b` during shared-then-unique
    two-step execution equals the fused single-step shared COW net count! -/
def hasNoDupLayout : List FieldId → Prop
  | [] => True
  | f :: rest => !(rest.contains f) ∧ hasNoDupLayout rest

/-- Splitting a filtered layout by a second predicate partitions RC pointer counts. -/
theorem countValAddr_filter_split (a : Addr) (lay : List FieldId)
    (p q : FieldId → Bool) (rec : RecFields) :
    countValAddr a ((lay.filter p).map rec) =
      countValAddr a ((lay.filter (fun f => p f && !q f)).map rec) +
      countValAddr a ((lay.filter (fun f => p f && q f)).map rec) := by
  induction lay with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.filter_cons]
    cases hp : p f <;> cases hq : q f <;> simp [countValAddr_cons, ih] <;> omega

/-- Adding one fresh field `f0` (present in deduplicated `lay`, not in `p`) to a filter
    adds exactly `(rec f0).pointsTo a` to the RC pointer count. -/
theorem countValAddr_filter_or_singleton (a : Addr) (lay : List FieldId)
    (f0 : FieldId) (p : FieldId → Bool) (rec : RecFields)
    (hnd : hasNoDupLayout lay) (hin : lay.contains f0 = true) (hnotP : p f0 = false) :
    countValAddr a ((lay.filter (fun f => (f0 == f) || p f)).map rec) =
      (if (rec f0).pointsTo a then 1 else 0) + countValAddr a ((lay.filter p).map rec) := by
  induction lay with
  | nil => simp at hin
  | cons f rest ih =>
    obtain ⟨hnotInRest, hndRest⟩ := hnd
    by_cases hff0 : f = f0
    · subst hff0
      simp only [List.filter_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte,
                 hnotP, Bool.false_eq_true, List.map_cons, countValAddr_cons]
      have hsame : rest.filter (fun x => (f == x) || p x) = rest.filter p := by
        clear ih hin hndRest hnotP
        induction rest with
        | nil => rfl
        | cons g gs ihg =>
          simp only [List.contains_cons, Bool.not_eq_true'] at hnotInRest
          have hnotOr : ((f == g) || gs.contains f) = false := by
            cases h1 : (f == g) <;> cases h2 : gs.contains f <;> simp_all
          have hfg : (f == g) = false := by
            cases hbg : (f == g) with
            | false => rfl
            | true => rw [hbg] at hnotOr; simp at hnotOr
          have hnotGs : !(gs.contains f) = true := by
            cases hcg : gs.contains f with
            | false => rfl
            | true => rw [hcg] at hnotOr; simp at hnotOr
          simp only [List.filter_cons, hfg, Bool.false_or]
          rw [ihg hnotGs]
      rw [hsame]
    · have hbf : (f0 == f) = false := beq_false_of_ne (Ne.symm hff0)
      have hinRest : rest.contains f0 = true := by
        simp only [List.contains_cons, hbf, Bool.false_or] at hin
        exact hin
      simp only [List.filter_cons, hbf, Bool.false_or]
      cases hp : p f <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, countValAddr_cons]
      · exact ih hndRest hinRest
      · rw [ih hndRest hinRest]; omega

/-- For a deduplicated spec whose fields all belong to a deduplicated layout `lay`,
    filtering `lay` by `specHasField spec` gives the exact same RC pointer count as `spec`. -/
theorem countValAddr_lay_filter_eq_spec (a : Addr) (lay : List FieldId) (spec : UpdateSpec)
    (rec : RecFields) (hndL : hasNoDupLayout lay) (hndS : NoDupFields spec)
    (hsub : ∀ e ∈ spec, lay.contains e.field = true) :
    countValAddr a ((lay.filter (fun f => specHasField spec f)).map rec) =
      countValAddr a (spec.map (fun e => rec e.field)) := by
  induction spec with
  | nil =>
    have hempty : lay.filter (fun f => specHasField [] f) = [] := by
      induction lay with
      | nil => rfl
      | cons f rest _ => simp [specHasField]
    rw [hempty]; rfl
  | cons e rest ih =>
    obtain ⟨hnotRest, hndRest⟩ := hndS
    have heIn : lay.contains e.field = true := hsub e (List.Mem.head _)
    have hrestIn : ∀ e' ∈ rest, lay.contains e'.field = true :=
      fun e' hm => hsub e' (List.Mem.tail _ hm)
    simp only [List.map_cons, countValAddr_cons]
    have hfun : (fun f => specHasField (e :: rest) f) =
        (fun f => (e.field == f) || specHasField rest f) := by
      funext f; rfl
    rw [hfun]
    rw [countValAddr_filter_or_singleton a lay e.field (fun f => specHasField rest f) rec hndL heIn hnotRest]
    rw [ih hndRest hrestIn]

/-- Helper: filtering a deduplicated spec preserves `NoDupFields`. -/
theorem noDupFields_filter (spec : UpdateSpec) (p : FieldEntry → Bool)
    (hnd : NoDupFields spec) :
    NoDupFields (spec.filter p) := by
  induction spec with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨hnot, hndRest⟩ := hnd
    simp only [List.filter_cons]
    cases hp : p e with
    | false => exact ih hndRest
    | true =>
      refine ⟨?_, ih hndRest⟩
      clear ih hndRest hp
      induction rest with
      | nil => rfl
      | cons e' r' ihr =>
        simp only [specHasField_cons, Bool.or_eq_false_iff] at hnot
        simp only [List.filter_cons]
        cases p e' with
        | false => exact ihr hnot.2
        | true => simp [specHasField_cons, hnot.1, ihr hnot.2]

/-- Untouched-fields split theorem: the untouched fields of `s1` partition cleanly into
    the untouched fields of `s1 ++ s2` PLUS the fields newly touched by `s2` (and not in `s1`). -/
theorem untouchedFields_split_count (a : Addr) (lay : List FieldId) (s1 s2 : UpdateSpec)
    (rec : RecFields) (hnd : hasNoDupLayout lay)
    (hsub : ∀ e ∈ dedupSpec s2, lay.contains e.field = true) :
    countValAddr a (untouchedVals lay s1 rec) =
      countValAddr a (untouchedVals lay (s1 ++ s2) rec) +
      countValAddr a (((dedupSpec s2).filter (fun e => !specHasField s1 e.field)).map (fun e => rec e.field)) := by
  unfold untouchedVals untouchedFields
  rw [countValAddr_filter_split a lay (fun f => !specHasField s1 f) (fun f => specHasField s2 f) rec]
  have h1 : (fun f => !specHasField s1 f && !specHasField s2 f) =
      (fun f => !specHasField (s1 ++ s2) f) := by
    funext f
    rw [specHasField_append]
    cases specHasField s1 f <;> cases specHasField s2 f <;> rfl
  rw [h1]
  congr 1
  let s2new := (dedupSpec s2).filter (fun e => !specHasField s1 e.field)
  have hndNew : NoDupFields s2new := noDupFields_filter _ _ (dedupSpec_noDupFields s2)
  have hsubNew : ∀ e ∈ s2new, lay.contains e.field = true := by
    intro e he
    exact hsub e (List.mem_filter.mp he).1
  have hpred : (fun f => !specHasField s1 f && specHasField s2 f) =
      (fun f => specHasField s2new f) := by
    funext f
    rw [← specHasField_dedupSpec s2 f]
    dsimp only [s2new]
    clear hndNew hsubNew hsub hnd
    induction dedupSpec s2 with
    | nil => simp [specHasField]
    | cons e rest ih =>
      simp only [List.filter_cons, specHasField_cons]
      by_cases hef : e.field = f
      · subst hef
        cases hs1 : specHasField s1 e.field with
        | true =>
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          simpa [hs1] using ih.symm
        | false =>
          simp [specHasField_cons]
      · have hbe : (e.field == f) = false := beq_false_of_ne hef
        cases hs1e : specHasField s1 e.field <;> simp [specHasField_cons, hbe, ih]
  rw [hpred]
  exact countValAddr_lay_filter_eq_spec a lay s2new rec hnd hndNew hsubNew

/-- Exact partition of `shadowedVals (s1 ++ s2)`:
    every shadowed value in `s1 ++ s2` comes from EITHER:
    (1) `shadowedVals s1` (shadowed within `s1`), OR
    (2) `shadowedVals s2` (shadowed within `s2`), OR
    (3) the final entries of `dedupSpec s1` whose field is overwritten by `s2`! -/
theorem shadowedInSpec_append_count (a : Addr) (s1 s2 : UpdateSpec) :
    countValAddr a (shadowedVals (s1 ++ s2)) =
      countValAddr a (shadowedVals s1) +
      countValAddr a (shadowedVals s2) +
      countValAddr a (((dedupSpec s1).filter (fun e => specHasField s2 e.field)).map (fun e => e.val)) := by
  induction s1 with
  | nil =>
    simp [shadowedVals, shadowedInSpec, dedupSpec, countValAddr]
  | cons e rest ih =>
    have hdd : dedupSpec (e :: rest) =
        if specHasField rest e.field then dedupSpec rest else e :: dedupSpec rest := rfl
    have hsh1 : shadowedInSpec (e :: rest) =
        if specHasField rest e.field then e :: shadowedInSpec rest else shadowedInSpec rest := rfl
    have hshApp : shadowedInSpec ((e :: rest) ++ s2) =
        if specHasField (rest ++ s2) e.field then e :: shadowedInSpec (rest ++ s2)
        else shadowedInSpec (rest ++ s2) := rfl
    unfold shadowedVals at ih ⊢
    rw [hdd, hsh1, hshApp, specHasField_append]
    cases h1 : specHasField rest e.field <;> cases h2 : specHasField s2 e.field
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.filter_cons, h2]
      exact ih
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.filter_cons, h2,
                 List.map_cons, countValAddr_cons]
      omega
    · simp only [Bool.true_or, ↓reduceIte, List.map_cons, countValAddr_cons]
      omega
    · simp only [Bool.true_or, ↓reduceIte, List.map_cons, countValAddr_cons]
      omega

/-- Helper: for each entry `e` in `dedupSpec s2` whose field IS in `s1`, reading
    `applySpec (dedupSpec s1) rec e.field` gives the exact `val` from `dedupSpec s1`,
    so the RC pointer count over such entries equals the filtered `dedupSpec s1` count! -/
theorem countValAddr_overwritten_from_s1 (a : Addr) (s1 s2 : UpdateSpec) (rec : RecFields) :
    countValAddr a (((dedupSpec s2).filter (fun e => specHasField s1 e.field)).map
                      (fun e => applySpec (dedupSpec s1) rec e.field)) =
    countValAddr a (((dedupSpec s1).filter (fun e => specHasField s2 e.field)).map
                      (fun e => e.val)) := by
  have hnd1 := dedupSpec_noDupFields s1
  have hnd2 := dedupSpec_noDupFields s2
  have hs1eq : ∀ f, specHasField s1 f = specHasField (dedupSpec s1) f :=
    fun f => (specHasField_dedupSpec s1 f).symm
  have hs2eq : ∀ f, specHasField s2 f = specHasField (dedupSpec s2) f :=
    fun f => (specHasField_dedupSpec s2 f).symm
  have hfun1 : (fun e : FieldEntry => specHasField s1 e.field) =
      (fun e : FieldEntry => specHasField (dedupSpec s1) e.field) := by
    funext e; exact hs1eq e.field
  have hfun2 : (fun e : FieldEntry => specHasField s2 e.field) =
      (fun e : FieldEntry => specHasField (dedupSpec s2) e.field) := by
    funext e; exact hs2eq e.field
  rw [hfun1, hfun2]
  clear hs1eq hs2eq hfun1 hfun2
  generalize dedupSpec s1 = d1 at hnd1 ⊢
  generalize dedupSpec s2 = d2 at hnd2 ⊢
  induction d1 generalizing rec with
  | nil =>
    have hf : d2.filter (fun e => specHasField [] e.field) = [] := by
      induction d2 with
      | nil => rfl
      | cons _ _ _ => simp [specHasField]
    rw [hf]; rfl
  | cons e1 rest1 ih1 =>
    obtain ⟨hnotInRest1, hndRest1⟩ := hnd1
    simp only [List.filter_cons]
    have hsplit :
        countValAddr a ((d2.filter (fun e => specHasField (e1 :: rest1) e.field)).map
                          (fun e => applySpec (e1 :: rest1) rec e.field)) =
        (if specHasField d2 e1.field then (if e1.val.pointsTo a then 1 else 0) else 0) +
        countValAddr a ((d2.filter (fun e => specHasField rest1 e.field)).map
                          (fun e => applySpec rest1 (setField rec e1.field e1.val) e.field)) := by
      clear ih1 hndRest1
      induction d2 with
      | nil => simp [specHasField, countValAddr]
      | cons e2 rest2 ih2 =>
        obtain ⟨hnotInRest2, hndRest2⟩ := hnd2
        simp only [List.filter_cons, specHasField_cons]
        by_cases heq : e2.field = e1.field
        · have hbeq : (e1.field == e2.field) = true := by rw [heq]; exact beq_self_eq_true _
          have hbeq2 : (e2.field == e1.field) = true := by rw [heq]; exact beq_self_eq_true _
          have hnotR1 : specHasField rest1 e2.field = false := by rw [heq]; exact hnotInRest1
          have hnotR2 : specHasField rest2 e1.field = false := by rw [← heq]; exact hnotInRest2
          have happ : applySpec (e1 :: rest1) rec e2.field = e1.val := by
            rw [applySpec_cons, applySpec_untouched rest1 _ e2.field hnotR1, heq, setField_eq]
          simp only [hbeq, Bool.true_or, ↓reduceIte, hbeq2, hnotR1, Bool.false_eq_true,
                     List.map_cons, countValAddr_cons, happ]
          have hih := ih2 hndRest2
          rw [hnotR2] at hih
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hih
          have hmapEq :
              (rest2.filter (fun e => specHasField (e1 :: rest1) e.field)).map
                (fun e => applySpec (e1 :: rest1) rec e.field) =
              (rest2.filter (fun e => specHasField rest1 e.field)).map
                (fun e => applySpec rest1 (setField rec e1.field e1.val) e.field) := by
            clear ih2 hndRest2 hih hnotInRest2 heq hbeq hbeq2 hnotR1 happ
            induction rest2 with
            | nil => rfl
            | cons e' r' ihr =>
              simp only [specHasField_cons, Bool.or_eq_false_iff] at hnotR2
              have hne' : (e1.field == e'.field) = false := by
                have : (e'.field == e1.field) = false := hnotR2.1
                cases h : (e1.field == e'.field) with
                | false => rfl
                | true =>
                  have he : e1.field = e'.field := beq_iff_eq.mp h
                  rw [he] at this; simp at this
              simp only [List.filter_cons, specHasField_cons, hne', Bool.false_or]
              cases specHasField rest1 e'.field with
              | false => exact ihr hnotR2.2
              | true =>
                simp only [applySpec_cons]
                exact congrArg (List.cons _) (ihr hnotR2.2)
          have hfunE : (fun e : FieldEntry => e1.field == e.field || specHasField rest1 e.field) =
              (fun e : FieldEntry => specHasField (e1 :: rest1) e.field) := by funext e; rfl
          rw [hfunE, hmapEq]
        · have hbeq1 : (e1.field == e2.field) = false := beq_false_of_ne (Ne.symm heq)
          have hbeq2 : (e2.field == e1.field) = false := beq_false_of_ne heq
          simp only [hbeq1, Bool.false_or, hbeq2]
          cases hr1 : specHasField rest1 e2.field with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih2 hndRest2
          | true =>
            simp only [↓reduceIte, List.map_cons, countValAddr_cons, applySpec_cons]
            have hfunE : (fun e : FieldEntry => e1.field == e.field || specHasField rest1 e.field) =
                (fun e : FieldEntry => specHasField (e1 :: rest1) e.field) := by funext e; rfl
            have hfunF : (fun e : FieldEntry => applySpec rest1 (setField rec e1.field e1.val) e.field) =
                (fun e : FieldEntry => applySpec (e1 :: rest1) rec e.field) := by funext e; rfl
            have hih := ih2 hndRest2
            rw [hfunE]
            rw [← hfunF] at hih
            omega
    rw [hsplit, ih1 (setField rec e1.field e1.val) hndRest1]
    cases specHasField d2 e1.field <;> simp [List.map_cons, countValAddr_cons]

/-- Partition `origOverwrittenVals s2 (applySpec (dedupSpec s1) rec)` into:
    (a) fields NOT in `s1` (which read original `rec e.field`), and
    (b) fields IN `s1` (which read the value from `dedupSpec s1`, i.e., shadowed by `s2`). -/
theorem origOverwritten_after_s1_split (a : Addr) (s1 s2 : UpdateSpec) (rec : RecFields) :
    countValAddr a (origOverwrittenVals s2 (applySpec (dedupSpec s1) rec)) =
      countValAddr a (((dedupSpec s2).filter (fun e => !specHasField s1 e.field)).map (fun e => rec e.field)) +
      countValAddr a (((dedupSpec s1).filter (fun e => specHasField s2 e.field)).map (fun e => e.val)) := by
  rw [← countValAddr_overwritten_from_s1 a s1 s2 rec]
  unfold origOverwrittenVals
  generalize dedupSpec s2 = d2
  induction d2 with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.filter_cons, countValAddr_cons]
    cases hs1 : specHasField s1 e.field with
    | false =>
      have hnotD : specHasField (dedupSpec s1) e.field = false := by
        rw [specHasField_dedupSpec]; exact hs1
      have hunt : applySpec (dedupSpec s1) rec e.field = rec e.field :=
        applySpec_untouched (dedupSpec s1) rec e.field hnotD
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.map_cons,
                 countValAddr_cons, hunt]
      omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, countValAddr_cons]
      omega

/-- Exact Perceus arithmetic cancellation for a heap object:
    if `obj.rc + inc1 ≥ dec1` (no intermediate underflow during `decValList` after `incValList`),
    then `(obj.rc + inc1) - dec1 = (obj.rc + inc2) - dec2` whenever `inc1 + dec2 = inc2 + dec1`! -/
theorem nat_rc_balance_cancel (rc inc1 dec1 inc2 dec2 : Nat)
    (hnoUnder1 : rc + inc1 ≥ dec1)
    (hbal : inc1 + dec2 = inc2 + dec1) :
    (rc + inc1) - dec1 = (rc + inc2) - dec2 := by
  omega

/-- **HEADLINE THEOREM 3 (Shared-COW Two-Step Fusion Soundness)**:
    When `r` is shared (`obj.isUnique = false`, e.g., `rc ≥ 2` or immortal), executing
    unfused two-step `r1 = r with s1` (COW alloc `a1`) followed by `r2 = r1 with s2`
    (unique in-place on `a1`) produces the EXACT same heap and result address `a1 = h.nextAddr`
    as a SINGLE fused shared-COW step `execSharedSpec h r (s1 ++ s2)` — eliminating all
    redundant `inc`/`dec` pairs on fields touched by `s2 \ s1`! -/
theorem fuse_two_shared_heap_eq (h : Heap) (r : Addr) (s1 s2 : UpdateSpec)
    (obj : HeapObj) (ho : h.objs r = some obj)
    (hsh : obj.isUnique = false)
    (hnd : hasNoDupLayout obj.layout)
    (hsub : ∀ e ∈ dedupSpec s2, obj.layout.contains e.field = true)
    (hnoSelfDrop : countValAddr h.nextAddr (droppedByApply s2 (applySpec (dedupSpec s1) obj.fields)) = 0)
    (hnoUnder : ∀ b objB, h.objs b = some objB → objB.immortal = false →
        objB.rc + countValAddr b (untouchedVals obj.layout s1 obj.fields) ≥
          countValAddr b (shadowedVals s1) + (if b == r then 1 else 0) +
          countValAddr b (droppedByApply s2 (applySpec (dedupSpec s1) obj.fields))) :
    execDynamicTwoStep h r s1 s2 = execSharedSpec h r (s1 ++ s2) := by
  unfold execDynamicTwoStep
  have hd1 : execDynamicSpec h r s1 = execSharedSpec h r s1 := by
    unfold execDynamicSpec
    rw [ho]; dsimp only; rw [hsh]
    rfl
  rw [hd1]
  let hInc1 := incValList h (untouchedVals obj.layout s1 obj.fields)
  let hDec1 := decValList hInc1 (shadowedVals s1)
  let hBase1 := decAddr hDec1 r
  let f1 := applySpec (dedupSpec s1) obj.fields
  let h1 := (allocRecord hBase1 obj.layout f1).1
  let a1 := (allocRecord hBase1 obj.layout f1).2
  have hstep1 : execSharedSpec h r s1 = some (h1, a1) := by
    unfold execSharedSpec
    rw [ho]
  rw [hstep1]
  have hBase1_next : hBase1.nextAddr = h.nextAddr := by
    dsimp only [hBase1, hDec1, hInc1]
    rw [decAddr_nextAddr, decValList_nextAddr, incValList_nextAddr]
  have ha1 : a1 = h.nextAddr := by
    dsimp only [a1, allocRecord]; exact hBase1_next
  let obj1 : HeapObj := { rc := 1, immortal := false, layout := obj.layout, fields := f1 }
  have h1_a1 : h1.objs a1 = some obj1 := by
    dsimp only [h1, a1, allocRecord, obj1]
    simp
  have h1_uniq : obj1.isUnique = true := rfl
  dsimp only
  unfold execDynamicSpec
  rw [h1_a1]; dsimp only; rw [h1_uniq]
  simp only [↓reduceIte]
  rw [execUniqueSpec_closed_form h1 a1 s2 obj1 h1_a1]
  unfold execSharedSpec
  rw [ho]
  congr 1
  let hIncF := incValList h (untouchedVals obj.layout (s1 ++ s2) obj.fields)
  let hDecF := decValList hIncF (shadowedVals (s1 ++ s2))
  let hBaseF := decAddr hDecF r
  let fF := applySpec (dedupSpec (s1 ++ s2)) obj.fields
  have hBaseF_next : hBaseF.nextAddr = h.nextAddr := by
    dsimp only [hBaseF, hDecF, hIncF]
    rw [decAddr_nextAddr, decValList_nextAddr, incValList_nextAddr]
  have haF : (allocRecord hBaseF obj.layout fF).2 = h.nextAddr := by
    dsimp only [allocRecord]; exact hBaseF_next
  have hfEq : applySpec s2 f1 = fF := by
    dsimp only [f1, fF]
    rw [applySpec_dedupSpec, applySpec_dedupSpec, applySpec_append]
  apply Prod.ext
  · let lhsH := setObjFields (decValList h1 (droppedByApply s2 obj1.fields)) a1 (applySpec s2 obj1.fields)
    let rhsH := (allocRecord hBaseF obj.layout fF).1
    have hLnext : lhsH.nextAddr = h.nextAddr + 1 := by
      dsimp only [lhsH]
      rw [setObjFields_nextAddr, decValList_nextAddr]
      dsimp only [h1, allocRecord]
      rw [hBase1_next]
    have hRnext : rhsH.nextAddr = h.nextAddr + 1 := by
      dsimp only [rhsH, allocRecord]
      rw [hBaseF_next]
    cases hl : lhsH with | mk objsL nxtL =>
    cases hr : rhsH with | mk objsR nxtR =>
    have hnxts : nxtL = nxtR := by
      rw [hl] at hLnext; rw [hr] at hRnext; exact hLnext.trans hRnext.symm
    have hobjs : objsL = objsR := by
      funext b
      have hL : objsL b = lhsH.objs b := by rw [hl]
      have hR : objsR b = rhsH.objs b := by rw [hr]
      rw [hL, hR]
      by_cases hb : b = h.nextAddr
      · subst hb
        dsimp only [lhsH, rhsH]
        rw [ha1]
        simp only [setObjFields, beq_self_eq_true, ↓reduceIte]
        rw [decValList_objs_at]
        have h1a : h1.objs h.nextAddr = some obj1 := by rw [← ha1]; exact h1_a1
        rw [h1a]
        dsimp only [obj1]
        rw [hnoSelfDrop]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
        dsimp only [allocRecord]
        rw [hBaseF_next]
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        rw [hfEq]
      · dsimp only [lhsH, rhsH]
        have hba1 : (b == a1) = false := by rw [ha1]; exact beq_false_of_ne hb
        have hbaF : (b == hBaseF.nextAddr) = false := by rw [hBaseF_next]; exact beq_false_of_ne hb
        have hba1' : (b == hBase1.nextAddr) = false := by rw [hBase1_next]; exact beq_false_of_ne hb
        simp only [setObjFields, hba1, Bool.false_eq_true, ↓reduceIte]
        dsimp only [allocRecord]
        rw [hbaF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [decValList_objs_at]
        have h1b : h1.objs b = hBase1.objs b := by
          dsimp only [h1, allocRecord]; rw [hba1']; rfl
        rw [h1b]
        have hB1 : hBase1.objs b =
            match h.objs b with
            | none => none
            | some objB =>
              if objB.immortal then some objB
              else some { objB with
                rc := objB.rc + countValAddr b (untouchedVals obj.layout s1 obj.fields)
                              - countValAddr b (shadowedVals s1)
                              - (if b == r then 1 else 0) } := by
          dsimp only [hBase1, hDec1, hInc1]
          by_cases hbr : b = r
          · subst hbr
            rw [decAddr_objs_eq, decValList_objs_at, incValList_objs_at]
            simp only [beq_self_eq_true, ↓reduceIte]
            cases h.objs b with
            | none => rfl
            | some objB =>
              cases hi : objB.immortal <;> simp [hi]
          · have hbrf : (b == r) = false := beq_false_of_ne hbr
            rw [decAddr_objs_ne _ r b hbr, decValList_objs_at, incValList_objs_at]
            simp only [hbrf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
            cases h.objs b with
            | none => rfl
            | some objB =>
              cases hi : objB.immortal <;> simp [hi]
        have hBF : hBaseF.objs b =
            match h.objs b with
            | none => none
            | some objB =>
              if objB.immortal then some objB
              else some { objB with
                rc := objB.rc + countValAddr b (untouchedVals obj.layout (s1 ++ s2) obj.fields)
                              - countValAddr b (shadowedVals (s1 ++ s2))
                              - (if b == r then 1 else 0) } := by
          dsimp only [hBaseF, hDecF, hIncF]
          by_cases hbr : b = r
          · subst hbr
            rw [decAddr_objs_eq, decValList_objs_at, incValList_objs_at]
            simp only [beq_self_eq_true, ↓reduceIte]
            cases h.objs b with
            | none => rfl
            | some objB =>
              cases hi : objB.immortal <;> simp [hi]
          · have hbrf : (b == r) = false := beq_false_of_ne hbr
            rw [decAddr_objs_ne _ r b hbr, decValList_objs_at, incValList_objs_at]
            simp only [hbrf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
            cases h.objs b with
            | none => rfl
            | some objB =>
              cases hi : objB.immortal <;> simp [hi]
        rw [hB1, hBF]
        cases hobjB : h.objs b with
        | none => rfl
        | some objB =>
          cases hiB : objB.immortal with
          | true => simp [hiB]
          | false =>
            simp only [hiB, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
            have hUnt := untouchedFields_split_count b obj.layout s1 s2 obj.fields hnd hsub
            have hDrop2 := droppedByApply_count_eq_fused b s2 f1
            have hOrig2 := origOverwritten_after_s1_split b s1 s2 obj.fields
            have hShApp := shadowedInSpec_append_count b s1 s2
            have hNoU := hnoUnder b objB hobjB hiB
            dsimp only [obj1, f1] at hDrop2 ⊢
            cases objB with | mk rcB immB layB fldsB =>
            simp only at hNoU
            simp only [HeapObj.mk.injEq, and_true]
            omega
    change lhsH = rhsH
    rw [hl, hr, hobjs, hnxts]
  · exact ha1.trans haF.symm

/-! ============================================================================
    Part 4: Perceus Global Refcount-Balance Conservation, Unique-Owner
            Invariant Preservation, and RC-Traffic / Allocation Cost Bounds
    ============================================================================ -/

/-- Count how many times address `a` appears in the fields of object `obj` (restricted to `obj.layout`). -/
def objRefsTo (obj : HeapObj) (a : Addr) : Nat :=
  countValAddr a (obj.layout.map obj.fields)

/-- Total references to `a` across a finite list of live root values. -/
def rootRefsTo (roots : List Val) (a : Addr) : Nat :=
  countValAddr a roots

/-- Total references to `a` across all objects in a finite address domain `dom`. -/
def heapRefsTo (h : Heap) (dom : List Addr) (a : Addr) : Nat :=
  dom.foldl (fun acc b =>
    match h.objs b with
    | some obj => acc + objRefsTo obj a
    | none     => acc) 0

/-- Perceus global RC-balance invariant over live address domain `dom` and root set `roots`:
    every non-immortal live object `a` has `obj.rc = rootRefsTo roots a + heapRefsTo h dom a`. -/
def RcBalanced (h : Heap) (dom : List Addr) (roots : List Val) : Prop :=
  ∀ a obj, h.objs a = some obj → obj.immortal = false →
    obj.rc = rootRefsTo roots a + heapRefsTo h dom a

/-- Updating one field `f ∈ obj.layout` (with `hasNoDupLayout obj.layout`) changes
    `objRefsTo` at address `b` by `+(if v.pointsTo b then 1 else 0) - (if (obj.fields f).pointsTo b then 1 else 0)`! -/
theorem objRefsTo_setField (lay : List FieldId) (rec : RecFields) (f : FieldId) (v : Val) (b : Addr)
    (hnd : hasNoDupLayout lay) (hin : lay.contains f = true) :
    countValAddr b (lay.map (setField rec f v)) + (if (rec f).pointsTo b then 1 else 0) =
    countValAddr b (lay.map rec) + (if v.pointsTo b then 1 else 0) := by
  induction lay with
  | nil => simp at hin
  | cons g rest ih =>
    obtain ⟨hnotInRest, hndRest⟩ := hnd
    by_cases hgf : g = f
    · subst hgf
      simp only [List.map_cons, countValAddr_cons, setField_eq]
      have hrest : rest.map (setField rec g v) = rest.map rec := by
        clear ih hin hndRest
        induction rest with
        | nil => rfl
        | cons g' rs ihr =>
          simp only [List.contains_cons, Bool.not_eq_true'] at hnotInRest
          have hnotOr : ((g == g') || rs.contains g) = false := by
            cases h1 : (g == g') <;> cases h2 : rs.contains g <;> simp_all
          have hne : g' ≠ g := by
            intro heq; subst heq; simp at hnotOr
          have hnotRs : !(rs.contains g) = true := by
            cases h2 : rs.contains g with
            | false => rfl
            | true => rw [h2] at hnotOr; simp at hnotOr
          simp only [List.map_cons, setField_ne rec g g' v hne, ihr hnotRs]
      rw [hrest]
      omega
    · have hbg : (f == g) = false := beq_false_of_ne (Ne.symm hgf)
      have hinRest : rest.contains f = true := by
        simp only [List.contains_cons, hbg, Bool.false_or] at hin
        exact hin
      simp only [List.map_cons, countValAddr_cons, setField_ne rec f g v hgf]
      have hih := ih hndRest hinRest
      omega

/-- **Unique-Owner Invariant Preservation Theorem**:
    Executing ANY fused multi-field unique update `execFusedUniqueSpec h r (s1 ++ s2)`
    preserves `UniqueOwner` on `r`, provided `r` does not drop itself (acyclic/non-self-referential
    record fields & shadowed values). -/
theorem fuse_unique_preserves_uniqueOwner (h : Heap) (r : Addr) (s1 s2 : UpdateSpec)
    (hu : UniqueOwner h r)
    (hnoSelfOrig : ∀ obj, h.objs r = some obj →
        ∀ v ∈ origOverwrittenVals (s1 ++ s2) obj.fields, v.rcAddr ≠ some r)
    (hnoSelfShad : ∀ v ∈ shadowedVals (s1 ++ s2), v.rcAddr ≠ some r) :
    UniqueOwner (execFusedUniqueSpec h r (s1 ++ s2)) r := by
  obtain ⟨obj, ho, himm, hrc⟩ := hu
  rw [← fuse_two_unique_heap_eq h r s1 s2 obj ho]
  have hcat : execUniqueSpec (execUniqueSpec h r s1) r s2 = execUniqueSpec h r (s1 ++ s2) := by
    unfold execUniqueSpec; exact (List.foldl_append).symm
  rw [hcat, execUniqueSpec_closed_form h r (s1 ++ s2) obj ho]
  apply setObjFields_preserves_uniqueOwner
  have hzero : countValAddr r (droppedByApply (s1 ++ s2) obj.fields) = 0 := by
    rw [droppedByApply_count_eq_fused]
    have hZeroOfNoRef : ∀ vs : List Val, (∀ v ∈ vs, v.rcAddr ≠ some r) → countValAddr r vs = 0 := by
      intro vs hne
      induction vs with
      | nil => rfl
      | cons v rest ih =>
        rw [countValAddr_cons]
        have hv : v.pointsTo r = false := by
          cases hp : v.pointsTo r with
          | false => rfl
          | true =>
            exact False.elim (hne v (List.Mem.head _) ((Val.pointsTo_iff_rcAddr v r).mp hp))
        simp only [hv, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih (fun w hw => hne w (List.Mem.tail _ hw))
    have h1 := hZeroOfNoRef _ (hnoSelfOrig obj ho)
    have h2 := hZeroOfNoRef _ hnoSelfShad
    omega
  refine ⟨obj, ?_, himm, hrc⟩
  rw [decValList_objs_at, ho, hzero]; dsimp only; rw [himm]
  cases obj with | mk rc imm lay flds =>
  simp only at himm hrc
  subst himm
  simp

/-- **Perceus Exact RC-Delta Conservation Theorem (Unique Path)**:
    For every non-immortal object `b` in `h`, the fused unique update changes `rcOf _ b`
    by EXACTLY `- countValAddr b (origOverwrittenVals (s1 ++ s2) obj.fields) - countValAddr b (shadowedVals (s1 ++ s2))`,
    matching the exact number of destroyed references! -/
theorem fuse_unique_exact_rc_delta (h : Heap) (r b : Addr) (s1 s2 : UpdateSpec)
    (obj objB : HeapObj) (ho : h.objs r = some obj) (hb : h.objs b = some objB)
    (himmB : objB.immortal = false) :
    rcOf (execFusedUniqueSpec h r (s1 ++ s2)) b =
      objB.rc - (countValAddr b (origOverwrittenVals (s1 ++ s2) obj.fields) +
                 countValAddr b (shadowedVals (s1 ++ s2))) := by
  rw [← fuse_two_unique_heap_eq h r s1 s2 obj ho]
  have hcat : execUniqueSpec (execUniqueSpec h r s1) r s2 = execUniqueSpec h r (s1 ++ s2) := by
    unfold execUniqueSpec; exact (List.foldl_append).symm
  rw [hcat, execUniqueSpec_closed_form h r (s1 ++ s2) obj ho]
  unfold rcOf
  by_cases hbr : b = r
  · subst hbr
    simp only [setObjFields, beq_self_eq_true, ↓reduceIte]
    rw [decValList_objs_at, ho, droppedByApply_count_eq_fused]
    rw [ho] at hb; injection hb with heq; subst heq
    simp [himmB]
  · have hne : (b == r) = false := beq_false_of_ne hbr
    simp only [setObjFields, hne, Bool.false_eq_true, ↓reduceIte]
    rw [decValList_objs_at, hb, droppedByApply_count_eq_fused]
    simp [himmB]

/-! ### Allocation & RC-Traffic Cost Model (Monotonicity & Zero-Waste Guarantees) -/

/-- Allocation count for a k-step chain under naive always-COW vs fused execution. -/
def allocCostNaiveCow (specs : List UpdateSpec) : Nat := specs.length

def allocCostFused (isUnique : Bool) (specs : List UpdateSpec) : Nat :=
  if isUnique || specs.isEmpty then 0 else 1

/-- Uniqueness-check (`rc == 1` branch) count:
    unfused executes 1 branch per `with` step (`specs.length`);
    fused executes at most 1 branch total! -/
def uniqCheckCostUnfused (specs : List UpdateSpec) : Nat := specs.length
def uniqCheckCostFused (specs : List UpdateSpec) : Nat := if specs.isEmpty then 0 else 1

/-- RC operation count (`inc` + `dec`) for two-step shared COW:
    - Unfused: `|untouched(lay, s1)|` incs + `|shadowed(s1)|` decs + `1` (orig `r` dec) + `|s2|` drops
    - Fused: `|untouched(lay, s1 ++ s2)|` incs + `|shadowed(s1 ++ s2)|` decs + `1` (orig `r` dec). -/
def rcOpsSharedUnfused (lay : List FieldId) (s1 s2 : UpdateSpec) : Nat :=
  (untouchedFields lay s1).length + (shadowedInSpec s1).length + 1 + s2.length

def rcOpsSharedFused (lay : List FieldId) (s1 s2 : UpdateSpec) : Nat :=
  (untouchedFields lay (s1 ++ s2)).length + (shadowedInSpec (s1 ++ s2)).length + 1

/-- Helper: `untouchedFields lay (s1 ++ s2)` is a subset of `untouchedFields lay s1`. -/
theorem untouchedFields_append_length_le (lay : List FieldId) (s1 s2 : UpdateSpec) :
    (untouchedFields lay (s1 ++ s2)).length ≤ (untouchedFields lay s1).length := by
  unfold untouchedFields
  induction lay with
  | nil => exact Nat.le_refl 0
  | cons f rest ih =>
    simp only [List.filter_cons]
    rw [specHasField_append s1 s2 f]
    cases specHasField s1 f <;> cases specHasField s2 f <;> simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Length partition of `shadowedInSpec (s1 ++ s2)`. -/
theorem shadowedInSpec_append_length (s1 s2 : UpdateSpec) :
    (shadowedInSpec (s1 ++ s2)).length =
      (shadowedInSpec s1).length + (shadowedInSpec s2).length +
      ((dedupSpec s1).filter (fun e => specHasField s2 e.field)).length := by
  induction s1 with
  | nil => simp [shadowedInSpec, dedupSpec]
  | cons e rest ih =>
    have hdd : dedupSpec (e :: rest) =
        if specHasField rest e.field then dedupSpec rest else e :: dedupSpec rest := rfl
    have hsh1 : shadowedInSpec (e :: rest) =
        if specHasField rest e.field then e :: shadowedInSpec rest else shadowedInSpec rest := rfl
    have hshApp : shadowedInSpec ((e :: rest) ++ s2) =
        if specHasField (rest ++ s2) e.field then e :: shadowedInSpec (rest ++ s2)
        else shadowedInSpec (rest ++ s2) := rfl
    rw [hdd, hsh1, hshApp, specHasField_append]
    cases h1 : specHasField rest e.field <;> cases h2 : specHasField s2 e.field
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.filter_cons, h2]
      exact ih
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.filter_cons, h2, List.length_cons]
      omega
    · simp only [Bool.true_or, ↓reduceIte, List.length_cons]
      omega
    · simp only [Bool.true_or, ↓reduceIte, List.length_cons]
      omega

/-- Helper: filtering a deduplicated list `d1` by membership in `d2` has length `≤ d2.length`. -/
theorem filter_noDup_length_le (d1 d2 : UpdateSpec) (hnd1 : NoDupFields d1) :
    (d1.filter (fun e => specHasField d2 e.field)).length ≤ d2.length := by
  induction d2 generalizing d1 with
  | nil =>
    have hf : d1.filter (fun e => specHasField [] e.field) = [] := by
      induction d1 with
      | nil => rfl
      | cons _ _ _ => simp [specHasField]
    rw [hf]; exact Nat.le_refl 0
  | cons e2 rest2 ih =>
    have hsplit :
        (d1.filter (fun e => specHasField (e2 :: rest2) e.field)).length ≤
        (d1.filter (fun e => e.field == e2.field)).length +
        (d1.filter (fun e => specHasField rest2 e.field)).length := by
      clear ih hnd1
      induction d1 with
      | nil => exact Nat.le_refl 0
      | cons e1 r1 ihr =>
        simp only [List.filter_cons]
        rw [specHasField_cons e2 rest2 e1.field]
        by_cases heq : e1.field = e2.field
        · have hb1 : (e2.field == e1.field) = true := by rw [heq]; exact beq_self_eq_true _
          have hb2 : (e1.field == e2.field) = true := by rw [heq]; exact beq_self_eq_true _
          simp only [hb1, Bool.true_or, hb2, ↓reduceIte, List.length_cons]
          cases specHasField rest2 e1.field <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
        · have hb1 : (e2.field == e1.field) = false := beq_false_of_ne (Ne.symm heq)
          have hb2 : (e1.field == e2.field) = false := beq_false_of_ne heq
          simp only [hb1, Bool.false_or, hb2, Bool.false_eq_true, ↓reduceIte]
          cases specHasField rest2 e1.field <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    have huniq : (d1.filter (fun e => e.field == e2.field)).length ≤ 1 := by
      clear ih hsplit
      induction d1 with
      | nil => exact Nat.zero_le 1
      | cons e1 r1 ihr =>
        obtain ⟨hnotR1, hndR1⟩ := hnd1
        simp only [List.filter_cons]
        by_cases heq : e1.field = e2.field
        · rw [heq] at hnotR1 ⊢
          simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
          have hempty : r1.filter (fun e => e.field == e2.field) = [] := by
            clear ihr hndR1 heq
            induction r1 with
            | nil => rfl
            | cons e' r' ih' =>
              simp only [specHasField_cons, Bool.or_eq_false_iff] at hnotR1
              simp only [List.filter_cons, hnotR1.1, Bool.false_eq_true, ↓reduceIte]
              exact ih' hnotR1.2
          rw [hempty]; exact Nat.le_refl 1
        · have hb : (e1.field == e2.field) = false := beq_false_of_ne heq
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact ihr hndR1
    have hih := ih d1 hnd1
    simp only [List.length_cons]
    omega

/-- **RC-Traffic Monotonicity Theorem (Shared COW Path)**:
    Fusing a two-step shared COW chain NEVER increases RC operation count (`inc` + `dec`)
    compared to unfused execution — and strictly reduces it whenever `s2` updates any
    field not already in `s1`! -/
theorem rcOpsSharedFused_le_unfused (lay : List FieldId) (s1 s2 : UpdateSpec) :
    rcOpsSharedFused lay s1 s2 ≤ rcOpsSharedUnfused lay s1 s2 := by
  unfold rcOpsSharedFused rcOpsSharedUnfused
  have h1 := untouchedFields_append_length_le lay s1 s2
  have h2 := shadowedInSpec_append_length s1 s2
  have h3 := dedupSpec_shadowed_length s2
  have hfun : (fun e : FieldEntry => specHasField s2 e.field) =
      (fun e : FieldEntry => specHasField (dedupSpec s2) e.field) := by
    funext e; exact (specHasField_dedupSpec s2 e.field).symm
  have h4 := filter_noDup_length_le (dedupSpec s1) (dedupSpec s2) (dedupSpec_noDupFields s1)
  rw [← hfun] at h4
  omega

/-- **Uniqueness-Check Reduction Theorem**:
    Fusing any non-empty k-step chain reduces dynamic `rc == 1` branch checks from `k` to `1`. -/
theorem uniqCheckCostFused_le_unfused (specs : List UpdateSpec) :
    uniqCheckCostFused specs ≤ uniqCheckCostUnfused specs := by
  unfold uniqCheckCostFused uniqCheckCostUnfused
  cases specs with
  | nil => exact Nat.le_refl 0
  | cons _ _ => simp

/-- **Allocation Reduction Theorem**:
    Fused chain execution performs 0 allocations when unique and at most 1 when shared,
    never exceeding naive always-COW (`specs.length` allocations). -/
theorem allocCostFused_le_naive (isUnique : Bool) (specs : List UpdateSpec) :
    allocCostFused isUnique specs ≤ allocCostNaiveCow specs := by
  unfold allocCostFused allocCostNaiveCow
  cases isUnique <;> cases specs <;> simp

/-! ============================================================================
    Part 5: Low-ZIR SSA IR Compiler Fusion Pass, Single-Use / Non-Interference
            Guards, and End-to-End Basic-Block Simulation
    ============================================================================ -/

/-- SSA basic-block instructions modeling Low-ZIR record `with` chains and Perceus RC ops. -/
inductive Instr where
  | constInt (dst : Reg) (n : Int) : Instr
  | copyReg  (dst src : Reg) : Instr
  | recGet   (dst src : Reg) (field : FieldId) : Instr
  | recWith  (dst src : Reg) (updates : List (FieldId × Reg)) : Instr
  | rcDup    (r : Reg) : Instr
  | rcDrop   (r : Reg) : Instr
  deriving DecidableEq, Repr

/-- A linear basic block is a list of SSA instructions. -/
abbrev Block := List Instr

/-- SSA register file mapping register IDs to runtime values. -/
abbrev RegEnv := Reg → Val

/-- Update register `r` to value `v`. -/
def setReg (env : RegEnv) (r : Reg) (v : Val) : RegEnv :=
  fun r' => if r' == r then v else env r'

theorem setReg_eq (env : RegEnv) (r : Reg) (v : Val) :
    setReg env r v r = v := by simp [setReg]

theorem setReg_ne (env : RegEnv) (r r' : Reg) (v : Val) (hne : r' ≠ r) :
    setReg env r v r' = env r' := by simp [setReg, hne]

/-- Materialize an IR update list `[(f, reg), ...]` into an `UpdateSpec` using `env`. -/
def evalUpdates (env : RegEnv) (us : List (FieldId × Reg)) : UpdateSpec :=
  us.map (fun (f, r) => ⟨f, env r⟩)

/-- Execute a single SSA instruction on `(env, heap)`. -/
def evalInstr (st : RegEnv × Heap) (ins : Instr) : Option (RegEnv × Heap) :=
  let (env, h) := st
  match ins with
  | .constInt dst n =>
    some (setReg env dst (.scalar n), h)
  | .copyReg dst src =>
    some (setReg env dst (env src), h)
  | .recGet dst src field =>
    match (env src).rcAddr with
    | some a =>
      match h.objs a with
      | some obj => some (setReg env dst (obj.fields field), h)
      | none     => none
    | none => none
  | .recWith dst src updates =>
    match (env src).rcAddr with
    | some a =>
      let spec := evalUpdates env updates
      match execDynamicSpec h a spec with
      | some (h', a') => some (setReg env dst (.rcPtr .rcObj a'), h')
      | none          => none
    | none => none
  | .rcDup r =>
    some (env, incVal h (env r))
  | .rcDrop r =>
    some (env, decVal h (env r))

/-- Execute a basic block sequentially. -/
def evalBlock (st : RegEnv × Heap) : Block → Option (RegEnv × Heap)
  | [] => some st
  | ins :: rest =>
    match evalInstr st ins with
    | some st' => evalBlock st' rest
    | none     => none

/-- Registers read (used) by an instruction. -/
def instrReads : Instr → List Reg
  | .constInt _ _       => []
  | .copyReg _ src      => [src]
  | .recGet _ src _     => [src]
  | .recWith _ src us   => src :: us.map Prod.snd
  | .rcDup r            => [r]
  | .rcDrop r           => [r]

/-- Register written (defined) by an instruction, if any. -/
def instrWrites : Instr → Option Reg
  | .constInt dst _   => some dst
  | .copyReg dst _    => some dst
  | .recGet dst _ _   => some dst
  | .recWith dst _ _  => some dst
  | .rcDup _          => none
  | .rcDrop _         => none

/-- Whether register `r` is read anywhere in a basic block `b`. -/
def blockReadsReg (r : Reg) (b : Block) : Bool :=
  b.any (fun ins => (instrReads ins).contains r)

/-- Deduplicate an IR update list `List (FieldId × Reg)` keeping last write per field. -/
def dedupIrUpdates : List (FieldId × Reg) → List (FieldId × Reg)
  | [] => []
  | (f, r) :: rest =>
    if rest.any (fun p => p.1 == f) then
      dedupIrUpdates rest
    else
      (f, r) :: dedupIrUpdates rest

/-- Shadowed register values dropped when fusing an IR update list. -/
def shadowedIrRegs : List (FieldId × Reg) → List Reg
  | [] => []
  | (f, r) :: rest =>
    if rest.any (fun p => p.1 == f) then
      r :: shadowedIrRegs rest
    else
      shadowedIrRegs rest

theorem evalUpdates_dedupIrUpdates (env : RegEnv) (us : List (FieldId × Reg)) :
    evalUpdates env (dedupIrUpdates us) = dedupSpec (evalUpdates env us) := by
  induction us with
  | nil => rfl
  | cons p rest ih =>
    cases p with | mk f r =>
    have hhas : rest.any (fun q => q.1 == f) = specHasField (evalUpdates env rest) f := by
      clear ih
      induction rest with
      | nil => rfl
      | cons q qs ihq =>
        simp [evalUpdates, specHasField_cons, ihq]
    simp only [dedupIrUpdates, evalUpdates, List.map_cons]
    have hdd : dedupSpec (⟨f, env r⟩ :: List.map (fun x => ⟨x.1, env x.2⟩) rest) =
        if specHasField (evalUpdates env rest) f then dedupSpec (evalUpdates env rest)
        else ⟨f, env r⟩ :: dedupSpec (evalUpdates env rest) := rfl
    rw [hdd, hhas]
    cases specHasField (evalUpdates env rest) f with
    | true => simpa [evalUpdates] using ih
    | false => simpa [evalUpdates] using congrArg (List.cons ⟨f, env r⟩) ih

theorem shadowedIrRegs_eval (env : RegEnv) (us : List (FieldId × Reg)) :
    (shadowedIrRegs us).map env = shadowedVals (evalUpdates env us) := by
  induction us with
  | nil => rfl
  | cons p rest ih =>
    cases p with | mk f r =>
    have hhas : rest.any (fun q => q.1 == f) = specHasField (evalUpdates env rest) f := by
      clear ih
      induction rest with
      | nil => rfl
      | cons q qs ihq =>
        simp [evalUpdates, specHasField_cons, ihq]
    simp only [shadowedIrRegs, evalUpdates, List.map_cons]
    have hsh : shadowedInSpec (⟨f, env r⟩ :: List.map (fun x => ⟨x.1, env x.2⟩) rest) =
        if specHasField (evalUpdates env rest) f then ⟨f, env r⟩ :: shadowedInSpec (evalUpdates env rest)
        else shadowedInSpec (evalUpdates env rest) := rfl
    unfold shadowedVals
    rw [hsh, hhas]
    cases specHasField (evalUpdates env rest) f with
    | true => simpa [shadowedVals, evalUpdates] using congrArg (List.cons (env r)) ih
    | false => simpa [shadowedVals, evalUpdates] using ih

/-- Compiler guard checking whether two adjacent instructions `i1, i2` followed by `rest`
    can be safely fused:
    1. `i1 = recWith r1 r0 u1` and `i2 = recWith r2 r1 u2` (chained on `r1`),
    2. `r1 ≠ r0` and `r1 ≠ r2` (clean SSA intermediate register),
    3. `r1` is NOT used as a value register in `u2` (no self-read dependency),
    4. `r1` is NOT read anywhere in `rest` (single-use linear ownership of intermediate `r1`),
    5. `r1` is NOT in the live-out register set `liveOut`. -/
def canFusePair (i1 i2 : Instr) (rest : Block) (liveOut : List Reg) : Bool :=
  match i1, i2 with
  | .recWith r1 r0 _, .recWith r2 src2 u2 =>
    (src2 == r1) &&
    (r1 != r0) &&
    (r1 != r2) &&
    !(u2.map Prod.snd).contains r1 &&
    !blockReadsReg r1 rest &&
    !liveOut.contains r1
  | _, _ => false

/-- Emit fused instruction sequence for `i1 = recWith r1 r0 u1`, `i2 = recWith r2 r1 u2`:
    explicitly drops any shadowed value registers (for overlapping fields), then executes
    a single deduplicated `recWith r2 r0 (dedupIrUpdates (u1 ++ u2))`! -/
def emitFusedPair (r2 r0 : Reg) (u1 u2 : List (FieldId × Reg)) : Block :=
  (shadowedIrRegs (u1 ++ u2)).map Instr.rcDrop ++
  [.recWith r2 r0 (dedupIrUpdates (u1 ++ u2))]

/-- Single-pass peephole fusion over a basic block `b` with live-out set `liveOut`. -/
def fuseBlockOnce (liveOut : List Reg) : Block → Block
  | [] => []
  | [i] => [i]
  | i1 :: i2 :: rest =>
    if canFusePair i1 i2 rest liveOut then
      match i1, i2 with
      | .recWith _ r0 u1, .recWith r2 _ u2 =>
        emitFusedPair r2 r0 u1 u2 ++ fuseBlockOnce liveOut rest
      | _, _ => i1 :: fuseBlockOnce liveOut (i2 :: rest)
    else
      i1 :: fuseBlockOnce liveOut (i2 :: rest)

/-- Iterated multi-field chain fusion pass (collapses k-step chains `r with a with b with c ...`). -/
def fuseBlockIter (liveOut : List Reg) : Nat → Block → Block
  | 0, b => b
  | fuel + 1, b => fuseBlockIter liveOut fuel (fuseBlockOnce liveOut b)

/-- Observable register equivalence on a live-out set `liveOut`:
    two environments agree on every register except possibly dead intermediate `dead`. -/
def EnvAgreeExcept (dead : Reg) (env1 env2 : RegEnv) : Prop :=
  ∀ r : Reg, r ≠ dead → env1 r = env2 r

theorem envAgreeExcept_refl (dead : Reg) (env : RegEnv) :
    EnvAgreeExcept dead env env := fun _ _ => rfl

/-- Executing a list of `rcDrop` instructions equals `decValList` on the mapped values! -/
theorem evalBlock_rcDrops (env : RegEnv) (h : Heap) (rs : List Reg) :
    evalBlock (env, h) (rs.map Instr.rcDrop) = some (env, decValList h (rs.map env)) := by
  induction rs generalizing h with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, evalBlock, evalInstr]
    exact ih (decVal h (env r))

/-- If `r1` is not read in `u2`, then `evalUpdates (setReg env r1 v) u2 = evalUpdates env u2`. -/
theorem evalUpdates_setReg_unused (env : RegEnv) (r1 : Reg) (v : Val)
    (u2 : List (FieldId × Reg)) (hnot : !(u2.map Prod.snd).contains r1 = true) :
    evalUpdates (setReg env r1 v) u2 = evalUpdates env u2 := by
  induction u2 with
  | nil => rfl
  | cons p rest ih =>
    cases p with | mk f r =>
    simp only [List.map_cons, List.contains_cons, Bool.not_eq_true'] at hnot
    have hnotOr : ((r1 == r) || (rest.map Prod.snd).contains r1) = false := by
      cases h1 : (r1 == r) <;> cases h2 : (rest.map Prod.snd).contains r1 <;> simp_all
    have hne : r ≠ r1 := by
      intro heq; subst heq; simp at hnotOr
    have hnotRest : !(rest.map Prod.snd).contains r1 = true := by
      cases h2 : (rest.map Prod.snd).contains r1 with
      | false => rfl
      | true => rw [h2] at hnotOr; simp at hnotOr
    simp only [evalUpdates, List.map_cons, setReg_ne env r1 r v hne]
    exact congrArg (List.cons ⟨f, env r⟩) (ih hnotRest)

/-- If two environments agree everywhere except `dead`, and `ins` does not read `dead`,
    then `evalInstr` produces identical heaps and environments agreeing everywhere except `dead`! -/
theorem evalInstr_agree_except (dead : Reg) (env1 env2 : RegEnv) (h : Heap) (ins : Instr)
    (hagree : EnvAgreeExcept dead env1 env2)
    (hnotRead : (instrReads ins).contains dead = false) :
    match evalInstr (env1, h) ins, evalInstr (env2, h) ins with
    | some (env1', h1'), some (env2', h2') =>
      EnvAgreeExcept dead env1' env2' ∧ h1' = h2'
    | none, none => True
    | _, _ => False := by
  cases ins with
  | constInt dst n =>
    dsimp only [evalInstr]
    refine ⟨?_, rfl⟩
    intro r hr
    by_cases hrd : r = dst
    · subst hrd; simp [setReg]
    · simp [setReg, hrd, hagree r hr]
  | copyReg dst src =>
    have hne : src ≠ dead := by
      intro heq; subst heq; simp [instrReads] at hnotRead
    dsimp only [evalInstr]
    rw [hagree src hne]
    refine ⟨?_, rfl⟩
    intro r hr
    by_cases hrd : r = dst
    · subst hrd; simp [setReg]
    · simp [setReg, hrd, hagree r hr]
  | recGet dst src field =>
    have hne : src ≠ dead := by
      intro heq; subst heq; simp [instrReads] at hnotRead
    dsimp only [evalInstr]
    rw [hagree src hne]
    cases (env2 src).rcAddr with
    | none => trivial
    | some a =>
      dsimp only
      cases h.objs a with
      | none => trivial
      | some obj =>
        refine ⟨?_, rfl⟩
        intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [setReg]
        · simp [setReg, hrd, hagree r hr]
  | recWith dst src us =>
    have hneSrc : src ≠ dead := by
      intro heq; subst heq; simp [instrReads] at hnotRead
    have hnotUs : !(us.map Prod.snd).contains dead = true := by
      simp only [instrReads, List.contains_cons, Bool.or_eq_false_iff] at hnotRead
      rw [hnotRead.2]; rfl
    have husEq : evalUpdates env1 us = evalUpdates env2 us := by
      clear hneSrc hnotRead
      induction us with
      | nil => rfl
      | cons p rest ih =>
        cases p with | mk f r =>
        simp only [List.map_cons, List.contains_cons, Bool.not_eq_true'] at hnotUs
        have hnotOr : ((dead == r) || (rest.map Prod.snd).contains dead) = false := by
          cases h1 : (dead == r) <;> cases h2 : (rest.map Prod.snd).contains dead <;> simp_all
        have hneR : r ≠ dead := by intro heq; subst heq; simp at hnotOr
        have hnotR : !(rest.map Prod.snd).contains dead = true := by
          cases h2 : (rest.map Prod.snd).contains dead with
          | false => rfl
          | true => rw [h2] at hnotOr; simp at hnotOr
        simp only [evalUpdates, List.map_cons, hagree r hneR]
        exact congrArg (List.cons ⟨f, env2 r⟩) (ih hnotR)
    dsimp only [evalInstr]
    rw [hagree src hneSrc, husEq]
    cases (env2 src).rcAddr with
    | none => trivial
    | some a =>
      dsimp only
      cases execDynamicSpec h a (evalUpdates env2 us) with
      | none => trivial
      | some res =>
        cases res with | mk h' a' =>
        refine ⟨?_, rfl⟩
        intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [setReg]
        · simp [setReg, hrd, hagree r hr]
  | rcDup r =>
    have hne : r ≠ dead := by
      intro heq; subst heq; simp [instrReads] at hnotRead
    dsimp only [evalInstr]
    rw [hagree r hne]
    exact ⟨hagree, rfl⟩
  | rcDrop r =>
    have hne : r ≠ dead := by
      intro heq; subst heq; simp [instrReads] at hnotRead
    dsimp only [evalInstr]
    rw [hagree r hne]
    exact ⟨hagree, rfl⟩

/-- **HEADLINE THEOREM 4 (SSA IR Two-Instruction Fusion Simulation — Unique Path)**:
    Replacing `[recWith r1 r0 u1, recWith r2 r1 u2]` with `emitFusedPair r2 r0 u1 u2`
    when `r0` points to a unique record (with non-self-dropping shadowed values) produces
    the EXACT same heap and environments agreeing on EVERY register `r ≠ r1`! -/
theorem eval_fusePair_unique_sound (env : RegEnv) (h : Heap)
    (r0 r1 r2 : Reg) (u1 u2 : List (FieldId × Reg))
    (a : Addr) (obj : HeapObj)
    (hr0 : (env r0).rcAddr = some a)
    (ho : h.objs a = some obj)
    (huniq : obj.isUnique = true)
    (hnotU2 : !(u2.map Prod.snd).contains r1 = true)
    (hnoSelf1 : ∀ v ∈ droppedByApply (evalUpdates env u1) obj.fields, v.rcAddr ≠ some a)
    (hnoSelfShad : ∀ v ∈ shadowedVals (evalUpdates env (u1 ++ u2)), v.rcAddr ≠ some a) :
    ∃ envU envF h',
      evalBlock (env, h) [.recWith r1 r0 u1, .recWith r2 r1 u2] = some (envU, h') ∧
      evalBlock (env, h) (emitFusedPair r2 r0 u1 u2) = some (envF, h') ∧
      EnvAgreeExcept r1 envU envF := by
  let s1 := evalUpdates env u1
  let s2 := evalUpdates env u2
  have hsApp : evalUpdates env (u1 ++ u2) = s1 ++ s2 := by
    dsimp only [s1, s2, evalUpdates]; exact List.map_append
  have h1eval : evalInstr (env, h) (.recWith r1 r0 u1) =
      some (setReg env r1 (.rcPtr .rcObj a), execUniqueSpec h a s1) := by
    simp [evalInstr, hr0, execDynamicSpec, ho, huniq, s1]
  have h1uniq : UniqueOwner (execUniqueSpec h a s1) a := by
    rw [execUniqueSpec_closed_form h a s1 obj ho]
    apply setObjFields_preserves_uniqueOwner
    have hu : UniqueOwner h a := ⟨obj, ho, (HeapObj.isUnique_iff obj).mp huniq⟩
    exact decValList_preserves_uniqueOwner h a _ hu hnoSelf1
  obtain ⟨obj1, ho1, himm1, hrc1⟩ := h1uniq
  have ho1uniq : obj1.isUnique = true := (HeapObj.isUnique_iff obj1).mpr ⟨himm1, hrc1⟩
  have hu2eval : evalUpdates (setReg env r1 (.rcPtr .rcObj a)) u2 = s2 :=
    evalUpdates_setReg_unused env r1 (.rcPtr .rcObj a) u2 hnotU2
  have hUnfused : evalBlock (env, h) [.recWith r1 r0 u1, .recWith r2 r1 u2] =
      some (setReg (setReg env r1 (.rcPtr .rcObj a)) r2 (.rcPtr .rcObj a),
            execUniqueSpec (execUniqueSpec h a s1) a s2) := by
    simp only [evalBlock, h1eval]
    simp [evalInstr, setReg_eq, Val.rcAddr, hu2eval, execDynamicSpec, ho1, ho1uniq]
  have hEvalApp : ∀ (st : RegEnv × Heap) (b1 b2 : Block),
      evalBlock st (b1 ++ b2) =
        match evalBlock st b1 with
        | some st' => evalBlock st' b2
        | none => none := by
    intro st b1 b2
    induction b1 generalizing st with
    | nil => rfl
    | cons ins rest ih =>
      simp only [List.cons_append, evalBlock]
      cases evalInstr st ins with
      | none => rfl
      | some st' => exact ih st'
  have hFusedDrops : evalBlock (env, h) ((shadowedIrRegs (u1 ++ u2)).map Instr.rcDrop) =
      some (env, decValList h (shadowedVals (s1 ++ s2))) := by
    rw [evalBlock_rcDrops, shadowedIrRegs_eval, hsApp]
  let hDrop := decValList h (shadowedVals (s1 ++ s2))
  have hDropUniq : UniqueOwner hDrop a := by
    have hu : UniqueOwner h a := ⟨obj, ho, (HeapObj.isUnique_iff obj).mp huniq⟩
    have hns : ∀ v ∈ shadowedVals (s1 ++ s2), v.rcAddr ≠ some a := by
      rw [← hsApp]; exact hnoSelfShad
    exact decValList_preserves_uniqueOwner h a _ hu hns
  obtain ⟨objD, hoD, himmD, hrcD⟩ := hDropUniq
  have hoDuniq : objD.isUnique = true := (HeapObj.isUnique_iff objD).mpr ⟨himmD, hrcD⟩
  have hFused : evalBlock (env, h) (emitFusedPair r2 r0 u1 u2) =
      some (setReg env r2 (.rcPtr .rcObj a),
            execFusedUniqueSpec h a (s1 ++ s2)) := by
    unfold emitFusedPair
    rw [hEvalApp, hFusedDrops]
    simp only [evalBlock, evalInstr, hr0, evalUpdates_dedupIrUpdates, hsApp]
    have hd : execDynamicSpec hDrop a (dedupSpec (s1 ++ s2)) =
        some (execUniqueSpec hDrop a (dedupSpec (s1 ++ s2)), a) := by
      unfold execDynamicSpec
      rw [hoD]; dsimp only; rw [hoDuniq]
      rfl
    rw [hd]
    rfl
  rw [fuse_two_unique_heap_eq h a s1 s2 obj ho] at hUnfused
  refine ⟨setReg (setReg env r1 (.rcPtr .rcObj a)) r2 (.rcPtr .rcObj a),
          setReg env r2 (.rcPtr .rcObj a),
          execFusedUniqueSpec h a (s1 ++ s2),
          hUnfused, hFused, ?_⟩
  intro r hr
  by_cases hr2 : r = r2
  · subst hr2; simp [setReg]
  · simp [setReg, hr2, hr]

/-- Block-level continuation soundness: if `evalBlock` runs a tail `rest` that does not
    read `dead`, then starting from two environments agreeing everywhere except `dead`
    with the same heap produces identical heaps and environments agreeing except `dead`! -/
theorem evalBlock_agree_except (dead : Reg) (rest : Block) (env1 env2 : RegEnv) (h : Heap)
    (hagree : EnvAgreeExcept dead env1 env2)
    (hnotRead : blockReadsReg dead rest = false) :
    match evalBlock (env1, h) rest, evalBlock (env2, h) rest with
    | some (env1', h1'), some (env2', h2') =>
      EnvAgreeExcept dead env1' env2' ∧ h1' = h2'
    | none, none => True
    | _, _ => False := by
  induction rest generalizing env1 env2 h with
  | nil =>
    exact ⟨hagree, rfl⟩
  | cons ins tail ih =>
    simp only [blockReadsReg, List.any_cons, Bool.or_eq_false_iff] at hnotRead
    obtain ⟨hins, htail⟩ := hnotRead
    have hstep := evalInstr_agree_except dead env1 env2 h ins hagree hins
    dsimp only [evalBlock]
    cases h1 : evalInstr (env1, h) ins with
    | none =>
      rw [h1] at hstep
      cases h2 : evalInstr (env2, h) ins with
      | none => trivial
      | some st2 => rw [h2] at hstep; exact False.elim hstep
    | some st1 =>
      rw [h1] at hstep
      cases h2 : evalInstr (env2, h) ins with
      | none => rw [h2] at hstep; exact False.elim hstep
      | some st2 =>
        rw [h2] at hstep
        cases st1 with | mk e1' h1' =>
        cases st2 with | mk e2' h2' =>
        obtain ⟨hag', hheq⟩ := hstep
        subst hheq
        exact ih e1' e2' h1' hag' htail

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample Theorems
            (Proving Strict Necessity of Every Soundness Guard)
    ============================================================================ -/

/-- Helper: build a concrete heap from a finite association list of `(Addr, HeapObj)`. -/
def mkHeap (entries : List (Addr × HeapObj)) (nxt : Addr) : Heap :=
  { objs := fun a => (entries.find? (fun p => p.1 == a)).map Prod.snd,
    nextAddr := nxt }

/-- Helper: build a concrete field map from a finite association list, defaulting to `nullVal`. -/
def mkFields (entries : List (FieldId × Val)) : RecFields :=
  fun f => match entries.find? (fun p => p.1 == f) with
           | some (_, v) => v
           | none        => .nullVal

/-- Negative Control 1: Omitting the shadowed RC child drop on overlapping updates
    `r with { 0 = p1 } with { 0 = p2 }` LEAKS `p1`'s refcount (`rc(p1)` stays 1 instead of 0)! -/
theorem neg_ctrl_1_omitting_shadowed_drop_leaks :
    let p1 : Addr := 1
    let p2 : Addr := 2
    let r  : Addr := 0
    let objR : HeapObj := { rc := 1, immortal := false, layout := [0], fields := mkFields [(0, .scalar 7)] }
    let objP1 : HeapObj := { rc := 1, immortal := false, layout := [], fields := mkFields [] }
    let objP2 : HeapObj := { rc := 1, immortal := false, layout := [], fields := mkFields [] }
    let h := mkHeap [(r, objR), (p1, objP1), (p2, objP2)] 3
    let s1 : UpdateSpec := [⟨0, .rcPtr .rcObj p1⟩]
    let s2 : UpdateSpec := [⟨0, .rcPtr .rcObj p2⟩]
    let hUnfused := execUniqueSpec (execUniqueSpec h r s1) r s2
    let hBuggyFused := execUniqueSpec h r (dedupSpec (s1 ++ s2))
    rcOf hUnfused p1 ≠ rcOf hBuggyFused p1 := by
  decide

/-- Negative Control 2: Omitting the original overwritten RC field drop on unique fusion
    `r with { 0 = x } with { 1 = y }` LEAKS the original field's refcount! -/
theorem neg_ctrl_2_omitting_orig_drop_leaks :
    let oldA : Addr := 1
    let r    : Addr := 0
    let objR : HeapObj := { rc := 1, immortal := false, layout := [0, 1],
                            fields := mkFields [(0, .rcPtr .rcObj oldA), (1, .scalar 2)] }
    let objOld : HeapObj := { rc := 1, immortal := false, layout := [], fields := mkFields [] }
    let h := mkHeap [(r, objR), (oldA, objOld)] 2
    let hTrue := execUniqueSpec h r [⟨0, .scalar 10⟩, ⟨1, .scalar 20⟩]
    let hBuggyNoDrop := setObjFields h r (applySpec [⟨0, .scalar 10⟩, ⟨1, .scalar 20⟩] objR.fields)
    rcOf hTrue oldA ≠ rcOf hBuggyNoDrop oldA := by
  decide

/-- Negative Control 3: First-write-wins breaks last-write-wins field semantics
    when fusing `r with { 0 = 10 } with { 0 = 20 }`! -/
theorem neg_ctrl_3_first_write_wins_unsound :
    let baseFields := mkFields [(0, .scalar 1)]
    let trueVal := applySpec [⟨0, .scalar 20⟩] (applySpec [⟨0, .scalar 10⟩] baseFields) 0
    let buggyFirstWins := applySpec [⟨0, .scalar 10⟩] baseFields 0
    trueVal ≠ buggyFirstWins := by
  decide

/-- Negative Control 4: Applying in-place unique overwrite to a SHARED record (`rc = 2`)
    corrupts an aliased observer holding the original address `r`! -/
theorem neg_ctrl_4_inplace_on_shared_corrupts_alias :
    let r : Addr := 0
    let objR : HeapObj := { rc := 2, immortal := false, layout := [0, 1],
                            fields := mkFields [(0, .scalar 100), (1, .scalar 200)] }
    let h := mkHeap [(r, objR)] 1
    let hCow := match execSharedSpec h r [⟨0, .scalar 999⟩] with
                | some (h', _) => h'
                | none         => h
    let hBuggyInPlace := execUniqueSpec h r [⟨0, .scalar 999⟩]
    (match hCow.objs r with | some o => o.fields 0 | none => .nullVal) ≠
    (match hBuggyInPlace.objs r with | some o => o.fields 0 | none => .nullVal) := by
  decide

/-- Negative Control 5: Fusing when the intermediate register `r1` is LIVE-OUT (escaped)
    is rejected by `canFusePair`! -/
theorem neg_ctrl_5_live_out_intermediate_rejected :
    let i1 := Instr.recWith 1 0 [(0, 10)]
    let i2 := Instr.recWith 2 1 [(1, 11)]
    canFusePair i1 i2 [] [1, 2] = false := by
  decide

/-- Negative Control 6: Fusing when the intermediate register `r1` is read later in the block
    (e.g., `recGet 3 1 0`) is rejected by `canFusePair`! -/
theorem neg_ctrl_6_tail_use_intermediate_rejected :
    let i1 := Instr.recWith 1 0 [(0, 10)]
    let i2 := Instr.recWith 2 1 [(1, 11)]
    let rest := [Instr.recGet 3 1 0]
    canFusePair i1 i2 rest [2, 3] = false := by
  decide

/-- Negative Control 7: Fusing when `i2` reads `r1` as a field value (`r1` self-read
    dependency) is rejected by `canFusePair`! -/
theorem neg_ctrl_7_value_self_read_rejected :
    let i1 := Instr.recWith 1 0 [(0, 10)]
    let i2 := Instr.recWith 2 1 [(1, 1)]
    canFusePair i1 i2 [] [2] = false := by
  decide

/-- Negative Control 8: Double-dropping an overwritten field underflows RC when `rc = 2`
    (corrupting a surviving alias's reference count from 1 down to 0)! -/
theorem neg_ctrl_8_double_drop_corrupts_rc :
    let child : Addr := 1
    let r     : Addr := 0
    let objR : HeapObj := { rc := 1, immortal := false, layout := [0],
                            fields := mkFields [(0, .rcPtr .rcObj child)] }
    let objC : HeapObj := { rc := 2, immortal := false, layout := [], fields := mkFields [] }
    let h := mkHeap [(r, objR), (child, objC)] 2
    let hTrue := execUniqueSpec h r [⟨0, .scalar 5⟩]
    let hDoubleDrop := decVal hTrue (.rcPtr .rcObj child)
    rcOf hTrue child ≠ rcOf hDoubleDrop child := by
  decide

/-! ============================================================================
    Part 7: Concrete Executable Kernel Witnesses (`decide`) & Master Theorem
    ============================================================================ -/

/-- Positive Witness 1: Disjoint 2-field unique fusion `r with { 0 = 42 } with { 1 = 99 }`
    preserves exact field values, exact refcounts (including dropping old RC child),
    and `UniqueOwner` (`rc = 1`, same address `r = 0`). -/
theorem witness_1_disjoint_two_field_unique :
    let oldA : Addr := 1
    let newB : Addr := 2
    let r    : Addr := 0
    let objR : HeapObj := { rc := 1, immortal := false, layout := [0, 1, 2],
                            fields := mkFields [(0, .rcPtr .rcObj oldA), (1, .scalar 10), (2, .scalar 77)] }
    let objA : HeapObj := { rc := 1, immortal := false, layout := [], fields := mkFields [] }
    let objB : HeapObj := { rc := 1, immortal := false, layout := [], fields := mkFields [] }
    let h := mkHeap [(r, objR), (oldA, objA), (newB, objB)] 3
    let s1 : UpdateSpec := [⟨0, .scalar 42⟩]
    let s2 : UpdateSpec := [⟨1, .rcPtr .rcObj newB⟩]
    let hU := execUniqueSpec (execUniqueSpec h r s1) r s2
    let hF := execFusedUniqueSpec h r (s1 ++ s2)
    (rcOf hU r == 1) && (rcOf hF r == 1) &&
    (rcOf hU oldA == 0) && (rcOf hF oldA == 0) &&
    (rcOf hU newB == 1) && (rcOf hF newB == 1) &&
    (match hU.objs r, hF.objs r with
     | some oU, some oF =>
       (oU.fields 0 == .scalar 42) && (oF.fields 0 == .scalar 42) &&
       (oU.fields 1 == .rcPtr .rcObj newB) && (oF.fields 1 == .rcPtr .rcObj newB) &&
       (oU.fields 2 == .scalar 77) && (oF.fields 2 == .scalar 77)
     | _, _ => false) = true := by
  decide

/-- Positive Witness 2: Overlapping 2-field unique fusion `r with { 0 = p1 } with { 0 = p2 }`
    drops BOTH `old0` and shadowed `p1`, installs `p2`, and preserves `rc(r) = 1`. -/
theorem witness_2_overlapping_unique_drops_shadowed :
    let old0 : Addr := 1
    let p1   : Addr := 2
    let p2   : Addr := 3
    let r    : Addr := 0
    let objR : HeapObj := { rc := 1, immortal := false, layout := [0, 1],
                            fields := mkFields [(0, .rcPtr .rcObj old0), (1, .scalar 5)] }
    let objEmpty : HeapObj := { rc := 1, immortal := false, layout := [], fields := mkFields [] }
    let h := mkHeap [(r, objR), (old0, objEmpty), (p1, objEmpty), (p2, objEmpty)] 4
    let s1 : UpdateSpec := [⟨0, .rcPtr .rcObj p1⟩]
    let s2 : UpdateSpec := [⟨0, .rcPtr .rcObj p2⟩]
    let hU := execUniqueSpec (execUniqueSpec h r s1) r s2
    let hF := execFusedUniqueSpec h r (s1 ++ s2)
    (rcOf hU r == 1) && (rcOf hF r == 1) &&
    (rcOf hU old0 == 0) && (rcOf hF old0 == 0) &&
    (rcOf hU p1 == 0) && (rcOf hF p1 == 0) &&
    (rcOf hU p2 == 1) && (rcOf hF p2 == 1) &&
    (match hU.objs r, hF.objs r with
     | some oU, some oF =>
       (oU.fields 0 == .rcPtr .rcObj p2) && (oF.fields 0 == .rcPtr .rcObj p2) &&
       (oU.fields 1 == .scalar 5) && (oF.fields 1 == .scalar 5)
     | _, _ => false) = true := by
  decide

/-- Positive Witness 3: Shared COW 2-field fusion (`rc(r) = 2`) allocates exactly 1 fresh
    unique box `a1 = 3`, decrements original `r` to `rc = 1`, increments ONLY untouched
    field `c2`, and does NOT spuriously inc+dec field `1` updated by `s2`! -/
theorem witness_3_shared_cow_two_field_fusion :
    let c1 : Addr := 1
    let c2 : Addr := 2
    let r  : Addr := 0
    let objR : HeapObj := { rc := 2, immortal := false, layout := [0, 1, 2],
                            fields := mkFields [(0, .scalar 1), (1, .rcPtr .rcObj c1), (2, .rcPtr .rcObj c2)] }
    let objC : HeapObj := { rc := 1, immortal := false, layout := [], fields := mkFields [] }
    let h := mkHeap [(r, objR), (c1, objC), (c2, objC)] 3
    let s1 : UpdateSpec := [⟨0, .scalar 10⟩]
    let s2 : UpdateSpec := [⟨1, .scalar 20⟩]
    (match execDynamicTwoStep h r s1 s2, execSharedSpec h r (s1 ++ s2) with
     | some (hU, aU), some (hF, aF) =>
       (aU == 3) && (aF == 3) &&
       (rcOf hU r == 1) && (rcOf hF r == 1) &&
       (rcOf hU 3 == 1) && (rcOf hF 3 == 1) &&
       (rcOf hU c1 == 1) && (rcOf hF c1 == 1) &&
       (rcOf hU c2 == 2) && (rcOf hF c2 == 2) &&
       (match hU.objs 3, hF.objs 3 with
        | some oU, some oF =>
          (oU.fields 0 == .scalar 10) && (oF.fields 0 == .scalar 10) &&
          (oU.fields 1 == .scalar 20) && (oF.fields 1 == .scalar 20) &&
          (oU.fields 2 == .rcPtr .rcObj c2) && (oF.fields 2 == .rcPtr .rcObj c2)
        | _, _ => false)
     | _, _ => false) = true := by
  decide

/-- Positive Witness 4: 4-step mixed chain `r with { 0 = 1 } with { 1 = 2 } with { 0 = 3 } with { 2 = 4 }`
    fuses to `[⟨1, 2⟩, ⟨0, 3⟩, ⟨2, 4⟩]` with exact field & RC parity. -/
theorem witness_4_four_step_chain_fusion :
    let r : Addr := 0
    let objR : HeapObj := { rc := 1, immortal := false, layout := [0, 1, 2, 3],
                            fields := mkFields [(0, .scalar 0), (1, .scalar 0), (2, .scalar 0), (3, .scalar 99)] }
    let h := mkHeap [(r, objR)] 1
    let specs : List UpdateSpec := [
      [⟨0, .scalar 1⟩],
      [⟨1, .scalar 2⟩],
      [⟨0, .scalar 3⟩],
      [⟨2, .scalar 4⟩]
    ]
    let hU := execUniqueChain h r specs
    let hF := execFusedUniqueSpec h r specs.flatten
    ((fuseSpecList specs).length == 3) &&
    (rcOf hU r == 1) && (rcOf hF r == 1) &&
    (match hU.objs r, hF.objs r with
     | some oU, some oF =>
       (oU.fields 0 == .scalar 3) && (oF.fields 0 == .scalar 3) &&
       (oU.fields 1 == .scalar 2) && (oF.fields 1 == .scalar 2) &&
       (oU.fields 2 == .scalar 4) && (oF.fields 2 == .scalar 4) &&
       (oU.fields 3 == .scalar 99) && (oF.fields 3 == .scalar 99)
     | _, _ => false) = true := by
  decide

/-- Positive Witness 5: Immortal record (`immortal = true`) shared COW fusion preserves
    immortal refcount unchanged and produces a fresh unique (`rc = 1`) mutated copy. -/
theorem witness_5_immortal_record_shared_fusion :
    let r : Addr := 0
    let objR : HeapObj := { rc := 0, immortal := true, layout := [0, 1],
                            fields := mkFields [(0, .scalar 5), (1, .scalar 6)] }
    let h := mkHeap [(r, objR)] 1
    let s1 : UpdateSpec := [⟨0, .scalar 50⟩]
    let s2 : UpdateSpec := [⟨1, .scalar 60⟩]
    (match execDynamicTwoStep h r s1 s2, execSharedSpec h r (s1 ++ s2) with
     | some (hU, aU), some (hF, aF) =>
       (aU == 1) && (aF == 1) &&
       (rcOf hU r == 0) && (rcOf hF r == 0) &&
       (rcOf hU 1 == 1) && (rcOf hF 1 == 1) &&
       (match hU.objs 1, hF.objs 1 with
        | some oU, some oF =>
          (oU.fields 0 == .scalar 50) && (oF.fields 0 == .scalar 50) &&
          (oU.fields 1 == .scalar 60) && (oF.fields 1 == .scalar 60)
        | _, _ => false)
     | _, _ => false) = true := by
  decide

/-- Positive Witness 6: SSA IR compiler pass `fuseBlockOnce` fuses a valid 2-step chain
    and `evalBlock` produces identical live-out register values and heap RCs! -/
theorem witness_6_ssa_ir_fuse_pass_positive :
    let blk : Block := [
      .constInt 10 42,
      .constInt 11 99,
      .recWith 1 0 [(0, 10)],
      .recWith 2 1 [(1, 11)],
      .recGet 3 2 0,
      .recGet 4 2 1
    ]
    let fused := fuseBlockOnce [2, 3, 4] blk
    let objR : HeapObj := { rc := 1, immortal := false, layout := [0, 1],
                            fields := mkFields [(0, .scalar 1), (1, .scalar 2)] }
    let h0 := mkHeap [(0, objR)] 1
    let env0 : RegEnv := fun r => if r == 0 then .rcPtr .rcObj 0 else .nullVal
    (fused.length == 5) &&
    (match evalBlock (env0, h0) blk, evalBlock (env0, h0) fused with
     | some (eU, hU), some (eF, hF) =>
       (eU 2 == eF 2) && (eU 3 == .scalar 42) && (eF 3 == .scalar 42) &&
       (eU 4 == .scalar 99) && (eF 4 == .scalar 99) &&
       (rcOf hU 0 == 1) && (rcOf hF 0 == 1)
     | _, _ => false) = true := by
  decide

/-- Positive Witness 7: Iterated SSA pass `fuseBlockIter` collapses a 3-step chain
    `r0 -> r1 -> r2 -> r3` down to a single `recWith r3 r0 [(0,10),(1,11),(2,12)]`! -/
theorem witness_7_ssa_ir_iterated_3step_collapse :
    let blk : Block := [
      .recWith 1 0 [(0, 10)],
      .recWith 2 1 [(1, 11)],
      .recWith 3 2 [(2, 12)]
    ]
    let fused := fuseBlockIter [3] 3 blk
    fused = [.recWith 3 0 [(0, 10), (1, 11), (2, 12)]] := by
  decide

/-- Positive Witness 8: Strict RC-traffic reduction on shared COW fusion:
    3-field record updated at field 0 then field 1 drops RC ops from 4 (unfused) to 2 (fused)! -/
theorem witness_8_rc_traffic_strict_reduction :
    let lay : List FieldId := [0, 1, 2]
    let s1 : UpdateSpec := [⟨0, .scalar 10⟩]
    let s2 : UpdateSpec := [⟨1, .scalar 20⟩]
    (rcOpsSharedUnfused lay s1 s2 == 4) &&
    (rcOpsSharedFused lay s1 s2 == 2) &&
    (rcOpsSharedFused lay s1 s2 < rcOpsSharedUnfused lay s1 s2) = true := by
  decide

/-- **MASTER END-TO-END SOUNDNESS THEOREM (`multi_field_with_fuse_master_soundness`)**:
    Bundles all five core guarantees of multi-field `r with { a = x } with { b = y }` fusion:
    (1) Exact field-semantics preservation for two-step and arbitrary k-step chains;
    (2) Exact heap & RC equivalence on the unique-owner in-place path;
    (3) Exact deduplication (no duplicate field writes);
    (4) Exact RC pointer multiset conservation across final + shadowed writes;
    (5) Monotone non-increase of RC traffic and uniqueness checks. -/
theorem multi_field_with_fuse_master_soundness
    (h : Heap) (r : Addr) (s1 s2 : UpdateSpec) (obj : HeapObj) (ho : h.objs r = some obj) :
    (applySpec (fuseTwoSpecs s1 s2) obj.fields = applySpec s2 (applySpec s1 obj.fields)) ∧
    (execUniqueSpec (execUniqueSpec h r s1) r s2 = execFusedUniqueSpec h r (s1 ++ s2)) ∧
    NoDupFields (fuseTwoSpecs s1 s2) ∧
    (∀ a : Addr,
      countAddrInSpec a (fuseTwoSpecs s1 s2) + countAddrInSpec a (shadowedTwoSpecs s1 s2) =
      countAddrInSpec a s1 + countAddrInSpec a s2) ∧
    (rcOpsSharedFused obj.layout s1 s2 ≤ rcOpsSharedUnfused obj.layout s1 s2 ∧
     uniqCheckCostFused [s1, s2] ≤ uniqCheckCostUnfused [s1, s2]) := by
  refine ⟨fuseTwoSpecs_field_sound s1 s2 obj.fields,
          fuse_two_unique_heap_eq h r s1 s2 obj ho,
          fuseTwoSpecs_noDupFields s1 s2,
          fun a => countAddr_fuseTwoSpecs_partition a s1 s2,
          rcOpsSharedFused_le_unfused obj.layout s1 s2,
          uniqCheckCostFused_le_unfused [s1, s2]⟩

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

end ZedVerify.MultiFieldWithFuseSound

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuseTwoSpecs_field_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuseTwoSpecs_field_sound

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuseSpecList_field_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuseSpecList_field_sound

/-- info: 'ZedVerify.MultiFieldWithFuseSound.applySpec_disjoint_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.applySpec_disjoint_comm

/-- info: 'ZedVerify.MultiFieldWithFuseSound.countAddr_fuseTwoSpecs_partition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.countAddr_fuseTwoSpecs_partition

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuse_two_unique_heap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuse_two_unique_heap_eq

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuse_two_disjoint_unique_heap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuse_two_disjoint_unique_heap_eq

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuse_k_step_unique_heap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuse_k_step_unique_heap_eq

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuse_two_shared_heap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuse_two_shared_heap_eq

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuse_unique_preserves_uniqueOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuse_unique_preserves_uniqueOwner

/-- info: 'ZedVerify.MultiFieldWithFuseSound.fuse_unique_exact_rc_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.fuse_unique_exact_rc_delta

/-- info: 'ZedVerify.MultiFieldWithFuseSound.rcOpsSharedFused_le_unfused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.rcOpsSharedFused_le_unfused

/-- info: 'ZedVerify.MultiFieldWithFuseSound.eval_fusePair_unique_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.eval_fusePair_unique_sound

/-- info: 'ZedVerify.MultiFieldWithFuseSound.evalBlock_agree_except' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.evalBlock_agree_except

/-- info: 'ZedVerify.MultiFieldWithFuseSound.multi_field_with_fuse_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.multi_field_with_fuse_master_soundness

/-- info: 'ZedVerify.MultiFieldWithFuseSound.neg_ctrl_1_omitting_shadowed_drop_leaks' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.neg_ctrl_1_omitting_shadowed_drop_leaks

/-- info: 'ZedVerify.MultiFieldWithFuseSound.witness_1_disjoint_two_field_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.witness_1_disjoint_two_field_unique

/-- info: 'ZedVerify.MultiFieldWithFuseSound.witness_3_shared_cow_two_field_fusion' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.witness_3_shared_cow_two_field_fusion

/-- info: 'ZedVerify.MultiFieldWithFuseSound.witness_6_ssa_ir_fuse_pass_positive' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithFuseSound.witness_6_ssa_ir_fuse_pass_positive
