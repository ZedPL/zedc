/-
  Wave 59 — Stage 1 S38 Nested Or-Pattern Alternative Binding Equivalence &
  Record-Pattern Dispatch Over Struct Unions (`CLAUDE_AUDIT` S38).

  Formalizes:
  1. Concrete struct-union schemas (`StructLayout`, `UnionSchema`), typed runtime values
     (`Val`, `PrimTy`, `valMatchesSchema`), and checked runtime field/pair projections
     (`FieldFault`, `ReadRes`, `safeSlotRead`, `evalPath`).
  2. Nested pattern AST (`Pat`) supporting wildcards, binders, int/bool literals, pairs,
     explicit struct constructors (`.ctor`), structural record patterns (`.record`) over
     struct unions, and arbitrarily nested or-patterns (`.orPat`), together with big-step
     left-to-right reference semantics (`evalPat`) and nested `.orPat` flattening (`flattenOrPat`).
  3. Static S38 alternative binding-set and type equivalence checker (`patBindSig`, modeling
     `lower_pat_or.zed:collect_or_arm_vals`), proving that every alternative of a validated
     or-pattern binds the exact same variable domain with identical types at runtime.
  4. Sound SSA CFG lowering (`lowerPatToSsa`, `compilePatToSsa`) with per-variant tag-arity
     record-pattern dispatch over struct unions and SSA block-parameter join continuations,
     proving exact semantic preservation, zero runtime faults, totality, and layout-permutation
     independence across struct union variants.
  5. Buggy lowering models (`compileBuggyFirstAlt`, `compileBuggyFirstStructRecord`) and executable
     counterexample / negative-control / end-to-end verification theorems proved via `decide`.

  Zero-trust: pure Lean 4 core (no Mathlib), zero `sorry`/`admit`/`axiom`/`unsafe`/
  `implemented_by`/`extern`/`opaque`/`native_decide`/`partial`/`Classical.choice`.
-/

namespace ZedVerify.Stage1S38NestedOrPatRecordUnionSound

/-! ### 1. Core Identifiers, Struct-Union Schema, Values, and Checked Memory Access -/

abbrev VarId := Nat
abbrev TagId := Nat
abbrev FieldName := Nat
abbrev SlotIdx := Nat

/-- Primitive / leaf value types tracked by Stage 1 pattern lowering. -/
inductive PrimTy where
  | tyInt
  | tyBool
  | tyStr
  | tyPair
  | tyStruct (tag : TagId)
  deriving Repr, BEq, DecidableEq

/-- Layout of one struct variant in a tagged struct union: tag ID and ordered `(fieldName, type)` slots. -/
structure StructLayout where
  tagId : TagId
  fields : List (FieldName × PrimTy)
  deriving Repr, BEq, DecidableEq

/-- A tagged struct union schema: finite list of struct variant layouts. -/
abbrev UnionSchema := List StructLayout

/-- Look up a struct layout by its runtime tag ID. -/
def lookupLayout : UnionSchema → TagId → Option StructLayout
  | [], _ => none
  | l :: rest, t => if l.tagId == t then some l else lookupLayout rest t

/-- Look up a field's `(slotIdx, fieldType)` within a struct layout. -/
def lookupFieldSlotAux : SlotIdx → List (FieldName × PrimTy) → FieldName → Option (SlotIdx × PrimTy)
  | _, [], _ => none
  | idx, (fnm, fty) :: rest, target =>
      if fnm == target then some (idx, fty) else lookupFieldSlotAux (idx + 1) rest target

def lookupFieldSlot (l : StructLayout) (fnm : FieldName) : Option (SlotIdx × PrimTy) :=
  lookupFieldSlotAux 0 l.fields fnm

/-- Well-formedness predicate: all struct layouts in a union schema have distinct `tagId`s. -/
def tagNotInSchema (t : TagId) : UnionSchema → Prop
  | [] => True
  | l :: rest => l.tagId ≠ t ∧ tagNotInSchema t rest

def UniqueTags : UnionSchema → Prop
  | [] => True
  | l :: rest => tagNotInSchema l.tagId rest ∧ UniqueTags rest

/-- Runtime values: integers, booleans, RC-tracked string IDs, pairs, and tagged struct instances. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (sid : Nat)
  | vPair (fst snd : Val)
  | vStruct (tag : TagId) (slots : List Val)

/-- Constructive axiom-free integer equality (avoids `Classical.choice`). -/
def intEq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- Decidable structural equality on `Val`. -/
def valEq : Val → Val → Bool
  | .vInt a, .vInt b => intEq a b
  | .vBool a, .vBool b => a == b
  | .vStr a, .vStr b => a == b
  | .vPair a1 a2, .vPair b1 b2 => valEq a1 b1 && valEq a2 b2
  | .vStruct t1 s1, .vStruct t2 s2 => t1 == t2 && valListEq s1 s2
  | _, _ => false
where
  valListEq : List Val → List Val → Bool
    | [], [] => true
    | x :: xs, y :: ys => valEq x y && valListEq xs ys
    | _, _ => false

instance : BEq Val := ⟨valEq⟩

/-- Runtime primitive type tag of a value. -/
def valPrimTy : Val → PrimTy
  | .vInt _ => .tyInt
  | .vBool _ => .tyBool
  | .vStr _ => .tyStr
  | .vPair _ _ => .tyPair
  | .vStruct t _ => .tyStruct t

/-- Checks that a runtime value's tagged struct slots match their declared `UnionSchema` types. -/
def valMatchesSchema (schema : UnionSchema) : Val → Bool
  | .vInt _ => true
  | .vBool _ => true
  | .vStr _ => true
  | .vPair a b => valMatchesSchema schema a && valMatchesSchema schema b
  | .vStruct t slots =>
      match lookupLayout schema t with
      | none => false
      | some l => slotsMatchFields schema l.fields slots
where
  slotsMatchFields (schema : UnionSchema) : List (FieldName × PrimTy) → List Val → Bool
    | [], [] => true
    | (_, fty) :: fs, v :: vs =>
        decide (valPrimTy v = fty) && valMatchesSchema schema v && slotsMatchFields schema fs vs
    | _, _ => false

/-- Explicit runtime faults for unchecked or miscompiled slot/pair projections. -/
inductive FieldFault where
  | tagMismatch (expected actual : TagId)
  | slotOob (idx len : Nat)
  | nonStructRead
  | nonPairRead
  deriving Repr, BEq, DecidableEq

/-- Checked result of a runtime access path evaluation. -/
inductive ReadRes (α : Type) where
  | ok (a : α)
  | fault (f : FieldFault)
  deriving Repr, BEq

/-- Checked struct slot projection requiring exact runtime `expectedTag` and in-bounds `idx`. -/
def safeSlotRead (v : Val) (expectedTag : TagId) (idx : SlotIdx) : ReadRes Val :=
  match v with
  | .vStruct t slots =>
      if t == expectedTag then
        match slots[idx]? with
        | some fv => .ok fv
        | none => .fault (.slotOob idx slots.length)
      else .fault (.tagMismatch expectedTag t)
  | _ => .fault .nonStructRead

/-- Checked pair projections. -/
def safePairFst : Val → ReadRes Val
  | .vPair a _ => .ok a
  | _ => .fault .nonPairRead

def safePairSnd : Val → ReadRes Val
  | .vPair _ b => .ok b
  | _ => .fault .nonPairRead

/-! ### 2. Pattern AST, Big-Step Reference Semantics, and Nested Or-Pattern Flattening -/

/-- Pattern AST supporting nested or-patterns, pairs, explicit struct constructors, and
    structural record patterns dispatched over struct unions. -/
inductive Pat where
  | wild
  | var (x : VarId)
  | litInt (n : Int)
  | litBool (b : Bool)
  | pair (fst snd : Pat)
  | ctor (tag : TagId) (fields : List (FieldName × Pat))
  | record (fields : List (FieldName × Pat))
  | orPat (alts : List Pat)

/-- Runtime binding environment (association list preserving left-to-right binding order). -/
abbrev Env := List (VarId × Val)

def envKeys (env : Env) : List VarId :=
  env.map Prod.fst

def envLookup : Env → VarId → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envLookup rest x

/-- Decidable environment equality (via `valEq`). -/
def envEq : Env → Env → Bool
  | [], [] => true
  | (k1, v1) :: r1, (k2, v2) :: r2 => (k1 == k2) && valEq v1 v2 && envEq r1 r2
  | _, _ => false

/-- Reference big-step pattern matching semantics (`evalPat`).
    - `.orPat alts` uses left-to-right first-match semantics.
    - `.record fps` dispatches dynamically on the scrutinee's struct tag via `lookupLayout`,
      resolving each pattern field to that variant's exact slot index. -/
def evalPat (schema : UnionSchema) : Pat → Val → Option Env
  | .wild, _ => some []
  | .var x, v => some [(x, v)]
  | .litInt n, .vInt k => if intEq k n then some [] else none
  | .litInt _, _ => none
  | .litBool b, .vBool c => if c == b then some [] else none
  | .litBool _, _ => none
  | .pair p1 p2, .vPair v1 v2 =>
      match evalPat schema p1 v1 with
      | none => none
      | some e1 =>
          match evalPat schema p2 v2 with
          | none => none
          | some e2 => some (e1 ++ e2)
  | .pair _ _, _ => none
  | .ctor tag fps, .vStruct t slots =>
      match lookupLayout schema tag with
      | none => none
      | some l =>
          if t == tag && slots.length == l.fields.length then
            evalFieldPats schema l slots fps
          else none
  | .ctor _ _, _ => none
  | .record fps, .vStruct t slots =>
      match lookupLayout schema t with
      | none => none
      | some l =>
          if slots.length == l.fields.length then
            evalFieldPats schema l slots fps
          else none
  | .record _, _ => none
  | .orPat alts, v => evalOrAlts schema alts v
where
  evalFieldPats (schema : UnionSchema) (l : StructLayout) (slots : List Val) :
      List (FieldName × Pat) → Option Env
    | [] => some []
    | (fnm, sp) :: rest =>
        match lookupFieldSlot l fnm with
        | none => none
        | some (idx, _) =>
            match slots[idx]? with
            | none => none
            | some fv =>
                match evalPat schema sp fv with
                | none => none
                | some e1 =>
                    match evalFieldPats schema l slots rest with
                    | none => none
                    | some e2 => some (e1 ++ e2)
  evalOrAlts (schema : UnionSchema) : List Pat → Val → Option Env
    | [], _ => none
    | a :: rest, v =>
        match evalPat schema a v with
        | some env => some env
        | none => evalOrAlts schema rest v

/-- Iteratively flattens nested `.orPat` trees into a left-to-right leaf list
    (modeling `lower_pat_or.zed:flatten_or_atom_tags`). -/
def flattenOrPat : Pat → List Pat
  | .orPat alts => flattenOrList alts
  | p => [p]
where
  flattenOrList : List Pat → List Pat
    | [] => []
    | a :: rest => flattenOrPat a ++ flattenOrList rest

/-- Theorem 1 (Or-List Append Decomposition): Left-to-right `evalOrAlts` distributes over `++`. -/
theorem evalOrAlts_append (schema : UnionSchema) (v : Val) :
    ∀ (xs ys : List Pat),
      evalPat.evalOrAlts schema (xs ++ ys) v =
        match evalPat.evalOrAlts schema xs v with
        | some env => some env
        | none => evalPat.evalOrAlts schema ys v
  | [], ys => by simp [evalPat.evalOrAlts]
  | x :: xs, ys => by
      simp only [List.cons_append, evalPat.evalOrAlts]
      cases evalPat schema x v with
      | some env => rfl
      | none => exact evalOrAlts_append schema v xs ys

/-- Theorem 2 (Nested Or-Pattern Flattening Equivalence): Flattening nested `.orPat` trees
    preserves exact `evalPat` semantics for every schema and value. -/
theorem evalOrAlts_flattenOrPat_equiv (schema : UnionSchema) (v : Val) :
    ∀ p : Pat, evalPat.evalOrAlts schema (flattenOrPat p) v = evalPat schema p v
  | .wild => by simp [flattenOrPat, evalPat.evalOrAlts, evalPat]
  | .var x => by simp [flattenOrPat, evalPat.evalOrAlts, evalPat]
  | .litInt n => by
      simp only [flattenOrPat, evalPat.evalOrAlts]
      cases evalPat schema (.litInt n) v <;> rfl
  | .litBool b => by
      simp only [flattenOrPat, evalPat.evalOrAlts]
      cases evalPat schema (.litBool b) v <;> rfl
  | .pair p1 p2 => by
      simp only [flattenOrPat, evalPat.evalOrAlts]
      cases evalPat schema (.pair p1 p2) v <;> rfl
  | .ctor tag fps => by
      simp only [flattenOrPat, evalPat.evalOrAlts]
      cases evalPat schema (.ctor tag fps) v <;> rfl
  | .record fps => by
      simp only [flattenOrPat, evalPat.evalOrAlts]
      cases evalPat schema (.record fps) v <;> rfl
  | .orPat alts => by
      simp only [flattenOrPat, evalPat]
      exact evalOrAlts_flattenOrList_equiv schema v alts
where
  evalOrAlts_flattenOrList_equiv (schema : UnionSchema) (v : Val) :
      ∀ alts : List Pat,
        evalPat.evalOrAlts schema (flattenOrPat.flattenOrList alts) v =
          evalPat.evalOrAlts schema alts v
    | [] => rfl
    | a :: rest => by
        simp only [flattenOrPat.flattenOrList, evalPat.evalOrAlts]
        rw [evalOrAlts_append, evalOrAlts_flattenOrPat_equiv schema v a]
        cases evalPat schema a v with
        | some env => rfl
        | none => exact evalOrAlts_flattenOrList_equiv schema v rest

/-- Theorem 3 (Or-Pattern Associativity): `((p1 | p2) | p3)` and `(p1 | (p2 | p3))` are
    semantically identical under `evalPat`. -/
theorem evalPat_or_assoc (schema : UnionSchema) (p1 p2 p3 : Pat) (v : Val) :
    evalPat schema (.orPat [.orPat [p1, p2], p3]) v =
      evalPat schema (.orPat [p1, .orPat [p2, p3]]) v := by
  simp only [evalPat, evalPat.evalOrAlts]
  cases evalPat schema p1 v with
  | some e1 => rfl
  | none =>
      cases evalPat schema p2 v with
      | some e2 => rfl
      | none =>
          cases evalPat schema p3 v <;> rfl

/-! ### 3. Static S38 Binding-Set & Type Equivalence (`patBindSig`) -/

/-- Canonical binding signature: ordered list of `(VarId, Option PrimTy)`.
    `some t` means statically known primitive type `t`; `none` means polymorphic/union scrutinee. -/
abbrev BindSig := List (VarId × Option PrimTy)

/-- Static S38 pattern validation errors (modeling `lower_pat.zed` / `lower_pat_or.zed`). -/
inductive CheckErr where
  | emptyOr
  | bindingMismatch
  | typeMismatch
  | unknownCtor (tag : TagId)
  | unknownField (fnm : FieldName)
  | noMatchingUnionVariant
  deriving Repr, BEq, DecidableEq

inductive CheckRes (α : Type) where
  | ok (a : α)
  | err (e : CheckErr)
  deriving Repr, BEq, DecidableEq

/-- Checks whether two binding signatures agree on variable names and types. -/
def checkSigCompat : BindSig → BindSig → CheckRes Unit
  | [], [] => .ok ()
  | (x1, t1) :: r1, (x2, t2) :: r2 =>
      if x1 ≠ x2 then .err .bindingMismatch
      else if t1 ≠ t2 then .err .typeMismatch
      else checkSigCompat r1 r2
  | _, _ => .err .bindingMismatch

/-- Returns `true` iff struct layout `l` contains every field named in `fps`. -/
def layoutHasAllFields (l : StructLayout) : List (FieldName × Pat) → Bool
  | [] => true
  | (fnm, _) :: rest => (lookupFieldSlot l fnm).isSome && layoutHasAllFields l rest

/-- Returns all layouts in `schema` that contain every field in `fps`. -/
def matchingLayouts (schema : UnionSchema) (fps : List (FieldName × Pat)) : UnionSchema :=
  schema.filter (fun l => layoutHasAllFields l fps)

/-- Helper iterating over matching union variants for a `.record` pattern (keeps `patBindSig`
    strictly structurally recursive on `Pat`). -/
def checkRecordVariantsAux (sig0 : BindSig) (onLayout : StructLayout → CheckRes BindSig) :
    UnionSchema → CheckRes BindSig
  | [] => .ok sig0
  | l :: rest =>
      match onLayout l with
      | .err e => .err e
      | .ok sigL =>
          match checkSigCompat sig0 sigL with
          | .err e => .err e
          | .ok () => checkRecordVariantsAux sig0 onLayout rest

/-- Static S38 binding-signature checker for patterns (including nested `.orPat` and `.record`
    over struct unions). Validates that:
    - Every `.orPat` alternative binds the exact same variables in the same order with identical types.
    - Every `.record` pattern matches at least one variant in `schema`, and all matching variants
      agree on the resulting binding signature. -/
def patBindSig (schema : UnionSchema) (scrutTy : Option PrimTy) : Pat → CheckRes BindSig
  | .wild => .ok []
  | .var x => .ok [(x, scrutTy)]
  | .litInt _ => .ok []
  | .litBool _ => .ok []
  | .pair p1 p2 =>
      match patBindSig schema none p1 with
      | .err e => .err e
      | .ok s1 =>
          match patBindSig schema none p2 with
          | .err e => .err e
          | .ok s2 => .ok (s1 ++ s2)
  | .ctor tag fps =>
      match lookupLayout schema tag with
      | none => .err (.unknownCtor tag)
      | some l => fieldPatsBindSig schema l fps
  | .record fps =>
      match matchingLayouts schema fps with
      | [] => .err .noMatchingUnionVariant
      | l0 :: rest =>
          match fieldPatsBindSig schema l0 fps with
          | .err e => .err e
          | .ok sig0 => checkRecordVariantsAux sig0 (fun l => fieldPatsBindSig schema l fps) rest
  | .orPat [] => .err .emptyOr
  | .orPat (a :: rest) =>
      match patBindSig schema scrutTy a with
      | .err e => .err e
      | .ok sig0 => checkOrAltsSig schema scrutTy sig0 rest
where
  fieldPatsBindSig (schema : UnionSchema) (l : StructLayout) :
      List (FieldName × Pat) → CheckRes BindSig
    | [] => .ok []
    | (fnm, sp) :: rest =>
        match lookupFieldSlot l fnm with
        | none => .err (.unknownField fnm)
        | some (_, fty) =>
            match patBindSig schema (some fty) sp with
            | .err e => .err e
            | .ok s1 =>
                match fieldPatsBindSig schema l rest with
                | .err e => .err e
                | .ok s2 => .ok (s1 ++ s2)
  checkOrAltsSig (schema : UnionSchema) (scrutTy : Option PrimTy) (sig0 : BindSig) :
      List Pat → CheckRes BindSig
    | [] => .ok sig0
    | a :: rest =>
        match patBindSig schema scrutTy a with
        | .err e => .err e
        | .ok sigA =>
            match checkSigCompat sig0 sigA with
            | .err e => .err e
            | .ok () => checkOrAltsSig schema scrutTy sig0 rest

/-- Checks whether a runtime value satisfies an optional static `PrimTy`. -/
def valMatchesOptTy (v : Val) : Option PrimTy → Bool
  | none => true
  | some t => decide (valPrimTy v = t)

/-- Checks that a runtime `Env` matches a static `BindSig` in exact variable order and types. -/
def envMatchesSig : Env → BindSig → Bool
  | [], [] => true
  | (k, v) :: erest, (x, ty) :: srest =>
      (k == x) && valMatchesOptTy v ty && envMatchesSig erest srest
  | _, _ => false

/-- Lemma: `checkSigCompat s1 s2 = .ok ()` implies `s1 = s2`. -/
theorem checkSigCompat_eq : ∀ {s1 s2 : BindSig}, checkSigCompat s1 s2 = .ok () → s1 = s2
  | [], [], _ => rfl
  | (x1, t1) :: r1, (x2, t2) :: r2, h => by
      simp only [checkSigCompat] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hne_x hne_t
          have hx : x1 = x2 := by
            cases Decidable.em (x1 = x2) with
            | inl he => exact he
            | inr hne => exact absurd hne hne_x
          have ht : t1 = t2 := by
            cases Decidable.em (t1 = t2) with
            | inl he => exact he
            | inr hne => exact absurd hne hne_t
          subst hx; subst ht
          rw [checkSigCompat_eq h]
  | [], _ :: _, h => by simp [checkSigCompat] at h
  | _ :: _, [], h => by simp [checkSigCompat] at h

/-- Lemma: `envMatchesSig` distributes over `++`. -/
theorem envMatchesSig_append :
    ∀ {e1 e2 : Env} {s1 s2 : BindSig},
      envMatchesSig e1 s1 = true → envMatchesSig e2 s2 = true →
      envMatchesSig (e1 ++ e2) (s1 ++ s2) = true
  | [], _, [], _, _, h2 => h2
  | (k, v) :: e1, e2, (x, ty) :: s1, s2, h1, h2 => by
      simp only [List.cons_append, envMatchesSig, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, envMatchesSig_append h1.2 h2⟩
  | [], _, _ :: _, _, h1, _ => by simp [envMatchesSig] at h1
  | _ :: _, _, [], _, h1, _ => by simp [envMatchesSig] at h1

/-- Lemma: Matching a `BindSig` determines the exact runtime `envKeys`. -/
theorem envMatchesSig_keys :
    ∀ {env : Env} {sig : BindSig}, envMatchesSig env sig = true → envKeys env = sig.map Prod.fst
  | [], [], _ => rfl
  | (k, v) :: erest, (x, ty) :: srest, h => by
      simp only [envMatchesSig, Bool.and_eq_true] at h
      have hkx : k = x := Nat.eq_of_beq_eq_true h.1.1
      have hTail := envMatchesSig_keys h.2
      simp only [envKeys, List.map_cons, hkx]
      exact congrArg (x :: ·) hTail
  | [], _ :: _, h => by simp [envMatchesSig] at h
  | _ :: _, [], h => by simp [envMatchesSig] at h

/-- Lemma: `lookupFieldSlotAux` returns an index in `[base, base + fields.length)`. -/
theorem lookupFieldSlotAux_bounds :
    ∀ (base : Nat) (fields : List (FieldName × PrimTy)) (fnm : FieldName)
      (idx : Nat) (fty : PrimTy),
      lookupFieldSlotAux base fields fnm = some (idx, fty) →
      base ≤ idx ∧ idx < base + fields.length
  | _, [], _, _, _, h => by simp [lookupFieldSlotAux] at h
  | base, (f0, t0) :: rest, fnm, idx, fty, h => by
      simp only [lookupFieldSlotAux] at h
      split at h
      · cases h
        exact ⟨Nat.le_refl _, by simp⟩
      · have ⟨hLo, hHi⟩ := lookupFieldSlotAux_bounds (base + 1) rest fnm idx fty h
        exact ⟨by omega, by simp only [List.length_cons]; omega⟩

/-- Lemma: `lookupFieldSlotAux` returns a valid slot index whose value matches `fty`
    whenever `slotsMatchFields` holds. -/
theorem lookupFieldSlotAux_sound (schema : UnionSchema) :
    ∀ (base : Nat) (fields : List (FieldName × PrimTy)) (slots : List Val)
      (fnm : FieldName) (idx : Nat) (fty : PrimTy),
      valMatchesSchema.slotsMatchFields schema fields slots = true →
      lookupFieldSlotAux base fields fnm = some (idx, fty) →
      ∃ fv, slots[idx - base]? = some fv ∧ valPrimTy fv = fty ∧ valMatchesSchema schema fv = true
  | _, [], _, _, _, _, _, h => by simp [lookupFieldSlotAux] at h
  | _, _ :: _, [], _, _, _, hm, _ => by simp [valMatchesSchema.slotsMatchFields] at hm
  | base, (f0, t0) :: frest, v0 :: srest, fnm, idx, fty, hm, h => by
      simp only [valMatchesSchema.slotsMatchFields, Bool.and_eq_true, decide_eq_true_eq] at hm
      simp only [lookupFieldSlotAux] at h
      split at h
      · cases h
        refine ⟨v0, ?_, hm.1.1, hm.1.2⟩
        simp
      · have hRec := lookupFieldSlotAux_sound schema (base + 1) frest srest fnm idx fty hm.2 h
        rcases hRec with ⟨fv, hGet, hTy, hOk⟩
        have ⟨hGe, _⟩ := lookupFieldSlotAux_bounds (base + 1) frest fnm idx fty h
        have hSub : idx - base = (idx - (base + 1)) + 1 := by omega
        refine ⟨fv, ?_, hTy, hOk⟩
        rw [hSub]
        exact hGet

/-- Lemma: `checkRecordVariantsAux` always returns its accumulator `sig0` on success. -/
theorem checkRecordVariantsAux_eq_sig0 (onLayout : StructLayout → CheckRes BindSig) :
    ∀ {sig0 sigOut : BindSig} {ls : UnionSchema},
      checkRecordVariantsAux sig0 onLayout ls = .ok sigOut → sigOut = sig0
  | _, _, [], h => by simp [checkRecordVariantsAux] at h; exact h.symm
  | sig0, sigOut, l0 :: rest, h => by
      simp only [checkRecordVariantsAux] at h
      cases hF : onLayout l0 with
      | err e => simp [hF] at h
      | ok sigL =>
          simp only [hF] at h
          cases hC : checkSigCompat sig0 sigL with
          | err e => simp [hC] at h
          | ok u =>
              cases u; simp only [hC] at h
              exact checkRecordVariantsAux_eq_sig0 onLayout h

/-- Lemma: Every layout `l ∈ ls` satisfies `onLayout l = .ok sig0` when `checkRecordVariantsAux` succeeds. -/
theorem checkRecordVariantsAux_mem (onLayout : StructLayout → CheckRes BindSig) :
    ∀ {sig0 : BindSig} {ls : UnionSchema} {l : StructLayout},
      checkRecordVariantsAux sig0 onLayout ls = .ok sig0 →
      l ∈ ls →
      onLayout l = .ok sig0
  | _, [], _, _, hMem => by cases hMem
  | sig0, l0 :: rest, l, hCheck, hMem => by
      simp only [checkRecordVariantsAux] at hCheck
      cases hF : onLayout l0 with
      | err e => simp [hF] at hCheck
      | ok sigL =>
          simp only [hF] at hCheck
          cases hC : checkSigCompat sig0 sigL with
          | err e => simp [hC] at hCheck
          | ok u =>
              cases u
              simp only [hC] at hCheck
              have hEq := checkSigCompat_eq hC
              cases hMem with
              | head => rw [hF, ← hEq]
              | tail _ hTail => exact checkRecordVariantsAux_mem onLayout hCheck hTail

/-- Lemma: `checkOrAltsSig` always returns `sig0` on success. -/
theorem checkOrAltsSig_eq_sig0 (schema : UnionSchema) (scrutTy : Option PrimTy) :
    ∀ {sig0 sigOut : BindSig} {alts : List Pat},
      patBindSig.checkOrAltsSig schema scrutTy sig0 alts = .ok sigOut → sigOut = sig0
  | _, _, [], h => by simp [patBindSig.checkOrAltsSig] at h; exact h.symm
  | sig0, sigOut, a :: rest, h => by
      simp only [patBindSig.checkOrAltsSig] at h
      cases hA : patBindSig schema scrutTy a with
      | err e => simp [hA] at h
      | ok sigA =>
          simp only [hA] at h
          cases hC : checkSigCompat sig0 sigA with
          | err e => simp [hC] at h
          | ok u =>
              cases u; simp only [hC] at h
              exact checkOrAltsSig_eq_sig0 schema scrutTy h

/-- Theorem 4 (S38 Static Or-Alternative Signature Uniformity): If `patBindSig` accepts
    `.orPat alts` with signature `sig`, then EVERY alternative `a ∈ alts` has the exact same
    binding signature `sig`. -/
theorem orPat_all_alts_same_sig (schema : UnionSchema) (scrutTy : Option PrimTy)
    {alts : List Pat} {sig : BindSig}
    (hOk : patBindSig schema scrutTy (.orPat alts) = .ok sig) :
    ∀ a ∈ alts, patBindSig schema scrutTy a = .ok sig := by
  cases alts with
  | nil => simp [patBindSig] at hOk
  | cons a0 rest =>
      simp only [patBindSig] at hOk
      cases h0 : patBindSig schema scrutTy a0 with
      | err e => simp [h0] at hOk
      | ok sig0 =>
          simp only [h0] at hOk
          have hEq := checkOrAltsSig_eq_sig0 schema scrutTy hOk
          subst hEq
          intro a hMem
          cases hMem with
          | head => exact h0
          | tail _ hTail =>
              clear h0
              induction rest with
              | nil => cases hTail
              | cons b bs ih =>
                  simp only [patBindSig.checkOrAltsSig] at hOk
                  cases hB : patBindSig schema scrutTy b with
                  | err e => simp [hB] at hOk
                  | ok sigB =>
                      simp only [hB] at hOk
                      cases hC : checkSigCompat sig sigB with
                      | err e => simp [hC] at hOk
                      | ok u =>
                          cases u; simp only [hC] at hOk
                          have hSigEq := checkSigCompat_eq hC
                          cases hTail with
                          | head => rw [hB, ← hSigEq]
                          | tail _ hT => exact ih hOk hT

/-- Lemma: If `evalFieldPats` succeeds on layout `l`, then `layoutHasAllFields l fps = true`. -/
theorem evalFieldPats_implies_hasAllFields (schema : UnionSchema) (l : StructLayout)
    (slots : List Val) :
    ∀ {fps : List (FieldName × Pat)} {env : Env},
      evalPat.evalFieldPats schema l slots fps = some env →
      layoutHasAllFields l fps = true
  | [], _, _ => rfl
  | (fnm, sp) :: rest, env, h => by
      simp only [evalPat.evalFieldPats] at h
      cases hSlot : lookupFieldSlot l fnm with
      | none => simp [hSlot] at h
      | some p =>
          rcases p with ⟨idx, fty⟩
          simp only [hSlot] at h
          cases hGet : slots[idx]? with
          | none => simp [hGet] at h
          | some fv =>
              simp only [hGet] at h
              cases hSub : evalPat schema sp fv with
              | none => simp [hSub] at h
              | some e1 =>
                  simp only [hSub] at h
                  cases hRest : evalPat.evalFieldPats schema l slots rest with
                  | none => simp [hRest] at h
                  | some e2 =>
                      simp only [layoutHasAllFields, hSlot, Option.isSome_some, Bool.true_and]
                      exact evalFieldPats_implies_hasAllFields schema l slots hRest

/-- Lemma: `lookupLayout schema t = some l` implies `l ∈ schema`. -/
theorem lookupLayout_mem :
    ∀ {schema : UnionSchema} {t : TagId} {l : StructLayout},
      lookupLayout schema t = some l → l ∈ schema
  | [], _, _, h => by simp [lookupLayout] at h
  | l0 :: rest, t, l, h => by
      simp only [lookupLayout] at h
      split at h
      · cases h; exact List.Mem.head _
      · exact List.Mem.tail _ (lookupLayout_mem h)

/-- Theorem 5 (Runtime Binding-Signature Preservation): For any schema-valid value `v` matching
    `scrutTy`, if `patBindSig schema scrutTy p = .ok sig` and `evalPat schema p v = some env`,
    then `envMatchesSig env sig = true`. -/
theorem evalPat_respects_bindSig (schema : UnionSchema) :
    ∀ (p : Pat) (scrutTy : Option PrimTy) (v : Val) (sig : BindSig) (env : Env),
      valMatchesSchema schema v = true →
      valMatchesOptTy v scrutTy = true →
      patBindSig schema scrutTy p = .ok sig →
      evalPat schema p v = some env →
      envMatchesSig env sig = true
  | .wild, _, _, _, _, _, _, hSig, hEval => by
      simp only [patBindSig] at hSig; cases hSig
      simp only [evalPat] at hEval; cases hEval
      rfl
  | .var x, scrutTy, v, sig, env, _, hTy, hSig, hEval => by
      simp only [patBindSig] at hSig; cases hSig
      simp only [evalPat] at hEval; cases hEval
      have hxRefl : (x == x) = true := Nat.beq_refl x
      simp only [envMatchesSig, hxRefl, hTy, Bool.true_and]
  | .litInt n, _, v, sig, env, _, _, hSig, hEval => by
      simp only [patBindSig] at hSig; cases hSig
      cases v with
      | vInt k =>
          simp only [evalPat] at hEval
          split at hEval <;> cases hEval
          rfl
      | vBool _ => simp [evalPat] at hEval
      | vStr _ => simp [evalPat] at hEval
      | vPair _ _ => simp [evalPat] at hEval
      | vStruct _ _ => simp [evalPat] at hEval
  | .litBool b, _, v, sig, env, _, _, hSig, hEval => by
      simp only [patBindSig] at hSig; cases hSig
      cases v with
      | vBool c =>
          simp only [evalPat] at hEval
          split at hEval <;> cases hEval
          rfl
      | vInt _ => simp [evalPat] at hEval
      | vStr _ => simp [evalPat] at hEval
      | vPair _ _ => simp [evalPat] at hEval
      | vStruct _ _ => simp [evalPat] at hEval
  | .pair p1 p2, _, v, sig, env, hVal, _, hSig, hEval => by
      simp only [patBindSig] at hSig
      cases hS1 : patBindSig schema none p1 with
      | err e => simp [hS1] at hSig
      | ok s1 =>
          simp only [hS1] at hSig
          cases hS2 : patBindSig schema none p2 with
          | err e => simp [hS2] at hSig
          | ok s2 =>
              simp only [hS2] at hSig; cases hSig
              cases v with
              | vPair v1 v2 =>
                  simp only [valMatchesSchema, Bool.and_eq_true] at hVal
                  simp only [evalPat] at hEval
                  cases hE1 : evalPat schema p1 v1 with
                  | none => simp [hE1] at hEval
                  | some e1 =>
                      simp only [hE1] at hEval
                      cases hE2 : evalPat schema p2 v2 with
                      | none => simp [hE2] at hEval
                      | some e2 =>
                          simp only [hE2] at hEval; cases hEval
                          exact envMatchesSig_append
                            (evalPat_respects_bindSig schema p1 none v1 s1 e1 hVal.1 rfl hS1 hE1)
                            (evalPat_respects_bindSig schema p2 none v2 s2 e2 hVal.2 rfl hS2 hE2)
              | vInt _ => simp [evalPat] at hEval
              | vBool _ => simp [evalPat] at hEval
              | vStr _ => simp [evalPat] at hEval
              | vStruct _ _ => simp [evalPat] at hEval
  | .ctor tag fps, _, v, sig, env, hVal, _, hSig, hEval => by
      simp only [patBindSig] at hSig
      cases hL : lookupLayout schema tag with
      | none => simp [hL] at hSig
      | some l =>
          simp only [hL] at hSig
          cases v with
          | vStruct t slots =>
              simp only [evalPat, hL] at hEval
              split at hEval
              · rename_i hCond
                simp only [Bool.and_eq_true] at hCond
                have hTagEq : t = tag := Nat.eq_of_beq_eq_true hCond.1
                subst hTagEq
                simp only [valMatchesSchema, hL] at hVal
                exact evalFieldPats_respects_bindSig schema l slots fps sig env hVal hSig hEval
              · cases hEval
          | vInt _ => simp [evalPat] at hEval
          | vBool _ => simp [evalPat] at hEval
          | vStr _ => simp [evalPat] at hEval
          | vPair _ _ => simp [evalPat] at hEval
  | .record fps, _, v, sig, env, hVal, _, hSig, hEval => by
      cases v with
      | vStruct t slots =>
          simp only [evalPat] at hEval
          cases hL : lookupLayout schema t with
          | none => simp [hL] at hEval
          | some l =>
              simp only [hL] at hEval
              split at hEval
              · simp only [valMatchesSchema, hL] at hVal
                have hHas : layoutHasAllFields l fps = true :=
                  evalFieldPats_implies_hasAllFields schema l slots hEval
                have hMemMatch : l ∈ matchingLayouts schema fps := by
                  simp only [matchingLayouts, List.mem_filter]
                  exact ⟨lookupLayout_mem hL, hHas⟩
                simp only [patBindSig] at hSig
                cases hML : matchingLayouts schema fps with
                | nil => rw [hML] at hMemMatch; cases hMemMatch
                | cons l0 rest =>
                    rw [hML] at hSig hMemMatch
                    cases hF0 : patBindSig.fieldPatsBindSig schema l0 fps with
                    | err e => simp [hF0] at hSig
                    | ok sig0 =>
                        simp only [hF0] at hSig
                        have hEq := checkRecordVariantsAux_eq_sig0
                          (fun l => patBindSig.fieldPatsBindSig schema l fps) hSig
                        subst hEq
                        have hFl : patBindSig.fieldPatsBindSig schema l fps = .ok sig := by
                          cases hMemMatch with
                          | head => exact hF0
                          | tail _ hTail =>
                              exact checkRecordVariantsAux_mem
                                (fun l => patBindSig.fieldPatsBindSig schema l fps) hSig hTail
                        exact evalFieldPats_respects_bindSig schema l slots fps sig env hVal hFl hEval
              · cases hEval
      | vInt _ => simp [evalPat] at hEval
      | vBool _ => simp [evalPat] at hEval
      | vStr _ => simp [evalPat] at hEval
      | vPair _ _ => simp [evalPat] at hEval
  | .orPat alts, scrutTy, v, sig, env, hVal, hTy, hSig, hEval => by
      have hAll := orPat_all_alts_same_sig schema scrutTy hSig
      simp only [evalPat] at hEval
      exact evalOrAlts_respects_bindSig schema scrutTy v sig env alts hVal hTy hAll hEval
where
  evalFieldPats_respects_bindSig (schema : UnionSchema) (l : StructLayout) (slots : List Val) :
      ∀ (fps : List (FieldName × Pat)) (sig : BindSig) (env : Env),
        valMatchesSchema.slotsMatchFields schema l.fields slots = true →
        patBindSig.fieldPatsBindSig schema l fps = .ok sig →
        evalPat.evalFieldPats schema l slots fps = some env →
        envMatchesSig env sig = true
    | [], sig, env, _, hSig, hEval => by
        simp only [patBindSig.fieldPatsBindSig] at hSig; cases hSig
        simp only [evalPat.evalFieldPats] at hEval; cases hEval
        rfl
    | (fnm, sp) :: rest, sig, env, hSlots, hSig, hEval => by
        simp only [patBindSig.fieldPatsBindSig] at hSig
        cases hSlot : lookupFieldSlot l fnm with
        | none => simp [hSlot] at hSig
        | some p =>
            rcases p with ⟨idx, fty⟩
            simp only [hSlot] at hSig
            cases hS1 : patBindSig schema (some fty) sp with
            | err e => simp [hS1] at hSig
            | ok s1 =>
                simp only [hS1] at hSig
                cases hS2 : patBindSig.fieldPatsBindSig schema l rest with
                | err e => simp [hS2] at hSig
                | ok s2 =>
                    simp only [hS2] at hSig; cases hSig
                    simp only [evalPat.evalFieldPats, hSlot] at hEval
                    have hFound := lookupFieldSlotAux_sound schema 0 l.fields slots fnm idx fty hSlots hSlot
                    rcases hFound with ⟨fv, hGet, hFvTy, hFvOk⟩
                    simp only [Nat.sub_zero] at hGet
                    simp only [hGet] at hEval
                    cases hE1 : evalPat schema sp fv with
                    | none => simp [hE1] at hEval
                    | some e1 =>
                        simp only [hE1] at hEval
                        cases hE2 : evalPat.evalFieldPats schema l slots rest with
                        | none => simp [hE2] at hEval
                        | some e2 =>
                            simp only [hE2] at hEval; cases hEval
                            have hOptTy : valMatchesOptTy fv (some fty) = true := by
                              simp [valMatchesOptTy, hFvTy]
                            exact envMatchesSig_append
                              (evalPat_respects_bindSig schema sp (some fty) fv s1 e1 hFvOk hOptTy hS1 hE1)
                              (evalFieldPats_respects_bindSig schema l slots rest s2 e2 hSlots hS2 hE2)
  evalOrAlts_respects_bindSig (schema : UnionSchema) (scrutTy : Option PrimTy) (v : Val)
      (sig : BindSig) (env : Env) :
      ∀ (alts : List Pat),
        valMatchesSchema schema v = true →
        valMatchesOptTy v scrutTy = true →
        (∀ a ∈ alts, patBindSig schema scrutTy a = .ok sig) →
        evalPat.evalOrAlts schema alts v = some env →
        envMatchesSig env sig = true
    | [], _, _, _, hEval => by simp [evalPat.evalOrAlts] at hEval
    | a :: rest, hVal, hTy, hAll, hEval => by
        simp only [evalPat.evalOrAlts] at hEval
        cases hA : evalPat schema a v with
        | some e1 =>
            simp only [hA] at hEval; cases hEval
            exact evalPat_respects_bindSig schema a scrutTy v sig env hVal hTy
              (hAll a (List.Mem.head _)) hA
        | none =>
            simp only [hA] at hEval
            exact evalOrAlts_respects_bindSig schema scrutTy v sig env rest hVal hTy
              (fun b hb => hAll b (List.Mem.tail _ hb)) hEval

/-- Theorem 6 (S38 Alternative Binding-Key Equivalence): Any two runtime values matching a
    validated `.orPat` (even via different alternatives) produce environments with the exact
    same ordered list of bound variable names. -/
theorem orPat_alt_binding_keys_equiv (schema : UnionSchema) (scrutTy : Option PrimTy)
    {alts : List Pat} {sig : BindSig} {v1 v2 : Val} {env1 env2 : Env}
    (hSig : patBindSig schema scrutTy (.orPat alts) = .ok sig)
    (hV1 : valMatchesSchema schema v1 = true) (hT1 : valMatchesOptTy v1 scrutTy = true)
    (hV2 : valMatchesSchema schema v2 = true) (hT2 : valMatchesOptTy v2 scrutTy = true)
    (hE1 : evalPat schema (.orPat alts) v1 = some env1)
    (hE2 : evalPat schema (.orPat alts) v2 = some env2) :
    envKeys env1 = envKeys env2 := by
  have hM1 := evalPat_respects_bindSig schema (.orPat alts) scrutTy v1 sig env1 hV1 hT1 hSig hE1
  have hM2 := evalPat_respects_bindSig schema (.orPat alts) scrutTy v2 sig env2 hV2 hT2 hSig hE2
  rw [envMatchesSig_keys hM1, envMatchesSig_keys hM2]

/-! ### 4. SSA Block-Parameter Join IR & Record-Union Dispatch Lowering -/

/-- Checked access-path step from the scrutinee root to a bound sub-value. -/
inductive AccessStep where
  | pairFst
  | pairSnd
  | structSlot (expectedTag : TagId) (slot : SlotIdx)
  deriving Repr, BEq, DecidableEq

abbrev AccessPath := List AccessStep

/-- Checked evaluation of an `AccessPath` from a runtime scrutinee. -/
def evalPath (v : Val) : AccessPath → ReadRes Val
  | [] => .ok v
  | .pairFst :: rest =>
      match safePairFst v with
      | .ok fv => evalPath fv rest
      | .fault f => .fault f
  | .pairSnd :: rest =>
      match safePairSnd v with
      | .ok sv => evalPath sv rest
      | .fault f => .fault f
  | .structSlot tag idx :: rest =>
      match safeSlotRead v tag idx with
      | .ok fv => evalPath fv rest
      | .fault f => .fault f

/-- Evaluates SSA block-parameter arguments along a jump edge to the join block. -/
def evalBlockArgs (scrut : Val) : List (VarId × AccessPath) → ReadRes Env
  | [] => .ok []
  | (x, path) :: rest =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok val =>
          match evalBlockArgs scrut rest with
          | .fault f => .fault f
          | .ok env => .ok ((x, val) :: env)

/-- Target SSA CFG with per-alternative / per-variant tag-arity dispatch and
    block-parameter join jumps (`jumpJoin`). -/
inductive SsaJoinProg where
  | fail
  | jumpJoin (args : List (VarId × AccessPath))
  | brInt (path : AccessPath) (n : Int) (thenBr elseBr : SsaJoinProg)
  | brBool (path : AccessPath) (b : Bool) (thenBr elseBr : SsaJoinProg)
  | brPair (path : AccessPath) (thenBr elseBr : SsaJoinProg)
  | brTagArity (path : AccessPath) (tag : TagId) (arity : Nat) (thenBr elseBr : SsaJoinProg)

/-- Execution outcome of an `SsaJoinProg`. -/
inductive SsaResult where
  | matched (env : Env)
  | noMatch
  | fault (f : FieldFault)

def ssaResultEq : SsaResult → SsaResult → Bool
  | .matched e1, .matched e2 => envEq e1 e2
  | .noMatch, .noMatch => true
  | .fault f1, .fault f2 => f1 == f2
  | _, _ => false

instance : BEq SsaResult := ⟨ssaResultEq⟩

/-- Operational semantics of `SsaJoinProg`. -/
def evalSsa (scrut : Val) : SsaJoinProg → SsaResult
  | .fail => .noMatch
  | .jumpJoin args =>
      match evalBlockArgs scrut args with
      | .ok env => .matched env
      | .fault f => .fault f
  | .brInt path n thenBr elseBr =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok (.vInt k) => if intEq k n then evalSsa scrut thenBr else evalSsa scrut elseBr
      | .ok _ => evalSsa scrut elseBr
  | .brBool path b thenBr elseBr =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok (.vBool c) => if c == b then evalSsa scrut thenBr else evalSsa scrut elseBr
      | .ok _ => evalSsa scrut elseBr
  | .brPair path thenBr elseBr =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok (.vPair _ _) => evalSsa scrut thenBr
      | .ok _ => evalSsa scrut elseBr
  | .brTagArity path tag arity thenBr elseBr =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok (.vStruct t slots) =>
          if t == tag && slots.length == arity then evalSsa scrut thenBr else evalSsa scrut elseBr
      | .ok _ => evalSsa scrut elseBr

/-- Per-variant tag-arity dispatch builder for `.record` patterns over a struct union
    (standalone higher-order helper so `lowerPatToSsa` is strictly structurally recursive on `Pat`). -/
def lowerRecordLayoutsAux (path : AccessPath) (fps : List (FieldName × Pat))
    (onLayout : StructLayout → SsaJoinProg) (failK : SsaJoinProg) : UnionSchema → SsaJoinProg
  | [] => failK
  | l :: rest =>
      if layoutHasAllFields l fps then
        .brTagArity path l.tagId l.fields.length (onLayout l)
          (lowerRecordLayoutsAux path fps onLayout failK rest)
      else
        lowerRecordLayoutsAux path fps onLayout failK rest

/-- Sound CPS lowering of a pattern `p` into an `SsaJoinProg`:
    - `.orPat alts` lowers each alternative into its own branch jumping to the shared `onMatch` join.
    - `.record fps` dispatches over every matching `StructLayout` in `schema`, projecting each field
      at that specific variant's slot index (`lookupFieldSlot l fnm`). -/
def lowerPatToSsa (schema : UnionSchema) (path : AccessPath) :
    Pat → List (VarId × AccessPath) →
      (List (VarId × AccessPath) → SsaJoinProg) → SsaJoinProg → SsaJoinProg
  | .wild, acc, onMatch, _ => onMatch acc
  | .var x, acc, onMatch, _ => onMatch (acc ++ [(x, path)])
  | .litInt n, acc, onMatch, failK => .brInt path n (onMatch acc) failK
  | .litBool b, acc, onMatch, failK => .brBool path b (onMatch acc) failK
  | .pair p1 p2, acc, onMatch, failK =>
      .brPair path
        (lowerPatToSsa schema (path ++ [.pairFst]) p1 acc
          (fun acc1 => lowerPatToSsa schema (path ++ [.pairSnd]) p2 acc1 onMatch failK)
          failK)
        failK
  | .ctor tag fps, acc, onMatch, failK =>
      match lookupLayout schema tag with
      | none => failK
      | some l =>
          .brTagArity path tag l.fields.length
            (lowerFieldPats schema path l fps acc onMatch failK)
            failK
  | .record fps, acc, onMatch, failK =>
      lowerRecordLayoutsAux path fps
        (fun l => lowerFieldPats schema path l fps acc onMatch failK)
        failK schema
  | .orPat alts, acc, onMatch, failK =>
      lowerOrAlts schema path alts acc onMatch failK
where
  lowerFieldPats (schema : UnionSchema) (path : AccessPath) (l : StructLayout) :
      List (FieldName × Pat) → List (VarId × AccessPath) →
        (List (VarId × AccessPath) → SsaJoinProg) → SsaJoinProg → SsaJoinProg
    | [], acc, onMatch, _ => onMatch acc
    | (fnm, sp) :: rest, acc, onMatch, failK =>
        match lookupFieldSlot l fnm with
        | none => failK
        | some (idx, _) =>
            lowerPatToSsa schema (path ++ [.structSlot l.tagId idx]) sp acc
              (fun acc1 => lowerFieldPats schema path l rest acc1 onMatch failK)
              failK
  lowerOrAlts (schema : UnionSchema) (path : AccessPath) :
      List Pat → List (VarId × AccessPath) →
        (List (VarId × AccessPath) → SsaJoinProg) → SsaJoinProg → SsaJoinProg
    | [], _, _, failK => failK
    | a :: rest, acc, onMatch, failK =>
        lowerPatToSsa schema path a acc onMatch
          (lowerOrAlts schema path rest acc onMatch failK)

/-- Top-level pattern compiler into an SSA join program. -/
def compilePatToSsa (schema : UnionSchema) (p : Pat) : SsaJoinProg :=
  lowerPatToSsa schema [] p [] .jumpJoin .fail

/-! ### 5. Main Preservation, Fault-Freedom, Totality & Layout-Dispatch Theorems -/

/-- Theorem 7 (Access-Path Compositionality): `evalPath` distributes over path append `++`. -/
theorem evalPath_append (v : Val) :
    ∀ (p1 p2 : AccessPath),
      evalPath v (p1 ++ p2) =
        match evalPath v p1 with
        | .ok mid => evalPath mid p2
        | .fault f => .fault f
  | [], p2 => rfl
  | .pairFst :: rest, p2 => by
      simp only [List.cons_append, evalPath]
      cases safePairFst v with
      | ok fv => exact evalPath_append fv rest p2
      | fault f => rfl
  | .pairSnd :: rest, p2 => by
      simp only [List.cons_append, evalPath]
      cases safePairSnd v with
      | ok sv => exact evalPath_append sv rest p2
      | fault f => rfl
  | .structSlot tag idx :: rest, p2 => by
      simp only [List.cons_append, evalPath]
      cases safeSlotRead v tag idx with
      | ok fv => exact evalPath_append fv rest p2
      | fault f => rfl

/-- Lemma: `evalBlockArgs` distributes over `++` when both segments succeed. -/
theorem evalBlockArgs_append (scrut : Val) :
    ∀ {a1 a2 : List (VarId × AccessPath)} {e1 e2 : Env},
      evalBlockArgs scrut a1 = .ok e1 →
      evalBlockArgs scrut a2 = .ok e2 →
      evalBlockArgs scrut (a1 ++ a2) = .ok (e1 ++ e2)
  | [], _, _, _, h1, h2 => by
      simp only [evalBlockArgs] at h1; cases h1; exact h2
  | (x, path) :: rest, a2, e1, e2, h1, h2 => by
      simp only [evalBlockArgs] at h1
      cases hP : evalPath scrut path with
      | fault f => simp [hP] at h1
      | ok val =>
          simp only [hP] at h1
          cases hR : evalBlockArgs scrut rest with
          | fault f => simp [hR] at h1
          | ok er =>
              simp only [hR] at h1; cases h1
              simp only [List.cons_append, evalBlockArgs, hP, evalBlockArgs_append scrut hR h2]

/-- Lemma: If `tagNotInSchema t ls`, then `lowerRecordLayoutsAux` on `.vStruct t slots`
    evaluates directly to `evalSsa scrut failK` without faulting. -/
theorem evalSsa_lowerRecordLayoutsAux_not_mem (scrut : Val) (path : AccessPath)
    (fps : List (FieldName × Pat)) (onLayout : StructLayout → SsaJoinProg) (failK : SsaJoinProg)
    (t : TagId) (slots : List Val) (hPath : evalPath scrut path = .ok (.vStruct t slots)) :
    ∀ {ls : UnionSchema}, tagNotInSchema t ls →
      evalSsa scrut (lowerRecordLayoutsAux path fps onLayout failK ls) = evalSsa scrut failK
  | [], _ => rfl
  | l :: rest, ⟨hNe, hRest⟩ => by
      simp only [lowerRecordLayoutsAux]
      split
      · simp only [evalSsa, hPath]
        have hBeq : (t == l.tagId) = false := by
          cases h : (t == l.tagId)
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h).symm hNe
        simp [hBeq, evalSsa_lowerRecordLayoutsAux_not_mem scrut path fps onLayout failK t slots hPath hRest]
      · exact evalSsa_lowerRecordLayoutsAux_not_mem scrut path fps onLayout failK t slots hPath hRest

/-- Lemma: `lowerRecordLayoutsAux` on any non-struct value evaluates directly to `evalSsa scrut failK`. -/
theorem evalSsa_lowerRecordLayoutsAux_nonStruct (scrut : Val) (path : AccessPath)
    (fps : List (FieldName × Pat)) (onLayout : StructLayout → SsaJoinProg) (failK : SsaJoinProg)
    (v : Val) (hNon : ∀ t s, v ≠ .vStruct t s) (hPath : evalPath scrut path = .ok v) :
    ∀ ls : UnionSchema,
      evalSsa scrut (lowerRecordLayoutsAux path fps onLayout failK ls) = evalSsa scrut failK
  | [] => rfl
  | l :: rest => by
      simp only [lowerRecordLayoutsAux]
      split
      · simp only [evalSsa, hPath]
        cases v with
        | vStruct t s => exact absurd rfl (hNon t s)
        | vInt _ => exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps onLayout failK _ hNon hPath rest
        | vBool _ => exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps onLayout failK _ hNon hPath rest
        | vStr _ => exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps onLayout failK _ hNon hPath rest
        | vPair _ _ => exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps onLayout failK _ hNon hPath rest
      · exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps onLayout failK v hNon hPath rest

/-- Lemma: If `layoutHasAllFields l fps = false`, then `evalFieldPats` returns `none`. -/
theorem evalFieldPats_none_of_not_hasAllFields (schema : UnionSchema) (l : StructLayout)
    (slots : List Val) (fps : List (FieldName × Pat))
    (hFalse : layoutHasAllFields l fps = false) :
    evalPat.evalFieldPats schema l slots fps = none := by
  cases h : evalPat.evalFieldPats schema l slots fps with
  | none => rfl
  | some env =>
      have hTrue := evalFieldPats_implies_hasAllFields schema l slots h
      rw [hTrue] at hFalse
      cases hFalse

/-- Helper lemma for `lowerRecordLayoutsAux` dispatch under `UniqueTags`. -/
theorem lowerRecordLayoutsAux_spec (schema : UnionSchema) (scrut : Val)
    (fps : List (FieldName × Pat)) (path : AccessPath) (acc : List (VarId × AccessPath))
    (onMatch : List (VarId × AccessPath) → SsaJoinProg) (failK : SsaJoinProg)
    (t : TagId) (slots : List Val) (hPath : evalPath scrut path = .ok (.vStruct t slots))
    (onLayout : StructLayout → SsaJoinProg)
    (hOnLayout : ∀ l, t = l.tagId → slots.length = l.fields.length →
      match evalPat.evalFieldPats schema l slots fps with
      | some env =>
          ∃ args, evalBlockArgs scrut args = .ok env ∧
            evalSsa scrut (onLayout l) = evalSsa scrut (onMatch (acc ++ args))
      | none =>
          evalSsa scrut (onLayout l) = evalSsa scrut failK) :
    ∀ (ls : UnionSchema), UniqueTags ls →
      match
        match lookupLayout ls t with
        | none => none
        | some l =>
            if slots.length == l.fields.length then
              evalPat.evalFieldPats schema l slots fps
            else none with
      | some env =>
          ∃ args, evalBlockArgs scrut args = .ok env ∧
            evalSsa scrut (lowerRecordLayoutsAux path fps onLayout failK ls) =
              evalSsa scrut (onMatch (acc ++ args))
      | none =>
          evalSsa scrut (lowerRecordLayoutsAux path fps onLayout failK ls) =
            evalSsa scrut failK
  | [], _ => rfl
  | l0 :: rest, ⟨hNotIn, hRestUniq⟩ => by
      simp only [lookupLayout, lowerRecordLayoutsAux]
      cases hTagEq : (l0.tagId == t)
      · have hSwap : (t == l0.tagId) = false := by
          cases h : (t == l0.tagId)
          · rfl
          · have hEqT : l0.tagId = t := (Nat.eq_of_beq_eq_true h).symm
            rw [hEqT] at hTagEq
            have hRefl : (t == t) = true := Nat.beq_refl t
            rw [hRefl] at hTagEq
            cases hTagEq
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hHas : layoutHasAllFields l0 fps
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact lowerRecordLayoutsAux_spec schema scrut fps path acc onMatch failK t slots hPath
            onLayout hOnLayout rest hRestUniq
        · simp only [↓reduceIte, evalSsa, hPath, hSwap, Bool.false_and, Bool.false_eq_true]
          exact lowerRecordLayoutsAux_spec schema scrut fps path acc onMatch failK t slots hPath
            onLayout hOnLayout rest hRestUniq
      · have hEqTag : l0.tagId = t := Nat.eq_of_beq_eq_true hTagEq
        have hNotInT : tagNotInSchema t rest := hEqTag ▸ hNotIn
        have hSwap : (t == l0.tagId) = true := hEqTag ▸ Nat.beq_refl l0.tagId
        simp only [↓reduceIte]
        cases hHas : layoutHasAllFields l0 fps
        · have hNone := evalFieldPats_none_of_not_hasAllFields schema l0 slots fps hHas
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hLen : (slots.length == l0.fields.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact evalSsa_lowerRecordLayoutsAux_not_mem scrut path fps onLayout failK t slots hPath hNotInT
          · simp only [↓reduceIte, hNone]
            exact evalSsa_lowerRecordLayoutsAux_not_mem scrut path fps onLayout failK t slots hPath hNotInT
        · simp only [↓reduceIte, evalSsa, hPath, hSwap, Bool.true_and]
          cases hLen : (slots.length == l0.fields.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact evalSsa_lowerRecordLayoutsAux_not_mem scrut path fps onLayout failK t slots hPath hNotInT
          · simp only [↓reduceIte]
            exact hOnLayout l0 hEqTag.symm (Nat.eq_of_beq_eq_true hLen)

/-- Theorem 8 (Main CPS Exact Semantic Preservation): Under `UniqueTags schema`, for every
    pattern `p` (including arbitrarily nested `.orPat`, `.pair`, `.ctor`, and `.record`),
    every valid access path `path`, and every continuation `(onMatch, failK)`, executing
    `lowerPatToSsa` preserves `evalPat` identically. -/
theorem lowerPatToSsa_spec (schema : UnionSchema) (hUniq : UniqueTags schema) (scrut : Val) :
    ∀ (p : Pat) (path : AccessPath) (v : Val) (acc : List (VarId × AccessPath))
      (onMatch : List (VarId × AccessPath) → SsaJoinProg) (failK : SsaJoinProg),
      evalPath scrut path = .ok v →
      match evalPat schema p v with
      | some env =>
          ∃ args, evalBlockArgs scrut args = .ok env ∧
            evalSsa scrut (lowerPatToSsa schema path p acc onMatch failK) =
              evalSsa scrut (onMatch (acc ++ args))
      | none =>
          evalSsa scrut (lowerPatToSsa schema path p acc onMatch failK) =
            evalSsa scrut failK
  | .wild, path, v, acc, onMatch, failK, _ => by
      simp only [evalPat, lowerPatToSsa]
      exact ⟨[], rfl, by simp⟩
  | .var x, path, v, acc, onMatch, failK, hPath => by
      simp only [evalPat, lowerPatToSsa]
      refine ⟨[(x, path)], ?_, rfl⟩
      simp [evalBlockArgs, hPath]
  | .litInt n, path, v, acc, onMatch, failK, hPath => by
      cases v with
      | vInt k =>
          simp only [evalPat, lowerPatToSsa, evalSsa, hPath]
          cases hEq : intEq k n
          · simp
          · simp only [↓reduceIte]
            exact ⟨[], rfl, by simp⟩
      | vBool _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vStr _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vPair _ _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vStruct _ _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
  | .litBool b, path, v, acc, onMatch, failK, hPath => by
      cases v with
      | vBool c =>
          simp only [evalPat, lowerPatToSsa, evalSsa, hPath]
          cases hEq : (c == b)
          · simp
          · simp only [↓reduceIte]
            exact ⟨[], rfl, by simp⟩
      | vInt _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vStr _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vPair _ _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vStruct _ _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
  | .pair p1 p2, path, v, acc, onMatch, failK, hPath => by
      cases v with
      | vPair v1 v2 =>
          simp only [evalPat, lowerPatToSsa, evalSsa, hPath]
          have hP1 : evalPath scrut (path ++ [.pairFst]) = .ok v1 := by
            rw [evalPath_append, hPath]; rfl
          have hP2 : evalPath scrut (path ++ [.pairSnd]) = .ok v2 := by
            rw [evalPath_append, hPath]; rfl
          have ih1 := lowerPatToSsa_spec schema hUniq scrut p1 (path ++ [.pairFst]) v1 acc
            (fun acc1 => lowerPatToSsa schema (path ++ [.pairSnd]) p2 acc1 onMatch failK) failK hP1
          cases hE1 : evalPat schema p1 v1 with
          | none =>
              rw [hE1] at ih1
              exact ih1
          | some e1 =>
              rw [hE1] at ih1
              rcases ih1 with ⟨args1, hArgs1, hSsa1⟩
              have ih2 := lowerPatToSsa_spec schema hUniq scrut p2 (path ++ [.pairSnd]) v2
                (acc ++ args1) onMatch failK hP2
              cases hE2 : evalPat schema p2 v2 with
              | none =>
                  rw [hE2] at ih2
                  exact hSsa1.trans ih2
              | some e2 =>
                  rw [hE2] at ih2
                  rcases ih2 with ⟨args2, hArgs2, hSsa2⟩
                  refine ⟨args1 ++ args2, evalBlockArgs_append scrut hArgs1 hArgs2, ?_⟩
                  rw [hSsa1, hSsa2, List.append_assoc]
      | vInt _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vBool _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vStr _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
      | vStruct _ _ => simp [evalPat, lowerPatToSsa, evalSsa, hPath]
  | .ctor tag fps, path, v, acc, onMatch, failK, hPath => by
      simp only [lowerPatToSsa]
      cases hL : lookupLayout schema tag with
      | none =>
          cases v with
          | vStruct t slots => simp [evalPat, hL]
          | vInt _ => simp [evalPat]
          | vBool _ => simp [evalPat]
          | vStr _ => simp [evalPat]
          | vPair _ _ => simp [evalPat]
      | some l =>
          cases v with
          | vStruct t slots =>
              simp only [evalPat, hL, evalSsa, hPath]
              cases hCond : (t == tag && slots.length == l.fields.length)
              · simp
              · simp only [↓reduceIte]
                have hAnd := Bool.and_eq_true_iff.mp hCond
                have hTagEq : t = tag := Nat.eq_of_beq_eq_true hAnd.1
                have hLenEq : slots.length = l.fields.length := Nat.eq_of_beq_eq_true hAnd.2
                subst hTagEq
                have hLTag : l.tagId = t := by
                  clear hCond hAnd hLenEq hPath
                  induction schema with
                  | nil => simp [lookupLayout] at hL
                  | cons hd tl ih =>
                      simp only [lookupLayout] at hL
                      split at hL
                      · rename_i hEq; cases hL; exact Nat.eq_of_beq_eq_true hEq
                      · exact ih hUniq.2 hL
                exact lowerFieldPats_spec schema hUniq scrut l t slots hLTag.symm hLenEq fps path acc onMatch failK hPath
          | vInt _ => simp [evalPat, evalSsa, hPath]
          | vBool _ => simp [evalPat, evalSsa, hPath]
          | vStr _ => simp [evalPat, evalSsa, hPath]
          | vPair _ _ => simp [evalPat, evalSsa, hPath]
  | .record fps, path, v, acc, onMatch, failK, hPath => by
      cases v with
      | vStruct t slots =>
          simp only [evalPat, lowerPatToSsa]
          exact lowerRecordLayoutsAux_spec schema scrut fps path acc onMatch failK t slots hPath
            (fun l => lowerPatToSsa.lowerFieldPats schema path l fps acc onMatch failK)
            (fun l hTag hLen => lowerFieldPats_spec schema hUniq scrut l t slots hTag hLen fps path acc onMatch failK hPath)
            schema hUniq
      | vInt _ =>
          simp only [evalPat, lowerPatToSsa]
          exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps _ failK _ (fun _ _ h => by cases h) hPath schema
      | vBool _ =>
          simp only [evalPat, lowerPatToSsa]
          exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps _ failK _ (fun _ _ h => by cases h) hPath schema
      | vStr _ =>
          simp only [evalPat, lowerPatToSsa]
          exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps _ failK _ (fun _ _ h => by cases h) hPath schema
      | vPair _ _ =>
          simp only [evalPat, lowerPatToSsa]
          exact evalSsa_lowerRecordLayoutsAux_nonStruct scrut path fps _ failK _ (fun _ _ h => by cases h) hPath schema
  | .orPat alts, path, v, acc, onMatch, failK, hPath => by
      simp only [evalPat, lowerPatToSsa]
      exact lowerOrAlts_spec schema hUniq scrut alts path v acc onMatch failK hPath
where
  lowerFieldPats_spec (schema : UnionSchema) (hUniq : UniqueTags schema) (scrut : Val)
      (l : StructLayout) (t : TagId) (slots : List Val)
      (hTag : t = l.tagId) (hLen : slots.length = l.fields.length) :
      ∀ (fps : List (FieldName × Pat)) (path : AccessPath) (acc : List (VarId × AccessPath))
        (onMatch : List (VarId × AccessPath) → SsaJoinProg) (failK : SsaJoinProg),
        evalPath scrut path = .ok (.vStruct t slots) →
        match evalPat.evalFieldPats schema l slots fps with
        | some env =>
            ∃ args, evalBlockArgs scrut args = .ok env ∧
              evalSsa scrut (lowerPatToSsa.lowerFieldPats schema path l fps acc onMatch failK) =
                evalSsa scrut (onMatch (acc ++ args))
        | none =>
            evalSsa scrut (lowerPatToSsa.lowerFieldPats schema path l fps acc onMatch failK) =
              evalSsa scrut failK
    | [], path, acc, onMatch, failK, _ => by
        simp only [evalPat.evalFieldPats, lowerPatToSsa.lowerFieldPats]
        exact ⟨[], rfl, by simp⟩
    | (fnm, sp) :: rest, path, acc, onMatch, failK, hPath => by
        simp only [evalPat.evalFieldPats, lowerPatToSsa.lowerFieldPats]
        cases hSlot : lookupFieldSlot l fnm with
        | none => rfl
        | some pair =>
            rcases pair with ⟨idx, fty⟩
            simp only
            have ⟨_, hLt⟩ := lookupFieldSlotAux_bounds 0 l.fields fnm idx fty hSlot
            rw [Nat.zero_add, ← hLen] at hLt
            cases hGet : slots[idx]? with
            | none =>
                exact absurd (List.getElem?_eq_none_iff.mp hGet) (Nat.not_le_of_gt hLt)
            | some fv =>
                simp only
                have hStep : evalPath scrut (path ++ [.structSlot l.tagId idx]) = .ok fv := by
                  rw [evalPath_append, hPath]
                  have htRefl : (l.tagId == l.tagId) = true := Nat.beq_refl l.tagId
                  simp only [evalPath, safeSlotRead, hTag, htRefl, ↓reduceIte, hGet]
                have ihSp := lowerPatToSsa_spec schema hUniq scrut sp (path ++ [.structSlot l.tagId idx]) fv acc
                  (fun acc1 => lowerPatToSsa.lowerFieldPats schema path l rest acc1 onMatch failK) failK hStep
                cases hE1 : evalPat schema sp fv with
                | none =>
                    rw [hE1] at ihSp
                    exact ihSp
                | some e1 =>
                    rw [hE1] at ihSp
                    rcases ihSp with ⟨args1, hArgs1, hSsa1⟩
                    have ihRest := lowerFieldPats_spec schema hUniq scrut l t slots hTag hLen rest path
                      (acc ++ args1) onMatch failK hPath
                    cases hE2 : evalPat.evalFieldPats schema l slots rest with
                    | none =>
                        rw [hE2] at ihRest
                        exact hSsa1.trans ihRest
                    | some e2 =>
                        rw [hE2] at ihRest
                        rcases ihRest with ⟨args2, hArgs2, hSsa2⟩
                        refine ⟨args1 ++ args2, evalBlockArgs_append scrut hArgs1 hArgs2, ?_⟩
                        rw [hSsa1, hSsa2, List.append_assoc]
  lowerOrAlts_spec (schema : UnionSchema) (hUniq : UniqueTags schema) (scrut : Val) :
      ∀ (alts : List Pat) (path : AccessPath) (v : Val) (acc : List (VarId × AccessPath))
        (onMatch : List (VarId × AccessPath) → SsaJoinProg) (failK : SsaJoinProg),
        evalPath scrut path = .ok v →
        match evalPat.evalOrAlts schema alts v with
        | some env =>
            ∃ args, evalBlockArgs scrut args = .ok env ∧
              evalSsa scrut (lowerPatToSsa.lowerOrAlts schema path alts acc onMatch failK) =
                evalSsa scrut (onMatch (acc ++ args))
        | none =>
            evalSsa scrut (lowerPatToSsa.lowerOrAlts schema path alts acc onMatch failK) =
              evalSsa scrut failK
    | [], _, _, _, _, _, _ => rfl
    | a :: rest, path, v, acc, onMatch, failK, hPath => by
        simp only [evalPat.evalOrAlts, lowerPatToSsa.lowerOrAlts]
        have ihA := lowerPatToSsa_spec schema hUniq scrut a path v acc onMatch
          (lowerPatToSsa.lowerOrAlts schema path rest acc onMatch failK) hPath
        cases hEA : evalPat schema a v with
        | some env =>
            rw [hEA] at ihA
            exact ihA
        | none =>
            rw [hEA] at ihA
            have ihRest := lowerOrAlts_spec schema hUniq scrut rest path v acc onMatch failK hPath
            cases hER : evalPat.evalOrAlts schema rest v with
            | some env =>
                rw [hER] at ihRest
                rcases ihRest with ⟨args, hArgs, hSsa⟩
                exact ⟨args, hArgs, ihA.trans hSsa⟩
            | none =>
                rw [hER] at ihRest
                exact ihA.trans ihRest

/-- Theorem 9 (Top-Level Soundness — Match Preservation): Whenever `evalPat schema p v = some env`,
    the compiled SSA join program evaluates to `.matched env`. -/
theorem compilePatToSsa_sound_match (schema : UnionSchema) (hUniq : UniqueTags schema)
    (p : Pat) (v : Val) (env : Env)
    (hMatch : evalPat schema p v = some env) :
    evalSsa v (compilePatToSsa schema p) = .matched env := by
  have hSpec := lowerPatToSsa_spec schema hUniq v p [] v [] .jumpJoin .fail rfl
  rw [hMatch] at hSpec
  rcases hSpec with ⟨args, hArgs, hSsa⟩
  simp only [compilePatToSsa, hSsa, List.nil_append, evalSsa, hArgs]

/-- Theorem 10 (Top-Level Soundness — Non-Match Preservation): Whenever `evalPat schema p v = none`,
    the compiled SSA join program evaluates cleanly to `.noMatch`. -/
theorem compilePatToSsa_sound_noMatch (schema : UnionSchema) (hUniq : UniqueTags schema)
    (p : Pat) (v : Val)
    (hNone : evalPat schema p v = none) :
    evalSsa v (compilePatToSsa schema p) = .noMatch := by
  have hSpec := lowerPatToSsa_spec schema hUniq v p [] v [] .jumpJoin .fail rfl
  rw [hNone] at hSpec
  exact hSpec

/-- Theorem 11 (Zero Runtime Faults): For every `UniqueTags` union schema, pattern `p`, and
    value `v`, `compilePatToSsa schema p` NEVER raises any `FieldFault`. -/
theorem compilePatToSsa_fault_free (schema : UnionSchema) (hUniq : UniqueTags schema)
    (p : Pat) (v : Val) (f : FieldFault) :
    evalSsa v (compilePatToSsa schema p) ≠ .fault f := by
  cases h : evalPat schema p v with
  | some env =>
      rw [compilePatToSsa_sound_match schema hUniq p v env h]
      intro hc; cases hc
  | none =>
      rw [compilePatToSsa_sound_noMatch schema hUniq p v h]
      intro hc; cases hc

/-- Theorem 12 (Totality & Typed Output): Every compiled SSA program terminates in either
    `.matched env` (with `envMatchesSig env sig = true` when statically validated) or `.noMatch`. -/
theorem compilePatToSsa_total_typed (schema : UnionSchema) (hUniq : UniqueTags schema)
    (scrutTy : Option PrimTy) (p : Pat) (v : Val) (sig : BindSig)
    (hVal : valMatchesSchema schema v = true) (hTy : valMatchesOptTy v scrutTy = true)
    (hSig : patBindSig schema scrutTy p = .ok sig) :
    (∃ env, evalSsa v (compilePatToSsa schema p) = .matched env ∧ envMatchesSig env sig = true) ∨
      evalSsa v (compilePatToSsa schema p) = .noMatch := by
  cases h : evalPat schema p v with
  | some env =>
      left
      refine ⟨env, compilePatToSsa_sound_match schema hUniq p v env h, ?_⟩
      exact evalPat_respects_bindSig schema p scrutTy v sig env hVal hTy hSig h
  | none =>
      right
      exact compilePatToSsa_sound_noMatch schema hUniq p v h

/-- Theorem 13 (Record-Pattern Missing-Field Variant Safety): If a struct variant `l` in `schema`
    lacks at least one field requested by `.record fps`, compiling `.record fps` cleanly produces
    `.noMatch` (never a slot/tag fault) on any instance of `l`. -/
theorem recordPat_missing_field_noMatch (schema : UnionSchema) (hUniq : UniqueTags schema)
    (fps : List (FieldName × Pat)) (t : TagId) (slots : List Val) (l : StructLayout)
    (hLookup : lookupLayout schema t = some l)
    (hMissing : layoutHasAllFields l fps = false) :
    evalSsa (.vStruct t slots) (compilePatToSsa schema (.record fps)) = .noMatch := by
  apply compilePatToSsa_sound_noMatch schema hUniq (.record fps) (.vStruct t slots)
  simp only [evalPat, hLookup]
  split
  · exact evalFieldPats_none_of_not_hasAllFields schema l slots fps hMissing
  · rfl

/-! ### 6. Buggy Lowering Models & Concrete Executable Counterexamples (`decide`) -/

/-- Buggy S38 Variant A (`alts[0]`-only binding lowering, modeling `lower_pat.zed:468`):
    for `.orPat (a0 :: _)`, unconditionally lowers ONLY the first alternative `a0` instead of
    dispatching per alternative into a block-parameter join. -/
def compileBuggyFirstAlt (schema : UnionSchema) : Pat → SsaJoinProg
  | .orPat (a0 :: _) => compilePatToSsa schema a0
  | p => compilePatToSsa schema p

/-- Buggy S38 Variant B (static first-matching-struct record lowering, modeling a non-dispatched
    `resolve_rec_pat_target` that reads slots using ONLY the first matching struct's offsets
    without runtime tag dispatch across the struct union). -/
def compileBuggyFirstStructRecord (schema : UnionSchema) (fps : List (FieldName × Pat)) : SsaJoinProg :=
  match matchingLayouts schema fps with
  | [] => .fail
  | l0 :: _ =>
      lowerPatToSsa.lowerFieldPats schema [] l0 fps [] .jumpJoin .fail

/-- Sample 3-variant struct union schema:
    - `StructA` (tag 1): `{ fX (0): tyInt @ slot 0, fY (1): tyInt @ slot 1 }`
    - `StructB` (tag 2): `{ fFlag (2): tyBool @ slot 0, fX (0): tyInt @ slot 1, fZ (3): tyStr @ slot 2 }`
      (note: `fX` is at slot 1 in `StructB`, NOT slot 0!)
    - `StructC` (tag 3): `{ fFlag (2): tyBool @ slot 0, fW (4): tyInt @ slot 1 }`
      (note: `StructC` lacks `fX`!) -/
def fX : FieldName := 0
def fY : FieldName := 1
def fFlag : FieldName := 2
def fZ : FieldName := 3
def fW : FieldName := 4

def structA : StructLayout := { tagId := 1, fields := [(fX, .tyInt), (fY, .tyInt)] }
def structB : StructLayout := { tagId := 2, fields := [(fFlag, .tyBool), (fX, .tyInt), (fZ, .tyStr)] }
def structC : StructLayout := { tagId := 3, fields := [(fFlag, .tyBool), (fW, .tyInt)] }

def sampleSchema : UnionSchema := [structA, structB, structC]

theorem sampleSchema_uniqueTags : UniqueTags sampleSchema := by
  refine ⟨⟨by decide, by decide, trivial⟩, ⟨⟨by decide, trivial⟩, ⟨trivial, trivial⟩⟩⟩

def valA : Val := .vStruct 1 [.vInt 10, .vInt 20]
def valB : Val := .vStruct 2 [.vBool true, .vInt 42, .vStr 7]
def valC : Val := .vStruct 3 [.vBool false, .vInt 99]

/-- Pattern `(StructA { x: v0 } | StructB { x: v0 })`. -/
def patOrAB : Pat :=
  .orPat [.ctor 1 [(fX, .var 0)], .ctor 2 [(fX, .var 0)]]

/-- Record pattern `{ x: v0 }` over `sampleSchema` (matches `StructA` @ slot 0 and `StructB` @ slot 1,
    rejects `StructC`). -/
def patRecX : Pat :=
  .record [(fX, .var 0)]

/-- Nested pattern `( ({ x: v0 } | { w: v0 }), (StructA { y: v1 } | StructB { x: v1 }) )`. -/
def patNestedOrRecUnion : Pat :=
  .pair
    (.orPat [.record [(fX, .var 0)], .record [(fW, .var 0)]])
    (.orPat [.ctor 1 [(fY, .var 1)], .ctor 2 [(fX, .var 1)]])

/-- Theorem 14 (Counterexample — Buggy `alts[0]` Lowering Refuted): On `valB` matching the second
    alternative of `patOrAB`, `compileBuggyFirstAlt` misses the match (`.noMatch`) whereas the
    sound `compilePatToSsa` matches with `[(0, .vInt 42)]`. -/
theorem buggyFirstAlt_refuted :
    (evalSsa valB (compileBuggyFirstAlt sampleSchema patOrAB) == .noMatch) = true ∧
    (evalSsa valB (compilePatToSsa sampleSchema patOrAB) == .matched [(0, .vInt 42)]) = true ∧
    (evalPat sampleSchema patOrAB valB == some [(0, .vInt 42)]) = true := by
  decide

/-- Theorem 15 (Counterexample — Buggy Static First-Struct Record Lowering Refuted): On `valB`
    (tag 2, where `fX` is at slot 1), `compileBuggyFirstStructRecord` projects using `StructA`'s
    tag 1 and faults with `.tagMismatch 1 2`, whereas sound tag-dispatched `compilePatToSsa`
    projects slot 1 of `StructB` and returns `.matched [(0, .vInt 42)]` (and `.matched [(0, .vInt 10)]`
    on `valA`, and `.noMatch` on `valC`). -/
theorem buggyFirstStructRecord_refuted :
    (evalSsa valB (compileBuggyFirstStructRecord sampleSchema [(fX, .var 0)]) ==
      .fault (.tagMismatch 1 2)) = true ∧
    (evalSsa valA (compilePatToSsa sampleSchema patRecX) == .matched [(0, .vInt 10)]) = true ∧
    (evalSsa valB (compilePatToSsa sampleSchema patRecX) == .matched [(0, .vInt 42)]) = true ∧
    (evalSsa valC (compilePatToSsa sampleSchema patRecX) == .noMatch) = true := by
  decide

/-- Theorem 16 (Negative Control — Mismatched Or-Pattern Binding Names Rejected):
    `(StructA { x: v0 } | StructB { x: v1 })` fails static validation with `.err .bindingMismatch`. -/
theorem orPat_binding_mismatch_rejected :
    patBindSig sampleSchema none (.orPat [.ctor 1 [(fX, .var 0)], .ctor 2 [(fX, .var 1)]]) =
      .err .bindingMismatch := by
  decide

/-- Theorem 17 (Negative Control — Mismatched Or-Pattern Binding Types Rejected):
    `(StructA { x: v0 } | StructB { z: v0 })` binds `v0` as `tyInt` vs `tyStr` and is rejected
    with `.err .typeMismatch`; empty `.orPat []` is rejected with `.err .emptyOr`. -/
theorem orPat_type_mismatch_and_empty_rejected :
    patBindSig sampleSchema none (.orPat [.ctor 1 [(fX, .var 0)], .ctor 2 [(fZ, .var 0)]]) =
      .err .typeMismatch ∧
    patBindSig sampleSchema none (.orPat []) = .err .emptyOr := by
  decide

/-- Theorem 18 (End-to-End Positive Verification — Nested Or-Pattern + Record-Union Dispatch):
    `patNestedOrRecUnion` passes static S38 signature checking with `[(0, some .tyInt), (1, some .tyInt)]`
    and `compilePatToSsa` matches `evalPat` across `(valA, valB)`, `(valB, valA)`, `(valC, valB)`,
    and cleanly returns `.noMatch` on `(valC, valC)`. -/
theorem nested_or_record_union_e2e_verified :
    patBindSig sampleSchema none patNestedOrRecUnion = .ok [(0, some .tyInt), (1, some .tyInt)] ∧
    valMatchesSchema sampleSchema (.vPair valA valB) = true ∧
    valMatchesSchema sampleSchema (.vPair valC valB) = true ∧
    (evalSsa (.vPair valA valB) (compilePatToSsa sampleSchema patNestedOrRecUnion) ==
      .matched [(0, .vInt 10), (1, .vInt 42)]) = true ∧
    (evalSsa (.vPair valB valA) (compilePatToSsa sampleSchema patNestedOrRecUnion) ==
      .matched [(0, .vInt 42), (1, .vInt 20)]) = true ∧
    (evalSsa (.vPair valC valB) (compilePatToSsa sampleSchema patNestedOrRecUnion) ==
      .matched [(0, .vInt 99), (1, .vInt 42)]) = true ∧
    (evalSsa (.vPair valC valC) (compilePatToSsa sampleSchema patNestedOrRecUnion) ==
      .noMatch) = true := by
  decide

end ZedVerify.Stage1S38NestedOrPatRecordUnionSound
