/-
  Wave 59 — Stage 1 S63/S64 Exhaustive Pattern Typechecking Soundness
  (Atoms, Tuples, Structs, Records, Module-Qualified Paths; Zero Tag-0 / Slot-k Fallbacks)
  (`verify/lean/Stage1S63S64PatternTypecheckSound.lean`).

  Formalizes and mechanizes CLAUDE_AUDIT S63/S64 for Stage 1 pattern typechecking
  and lowering:
  1. Concrete inductive AST/IR/environment model covering primitive literals,
     bare/ordered/named atoms, tuples, struct constructors with full
     module-qualified paths, record patterns, and or-patterns.
  2. Strict zero-fallback resolution:
     - Module-qualified struct paths match the full `(mods, name)` qualifier
       against `ModEnv`, never stripping qualifiers to the bare last segment.
     - Named atom, struct, and record fields resolve exclusively by exact field
       lookup, with ZERO positional `slot-k` fallbacks and ZERO `#any` defaults.
     - Tagged union dispatch assigns injective, strictly positive (`tagCode > 0`)
       runtime tags verified against actual union members, with ZERO `tag-0`
       fallbacks.
  3. Exhaustiveness checking (`checkMatchExhaustive`) and operational matching
     semantics (`evalCheckedPat`, `evalMatch`).
  4. Preservation, totality/progress, no-fallback invariants, and end-to-end
     type safety theorems, paired with executable `decide` counterexamples
     refuting pre-S63/S64 `slot-k`, `tag-0`, bare-path, and non-exhaustive bugs.
-/

namespace ZedVerify.Stage1S63S64PatternTypecheckSound

/-! ## 1. Identifiers, Module-Qualified Paths, Types, and Environments -/

abbrev ModId := Nat
abbrev SymId := Nat
abbrev StructId := Nat
abbrev AtomId := Nat
abbrev FieldId := Nat
abbrev VarId := Nat
abbrev SlotIdx := Nat

/-- Full module-qualified path `mods.name` (e.g. `ModA.Sub.Point`). -/
structure QualPath where
  mods : List ModId
  name : SymId
  deriving DecidableEq, Repr

/-- Primitive scalar types supported in pattern payloads and fields. -/
inductive PrimTy where
  | tInt
  | tBool
  | tStr
  deriving DecidableEq, Repr

/-- Payload shape carried by an atom union member. -/
inductive AtomPayloadTy where
  | none
  | ordered (tys : List PrimTy)
  | named (fields : List (FieldId × PrimTy))
  deriving DecidableEq, Repr

/-- Union member types admissible in Stage 1 scrutinees. -/
inductive MemberTy where
  | mPrim (p : PrimTy)
  | mAtom (aid : AtomId) (payload : AtomPayloadTy)
  | mTuple (elems : List PrimTy)
  | mStruct (sid : StructId)
  | mRecord (fields : List (FieldId × PrimTy))
  deriving DecidableEq, Repr

/-- Scrutinee type represented as a list of union members. -/
abbrev ScrutTy := List MemberTy

/-- Canonical struct declaration bound to a full module-qualified path. -/
structure StructDecl where
  sid      : StructId
  qualPath : QualPath
  fields   : List (FieldId × PrimTy)
  deriving DecidableEq, Repr

/-- Module environment holding declared structs with their full qualified paths. -/
structure ModEnv where
  structs : List StructDecl
  deriving DecidableEq, Repr

/-! ## 2. Total List Lookup & Uniqueness Helpers (Zero Fallbacks) -/

/-- Structural zero-based indexing returning `none` when out of bounds. -/
def nth? : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth? xs n

/-- Exact field lookup returning `(slotIdx, fieldTy)` only when `fid` is declared. -/
def lookupFieldSlotAux (idx : Nat) (fid : FieldId) :
    List (FieldId × PrimTy) → Option (SlotIdx × PrimTy)
  | [] => none
  | (f, ty) :: rest =>
      if f == fid then some (idx, ty)
      else lookupFieldSlotAux (idx + 1) fid rest

/-- Resolves a field name to its exact slot index and type, with ZERO `slot-k` fallback. -/
def lookupFieldSlot (fields : List (FieldId × PrimTy)) (fid : FieldId) :
    Option (SlotIdx × PrimTy) :=
  lookupFieldSlotAux 0 fid fields

/-- Resolves a struct declaration by its canonical `StructId`. -/
def lookupStructById (env : ModEnv) (sid : StructId) : Option StructDecl :=
  env.structs.find? (fun sd => sd.sid == sid)

/-- Resolves a struct declaration by its FULL module-qualified path (never bare last segment). -/
def resolveQualStruct (env : ModEnv) (path : QualPath) : Option StructDecl :=
  env.structs.find? (fun sd => sd.qualPath == path)

/-- Checks whether every field name in `fids` exists in `layout`. -/
def layoutHasAllFields (layout : List (FieldId × PrimTy)) (fids : List FieldId) : Bool :=
  fids.all (fun fid => (lookupFieldSlot layout fid).isSome)

/-- Environment well-formedness: `StructId`s are unique across `env.structs`. -/
def envStructIdUnique (env : ModEnv) : Prop :=
  ∀ sd1 sd2, sd1 ∈ env.structs → sd2 ∈ env.structs → sd1.sid = sd2.sid → sd1 = sd2

/-! ## 3. Runtime Values, Injective Non-Zero Tags, and Typing Relations -/

/-- Primitive runtime values. -/
inductive PrimVal where
  | vInt (z : Int)
  | vBool (b : Bool)
  | vStr (s : Nat)
  deriving DecidableEq, Repr

/-- Runtime payload carried by an atom value. -/
inductive AtomPayloadVal where
  | pvNone
  | pvOrdered (vals : List PrimVal)
  | pvNamed (slots : List PrimVal)
  deriving DecidableEq, Repr

/-- Runtime scrutinee values. -/
inductive Val where
  | vPrim (p : PrimVal)
  | vAtom (aid : AtomId) (payload : AtomPayloadVal)
  | vTuple (slots : List PrimVal)
  | vStruct (sid : StructId) (slots : List PrimVal)
  | vRecord (fields : List FieldId) (slots : List PrimVal)
  deriving DecidableEq, Repr

/-- Explicit runtime union dispatch tags; `0` is strictly reserved as invalid/forbidden. -/
inductive RuntimeTag where
  | tagInt
  | tagBool
  | tagStr
  | tagAtom (aid : AtomId)
  | tagTuple (arity : Nat)
  | tagStruct (sid : StructId)
  | tagRecord (fieldCount : Nat)
  deriving DecidableEq, Repr

/-- Strictly positive numeric tag code (`>= 1`) proving zero `tag-0` fallback. -/
def tagCode : RuntimeTag → Nat
  | .tagInt => 1
  | .tagBool => 2
  | .tagStr => 3
  | .tagAtom aid => 4 + 4 * aid
  | .tagTuple ar => 5 + 4 * ar
  | .tagStruct sid => 6 + 4 * sid
  | .tagRecord fc => 7 + 4 * fc

/-- Canonical runtime tag of a union member type. -/
def memberTag : MemberTy → RuntimeTag
  | .mPrim .tInt => .tagInt
  | .mPrim .tBool => .tagBool
  | .mPrim .tStr => .tagStr
  | .mAtom aid _ => .tagAtom aid
  | .mTuple elems => .tagTuple elems.length
  | .mStruct sid => .tagStruct sid
  | .mRecord fields => .tagRecord fields.length

/-- Runtime tag of a concrete value. -/
def valTag : Val → RuntimeTag
  | .vPrim (.vInt _) => .tagInt
  | .vPrim (.vBool _) => .tagBool
  | .vPrim (.vStr _) => .tagStr
  | .vAtom aid _ => .tagAtom aid
  | .vTuple slots => .tagTuple slots.length
  | .vStruct sid _ => .tagStruct sid
  | .vRecord fids _ => .tagRecord fids.length

/-- Primitive value typing predicate. -/
def primValHasTy : PrimVal → PrimTy → Bool
  | .vInt _, .tInt => true
  | .vBool _, .tBool => true
  | .vStr _, .tStr => true
  | _, _ => false

/-- Slot-wise primitive list typing predicate. -/
def primListHasTys : List PrimVal → List PrimTy → Bool
  | [], [] => true
  | v :: vs, t :: ts => primValHasTy v t && primListHasTys vs ts
  | _, _ => false

/-- Atom payload typing predicate. -/
def atomPayloadHasTy : AtomPayloadVal → AtomPayloadTy → Bool
  | .pvNone, .none => true
  | .pvOrdered vs, .ordered ts => primListHasTys vs ts
  | .pvNamed vs, .named fts => primListHasTys vs (fts.map Prod.snd)
  | _, _ => false

/-- Runtime value typing against a single union member type. -/
def valHasMemberTy (env : ModEnv) (v : Val) (m : MemberTy) : Bool :=
  match v, m with
  | .vPrim pv, .mPrim pt => primValHasTy pv pt
  | .vAtom aid pv, .mAtom aid' pt => aid == aid' && atomPayloadHasTy pv pt
  | .vTuple vs, .mTuple ts => primListHasTys vs ts
  | .vStruct sid vs, .mStruct sid' =>
      if sid == sid' then
        match lookupStructById env sid with
        | some sd => primListHasTys vs (sd.fields.map Prod.snd)
        | none => false
      else false
  | .vRecord fids vs, .mRecord fts =>
      fids == fts.map Prod.fst && primListHasTys vs (fts.map Prod.snd)
  | _, _ => false

/-- Runtime value typing against a scrutinee union type. -/
def valHasScrutTy (env : ModEnv) (v : Val) (scrut : ScrutTy) : Bool :=
  scrut.any (fun m => valHasMemberTy env v m)

/-- A scrutinee union is tag-disjoint when distinct members have distinct runtime tags. -/
def scrutTagDisjoint (scrut : ScrutTy) : Prop :=
  ∀ m1 m2, m1 ∈ scrut → m2 ∈ scrut → memberTag m1 = memberTag m2 → m1 = m2

/-! ## 4. Surface Pattern AST & Verified Lowered Pattern IR (`CheckedPat`) -/

/-- Leaf sub-pattern used inside tuple elements, atom payloads, structs, and records. -/
inductive SubPat where
  | spWild
  | spVar (x : VarId)
  | spLit (pv : PrimVal)
  deriving DecidableEq, Repr

/-- Surface Stage 1 pattern AST. -/
inductive Pat where
  | pWild
  | pVar (x : VarId)
  | pPrim (pv : PrimVal)
  | pAtom (aid : AtomId) (ordered : List SubPat) (named : List (FieldId × SubPat))
  | pTuple (elems : List SubPat)
  | pCtor (path : QualPath) (fields : List (FieldId × SubPat))
  | pRecord (fields : List (FieldId × SubPat))
  | pOr (lhs rhs : Pat)
  deriving DecidableEq, Repr

/-- Typechecked leaf sub-pattern carrying its verified primitive type. -/
inductive CheckedSubPat where
  | cspWild
  | cspVar (x : VarId) (ty : PrimTy)
  | cspLit (pv : PrimVal) (ty : PrimTy)
  deriving DecidableEq, Repr

/-- Verified target kind for a record pattern (`#record` or `#struct` union member). -/
inductive RecTarget where
  | rtStruct (sid : StructId)
  | rtRecord (fields : List (FieldId × PrimTy))
  deriving DecidableEq, Repr

/-- Verified, lowered pattern IR containing ONLY checked non-zero tags and exact slot indices. -/
inductive CheckedPat where
  | cpWild
  | cpVar (x : VarId) (ty : ScrutTy)
  | cpPrim (tag : RuntimeTag) (pv : PrimVal) (ty : PrimTy)
  | cpAtom (tag : RuntimeTag) (aid : AtomId) (isNamed : Bool)
           (slots : List (SlotIdx × CheckedSubPat))
  | cpTuple (tag : RuntimeTag) (arity : Nat) (slots : List (SlotIdx × CheckedSubPat))
  | cpStruct (tag : RuntimeTag) (sid : StructId) (slots : List (SlotIdx × CheckedSubPat))
  | cpRecord (tag : RuntimeTag) (target : RecTarget) (slots : List (SlotIdx × CheckedSubPat))
  | cpOr (lhs rhs : CheckedPat)
  deriving DecidableEq, Repr

/-- Type of a pattern-bound variable (either a primitive field/element or the whole scrutinee). -/
inductive BoundTy where
  | btPrim (p : PrimTy)
  | btScrut (s : ScrutTy)
  deriving DecidableEq, Repr

/-- Static binding environment produced by pattern typechecking. -/
abbrev BindEnv := List (VarId × BoundTy)

/-- Runtime value bound to a variable during pattern matching. -/
inductive BoundVal where
  | bvPrim (p : PrimVal)
  | bvScrut (v : Val)
  deriving DecidableEq, Repr

/-- Runtime binding environment produced by matching a value against a `CheckedPat`. -/
abbrev ValEnv := List (VarId × BoundVal)

/-- Explicit Stage 1 S63/S64 pattern typechecking diagnostics. -/
inductive PatCheckErr where
  | unknownQualPath (path : QualPath)
  | structNotInScrutinee (sid : StructId)
  | atomNotInScrutinee (aid : AtomId)
  | atomPayloadMismatch (aid : AtomId)
  | unknownAtomField (aid : AtomId) (fid : FieldId)
  | unknownStructField (sid : StructId) (fid : FieldId)
  | duplicateField (fid : FieldId)
  | tupleArityMismatch (got : Nat)
  | noMatchingRecordMember
  | ambiguousRecordMember
  | primNotInScrutinee (p : PrimTy)
  | litTypeMismatch
  | orBindMismatch
  | nonExhaustive
  deriving DecidableEq, Repr

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 =>
      if h : e1 = e2 then isTrue (by rw [h]) else isFalse (by intro hc; cases hc; exact h rfl)
  | .ok a1, .ok a2 =>
      if h : a1 = a2 then isTrue (by rw [h]) else isFalse (by intro hc; cases hc; exact h rfl)
  | .error _, .ok _ => isFalse (by intro hc; cases hc)
  | .ok _, .error _ => isFalse (by intro hc; cases hc)

/-! ## 5. Stage 1 S63/S64 Pattern Typechecker (Zero Tag-0 / Zero Slot-k Fallbacks) -/

/-- Typechecks a leaf sub-pattern against an exact expected primitive type `ty`. -/
def checkSubPat (ty : PrimTy) : SubPat → Except PatCheckErr (CheckedSubPat × BindEnv)
  | .spWild => .ok (.cspWild, [])
  | .spVar x => .ok (.cspVar x ty, [(x, .btPrim ty)])
  | .spLit pv =>
      if primValHasTy pv ty then .ok (.cspLit pv ty, [])
      else .error .litTypeMismatch

/-- Typechecks ordered sub-patterns against exact positional types (rejecting arity mismatch). -/
def checkOrderedSubPats (idx : Nat) :
    List SubPat → List PrimTy → Except PatCheckErr (List (SlotIdx × CheckedSubPat) × BindEnv)
  | [], [] => .ok ([], [])
  | sp :: sps, ty :: tys =>
      match checkSubPat ty sp with
      | .error e => .error e
      | .ok (csp, b1) =>
          match checkOrderedSubPats (idx + 1) sps tys with
          | .error e => .error e
          | .ok (rest, b2) => .ok ((idx, csp) :: rest, b1 ++ b2)
  | _, _ => .error .litTypeMismatch

/-- Finds the first duplicate field ID in a field pattern list, if any. -/
def findDupField : List (FieldId × SubPat) → Option FieldId
  | [] => none
  | (fid, _) :: rest =>
      if rest.any (fun p => p.1 == fid) then some fid
      else findDupField rest

/-- Typechecks named field sub-patterns strictly against `layout` (ZERO `slot-k` fallback). -/
def checkNamedFields (mkErr : FieldId → PatCheckErr) (layout : List (FieldId × PrimTy)) :
    List (FieldId × SubPat) → Except PatCheckErr (List (SlotIdx × CheckedSubPat) × BindEnv)
  | [] => .ok ([], [])
  | (fid, sp) :: rest =>
      match lookupFieldSlot layout fid with
      | none => .error (mkErr fid)
      | some (slotIdx, fty) =>
          match checkSubPat fty sp with
          | .error e => .error e
          | .ok (csp, b1) =>
              match checkNamedFields mkErr layout rest with
              | .error e => .error e
              | .ok (restSlots, b2) => .ok ((slotIdx, csp) :: restSlots, b1 ++ b2)

/-- Finds a matching primitive member in `scrut`. -/
def hasPrimMember (scrut : ScrutTy) (pt : PrimTy) : Bool :=
  scrut.any (fun m => m == .mPrim pt)

/-- Finds the atom payload type for `aid` in `scrut`. -/
def findAtomMember (scrut : ScrutTy) (aid : AtomId) : Option AtomPayloadTy :=
  match scrut.find? (fun m => match m with | .mAtom a _ => a == aid | _ => false) with
  | some (.mAtom _ pty) => some pty
  | _ => none

/-- Finds a tuple member of exact arity `ar` in `scrut`. -/
def findTupleMember (scrut : ScrutTy) (ar : Nat) : Option (List PrimTy) :=
  match scrut.find? (fun m => match m with | .mTuple ts => ts.length == ar | _ => false) with
  | some (.mTuple ts) => some ts
  | _ => none

/-- Checks whether canonical struct `sid` is a member of `scrut`. -/
def hasStructMember (scrut : ScrutTy) (sid : StructId) : Bool :=
  scrut.any (fun m => m == .mStruct sid)

/-- Collects all struct/record members in `scrut` whose layout contains every field in `fids`. -/
def matchingRecordMembers (env : ModEnv) (scrut : ScrutTy) (fids : List FieldId) :
    List (RecTarget × RuntimeTag × List (FieldId × PrimTy)) :=
  scrut.filterMap fun m =>
    match m with
    | .mStruct sid =>
        match lookupStructById env sid with
        | some sd =>
            if layoutHasAllFields sd.fields fids then
              some (.rtStruct sid, .tagStruct sid, sd.fields)
            else none
        | none => none
    | .mRecord fts =>
        if layoutHasAllFields fts fids then
          some (.rtRecord fts, .tagRecord fts.length, fts)
        else none
    | _ => none

/-- Returns the primitive type of a literal `PrimVal`. -/
def primValTy : PrimVal → PrimTy
  | .vInt _ => .tInt
  | .vBool _ => .tBool
  | .vStr _ => .tStr

/-- S63/S64 pattern typechecker: verifies every pattern form against `env` and `scrut`
    with ZERO `tag-0` fallbacks and ZERO `slot-k` fallbacks. -/
def checkPat (env : ModEnv) (scrut : ScrutTy) : Pat → Except PatCheckErr (CheckedPat × BindEnv)
  | .pWild => .ok (.cpWild, [])
  | .pVar x => .ok (.cpVar x scrut, [(x, .btScrut scrut)])
  | .pPrim pv =>
      let pt := primValTy pv
      if hasPrimMember scrut pt then
        .ok (.cpPrim (memberTag (.mPrim pt)) pv pt, [])
      else
        .error (.primNotInScrutinee pt)
  | .pAtom aid ordered named =>
      match findAtomMember scrut aid with
      | none => .error (.atomNotInScrutinee aid)
      | some .none =>
          if ordered.isEmpty && named.isEmpty then
            .ok (.cpAtom (.tagAtom aid) aid false [], [])
          else
            .error (.atomPayloadMismatch aid)
      | some (.ordered tys) =>
          if !named.isEmpty || ordered.length != tys.length then
            .error (.atomPayloadMismatch aid)
          else
            match checkOrderedSubPats 0 ordered tys with
            | .error e => .error e
            | .ok (slots, benv) => .ok (.cpAtom (.tagAtom aid) aid false slots, benv)
      | some (.named fts) =>
          if !ordered.isEmpty then
            .error (.atomPayloadMismatch aid)
          else
            match findDupField named with
            | some dup => .error (.duplicateField dup)
            | none =>
                match checkNamedFields (.unknownAtomField aid) fts named with
                | .error e => .error e
                | .ok (slots, benv) => .ok (.cpAtom (.tagAtom aid) aid true slots, benv)
  | .pTuple elems =>
      match findTupleMember scrut elems.length with
      | none => .error (.tupleArityMismatch elems.length)
      | some tys =>
          match checkOrderedSubPats 0 elems tys with
          | .error e => .error e
          | .ok (slots, benv) => .ok (.cpTuple (.tagTuple elems.length) elems.length slots, benv)
  | .pCtor path fields =>
      match resolveQualStruct env path with
      | none => .error (.unknownQualPath path)
      | some sd =>
          if !hasStructMember scrut sd.sid then
            .error (.structNotInScrutinee sd.sid)
          else
            match findDupField fields with
            | some dup => .error (.duplicateField dup)
            | none =>
                match checkNamedFields (.unknownStructField sd.sid) sd.fields fields with
                | .error e => .error e
                | .ok (slots, benv) => .ok (.cpStruct (.tagStruct sd.sid) sd.sid slots, benv)
  | .pRecord fields =>
      match findDupField fields with
      | some dup => .error (.duplicateField dup)
      | none =>
          let fids := fields.map Prod.fst
          match matchingRecordMembers env scrut fids with
          | [] => .error .noMatchingRecordMember
          | [(tgt, tag, layout)] =>
              match checkNamedFields (fun _ => .noMatchingRecordMember) layout fields with
              | .error e => .error e
              | .ok (slots, benv) => .ok (.cpRecord tag tgt slots, benv)
          | _ :: _ :: _ => .error .ambiguousRecordMember
  | .pOr lhs rhs =>
      match checkPat env scrut lhs with
      | .error e => .error e
      | .ok (cl, bl) =>
          match checkPat env scrut rhs with
          | .error e => .error e
          | .ok (cr, br) =>
              if bl == br then .ok (.cpOr cl cr, bl)
              else .error .orBindMismatch

/-! ## 6. Exhaustiveness Checking over Unions (Atoms, Bools, Tuples, Structs, Records) -/

/-- A checked leaf sub-pattern is irrefutable iff it is wildcard or variable. -/
def checkedSubPatIrref : CheckedSubPat → Bool
  | .cspWild => true
  | .cspVar _ _ => true
  | .cspLit _ _ => false

/-- All slot sub-patterns in a checked compound pattern are irrefutable. -/
def checkedSlotsIrref (slots : List (SlotIdx × CheckedSubPat)) : Bool :=
  slots.all (fun p => checkedSubPatIrref p.2)

/-- Checks whether a single `CheckedPat` covers a boolean literal `b`. -/
def coversBoolLit (b : Bool) : CheckedPat → Bool
  | .cpWild => true
  | .cpVar _ _ => true
  | .cpPrim tag (.vBool b') .tBool => tag == .tagBool && b == b'
  | .cpOr l r => coversBoolLit b l || coversBoolLit b r
  | _ => false

/-- Checks whether a single `CheckedPat` irrefutably covers union member `m`. -/
def coversMemberSingle (m : MemberTy) : CheckedPat → Bool
  | .cpWild => true
  | .cpVar _ _ => true
  | .cpOr l r => coversMemberSingle m l || coversMemberSingle m r
  | .cpAtom tag aid isNamed slots =>
      match m with
      | .mAtom aid' payload =>
          tag == .tagAtom aid && aid == aid' &&
          (match payload with
           | .none => !isNamed && slots.isEmpty
           | .ordered _ => !isNamed && checkedSlotsIrref slots
           | .named _ => isNamed && checkedSlotsIrref slots)
      | _ => false
  | .cpTuple tag ar slots =>
      match m with
      | .mTuple ts => tag == .tagTuple ar && ar == ts.length && checkedSlotsIrref slots
      | _ => false
  | .cpStruct tag sid slots =>
      match m with
      | .mStruct sid' => tag == .tagStruct sid && sid == sid' && checkedSlotsIrref slots
      | _ => false
  | .cpRecord tag tgt slots =>
      match m, tgt with
      | .mStruct sid', .rtStruct sid =>
          tag == .tagStruct sid && sid == sid' && checkedSlotsIrref slots
      | .mRecord fts', .rtRecord fts =>
          tag == .tagRecord fts.length && fts == fts' && checkedSlotsIrref slots
      | _, _ => false
  | .cpPrim _ _ _ => false

/-- Checks whether a list of checked arms exhaustively covers union member `m`. -/
def memberCoveredByArms (m : MemberTy) (arms : List CheckedPat) : Bool :=
  match m with
  | .mPrim .tBool =>
      arms.any (coversBoolLit true) && arms.any (coversBoolLit false)
  | _ =>
      arms.any (coversMemberSingle m)

/-- Typechecks all arms of a `match` expression. -/
def checkArms (env : ModEnv) (scrut : ScrutTy) :
    List Pat → Except PatCheckErr (List (CheckedPat × BindEnv))
  | [] => .ok []
  | p :: ps =>
      match checkPat env scrut p with
      | .error e => .error e
      | .ok a =>
          match checkArms env scrut ps with
          | .error e => .error e
          | .ok rest => .ok (a :: rest)

/-- Typechecks all arms and verifies full exhaustiveness over `scrut`. -/
def checkMatchExhaustive (env : ModEnv) (scrut : ScrutTy) (arms : List Pat) :
    Except PatCheckErr (List (CheckedPat × BindEnv)) :=
  match checkArms env scrut arms with
  | .error e => .error e
  | .ok checked =>
      let cps := checked.map Prod.fst
      if scrut.all (fun m => memberCoveredByArms m cps) then
        .ok checked
      else
        .error .nonExhaustive

/-! ## 7. Operational Semantics of Verified Lowered Patterns -/

/-- Evaluates a checked leaf sub-pattern against a primitive value. -/
def evalCheckedSubPat : CheckedSubPat → PrimVal → Option ValEnv
  | .cspWild, _ => some []
  | .cspVar x _, pv => some [(x, .bvPrim pv)]
  | .cspLit lit _, pv => if pv == lit then some [] else none

/-- Evaluates verified slot reads against a runtime slot vector (no default/sentinel reads!). -/
def evalCheckedSlots (vs : List PrimVal) : List (SlotIdx × CheckedSubPat) → Option ValEnv
  | [] => some []
  | (idx, csp) :: rest =>
      match nth? vs idx with
      | none => none
      | some pv =>
          match evalCheckedSubPat csp pv with
          | none => none
          | some e1 =>
              match evalCheckedSlots vs rest with
              | none => none
              | some e2 => some (e1 ++ e2)

/-- Evaluates a lowered `CheckedPat` against a runtime value `v`. -/
def evalCheckedPat (cp : CheckedPat) (v : Val) : Option ValEnv :=
  match cp with
  | .cpWild => some []
  | .cpVar x _ => some [(x, .bvScrut v)]
  | .cpPrim tag lit _ =>
      if valTag v == tag then
        match v with
        | .vPrim pv => if pv == lit then some [] else none
        | _ => none
      else none
  | .cpAtom tag aid isNamed slots =>
      if valTag v == tag then
        match v with
        | .vAtom aid' payload =>
            if aid == aid' then
              match payload, isNamed, slots with
              | .pvNone, false, [] => some []
              | .pvOrdered vs, false, _ => evalCheckedSlots vs slots
              | .pvNamed vs, true, _ => evalCheckedSlots vs slots
              | _, _, _ => none
            else none
        | _ => none
      else none
  | .cpTuple tag ar slots =>
      if valTag v == tag then
        match v with
        | .vTuple vs =>
            if vs.length == ar then evalCheckedSlots vs slots else none
        | _ => none
      else none
  | .cpStruct tag sid slots =>
      if valTag v == tag then
        match v with
        | .vStruct sid' vs =>
            if sid == sid' then evalCheckedSlots vs slots else none
        | _ => none
      else none
  | .cpRecord tag tgt slots =>
      if valTag v == tag then
        match v, tgt with
        | .vStruct sid' vs, .rtStruct sid =>
            if sid == sid' then evalCheckedSlots vs slots else none
        | .vRecord fids vs, .rtRecord fts =>
            if fids == fts.map Prod.fst then evalCheckedSlots vs slots else none
        | _, _ => none
      else none
  | .cpOr l r =>
      match evalCheckedPat l v with
      | some e => some e
      | none => evalCheckedPat r v

/-- First-match operational semantics over a list of checked arms. -/
def evalMatchAux (idx : Nat) (v : Val) : List CheckedPat → Option (Nat × ValEnv)
  | [] => none
  | cp :: rest =>
      match evalCheckedPat cp v with
      | some venv => some (idx, venv)
      | none => evalMatchAux (idx + 1) v rest

def evalMatch (arms : List CheckedPat) (v : Val) : Option (Nat × ValEnv) :=
  evalMatchAux 0 v arms

/-! ## 8. Runtime Binding Environment Typing -/

/-- A runtime bound value matches its static `BoundTy`. -/
def boundValHasTy (env : ModEnv) : BoundVal → BoundTy → Bool
  | .bvPrim pv, .btPrim pt => primValHasTy pv pt
  | .bvScrut v, .btScrut s => valHasScrutTy env v s
  | _, _ => false

/-- Runtime value environment agrees point-for-point with static binding environment. -/
def valEnvTyped (env : ModEnv) : ValEnv → BindEnv → Bool
  | [], [] => true
  | (x, bv) :: vr, (y, bt) :: br =>
      x == y && boundValHasTy env bv bt && valEnvTyped env vr br
  | _, _ => false

/-! ## 9. Core Structural, Zero-Fallback, and Injective Tag Theorems -/

/-- Theorem 1: Every `RuntimeTag` has a strictly positive numeric tag code (zero `tag-0`). -/
theorem tagCode_pos (t : RuntimeTag) : tagCode t > 0 := by
  cases t <;> simp [tagCode] <;> omega

/-- Theorem 2: `memberTag` never emits tag 0. -/
theorem memberTag_code_pos (m : MemberTy) : tagCode (memberTag m) > 0 :=
  tagCode_pos (memberTag m)

/-- Theorem 3: `tagCode` is globally injective across all `RuntimeTag` constructors. -/
theorem tagCode_injective : ∀ t1 t2 : RuntimeTag, tagCode t1 = tagCode t2 → t1 = t2 := by
  intro t1 t2 h
  cases t1 <;> cases t2 <;> simp [tagCode, AtomId, StructId] at h ⊢ <;> first | rfl | omega | (congr 1; omega)

/-- Helper: `primListHasTys` preserves list length. -/
theorem primListHasTys_length (vs : List PrimVal) (ts : List PrimTy)
    (h : primListHasTys vs ts = true) : vs.length = ts.length := by
  induction vs generalizing ts with
  | nil =>
      cases ts <;> simp [primListHasTys] at h ⊢
  | cons _ as ih =>
      cases ts with
      | nil => simp [primListHasTys] at h
      | cons _ bs =>
          simp [primListHasTys] at h
          simp [ih bs h.2]

/-- Constructive `Nat` BEq reflection avoiding `Classical.choice`. -/
private theorem nat_beq_true_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- Constructive `Nat` BEq inequality avoiding `Classical.choice`. -/
private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- Constructive `Bool` BEq reflection avoiding `Classical.choice`. -/
private theorem bool_beq_true_iff (a b : Bool) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Constructive `RuntimeTag` BEq reflection avoiding `Classical.choice`. -/
private theorem runtimeTag_beq_true_iff (a b : RuntimeTag) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => h ▸ decide_eq_true rfl⟩

/-- Constructive `QualPath` BEq reflection avoiding `Classical.choice`. -/
private theorem qualPath_beq_true_iff (a b : QualPath) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => h ▸ decide_eq_true rfl⟩

/-- Constructive `PrimTy` BEq reflection avoiding `Classical.choice`. -/
private theorem primTy_beq_true_iff (a b : PrimTy) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => h ▸ decide_eq_true rfl⟩

/-- Constructive `MemberTy` BEq reflection avoiding `Classical.choice`. -/
private theorem memberTy_beq_true_iff (a b : MemberTy) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => h ▸ decide_eq_true rfl⟩

/-- Constructive `BoundTy` BEq reflection avoiding `Classical.choice`. -/
private theorem boundTy_beq_true_iff (a b : BoundTy) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => h ▸ decide_eq_true rfl⟩

/-- Constructive `Prod` BEq reflection avoiding `Classical.choice`. -/
private theorem prod_beq_true_iff {α β : Type} [BEq α] [BEq β]
    (hα : ∀ x y : α, (x == y) = true ↔ x = y)
    (hβ : ∀ x y : β, (x == y) = true ↔ x = y)
    (p q : α × β) : (p == q) = true ↔ p = q := by
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  constructor
  · intro h
    change ((a1 == a2) && (b1 == b2)) = true at h
    cases ha : (a1 == a2) <;> cases hb : (b1 == b2)
    · rw [ha, hb] at h; cases h
    · rw [ha, hb] at h; cases h
    · rw [ha, hb] at h; cases h
    · exact Prod.ext ((hα a1 a2).mp ha) ((hβ b1 b2).mp hb)
  · intro h
    cases h
    change ((a1 == a1) && (b1 == b1)) = true
    rw [(hα a1 a1).mpr rfl, (hβ b1 b1).mpr rfl]
    rfl

/-- Constructive `List` BEq reflection avoiding `Classical.choice`. -/
private theorem list_beq_true_iff {α : Type} [BEq α]
    (hα : ∀ x y : α, (x == y) = true ↔ x = y)
    (xs ys : List α) : (xs == ys) = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons _ _ => constructor <;> intro h <;> cases h
  | cons a as ih =>
      cases ys with
      | nil => constructor <;> intro h <;> cases h
      | cons b bs =>
          constructor
          · intro h
            change ((a == b) && (as == bs)) = true at h
            cases hab : (a == b) <;> cases hbs : (as == bs)
            · rw [hab, hbs] at h; cases h
            · rw [hab, hbs] at h; cases h
            · rw [hab, hbs] at h; cases h
            · rw [(hα a b).mp hab, (ih bs).mp hbs]
          · intro h
            cases h
            change ((a == a) && (as == as)) = true
            rw [(hα a a).mpr rfl, (ih as).mpr rfl]
            rfl

private theorem fieldList_beq_true_iff (xs ys : List (FieldId × PrimTy)) :
    (xs == ys) = true ↔ xs = ys :=
  list_beq_true_iff (prod_beq_true_iff nat_beq_true_iff primTy_beq_true_iff) xs ys

private theorem bindEnv_beq_true_iff (xs ys : BindEnv) :
    (xs == ys) = true ↔ xs = ys :=
  list_beq_true_iff (prod_beq_true_iff nat_beq_true_iff boundTy_beq_true_iff) xs ys

private theorem fidList_beq_true_iff (xs ys : List FieldId) :
    (xs == ys) = true ↔ xs = ys :=
  list_beq_true_iff nat_beq_true_iff xs ys

/-- Constructive `PrimVal` BEq reflection avoiding `Classical.choice`. -/
private theorem primVal_beq_true_iff (a b : PrimVal) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => h ▸ decide_eq_true rfl⟩

private theorem nat_beq_self_eq_true (a : Nat) : (a == a) = true := Nat.beq_refl a

private theorem bool_beq_self_eq_true (a : Bool) : (a == a) = true := by cases a <;> rfl
private theorem runtimeTag_beq_self_eq_true (a : RuntimeTag) : (a == a) = true := decide_eq_true rfl
private theorem primVal_beq_self_eq_true (a : PrimVal) : (a == a) = true := decide_eq_true rfl
private theorem primTy_beq_self_eq_true (a : PrimTy) : (a == a) = true := decide_eq_true rfl
private theorem memberTy_beq_self_eq_true (a : MemberTy) : (a == a) = true := decide_eq_true rfl
private theorem qualPath_beq_self_eq_true (a : QualPath) : (a == a) = true := decide_eq_true rfl

private theorem nat_bne_true_iff (a b : Nat) : (a != b) = true ↔ a ≠ b := by
  change (!(a == b)) = true ↔ a ≠ b
  cases hb : (a == b) with
  | false =>
      constructor
      · intro _ heq; subst heq; rw [nat_beq_self_eq_true] at hb; cases hb
      · intro _; rfl
  | true =>
      have heq := Nat.eq_of_beq_eq_true hb
      constructor
      · intro h; cases h
      · intro hne; exact absurd heq hne

attribute [-simp] beq_iff_eq BEq.rfl bne_iff_ne
attribute [local simp] nat_bne_true_iff
attribute [local simp] bool_beq_self_eq_true runtimeTag_beq_self_eq_true primVal_beq_self_eq_true
  primTy_beq_self_eq_true memberTy_beq_self_eq_true qualPath_beq_self_eq_true
attribute [local simp] primVal_beq_true_iff nat_beq_self_eq_true
attribute [local simp] nat_beq_true_iff bool_beq_true_iff runtimeTag_beq_true_iff
  qualPath_beq_true_iff primTy_beq_true_iff memberTy_beq_true_iff boundTy_beq_true_iff
  fieldList_beq_true_iff bindEnv_beq_true_iff fidList_beq_true_iff

/-- Theorem 4: Well-typed runtime values always carry the exact `memberTag` of their member type. -/
theorem valTag_eq_memberTag (env : ModEnv) (v : Val) (m : MemberTy)
    (h : valHasMemberTy env v m = true) : valTag v = memberTag m := by
  cases v <;> cases m <;> simp [valHasMemberTy] at h
  · rename_i pv pt
    cases pv <;> cases pt <;> simp [primValHasTy] at h <;> rfl
  · rcases h with ⟨ha, _⟩
    simp [valTag, memberTag, ha]
  · simp [valTag, memberTag, primListHasTys_length _ _ h]
  · split at h
    · simp [valTag, memberTag, h.1]
    · simp at h
  · rcases h with ⟨hf, _⟩
    simp [valTag, memberTag, hf]

/-- Theorem 5: `lookupFieldSlotAux` returns an exact in-bounds index and matching field entry. -/
theorem lookupFieldSlotAux_sound (fields : List (FieldId × PrimTy)) (idx : Nat) (fid : FieldId)
    (slot : Nat) (ty : PrimTy)
    (h : lookupFieldSlotAux idx fid fields = some (slot, ty)) :
    idx ≤ slot ∧ nth? fields (slot - idx) = some (fid, ty) := by
  induction fields generalizing idx with
  | nil => simp [lookupFieldSlotAux] at h
  | cons hd tl ih =>
      rcases hd with ⟨f, ft⟩
      simp [lookupFieldSlotAux] at h
      split at h
      · rename_i hfeq
        simp at hfeq h
        rcases h with ⟨hslot, hty⟩
        subst hslot hty hfeq
        simp [nth?]
      · obtain ⟨hle, hnth⟩ := ih (idx + 1) h
        have hpos : slot - idx = (slot - (idx + 1)) + 1 := by omega
        exact ⟨by omega, by rw [hpos]; simpa [nth?] using hnth⟩

/-- Theorem 6: `lookupFieldSlot` returns an exact in-bounds slot index matching the declared field. -/
theorem lookupFieldSlot_sound (fields : List (FieldId × PrimTy)) (fid : FieldId)
    (slot : SlotIdx) (ty : PrimTy)
    (h : lookupFieldSlot fields fid = some (slot, ty)) :
    nth? fields slot = some (fid, ty) := by
  have haux := lookupFieldSlotAux_sound fields 0 fid slot ty h
  simpa using haux.2

/-- Theorem 7: Zero `slot-k` fallback — absent field always yields `none`. -/
theorem lookupFieldSlot_none_of_not_mem (fields : List (FieldId × PrimTy)) (fid : FieldId)
    (h : ∀ p ∈ fields, p.1 ≠ fid) : lookupFieldSlot fields fid = none := by
  have haux : ∀ (idx : Nat), lookupFieldSlotAux idx fid fields = none := by
    induction fields with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro idx
        rcases hd with ⟨f, ft⟩
        have hne : f ≠ fid := h (f, ft) (List.Mem.head _)
        have hbeq : (f == fid) = false := nat_beq_false_of_ne hne
        simp [lookupFieldSlotAux, hbeq]
        exact ih (fun p hp => h p (List.Mem.tail _ hp)) (idx + 1)
  exact haux 0

/-- Theorem 8: `resolveQualStruct` returns only a struct whose FULL module-qualified path matches. -/
theorem resolveQualStruct_sound (env : ModEnv) (path : QualPath) (sd : StructDecl)
    (h : resolveQualStruct env path = some sd) :
    sd ∈ env.structs ∧ sd.qualPath = path := by
  unfold resolveQualStruct at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp at hpred
  exact ⟨hmem, hpred⟩

/-- Helper: `lookupStructById` returns a struct in `env.structs` with matching `sid`. -/
theorem lookupStructById_sound (env : ModEnv) (sid : StructId) (sd : StructDecl)
    (h : lookupStructById env sid = some sd) :
    sd ∈ env.structs ∧ sd.sid = sid := by
  unfold lookupStructById at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp at hpred
  exact ⟨hmem, hpred⟩

/-- Helper: `findAtomMember` returns a payload belonging to an actual `.mAtom` in `scrut`. -/
theorem findAtomMember_sound (scrut : ScrutTy) (aid : AtomId) (pty : AtomPayloadTy)
    (h : findAtomMember scrut aid = some pty) :
    .mAtom aid pty ∈ scrut := by
  unfold findAtomMember at h
  cases hfind : scrut.find? (fun m => match m with | .mAtom a _ => a == aid | _ => false) with
  | none => simp [hfind] at h
  | some m =>
      have hm := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some hfind
      cases m with
      | mAtom a pt =>
          simp [hfind] at h
          simp at hp
          subst hp h
          exact hm
      | _ => simp at hp

/-- Helper: `findTupleMember` returns a tuple member in `scrut` of exact arity `ar`. -/
theorem findTupleMember_sound (scrut : ScrutTy) (ar : Nat) (ts : List PrimTy)
    (h : findTupleMember scrut ar = some ts) :
    .mTuple ts ∈ scrut ∧ ts.length = ar := by
  unfold findTupleMember at h
  cases hfind : scrut.find? (fun m => match m with | .mTuple t => t.length == ar | _ => false) with
  | none => simp [hfind] at h
  | some m =>
      have hm := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some hfind
      cases m with
      | mTuple t =>
          simp [hfind] at h
          simp at hp
          subst h
          exact ⟨hm, hp⟩
      | _ => simp at hp

/-- Theorem 9: Distinct module qualifiers never alias under `resolveQualStruct`. -/
theorem resolveQualStruct_distinct_modules (env : ModEnv) (p1 p2 : QualPath)
    (sd1 sd2 : StructDecl)
    (h1 : resolveQualStruct env p1 = some sd1)
    (h2 : resolveQualStruct env p2 = some sd2)
    (hmod : p1.mods ≠ p2.mods) : sd1 ≠ sd2 := by
  intro heq
  have hp1 := (resolveQualStruct_sound env p1 sd1 h1).2
  have hp2 := (resolveQualStruct_sound env p2 sd2 h2).2
  rw [heq] at hp1
  rw [hp1] at hp2
  exact hmod (congrArg QualPath.mods hp2)

/-- Helper: `primListHasTys` implies slot-wise typing at any valid `nth?` index. -/
theorem nth_primListHasTys (vs : List PrimVal) (ts : List PrimTy) (i : Nat)
    (v : PrimVal) (t : PrimTy)
    (hty : primListHasTys vs ts = true)
    (hv : nth? vs i = some v) (ht : nth? ts i = some t) :
    primValHasTy v t = true := by
  induction vs generalizing ts i with
  | nil => simp [nth?] at hv
  | cons a as ih =>
      cases ts with
      | nil => simp [primListHasTys] at hty
      | cons b bs =>
          simp [primListHasTys] at hty
          cases i with
          | zero =>
              simp [nth?] at hv ht
              subst hv ht
              exact hty.1
          | succ k =>
              simp [nth?] at hv ht
              exact ih bs k hty.2 hv ht

/-- Helper: `nth?` commutes with `List.map`. -/
theorem nth_map (f : α → β) (xs : List α) (i : Nat) :
    nth? (xs.map f) i = (nth? xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ as ih =>
      cases i with
      | zero => rfl
      | succ k => exact ih k

/-- Helper: `primListHasTys` implies `nth? vs i` is `some` whenever `nth? ts i` is `some`. -/
theorem nth_some_of_primListHasTys (vs : List PrimVal) (ts : List PrimTy) (i : Nat) (t : PrimTy)
    (hty : primListHasTys vs ts = true) (ht : nth? ts i = some t) :
    ∃ v, nth? vs i = some v ∧ primValHasTy v t = true := by
  induction vs generalizing ts i with
  | nil =>
      cases ts with
      | nil => simp [nth?] at ht
      | cons _ _ => simp [primListHasTys] at hty
  | cons a as ih =>
      cases ts with
      | nil => simp [primListHasTys] at hty
      | cons b bs =>
          simp [primListHasTys] at hty
          cases i with
          | zero =>
              simp [nth?] at ht
              subst ht
              exact ⟨a, rfl, hty.1⟩
          | succ k =>
              simp [nth?] at ht
              exact ih bs k hty.2 ht

/-- Helper: `valEnvTyped` distributes over list append. -/
theorem valEnvTyped_append (env : ModEnv) (v1 v2 : ValEnv) (b1 b2 : BindEnv)
    (h1 : valEnvTyped env v1 b1 = true) (h2 : valEnvTyped env v2 b2 = true) :
    valEnvTyped env (v1 ++ v2) (b1 ++ b2) = true := by
  induction v1 generalizing b1 with
  | nil =>
      cases b1 with
      | nil => exact h2
      | cons _ _ => simp [valEnvTyped] at h1
  | cons hd tl ih =>
      cases b1 with
      | nil => simp [valEnvTyped] at h1
      | cons bhd btl =>
          rcases hd with ⟨x, bv⟩
          rcases bhd with ⟨y, bt⟩
          simp [valEnvTyped] at h1 ⊢
          exact ⟨⟨h1.1.1, h1.1.2⟩, ih btl h1.2⟩

/-! ## 10. Verified-Tag & Verified-Slot Invariants on `CheckedPat` -/

/-- Predicate asserting every tag in `cp` is strictly positive (zero `tag-0` fallback). -/
def checkedPatNoTagZero : CheckedPat → Prop
  | .cpWild => True
  | .cpVar _ _ => True
  | .cpPrim tag _ _ => tagCode tag > 0
  | .cpAtom tag _ _ _ => tagCode tag > 0
  | .cpTuple tag _ _ => tagCode tag > 0
  | .cpStruct tag _ _ => tagCode tag > 0
  | .cpRecord tag _ _ => tagCode tag > 0
  | .cpOr l r => checkedPatNoTagZero l ∧ checkedPatNoTagZero r

/-- Theorem 10: Every `CheckedPat` structurally obeys zero `tag-0` fallback. -/
theorem checkedPat_no_tag_zero (cp : CheckedPat) : checkedPatNoTagZero cp := by
  induction cp with
  | cpWild => trivial
  | cpVar _ _ => trivial
  | cpPrim tag _ _ => exact tagCode_pos tag
  | cpAtom tag _ _ _ => exact tagCode_pos tag
  | cpTuple tag _ _ => exact tagCode_pos tag
  | cpStruct tag _ _ => exact tagCode_pos tag
  | cpRecord tag _ _ => exact tagCode_pos tag
  | cpOr _ _ ihl ihr => exact ⟨ihl, ihr⟩

/-- Predicate asserting every tag in `cp` corresponds to an actual union member in `scrut`. -/
def checkedPatTagsInScrut (scrut : ScrutTy) : CheckedPat → Prop
  | .cpWild => True
  | .cpVar _ _ => True
  | .cpPrim tag _ _ => ∃ m ∈ scrut, memberTag m = tag
  | .cpAtom tag _ _ _ => ∃ m ∈ scrut, memberTag m = tag
  | .cpTuple tag _ _ => ∃ m ∈ scrut, memberTag m = tag
  | .cpStruct tag _ _ => ∃ m ∈ scrut, memberTag m = tag
  | .cpRecord tag _ _ => ∃ m ∈ scrut, memberTag m = tag
  | .cpOr l r => checkedPatTagsInScrut scrut l ∧ checkedPatTagsInScrut scrut r

/-- Helper: `matchingRecordMembers` only yields members actually present in `scrut`. -/
theorem matchingRecordMembers_mem (env : ModEnv) (scrut : ScrutTy) (fids : List FieldId)
    (tgt : RecTarget) (tag : RuntimeTag) (layout : List (FieldId × PrimTy))
    (h : (tgt, tag, layout) ∈ matchingRecordMembers env scrut fids) :
    (∃ sid sd, tgt = .rtStruct sid ∧ tag = .tagStruct sid ∧
        lookupStructById env sid = some sd ∧ layout = sd.fields ∧ .mStruct sid ∈ scrut) ∨
    (tgt = .rtRecord layout ∧ tag = .tagRecord layout.length ∧ .mRecord layout ∈ scrut) := by
  unfold matchingRecordMembers at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨m, hm, hfm⟩
  cases m with
  | mPrim _ => simp at hfm
  | mAtom _ _ => simp at hfm
  | mTuple _ => simp at hfm
  | mStruct sid =>
      simp at hfm
      cases hlu : lookupStructById env sid with
      | none => simp [hlu] at hfm
      | some sd =>
          simp [hlu] at hfm
          rcases hfm with ⟨_, htgt, htag, hlay⟩
          exact Or.inl ⟨sid, sd, htgt.symm, htag.symm, hlu, hlay.symm, hm⟩
  | mRecord fts =>
      simp at hfm
      rcases hfm with ⟨_, htgt, htag, hlay⟩
      subst hlay
      exact Or.inr ⟨htgt.symm, htag.symm, hm⟩

/-- Theorem 11: Every tag emitted by `checkPat` belongs to an actual member of `scrut`. -/
theorem checkPat_tags_in_scrut (env : ModEnv) (scrut : ScrutTy) (p : Pat)
    (cp : CheckedPat) (benv : BindEnv)
    (h : checkPat env scrut p = .ok (cp, benv)) :
    checkedPatTagsInScrut scrut cp := by
  induction p generalizing cp benv with
  | pWild =>
      simp [checkPat] at h; rcases h with ⟨rfl, _⟩; trivial
  | pVar x =>
      simp [checkPat] at h; rcases h with ⟨rfl, _⟩; trivial
  | pPrim pv =>
      simp [checkPat] at h
      split at h
      · rename_i hmem
        simp at h
        rcases h with ⟨rfl, _⟩
        unfold hasPrimMember at hmem
        rw [List.any_eq_true] at hmem
        rcases hmem with ⟨m, hm, heq⟩
        simp at heq
        subst heq
        exact ⟨.mPrim (primValTy pv), hm, rfl⟩
      · simp at h
  | pAtom aid ordered named =>
      simp [checkPat] at h
      cases hfa : findAtomMember scrut aid with
      | none => simp [hfa] at h
      | some pty =>
          have hm : .mAtom aid pty ∈ scrut := findAtomMember_sound scrut aid pty hfa
          cases pty with
          | none =>
              simp [hfa] at h
              split at h
              · simp at h; rcases h with ⟨rfl, _⟩
                exact ⟨.mAtom aid .none, hm, rfl⟩
              · simp at h
          | ordered tys =>
              simp [hfa] at h
              split at h
              · simp at h
              · cases hco : checkOrderedSubPats 0 ordered tys with
                | error _ => simp [hco] at h
                | ok res =>
                    simp [hco] at h
                    rcases h with ⟨rfl, _⟩
                    exact ⟨.mAtom aid (.ordered tys), hm, rfl⟩
          | named fts =>
              simp [hfa] at h
              split at h
              · cases hdup : findDupField named with
                | some _ => simp [hdup] at h
                | none =>
                    cases hnf : checkNamedFields (.unknownAtomField aid) fts named with
                    | error _ => simp [hdup, hnf] at h
                    | ok res =>
                        simp [hdup, hnf] at h
                        rcases h with ⟨rfl, _⟩
                        exact ⟨.mAtom aid (.named fts), hm, rfl⟩
              · simp at h
  | pTuple elems =>
      simp [checkPat] at h
      cases hft : findTupleMember scrut elems.length with
      | none => simp [hft] at h
      | some tys =>
          obtain ⟨hm, hlen⟩ := findTupleMember_sound scrut elems.length tys hft
          simp [hft] at h
          cases hco : checkOrderedSubPats 0 elems tys with
          | error _ => simp [hco] at h
          | ok res =>
              simp [hco] at h
              rcases h with ⟨rfl, _⟩
              exact ⟨.mTuple tys, hm, by simp [memberTag, hlen]⟩
  | pCtor path fields =>
      simp [checkPat] at h
      cases hrs : resolveQualStruct env path with
      | none => simp [hrs] at h
      | some sd =>
          simp [hrs] at h
          split at h
          · simp at h
          · rename_i hmem
            simp at hmem
            cases hdup : findDupField fields with
            | some _ => simp [hdup] at h
            | none =>
                cases hnf : checkNamedFields (.unknownStructField sd.sid) sd.fields fields with
                | error _ => simp [hdup, hnf] at h
                | ok res =>
                    simp [hdup, hnf] at h
                    rcases h with ⟨rfl, _⟩
                    unfold hasStructMember at hmem
                    rw [List.any_eq_true] at hmem
                    rcases hmem with ⟨m, hm, heq⟩
                    simp at heq
                    subst heq
                    exact ⟨.mStruct sd.sid, hm, rfl⟩
  | pRecord fields =>
      simp [checkPat] at h
      cases hdup : findDupField fields with
      | some _ => simp [hdup] at h
      | none =>
          simp [hdup] at h
          cases hmrm : matchingRecordMembers env scrut (fields.map Prod.fst) with
          | nil => simp [hmrm] at h
          | cons hd tl =>
              cases tl with
              | cons _ _ => simp [hmrm] at h
              | nil =>
                  rcases hd with ⟨tgt, tag, layout⟩
                  simp [hmrm] at h
                  cases hnf : checkNamedFields (fun _ => .noMatchingRecordMember) layout fields with
                  | error _ => simp [hnf] at h
                  | ok res =>
                      simp [hnf] at h
                      rcases h with ⟨rfl, _⟩
                      have hmem : (tgt, tag, layout) ∈ matchingRecordMembers env scrut (fields.map Prod.fst) := by
                        rw [hmrm]; exact List.Mem.head _
                      rcases matchingRecordMembers_mem env scrut (fields.map Prod.fst) tgt tag layout hmem with
                        ⟨sid, _, _, htag, _, _, hm⟩ | ⟨_, htag, hm⟩
                      · exact ⟨.mStruct sid, hm, by simp [memberTag, htag]⟩
                      · exact ⟨.mRecord layout, hm, by simp [memberTag, htag]⟩
  | pOr lhs rhs ihl ihr =>
      simp [checkPat] at h
      cases hl : checkPat env scrut lhs with
      | error _ => simp [hl] at h
      | ok rl =>
          cases hr : checkPat env scrut rhs with
          | error _ => simp [hl, hr] at h
          | ok rr =>
              simp [hl, hr] at h
              split at h
              · simp at h
                rcases h with ⟨rfl, _⟩
                exact ⟨ihl rl.1 rl.2 hl, ihr rr.1 rr.2 hr⟩
              · simp at h

/-- Theorem 12: Struct pattern typechecking requires exact full module-qualified path resolution. -/
theorem checkPat_ctor_exact_qual_path (env : ModEnv) (scrut : ScrutTy)
    (path : QualPath) (fields : List (FieldId × SubPat))
    (cp : CheckedPat) (benv : BindEnv)
    (h : checkPat env scrut (.pCtor path fields) = .ok (cp, benv)) :
    ∃ sd, sd ∈ env.structs ∧ sd.qualPath = path ∧ .mStruct sd.sid ∈ scrut := by
  simp [checkPat] at h
  cases hrs : resolveQualStruct env path with
  | none => simp [hrs] at h
  | some sd =>
      simp [hrs] at h
      split at h
      · simp at h
      · rename_i hmem
        simp at hmem
        unfold hasStructMember at hmem
        rw [List.any_eq_true] at hmem
        rcases hmem with ⟨m, hm, heq⟩
        simp at heq
        subst heq
        obtain ⟨hsin, hqp⟩ := resolveQualStruct_sound env path sd hrs
        exact ⟨sd, hsin, hqp, hm⟩

/-! ## 11. Verified-Slot Bounds & Runtime Type Preservation Theorems -/

/-- Every `(idx, csp)` in `slots` is strictly in-bounds of `tys`. -/
def slotsInBounds (tys : List PrimTy) (slots : List (SlotIdx × CheckedSubPat)) : Prop :=
  ∀ p ∈ slots, ∃ t, nth? tys p.1 = some t

/-- Theorem 13: `checkOrderedSubPats` produces strictly in-bounds slot indices. -/
theorem checkOrderedSubPats_in_bounds (base : Nat) (sps : List SubPat) (ts allTs : List PrimTy)
    (slots : List (SlotIdx × CheckedSubPat)) (benv : BindEnv)
    (hchk : checkOrderedSubPats base sps ts = .ok (slots, benv))
    (hshift : ∀ k t, nth? ts k = some t → nth? allTs (base + k) = some t) :
    slotsInBounds allTs slots := by
  induction sps generalizing base ts slots benv with
  | nil =>
      cases ts with
      | nil =>
          simp [checkOrderedSubPats] at hchk
          rcases hchk with ⟨rfl, _⟩
          intro p hp; cases hp
      | cons _ _ => simp [checkOrderedSubPats] at hchk
  | cons sp rest ih =>
      cases ts with
      | nil => simp [checkOrderedSubPats] at hchk
      | cons ty tys =>
          simp [checkOrderedSubPats] at hchk
          cases hc1 : checkSubPat ty sp with
          | error _ => simp [hc1] at hchk
          | ok r1 =>
              cases hc2 : checkOrderedSubPats (base + 1) rest tys with
              | error _ => simp [hc1, hc2] at hchk
              | ok r2 =>
                  simp [hc1, hc2] at hchk
                  rcases hchk with ⟨rfl, _⟩
                  intro p hp
                  cases hp with
                  | head =>
                      exact ⟨ty, by simpa using hshift 0 ty rfl⟩
                  | tail _ hp2 =>
                      have hshift2 : ∀ k t, nth? tys k = some t → nth? allTs (base + 1 + k) = some t := by
                        intro k t htk
                        have h1 : base + 1 + k = base + (k + 1) := by omega
                        rw [h1]
                        exact hshift (k + 1) t htk
                      exact ih (base + 1) tys r2.1 r2.2 hc2 hshift2 p hp2

/-- Theorem 14: `checkNamedFields` produces strictly in-bounds slot indices (zero `slot-k` fallback). -/
theorem checkNamedFields_in_bounds (mkErr : FieldId → PatCheckErr)
    (layout : List (FieldId × PrimTy)) (fields : List (FieldId × SubPat))
    (slots : List (SlotIdx × CheckedSubPat)) (benv : BindEnv)
    (hchk : checkNamedFields mkErr layout fields = .ok (slots, benv)) :
    slotsInBounds (layout.map Prod.snd) slots := by
  induction fields generalizing slots benv with
  | nil =>
      simp [checkNamedFields] at hchk
      rcases hchk with ⟨rfl, _⟩
      intro p hp; cases hp
  | cons hd tl ih =>
      rcases hd with ⟨fid, sp⟩
      simp [checkNamedFields] at hchk
      cases hlu : lookupFieldSlot layout fid with
      | none => simp [hlu] at hchk
      | some res =>
          rcases res with ⟨slotIdx, fty⟩
          simp [hlu] at hchk
          cases hc1 : checkSubPat fty sp with
          | error _ => simp [hc1] at hchk
          | ok r1 =>
              cases hc2 : checkNamedFields mkErr layout tl with
              | error _ => simp [hc1, hc2] at hchk
              | ok r2 =>
                  simp [hc1, hc2] at hchk
                  rcases hchk with ⟨rfl, _⟩
                  intro p hp
                  cases hp with
                  | head =>
                      have hlay := lookupFieldSlot_sound layout fid slotIdx fty hlu
                      exact ⟨fty, by rw [nth_map, hlay]; rfl⟩
                  | tail _ hp2 =>
                      exact ih r2.1 r2.2 hc2 p hp2

/-- Theorem 15: `checkSubPat` preserves runtime typing on match. -/
theorem checkSubPat_eval_preservation (env : ModEnv) (ty : PrimTy) (sp : SubPat)
    (csp : CheckedSubPat) (benv : BindEnv) (pv : PrimVal) (venv : ValEnv)
    (hchk : checkSubPat ty sp = .ok (csp, benv))
    (hval : primValHasTy pv ty = true)
    (heval : evalCheckedSubPat csp pv = some venv) :
    valEnvTyped env venv benv = true := by
  cases sp with
  | spWild =>
      simp [checkSubPat] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      simp [evalCheckedSubPat] at heval
      subst heval
      rfl
  | spVar x =>
      simp [checkSubPat] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      simp [evalCheckedSubPat] at heval
      subst heval
      simp [valEnvTyped, boundValHasTy, hval]
  | spLit lit =>
      simp [checkSubPat] at hchk
      split at hchk
      · simp at hchk
        rcases hchk with ⟨rfl, rfl⟩
        simp [evalCheckedSubPat] at heval
        rcases heval with ⟨_, rfl⟩
        rfl
      · simp at hchk

/-- Theorem 16: `checkOrderedSubPats` preserves runtime binding typing. -/
theorem checkOrderedSubPats_eval_preservation (env : ModEnv) (base : Nat)
    (sps : List SubPat) (ts : List PrimTy)
    (slots : List (SlotIdx × CheckedSubPat)) (benv : BindEnv)
    (vs : List PrimVal) (allTs : List PrimTy) (venv : ValEnv)
    (hchk : checkOrderedSubPats base sps ts = .ok (slots, benv))
    (hshift : ∀ k t, nth? ts k = some t → nth? allTs (base + k) = some t)
    (hvs : primListHasTys vs allTs = true)
    (heval : evalCheckedSlots vs slots = some venv) :
    valEnvTyped env venv benv = true := by
  induction sps generalizing base ts slots benv venv with
  | nil =>
      cases ts with
      | nil =>
          simp [checkOrderedSubPats] at hchk
          rcases hchk with ⟨rfl, rfl⟩
          simp [evalCheckedSlots] at heval
          subst heval
          rfl
      | cons _ _ => simp [checkOrderedSubPats] at hchk
  | cons sp rest ih =>
      cases ts with
      | nil => simp [checkOrderedSubPats] at hchk
      | cons ty tys =>
          simp [checkOrderedSubPats] at hchk
          cases hc1 : checkSubPat ty sp with
          | error _ => simp [hc1] at hchk
          | ok r1 =>
              cases hc2 : checkOrderedSubPats (base + 1) rest tys with
              | error _ => simp [hc1, hc2] at hchk
              | ok r2 =>
                  simp [hc1, hc2] at hchk
                  rcases hchk with ⟨rfl, rfl⟩
                  simp [evalCheckedSlots] at heval
                  cases hnth : nth? vs base with
                  | none => simp [hnth] at heval
                  | some pv =>
                      simp [hnth] at heval
                      cases he1 : evalCheckedSubPat r1.1 pv with
                      | none => simp [he1] at heval
                      | some e1 =>
                          simp [he1] at heval
                          cases he2 : evalCheckedSlots vs r2.1 with
                          | none => simp [he2] at heval
                          | some e2 =>
                              simp [he2] at heval
                              subst heval
                              have ht0 : nth? allTs base = some ty := by
                                simpa using hshift 0 ty rfl
                              have hpv : primValHasTy pv ty = true :=
                                nth_primListHasTys vs allTs base pv ty hvs hnth ht0
                              have hv1 : valEnvTyped env e1 r1.2 = true :=
                                checkSubPat_eval_preservation env ty sp r1.1 r1.2 pv e1 hc1 hpv he1
                              have hshift2 : ∀ k t, nth? tys k = some t → nth? allTs (base + 1 + k) = some t := by
                                intro k t htk
                                have h1 : base + 1 + k = base + (k + 1) := by omega
                                rw [h1]
                                exact hshift (k + 1) t htk
                              have hv2 : valEnvTyped env e2 r2.2 = true :=
                                ih (base + 1) tys r2.1 r2.2 e2 hc2 hshift2 he2
                              exact valEnvTyped_append env e1 e2 r1.2 r2.2 hv1 hv2

/-- Theorem 17: `checkNamedFields` preserves runtime binding typing with zero `slot-k` fallback. -/
theorem checkNamedFields_eval_preservation (env : ModEnv) (mkErr : FieldId → PatCheckErr)
    (layout : List (FieldId × PrimTy)) (fields : List (FieldId × SubPat))
    (slots : List (SlotIdx × CheckedSubPat)) (benv : BindEnv)
    (vs : List PrimVal) (venv : ValEnv)
    (hchk : checkNamedFields mkErr layout fields = .ok (slots, benv))
    (hvs : primListHasTys vs (layout.map Prod.snd) = true)
    (heval : evalCheckedSlots vs slots = some venv) :
    valEnvTyped env venv benv = true := by
  induction fields generalizing slots benv venv with
  | nil =>
      simp [checkNamedFields] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      simp [evalCheckedSlots] at heval
      subst heval
      rfl
  | cons hd tl ih =>
      rcases hd with ⟨fid, sp⟩
      simp [checkNamedFields] at hchk
      cases hlu : lookupFieldSlot layout fid with
      | none => simp [hlu] at hchk
      | some res =>
          rcases res with ⟨slotIdx, fty⟩
          simp [hlu] at hchk
          cases hc1 : checkSubPat fty sp with
          | error _ => simp [hc1] at hchk
          | ok r1 =>
              cases hc2 : checkNamedFields mkErr layout tl with
              | error _ => simp [hc1, hc2] at hchk
              | ok r2 =>
                  simp [hc1, hc2] at hchk
                  rcases hchk with ⟨rfl, rfl⟩
                  simp [evalCheckedSlots] at heval
                  cases hnth : nth? vs slotIdx with
                  | none => simp [hnth] at heval
                  | some pv =>
                      simp [hnth] at heval
                      cases he1 : evalCheckedSubPat r1.1 pv with
                      | none => simp [he1] at heval
                      | some e1 =>
                          simp [he1] at heval
                          cases he2 : evalCheckedSlots vs r2.1 with
                          | none => simp [he2] at heval
                          | some e2 =>
                              simp [he2] at heval
                              subst heval
                              have hlay : nth? layout slotIdx = some (fid, fty) :=
                                lookupFieldSlot_sound layout fid slotIdx fty hlu
                              have htyAt : nth? (layout.map Prod.snd) slotIdx = some fty := by
                                rw [nth_map, hlay]; rfl
                              have hpv : primValHasTy pv fty = true :=
                                nth_primListHasTys vs (layout.map Prod.snd) slotIdx pv fty hvs hnth htyAt
                              have hv1 : valEnvTyped env e1 r1.2 = true :=
                                checkSubPat_eval_preservation env fty sp r1.1 r1.2 pv e1 hc1 hpv he1
                              have hv2 : valEnvTyped env e2 r2.2 = true :=
                                ih r2.1 r2.2 e2 hc2 he2
                              exact valEnvTyped_append env e1 e2 r1.2 r2.2 hv1 hv2

/-- Theorem 18 (Main Type Preservation): If `p` passes S63/S64 pattern typechecking against a
    well-formed environment and tag-disjoint union `scrut`, and a well-typed runtime value `v`
    matches its lowered `CheckedPat`, then all produced runtime bindings are strictly well-typed. -/
theorem checkPat_eval_preservation (env : ModEnv) (scrut : ScrutTy) (p : Pat)
    (cp : CheckedPat) (benv : BindEnv) (v : Val) (venv : ValEnv)
    (henv : envStructIdUnique env)
    (hdisj : scrutTagDisjoint scrut)
    (hchk : checkPat env scrut p = .ok (cp, benv))
    (hval : valHasScrutTy env v scrut = true)
    (heval : evalCheckedPat cp v = some venv) :
    valEnvTyped env venv benv = true := by
  have hmemv : ∃ m ∈ scrut, valHasMemberTy env v m = true := by
    unfold valHasScrutTy at hval
    rw [List.any_eq_true] at hval
    exact hval
  induction p generalizing cp benv venv with
  | pWild =>
      simp [checkPat] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      simp [evalCheckedPat] at heval
      subst heval
      rfl
  | pVar x =>
      simp [checkPat] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      simp [evalCheckedPat] at heval
      subst heval
      simp [valEnvTyped, boundValHasTy, hval]
  | pPrim pv =>
      simp [checkPat] at hchk
      split at hchk
      · simp at hchk
        rcases hchk with ⟨rfl, rfl⟩
        cases v with
        | vPrim pv' =>
            simp [evalCheckedPat] at heval
            rcases heval with ⟨_, _, rfl⟩
            rfl
        | _ => simp [evalCheckedPat] at heval
      · simp at hchk
  | pAtom aid ordered named =>
      simp [checkPat] at hchk
      cases hfa : findAtomMember scrut aid with
      | none => simp [hfa] at hchk
      | some pty =>
          have hm0 : .mAtom aid pty ∈ scrut := findAtomMember_sound scrut aid pty hfa
          cases pty with
          | none =>
              simp [hfa] at hchk
              split at hchk
              · simp at hchk
                rcases hchk with ⟨rfl, rfl⟩
                cases v with
                | vAtom aid' payload =>
                    cases payload with
                    | pvNone =>
                        simp [evalCheckedPat, valTag] at heval
                        rcases heval with ⟨_, _, rfl⟩
                        rfl
                    | pvOrdered vs =>
                        simp [evalCheckedPat, valTag, evalCheckedSlots] at heval
                        rcases heval with ⟨_, _, rfl⟩
                        rfl
                    | pvNamed fs =>
                        simp [evalCheckedPat, valTag] at heval
                | _ => simp [evalCheckedPat, valTag] at heval
              · simp at hchk
          | ordered tys =>
              simp [hfa] at hchk
              split at hchk
              · simp at hchk
              · cases hco : checkOrderedSubPats 0 ordered tys with
                | error _ => simp [hco] at hchk
                | ok res =>
                    simp [hco] at hchk
                    rcases hchk with ⟨rfl, rfl⟩
                    cases v with
                    | vAtom aid' payload =>
                        cases payload with
                        | pvOrdered vs =>
                            simp [evalCheckedPat, valTag] at heval
                            rcases heval with ⟨haeq, _, heval⟩
                            subst haeq
                            rcases hmemv with ⟨mv, hmv_in, hmv_ty⟩
                            have htagv : memberTag mv = .tagAtom aid' := by
                              rw [← valTag_eq_memberTag env _ mv hmv_ty]; rfl
                            have hmeq : mv = .mAtom aid' (.ordered tys) :=
                              hdisj mv (.mAtom aid' (.ordered tys)) hmv_in hm0 htagv
                            subst hmeq
                            simp [valHasMemberTy, atomPayloadHasTy] at hmv_ty
                            exact checkOrderedSubPats_eval_preservation env 0 ordered tys res.1 res.2 vs tys venv
                              hco (fun k t ht => by simpa using ht) hmv_ty heval
                        | pvNone =>
                            simp [evalCheckedPat, valTag] at heval
                            rcases heval with ⟨haeq, _, _⟩
                            subst haeq
                            rcases hmemv with ⟨mv, hmv_in, hmv_ty⟩
                            have htagv : memberTag mv = .tagAtom aid' := by
                              rw [← valTag_eq_memberTag env _ mv hmv_ty]; rfl
                            have hmeq : mv = .mAtom aid' (.ordered tys) :=
                              hdisj mv (.mAtom aid' (.ordered tys)) hmv_in hm0 htagv
                            subst hmeq
                            simp [valHasMemberTy, atomPayloadHasTy] at hmv_ty
                        | pvNamed _ => simp [evalCheckedPat, valTag] at heval
                    | _ => simp [evalCheckedPat, valTag] at heval
          | named fts =>
              simp [hfa] at hchk
              split at hchk
              · cases hdup : findDupField named with
                | some _ => simp [hdup] at hchk
                | none =>
                    cases hnf : checkNamedFields (.unknownAtomField aid) fts named with
                    | error _ => simp [hdup, hnf] at hchk
                    | ok res =>
                        simp [hdup, hnf] at hchk
                        rcases hchk with ⟨rfl, rfl⟩
                        cases v with
                        | vAtom aid' payload =>
                            cases payload with
                            | pvNamed vs =>
                                simp [evalCheckedPat, valTag] at heval
                                rcases heval with ⟨haeq, _, heval⟩
                                subst haeq
                                rcases hmemv with ⟨mv, hmv_in, hmv_ty⟩
                                have htagv : memberTag mv = .tagAtom aid' := by
                                  rw [← valTag_eq_memberTag env _ mv hmv_ty]; rfl
                                have hmeq : mv = .mAtom aid' (.named fts) :=
                                  hdisj mv (.mAtom aid' (.named fts)) hmv_in hm0 htagv
                                subst hmeq
                                simp [valHasMemberTy, atomPayloadHasTy] at hmv_ty
                                exact checkNamedFields_eval_preservation env (.unknownAtomField aid') fts named
                                  res.1 res.2 vs venv hnf hmv_ty heval
                            | _ => simp [evalCheckedPat, valTag] at heval
                        | _ => simp [evalCheckedPat, valTag] at heval
              · simp at hchk
  | pTuple elems =>
      simp [checkPat] at hchk
      cases hft : findTupleMember scrut elems.length with
      | none => simp [hft] at hchk
      | some tys =>
          obtain ⟨hm0, hlen⟩ := findTupleMember_sound scrut elems.length tys hft
          simp [hft] at hchk
          cases hco : checkOrderedSubPats 0 elems tys with
          | error _ => simp [hco] at hchk
          | ok res =>
              simp [hco] at hchk
              rcases hchk with ⟨rfl, rfl⟩
              cases v with
              | vTuple vs =>
                  simp [evalCheckedPat, valTag] at heval
                  rcases heval with ⟨hvlen, heval⟩
                  rcases hmemv with ⟨mv, hmv_in, hmv_ty⟩
                  have htagv : memberTag mv = .tagTuple elems.length := by
                    rw [← valTag_eq_memberTag env _ mv hmv_ty]; simp [valTag, hvlen]
                  have hmeq : mv = .mTuple tys :=
                    hdisj mv (.mTuple tys) hmv_in hm0 (by rw [htagv]; simp [memberTag, hlen])
                  subst hmeq
                  simp [valHasMemberTy] at hmv_ty
                  exact checkOrderedSubPats_eval_preservation env 0 elems tys res.1 res.2 vs tys venv
                    hco (fun k t ht => by simpa using ht) hmv_ty heval
              | _ => simp [evalCheckedPat, valTag] at heval
  | pCtor path fields =>
      simp [checkPat] at hchk
      cases hrs : resolveQualStruct env path with
      | none => simp [hrs] at hchk
      | some sd =>
          simp [hrs] at hchk
          split at hchk
          · simp at hchk
          · rename_i hmem
            simp at hmem
            cases hdup : findDupField fields with
            | some _ => simp [hdup] at hchk
            | none =>
                cases hnf : checkNamedFields (.unknownStructField sd.sid) sd.fields fields with
                | error _ => simp [hdup, hnf] at hchk
                | ok res =>
                    simp [hdup, hnf] at hchk
                    rcases hchk with ⟨rfl, rfl⟩
                    cases v with
                    | vStruct sid' vs =>
                        simp [evalCheckedPat, valTag] at heval
                        rcases heval with ⟨hseq, _, heval⟩
                        subst hseq
                        unfold hasStructMember at hmem
                        rw [List.any_eq_true] at hmem
                        rcases hmem with ⟨ms, hms_in, hms_eq⟩
                        simp at hms_eq
                        subst hms_eq
                        rcases hmemv with ⟨mv, hmv_in, hmv_ty⟩
                        have htagv : memberTag mv = .tagStruct sd.sid := by
                          rw [← valTag_eq_memberTag env _ mv hmv_ty]; rfl
                        have hmeq : mv = .mStruct sd.sid :=
                          hdisj mv (.mStruct sd.sid) hmv_in hms_in htagv
                        subst hmeq
                        simp [valHasMemberTy] at hmv_ty
                        cases hlu : lookupStructById env sd.sid with
                        | none => simp [hlu] at hmv_ty
                        | some sd' =>
                            simp [hlu] at hmv_ty
                            have hsd1 := (resolveQualStruct_sound env path sd hrs).1
                            have hsd2 := lookupStructById_sound env sd.sid sd' hlu
                            have hsdeq : sd' = sd := henv sd' sd hsd2.1 hsd1 hsd2.2
                            subst hsdeq
                            exact checkNamedFields_eval_preservation env (.unknownStructField sd'.sid)
                              sd'.fields fields res.1 res.2 vs venv hnf hmv_ty heval
                    | _ => simp [evalCheckedPat, valTag] at heval
  | pRecord fields =>
      simp [checkPat] at hchk
      cases hdup : findDupField fields with
      | some _ => simp [hdup] at hchk
      | none =>
          simp [hdup] at hchk
          cases hmrm : matchingRecordMembers env scrut (fields.map Prod.fst) with
          | nil => simp [hmrm] at hchk
          | cons hd tl =>
              cases tl with
              | cons _ _ => simp [hmrm] at hchk
              | nil =>
                  rcases hd with ⟨tgt, tag, layout⟩
                  simp [hmrm] at hchk
                  cases hnf : checkNamedFields (fun _ => .noMatchingRecordMember) layout fields with
                  | error _ => simp [hnf] at hchk
                  | ok res =>
                      simp [hnf] at hchk
                      rcases hchk with ⟨rfl, rfl⟩
                      have hmem : (tgt, tag, layout) ∈ matchingRecordMembers env scrut (fields.map Prod.fst) := by
                        rw [hmrm]; exact List.Mem.head _
                      rcases matchingRecordMembers_mem env scrut (fields.map Prod.fst) tgt tag layout hmem with
                        ⟨sid, sd, htgt, htag, hlu, hlay, hms_in⟩ | ⟨htgt, htag, hmr_in⟩
                      · subst htgt htag hlay
                        cases v with
                        | vStruct sid' vs =>
                            simp [evalCheckedPat, valTag] at heval
                            rcases heval with ⟨hseq, _, heval⟩
                            subst hseq
                            rcases hmemv with ⟨mv, hmv_in, hmv_ty⟩
                            have htagv : memberTag mv = .tagStruct sid' := by
                              rw [← valTag_eq_memberTag env _ mv hmv_ty]; rfl
                            have hmeq : mv = .mStruct sid' :=
                              hdisj mv (.mStruct sid') hmv_in hms_in htagv
                            subst hmeq
                            simp [valHasMemberTy, hlu] at hmv_ty
                            exact checkNamedFields_eval_preservation env (fun _ => .noMatchingRecordMember)
                              sd.fields fields res.1 res.2 vs venv hnf hmv_ty heval
                        | _ => simp [evalCheckedPat, valTag] at heval
                      · subst htgt htag
                        cases v with
                        | vRecord fids vs =>
                            simp [evalCheckedPat, valTag] at heval
                            rcases heval with ⟨hlenf, hfids, heval⟩
                            rcases hmemv with ⟨mv, hmv_in, hmv_ty⟩
                            have htagv : memberTag mv = .tagRecord layout.length := by
                              rw [← valTag_eq_memberTag env _ mv hmv_ty]; simp [valTag, hlenf]
                            have hmeq : mv = .mRecord layout :=
                              hdisj mv (.mRecord layout) hmv_in hmr_in htagv
                            subst hmeq
                            simp [valHasMemberTy] at hmv_ty
                            exact checkNamedFields_eval_preservation env (fun _ => .noMatchingRecordMember)
                              layout fields res.1 res.2 vs venv hnf hmv_ty.2 heval
                        | _ => simp [evalCheckedPat, valTag] at heval
  | pOr lhs rhs ihl ihr =>
      simp [checkPat] at hchk
      cases hl : checkPat env scrut lhs with
      | error _ => simp [hl] at hchk
      | ok rl =>
          cases hr : checkPat env scrut rhs with
          | error _ => simp [hl, hr] at hchk
          | ok rr =>
              simp [hl, hr] at hchk
              split at hchk
              · rename_i hbeq
                simp at hbeq hchk
                rcases hchk with ⟨rfl, rfl⟩
                simp [evalCheckedPat] at heval
                cases hel : evalCheckedPat rl.1 v with
                | some e =>
                    simp [hel] at heval
                    subst heval
                    exact ihl rl.1 rl.2 e hl hel
                | none =>
                    simp [hel] at heval
                    rw [hbeq]
                    exact ihr rr.1 rr.2 venv hr heval
              · simp at hchk

/-! ## 12. Exhaustiveness Soundness, Progress / Totality, and End-to-End Safety -/

/-- Structural invariant relating every compound slot list in `cp` to the layout of its target member. -/
def checkedPatSlotsValid (env : ModEnv) (scrut : ScrutTy) : CheckedPat → Prop
  | .cpWild => True
  | .cpVar _ _ => True
  | .cpPrim _ _ _ => True
  | .cpAtom _ aid isNamed slots =>
      match findAtomMember scrut aid with
      | some (.ordered tys) => isNamed = false ∧ slotsInBounds tys slots
      | some (.named fts) => isNamed = true ∧ slotsInBounds (fts.map Prod.snd) slots
      | some .none => isNamed = false ∧ slots = []
      | none => False
  | .cpTuple _ ar slots =>
      match findTupleMember scrut ar with
      | some tys => slotsInBounds tys slots
      | none => False
  | .cpStruct _ sid slots =>
      match lookupStructById env sid with
      | some sd => slotsInBounds (sd.fields.map Prod.snd) slots
      | none => False
  | .cpRecord _ tgt slots =>
      match tgt with
      | .rtStruct sid =>
          match lookupStructById env sid with
          | some sd => slotsInBounds (sd.fields.map Prod.snd) slots
          | none => False
      | .rtRecord fts => slotsInBounds (fts.map Prod.snd) slots
  | .cpOr l r => checkedPatSlotsValid env scrut l ∧ checkedPatSlotsValid env scrut r

/-- Theorem 19: Every `CheckedPat` produced by `checkPat` has strictly in-bounds verified slots. -/
theorem checkPat_slots_valid (env : ModEnv) (scrut : ScrutTy) (p : Pat)
    (cp : CheckedPat) (benv : BindEnv)
    (henv : envStructIdUnique env)
    (hchk : checkPat env scrut p = .ok (cp, benv)) :
    checkedPatSlotsValid env scrut cp := by
  induction p generalizing cp benv with
  | pWild =>
      simp [checkPat] at hchk; rcases hchk with ⟨rfl, _⟩; trivial
  | pVar x =>
      simp [checkPat] at hchk; rcases hchk with ⟨rfl, _⟩; trivial
  | pPrim pv =>
      simp [checkPat] at hchk; split at hchk
      · simp at hchk; rcases hchk with ⟨rfl, _⟩; trivial
      · simp at hchk
  | pAtom aid ordered named =>
      simp [checkPat] at hchk
      cases hfa : findAtomMember scrut aid with
      | none => simp [hfa] at hchk
      | some pty =>
          cases pty with
          | none =>
              simp [hfa] at hchk
              split at hchk
              · simp at hchk; rcases hchk with ⟨rfl, _⟩
                simp [checkedPatSlotsValid, hfa]
              · simp at hchk
          | ordered tys =>
              simp [hfa] at hchk
              split at hchk
              · simp at hchk
              · cases hco : checkOrderedSubPats 0 ordered tys with
                | error _ => simp [hco] at hchk
                | ok res =>
                    simp [hco] at hchk
                    rcases hchk with ⟨rfl, _⟩
                    simp [checkedPatSlotsValid, hfa]
                    exact checkOrderedSubPats_in_bounds 0 ordered tys tys res.1 res.2 hco
                      (fun k t ht => by simpa using ht)
          | named fts =>
              simp [hfa] at hchk
              split at hchk
              · cases hdup : findDupField named with
                | some _ => simp [hdup] at hchk
                | none =>
                    cases hnf : checkNamedFields (.unknownAtomField aid) fts named with
                    | error _ => simp [hdup, hnf] at hchk
                    | ok res =>
                        simp [hdup, hnf] at hchk
                        rcases hchk with ⟨rfl, _⟩
                        simp [checkedPatSlotsValid, hfa]
                        exact checkNamedFields_in_bounds (.unknownAtomField aid) fts named res.1 res.2 hnf
              · simp at hchk
  | pTuple elems =>
      simp [checkPat] at hchk
      cases hft : findTupleMember scrut elems.length with
      | none => simp [hft] at hchk
      | some tys =>
          simp [hft] at hchk
          cases hco : checkOrderedSubPats 0 elems tys with
          | error _ => simp [hco] at hchk
          | ok res =>
              simp [hco] at hchk
              rcases hchk with ⟨rfl, _⟩
              simp [checkedPatSlotsValid, hft]
              exact checkOrderedSubPats_in_bounds 0 elems tys tys res.1 res.2 hco
                (fun k t ht => by simpa using ht)
  | pCtor path fields =>
      simp [checkPat] at hchk
      cases hrs : resolveQualStruct env path with
      | none => simp [hrs] at hchk
      | some sd =>
          simp [hrs] at hchk
          split at hchk
          · simp at hchk
          · cases hdup : findDupField fields with
            | some _ => simp [hdup] at hchk
            | none =>
                cases hnf : checkNamedFields (.unknownStructField sd.sid) sd.fields fields with
                | error _ => simp [hdup, hnf] at hchk
                | ok res =>
                    simp [hdup, hnf] at hchk
                    rcases hchk with ⟨rfl, _⟩
                    simp [checkedPatSlotsValid]
                    cases hlu : lookupStructById env sd.sid with
                    | none =>
                        exfalso
                        have hmem := (resolveQualStruct_sound env path sd hrs).1
                        have hnone := List.find?_eq_none.mp hlu sd hmem
                        simp at hnone
                    | some sd' =>
                        have hsd1 := (resolveQualStruct_sound env path sd hrs).1
                        have hsd2 := lookupStructById_sound env sd.sid sd' hlu
                        have hsdeq : sd' = sd := henv sd' sd hsd2.1 hsd1 hsd2.2
                        subst hsdeq
                        exact checkNamedFields_in_bounds (.unknownStructField sd'.sid) sd'.fields fields res.1 res.2 hnf
  | pRecord fields =>
      simp [checkPat] at hchk
      cases hdup : findDupField fields with
      | some _ => simp [hdup] at hchk
      | none =>
          simp [hdup] at hchk
          cases hmrm : matchingRecordMembers env scrut (fields.map Prod.fst) with
          | nil => simp [hmrm] at hchk
          | cons hd tl =>
              cases tl with
              | cons _ _ => simp [hmrm] at hchk
              | nil =>
                  rcases hd with ⟨tgt, tag, layout⟩
                  simp [hmrm] at hchk
                  cases hnf : checkNamedFields (fun _ => .noMatchingRecordMember) layout fields with
                  | error _ => simp [hnf] at hchk
                  | ok res =>
                      simp [hnf] at hchk
                      rcases hchk with ⟨rfl, _⟩
                      have hmem : (tgt, tag, layout) ∈ matchingRecordMembers env scrut (fields.map Prod.fst) := by
                        rw [hmrm]; exact List.Mem.head _
                      rcases matchingRecordMembers_mem env scrut (fields.map Prod.fst) tgt tag layout hmem with
                        ⟨sid, sd, htgt, _, hlu, hlay, _⟩ | ⟨htgt, _, _⟩
                      · subst htgt hlay
                        simp [checkedPatSlotsValid, hlu]
                        exact checkNamedFields_in_bounds (fun _ => .noMatchingRecordMember) sd.fields fields res.1 res.2 hnf
                      · subst htgt
                        simp [checkedPatSlotsValid]
                        exact checkNamedFields_in_bounds (fun _ => .noMatchingRecordMember) layout fields res.1 res.2 hnf
  | pOr lhs rhs ihl ihr =>
      simp [checkPat] at hchk
      cases hl : checkPat env scrut lhs with
      | error _ => simp [hl] at hchk
      | ok rl =>
          cases hr : checkPat env scrut rhs with
          | error _ => simp [hl, hr] at hchk
          | ok rr =>
              simp [hl, hr] at hchk
              split at hchk
              · simp at hchk
                rcases hchk with ⟨rfl, _⟩
                exact ⟨ihl rl.1 rl.2 hl, ihr rr.1 rr.2 hr⟩
              · simp at hchk

/-- Theorem 20: An irrefutable `CheckedSubPat` matches every `PrimVal`. -/
theorem irrefutableSubPat_matches (csp : CheckedSubPat) (pv : PrimVal)
    (hirref : checkedSubPatIrref csp = true) :
    ∃ e, evalCheckedSubPat csp pv = some e := by
  cases csp with
  | cspWild => exact ⟨[], rfl⟩
  | cspVar x _ => exact ⟨[(x, .bvPrim pv)], rfl⟩
  | cspLit _ _ => simp [checkedSubPatIrref] at hirref

/-- Theorem 21: Irrefutable in-bounds slots always match any well-typed slot vector. -/
theorem irrefutableSlots_matches (vs : List PrimVal) (ts : List PrimTy)
    (slots : List (SlotIdx × CheckedSubPat))
    (hvs : primListHasTys vs ts = true)
    (hbnd : slotsInBounds ts slots)
    (hirref : checkedSlotsIrref slots = true) :
    ∃ e, evalCheckedSlots vs slots = some e := by
  induction slots with
  | nil => exact ⟨[], rfl⟩
  | cons hd tl ih =>
      rcases hd with ⟨idx, csp⟩
      simp [checkedSlotsIrref] at hirref
      rcases hirref with ⟨hi1, hi2⟩
      obtain ⟨t, ht⟩ := hbnd (idx, csp) (List.Mem.head _)
      obtain ⟨pv, hpv, _⟩ := nth_some_of_primListHasTys vs ts idx t hvs ht
      obtain ⟨e1, he1⟩ := irrefutableSubPat_matches csp pv hi1
      have hi2' : checkedSlotsIrref tl = true := by
        unfold checkedSlotsIrref; exact List.all_eq_true.mpr (fun x hx => hi2 x.1 x.2 hx)
      obtain ⟨e2, he2⟩ := ih (fun p hp => hbnd p (List.Mem.tail _ hp)) hi2'
      exact ⟨e1 ++ e2, by simp [evalCheckedSlots, hpv, he1, he2]⟩

/-- Theorem 22: If `coversBoolLit b cp = true`, then `cp` matches `.vPrim (.vBool b)`. -/
theorem coversBoolLit_matches (b : Bool) (cp : CheckedPat)
    (h : coversBoolLit b cp = true) :
    ∃ e, evalCheckedPat cp (.vPrim (.vBool b)) = some e := by
  induction cp with
  | cpWild => exact ⟨[], rfl⟩
  | cpVar x _ => exact ⟨[(x, .bvScrut (.vPrim (.vBool b)))], rfl⟩
  | cpPrim tag pv ty =>
      cases pv <;> cases ty <;> simp [coversBoolLit] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp [evalCheckedPat, valTag]⟩
  | cpOr l r ihl ihr =>
      simp [coversBoolLit] at h
      cases h with
      | inl hl =>
          obtain ⟨e, he⟩ := ihl hl
          exact ⟨e, by simp [evalCheckedPat, he]⟩
      | inr hr =>
          cases hel : evalCheckedPat l (.vPrim (.vBool b)) with
          | some e => exact ⟨e, by simp [evalCheckedPat, hel]⟩
          | none =>
              obtain ⟨e, he⟩ := ihr hr
              exact ⟨e, by simp [evalCheckedPat, hel, he]⟩
  | _ => simp [coversBoolLit] at h

/-- Theorem 23: If `coversMemberSingle m cp = true` and `v` has member type `m` in a tag-disjoint
    scrutinee, then `evalCheckedPat cp v` succeeds. -/
theorem coversMemberSingle_matches (env : ModEnv) (scrut : ScrutTy) (m : MemberTy)
    (cp : CheckedPat) (v : Val)
    (hdisj : scrutTagDisjoint scrut)
    (hm : m ∈ scrut)
    (hvalid : checkedPatSlotsValid env scrut cp)
    (hcov : coversMemberSingle m cp = true)
    (hval : valHasMemberTy env v m = true) :
    ∃ e, evalCheckedPat cp v = some e := by
  induction cp with
  | cpWild => exact ⟨[], rfl⟩
  | cpVar x _ => exact ⟨[(x, .bvScrut v)], rfl⟩
  | cpPrim _ _ _ => simp [coversMemberSingle] at hcov
  | cpOr l r ihl ihr =>
      simp [coversMemberSingle] at hcov
      rcases hvalid with ⟨hvl, hvr⟩
      cases hcov with
      | inl hl =>
          obtain ⟨e, he⟩ := ihl hvl hl
          exact ⟨e, by simp [evalCheckedPat, he]⟩
      | inr hr =>
          cases hel : evalCheckedPat l v with
          | some e => exact ⟨e, by simp [evalCheckedPat, hel]⟩
          | none =>
              obtain ⟨e, he⟩ := ihr hvr hr
              exact ⟨e, by simp [evalCheckedPat, hel, he]⟩
  | cpAtom tag aid isNamed slots =>
      cases m <;> simp [coversMemberSingle] at hcov
      rename_i aid' payload
      rcases hcov with ⟨⟨htag, haid⟩, hpay⟩
      subst htag haid
      cases v <;> simp [valHasMemberTy] at hval
      rename_i aidv pv
      rcases hval with ⟨haidv, hpv⟩
      subst haidv
      simp [checkedPatSlotsValid] at hvalid
      cases hfa : findAtomMember scrut aidv with
      | none => simp [hfa] at hvalid
      | some pt0 =>
          have hm0 : .mAtom aidv pt0 ∈ scrut := findAtomMember_sound scrut aidv pt0 hfa
          have hmeq : MemberTy.mAtom aidv pt0 = MemberTy.mAtom aidv payload :=
            hdisj _ _ hm0 hm rfl
          cases hmeq
          cases payload with
          | none =>
              cases pv <;> simp [atomPayloadHasTy] at hpv
              simp [hfa] at hvalid
              rcases hvalid with ⟨rfl, rfl⟩
              exact ⟨[], by simp [evalCheckedPat, valTag]⟩
          | ordered tys =>
              cases pv <;> simp [atomPayloadHasTy] at hpv
              rename_i vs
              simp [hfa] at hvalid
              rcases hvalid with ⟨rfl, hbnd⟩
              simp at hpay
              obtain ⟨e, he⟩ := irrefutableSlots_matches vs tys slots hpv hbnd hpay
              exact ⟨e, by simp [evalCheckedPat, valTag, he]⟩
          | named fts =>
              cases pv <;> simp [atomPayloadHasTy] at hpv
              rename_i vs
              simp [hfa] at hvalid
              rcases hvalid with ⟨rfl, hbnd⟩
              simp at hpay
              obtain ⟨e, he⟩ := irrefutableSlots_matches vs (fts.map Prod.snd) slots hpv hbnd hpay
              exact ⟨e, by simp [evalCheckedPat, valTag, he]⟩
  | cpTuple tag ar slots =>
      cases m <;> simp [coversMemberSingle] at hcov
      rename_i ts
      rcases hcov with ⟨⟨htag, har⟩, hirref⟩
      subst htag har
      cases v <;> simp [valHasMemberTy] at hval
      rename_i vs
      simp [checkedPatSlotsValid] at hvalid
      cases hft : findTupleMember scrut ts.length with
      | none => simp [hft] at hvalid
      | some ts0 =>
          obtain ⟨hm0, hlen0⟩ := findTupleMember_sound scrut ts.length ts0 hft
          have hmeq : MemberTy.mTuple ts0 = MemberTy.mTuple ts :=
            hdisj _ _ hm0 hm (by simp [memberTag, hlen0])
          cases hmeq
          simp [hft] at hvalid
          obtain ⟨e, he⟩ := irrefutableSlots_matches vs ts slots hval hvalid hirref
          have hlen := primListHasTys_length vs ts hval
          exact ⟨e, by simp [evalCheckedPat, valTag, hlen, he]⟩
  | cpStruct tag sid slots =>
      cases m <;> simp [coversMemberSingle] at hcov
      rename_i sid'
      rcases hcov with ⟨⟨htag, hsid⟩, hirref⟩
      subst htag hsid
      cases v <;> simp [valHasMemberTy] at hval
      rename_i sidv vs
      cases hlu : lookupStructById env sidv with
      | none => simp [hlu] at hval
      | some sd =>
          simp [hlu] at hval
          rcases hval with ⟨hseq, hvs⟩
          subst hseq
          simp [checkedPatSlotsValid, hlu] at hvalid
          obtain ⟨e, he⟩ := irrefutableSlots_matches vs (sd.fields.map Prod.snd) slots hvs hvalid hirref
          exact ⟨e, by simp [evalCheckedPat, valTag, he]⟩
  | cpRecord tag tgt slots =>
      cases m <;> cases tgt <;> simp [coversMemberSingle] at hcov
      · rename_i sid' sid
        rcases hcov with ⟨⟨htag, hsid⟩, hirref⟩
        subst htag hsid
        cases v <;> simp [valHasMemberTy] at hval
        rename_i sidv vs
        cases hlu : lookupStructById env sidv with
        | none => simp [hlu] at hval
        | some sd =>
            simp [hlu] at hval
            rcases hval with ⟨hseq, hvs⟩
            subst hseq
            simp [checkedPatSlotsValid, hlu] at hvalid
            obtain ⟨e, he⟩ := irrefutableSlots_matches vs (sd.fields.map Prod.snd) slots hvs hvalid hirref
            exact ⟨e, by simp [evalCheckedPat, valTag, he]⟩
      · rename_i fts' fts
        rcases hcov with ⟨⟨htag, hfts⟩, hirref⟩
        subst htag hfts
        cases v <;> simp [valHasMemberTy] at hval
        rename_i fids vs
        rcases hval with ⟨hfids, hvs⟩
        simp [checkedPatSlotsValid] at hvalid
        obtain ⟨e, he⟩ := irrefutableSlots_matches vs (fts.map Prod.snd) slots hvs hvalid hirref
        exact ⟨e, by simp [evalCheckedPat, valTag, hfids, he]⟩

/-- Helper: If some arm in `cps` matches `v`, then `evalMatchAux` returns `some`. -/
theorem evalMatchAux_some_of_mem (idx : Nat) (v : Val) (cps : List CheckedPat)
    (cp : CheckedPat) (e : ValEnv)
    (hmem : cp ∈ cps) (he : evalCheckedPat cp v = some e) :
    ∃ k venv, evalMatchAux idx v cps = some (k, venv) := by
  induction cps generalizing idx with
  | nil => cases hmem
  | cons hd tl ih =>
      simp [evalMatchAux]
      cases hhd : evalCheckedPat hd v with
      | some venv => exact ⟨idx, venv, rfl⟩
      | none =>
          cases hmem with
          | head => rw [he] at hhd; cases hhd
          | tail _ htl => exact ih (idx + 1) htl

/-- Helper: `checkArms` implies every `(cp, benv)` in the output came from `checkPat`. -/
theorem checkArms_mem_checkPat (env : ModEnv) (scrut : ScrutTy) (arms : List Pat)
    (checked : List (CheckedPat × BindEnv))
    (h : checkArms env scrut arms = .ok checked) :
    ∀ pair ∈ checked, ∃ p ∈ arms, checkPat env scrut p = .ok pair := by
  induction arms generalizing checked with
  | nil =>
      simp [checkArms] at h
      subst h
      intro _ hp; cases hp
  | cons p ps ih =>
      simp [checkArms] at h
      cases hp : checkPat env scrut p with
      | error _ => simp [hp] at h
      | ok a =>
          cases hps : checkArms env scrut ps with
          | error _ => simp [hp, hps] at h
          | ok rest =>
              simp [hp, hps] at h
              subst h
              intro pair hpair
              cases hpair with
              | head => exact ⟨p, List.Mem.head _, hp⟩
              | tail _ htl =>
                  obtain ⟨q, hq_in, hq_ok⟩ := ih rest hps pair htl
                  exact ⟨q, List.Mem.tail _ hq_in, hq_ok⟩

/-- Helper: `evalMatchAux` returning `(k, venv)` corresponds to the `(k - base)`-th arm matching `v`. -/
theorem evalMatchAux_sound (base : Nat) (v : Val) (cps : List CheckedPat)
    (k : Nat) (venv : ValEnv)
    (h : evalMatchAux base v cps = some (k, venv)) :
    base ≤ k ∧ ∃ cp, nth? cps (k - base) = some cp ∧ evalCheckedPat cp v = some venv := by
  induction cps generalizing base with
  | nil => simp [evalMatchAux] at h
  | cons hd tl ih =>
      simp [evalMatchAux] at h
      cases hhd : evalCheckedPat hd v with
      | some e =>
          simp [hhd] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨Nat.le_refl _, hd, by simp [nth?], hhd⟩
      | none =>
          simp [hhd] at h
          obtain ⟨hle, cp, hnth, hcp⟩ := ih (base + 1) h
          have hpos : k - base = (k - (base + 1)) + 1 := by omega
          exact ⟨by omega, cp, by rw [hpos]; simpa [nth?] using hnth, hcp⟩

/-- Theorem 24 (Main Exhaustiveness / Progress Theorem): If `checkMatchExhaustive` accepts
    a match over a well-formed environment and tag-disjoint union `scrut`, then `evalMatch`
    NEVER gets stuck on any well-typed runtime value `v` of type `scrut`. -/
theorem checkMatchExhaustive_total (env : ModEnv) (scrut : ScrutTy) (arms : List Pat)
    (checked : List (CheckedPat × BindEnv)) (v : Val)
    (henv : envStructIdUnique env)
    (hdisj : scrutTagDisjoint scrut)
    (hchk : checkMatchExhaustive env scrut arms = .ok checked)
    (hval : valHasScrutTy env v scrut = true) :
    ∃ idx venv, evalMatch (checked.map Prod.fst) v = some (idx, venv) := by
  unfold checkMatchExhaustive at hchk
  cases ha : checkArms env scrut arms with
  | error _ => simp [ha] at hchk
  | ok res =>
      simp [ha] at hchk
      split at hchk
      · rename_i hcovAll
        simp at hchk
        subst hchk
        unfold valHasScrutTy at hval
        rw [List.any_eq_true] at hval
        rcases hval with ⟨m, hm_in, hm_ty⟩
        have hcovm := hcovAll m hm_in
        unfold memberCoveredByArms at hcovm
        cases m with
        | mPrim pt =>
            cases pt with
            | tBool =>
                simp at hcovm
                cases v <;> simp [valHasMemberTy] at hm_ty
                rename_i pv
                cases pv <;> simp [primValHasTy] at hm_ty
                rename_i b
                cases b with
                | true =>
                    rcases hcovm with ⟨ht, _⟩
                    rcases ht with ⟨cp, ⟨b, hpair_in⟩, hcp_cov⟩
                    obtain ⟨e, he⟩ := coversBoolLit_matches true cp hcp_cov
                    exact evalMatchAux_some_of_mem 0 _ _ cp e (List.mem_map_of_mem (f := Prod.fst) hpair_in) he
                | false =>
                    rcases hcovm with ⟨_, hf⟩
                    rcases hf with ⟨cp, ⟨b, hpair_in⟩, hcp_cov⟩
                    obtain ⟨e, he⟩ := coversBoolLit_matches false cp hcp_cov
                    exact evalMatchAux_some_of_mem 0 _ _ cp e (List.mem_map_of_mem (f := Prod.fst) hpair_in) he
            | tInt =>
                rw [List.any_eq_true] at hcovm
                rcases hcovm with ⟨cp, hcp_in, hcp_cov⟩
                rw [List.mem_map] at hcp_in
                rcases hcp_in with ⟨pair, hpair_in, rfl⟩
                obtain ⟨p, _, hp_ok⟩ := checkArms_mem_checkPat env scrut arms res ha pair hpair_in
                have hvalid := checkPat_slots_valid env scrut p pair.1 pair.2 henv hp_ok
                obtain ⟨e, he⟩ := coversMemberSingle_matches env scrut (.mPrim .tInt) pair.1 v
                  hdisj hm_in hvalid hcp_cov hm_ty
                exact evalMatchAux_some_of_mem 0 v _ pair.1 e (List.mem_map_of_mem hpair_in) he
            | tStr =>
                rw [List.any_eq_true] at hcovm
                rcases hcovm with ⟨cp, hcp_in, hcp_cov⟩
                rw [List.mem_map] at hcp_in
                rcases hcp_in with ⟨pair, hpair_in, rfl⟩
                obtain ⟨p, _, hp_ok⟩ := checkArms_mem_checkPat env scrut arms res ha pair hpair_in
                have hvalid := checkPat_slots_valid env scrut p pair.1 pair.2 henv hp_ok
                obtain ⟨e, he⟩ := coversMemberSingle_matches env scrut (.mPrim .tStr) pair.1 v
                  hdisj hm_in hvalid hcp_cov hm_ty
                exact evalMatchAux_some_of_mem 0 v _ pair.1 e (List.mem_map_of_mem hpair_in) he
        | mAtom aid payload =>
            rw [List.any_eq_true] at hcovm
            rcases hcovm with ⟨cp, hcp_in, hcp_cov⟩
            rw [List.mem_map] at hcp_in
            rcases hcp_in with ⟨pair, hpair_in, rfl⟩
            obtain ⟨p, _, hp_ok⟩ := checkArms_mem_checkPat env scrut arms res ha pair hpair_in
            have hvalid := checkPat_slots_valid env scrut p pair.1 pair.2 henv hp_ok
            obtain ⟨e, he⟩ := coversMemberSingle_matches env scrut (.mAtom aid payload) pair.1 v
              hdisj hm_in hvalid hcp_cov hm_ty
            exact evalMatchAux_some_of_mem 0 v _ pair.1 e (List.mem_map_of_mem hpair_in) he
        | mTuple ts =>
            rw [List.any_eq_true] at hcovm
            rcases hcovm with ⟨cp, hcp_in, hcp_cov⟩
            rw [List.mem_map] at hcp_in
            rcases hcp_in with ⟨pair, hpair_in, rfl⟩
            obtain ⟨p, _, hp_ok⟩ := checkArms_mem_checkPat env scrut arms res ha pair hpair_in
            have hvalid := checkPat_slots_valid env scrut p pair.1 pair.2 henv hp_ok
            obtain ⟨e, he⟩ := coversMemberSingle_matches env scrut (.mTuple ts) pair.1 v
              hdisj hm_in hvalid hcp_cov hm_ty
            exact evalMatchAux_some_of_mem 0 v _ pair.1 e (List.mem_map_of_mem hpair_in) he
        | mStruct sid =>
            rw [List.any_eq_true] at hcovm
            rcases hcovm with ⟨cp, hcp_in, hcp_cov⟩
            rw [List.mem_map] at hcp_in
            rcases hcp_in with ⟨pair, hpair_in, rfl⟩
            obtain ⟨p, _, hp_ok⟩ := checkArms_mem_checkPat env scrut arms res ha pair hpair_in
            have hvalid := checkPat_slots_valid env scrut p pair.1 pair.2 henv hp_ok
            obtain ⟨e, he⟩ := coversMemberSingle_matches env scrut (.mStruct sid) pair.1 v
              hdisj hm_in hvalid hcp_cov hm_ty
            exact evalMatchAux_some_of_mem 0 v _ pair.1 e (List.mem_map_of_mem hpair_in) he
        | mRecord fts =>
            rw [List.any_eq_true] at hcovm
            rcases hcovm with ⟨cp, hcp_in, hcp_cov⟩
            rw [List.mem_map] at hcp_in
            rcases hcp_in with ⟨pair, hpair_in, rfl⟩
            obtain ⟨p, _, hp_ok⟩ := checkArms_mem_checkPat env scrut arms res ha pair hpair_in
            have hvalid := checkPat_slots_valid env scrut p pair.1 pair.2 henv hp_ok
            obtain ⟨e, he⟩ := coversMemberSingle_matches env scrut (.mRecord fts) pair.1 v
              hdisj hm_in hvalid hcp_cov hm_ty
            exact evalMatchAux_some_of_mem 0 v _ pair.1 e (List.mem_map_of_mem hpair_in) he
      · simp at hchk

/-- Helper: `nth?` membership. -/
theorem nth_mem (xs : List α) (i : Nat) (x : α) (h : nth? xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => simp [nth?] at h
  | cons hd tl ih =>
      cases i with
      | zero => simp [nth?] at h; subst h; exact List.Mem.head _
      | succ k => exact List.Mem.tail _ (ih k h)

/-- Theorem 25 (End-to-End Type Safety: Progress + Preservation + Zero Fallbacks):
    Every exhaustive S63/S64-checked match over a well-formed environment and tag-disjoint union:
    (1) ALWAYS matches every well-typed value `v` at some arm index `idx`,
    (2) Produces runtime bindings `venv` strictly well-typed under that arm's `BindEnv`, and
    (3) Emits strictly positive non-zero tags belonging to `scrut` (zero `tag-0` / `slot-k` fallback). -/
theorem checkMatchExhaustive_sound_and_total (env : ModEnv) (scrut : ScrutTy) (arms : List Pat)
    (checked : List (CheckedPat × BindEnv)) (v : Val)
    (henv : envStructIdUnique env)
    (hdisj : scrutTagDisjoint scrut)
    (hchk : checkMatchExhaustive env scrut arms = .ok checked)
    (hval : valHasScrutTy env v scrut = true) :
    ∃ idx venv cp benv,
      evalMatch (checked.map Prod.fst) v = some (idx, venv) ∧
      nth? checked idx = some (cp, benv) ∧
      valEnvTyped env venv benv = true ∧
      checkedPatNoTagZero cp ∧
      checkedPatTagsInScrut scrut cp := by
  obtain ⟨idx, venv, heval⟩ := checkMatchExhaustive_total env scrut arms checked v henv hdisj hchk hval
  unfold evalMatch at heval
  obtain ⟨_, cp, hnthMap, hcpEval⟩ := evalMatchAux_sound 0 v (checked.map Prod.fst) idx venv heval
  simp at hnthMap
  rw [nth_map] at hnthMap
  cases hnth : nth? checked idx with
  | none => simp [hnth] at hnthMap
  | some pair =>
      rcases pair with ⟨cp', benv⟩
      simp [hnth] at hnthMap
      subst hnthMap
      unfold checkMatchExhaustive at hchk
      cases ha : checkArms env scrut arms with
      | error _ => simp [ha] at hchk
      | ok res =>
          simp [ha] at hchk
          split at hchk
          · simp at hchk
            subst hchk
            have hpairIn : (cp', benv) ∈ res := nth_mem res idx (cp', benv) hnth
            obtain ⟨p, _, hp_ok⟩ := checkArms_mem_checkPat env scrut arms res ha (cp', benv) hpairIn
            have hpres := checkPat_eval_preservation env scrut p cp' benv v venv henv hdisj hp_ok hval hcpEval
            have hnz := checkedPat_no_tag_zero cp'
            have htags := checkPat_tags_in_scrut env scrut p cp' benv hp_ok
            exact ⟨idx, venv, cp', benv, heval, hnth, hpres, hnz, htags⟩
          · simp at hchk

/-! ## 13. Concrete Executable Counterexamples & Positive Witnesses (via `decide`) -/

/-- Sample Module Environment with TWO structs sharing the same bare name (`SymId = 10` = `Point`)
    in DIFFERENT modules (`ModA = [1]` vs `ModB = [2]`), directly modeling S63/S64 path aliasing. -/
def exPathModA : QualPath := { mods := [1], name := 10 }
def exPathModB : QualPath := { mods := [2], name := 10 }

def exStructModA : StructDecl :=
  { sid := 100, qualPath := exPathModA, fields := [(1, .tInt), (2, .tBool)] }

def exStructModB : StructDecl :=
  { sid := 200, qualPath := exPathModB, fields := [(1, .tStr), (3, .tInt)] }

def exEnv : ModEnv := { structs := [exStructModA, exStructModB] }

/-- Pre-S63/S64 BUGGY `slot-k` fallback model (`fidx = if slot >= 0 then slot else k`):
    When `fid` is missing from `layout`, silently falls back to positional index `k`! -/
def buggySlotKFallback (layout : List (FieldId × PrimTy)) (fid : FieldId) (k : Nat) : SlotIdx :=
  match lookupFieldSlot layout fid with
  | some (idx, _) => idx
  | none => k

/-- Pre-S63/S64 BUGGY `tag-0` fallback model: assigns `0` to any non-atom member! -/
def buggyTagZeroCode : MemberTy → Nat
  | .mAtom aid _ => 4 + 4 * aid
  | _ => 0

/-- Pre-S63/S64 BUGGY bare-last-segment struct lookup (`pc.path.last`, ignoring `mods`)! -/
def buggyBareNameResolve (env : ModEnv) (path : QualPath) : Option StructDecl :=
  env.structs.find? (fun sd => sd.qualPath.name == path.name)

/-- Counterexample 1 (`decide`): Pre-S63/S64 `slot-k` fallback silently reads slot `0` (`vInt 42`)
    for an UNDECLARED field `fid = 99` on named atom `#ok(x: Int, flag: Bool)`, causing
    silent wrong-field / wrong-type binding! -/
theorem refutation_buggy_slot_k_fallback_wrong_slot :
    let layout : List (FieldId × PrimTy) := [(1, .tInt), (2, .tBool)]
    let vs : List PrimVal := [.vInt 42, .vBool true]
    buggySlotKFallback layout 99 0 = 0 ∧ nth? vs (buggySlotKFallback layout 99 0) = some (.vInt 42) := by
  decide

/-- Theorem 26 (`decide`): S63/S64 rejects the exact same unknown named atom field (`fid = 99`)
    with `.error (.unknownAtomField 7 99)` — ZERO `slot-k` fallback! -/
theorem s63_s64_rejects_unknown_atom_field :
    let scrut : ScrutTy := [.mAtom 7 (.named [(1, .tInt), (2, .tBool)])]
    checkPat exEnv scrut (.pAtom 7 [] [(99, .spVar 1)]) = .error (.unknownAtomField 7 99) := by
  decide

/-- Theorem 27 (`decide`): S63/S64 rejects an unknown record field (`fid = 99`) with
    `.error .noMatchingRecordMember` — ZERO `slot-k` fallback! -/
theorem s63_s64_rejects_unknown_record_field :
    let scrut : ScrutTy := [.mRecord [(1, .tInt), (2, .tBool)]]
    checkPat exEnv scrut (.pRecord [(99, .spVar 1)]) = .error .noMatchingRecordMember := by
  decide

/-- Theorem 28 (`decide`): S63/S64 rejects an unknown struct field (`fid = 99`) on `ModA.Point`
    with `.error (.unknownStructField 100 99)` — ZERO `slot-k` fallback! -/
theorem s63_s64_rejects_unknown_struct_field :
    let scrut : ScrutTy := [.mStruct 100]
    checkPat exEnv scrut (.pCtor exPathModA [(99, .spVar 1)]) = .error (.unknownStructField 100 99) := by
  decide

/-- Counterexample 2 (`decide`): Pre-S63/S64 `tag-0` fallback collides `ModA.Point` and `(Int, Bool)`
    onto the SAME tag `0`, causing runtime type confusion in a multi-non-atom union! -/
theorem refutation_buggy_tag_zero_collides_multi_non_atom :
    let mStructA : MemberTy := .mStruct 100
    let mTup2 : MemberTy := .mTuple [.tInt, .tBool]
    buggyTagZeroCode mStructA = 0 ∧
    buggyTagZeroCode mTup2 = 0 ∧
    buggyTagZeroCode mStructA = buggyTagZeroCode mTup2 := by
  decide

/-- Theorem 29 (`decide`): S63/S64 assigns strictly positive, distinct tag codes to `ModA.Point`,
    `(Int, Bool)`, and `{x: Int, flag: Bool}` — ZERO `tag-0` collision! -/
theorem s63_s64_distinct_nonzero_tags :
    let tStruct := tagCode (memberTag (.mStruct 100))
    let tTuple := tagCode (memberTag (.mTuple [.tInt, .tBool]))
    let tRec := tagCode (memberTag (.mRecord [(1, .tInt), (2, .tBool)]))
    tStruct > 0 ∧ tTuple > 0 ∧ tRec > 0 ∧
    tStruct ≠ tTuple ∧ tStruct ≠ tRec ∧ tTuple ≠ tRec := by
  decide

/-- Counterexample 3 (`decide`): Pre-S63/S64 bare-last-segment lookup conflates `ModB.Point`
    with `ModA.Point` (returning `sid = 100` instead of `sid = 200`)! -/
theorem refutation_buggy_bare_path_conflates_modules :
    buggyBareNameResolve exEnv exPathModB = some exStructModA := by
  decide

/-- Theorem 30 (`decide`): S63/S64 module-qualified resolution strictly distinguishes `ModA.Point`
    from `ModB.Point` and rejects `ModB.Point` when the scrutinee union only contains `ModA.Point`! -/
theorem s63_s64_distinguishes_module_qualified_paths :
    resolveQualStruct exEnv exPathModA = some exStructModA ∧
    resolveQualStruct exEnv exPathModB = some exStructModB ∧
    checkPat exEnv [.mStruct 100] (.pCtor exPathModB [(1, .spVar 1)]) =
      .error (.structNotInScrutinee 200) := by
  decide

/-- Theorem 31 (`decide`): S63/S64 rejects tuple arity mismatch (`3`-tuple pattern on `2`-tuple scrutinee). -/
theorem s63_s64_rejects_tuple_arity_mismatch :
    let scrut : ScrutTy := [.mTuple [.tInt, .tBool]]
    checkPat exEnv scrut (.pTuple [.spVar 1, .spVar 2, .spVar 3]) =
      .error (.tupleArityMismatch 3) := by
  decide

/-- Theorem 32 (`decide`): S63/S64 rejects duplicate fields in struct/record/atom patterns. -/
theorem s63_s64_rejects_duplicate_fields :
    let scrut : ScrutTy := [.mStruct 100]
    checkPat exEnv scrut (.pCtor exPathModA [(1, .spVar 1), (1, .spVar 2)]) =
      .error (.duplicateField 1) := by
  decide

/-- Theorem 33 (`decide`): S63/S64 rejects non-exhaustive matches missing an atom or `false` branch. -/
theorem s63_s64_rejects_non_exhaustive_match :
    let scrut : ScrutTy := [.mPrim .tBool, .mAtom 9 .none, .mStruct 100]
    let arms : List Pat := [
      .pPrim (.vBool true),
      .pCtor exPathModA [(1, .spVar 1)]
    ]
    checkMatchExhaustive exEnv scrut arms = .error .nonExhaustive := by
  decide

/-- Theorem 34 (`decide`): Positive end-to-end witness — exhaustive match over a 5-way mixed union
    (`ModA.Point | (Int, Bool) | #ok(x: Int, flag: Bool) | #err | Bool`) typechecks cleanly
    and evaluates every variant to the exact expected typed bindings! -/
theorem s63_s64_exhaustive_mixed_union_witness :
    let scrut : ScrutTy := [
      .mStruct 100,
      .mTuple [.tInt, .tBool],
      .mAtom 1 (.named [(1, .tInt), (2, .tBool)]),
      .mAtom 2 .none,
      .mPrim .tBool
    ]
    let arms : List Pat := [
      .pCtor exPathModA [(2, .spVar 10), (1, .spVar 11)],
      .pTuple [.spVar 20, .spVar 21],
      .pAtom 1 [] [(2, .spVar 30), (1, .spVar 31)],
      .pAtom 2 [] [],
      .pOr (.pPrim (.vBool true)) (.pPrim (.vBool false))
    ]
    (match checkMatchExhaustive exEnv scrut arms with
    | .error _ => false
    | .ok checked =>
        let cps := checked.map Prod.fst
        let r0 := evalMatch cps (.vStruct 100 [.vInt 7, .vBool true])
        let r1 := evalMatch cps (.vTuple [.vInt 9, .vBool false])
        let r2 := evalMatch cps (.vAtom 1 (.pvNamed [.vInt 5, .vBool true]))
        let r3 := evalMatch cps (.vAtom 2 .pvNone)
        let r4 := evalMatch cps (.vPrim (.vBool false))
        r0 == some (0, [(10, .bvPrim (.vBool true)), (11, .bvPrim (.vInt 7))]) &&
        r1 == some (1, [(20, .bvPrim (.vInt 9)), (21, .bvPrim (.vBool false))]) &&
        r2 == some (2, [(30, .bvPrim (.vBool true)), (31, .bvPrim (.vInt 5))]) &&
        r3 == some (3, []) &&
        r4 == some (4, []) ) = true := by
  decide

end ZedVerify.Stage1S63S64PatternTypecheckSound
