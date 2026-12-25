/-
  Wave 55 — Stage 1 CLAUDE_AUDIT C50 & S41/E25:
  Strict Scalar-Only String Interpolation Typing, C35 Composite Serialization
  Routing, Parameterized Default-Function Desugaring, and Honest Interpreter
  `EvalSummary` Soundness Proof
  `verify/lean/Stage1C50S41InterpDefaultFnSound.lean`

  Formally models and proves the Stage 1 compiler and workspace-interpreter
  invariants for `CLAUDE_AUDIT` C50 and S41/E25:

  Part I (`CLAUDE_AUDIT` C50 — Strict Scalar-Only String Interpolation & C35 Routing):
  1. Models the Stage 1 type universe (`ScalarTy`, `CompTy`, `S1Ty`), failure-atom
     sets (`AtomId`), atom extraction/stripping (`extractAtoms`, `stripAtoms`),
     and deduplicating atom union (`mergeAtoms`).
  2. Formalizes strict scalar-only raw interpolation typing (`checkHole`,
     `checkInterpParts`):
     - Accepts only pure scalar types (`#str`, `#bytes`, `#int`, `#f64`,
       `#bool`, `#unit`) for raw `${expr}` holes, with exact per-scalar
       formatting dispatch (`fkStrPass`, `fkBytesPass`, `fkIntDec`,
       `fkF64Bits`, `fkBoolLit`, `fkUnitLit`).
     - Rejects composite types (`IntervalSet`, structs, tuples, arrays, maps,
       sets, and closures) in raw interpolation holes with `E_TYPE_MISMATCH`.
     - Rejects float-bit / integer bit-pattern reinterpretation (`vF64` under
       `fkIntDec` or `vInt` under `fkF64Bits`) with `E_TYPE_MISMATCH`.
     - Rejects unhandled failure atoms (`¬ atomSubset (extractAtoms ty) allowed`)
       with `E_UNHANDLED_FAILURE`, while permitting checked failure propagation
       through tagged interpolation accumulators (`evalInterpSegments`, mirroring
       `emit_interp_concat_tagged` + `merge_only_atoms`).
     - Routes `IntervalSet` and other serializable composites through typed C35
       serializers (`viaC35` -> `fkC35Serialize`), proving well-typed progress
       and exact `IntervalSet` structural injectivity while still rejecting
       non-serializable closures (`#fn`) with `E_TYPE_MISMATCH`.

  Part II (`CLAUDE_AUDIT` S41 / E25 — Default-Function Desugaring & Honest `EvalSummary`):
  3. Models default argument expressions (`DefExpr`), static/runtime integer
     range intervals (`IntRange`), function declarations (`FnDecl`), and struct
     declarations with field defaults (`StructDecl`).
  4. Formalizes desugaring (`desugarProgram`) of:
     - Parameterized function default expressions into regular prefix-parameterized
       default functions `__def_<fn>__<k>(p_0, ..., p_{k-1})` of exact arity `k`,
     - Struct field default initializers into regular zero-arg default getter
       functions `__sdef_<Struct>__<field>()` of exact arity `0` (mirroring
       `register_struct_default_fns` and `fill_struct_default_fns`).
  5. Proves full semantic equivalence (`evalDesugared_eq_evalDirect`) across
     struct field defaults (supplied vs. omitted), nested default calls,
     failure-atom propagation, and static/runtime range-guard checking.
  6. Formalizes honest interpreter `EvalSummary` semantics (`E25`, mirroring
     `zed/selfhost/zedc_full/full_pipeline.zed`):
     - Strict `engine` honesty (`"interp"` vs. `"zir_driver"`, injective tags),
     - Fail-closed Perceus leak rejection (`liveAfter > 0 -> E_LEAK_DETECTED`),
     - Strict `main()` return validation (`int` or `bool -> 1 | 0`),
     - Content-addressed trace commitment binding `(entryMod, elabComplete, engine, result)`,
     - Exact interpreter/compiler `EvalSummary` result parity under S41 desugaring.

  Part III (End-to-End Integration & Constructive Negative Controls):
  7. Proves end-to-end C50 + S41/E25 integration soundness and supplies
     kernel-checked constructive counterexamples refuting raw composite
     interpolation, float-bit reinterpretation, unhandled failure escape,
     closure serialization, nested default range bypass, leak suppression,
     and engine-tag spoofing.

  Standalone zero-trust Lean 4.36 proof (zero external dependencies, zero
  custom axioms, zero warnings under `--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Stage1C50S41InterpDefaultFnSound

/-! ============================================================================
    PART I: CLAUDE_AUDIT C50 — STRICT SCALAR-ONLY INTERPOLATION & C35 ROUTING
    ============================================================================ -/

/-! ## Section 1: Diagnostics, Failure-Atom Algebra, and Type Universe (C50) -/

/-- Diagnostic codes modeled across Stage 1 C50, S41, and E25 checks. -/
inductive DiagCode where
  | eTypeMismatch
  | eUnhandledFailure
  | eRangeViolation
  | eLeakDetected
  | eInvalidMainRet
  deriving DecidableEq, Repr

/-- Failure atom identifier (`0` reserved for non-failure; positive IDs denote failure atoms). -/
abbrev AtomId := Nat

/-- Strict scalar types directly permitted in raw `${expr}` string interpolation holes (C50). -/
inductive ScalarTy where
  | sStr
  | sBytes
  | sInt
  | sF64
  | sBool
  | sUnit
  deriving DecidableEq, Repr

/-- Composite and callable types rejected from raw scalar string interpolation (C50). -/
inductive CompTy where
  | cIntervalSet
  | cStruct (name : String)
  | cTuple (arity : Nat)
  | cArray (elem : ScalarTy)
  | cMap
  | cSet
  | cFn
  deriving DecidableEq, Repr

/-- Stage 1 static type universe for interpolation and default-argument checking. -/
inductive S1Ty where
  | scalar (s : ScalarTy)
  | comp (c : CompTy)
  | tagged (payload : S1Ty) (atoms : List AtomId)
  | never
  deriving DecidableEq, Repr

/-- Returns `true` iff `ty` is a pure scalar type (no composite, no failure atoms). -/
def isScalarTy : S1Ty → Bool
  | .scalar _ => true
  | _ => false

/-- Returns `true` iff composite type `c` is serializable by C35 `.serializeText`. -/
def isSerializableComp : CompTy → Bool
  | .cFn => false
  | _ => true

/-- Returns `true` iff a pure (atom-stripped) type is serializable via C35 `.serializeText`. -/
def isSerializablePureTy : S1Ty → Bool
  | .scalar _ => true
  | .comp c => isSerializableComp c
  | .tagged _ _ => false
  | .never => false

/-- Strips all top-level and nested failure-atom wrappers from `ty` (mirrors `strip_all_atoms_from_type`). -/
def stripAtoms : S1Ty → S1Ty
  | .tagged inner _ => stripAtoms inner
  | other => other

/-- Deduplicating union of two failure-atom lists (mirrors `merge_only_atoms`). -/
def mergeAtoms (xs ys : List AtomId) : List AtomId :=
  xs.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) ys

/-- Extracts all failure atoms attached to `ty` (mirrors `extract_atoms`). -/
def extractAtoms : S1Ty → List AtomId
  | .tagged inner atoms => mergeAtoms atoms (extractAtoms inner)
  | _ => []

/-- Decidable subset check: every atom in `xs` is permitted by `allowed`. -/
def atomSubset (xs allowed : List AtomId) : Bool :=
  xs.all (fun a => allowed.contains a)

/-- Helper: `List.contains` on `List AtomId` matches `∈`. -/
theorem contains_eq_true_iff_mem (xs : List AtomId) (a : AtomId) :
    xs.contains a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    by_cases hax : a = x
    · subst hax
      simp
    · have hbeq : (a == x) = false := beq_eq_false_iff_ne.mpr hax
      simp only [hbeq]
      constructor
      · intro h
        exact Or.inr (ih.mp h)
      · intro h
        cases h with
        | inl heq => exact False.elim (hax heq)
        | inr htl => exact ih.mpr htl

/-- Helper: `foldl` step used in `mergeAtoms` preserves membership equivalence. -/
theorem mem_mergeAtoms_foldl (xs acc : List AtomId) (a : AtomId) :
    a ∈ xs.foldl (fun cur x => if cur.contains x then cur else cur ++ [x]) acc ↔
      a ∈ xs ∨ a ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hc : acc.contains x = true
    · simp only [hc, ite_true]
      have hx : x ∈ acc := (contains_eq_true_iff_mem acc x).mp hc
      constructor
      · intro h
        cases h with
        | inl htl => exact Or.inl (Or.inr htl)
        | inr hacc => exact Or.inr hacc
      · intro h
        cases h with
        | inl hcons =>
          cases hcons with
          | inl heq => subst heq; exact Or.inr hx
          | inr htl => exact Or.inl htl
        | inr hacc => exact Or.inr hacc
    · simp only [hc, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton]
      constructor
      · intro h
        cases h with
        | inl htl => exact Or.inl (Or.inr htl)
        | inr h2 =>
          cases h2 with
          | inl hacc => exact Or.inr hacc
          | inr heq => exact Or.inl (Or.inl heq)
      · intro h
        cases h with
        | inl hcons =>
          cases hcons with
          | inl heq => exact Or.inr (Or.inr heq)
          | inr htl => exact Or.inl htl
        | inr hacc => exact Or.inr (Or.inl hacc)

/-- Theorem 1: `mergeAtoms` computes the exact set-theoretic union of failure atoms. -/
theorem mem_mergeAtoms_iff (xs ys : List AtomId) (a : AtomId) :
    a ∈ mergeAtoms xs ys ↔ a ∈ xs ∨ a ∈ ys :=
  mem_mergeAtoms_foldl xs ys a

/-- Theorem 2: `atomSubset xs allowed = true` iff every member of `xs` belongs to `allowed`. -/
theorem atomSubset_iff (xs allowed : List AtomId) :
    atomSubset xs allowed = true ↔ ∀ a, a ∈ xs → a ∈ allowed := by
  unfold atomSubset
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    exact (contains_eq_true_iff_mem allowed a).mp (h a ha)
  · intro h a ha
    exact (contains_eq_true_iff_mem allowed a).mpr (h a ha)

/-- Theorem 3: `atomSubset` is reflexive. -/
theorem atomSubset_refl (xs : List AtomId) : atomSubset xs xs = true :=
  (atomSubset_iff xs xs).mpr (fun _ h => h)

/-- Theorem 4: `atomSubset` is transitive. -/
theorem atomSubset_trans {xs ys zs : List AtomId}
    (h1 : atomSubset xs ys = true) (h2 : atomSubset ys zs = true) :
    atomSubset xs zs = true := by
  rw [atomSubset_iff] at h1 h2 ⊢
  intro a ha
  exact h2 a (h1 a ha)

/-- Theorem 5: `mergeAtoms` respects `atomSubset` iff both operands are subsets of `allowed`. -/
theorem atomSubset_mergeAtoms_iff (xs ys allowed : List AtomId) :
    atomSubset (mergeAtoms xs ys) allowed = true ↔
      atomSubset xs allowed = true ∧ atomSubset ys allowed = true := by
  rw [atomSubset_iff, atomSubset_iff, atomSubset_iff]
  constructor
  · intro h
    exact ⟨fun a ha => h a ((mem_mergeAtoms_iff xs ys a).mpr (Or.inl ha)),
           fun a ha => h a ((mem_mergeAtoms_iff xs ys a).mpr (Or.inr ha))⟩
  · intro ⟨h1, h2⟩ a ha
    cases (mem_mergeAtoms_iff xs ys a).mp ha with
    | inl hx => exact h1 a hx
    | inr hy => exact h2 a hy

/-- Theorem 6: `stripAtoms` is idempotent and leaves zero attached failure atoms. -/
theorem stripAtoms_idempotent_and_pure (ty : S1Ty) :
    stripAtoms (stripAtoms ty) = stripAtoms ty ∧ extractAtoms (stripAtoms ty) = [] := by
  induction ty with
  | scalar s => exact ⟨rfl, rfl⟩
  | comp c => exact ⟨rfl, rfl⟩
  | tagged inner atoms ih =>
    simpa [stripAtoms, extractAtoms] using ih
  | never => exact ⟨rfl, rfl⟩


/-! ## Section 2: Strict Scalar-Only Hole Typing, Float-Bit Isolation & C35 Routing (C50) -/

/-- Per-hole formatting dispatch planned by C50/C35 lowering. -/
inductive FormatKind where
  | fkStrPass
  | fkBytesPass
  | fkIntDec
  | fkF64Bits
  | fkBoolLit
  | fkUnitLit
  | fkC35Serialize
  deriving DecidableEq, Repr

/-- Maps each C50-permitted scalar type to its dedicated formatter (no bit-reinterpretation). -/
def scalarFormatKind : ScalarTy → FormatKind
  | .sStr => .fkStrPass
  | .sBytes => .fkBytesPass
  | .sInt => .fkIntDec
  | .sF64 => .fkF64Bits
  | .sBool => .fkBoolLit
  | .sUnit => .fkUnitLit

/-- An interpolation hole: either raw `${e}` (scalar-only) or explicit `${e.serializeText}` (C35). -/
inductive InterpHole where
  | raw (ty : S1Ty)
  | viaC35 (ty : S1Ty)
  deriving DecidableEq, Repr

/-- Underlying static type of an interpolation hole. -/
def InterpHole.holeTy : InterpHole → S1Ty
  | .raw ty => ty
  | .viaC35 ty => ty

/-- A part of an interpolated string literal: either literal text or a typed hole. -/
inductive InterpPart where
  | lit (s : String)
  | hole (h : InterpHole)
  deriving DecidableEq, Repr

/-- Strict C50 hole typechecker:
    1. Enforces failure-atom handling (`E_UNHANDLED_FAILURE` if any atom escapes `allowed`).
    2. For `raw` holes, accepts ONLY pure scalar types (`E_TYPE_MISMATCH` on composites/`never`).
    3. For `viaC35` holes, routes serializable composites (including `IntervalSet`) and scalars
       through `fkC35Serialize`, while still rejecting `#fn` closures and `never` with `E_TYPE_MISMATCH`. -/
def checkHole (allowed : List AtomId) (h : InterpHole) :
    Except DiagCode (FormatKind × List AtomId) :=
  let ty := h.holeTy
  let atoms := extractAtoms ty
  let base := stripAtoms ty
  if !atomSubset atoms allowed then
    .error .eUnhandledFailure
  else
    match h with
    | .raw _ =>
      match base with
      | .scalar s => .ok (scalarFormatKind s, atoms)
      | _ => .error .eTypeMismatch
    | .viaC35 _ =>
      if isSerializablePureTy base then
        .ok (.fkC35Serialize, atoms)
      else
        .error .eTypeMismatch

/-- Checks all parts of an interpolated string left-to-right, accumulating planned formatters
    and the union of bubbled failure atoms. -/
def checkInterpParts (allowed : List AtomId) :
    List InterpPart → Except DiagCode (List FormatKind × List AtomId)
  | [] => .ok ([], [])
  | .lit _ :: rest => checkInterpParts allowed rest
  | .hole h :: rest =>
    match checkHole allowed h with
    | .error e => .error e
    | .ok (fk, atoms1) =>
      match checkInterpParts allowed rest with
      | .error e => .error e
      | .ok (fks, atoms2) => .ok (fk :: fks, mergeAtoms atoms1 atoms2)

/-- Runtime values entering string interpolation formatting (strictly typed tags; `vF64` and
    `vInt` are disjoint representations so raw bit-reinterpretation is impossible). -/
inductive InterpVal where
  | vStr (s : String)
  | vBytes (s : String)
  | vInt (n : Int)
  | vF64 (bits : Nat)
  | vBool (b : Bool)
  | vUnit
  | vIntervalSet (lo hi : Int)
  | vStruct (name : String) (fields : List Int)
  | vTuple (elems : List Int)
  | vArray (elems : List Int)
  | vMap (size : Nat)
  | vSet (size : Nat)
  | vClosure (fnId : Nat)
  | vFail (atom : AtomId)
  deriving DecidableEq, Repr

/-- Structured formatted output token stream (preserves exact scalar/C35 provenance). -/
inductive FmtTok where
  | tokLit (s : String)
  | tokStr (s : String)
  | tokBytes (s : String)
  | tokIntDec (n : Int)
  | tokF64Ieee (bits : Nat)
  | tokBool (b : Bool)
  | tokUnit
  | tokC35Interval (lo hi : Int)
  | tokC35Struct (name : String) (fields : List Int)
  | tokC35Tuple (elems : List Int)
  | tokC35Array (elems : List Int)
  | tokC35Map (size : Nat)
  | tokC35Set (size : Nat)
  deriving DecidableEq, Repr

/-- Exact runtime typing relation between `InterpVal` and `S1Ty`. -/
inductive ValHasTy : InterpVal → S1Ty → Prop where
  | tStr (s : String) : ValHasTy (.vStr s) (.scalar .sStr)
  | tBytes (s : String) : ValHasTy (.vBytes s) (.scalar .sBytes)
  | tInt (n : Int) : ValHasTy (.vInt n) (.scalar .sInt)
  | tF64 (bits : Nat) : ValHasTy (.vF64 bits) (.scalar .sF64)
  | tBool (b : Bool) : ValHasTy (.vBool b) (.scalar .sBool)
  | tUnit : ValHasTy .vUnit (.scalar .sUnit)
  | tIntervalSet (lo hi : Int) : ValHasTy (.vIntervalSet lo hi) (.comp .cIntervalSet)
  | tStruct (nm : String) (fs : List Int) : ValHasTy (.vStruct nm fs) (.comp (.cStruct nm))
  | tTuple (es : List Int) : ValHasTy (.vTuple es) (.comp (.cTuple es.length))
  | tArray (es : List Int) (st : ScalarTy) : ValHasTy (.vArray es) (.comp (.cArray st))
  | tMap (sz : Nat) : ValHasTy (.vMap sz) (.comp .cMap)
  | tSet (sz : Nat) : ValHasTy (.vSet sz) (.comp .cSet)
  | tClosure (fid : Nat) : ValHasTy (.vClosure fid) (.comp .cFn)
  | tTaggedVal {v : InterpVal} {inner : S1Ty} {atoms : List AtomId}
      (h : ValHasTy v inner) : ValHasTy v (.tagged inner atoms)
  | tTaggedFail {a : AtomId} {inner : S1Ty} {atoms : List AtomId}
      (ha : a ∈ atoms) : ValHasTy (.vFail a) (.tagged inner atoms)

/-- Runtime formatter executing a planned `FormatKind` on a non-failure `InterpVal`.
    Rejects any representation mismatch (including `fkIntDec` on `vF64` or `fkF64Bits` on `vInt`
    and `fkC35Serialize` on `vClosure`) with `E_TYPE_MISMATCH`. -/
def formatScalarOrC35 : FormatKind → InterpVal → Except DiagCode FmtTok
  | .fkStrPass, .vStr s => .ok (.tokStr s)
  | .fkBytesPass, .vBytes s => .ok (.tokBytes s)
  | .fkIntDec, .vInt n => .ok (.tokIntDec n)
  | .fkF64Bits, .vF64 bits => .ok (.tokF64Ieee bits)
  | .fkBoolLit, .vBool b => .ok (.tokBool b)
  | .fkUnitLit, .vUnit => .ok .tokUnit
  | .fkC35Serialize, .vStr s => .ok (.tokStr s)
  | .fkC35Serialize, .vBytes s => .ok (.tokBytes s)
  | .fkC35Serialize, .vInt n => .ok (.tokIntDec n)
  | .fkC35Serialize, .vF64 bits => .ok (.tokF64Ieee bits)
  | .fkC35Serialize, .vBool b => .ok (.tokBool b)
  | .fkC35Serialize, .vUnit => .ok .tokUnit
  | .fkC35Serialize, .vIntervalSet lo hi => .ok (.tokC35Interval lo hi)
  | .fkC35Serialize, .vStruct nm fs => .ok (.tokC35Struct nm fs)
  | .fkC35Serialize, .vTuple es => .ok (.tokC35Tuple es)
  | .fkC35Serialize, .vArray es => .ok (.tokC35Array es)
  | .fkC35Serialize, .vMap sz => .ok (.tokC35Map sz)
  | .fkC35Serialize, .vSet sz => .ok (.tokC35Set sz)
  | _, _ => .error .eTypeMismatch

/-- Runtime result of evaluating a tagged interpolation chain (`emit_interp_concat_tagged`). -/
inductive InterpEvalRes where
  | okStr (toks : List FmtTok)
  | failAtom (a : AtomId)
  | typeErr
  deriving DecidableEq, Repr

/-- Evaluates a sequence of literal and `(FormatKind, InterpVal)` segments left-to-right,
    short-circuiting on the first failure atom (mirrors `emit_interp_concat_tagged`). -/
def evalInterpSegments : List (String ⊕ (FormatKind × InterpVal)) → InterpEvalRes
  | [] => .okStr []
  | .inl s :: rest =>
    match evalInterpSegments rest with
    | .okStr toks => .okStr (.tokLit s :: toks)
    | .failAtom a => .failAtom a
    | .typeErr => .typeErr
  | .inr (fk, v) :: rest =>
    match v with
    | .vFail a => .failAtom a
    | other =>
      match formatScalarOrC35 fk other with
      | .error _ => .typeErr
      | .ok tok =>
        match evalInterpSegments rest with
        | .okStr toks => .okStr (tok :: toks)
        | .failAtom a => .failAtom a
        | .typeErr => .typeErr

/-- Theorem 7: `scalarFormatKind` is injective (every scalar type has a unique formatter). -/
theorem scalarFormatKind_injective {s1 s2 : ScalarTy}
    (h : scalarFormatKind s1 = scalarFormatKind s2) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [scalarFormatKind] at h ⊢

/-- Theorem 8: Raw composite interpolation (`IntervalSet`, structs, tuples, arrays, maps,
    sets, closures) is ALWAYS rejected with `E_TYPE_MISMATCH`. -/
theorem raw_composite_rejected_type_mismatch (allowed : List AtomId) (c : CompTy) :
    checkHole allowed (.raw (.comp c)) = .error .eTypeMismatch := by
  simp [checkHole, InterpHole.holeTy, extractAtoms, stripAtoms, atomSubset]

/-- Theorem 9: Raw `IntervalSet` interpolation is rejected with `E_TYPE_MISMATCH`. -/
theorem raw_intervalSet_rejected (allowed : List AtomId) :
    checkHole allowed (.raw (.comp .cIntervalSet)) = .error .eTypeMismatch :=
  raw_composite_rejected_type_mismatch allowed .cIntervalSet

/-- Theorem 10: Routing `IntervalSet` through C35 `.serializeText` is accepted with `fkC35Serialize`. -/
theorem viaC35_intervalSet_accepted (allowed : List AtomId) :
    checkHole allowed (.viaC35 (.comp .cIntervalSet)) = .ok (.fkC35Serialize, []) := by
  simp [checkHole, InterpHole.holeTy, extractAtoms, stripAtoms, atomSubset,
    isSerializablePureTy, isSerializableComp]

/-- Theorem 11: Non-serializable closures (`#fn`) are rejected with `E_TYPE_MISMATCH` even via C35. -/
theorem viaC35_closure_rejected (allowed : List AtomId) :
    checkHole allowed (.viaC35 (.comp .cFn)) = .error .eTypeMismatch := by
  simp [checkHole, InterpHole.holeTy, extractAtoms, stripAtoms, atomSubset,
    isSerializablePureTy, isSerializableComp]

/-- Theorem 12: Any hole whose failure atoms are not covered by `allowed` is rejected with
    `E_UNHANDLED_FAILURE` (for both raw and C35-routed holes). -/
theorem unhandled_failure_rejected (allowed : List AtomId) (h : InterpHole)
    (hun : atomSubset (extractAtoms h.holeTy) allowed = false) :
    checkHole allowed h = .error .eUnhandledFailure := by
  unfold checkHole
  simp [hun]

/-- Theorem 13: Float-bit / integer representation non-reinterpretation (C50):
    `fkIntDec` rejects `vF64`, and `fkF64Bits` rejects `vInt`, both with `E_TYPE_MISMATCH`. -/
theorem scalar_format_no_f64_int_confusion (bits : Nat) (n : Int) :
    formatScalarOrC35 .fkIntDec (.vF64 bits) = .error .eTypeMismatch ∧
    formatScalarOrC35 .fkF64Bits (.vInt n) = .error .eTypeMismatch := by
  exact ⟨rfl, rfl⟩

/-- Helper: stripping atoms from a `ValHasTy` proof either yields a failure atom in `extractAtoms ty`
    or a typing proof against `stripAtoms ty`. -/
theorem valHasTy_strip_or_fail {v : InterpVal} {ty : S1Ty} (hv : ValHasTy v ty) :
    (∃ a, v = .vFail a ∧ a ∈ extractAtoms ty) ∨ ValHasTy v (stripAtoms ty) := by
  induction hv with
  | tStr s => exact Or.inr (.tStr s)
  | tBytes s => exact Or.inr (.tBytes s)
  | tInt n => exact Or.inr (.tInt n)
  | tF64 bits => exact Or.inr (.tF64 bits)
  | tBool b => exact Or.inr (.tBool b)
  | tUnit => exact Or.inr .tUnit
  | tIntervalSet lo hi => exact Or.inr (.tIntervalSet lo hi)
  | tStruct nm fs => exact Or.inr (.tStruct nm fs)
  | tTuple es => exact Or.inr (.tTuple es)
  | tArray es st => exact Or.inr (.tArray es st)
  | tMap sz => exact Or.inr (.tMap sz)
  | tSet sz => exact Or.inr (.tSet sz)
  | tClosure fid => exact Or.inr (.tClosure fid)
  | @tTaggedVal v inner atoms _ ih =>
    cases ih with
    | inl hf =>
      rcases hf with ⟨a, rfl, ha⟩
      refine Or.inl ⟨a, rfl, ?_⟩
      simp only [extractAtoms]
      exact (mem_mergeAtoms_iff atoms (extractAtoms inner) a).mpr (Or.inr ha)
    | inr hp =>
      exact Or.inr (by simpa [stripAtoms] using hp)
  | @tTaggedFail a inner atoms ha =>
    refine Or.inl ⟨a, rfl, ?_⟩
    simp only [extractAtoms]
    exact (mem_mergeAtoms_iff atoms (extractAtoms inner) a).mpr (Or.inl ha)

/-- Theorem 14 (C50 Formatting Progress):
    If `checkHole allowed h = .ok (fk, atoms)` and `ValHasTy v h.holeTy`, then either
    `v = .vFail a` with `a ∈ allowed`, or `formatScalarOrC35 fk v` succeeds with `.ok tok`
    (never `E_TYPE_MISMATCH`). -/
theorem checkHole_format_progress {allowed : List AtomId} {h : InterpHole}
    {fk : FormatKind} {atoms : List AtomId} {v : InterpVal}
    (hchk : checkHole allowed h = .ok (fk, atoms))
    (hv : ValHasTy v h.holeTy) :
    (∃ a, v = .vFail a ∧ a ∈ allowed) ∨ (∃ tok, formatScalarOrC35 fk v = .ok tok) := by
  unfold checkHole at hchk
  cases hsub : atomSubset (extractAtoms h.holeTy) allowed with
  | false => simp [hsub] at hchk
  | true =>
    simp only [hsub, Bool.not_true, Bool.false_eq_true, ite_false] at hchk
    cases valHasTy_strip_or_fail hv with
    | inl hf =>
      rcases hf with ⟨a, rfl, ha⟩
      exact Or.inl ⟨a, rfl, (atomSubset_iff _ _).mp hsub a ha⟩
    | inr hp =>
      cases h with
      | raw ty =>
        simp only [InterpHole.holeTy] at hchk hp
        cases hbase : stripAtoms ty with
        | scalar s =>
          simp only [hbase, Except.ok.injEq, Prod.mk.injEq] at hchk
          rcases hchk with ⟨rfl, _⟩
          rw [hbase] at hp
          cases hp with
          | tStr str => exact Or.inr ⟨.tokStr str, rfl⟩
          | tBytes bs => exact Or.inr ⟨.tokBytes bs, rfl⟩
          | tInt n => exact Or.inr ⟨.tokIntDec n, rfl⟩
          | tF64 bits => exact Or.inr ⟨.tokF64Ieee bits, rfl⟩
          | tBool b => exact Or.inr ⟨.tokBool b, rfl⟩
          | tUnit => exact Or.inr ⟨.tokUnit, rfl⟩
        | comp _ => simp [hbase] at hchk
        | tagged _ _ => simp [hbase] at hchk
        | never => simp [hbase] at hchk
      | viaC35 ty =>
        simp only [InterpHole.holeTy] at hchk hp
        cases hser : isSerializablePureTy (stripAtoms ty) with
        | false => simp [hser] at hchk
        | true =>
          simp only [hser, ite_true, Except.ok.injEq, Prod.mk.injEq] at hchk
          rcases hchk with ⟨rfl, _⟩
          cases hbase : stripAtoms ty with
          | scalar s =>
            rw [hbase] at hp
            cases hp with
            | tStr str => exact Or.inr ⟨.tokStr str, rfl⟩
            | tBytes bs => exact Or.inr ⟨.tokBytes bs, rfl⟩
            | tInt n => exact Or.inr ⟨.tokIntDec n, rfl⟩
            | tF64 bits => exact Or.inr ⟨.tokF64Ieee bits, rfl⟩
            | tBool b => exact Or.inr ⟨.tokBool b, rfl⟩
            | tUnit => exact Or.inr ⟨.tokUnit, rfl⟩
          | comp c =>
            rw [hbase] at hser hp
            cases c with
            | cFn => simp [isSerializablePureTy, isSerializableComp] at hser
            | cIntervalSet =>
              cases hp with
              | tIntervalSet lo hi => exact Or.inr ⟨.tokC35Interval lo hi, rfl⟩
            | cStruct nm =>
              cases hp with
              | tStruct _ fs => exact Or.inr ⟨.tokC35Struct nm fs, rfl⟩
            | cTuple k =>
              cases hp with
              | tTuple es => exact Or.inr ⟨.tokC35Tuple es, rfl⟩
            | cArray st =>
              cases hp with
              | tArray es _ => exact Or.inr ⟨.tokC35Array es, rfl⟩
            | cMap =>
              cases hp with
              | tMap sz => exact Or.inr ⟨.tokC35Map sz, rfl⟩
            | cSet =>
              cases hp with
              | tSet sz => exact Or.inr ⟨.tokC35Set sz, rfl⟩
          | tagged _ _ => rw [hbase] at hser; simp [isSerializablePureTy] at hser
          | never => rw [hbase] at hser; simp [isSerializablePureTy] at hser

/-- Helper: any accepted `checkHole` returns an atom list covered by `allowed`. -/
theorem checkHole_atoms_subset {allowed : List AtomId} {hl : InterpHole}
    {fk : FormatKind} {a1 : List AtomId}
    (h1 : checkHole allowed hl = .ok (fk, a1)) :
    atomSubset a1 allowed = true := by
  unfold checkHole at h1
  cases hsub : atomSubset (extractAtoms hl.holeTy) allowed with
  | false => simp [hsub] at h1
  | true =>
    simp only [hsub, Bool.not_true, Bool.false_eq_true, ite_false] at h1
    cases hl with
    | raw ty =>
      simp only [InterpHole.holeTy] at h1 hsub
      cases hbase : stripAtoms ty with
      | scalar s =>
        simp only [hbase, Except.ok.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, rfl⟩
        exact hsub
      | comp _ => simp [hbase] at h1
      | tagged _ _ => simp [hbase] at h1
      | never => simp [hbase] at h1
    | viaC35 ty =>
      simp only [InterpHole.holeTy] at h1 hsub
      cases hser : isSerializablePureTy (stripAtoms ty) with
      | false => simp [hser] at h1
      | true =>
        simp only [hser, ite_true, Except.ok.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, rfl⟩
        exact hsub

/-- Theorem 15: Every bubbled failure atom collected by `checkInterpParts` is contained in `allowed`. -/
theorem checkInterpParts_bubbled_subset (allowed : List AtomId) (parts : List InterpPart)
    {fks : List FormatKind} {bub : List AtomId}
    (h : checkInterpParts allowed parts = .ok (fks, bub)) :
    atomSubset bub allowed = true := by
  induction parts generalizing fks bub with
  | nil =>
    simp only [checkInterpParts, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp [atomSubset]
  | cons p rest ih =>
    cases p with
    | lit s => exact ih h
    | hole hl =>
      simp only [checkInterpParts] at h
      cases h1 : checkHole allowed hl with
      | error e => simp [h1] at h
      | ok res1 =>
        rcases res1 with ⟨fk, a1⟩
        simp only [h1] at h
        cases h2 : checkInterpParts allowed rest with
        | error e => simp [h2] at h
        | ok res2 =>
          rcases res2 with ⟨fks2, a2⟩
          simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact (atomSubset_mergeAtoms_iff a1 a2 allowed).mpr
            ⟨checkHole_atoms_subset h1, ih h2⟩

/-- Theorem 16 (Left-to-Right Failure Short-Circuit):
    Evaluating a failing hole immediately returns `.failAtom a`, ignoring any trailing segments. -/
theorem evalInterpSegments_fail_short_circuit (fk : FormatKind) (a : AtomId)
    (rest : List (String ⊕ (FormatKind × InterpVal))) :
    evalInterpSegments (.inr (fk, .vFail a) :: rest) = .failAtom a := rfl

/-- Theorem 17 (C35 `IntervalSet` Formatting Injectivity):
    Typed C35 serialization of `IntervalSet` values is strictly injective on `(lo, hi)`. -/
theorem c35_intervalSet_format_injective {lo1 hi1 lo2 hi2 : Int}
    (h : formatScalarOrC35 .fkC35Serialize (.vIntervalSet lo1 hi1) =
         formatScalarOrC35 .fkC35Serialize (.vIntervalSet lo2 hi2)) :
    lo1 = lo2 ∧ hi1 = hi2 := by
  simp only [formatScalarOrC35, Except.ok.injEq, FmtTok.tokC35Interval.injEq] at h
  exact h

/-- Theorem 18 (C50 End-to-End Segment Safety):
    If every hole segment in a checked interpolation is well-typed with its planned `FormatKind`
    and `allowed` atom set, then `evalInterpSegments` NEVER returns `.typeErr`, and any
    `.failAtom a` returned satisfies `a ∈ allowed`. -/
theorem evalInterpSegments_c50_sound (allowed : List AtomId)
    (segs : List (String ⊕ (InterpHole × FormatKind × InterpVal)))
    (hwell : ∀ h fk v, .inr (h, fk, v) ∈ segs →
      (∃ atoms, checkHole allowed h = .ok (fk, atoms)) ∧ ValHasTy v h.holeTy) :
    match evalInterpSegments (segs.map (fun s =>
      match s with
      | .inl lit => .inl lit
      | .inr (_, fk, v) => .inr (fk, v))) with
    | .okStr _ => True
    | .failAtom a => a ∈ allowed
    | .typeErr => False := by
  induction segs with
  | nil => simp [evalInterpSegments]
  | cons seg rest ih =>
    have hrest : ∀ h fk v, .inr (h, fk, v) ∈ rest →
        (∃ atoms, checkHole allowed h = .ok (fk, atoms)) ∧ ValHasTy v h.holeTy :=
      fun h fk v hm => hwell h fk v (List.mem_cons_of_mem seg hm)
    have ihr := ih hrest
    cases seg with
    | inl s =>
      simp only [List.map_cons, evalInterpSegments]
      cases hres : evalInterpSegments (rest.map (fun s =>
        match s with
        | .inl lit => .inl lit
        | .inr (_, fk, v) => .inr (fk, v))) with
      | okStr toks => trivial
      | failAtom a => simp only [hres] at ihr; exact ihr
      | typeErr => simp [hres] at ihr
    | inr triple =>
      rcases triple with ⟨h, fk, v⟩
      have hcur := hwell h fk v (List.mem_cons_self ..)
      rcases hcur with ⟨⟨atoms, hchk⟩, hv⟩
      simp only [List.map_cons, evalInterpSegments]
      cases checkHole_format_progress hchk hv with
      | inl hf =>
        rcases hf with ⟨a, rfl, ha⟩
        exact ha
      | inr hok =>
        rcases hok with ⟨tok, hfmt⟩
        cases hv_eq : v with
        | vFail a =>
          rw [hv_eq] at hfmt
          cases fk <;> simp [formatScalarOrC35] at hfmt
        | _ =>
          rw [hv_eq] at hfmt
          simp only [hfmt]
          cases hres : evalInterpSegments (rest.map (fun s =>
            match s with
            | .inl lit => .inl lit
            | .inr (_, fk, v) => .inr (fk, v))) with
          | okStr toks => trivial
          | failAtom a => simp only [hres] at ihr; exact ihr
          | typeErr => simp [hres] at ihr


/-! ============================================================================
    PART II: CLAUDE_AUDIT S41 & E25 — DEFAULT-FUNCTION DESUGARING & EVALSUMMARY
    ============================================================================ -/

/-! ## Section 3: Range Intervals, Default Expressions, and Desugaring (S41) -/

/-- Closed integer range constraint `[lo, hi]` enforced on parameters and struct fields. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Decidable range membership `lo ≤ n ∧ n ≤ hi`. -/
def inRange (r : IntRange) (n : Int) : Bool :=
  decide (r.lo ≤ n ∧ n ≤ r.hi)

/-- Decidable sub-interval check `r1 ⊆ r2`. -/
def rangeSubset (r1 r2 : IntRange) : Bool :=
  decide (r2.lo ≤ r1.lo ∧ r1.hi ≤ r2.hi)

/-- Theorem 19: `rangeSubset` soundly preserves `inRange` membership. -/
theorem rangeSubset_sound {r1 r2 : IntRange} {n : Int}
    (hsub : rangeSubset r1 r2 = true) (hin : inRange r1 n = true) :
    inRange r2 n = true := by
  unfold rangeSubset at hsub
  unfold inRange at hin ⊢
  simp only [decide_eq_true_eq] at hsub hin ⊢
  omega

/-- Runtime values for S41 default expressions and E25 workspace evaluation. -/
inductive DefVal where
  | dvInt (n : Int)
  | dvBool (b : Bool)
  | dvStr (s : String)
  | dvF64 (bits : Nat)
  | dvStruct (structId : Nat) (fields : List DefVal)
  | dvInterp (toks : List FmtTok)

/-- Evaluation outcome for S41 default expressions and calls. -/
inductive DefOutcome where
  | ok (v : DefVal)
  | failAtom (a : AtomId)
  | trapRange
  | trapOob
  | trapType
  | trapFuel

/-- Checks optional range constraint `ropt` on a `DefVal`. -/
def checkValRange (ropt : Option IntRange) (v : DefVal) : DefOutcome :=
  match ropt with
  | none => .ok v
  | some r =>
    match v with
    | .dvInt n => if inRange r n then .ok (.dvInt n) else .trapRange
    | _ => .trapType

/-- Default-argument and program expression AST supporting parameter refs, arithmetic,
    nested calls with omitted defaults, struct constructors with omitted default fields,
    failure atoms, range guards, and C50-checked string interpolation. -/
inductive DefExpr where
  | lit (v : DefVal)
  | paramRef (idx : Nat)
  | addInt (e1 e2 : DefExpr)
  | subInt (e1 e2 : DefExpr)
  | negInt (e : DefExpr)
  | failWith (a : AtomId)
  | rangeGuard (r : IntRange) (e : DefExpr)
  | callFn (fnId : Nat) (args : List (Option DefExpr))
  | mkStruct (structId : Nat) (supplied : List (Nat × DefExpr))
  | interp (parts : List (String ⊕ (FormatKind × DefExpr)))

/-- Formal parameter specification with optional range constraint and default expression. -/
structure ParamSpec where
  name : String
  rangeOpt : Option IntRange
  defaultExpr : Option DefExpr

/-- Struct field specification with optional range constraint and default expression. -/
structure StructFieldSpec where
  name : String
  rangeOpt : Option IntRange
  defaultExpr : Option DefExpr
  isTrivial : Bool

/-- Function declaration in the source program. -/
structure FnDecl where
  id : Nat
  params : List ParamSpec
  body : DefExpr
  allowedAtoms : List AtomId

/-- Struct declaration in the source program. -/
structure StructDecl where
  id : Nat
  name : String
  fields : List StructFieldSpec

/-- Source program prior to S41 default-function desugaring. -/
structure Program where
  fns : List FnDecl
  structs : List StructDecl

/-- Regular parameterized default function synthesized for parameter `paramIdx` of `ownerFnId`.
    Takes exactly the `paramIdx` earlier bound parameters `[v_0, ..., v_{paramIdx-1}]`. -/
structure SynthesizedParamDefFn where
  ownerFnId : Nat
  paramIdx : Nat
  fnName : String
  arity : Nat
  rangeOpt : Option IntRange
  body : DefExpr
  allowedAtoms : List AtomId

/-- Regular zero-arg default getter synthesized for field `fieldIdx` of struct `ownerStructId`
    (mirrors `register_struct_default_fns` emitting `__sdef_<Struct>__<field>()`). -/
structure SynthesizedStructDefFn where
  ownerStructId : Nat
  fieldIdx : Nat
  fnName : String
  arity : Nat
  rangeOpt : Option IntRange
  body : DefExpr

/-- Program after S41 desugaring: retains regular functions/structs plus synthesized
    parameterized default functions and zero-arg struct default getters. -/
structure DesugaredProgram where
  orig : Program
  paramDefFns : List SynthesizedParamDefFn
  structDefFns : List SynthesizedStructDefFn

/-- Wraps an expression with `rangeGuard r` when `ropt = some r`. -/
def wrapRangeOpt (ropt : Option IntRange) (e : DefExpr) : DefExpr :=
  match ropt with
  | none => e
  | some r => .rangeGuard r e

/-- Synthesizes parameterized default functions for all defaulted parameters of a `FnDecl`. -/
def desugarFnParams (fn : FnDecl) : List SynthesizedParamDefFn :=
  let rec go (idx : Nat) : List ParamSpec → List SynthesizedParamDefFn
    | [] => []
    | ps :: rest =>
      match ps.defaultExpr with
      | none => go (idx + 1) rest
      | some e =>
        { ownerFnId := fn.id
          paramIdx := idx
          fnName := "__def_" ++ toString fn.id ++ "__" ++ toString idx
          arity := idx
          rangeOpt := ps.rangeOpt
          body := wrapRangeOpt ps.rangeOpt e
          allowedAtoms := fn.allowedAtoms } :: go (idx + 1) rest
  go 0 fn.params

/-- Synthesizes zero-arg default getters for all defaulted fields of a `StructDecl`. -/
def desugarStructFields (sd : StructDecl) : List SynthesizedStructDefFn :=
  let rec go (idx : Nat) : List StructFieldSpec → List SynthesizedStructDefFn
    | [] => []
    | fs :: rest =>
      match fs.defaultExpr with
      | none => go (idx + 1) rest
      | some e =>
        { ownerStructId := sd.id
          fieldIdx := idx
          fnName := "__sdef_" ++ sd.name ++ "__" ++ fs.name
          arity := 0
          rangeOpt := fs.rangeOpt
          body := wrapRangeOpt fs.rangeOpt e } :: go (idx + 1) rest
  go 0 sd.fields

/-- Desugars an entire `Program` into regular parameterized default functions + struct getters. -/
def desugarProgram (prog : Program) : DesugaredProgram :=
  { orig := prog
    paramDefFns := prog.fns.flatMap desugarFnParams
    structDefFns := prog.structs.flatMap desugarStructFields }

/-- Looks up a `FnDecl` by `fnId`. -/
def lookupFn (fns : List FnDecl) (fnId : Nat) : Option FnDecl :=
  fns.find? (fun f => f.id == fnId)

/-- Looks up a `StructDecl` by `structId`. -/
def lookupStruct (structs : List StructDecl) (structId : Nat) : Option StructDecl :=
  structs.find? (fun s => s.id == structId)

/-- Looks up a synthesized parameterized default function by `(ownerFnId, paramIdx)`. -/
def lookupParamDefFn (dfns : List SynthesizedParamDefFn) (fnId paramIdx : Nat) :
    Option SynthesizedParamDefFn :=
  dfns.find? (fun d => d.ownerFnId == fnId && d.paramIdx == paramIdx)

/-- Looks up a synthesized zero-arg struct default getter by `(ownerStructId, fieldIdx)`. -/
def lookupStructDefFn (sfns : List SynthesizedStructDefFn) (structId fieldIdx : Nat) :
    Option SynthesizedStructDefFn :=
  sfns.find? (fun d => d.ownerStructId == structId && d.fieldIdx == fieldIdx)

/-- Looks up an explicitly supplied struct field expression by field index. -/
def lookupSuppliedField (supplied : List (Nat × DefExpr)) (fieldIdx : Nat) : Option DefExpr :=
  (supplied.find? (fun p => p.1 == fieldIdx)).map Prod.snd

/-- Converts a `DefVal` to an `InterpVal` for C50 interpolation inside default expressions. -/
def defValToInterpVal : DefVal → InterpVal
  | .dvInt n => .vInt n
  | .dvBool b => .vBool b
  | .dvStr s => .vStr s
  | .dvF64 bits => .vF64 bits
  | .dvStruct sid _ => .vStruct ("S" ++ toString sid) []
  | .dvInterp _ => .vStr "<interp>"

/-- Invokes a synthesized regular default function body with its exact prefix arguments. -/
def invokeDefFnBody (evalRec : List DefVal → DefExpr → DefOutcome)
    (ropt : Option IntRange) (rawBody : DefExpr) (args : List DefVal) : DefOutcome :=
  match evalRec args rawBody with
  | .ok v => checkValRange ropt v
  | err => err

/-- Structural helper: evaluates call-site arguments with direct inline default expressions. -/
def evalParamsDirect (evalRec : List DefVal → DefExpr → DefOutcome) (env : List DefVal) :
    List ParamSpec → List (Option DefExpr) → List DefVal → Except DefOutcome (List DefVal)
  | [], [], accRev => .ok accRev.reverse
  | p :: prest, aopt :: arest, accRev =>
    let argRes : DefOutcome :=
      match aopt with
      | some argExpr =>
        match evalRec env argExpr with
        | .ok v => checkValRange p.rangeOpt v
        | err => err
      | none =>
        match p.defaultExpr with
        | none => .trapOob
        | some defE =>
          match evalRec accRev.reverse defE with
          | .ok v => checkValRange p.rangeOpt v
          | err => err
    match argRes with
    | .ok v => evalParamsDirect evalRec env prest arest (v :: accRev)
    | err => .error err
  | _, _, _ => .error .trapOob

/-- Structural helper: evaluates call-site arguments dispatching omitted defaults to
    synthesized regular parameterized default functions (`lookupParamDefFn`). -/
def evalParamsDesugared (evalRec : List DefVal → DefExpr → DefOutcome)
    (paramDefFns : List SynthesizedParamDefFn) (fnId : Nat) (env : List DefVal) :
    Nat → List ParamSpec → List (Option DefExpr) → List DefVal → Except DefOutcome (List DefVal)
  | _, [], [], accRev => .ok accRev.reverse
  | idx, p :: prest, aopt :: arest, accRev =>
    let argRes : DefOutcome :=
      match aopt with
      | some argExpr =>
        match evalRec env argExpr with
        | .ok v => checkValRange p.rangeOpt v
        | err => err
      | none =>
        match lookupParamDefFn paramDefFns fnId idx with
        | none => .trapOob
        | some dfn =>
          let innerE := match dfn.rangeOpt, dfn.body with
            | some _, .rangeGuard _ rawE => rawE
            | _, rawE => rawE
          invokeDefFnBody evalRec dfn.rangeOpt innerE accRev.reverse
    match argRes with
    | .ok v => evalParamsDesugared evalRec paramDefFns fnId env (idx + 1) prest arest (v :: accRev)
    | err => .error err
  | _, _, _, _ => .error .trapOob

/-- Structural helper: evaluates struct constructor fields with direct inline field defaults. -/
def evalFieldsDirect (evalRec : List DefVal → DefExpr → DefOutcome)
    (env : List DefVal) (supplied : List (Nat × DefExpr)) :
    Nat → List StructFieldSpec → List DefVal → Except DefOutcome (List DefVal)
  | _, [], accRev => .ok accRev.reverse
  | idx, f :: frest, accRev =>
    let fRes : DefOutcome :=
      match lookupSuppliedField supplied idx with
      | some supExpr =>
        match evalRec env supExpr with
        | .ok v => checkValRange f.rangeOpt v
        | err => err
      | none =>
        match f.defaultExpr with
        | none => .trapOob
        | some defE =>
          match evalRec [] defE with
          | .ok v => checkValRange f.rangeOpt v
          | err => err
    match fRes with
    | .ok v => evalFieldsDirect evalRec env supplied (idx + 1) frest (v :: accRev)
    | err => .error err

/-- Structural helper: evaluates struct constructor fields dispatching omitted defaults to
    synthesized regular zero-arg struct default getters (`lookupStructDefFn`). -/
def evalFieldsDesugared (evalRec : List DefVal → DefExpr → DefOutcome)
    (structDefFns : List SynthesizedStructDefFn) (structId : Nat)
    (env : List DefVal) (supplied : List (Nat × DefExpr)) :
    Nat → List StructFieldSpec → List DefVal → Except DefOutcome (List DefVal)
  | _, [], accRev => .ok accRev.reverse
  | idx, f :: frest, accRev =>
    let fRes : DefOutcome :=
      match lookupSuppliedField supplied idx with
      | some supExpr =>
        match evalRec env supExpr with
        | .ok v => checkValRange f.rangeOpt v
        | err => err
      | none =>
        match lookupStructDefFn structDefFns structId idx with
        | none => .trapOob
        | some sfn =>
          let innerE := match sfn.rangeOpt, sfn.body with
            | some _, .rangeGuard _ rawE => rawE
            | _, rawE => rawE
          invokeDefFnBody evalRec sfn.rangeOpt innerE []
    match fRes with
    | .ok v => evalFieldsDesugared evalRec structDefFns structId env supplied (idx + 1) frest (v :: accRev)
    | err => .error err

/-- Structural helper: evaluates interpolated string parts left-to-right. -/
def evalInterpParts (evalRec : List DefVal → DefExpr → DefOutcome) (env : List DefVal) :
    List (String ⊕ (FormatKind × DefExpr)) → Except DefOutcome (List FmtTok)
  | [] => .ok []
  | .inl s :: rest =>
    match evalInterpParts evalRec env rest with
    | .error err => .error err
    | .ok toks => .ok (.tokLit s :: toks)
  | .inr (fk, he) :: rest =>
    match evalRec env he with
    | .ok v =>
      match formatScalarOrC35 fk (defValToInterpVal v) with
      | .error _ => .error .trapType
      | .ok tok =>
        match evalInterpParts evalRec env rest with
        | .error err => .error err
        | .ok toks => .ok (tok :: toks)
    | err => .error err

/-- Direct (pre-desugaring) fuel-bounded evaluator for `DefExpr` (structurally recursive on `fuel`). -/
def evalDirect (prog : Program) : Nat → List DefVal → DefExpr → DefOutcome
  | 0, _, _ => .trapFuel
  | fuel + 1, env, e =>
    match e with
    | .lit v => .ok v
    | .paramRef idx =>
      match env[idx]? with
      | some v => .ok v
      | none => .trapOob
    | .addInt e1 e2 =>
      match evalDirect prog fuel env e1 with
      | .ok (.dvInt n1) =>
        match evalDirect prog fuel env e2 with
        | .ok (.dvInt n2) => .ok (.dvInt (n1 + n2))
        | .ok _ => .trapType
        | err => err
      | .ok _ => .trapType
      | err => err
    | .subInt e1 e2 =>
      match evalDirect prog fuel env e1 with
      | .ok (.dvInt n1) =>
        match evalDirect prog fuel env e2 with
        | .ok (.dvInt n2) => .ok (.dvInt (n1 - n2))
        | .ok _ => .trapType
        | err => err
      | .ok _ => .trapType
      | err => err
    | .negInt e1 =>
      match evalDirect prog fuel env e1 with
      | .ok (.dvInt n1) => .ok (.dvInt (-n1))
      | .ok _ => .trapType
      | err => err
    | .failWith a => .failAtom a
    | .rangeGuard r e1 =>
      match evalDirect prog fuel env e1 with
      | .ok v => checkValRange (some r) v
      | err => err
    | .callFn fnId args =>
      match lookupFn prog.fns fnId with
      | none => .trapOob
      | some fn =>
        match evalParamsDirect (evalDirect prog fuel) env fn.params args [] with
        | .error err => err
        | .ok frame => evalDirect prog fuel frame fn.body
    | .mkStruct structId supplied =>
      match lookupStruct prog.structs structId with
      | none => .trapOob
      | some sd =>
        match evalFieldsDirect (evalDirect prog fuel) env supplied 0 sd.fields [] with
        | .error err => err
        | .ok fvals => .ok (.dvStruct structId fvals)
    | .interp parts =>
      match evalInterpParts (evalDirect prog fuel) env parts with
      | .error err => err
      | .ok toks => .ok (.dvInterp toks)

/-- Desugared evaluator (structurally recursive on `fuel`): omitted call arguments dispatch
    to synthesized regular parameterized default functions (`lookupParamDefFn`), and omitted
    struct fields dispatch to synthesized zero-arg struct default getters (`lookupStructDefFn`). -/
def evalDesugared (dprog : DesugaredProgram) : Nat → List DefVal → DefExpr → DefOutcome
  | 0, _, _ => .trapFuel
  | fuel + 1, env, e =>
    match e with
    | .lit v => .ok v
    | .paramRef idx =>
      match env[idx]? with
      | some v => .ok v
      | none => .trapOob
    | .addInt e1 e2 =>
      match evalDesugared dprog fuel env e1 with
      | .ok (.dvInt n1) =>
        match evalDesugared dprog fuel env e2 with
        | .ok (.dvInt n2) => .ok (.dvInt (n1 + n2))
        | .ok _ => .trapType
        | err => err
      | .ok _ => .trapType
      | err => err
    | .subInt e1 e2 =>
      match evalDesugared dprog fuel env e1 with
      | .ok (.dvInt n1) =>
        match evalDesugared dprog fuel env e2 with
        | .ok (.dvInt n2) => .ok (.dvInt (n1 - n2))
        | .ok _ => .trapType
        | err => err
      | .ok _ => .trapType
      | err => err
    | .negInt e1 =>
      match evalDesugared dprog fuel env e1 with
      | .ok (.dvInt n1) => .ok (.dvInt (-n1))
      | .ok _ => .trapType
      | err => err
    | .failWith a => .failAtom a
    | .rangeGuard r e1 =>
      match evalDesugared dprog fuel env e1 with
      | .ok v => checkValRange (some r) v
      | err => err
    | .callFn fnId args =>
      match lookupFn dprog.orig.fns fnId with
      | none => .trapOob
      | some fn =>
        match evalParamsDesugared (evalDesugared dprog fuel) dprog.paramDefFns fn.id env 0 fn.params args [] with
        | .error err => err
        | .ok frame => evalDesugared dprog fuel frame fn.body
    | .mkStruct structId supplied =>
      match lookupStruct dprog.orig.structs structId with
      | none => .trapOob
      | some sd =>
        match evalFieldsDesugared (evalDesugared dprog fuel) dprog.structDefFns sd.id env supplied 0 sd.fields [] with
        | .error err => err
        | .ok fvals => .ok (.dvStruct structId fvals)
    | .interp parts =>
      match evalInterpParts (evalDesugared dprog fuel) env parts with
      | .error err => err
      | .ok toks => .ok (.dvInterp toks)

/-- Unique function IDs invariant (enforced by name resolution before lowering). -/
def UniqueFnIds (fns : List FnDecl) : Prop :=
  ∀ f1 f2, f1 ∈ fns → f2 ∈ fns → f1.id = f2.id → f1 = f2

/-- Unique struct IDs invariant. -/
def UniqueStructIds (structs : List StructDecl) : Prop :=
  ∀ s1 s2, s1 ∈ structs → s2 ∈ structs → s1.id = s2.id → s1 = s2

/-- Theorem 20: `rangeGuard` rejects out-of-range integer literals with `trapRange`. -/
theorem rangeGuard_rejects_oob (prog : Program) (fuel : Nat) (env : List DefVal)
    (r : IntRange) (n : Int) (hoob : inRange r n = false) :
    evalDirect prog (fuel + 2) env (.rangeGuard r (.lit (.dvInt n))) = .trapRange := by
  simp [evalDirect, checkValRange, hoob]

/-- Theorem 21: `rangeGuard` preserves in-bounds integer literals. -/
theorem rangeGuard_preserves_in_bounds (prog : Program) (fuel : Nat) (env : List DefVal)
    (r : IntRange) (n : Int) (hin : inRange r n = true) :
    evalDirect prog (fuel + 2) env (.rangeGuard r (.lit (.dvInt n))) = .ok (.dvInt n) := by
  simp [evalDirect, checkValRange, hin]

/-- Theorem 22: `rangeGuard` never swallows failure atoms. -/
theorem rangeGuard_propagates_failure (prog : Program) (fuel : Nat) (env : List DefVal)
    (r : IntRange) (a : AtomId) :
    evalDirect prog (fuel + 2) env (.rangeGuard r (.failWith a)) = .failAtom a := by
  simp [evalDirect]

/-- Theorem 23: Every synthesized struct field default getter has exact `arity = 0`. -/
theorem desugarStructFields_zero_arity (sd : StructDecl) (sfn : SynthesizedStructDefFn)
    (hmem : sfn ∈ desugarStructFields sd) : sfn.arity = 0 := by
  unfold desugarStructFields at hmem
  suffices ∀ (idx : Nat) (fs : List StructFieldSpec),
      sfn ∈ desugarStructFields.go sd idx fs → sfn.arity = 0 from this 0 sd.fields hmem
  intro idx fs
  induction fs generalizing idx with
  | nil => simp [desugarStructFields.go]
  | cons f rest ih =>
    simp only [desugarStructFields.go]
    cases hd : f.defaultExpr with
    | none => exact ih (idx + 1)
    | some e =>
      simp only [List.mem_cons]
      intro h
      cases h with
      | inl heq => subst heq; rfl
      | inr hrest => exact ih (idx + 1) hrest

/-- Theorem 24: Every synthesized parameter default function has exact `arity = paramIdx`
    (receiving only earlier formal parameters `0 .. paramIdx - 1`, never forward references). -/
theorem desugarFnParams_exact_prefix_arity (fn : FnDecl) (dfn : SynthesizedParamDefFn)
    (hmem : dfn ∈ desugarFnParams fn) : dfn.arity = dfn.paramIdx := by
  unfold desugarFnParams at hmem
  suffices ∀ (idx : Nat) (ps : List ParamSpec),
      dfn ∈ desugarFnParams.go fn idx ps → dfn.arity = dfn.paramIdx from this 0 fn.params hmem
  intro idx ps
  induction ps generalizing idx with
  | nil => simp [desugarFnParams.go]
  | cons p rest ih =>
    simp only [desugarFnParams.go]
    cases hd : p.defaultExpr with
    | none => exact ih (idx + 1)
    | some e =>
      simp only [List.mem_cons]
      intro h
      cases h with
      | inl heq => subst heq; rfl
      | inr hrest => exact ih (idx + 1) hrest

/-- Helper: every entry emitted by `desugarFnParams.go fn startIdx ps` has `ownerFnId = fn.id`
    and `paramIdx ≥ startIdx`. -/
theorem desugarFnParams_go_bounds (fn : FnDecl) (startIdx : Nat) (ps : List ParamSpec)
    {dfn : SynthesizedParamDefFn} (hmem : dfn ∈ desugarFnParams.go fn startIdx ps) :
    dfn.ownerFnId = fn.id ∧ startIdx ≤ dfn.paramIdx := by
  induction ps generalizing startIdx with
  | nil => simp [desugarFnParams.go] at hmem
  | cons p rest ih =>
    simp only [desugarFnParams.go] at hmem
    cases hd : p.defaultExpr with
    | none =>
      simp only [hd] at hmem
      have ⟨h1, h2⟩ := ih (startIdx + 1) hmem
      exact ⟨h1, Nat.le_of_succ_le h2⟩
    | some e =>
      simp only [hd, List.mem_cons] at hmem
      cases hmem with
      | inl heq => subst heq; exact ⟨rfl, Nat.le_refl _⟩
      | inr hrest =>
        have ⟨h1, h2⟩ := ih (startIdx + 1) hrest
        exact ⟨h1, Nat.le_of_succ_le h2⟩

/-- Helper: `find?` on `desugarFnParams.go` with `target < startIdx` returns `none`. -/
theorem find_desugarFnParams_go_lt (fn : FnDecl) (startIdx target : Nat) (ps : List ParamSpec)
    (hlt : target < startIdx) :
    (desugarFnParams.go fn startIdx ps).find?
      (fun d => d.ownerFnId == fn.id && d.paramIdx == target) = none := by
  rw [List.find?_eq_none]
  intro d hd
  have ⟨_, hge⟩ := desugarFnParams_go_bounds fn startIdx ps hd
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro _ heq
  omega

/-- Helper: exact lookup in `desugarFnParams.go fn startIdx ps` at index `startIdx + k`. -/
theorem find_desugarFnParams_go_exact (fn : FnDecl) (startIdx k : Nat) (ps : List ParamSpec) :
    (desugarFnParams.go fn startIdx ps).find?
      (fun d => d.ownerFnId == fn.id && d.paramIdx == startIdx + k) =
    match ps[k]? with
    | none => none
    | some p =>
      match p.defaultExpr with
      | none => none
      | some e =>
        some { ownerFnId := fn.id
               paramIdx := startIdx + k
               fnName := "__def_" ++ toString fn.id ++ "__" ++ toString (startIdx + k)
               arity := startIdx + k
               rangeOpt := p.rangeOpt
               body := wrapRangeOpt p.rangeOpt e
               allowedAtoms := fn.allowedAtoms } := by
  induction ps generalizing startIdx k with
  | nil => simp [desugarFnParams.go]
  | cons p rest ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem?_cons_zero, desugarFnParams.go]
      cases hd : p.defaultExpr with
      | none =>
        exact find_desugarFnParams_go_lt fn (startIdx + 1) startIdx rest (Nat.lt_succ_self startIdx)
      | some e =>
        simp
    | succ k' =>
      have hidx : startIdx + (k' + 1) = (startIdx + 1) + k' := by omega
      simp only [List.getElem?_cons_succ, desugarFnParams.go]
      cases hd : p.defaultExpr with
      | none =>
        rw [hidx]
        exact ih (startIdx + 1) k'
      | some e =>
        have hne : (startIdx == startIdx + (k' + 1)) = false := by
          simp only [beq_eq_false_iff_ne]
          omega
        simp only [List.find?_cons, beq_self_eq_true, hne, Bool.and_false]
        rw [hidx]
        exact ih (startIdx + 1) k'

/-- Helper: `find?` over `flatMap` skips non-matching functions when `fn.id` is unique. -/
theorem find_desugarFnParams_other (f : FnDecl) (fnId idx : Nat) (hne : f.id ≠ fnId) :
    (desugarFnParams f).find? (fun d => d.ownerFnId == fnId && d.paramIdx == idx) = none := by
  rw [List.find?_eq_none]
  intro d hd
  have ⟨hid, _⟩ := desugarFnParams_go_bounds f 0 f.params hd
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro heq _
  exact hne (hid.symm.trans heq)

/-- Helper: `List.find?` over `xs ++ ys`. -/
theorem find_append_eq {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).find? p = match xs.find? p with | some a => some a | none => ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p x with
    | true => rfl
    | false => exact ih

/-- Theorem 25 (Parameterized Default-Function Lookup Completeness):
    Under `UniqueFnIds prog.fns`, looking up `(fn.id, k)` in `(desugarProgram prog).paramDefFns`
    recovers the exact synthesized default function for `fn.params[k]?`. -/
theorem lookupParamDefFn_desugarProgram (prog : Program) (huniq : UniqueFnIds prog.fns)
    {fn : FnDecl} (hfn : fn ∈ prog.fns) (k : Nat) :
    lookupParamDefFn (desugarProgram prog).paramDefFns fn.id k =
    match fn.params[k]? with
    | none => none
    | some p =>
      match p.defaultExpr with
      | none => none
      | some e =>
        some { ownerFnId := fn.id
               paramIdx := k
               fnName := "__def_" ++ toString fn.id ++ "__" ++ toString k
               arity := k
               rangeOpt := p.rangeOpt
               body := wrapRangeOpt p.rangeOpt e
               allowedAtoms := fn.allowedAtoms } := by
  unfold lookupParamDefFn desugarProgram
  dsimp only
  suffices ∀ (fs : List FnDecl),
      (∀ f1 f2, f1 ∈ fs → f2 ∈ fs → f1.id = f2.id → f1 = f2) →
      fn ∈ fs →
      (fs.flatMap desugarFnParams).find? (fun d => d.ownerFnId == fn.id && d.paramIdx == k) =
      (desugarFnParams fn).find? (fun d => d.ownerFnId == fn.id && d.paramIdx == k) by
    rw [this prog.fns huniq hfn]
    simpa [desugarFnParams] using find_desugarFnParams_go_exact fn 0 k fn.params
  intro fs
  induction fs with
  | nil => intro _ hmem; cases hmem
  | cons f rest ih =>
    intro hu hmem
    simp only [List.flatMap_cons]
    rw [find_append_eq]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      cases hfind : (desugarFnParams fn).find? (fun d => d.ownerFnId == fn.id && d.paramIdx == k) with
      | some a => rfl
      | none =>
        dsimp only
        rw [List.find?_eq_none]
        intro d hd
        rw [List.mem_flatMap] at hd
        rcases hd with ⟨f', hf', hd'⟩
        have ⟨hid, _⟩ := desugarFnParams_go_bounds f' 0 f'.params hd'
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hid2 hidx2
        have hfeq : f' = fn := hu f' fn (List.mem_cons_of_mem fn hf') (List.mem_cons_self ..) (hid.symm.trans hid2)
        subst hfeq
        have hnone := List.find?_eq_none.mp hfind d hd'
        simp [hid2, hidx2] at hnone
    | inr hrest =>
      by_cases hid : f.id = fn.id
      · have hfeq : f = fn := hu f fn (List.mem_cons_self ..) (List.mem_cons_of_mem f hrest) hid
        rw [hfeq]
        cases hfind : (desugarFnParams fn).find? (fun d => d.ownerFnId == fn.id && d.paramIdx == k) with
        | some a => rfl
        | none =>
          have hu' : ∀ f1 f2, f1 ∈ rest → f2 ∈ rest → f1.id = f2.id → f1 = f2 :=
            fun f1 f2 h1 h2 => hu f1 f2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
          dsimp only
          rw [ih hu' hrest, hfind]
      · rw [find_desugarFnParams_other f fn.id k hid]
        have hu' : ∀ f1 f2, f1 ∈ rest → f2 ∈ rest → f1.id = f2.id → f1 = f2 :=
          fun f1 f2 h1 h2 => hu f1 f2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
        exact ih hu' hrest

/-- Helper: bounds on `desugarStructFields.go`. -/
theorem desugarStructFields_go_bounds (sd : StructDecl) (startIdx : Nat) (fs : List StructFieldSpec)
    {sfn : SynthesizedStructDefFn} (hmem : sfn ∈ desugarStructFields.go sd startIdx fs) :
    sfn.ownerStructId = sd.id ∧ startIdx ≤ sfn.fieldIdx := by
  induction fs generalizing startIdx with
  | nil => simp [desugarStructFields.go] at hmem
  | cons f rest ih =>
    simp only [desugarStructFields.go] at hmem
    cases hd : f.defaultExpr with
    | none =>
      simp only [hd] at hmem
      have ⟨h1, h2⟩ := ih (startIdx + 1) hmem
      exact ⟨h1, Nat.le_of_succ_le h2⟩
    | some e =>
      simp only [hd, List.mem_cons] at hmem
      cases hmem with
      | inl heq => subst heq; exact ⟨rfl, Nat.le_refl _⟩
      | inr hrest =>
        have ⟨h1, h2⟩ := ih (startIdx + 1) hrest
        exact ⟨h1, Nat.le_of_succ_le h2⟩

/-- Helper: `find?` on `desugarStructFields.go` with `target < startIdx` returns `none`. -/
theorem find_desugarStructFields_go_lt (sd : StructDecl) (startIdx target : Nat)
    (fs : List StructFieldSpec) (hlt : target < startIdx) :
    (desugarStructFields.go sd startIdx fs).find?
      (fun d => d.ownerStructId == sd.id && d.fieldIdx == target) = none := by
  rw [List.find?_eq_none]
  intro d hd
  have ⟨_, hge⟩ := desugarStructFields_go_bounds sd startIdx fs hd
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro _ heq
  omega

/-- Helper: exact lookup in `desugarStructFields.go sd startIdx fs` at index `startIdx + k`. -/
theorem find_desugarStructFields_go_exact (sd : StructDecl) (startIdx k : Nat)
    (fs : List StructFieldSpec) :
    (desugarStructFields.go sd startIdx fs).find?
      (fun d => d.ownerStructId == sd.id && d.fieldIdx == startIdx + k) =
    match fs[k]? with
    | none => none
    | some f =>
      match f.defaultExpr with
      | none => none
      | some e =>
        some { ownerStructId := sd.id
               fieldIdx := startIdx + k
               fnName := "__sdef_" ++ sd.name ++ "__" ++ f.name
               arity := 0
               rangeOpt := f.rangeOpt
               body := wrapRangeOpt f.rangeOpt e } := by
  induction fs generalizing startIdx k with
  | nil => simp [desugarStructFields.go]
  | cons f rest ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem?_cons_zero, desugarStructFields.go]
      cases hd : f.defaultExpr with
      | none =>
        exact find_desugarStructFields_go_lt sd (startIdx + 1) startIdx rest (Nat.lt_succ_self startIdx)
      | some e => simp
    | succ k' =>
      have hidx : startIdx + (k' + 1) = (startIdx + 1) + k' := by omega
      simp only [List.getElem?_cons_succ, desugarStructFields.go]
      cases hd : f.defaultExpr with
      | none =>
        rw [hidx]
        exact ih (startIdx + 1) k'
      | some e =>
        have hne : (startIdx == startIdx + (k' + 1)) = false := by
          simp only [beq_eq_false_iff_ne]
          omega
        simp only [List.find?_cons, beq_self_eq_true, hne, Bool.and_false]
        rw [hidx]
        exact ih (startIdx + 1) k'

/-- Helper: `find?` over `desugarStructFields` skips structs with a different ID. -/
theorem find_desugarStructFields_other (s : StructDecl) (sid idx : Nat) (hne : s.id ≠ sid) :
    (desugarStructFields s).find? (fun d => d.ownerStructId == sid && d.fieldIdx == idx) = none := by
  rw [List.find?_eq_none]
  intro d hd
  have ⟨hid, _⟩ := desugarStructFields_go_bounds s 0 s.fields hd
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro heq _
  exact hne (hid.symm.trans heq)

/-- Theorem 26 (Struct Field Default-Getter Lookup Completeness):
    Under `UniqueStructIds prog.structs`, looking up `(sd.id, k)` in
    `(desugarProgram prog).structDefFns` recovers the exact zero-arg getter for `sd.fields[k]?`. -/
theorem lookupStructDefFn_desugarProgram (prog : Program) (huniq : UniqueStructIds prog.structs)
    {sd : StructDecl} (hsd : sd ∈ prog.structs) (k : Nat) :
    lookupStructDefFn (desugarProgram prog).structDefFns sd.id k =
    match sd.fields[k]? with
    | none => none
    | some f =>
      match f.defaultExpr with
      | none => none
      | some e =>
        some { ownerStructId := sd.id
               fieldIdx := k
               fnName := "__sdef_" ++ sd.name ++ "__" ++ f.name
               arity := 0
               rangeOpt := f.rangeOpt
               body := wrapRangeOpt f.rangeOpt e } := by
  unfold lookupStructDefFn desugarProgram
  dsimp only
  suffices ∀ (ss : List StructDecl),
      (∀ s1 s2, s1 ∈ ss → s2 ∈ ss → s1.id = s2.id → s1 = s2) →
      sd ∈ ss →
      (ss.flatMap desugarStructFields).find? (fun d => d.ownerStructId == sd.id && d.fieldIdx == k) =
      (desugarStructFields sd).find? (fun d => d.ownerStructId == sd.id && d.fieldIdx == k) by
    rw [this prog.structs huniq hsd]
    simpa [desugarStructFields] using find_desugarStructFields_go_exact sd 0 k sd.fields
  intro ss
  induction ss with
  | nil => intro _ hmem; cases hmem
  | cons s rest ih =>
    intro hu hmem
    simp only [List.flatMap_cons]
    rw [find_append_eq]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      cases hfind : (desugarStructFields sd).find? (fun d => d.ownerStructId == sd.id && d.fieldIdx == k) with
      | some a => rfl
      | none =>
        dsimp only
        rw [List.find?_eq_none]
        intro d hd
        rw [List.mem_flatMap] at hd
        rcases hd with ⟨s', hs', hd'⟩
        have ⟨hid, _⟩ := desugarStructFields_go_bounds s' 0 s'.fields hd'
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hid2 hidx2
        have hseq : s' = sd := hu s' sd (List.mem_cons_of_mem sd hs') (List.mem_cons_self ..) (hid.symm.trans hid2)
        subst hseq
        have hnone := List.find?_eq_none.mp hfind d hd'
        simp [hid2, hidx2] at hnone
    | inr hrest =>
      by_cases hid : s.id = sd.id
      · have hseq : s = sd := hu s sd (List.mem_cons_self ..) (List.mem_cons_of_mem s hrest) hid
        rw [hseq]
        cases hfind : (desugarStructFields sd).find? (fun d => d.ownerStructId == sd.id && d.fieldIdx == k) with
        | some a => rfl
        | none =>
          have hu' : ∀ s1 s2, s1 ∈ rest → s2 ∈ rest → s1.id = s2.id → s1 = s2 :=
            fun s1 s2 h1 h2 => hu s1 s2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
          dsimp only
          rw [ih hu' hrest, hfind]
      · rw [find_desugarStructFields_other s sd.id k hid]
        have hu' : ∀ s1 s2, s1 ∈ rest → s2 ∈ rest → s1.id = s2.id → s1 = s2 :=
          fun s1 s2 h1 h2 => hu s1 s2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
        exact ih hu' hrest

/-- Helper: unwrapping `wrapRangeOpt` recovers the exact underlying default expression `e`. -/
theorem unwrap_wrapRangeOpt (ropt : Option IntRange) (e : DefExpr) :
    (match ropt, wrapRangeOpt ropt e with
     | some _, .rangeGuard _ rawE => rawE
     | _, rawE => rawE) = e := by
  cases ropt <;> rfl

/-- Helper: `lookupFn` returns a member of `fns`. -/
theorem lookupFn_mem {fns : List FnDecl} {fnId : Nat} {fn : FnDecl}
    (h : lookupFn fns fnId = some fn) : fn ∈ fns :=
  List.mem_of_find?_eq_some h

/-- Helper: `lookupStruct` returns a member of `structs`. -/
theorem lookupStruct_mem {structs : List StructDecl} {sid : Nat} {sd : StructDecl}
    (h : lookupStruct structs sid = some sd) : sd ∈ structs :=
  List.mem_of_find?_eq_some h

/-- Helper: `drop` element alignment lemma `xs.drop idx = x :: rest → xs[idx]? = some x`. -/
theorem getElem?_of_drop_eq_cons {α : Type} (xs : List α) (idx : Nat) (x : α) (rest : List α)
    (h : xs.drop idx = x :: rest) : xs[idx]? = some x := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.drop_zero, List.cons.injEq] at h
      simp [h.1]
    | succ i =>
      simp only [List.drop_succ_cons] at h
      simpa using ih i h

/-- Helper: `xs.drop idx = x :: rest → xs.drop (idx + 1) = rest`. -/
theorem drop_succ_of_drop_eq_cons {α : Type} (xs : List α) (idx : Nat) (x : α) (rest : List α)
    (h : xs.drop idx = x :: rest) : xs.drop (idx + 1) = rest := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.drop_zero, List.cons.injEq] at h
      simp [h.2]
    | succ i =>
      simp only [List.drop_succ_cons] at h ⊢
      exact ih i h

/-- Helper: `evalInterpParts` is extensional in its recursive evaluator `evalRec`. -/
theorem evalInterpParts_ext {ev1 ev2 : List DefVal → DefExpr → DefOutcome}
    (heq : ∀ env e, ev1 env e = ev2 env e) (env : List DefVal)
    (parts : List (String ⊕ (FormatKind × DefExpr))) :
    evalInterpParts ev1 env parts = evalInterpParts ev2 env parts := by
  induction parts with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | inl s => simp only [evalInterpParts, ih]
    | inr pair =>
      rcases pair with ⟨fk, he⟩
      simp only [evalInterpParts, heq env he, ih]

/-- Helper: `evalParamsDesugared` matches `evalParamsDirect` when evaluators agree. -/
theorem evalParamsDesugared_eq_direct (prog : Program) (hfnU : UniqueFnIds prog.fns)
    {fn : FnDecl} (hmem : fn ∈ prog.fns)
    {ev1 ev2 : List DefVal → DefExpr → DefOutcome}
    (heq : ∀ env e, ev1 env e = ev2 env e)
    (env : List DefVal) (idx : Nat) (ps : List ParamSpec)
    (as_ : List (Option DefExpr)) (accRev : List DefVal)
    (hdrop : fn.params.drop idx = ps) :
    evalParamsDesugared ev1 (desugarProgram prog).paramDefFns fn.id env idx ps as_ accRev =
    evalParamsDirect ev2 env ps as_ accRev := by
  induction ps generalizing idx as_ accRev with
  | nil =>
    cases as_ <;> rfl
  | cons p prest ihp =>
    cases as_ with
    | nil => rfl
    | cons aopt arest =>
      simp only [evalParamsDesugared, evalParamsDirect]
      have hget : fn.params[idx]? = some p := getElem?_of_drop_eq_cons fn.params idx p prest hdrop
      have hdrop' : fn.params.drop (idx + 1) = prest := drop_succ_of_drop_eq_cons fn.params idx p prest hdrop
      have harg :
          (match aopt with
           | some argExpr =>
             match ev1 env argExpr with
             | .ok v => checkValRange p.rangeOpt v
             | err => err
           | none =>
             match lookupParamDefFn (desugarProgram prog).paramDefFns fn.id idx with
             | none => .trapOob
             | some dfn =>
               let innerE := match dfn.rangeOpt, dfn.body with
                 | some _, .rangeGuard _ rawE => rawE
                 | _, rawE => rawE
               invokeDefFnBody ev1 dfn.rangeOpt innerE accRev.reverse)
          =
          (match aopt with
           | some argExpr =>
             match ev2 env argExpr with
             | .ok v => checkValRange p.rangeOpt v
             | err => err
           | none =>
             match p.defaultExpr with
             | none => .trapOob
             | some defE =>
               match ev2 accRev.reverse defE with
               | .ok v => checkValRange p.rangeOpt v
               | err => err) := by
        cases aopt with
        | some argExpr =>
          dsimp only
          rw [heq env argExpr]
        | none =>
          dsimp only
          rw [lookupParamDefFn_desugarProgram prog hfnU hmem idx, hget]
          dsimp only
          cases hd : p.defaultExpr with
          | none => rfl
          | some defE =>
            dsimp only [invokeDefFnBody]
            rw [unwrap_wrapRangeOpt p.rangeOpt defE, heq accRev.reverse defE]
      rw [harg]
      cases
          (match aopt with
           | some argExpr =>
             match ev2 env argExpr with
             | .ok v => checkValRange p.rangeOpt v
             | err => err
           | none =>
             match p.defaultExpr with
             | none => .trapOob
             | some defE =>
               match ev2 accRev.reverse defE with
               | .ok v => checkValRange p.rangeOpt v
               | err => err) with
      | ok v => exact ihp (idx + 1) arest (v :: accRev) hdrop'
      | failAtom _ => rfl
      | trapRange => rfl
      | trapOob => rfl
      | trapType => rfl
      | trapFuel => rfl

/-- Helper: `evalFieldsDesugared` matches `evalFieldsDirect` when evaluators agree. -/
theorem evalFieldsDesugared_eq_direct (prog : Program) (hstU : UniqueStructIds prog.structs)
    {sd : StructDecl} (hmem : sd ∈ prog.structs)
    {ev1 ev2 : List DefVal → DefExpr → DefOutcome}
    (heq : ∀ env e, ev1 env e = ev2 env e)
    (env : List DefVal) (supplied : List (Nat × DefExpr))
    (idx : Nat) (fs : List StructFieldSpec) (accRev : List DefVal)
    (hdrop : sd.fields.drop idx = fs) :
    evalFieldsDesugared ev1 (desugarProgram prog).structDefFns sd.id env supplied idx fs accRev =
    evalFieldsDirect ev2 env supplied idx fs accRev := by
  induction fs generalizing idx accRev with
  | nil => rfl
  | cons fld frest ihf =>
    simp only [evalFieldsDesugared, evalFieldsDirect]
    have hget : sd.fields[idx]? = some fld := getElem?_of_drop_eq_cons sd.fields idx fld frest hdrop
    have hdrop' : sd.fields.drop (idx + 1) = frest := drop_succ_of_drop_eq_cons sd.fields idx fld frest hdrop
    have hfld :
        (match lookupSuppliedField supplied idx with
         | some supExpr =>
           match ev1 env supExpr with
           | .ok v => checkValRange fld.rangeOpt v
           | err => err
         | none =>
           match lookupStructDefFn (desugarProgram prog).structDefFns sd.id idx with
           | none => .trapOob
           | some sfn =>
             let innerE := match sfn.rangeOpt, sfn.body with
               | some _, .rangeGuard _ rawE => rawE
               | _, rawE => rawE
             invokeDefFnBody ev1 sfn.rangeOpt innerE [])
        =
        (match lookupSuppliedField supplied idx with
         | some supExpr =>
           match ev2 env supExpr with
           | .ok v => checkValRange fld.rangeOpt v
           | err => err
         | none =>
           match fld.defaultExpr with
           | none => .trapOob
           | some defE =>
             match ev2 [] defE with
             | .ok v => checkValRange fld.rangeOpt v
             | err => err) := by
      cases hsup : lookupSuppliedField supplied idx with
      | some supExpr =>
        dsimp only
        rw [heq env supExpr]
      | none =>
        dsimp only
        rw [lookupStructDefFn_desugarProgram prog hstU hmem idx, hget]
        dsimp only
        cases hd : fld.defaultExpr with
        | none => rfl
        | some defE =>
          dsimp only [invokeDefFnBody]
          rw [unwrap_wrapRangeOpt fld.rangeOpt defE, heq [] defE]
    rw [hfld]
    cases
        (match lookupSuppliedField supplied idx with
         | some supExpr =>
           match ev2 env supExpr with
           | .ok v => checkValRange fld.rangeOpt v
           | err => err
         | none =>
           match fld.defaultExpr with
           | none => .trapOob
           | some defE =>
             match ev2 [] defE with
             | .ok v => checkValRange fld.rangeOpt v
             | err => err) with
    | ok v => exact ihf (idx + 1) (v :: accRev) hdrop'
    | failAtom _ => rfl
    | trapRange => rfl
    | trapOob => rfl
    | trapType => rfl
    | trapFuel => rfl

/-- Theorem 27 (Main S41 Full Semantic Equivalence Theorem):
    For every program with unique function/struct IDs, every fuel budget `fuel`,
    every lexical environment `env`, and every expression `e` (including nested default
    calls, struct constructors with omitted default fields, range guards, failure atoms,
    and C50 interpolations), desugared regular default-function execution produces the
    EXACT same `DefOutcome` as direct default-expression evaluation. -/
theorem evalDesugared_eq_evalDirect (prog : Program)
    (hfnU : UniqueFnIds prog.fns) (hstU : UniqueStructIds prog.structs)
    (fuel : Nat) :
    ∀ (env : List DefVal) (e : DefExpr),
      evalDesugared (desugarProgram prog) fuel env e = evalDirect prog fuel env e := by
  induction fuel with
  | zero =>
    intro env e
    rfl
  | succ f ih =>
    intro env e
    cases e with
    | lit v => rfl
    | paramRef idx => rfl
    | addInt e1 e2 =>
      simp only [evalDesugared, evalDirect, ih]
    | subInt e1 e2 =>
      simp only [evalDesugared, evalDirect, ih]
    | negInt e1 =>
      simp only [evalDesugared, evalDirect, ih]
    | failWith a => rfl
    | rangeGuard r e1 =>
      simp only [evalDesugared, evalDirect, ih]
    | callFn fnId args =>
      simp only [evalDesugared, evalDirect]
      have horig : (desugarProgram prog).orig = prog := rfl
      rw [horig]
      cases hlu : lookupFn prog.fns fnId with
      | none => rfl
      | some fn =>
        have hmem : fn ∈ prog.fns := lookupFn_mem hlu
        have h0 := evalParamsDesugared_eq_direct prog hfnU hmem ih env 0 fn.params args [] (by simp)
        dsimp only
        rw [h0]
        cases evalParamsDirect (evalDirect prog f) env fn.params args [] with
        | error err => rfl
        | ok frame => exact ih frame fn.body
    | mkStruct structId supplied =>
      simp only [evalDesugared, evalDirect]
      have horig : (desugarProgram prog).orig = prog := rfl
      rw [horig]
      cases hlu : lookupStruct prog.structs structId with
      | none => rfl
      | some sd =>
        have hmem : sd ∈ prog.structs := lookupStruct_mem hlu
        have h0 := evalFieldsDesugared_eq_direct prog hstU hmem ih env supplied 0 sd.fields [] (by simp)
        dsimp only
        rw [h0]
    | interp parts =>
      simp only [evalDesugared, evalDirect]
      rw [evalInterpParts_ext ih env parts]

/-- Theorem 28 (Failure-Atom Preservation under S41 Desugaring):
    No failure atom raised by a default expression or nested default call is ever
    swallowed or altered by desugaring into regular parameterized default functions. -/
theorem desugar_preserves_failure_atoms (prog : Program)
    (hfnU : UniqueFnIds prog.fns) (hstU : UniqueStructIds prog.structs)
    (fuel : Nat) (env : List DefVal) (e : DefExpr) (a : AtomId)
    (hfail : evalDirect prog fuel env e = .failAtom a) :
    evalDesugared (desugarProgram prog) fuel env e = .failAtom a := by
  rw [evalDesugared_eq_evalDirect prog hfnU hstU fuel env e, hfail]

/-- Theorem 29 (Range-Check Trap Preservation under S41 Desugaring):
    Any out-of-range parameter or struct field default traps identically before and after
    desugaring (zero silent range-check bypass). -/
theorem desugar_preserves_range_traps (prog : Program)
    (hfnU : UniqueFnIds prog.fns) (hstU : UniqueStructIds prog.structs)
    (fuel : Nat) (env : List DefVal) (e : DefExpr)
    (htrap : evalDirect prog fuel env e = .trapRange) :
    evalDesugared (desugarProgram prog) fuel env e = .trapRange := by
  rw [evalDesugared_eq_evalDirect prog hfnU hstU fuel env e, htrap]

/-- Theorem 30 (Supplied Struct Field Precedence):
    When a struct field is explicitly supplied at a constructor call site, `lookupSuppliedField`
    returns the supplied expression rather than falling back to the synthesized default getter. -/
theorem struct_supplied_field_precedence (idx : Nat) (supE : DefExpr)
    (rest : List (Nat × DefExpr)) :
    lookupSuppliedField ((idx, supE) :: rest) idx = some supE := by
  simp [lookupSuppliedField]

/-- Theorem 31 (Struct Omitted Field Default Preservation):
    Evaluating a single-field struct with an omitted defaulted field via `evalDesugared`
    yields the exact range-checked result of its synthesized zero-arg getter. -/
theorem struct_omitted_field_invokes_getter (sd : StructDecl) (fld : StructFieldSpec)
    (defE : DefExpr) (prog : Program) (hfnU : UniqueFnIds prog.fns)
    (hstU : UniqueStructIds prog.structs) (fuel : Nat) (env : List DefVal)
    (hlu : lookupStruct prog.structs sd.id = some sd)
    (hflds : sd.fields = [fld]) (hdef : fld.defaultExpr = some defE) :
    evalDesugared (desugarProgram prog) (fuel + 1) env (.mkStruct sd.id []) =
      match evalDirect prog fuel [] defE with
      | .ok v =>
        match checkValRange fld.rangeOpt v with
        | .ok v' => .ok (.dvStruct sd.id [v'])
        | err => err
      | err => err := by
  rw [evalDesugared_eq_evalDirect prog hfnU hstU (fuel + 1) env (.mkStruct sd.id [])]
  simp only [evalDirect, hlu, hflds, evalFieldsDirect, lookupSuppliedField, List.find?_nil,
    Option.map_none, hdef]
  cases evalDirect prog fuel [] defE with
  | ok v =>
    dsimp only
    cases checkValRange fld.rangeOpt v <;> rfl
  | failAtom _ => rfl
  | trapRange => rfl
  | trapOob => rfl
  | trapType => rfl
  | trapFuel => rfl

/-- Theorem 32 (Nested Default Call Equivalence Corollary):
    A function call whose default argument itself invokes another function with omitted
    default arguments evaluates identically under `evalDesugared` and `evalDirect`. -/
theorem nested_default_call_equiv (prog : Program)
    (hfnU : UniqueFnIds prog.fns) (hstU : UniqueStructIds prog.structs)
    (fuel : Nat) (env : List DefVal) (outerFnId : Nat) (args : List (Option DefExpr)) :
    evalDesugared (desugarProgram prog) fuel env (.callFn outerFnId args) =
    evalDirect prog fuel env (.callFn outerFnId args) :=
  evalDesugared_eq_evalDirect prog hfnU hstU fuel env (.callFn outerFnId args)


/-! ## Section 4: Honest Interpreter `EvalSummary` Semantics & Parity (E25) -/

/-- Execution engine identity for `EvalSummary` (mirrors `zed/selfhost/zedc_full/full_pipeline.zed`). -/
inductive EvalEngine where
  | interp
  | zirDriver
  deriving DecidableEq, Repr

/-- Canonical engine string reported in `EvalSummary.engine`. -/
def engineTag : EvalEngine → String
  | .interp => "interp"
  | .zirDriver => "zir_driver"

/-- Content-addressed trace commitment binding entry module, elaboration completeness,
    execution engine, and evaluated result (mirrors `pb.hash_eval_workspace_trace`). -/
structure TraceCommit where
  entryMod : String
  elabComplete : Bool
  engine : EvalEngine
  result : Int
  deriving DecidableEq, Repr

/-- Honest `EvalSummary` record produced by `evaluate_full_workspace_checked` and
    `eval_verified_graph_i64` (`CLAUDE_AUDIT` E25). -/
structure EvalSummary where
  result : Int
  commit : TraceCommit
  engine : EvalEngine
  liveObjects : Nat
  deriving DecidableEq, Repr

/-- Fail-closed Perceus zero-leak gate (`check_zero_leaks`). -/
def checkZeroLeaks (liveAfter : Nat) : Except DiagCode Unit :=
  if liveAfter == 0 then .ok () else .error .eLeakDetected

/-- Extracts the integer result of `main()`, matching `full_pipeline.zed`:
    `#vInt(n) -> n`, `#vBool(b) -> if b then 1 else 0`, all other values rejected. -/
def extractMainInt : DefVal → Except DiagCode Int
  | .dvInt n => .ok n
  | .dvBool b => .ok (if b then 1 else 0)
  | _ => .error .eInvalidMainRet

/-- Builds an honest `EvalSummary` from an evaluated `main()` value and post-run live count. -/
def buildEvalSummary (entryMod : String) (elabComplete : Bool) (eng : EvalEngine)
    (val : DefVal) (liveAfter : Nat) : Except DiagCode EvalSummary :=
  match checkZeroLeaks liveAfter with
  | .error e => .error e
  | .ok () =>
    match extractMainInt val with
    | .error e => .error e
    | .ok n =>
      .ok { result := n
            commit := { entryMod := entryMod, elabComplete := elabComplete, engine := eng, result := n }
            engine := eng
            liveObjects := 0 }

/-- Runs a full workspace evaluation under a chosen engine (`interp` = direct `ws_eval`,
    `zirDriver` = desugared default-function pipeline) and produces an honest `EvalSummary`. -/
def runPipelineSummary (prog : Program) (entryMod : String) (elabComplete : Bool)
    (eng : EvalEngine) (fuel : Nat) (mainExpr : DefExpr) (liveAfter : Nat) :
    Except DiagCode EvalSummary :=
  let out :=
    match eng with
    | .interp => evalDirect prog fuel [] mainExpr
    | .zirDriver => evalDesugared (desugarProgram prog) fuel [] mainExpr
  match out with
  | .ok v => buildEvalSummary entryMod elabComplete eng v liveAfter
  | .failAtom _ => .error .eUnhandledFailure
  | .trapRange => .error .eRangeViolation
  | .trapOob => .error .eInvalidMainRet
  | .trapType => .error .eTypeMismatch
  | .trapFuel => .error .eInvalidMainRet

/-- Theorem 33: `engineTag` is strictly injective (`"interp" ≠ "zir_driver"`). -/
theorem engineTag_injective {e1 e2 : EvalEngine} (h : engineTag e1 = engineTag e2) : e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [engineTag] at h ⊢

/-- Theorem 34: Any non-zero Perceus live-object count fails closed with `E_LEAK_DETECTED`. -/
theorem buildEvalSummary_rejects_leaks (entryMod : String) (elabComplete : Bool)
    (eng : EvalEngine) (val : DefVal) {liveAfter : Nat} (hle : liveAfter > 0) :
    buildEvalSummary entryMod elabComplete eng val liveAfter = .error .eLeakDetected := by
  unfold buildEvalSummary checkZeroLeaks
  have hne : (liveAfter == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [hne]

/-- Theorem 35: Every accepted `EvalSummary` certifies both `liveAfter = 0` and `liveObjects = 0`. -/
theorem buildEvalSummary_ok_zero_leaks {entryMod : String} {elabComplete : Bool}
    {eng : EvalEngine} {val : DefVal} {liveAfter : Nat} {s : EvalSummary}
    (h : buildEvalSummary entryMod elabComplete eng val liveAfter = .ok s) :
    liveAfter = 0 ∧ s.liveObjects = 0 := by
  unfold buildEvalSummary checkZeroLeaks at h
  cases hzero : (liveAfter == 0) with
  | false => simp [hzero] at h
  | true =>
    simp only [hzero, ite_true] at h
    cases hex : extractMainInt val with
    | error e => simp [hex] at h
    | ok n =>
      simp only [hex, Except.ok.injEq] at h
      subst h
      exact ⟨beq_iff_eq.mp hzero, rfl⟩

/-- Theorem 36 (Honest Engine Tagging — E25):
    `buildEvalSummary` always records the exact executing engine in both `s.engine` and
    `s.commit.engine` (never spoofing `"zir_driver"` when executed by `"interp"`). -/
theorem buildEvalSummary_honest_engine {entryMod : String} {elabComplete : Bool}
    {eng : EvalEngine} {val : DefVal} {liveAfter : Nat} {s : EvalSummary}
    (h : buildEvalSummary entryMod elabComplete eng val liveAfter = .ok s) :
    s.engine = eng ∧ s.commit.engine = eng ∧ engineTag s.engine = engineTag eng := by
  unfold buildEvalSummary checkZeroLeaks at h
  cases hzero : (liveAfter == 0) with
  | false => simp [hzero] at h
  | true =>
    simp only [hzero, ite_true] at h
    cases hex : extractMainInt val with
    | error e => simp [hex] at h
    | ok n =>
      simp only [hex, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl⟩

/-- Theorem 37: Non-int/non-bool `main()` values (`dvStr`, `dvF64`, `dvStruct`, `dvInterp`)
    are rejected fail-closed with `E_INVALID_MAIN_RET`. -/
theorem buildEvalSummary_rejects_non_int_bool (entryMod : String) (elabComplete : Bool)
    (eng : EvalEngine) (val : DefVal)
    (hnot : (∀ n, val ≠ .dvInt n) ∧ (∀ b, val ≠ .dvBool b)) :
    buildEvalSummary entryMod elabComplete eng val 0 = .error .eInvalidMainRet := by
  cases val with
  | dvInt n => exact False.elim (hnot.1 n rfl)
  | dvBool b => exact False.elim (hnot.2 b rfl)
  | dvStr _ => rfl
  | dvF64 _ => rfl
  | dvStruct _ _ => rfl
  | dvInterp _ => rfl

/-- Theorem 38: `dvBool` encodes faithfully to `1` (`true`) and `0` (`false`) in `EvalSummary`. -/
theorem buildEvalSummary_bool_encoding (entryMod : String) (elabComplete : Bool)
    (eng : EvalEngine) (b : Bool) :
    ∃ s, buildEvalSummary entryMod elabComplete eng (.dvBool b) 0 = .ok s ∧
      s.result = (if b then 1 else 0) := by
  refine ⟨_, rfl, rfl⟩

/-- Theorem 39: Trace commitment injectivity — equal `commit` fields guarantee identical
    `entryMod`, `elabComplete`, `engine`, and `result`. -/
theorem traceCommit_binds_all {s1 s2 : EvalSummary}
    (h1 : s1.commit.engine = s1.engine ∧ s1.commit.result = s1.result)
    (h2 : s2.commit.engine = s2.engine ∧ s2.commit.result = s2.result)
    (hcm : s1.commit = s2.commit) :
    s1.engine = s2.engine ∧ s1.result = s2.result := by
  have he : s1.commit.engine = s2.commit.engine := congrArg TraceCommit.engine hcm
  have hr : s1.commit.result = s2.commit.result := congrArg TraceCommit.result hcm
  exact ⟨h1.1.symm.trans (he.trans h2.1), h1.2.symm.trans (hr.trans h2.2)⟩

/-- Theorem 40 (E25 + S41 Interpreter vs. ZIR Driver `EvalSummary` Result Parity):
    For any program with unique IDs and zero leaks, running `ws_eval` (`.interp` / direct
    defaults) and `zir_driver` (`.zirDriver` / desugared regular default functions) agree
    on success/error status, exact `result`, and `liveObjects = 0`, while each honestly
    stamps its own distinct `engine` tag (`"interp"` vs `"zir_driver"`). -/
theorem interp_zir_evalSummary_parity (prog : Program)
    (hfnU : UniqueFnIds prog.fns) (hstU : UniqueStructIds prog.structs)
    (entryMod : String) (elabComplete : Bool) (fuel : Nat) (mainExpr : DefExpr)
    (liveAfter : Nat) :
    match runPipelineSummary prog entryMod elabComplete .interp fuel mainExpr liveAfter,
          runPipelineSummary prog entryMod elabComplete .zirDriver fuel mainExpr liveAfter with
    | .ok sInterp, .ok sZir =>
        sInterp.result = sZir.result ∧
        sInterp.liveObjects = 0 ∧
        sZir.liveObjects = 0 ∧
        sInterp.engine = .interp ∧
        sZir.engine = .zirDriver ∧
        engineTag sInterp.engine ≠ engineTag sZir.engine
    | .error e1, .error e2 => e1 = e2
    | _, _ => False := by
  unfold runPipelineSummary
  rw [evalDesugared_eq_evalDirect prog hfnU hstU fuel [] mainExpr]
  cases evalDirect prog fuel [] mainExpr with
  | failAtom _ => rfl
  | trapRange => rfl
  | trapOob => rfl
  | trapType => rfl
  | trapFuel => rfl
  | ok v =>
    unfold buildEvalSummary checkZeroLeaks
    cases hzero : (liveAfter == 0) with
    | false => simp
    | true =>
      simp only [ite_true]
      cases extractMainInt v with
      | error e => rfl
      | ok n =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro htag
        have heq := engineTag_injective htag
        cases heq


/-! ============================================================================
    PART III: END-TO-END C50 + S41/E25 INTEGRATION & CONSTRUCTIVE CONTROLS
    ============================================================================ -/

/-! ## Section 5: End-to-End Integration Theorems -/

/-- Theorem 41 (End-to-End C50 + S41 Default-Interpolation Soundness):
    When a function's default argument is an interpolated string expression whose parts
    evaluate to well-typed values under `checkInterpParts`, both direct and desugared
    default-function execution return identical `.ok (.dvInterp toks)` (or identical
    checked failure atoms) and never diverge. -/
theorem e2e_c50_s41_default_interp_equiv (prog : Program)
    (hfnU : UniqueFnIds prog.fns) (hstU : UniqueStructIds prog.structs)
    (fuel : Nat) (env : List DefVal) (parts : List (String ⊕ (FormatKind × DefExpr))) :
    evalDesugared (desugarProgram prog) fuel env (.interp parts) =
    evalDirect prog fuel env (.interp parts) :=
  evalDesugared_eq_evalDirect prog hfnU hstU fuel env (.interp parts)

/-- Theorem 42 (End-to-End C50 + S41 + E25 Full Pipeline Soundness):
    Under unique IDs and zero leaks, if `evalDirect` produces an integer `n` for `mainExpr`,
    then BOTH the `"interp"` (`ws_eval`) and `"zir_driver"` (desugared default-fn) pipelines
    return `.ok` summaries with `result = n`, `liveObjects = 0`, and honest engine tags. -/
theorem e2e_c50_s41_e25_full_pipeline_sound (prog : Program)
    (hfnU : UniqueFnIds prog.fns) (hstU : UniqueStructIds prog.structs)
    (entryMod : String) (elabComplete : Bool) (fuel : Nat) (mainExpr : DefExpr) (n : Int)
    (heval : evalDirect prog fuel [] mainExpr = .ok (.dvInt n)) :
    ∃ sInterp sZir,
      runPipelineSummary prog entryMod elabComplete .interp fuel mainExpr 0 = .ok sInterp ∧
      runPipelineSummary prog entryMod elabComplete .zirDriver fuel mainExpr 0 = .ok sZir ∧
      sInterp.result = n ∧
      sZir.result = n ∧
      sInterp.liveObjects = 0 ∧
      sZir.liveObjects = 0 ∧
      engineTag sInterp.engine = "interp" ∧
      engineTag sZir.engine = "zir_driver" := by
  have hdes : evalDesugared (desugarProgram prog) fuel [] mainExpr = .ok (.dvInt n) := by
    rw [evalDesugared_eq_evalDirect prog hfnU hstU fuel [] mainExpr, heval]
  refine ⟨{ result := n
            commit := { entryMod := entryMod, elabComplete := elabComplete, engine := .interp, result := n }
            engine := .interp
            liveObjects := 0 },
          { result := n
            commit := { entryMod := entryMod, elabComplete := elabComplete, engine := .zirDriver, result := n }
            engine := .zirDriver
            liveObjects := 0 },
          ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [runPipelineSummary, heval, buildEvalSummary, checkZeroLeaks, extractMainInt]
  · simp [runPipelineSummary, hdes, buildEvalSummary, checkZeroLeaks, extractMainInt]


/-! ## Section 6: Constructive Negative Controls & Witness Programs -/

/-- Witness program with:
    - Function 0 (`helper(x: int = 10)` with range `[0, 100]`, body `x + 5`)
    - Function 1 (`outer(a: int, b: int = helper())` — nested default call! body `a + b`)
    - Function 2 (`badRange(x: int = 200)` with range `[0, 100]` — out-of-range default!)
    - Struct 0 (`Cfg { port: int = 8080 [1, 65535], retries: int = 3 [0, 10] }`). -/
def witnessProgram : Program :=
  { fns :=
      [ { id := 0
          params := [{ name := "x", rangeOpt := some ⟨0, 100⟩, defaultExpr := some (.lit (.dvInt 10)) }]
          body := .addInt (.paramRef 0) (.lit (.dvInt 5))
          allowedAtoms := [] }
      , { id := 1
          params :=
            [ { name := "a", rangeOpt := none, defaultExpr := none }
            , { name := "b", rangeOpt := some ⟨0, 100⟩, defaultExpr := some (.callFn 0 [none]) } ]
          body := .addInt (.paramRef 0) (.paramRef 1)
          allowedAtoms := [] }
      , { id := 2
          params := [{ name := "x", rangeOpt := some ⟨0, 100⟩, defaultExpr := some (.lit (.dvInt 200)) }]
          body := .paramRef 0
          allowedAtoms := [] } ]
    structs :=
      [ { id := 0
          name := "Cfg"
          fields :=
            [ { name := "port", rangeOpt := some ⟨1, 65535⟩,
                defaultExpr := some (.lit (.dvInt 8080)), isTrivial := false }
            , { name := "retries", rangeOpt := some ⟨0, 10⟩,
                defaultExpr := some (.lit (.dvInt 3)), isTrivial := false } ] } ] }

/-- Theorem 43 (Constructive Control 1 — Raw `IntervalSet` Rejected):
    Raw `${iset}` without C35 `.serializeText` is rejected with `E_TYPE_MISMATCH`. -/
theorem neg_ctrl_raw_intervalSet_interp_rejected :
    checkHole [] (.raw (.comp .cIntervalSet)) = .error .eTypeMismatch := rfl

/-- Theorem 44 (Constructive Control 2 — Raw `Struct` Rejected):
    Raw `${cfg}` composite struct interpolation is rejected with `E_TYPE_MISMATCH`. -/
theorem neg_ctrl_raw_struct_interp_rejected :
    checkHole [] (.raw (.comp (.cStruct "Cfg"))) = .error .eTypeMismatch := rfl

/-- Theorem 45 (Constructive Control 3 — Float-Bit Reinterpretation Rejected):
    Formatting IEEE-754 `1.0` bits (`0x3FF0000000000000`) as `fkIntDec`, or formatting
    integer `4607182418800017408` as `fkF64Bits`, both fail with `E_TYPE_MISMATCH`. -/
theorem neg_ctrl_f64_bit_reinterpret_rejected :
    formatScalarOrC35 .fkIntDec (.vF64 4607182418800017408) = .error .eTypeMismatch ∧
    formatScalarOrC35 .fkF64Bits (.vInt 4607182418800017408) = .error .eTypeMismatch :=
  ⟨rfl, rfl⟩

/-- Theorem 46 (Constructive Control 4 — Unhandled Failure Atom Rejected):
    Interpolating `int | #divByZero` (atom ID `7`) when `allowed = []` fails with
    `E_UNHANDLED_FAILURE`, whereas allowing `[7]` succeeds with `fkIntDec` and bubbles `[7]`. -/
theorem neg_ctrl_unhandled_failure_interp_rejected :
    checkHole [] (.raw (.tagged (.scalar .sInt) [7])) = .error .eUnhandledFailure ∧
    checkHole [7] (.raw (.tagged (.scalar .sInt) [7])) = .ok (.fkIntDec, [7]) :=
  ⟨rfl, rfl⟩

/-- Theorem 47 (Constructive Control 5 — C35 Closure Still Rejected):
    Even with explicit C35 `.serializeText`, a `#fn` closure is rejected with `E_TYPE_MISMATCH`,
    while `IntervalSet` is accepted and formats injectively. -/
theorem neg_ctrl_c35_closure_still_rejected :
    checkHole [] (.viaC35 (.comp .cFn)) = .error .eTypeMismatch ∧
    checkHole [] (.viaC35 (.comp .cIntervalSet)) = .ok (.fkC35Serialize, []) :=
  ⟨rfl, rfl⟩

/-- Theorem 48 (Constructive Positive Witness — Nested Default Call Parity):
    Calling `outer(27)` (where `b` defaults to `helper()`, whose `x` defaults to `10` -> `15`)
    evaluates to `42` identically in both direct and desugared regular default-function execution. -/
theorem witness_nested_default_call_42 :
    evalDirect witnessProgram 8 [] (.callFn 1 [some (.lit (.dvInt 27)), none]) = .ok (.dvInt 42) ∧
    evalDesugared (desugarProgram witnessProgram) 8 [] (.callFn 1 [some (.lit (.dvInt 27)), none]) =
      .ok (.dvInt 42) :=
  ⟨rfl, rfl⟩

/-- Theorem 49 (Constructive Positive Witness — Struct Field Default Getter + Override):
    Constructing `Cfg(port: 443)` preserves supplied `port = 443` while filling omitted
    `retries = 3` via `__sdef_Cfg__retries()`, identically in direct and desugared execution. -/
theorem witness_struct_default_override :
    evalDirect witnessProgram 6 [] (.mkStruct 0 [(0, .lit (.dvInt 443))]) =
      .ok (.dvStruct 0 [.dvInt 443, .dvInt 3]) ∧
    evalDesugared (desugarProgram witnessProgram) 6 [] (.mkStruct 0 [(0, .lit (.dvInt 443))]) =
      .ok (.dvStruct 0 [.dvInt 443, .dvInt 3]) :=
  ⟨rfl, rfl⟩

/-- Theorem 50 (Constructive Control 6 — Out-of-Range Default Traps Identically):
    Calling `badRange()` (default `200` outside `[0, 100]`) traps with `trapRange` in both
    direct and desugared execution (never silently bypassing range checking). -/
theorem neg_ctrl_default_range_trap :
    evalDirect witnessProgram 6 [] (.callFn 2 [none]) = .trapRange ∧
    evalDesugared (desugarProgram witnessProgram) 6 [] (.callFn 2 [none]) = .trapRange :=
  ⟨rfl, rfl⟩

/-- Theorem 51 (Constructive Control 7 — Heap Leak Blocks `EvalSummary`):
    A post-run leak (`liveAfter = 1`) rejects `EvalSummary` with `E_LEAK_DETECTED` in both
    `.interp` and `.zirDriver` modes. -/
theorem neg_ctrl_leak_blocks_evalSummary :
    runPipelineSummary witnessProgram "main.zed" true .interp 8
      (.callFn 1 [some (.lit (.dvInt 27)), none]) 1 = .error .eLeakDetected ∧
    runPipelineSummary witnessProgram "main.zed" true .zirDriver 8
      (.callFn 1 [some (.lit (.dvInt 27)), none]) 1 = .error .eLeakDetected :=
  ⟨rfl, rfl⟩

/-- Theorem 52 (Constructive Control 8 — Honest Engine Tagging & Distinct Commitments):
    On the nested-default witness returning `42` with `0` leaks, `.interp` and `.zirDriver`
    agree on `result = 42` and `liveObjects = 0` while stamping distinct honest engine tags
    (`"interp"` vs. `"zir_driver"`) and distinct trace commitments. -/
theorem neg_ctrl_honest_engine_distinct_commits :
    ∃ sI sZ,
      runPipelineSummary witnessProgram "main.zed" true .interp 8
        (.callFn 1 [some (.lit (.dvInt 27)), none]) 0 = .ok sI ∧
      runPipelineSummary witnessProgram "main.zed" true .zirDriver 8
        (.callFn 1 [some (.lit (.dvInt 27)), none]) 0 = .ok sZ ∧
      sI.result = 42 ∧ sZ.result = 42 ∧
      engineTag sI.engine = "interp" ∧
      engineTag sZ.engine = "zir_driver" ∧
      sI.commit ≠ sZ.commit := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

end ZedVerify.Stage1C50S41InterpDefaultFnSound
