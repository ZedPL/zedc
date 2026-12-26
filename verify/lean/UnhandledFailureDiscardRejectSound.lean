/-
  Wave 86 — Zero-Trust Soundness of Unignorable User-Defined Failure Atom Rejection
  on Wildcard `_ = e` and Tuple `(a, _) = e` Discards (Audit S85)
  (`verify/lean/UnhandledFailureDiscardRejectSound.lean`).

  Formally proves that Zed's S85 type-directed discard checker (`propagate_wild_atoms` in
  `zed/selfhost/stage1_driver/lower_num_alg.zed`, `bind_one_target`/`bind_multi_targets` in
  `zed/selfhost/stage1_driver/lower_util.zed`, and `check.infer_ctrl.wild` in
  `zed/selfhost/check/infer_ctrl/wild.zed`) enforces unignorable failure-atom semantics
  strictly by **type structure** rather than hardcoded builtin atom names:

  1. **Unbounded User-Defined Atom Alphabet & Type-Directed Classification**:
     Any atom `a : AtomId` (including user-defined `#tooBig`, `#timeout`, `#badKeyError`,
     or payload atoms `#customErr(T)`) in a hybrid union `T | #a` is classified as a failure
     atom solely by the presence of a non-atom member (`hasNonAtom = true`).
  2. **Pure Multi-Atom Union Discard Rejection**:
     Discarding a pure union of two or more atoms (`#saved | #diskFull`, `hasNonAtom = false`
     and `atomCount ≥ 2`) in `_ = e` or `(a, _) = e` is unconditionally rejected with
     `E_UNHANDLED_FAILURE` (requiring explicit `match`), regardless of enclosing return type.
  3. **Atom Alpha-Renaming Invariance (Name-Agnosticism)**:
     For any injective renaming `f : AtomId → AtomId`, `checkWildDiscard` commutes with
     `renameType f` — proving the checker has zero dependency on hardcoded atom names.
  4. **Operational Soundness & No Silent Failure Drop**:
     Under fault-instrumented operational semantics, any wildcard discard `_ = e` accepted
     by `checkWildDiscard` NEVER silently drops a failure atom; whenever the scrutinee
     evaluates to a failure atom `#a` (bare or payload), the lowered guard immediately
     early-returns `#a` and `a ∈ retAtoms retTy`.
  5. **Tuple Destructuring `(a, _) = e` / `(_, b) = e` Soundness**:
     Pointwise checking across all tuple slots rejects any wildcard slot carrying an
     unhandled user-defined failure atom or pure multi-atom union, rejects arity mismatches,
     preserves full union types on named slots (preventing failure laundering), and prevents
     any runtime silent failure drop.
  6. **Frontend Block & Top-Level Discard Consistency (`check.infer_ctrl.wild`)**:
     Models `collect_discarded_block_atoms` and `check_top_level_discard_atoms` and proves
     agreement with Stage-1 `propagate_wild_atoms`.
  7. **Constructive Negative Controls & Bug Refutations**:
     Proves a buggy name-hardcoded checker (the pre-S85 bug) and a buggy tuple binder that
     skips wildcard slots are both unsound (producing `.silentFailureDrop`), while S85
     rejects all custom-atom, multi-atom, and tuple-wildcard counterexamples.

  Standalone zero-trust Lean 4.36 proof:
  - Zero external imports (pure Lean 4 core `Init`)
  - Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `partial`, `native_decide`
  - Verified with `lean --trust=0 -DwarningAsError=true`
-/

namespace ZedVerify.UnhandledFailureDiscardRejectSound

/-! ## 1. Unbounded Failure Atoms, Types, and Type-Directed Union Classification -/

/-- Unbounded atom tag identifier (models interned Zed atom names `#a`, `#tooBig`, etc.). -/
abbrev AtomId := Nat

/-- Variable identifier for named bindings in `(a, _) = e`. -/
abbrev VarId := Nat

/-- Builtin failure atoms (used in pre-S85 hardcoded-name bug model). -/
def atomDivByZero   : AtomId := 1
def atomOutOfBounds : AtomId := 2
def atomNotFound    : AtomId := 3

/-- User-defined failure atoms from S85 regression suite (`audit_claude_s85_s86_s90`). -/
def atomTooBig        : AtomId := 101
def atomTimeout       : AtomId := 102
def atomBadKeyError   : AtomId := 103
def atomSaved         : AtomId := 201
def atomDiskFull      : AtomId := 202
def atomOk            : AtomId := 203
def atomCustomPayload : AtomId := 301

/-- Stage-1 type universe (`S1Type` in `stage1_driver/s1_types.zed`). -/
inductive S1Type where
  | int
  | bool
  | str
  | atom (id : AtomId)
  | atomVal (id : AtomId) (payload : S1Type)
  | tuple (elems : List S1Type)
  | union (members : List S1Type)
  deriving Repr

/-- Flattens nested union types into their member list (`s1_union_members_env`). -/
def flattenUnion : S1Type → List S1Type
  | .union ms => flattenUnionList ms
  | t         => [t]
where
  flattenUnionList : List S1Type → List S1Type
    | []      => []
    | m :: ms => flattenUnion m ++ flattenUnionList ms

/-- Returns `true` iff a single union member is an atom (`#atom` or `#atomVal`). -/
def isAtomMember : S1Type → Bool
  | .atom _       => true
  | .atomVal _ _  => true
  | _             => false

/-- Extracts the atom identifier if the type node is an atom member. -/
def atomIdOf? : S1Type → Option AtomId
  | .atom a       => some a
  | .atomVal a _  => some a
  | _             => none

theorem atomIdOf?_isSome_iff_isAtomMember (t : S1Type) :
    (atomIdOf? t).isSome = isAtomMember t := by
  cases t <;> rfl

theorem atomIdOf?_none_iff_not_isAtomMember (t : S1Type) :
    atomIdOf? t = none ↔ isAtomMember t = false := by
  cases t <;> simp [atomIdOf?, isAtomMember]

theorem atomIdOf?_some_implies_isAtomMember {t : S1Type} {a : AtomId}
    (h : atomIdOf? t = some a) : isAtomMember t = true := by
  cases t <;> simp [atomIdOf?, isAtomMember] at h ⊢

/-- Structural classification summary of a flattened union (mirrors `meta` in `propagate_wild_atoms`). -/
structure UnionMeta where
  hasNonAtom : Bool
  atomCount  : Nat
  atoms      : List AtomId
  deriving DecidableEq, Repr

/-- Classifies a list of flattened union members strictly by type structure. -/
def classifyMembers : List S1Type → UnionMeta
  | [] => { hasNonAtom := false, atomCount := 0, atoms := [] }
  | m :: ms =>
    let rest := classifyMembers ms
    match atomIdOf? m with
    | some a =>
      { hasNonAtom := rest.hasNonAtom
        atomCount  := rest.atomCount + 1
        atoms      := a :: rest.atoms }
    | none =>
      { hasNonAtom := true
        atomCount  := rest.atomCount
        atoms      := rest.atoms }

/-- Type-directed union classification of any `S1Type`. -/
def classifyUnion (ty : S1Type) : UnionMeta :=
  classifyMembers (flattenUnion ty)

/-- Set of atom identifiers admitted by the enclosing function's return type (`ret_atoms`). -/
def retAtoms (retTy : S1Type) : List AtomId :=
  (classifyUnion retTy).atoms

theorem classifyMembers_atomCount_eq_length (ms : List S1Type) :
    (classifyMembers ms).atomCount = (classifyMembers ms).atoms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold classifyMembers
    cases atomIdOf? m with
    | none => exact ih
    | some a => simp [ih]

theorem classifyUnion_atomCount_eq_length (ty : S1Type) :
    (classifyUnion ty).atomCount = (classifyUnion ty).atoms.length :=
  classifyMembers_atomCount_eq_length (flattenUnion ty)

theorem mem_classifyMembers_atoms_iff (ms : List S1Type) (a : AtomId) :
    a ∈ (classifyMembers ms).atoms ↔ ∃ m ∈ ms, atomIdOf? m = some a := by
  induction ms with
  | nil =>
    simp [classifyMembers]
  | cons m ms ih =>
    unfold classifyMembers
    cases hm : atomIdOf? m with
    | none =>
      simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨m', hm', ha⟩
        exact ⟨m', Or.inr hm', ha⟩
      · rintro ⟨m', rfl | hm', ha⟩
        · rw [hm] at ha; cases ha
        · exact ⟨m', hm', ha⟩
    | some b =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨m', hm', ha⟩)
        · exact ⟨m, Or.inl rfl, hm⟩
        · exact ⟨m', Or.inr hm', ha⟩
      · rintro ⟨m', rfl | hm', ha⟩
        · rw [hm] at ha; injection ha with hba; exact Or.inl hba.symm
        · exact Or.inr ⟨m', hm', ha⟩

theorem classifyMembers_hasNonAtom_eq_true_iff (ms : List S1Type) :
    (classifyMembers ms).hasNonAtom = true ↔ ∃ m ∈ ms, isAtomMember m = false := by
  induction ms with
  | nil =>
    simp [classifyMembers]
  | cons m ms ih =>
    unfold classifyMembers
    cases hm : atomIdOf? m with
    | none =>
      have hna : isAtomMember m = false := (atomIdOf?_none_iff_not_isAtomMember m).mp hm
      simp only [true_iff]
      exact ⟨m, List.mem_cons_self, hna⟩
    | some b =>
      have ha : isAtomMember m = true := atomIdOf?_some_implies_isAtomMember hm
      simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨m', hm', hna'⟩
        exact ⟨m', Or.inr hm', hna'⟩
      · rintro ⟨m', rfl | hm', hna'⟩
        · rw [ha] at hna'; cases hna'
        · exact ⟨m', hm', hna'⟩

theorem classifyMembers_append (ms1 ms2 : List S1Type) :
    (classifyMembers (ms1 ++ ms2)).hasNonAtom =
      ((classifyMembers ms1).hasNonAtom || (classifyMembers ms2).hasNonAtom) ∧
    (classifyMembers (ms1 ++ ms2)).atoms =
      (classifyMembers ms1).atoms ++ (classifyMembers ms2).atoms := by
  induction ms1 with
  | nil => simp [classifyMembers]
  | cons m ms1 ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.cons_append, classifyMembers]
    cases atomIdOf? m with
    | none => simp [ih2]
    | some a => simp [ih1, ih2]

/-! ## 2. S85 Wildcard Discard Checker (`propagate_wild_atoms`) -/

/-- Static rejection errors emitted by wildcard and tuple-discard checking. -/
inductive DiscardErr where
  /-- Pure multi-atom union discarded in `_ = e` (e.g. `#saved | #diskFull`). -/
  | multiAtomUnion
  /-- Hybrid union contains failure atom `a` not admitted by enclosing return type. -/
  | unhandledFailure (a : AtomId)
  /-- Tuple destructuring arity mismatch (`targets.length ≠ elems.length`). -/
  | arityMismatch (expected actual : Nat)
  /-- Multi-target destructuring applied to non-tuple scrutinee. -/
  | notTuple
  deriving DecidableEq, Repr

/-- Lowered runtime guard emitted for a wildcard discard slot. -/
inductive WildGuard where
  /-- No runtime failure tag check needed (pure non-atom or singleton atom). -/
  | noop
  /-- Check runtime atom tag against `atoms`; early-return on match. -/
  | propagate (atoms : List AtomId)
  deriving DecidableEq, Repr

/-- Result of static discard checking / lowering. -/
inductive CheckRes (α : Type) where
  | ok (val : α)
  | err (e : DiscardErr)
  deriving DecidableEq, Repr

/-- Returns the first atom in `atoms` not present in `allowed` (mirrors `chk.unh` loop). -/
def findFirstUnhandled (allowed : List AtomId) : List AtomId → Option AtomId
  | []      => none
  | a :: as => if allowed.contains a then findFirstUnhandled allowed as else some a

theorem findFirstUnhandled_none_iff (allowed atoms : List AtomId) :
    findFirstUnhandled allowed atoms = none ↔ ∀ a ∈ atoms, a ∈ allowed := by
  induction atoms with
  | nil =>
    simp [findFirstUnhandled]
  | cons a as ih =>
    unfold findFirstUnhandled
    by_cases h : allowed.contains a = true
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      have ha : a ∈ allowed := List.contains_iff_mem.mp h
      constructor
      · intro hall x hx
        rcases hx with rfl | hxs
        · exact ha
        · exact hall x hxs
      · intro hall x hx
        exact hall x (Or.inr hx)
    · have hf : allowed.contains a = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have ha : a ∈ allowed := hall a List.mem_cons_self
      exact h (List.contains_iff_mem.mpr ha)

theorem findFirstUnhandled_some_spec {allowed atoms : List AtomId} {u : AtomId}
    (h : findFirstUnhandled allowed atoms = some u) :
    u ∈ atoms ∧ u ∉ allowed := by
  induction atoms with
  | nil => simp [findFirstUnhandled] at h
  | cons a as ih =>
    unfold findFirstUnhandled at h
    by_cases hc : allowed.contains a = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨hmem, hnot⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hmem, hnot⟩
    · have hf : allowed.contains a = false := Bool.eq_false_iff.mpr hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, fun hmem => hc (List.contains_iff_mem.mpr hmem)⟩

theorem findFirstUnhandled_exists_some_of_not_mem {allowed atoms : List AtomId} {a : AtomId}
    (hmem : a ∈ atoms) (hnot : a ∉ allowed) :
    ∃ u, findFirstUnhandled allowed atoms = some u ∧ u ∈ atoms ∧ u ∉ allowed := by
  cases h : findFirstUnhandled allowed atoms with
  | none =>
    have hall := (findFirstUnhandled_none_iff allowed atoms).mp h
    exact absurd (hall a hmem) hnot
  | some u =>
    exact ⟨u, rfl, findFirstUnhandled_some_spec h⟩

/--
  S85 type-directed wildcard discard check (`propagate_wild_atoms` in `lower_num_alg.zed`).
  1. Pure multi-atom union (`!hasNonAtom && atomCount ≥ 2`) -> `.err .multiAtomUnion`.
  2. Pure non-atom (`atomCount == 0`) or singleton atom (`!hasNonAtom && atomCount == 1`) -> `.ok .noop`.
  3. Hybrid union (`hasNonAtom && atomCount ≥ 1`):
     - If any atom `u ∉ retAtoms retTy` -> `.err (.unhandledFailure u)`.
     - Otherwise -> `.ok (.propagate um.atoms)` (emitting early-return tag checks).
-/
def checkWildDiscard (retTy : S1Type) (ety : S1Type) : CheckRes WildGuard :=
  let um := classifyUnion ety
  if !um.hasNonAtom && um.atomCount >= 2 then
    .err .multiAtomUnion
  else if !um.hasNonAtom || um.atomCount == 0 then
    .ok .noop
  else
    match findFirstUnhandled (retAtoms retTy) um.atoms with
    | some u => .err (.unhandledFailure u)
    | none   => .ok (.propagate um.atoms)

/-- `@cryptosafe`-aware variant: rejects identical errors on unhandled atoms / multi-atom unions. -/
def checkWildDiscardMode (isCryptosafe : Bool) (retTy : S1Type) (ety : S1Type) :
    CheckRes WildGuard :=
  match checkWildDiscard retTy ety with
  | .err e => .err e
  | .ok (.propagate gs) => if isCryptosafe then .ok (.propagate gs) else .ok (.propagate gs)
  | .ok .noop => .ok .noop

theorem checkWildDiscard_rejects_pure_multi_atom (retTy ety : S1Type)
    (hna : (classifyUnion ety).hasNonAtom = false)
    (hcnt : (classifyUnion ety).atomCount ≥ 2) :
    checkWildDiscard retTy ety = .err .multiAtomUnion := by
  unfold checkWildDiscard
  have hge : decide ((classifyUnion ety).atomCount ≥ 2) = true := decide_eq_true hcnt
  simp [hna, hge]

theorem checkWildDiscard_rejects_unhandled_hybrid (retTy ety : S1Type) (a : AtomId)
    (hna : (classifyUnion ety).hasNonAtom = true)
    (hmem : a ∈ (classifyUnion ety).atoms)
    (hnot : a ∉ retAtoms retTy) :
    ∃ u, checkWildDiscard retTy ety = .err (.unhandledFailure u) ∧
         u ∈ (classifyUnion ety).atoms ∧ u ∉ retAtoms retTy := by
  have hlen : (classifyUnion ety).atomCount ≠ 0 := by
    rw [classifyUnion_atomCount_eq_length]
    intro h0
    cases hm : (classifyUnion ety).atoms with
    | nil => rw [hm] at hmem; cases hmem
    | cons _ _ => rw [hm] at h0; simp at h0
  obtain ⟨u, hfind, humem, hunot⟩ := findFirstUnhandled_exists_some_of_not_mem hmem hnot
  refine ⟨u, ?_, humem, hunot⟩
  unfold checkWildDiscard
  have hbeq : ((classifyUnion ety).atomCount == 0) = false := beq_false_of_ne hlen
  simp [hna, hbeq, hfind]

theorem checkWildDiscard_ok_hybrid_spec {retTy ety : S1Type} {gs : List AtomId}
    (hok : checkWildDiscard retTy ety = .ok (.propagate gs)) :
    (classifyUnion ety).hasNonAtom = true ∧
    gs = (classifyUnion ety).atoms ∧
    ∀ a ∈ gs, a ∈ retAtoms retTy := by
  unfold checkWildDiscard at hok
  cases hna : (classifyUnion ety).hasNonAtom with
  | false =>
    by_cases h2 : (classifyUnion ety).atomCount ≥ 2
    · simp [hna, h2] at hok
    · simp [hna, h2] at hok
  | true =>
    cases h0 : ((classifyUnion ety).atomCount == 0) with
    | true => simp [hna, h0] at hok
    | false =>
      simp only [hna, h0, Bool.not_true, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hok
      cases hf : findFirstUnhandled (retAtoms retTy) (classifyUnion ety).atoms with
      | some u => simp [hf] at hok
      | none =>
        simp only [hf, CheckRes.ok.injEq, WildGuard.propagate.injEq] at hok
        subst hok
        exact ⟨rfl, rfl, (findFirstUnhandled_none_iff _ _).mp hf⟩

theorem checkWildDiscard_ok_noop_spec {retTy ety : S1Type}
    (hok : checkWildDiscard retTy ety = .ok .noop) :
    ((classifyUnion ety).hasNonAtom = false ∧ (classifyUnion ety).atomCount ≤ 1) ∨
    (classifyUnion ety).atomCount = 0 := by
  unfold checkWildDiscard at hok
  cases hna : (classifyUnion ety).hasNonAtom with
  | false =>
    by_cases h2 : (classifyUnion ety).atomCount ≥ 2
    · simp [hna, h2] at hok
    · left; exact ⟨rfl, Nat.le_of_lt_succ (Nat.lt_of_not_ge h2)⟩
  | true =>
    cases h0 : ((classifyUnion ety).atomCount == 0) with
    | true => right; exact beq_iff_eq.mp h0
    | false =>
      simp only [hna, h0, Bool.not_true, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hok
      cases hf : findFirstUnhandled (retAtoms retTy) (classifyUnion ety).atoms with
      | some u => simp [hf] at hok
      | none => simp [hf] at hok

theorem checkWildDiscard_ok_never_pure_multi_atom {retTy ety : S1Type} {g : WildGuard}
    (hok : checkWildDiscard retTy ety = .ok g) :
    ¬ ((classifyUnion ety).hasNonAtom = false ∧ (classifyUnion ety).atomCount ≥ 2) := by
  rintro ⟨hna, h2⟩
  rw [checkWildDiscard_rejects_pure_multi_atom retTy ety hna h2] at hok
  cases hok

/-! ## 3. Atom Alpha-Renaming Invariance (Name-Agnostic S85 Property) -/

/-- Renames every atom identifier in `S1Type` by `f : AtomId → AtomId`. -/
def renameType (f : AtomId → AtomId) : S1Type → S1Type
  | .int            => .int
  | .bool           => .bool
  | .str            => .str
  | .atom a         => .atom (f a)
  | .atomVal a p    => .atomVal (f a) (renameType f p)
  | .tuple ts       => .tuple (renameTypeList f ts)
  | .union ms       => .union (renameTypeList f ms)
where
  renameTypeList (f : AtomId → AtomId) : List S1Type → List S1Type
    | []      => []
    | t :: ts => renameType f t :: renameTypeList f ts

theorem renameTypeList_eq_map (f : AtomId → AtomId) (ts : List S1Type) :
    renameType.renameTypeList f ts = ts.map (renameType f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [renameType.renameTypeList, ih]

theorem atomIdOf?_renameType (f : AtomId → AtomId) (t : S1Type) :
    atomIdOf? (renameType f t) = (atomIdOf? t).map f := by
  cases t <;> rfl

mutual
  theorem flattenUnion_renameType (f : AtomId → AtomId) (t : S1Type) :
      flattenUnion (renameType f t) = (flattenUnion t).map (renameType f) := by
    cases t with
    | int => rfl
    | bool => rfl
    | str => rfl
    | atom a => rfl
    | atomVal a p => rfl
    | tuple ts => rfl
    | union ms =>
      simp only [renameType, flattenUnion]
      exact flattenUnionList_renameType f ms

  theorem flattenUnionList_renameType (f : AtomId → AtomId) (ms : List S1Type) :
      flattenUnion.flattenUnionList (renameType.renameTypeList f ms) =
        (flattenUnion.flattenUnionList ms).map (renameType f) := by
    cases ms with
    | nil => rfl
    | cons m ms =>
      simp only [renameType.renameTypeList, flattenUnion.flattenUnionList, List.map_append]
      rw [flattenUnion_renameType f m, flattenUnionList_renameType f ms]
end

theorem classifyMembers_map_renameType (f : AtomId → AtomId) (ms : List S1Type) :
    (classifyMembers (ms.map (renameType f))).hasNonAtom = (classifyMembers ms).hasNonAtom ∧
    (classifyMembers (ms.map (renameType f))).atomCount = (classifyMembers ms).atomCount ∧
    (classifyMembers (ms.map (renameType f))).atoms = (classifyMembers ms).atoms.map f := by
  induction ms with
  | nil => simp [classifyMembers]
  | cons m ms ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [List.map_cons, classifyMembers, atomIdOf?_renameType]
    cases atomIdOf? m with
    | none => simp [ih2, ih3]
    | some a => simp [ih1, ih2, ih3]

theorem classifyUnion_renameType (f : AtomId → AtomId) (ty : S1Type) :
    (classifyUnion (renameType f ty)).hasNonAtom = (classifyUnion ty).hasNonAtom ∧
    (classifyUnion (renameType f ty)).atomCount = (classifyUnion ty).atomCount ∧
    (classifyUnion (renameType f ty)).atoms = (classifyUnion ty).atoms.map f := by
  unfold classifyUnion
  rw [flattenUnion_renameType]
  exact classifyMembers_map_renameType f (flattenUnion ty)

theorem findFirstUnhandled_map_injective (f : AtomId → AtomId)
    (hinj : ∀ x y, f x = f y → x = y) (allowed atoms : List AtomId) :
    findFirstUnhandled (allowed.map f) (atoms.map f) =
      (findFirstUnhandled allowed atoms).map f := by
  induction atoms with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, findFirstUnhandled]
    have hcont : (allowed.map f).contains (f a) = allowed.contains a := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨x, hx, hfx⟩
        have hxa : x = a := hinj x a hfx
        subst hxa; exact hx
      · intro ha
        exact ⟨a, ha, rfl⟩
    rw [hcont]
    cases allowed.contains a with
    | true => exact ih
    | false => rfl

/--
  **S85 Atom Alpha-Renaming Invariance**:
  Renaming atoms by ANY injective function `f : AtomId → AtomId` preserves acceptance and
  rejection of `checkWildDiscard` identically. No atom name is privileged or ignored.
-/
theorem checkWildDiscard_rename_invariance (f : AtomId → AtomId)
    (hinj : ∀ x y, f x = f y → x = y) (retTy ety : S1Type) :
    (∃ g, checkWildDiscard (renameType f retTy) (renameType f ety) = .ok g) ↔
    (∃ g, checkWildDiscard retTy ety = .ok g) := by
  have ⟨hna, hcnt, hatoms⟩ := classifyUnion_renameType f ety
  have ⟨_, _, hret⟩ := classifyUnion_renameType f retTy
  unfold checkWildDiscard retAtoms
  dsimp only
  rw [hna, hcnt, hatoms, hret, findFirstUnhandled_map_injective f hinj]
  cases (!((classifyUnion ety).hasNonAtom) && decide ((classifyUnion ety).atomCount ≥ 2)) with
  | true => simp
  | false =>
    cases (!((classifyUnion ety).hasNonAtom) || ((classifyUnion ety).atomCount == 0)) with
    | true => simp
    | false =>
      cases findFirstUnhandled (classifyUnion retTy).atoms (classifyUnion ety).atoms with
      | none => simp
      | some u => simp

/-- Any arbitrary user-defined atom `a : AtomId` in `int | #a` is rejected when `retTy = int`. -/
theorem user_defined_bare_atom_always_rejected (a : AtomId) :
    checkWildDiscard .int (.union [.int, .atom a]) = .err (.unhandledFailure a) := by
  simp [checkWildDiscard, classifyUnion, flattenUnion, flattenUnion.flattenUnionList,
    classifyMembers, atomIdOf?, retAtoms, findFirstUnhandled]

/-- Any arbitrary user-defined payload atom `#a(P)` in `int | #a(P)` is rejected when `retTy = int`. -/
theorem user_defined_payload_atom_always_rejected (a : AtomId) (payload : S1Type) :
    checkWildDiscard .int (.union [.int, .atomVal a payload]) = .err (.unhandledFailure a) := by
  simp [checkWildDiscard, classifyUnion, flattenUnion, flattenUnion.flattenUnionList,
    classifyMembers, atomIdOf?, retAtoms, findFirstUnhandled]

/-- Any pure 2-atom union `#a | #b` is rejected regardless of enclosing `retTy`. -/
theorem pure_two_atom_union_always_rejected (retTy : S1Type) (a b : AtomId) :
    checkWildDiscard retTy (.union [.atom a, .atom b]) = .err .multiAtomUnion := by
  simp [checkWildDiscard, classifyUnion, flattenUnion, flattenUnion.flattenUnionList,
    classifyMembers, atomIdOf?]

/-! ## 4. Runtime Values, Typing Relation, and Fault-Instrumented Wildcard Execution -/

/-- Self-contained pointwise list relation (zero Mathlib dependency). -/
inductive PairwiseRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : PairwiseRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → PairwiseRel R as bs → PairwiseRel R (a :: as) (b :: bs)

/-- Runtime values in Zed's Stage-1 evaluation model. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (s : String)
  | vAtom (id : AtomId)
  | vAtomVal (id : AtomId) (payload : Val)
  | vTuple (elems : List Val)
  deriving Repr

/-- Extracts the runtime atom tag if `v` is an atom value. -/
def valAtomId? : Val → Option AtomId
  | .vAtom a       => some a
  | .vAtomVal a _  => some a
  | _              => none

/-- Soundness typing relation connecting runtime values to `S1Type`. -/
inductive ValHasType : Val → S1Type → Prop where
  | tInt (n : Int) : ValHasType (.vInt n) .int
  | tBool (b : Bool) : ValHasType (.vBool b) .bool
  | tStr (s : String) : ValHasType (.vStr s) .str
  | tAtom (a : AtomId) : ValHasType (.vAtom a) (.atom a)
  | tAtomVal (a : AtomId) (v : Val) (p : S1Type) :
      ValHasType v p → ValHasType (.vAtomVal a v) (.atomVal a p)
  | tTuple (vs : List Val) (ts : List S1Type) :
      PairwiseRel ValHasType vs ts → ValHasType (.vTuple vs) (.tuple ts)
  | tUnion (v : Val) (m : S1Type) (ms : List S1Type) :
      m ∈ ms → ValHasType v m → ValHasType v (.union ms)

theorem valHasType_atom_implies_atomIdOf? {v : Val} {m : S1Type} {a : AtomId}
    (ht : ValHasType v m) (hv : valAtomId? v = some a) :
    a ∈ (classifyUnion m).atoms := by
  match ht with
  | .tInt _ => cases hv
  | .tBool _ => cases hv
  | .tStr _ => cases hv
  | .tAtom b =>
    simp [valAtomId?] at hv
    subst hv
    simp [classifyUnion, flattenUnion, classifyMembers, atomIdOf?]
  | .tAtomVal b _ _ _ =>
    simp [valAtomId?] at hv
    subst hv
    simp [classifyUnion, flattenUnion, classifyMembers, atomIdOf?]
  | .tTuple _ _ _ => cases hv
  | .tUnion v m ms hmem ht' =>
    have hsub := valHasType_atom_implies_atomIdOf? ht' hv
    unfold classifyUnion at hsub ⊢
    simp only [flattenUnion]
    suffices h : ∀ xs, m ∈ xs →
        ∀ x, x ∈ (classifyMembers (flattenUnion m)).atoms →
             x ∈ (classifyMembers (flattenUnion.flattenUnionList xs)).atoms from
      h ms hmem a hsub
    intro xs hxs x hx
    induction xs with
    | nil => cases hxs
    | cons y ys ihy =>
      simp only [flattenUnion.flattenUnionList]
      have ⟨_, happ⟩ := classifyMembers_append (flattenUnion y) (flattenUnion.flattenUnionList ys)
      rw [happ, List.mem_append]
      rcases List.mem_cons.mp hxs with rfl | hys
      · exact Or.inl hx
      · exact Or.inr (ihy hys)

theorem valHasType_bare_atom_mem_flatten {a : AtomId} {ty : S1Type}
    (hmem : S1Type.atom a ∈ flattenUnion ty) :
    ValHasType (.vAtom a) ty := by
  match ty with
  | .int => simp [flattenUnion] at hmem
  | .bool => simp [flattenUnion] at hmem
  | .str => simp [flattenUnion] at hmem
  | .atom b =>
    simp [flattenUnion] at hmem
    subst hmem
    exact ValHasType.tAtom a
  | .atomVal _ _ => simp [flattenUnion] at hmem
  | .tuple _ => simp [flattenUnion] at hmem
  | .union ms =>
    simp only [flattenUnion] at hmem
    suffices h : ∀ xs, S1Type.atom a ∈ flattenUnion.flattenUnionList xs →
        ∃ m ∈ xs, S1Type.atom a ∈ flattenUnion m by
      obtain ⟨m, hm, hfm⟩ := h ms hmem
      exact ValHasType.tUnion (.vAtom a) m ms hm (valHasType_bare_atom_mem_flatten hfm)
    intro xs hxs
    induction xs with
    | nil => simp [flattenUnion.flattenUnionList] at hxs
    | cons y ys ihy =>
      simp only [flattenUnion.flattenUnionList, List.mem_append] at hxs
      rcases hxs with hy | hys
      · exact ⟨y, List.mem_cons_self, hy⟩
      · obtain ⟨m, hm, hfm⟩ := ihy hys
        exact ⟨m, List.mem_cons_of_mem y hm, hfm⟩

/-- Outcome of executing a lowered wildcard discard guard on a runtime value `v`. -/
inductive WildStepRes where
  /-- Discard succeeded cleanly; control continues to next statement. -/
  | cont
  /-- Lowered guard caught failure atom `v` and immediately early-returned it. -/
  | earlyReturn (v : Val)
  /-- FAULT: a failure atom `a` from a hybrid or multi-atom union was silently dropped! -/
  | silentFailureDrop (a : AtomId)
  deriving Repr

/--
  Fault-instrumented operational semantics for a wildcard discard `_ = v` of static type `ety`
  guarded by `guard`.
  - Under `.propagate gs`, any runtime atom `a ∈ gs` triggers `.earlyReturn v`; any atom
    `a ∉ gs` triggers `.silentFailureDrop a`.
  - Under `.noop`, if `ety` was actually a hybrid union (`hasNonAtom = true`) or a pure
    multi-atom union (`atomCount ≥ 2`), then any runtime atom `a` triggers `.silentFailureDrop a`
    (catching unsound checkers that omit guards). Pure non-atoms and singletons continue safely.
-/
def execWildDiscard (ety : S1Type) (guard : WildGuard) (v : Val) : WildStepRes :=
  match guard with
  | .propagate gs =>
    match valAtomId? v with
    | some a => if gs.contains a then .earlyReturn v else .silentFailureDrop a
    | none   => .cont
  | .noop =>
    let um := classifyUnion ety
    if um.hasNonAtom || um.atomCount >= 2 then
      match valAtomId? v with
      | some a => .silentFailureDrop a
      | none   => .cont
    else
      .cont

/--
  **Theorem (Wildcard Discard Operational Soundness — Zero Silent Failure Drops)**:
  If `checkWildDiscard retTy ety = .ok guard` and `ValHasType v ety`, then:
  1. `execWildDiscard ety guard v` NEVER produces `.silentFailureDrop a` for any `a`.
  2. If `execWildDiscard ety guard v = .earlyReturn rv`, then `rv = v` and
     `∃ a, valAtomId? rv = some a ∧ a ∈ retAtoms retTy`.
  3. Whenever `ety` is a hybrid union (`hasNonAtom = true`) and `v` is an atom (`valAtomId? v = some a`),
     `execWildDiscard ety guard v = .earlyReturn v` and `a ∈ retAtoms retTy`.
-/
theorem execWildDiscard_sound {retTy ety : S1Type} {guard : WildGuard} {v : Val}
    (hok : checkWildDiscard retTy ety = .ok guard)
    (ht : ValHasType v ety) :
    (∀ a, execWildDiscard ety guard v ≠ .silentFailureDrop a) ∧
    (∀ rv, execWildDiscard ety guard v = .earlyReturn rv →
      rv = v ∧ ∃ a, valAtomId? rv = some a ∧ a ∈ retAtoms retTy) ∧
    ((classifyUnion ety).hasNonAtom = true →
      ∀ a, valAtomId? v = some a →
        execWildDiscard ety guard v = .earlyReturn v ∧ a ∈ retAtoms retTy) := by
  cases guard with
  | propagate gs =>
    obtain ⟨_, hgs, hsub⟩ := checkWildDiscard_ok_hybrid_spec hok
    refine ⟨?_, ?_, ?_⟩
    · intro a hdrop
      unfold execWildDiscard at hdrop
      cases hv : valAtomId? v with
      | none => simp [hv] at hdrop
      | some b =>
        have hb : b ∈ gs := hgs ▸ valHasType_atom_implies_atomIdOf? ht hv
        simp [hv, hb] at hdrop
    · intro rv hret
      unfold execWildDiscard at hret
      cases hv : valAtomId? v with
      | none => simp [hv] at hret
      | some b =>
        have hb : b ∈ gs := hgs ▸ valHasType_atom_implies_atomIdOf? ht hv
        have hc : gs.contains b = true := List.contains_iff_mem.mpr hb
        simp only [hv, hc, ↓reduceIte, WildStepRes.earlyReturn.injEq] at hret
        subst hret
        exact ⟨rfl, b, hv, hsub b hb⟩
    · intro _ a hv
      have ha : a ∈ gs := hgs ▸ valHasType_atom_implies_atomIdOf? ht hv
      refine ⟨?_, hsub a ha⟩
      simp [execWildDiscard, hv, ha]
  | noop =>
    have hspec := checkWildDiscard_ok_noop_spec hok
    refine ⟨?_, ?_, ?_⟩
    · intro a hdrop
      unfold execWildDiscard at hdrop
      rcases hspec with ⟨hna, hle⟩ | hzero
      · have hnot2 : ¬ ((classifyUnion ety).atomCount ≥ 2) := Nat.not_le.mpr (Nat.lt_succ_of_le hle)
        simp [hna, hnot2] at hdrop
      · cases hv : valAtomId? v with
        | none =>
          by_cases hcond : ((classifyUnion ety).hasNonAtom || decide ((classifyUnion ety).atomCount ≥ 2)) = true
          · simp [hcond, hv] at hdrop
          · simp [hcond] at hdrop
        | some b =>
          have hb := valHasType_atom_implies_atomIdOf? ht hv
          have hlen := classifyUnion_atomCount_eq_length ety
          rw [hzero] at hlen
          cases hm : (classifyUnion ety).atoms with
          | nil => rw [hm] at hb; cases hb
          | cons _ _ => rw [hm] at hlen; simp at hlen
    · intro rv hret
      unfold execWildDiscard at hret
      dsimp only at hret
      cases hcond : ((classifyUnion ety).hasNonAtom || decide ((classifyUnion ety).atomCount ≥ 2)) with
      | true =>
        simp only [hcond, ↓reduceIte] at hret
        cases hv : valAtomId? v <;> simp [hv] at hret
      | false =>
        simp [hcond] at hret
    · intro hna a hv
      rcases hspec with ⟨hna0, _⟩ | hzero
      · rw [hna] at hna0; cases hna0
      · have ha := valHasType_atom_implies_atomIdOf? ht hv
        have hlen := classifyUnion_atomCount_eq_length ety
        rw [hzero] at hlen
        cases hm : (classifyUnion ety).atoms with
        | nil => rw [hm] at ha; cases ha
        | cons _ _ => rw [hm] at hlen; simp at hlen

/-! ## 5. Tuple Destructuring `(a, _) = e` / `(_, b) = e` Soundness (`bind_multi_targets`) -/

/-- Binding target in a single or multi-target binding statement (`BindTarget`). -/
inductive BindTarget where
  | wild
  | name (x : VarId)
  deriving DecidableEq, Repr

/-- Static typing environment mapping bound variables to their full `S1Type`. -/
abbrev TyEnv := List (VarId × S1Type)

/-- Runtime value environment mapping bound variables to their `Val`. -/
abbrev ValEnv := List (VarId × Val)

/-- Environment typing invariant: every `(x, v)` in `valEnv` matches `(x, t)` in `tyEnv`. -/
def EnvHasType (valEnv : ValEnv) (tyEnv : TyEnv) : Prop :=
  PairwiseRel (fun pv pt => pv.1 = pt.1 ∧ ValHasType pv.2 pt.2) valEnv tyEnv

/-- Checks a single target `(bt, ty)` against `retTy`, extending `tyEnv` for `.name x`. -/
def checkOneTarget (retTy : S1Type) (bt : BindTarget) (ty : S1Type) (tyEnv : TyEnv) :
    CheckRes ((BindTarget × WildGuard) × TyEnv) :=
  match bt with
  | .wild =>
    match checkWildDiscard retTy ty with
    | .err e => .err e
    | .ok g  => .ok ((.wild, g), tyEnv)
  | .name x =>
    .ok ((.name x, .noop), (x, ty) :: tyEnv)

/-- Checks tuple slots pointwise (`bind_multi_targets` loop in `lower_util.zed`). -/
def checkTupleSlots (retTy : S1Type) :
    List BindTarget → List S1Type → TyEnv →
    CheckRes (List (BindTarget × WildGuard) × TyEnv)
  | [], [], tyEnv => .ok ([], tyEnv)
  | bt :: bts, ty :: tys, tyEnv =>
    match checkOneTarget retTy bt ty tyEnv with
    | .err e => .err e
    | .ok (item, tyEnv1) =>
      match checkTupleSlots retTy bts tys tyEnv1 with
      | .err e => .err e
      | .ok (rest, tyEnv2) => .ok (item :: rest, tyEnv2)
  | bts, tys, _ => .err (.arityMismatch bts.length tys.length)

/--
  Full statement binding checker (`bind_stmt_targets` in `lower_util.zed`):
  - Single target `[bt]`: delegates to `checkOneTarget`.
  - Multi-target `(t0, t1, ...)`: requires `rhsTy = .tuple elems` with matching arity,
    then checks each slot pointwise via `checkTupleSlots`.
-/
def checkBindTargets (retTy : S1Type) (targets : List BindTarget) (rhsTy : S1Type) (tyEnv : TyEnv) :
    CheckRes (List (BindTarget × WildGuard) × TyEnv) :=
  match targets with
  | [bt] =>
    match checkOneTarget retTy bt rhsTy tyEnv with
    | .err e => .err e
    | .ok (item, tyEnv1) => .ok ([item], tyEnv1)
  | _ =>
    match rhsTy with
    | .tuple elems =>
      if elems.length != targets.length then
        .err (.arityMismatch targets.length elems.length)
      else
        checkTupleSlots retTy targets elems tyEnv
    | _ => .err .notTuple

/-- Outcome of executing a lowered binding plan. -/
inductive BindStepRes where
  | ok (env : ValEnv)
  | earlyReturn (v : Val)
  | silentFailureDrop (a : AtomId)
  | runtimeArityFault
  deriving Repr

/-- Executes one lowered target `(bt, g)` on value `v` of type `ty`. -/
def execOneTarget (bt : BindTarget) (g : WildGuard) (ty : S1Type) (v : Val) (env : ValEnv) :
    BindStepRes :=
  match bt with
  | .wild =>
    match execWildDiscard ty g v with
    | .cont                => .ok env
    | .earlyReturn rv      => .earlyReturn rv
    | .silentFailureDrop a => .silentFailureDrop a
  | .name x =>
    .ok ((x, v) :: env)

/-- Executes lowered tuple-slot bindings sequentially left-to-right. -/
def execTupleSlots :
    List (BindTarget × WildGuard) → List S1Type → List Val → ValEnv → BindStepRes
  | [], [], [], env => .ok env
  | (bt, g) :: plan, ty :: tys, v :: vs, env =>
    match execOneTarget bt g ty v env with
    | .ok env1             => execTupleSlots plan tys vs env1
    | .earlyReturn rv      => .earlyReturn rv
    | .silentFailureDrop a => .silentFailureDrop a
    | .runtimeArityFault   => .runtimeArityFault
  | _, _, _, _ => .runtimeArityFault

/-- Executes a full lowered statement binding plan. -/
def execBindTargets (plan : List (BindTarget × WildGuard)) (rhsTy : S1Type) (v : Val)
    (env : ValEnv) : BindStepRes :=
  match plan with
  | [(bt, g)] => execOneTarget bt g rhsTy v env
  | _ =>
    match rhsTy, v with
    | .tuple tys, .vTuple vs => execTupleSlots plan tys vs env
    | _, _                   => .runtimeArityFault

theorem checkTupleSlots_rejects_bad_slot (retTy : S1Type)
    (bts : List BindTarget) (tys : List S1Type) (tyEnv : TyEnv)
    (k : Nat) (hk1 : k < bts.length) (hk2 : k < tys.length)
    (hwild : bts[k] = .wild)
    (herr : ∃ e, checkWildDiscard retTy tys[k] = .err e) :
    ∃ e, checkTupleSlots retTy bts tys tyEnv = .err e := by
  induction bts generalizing tys tyEnv k with
  | nil => cases hk1
  | cons bt bts ih =>
    cases tys with
    | nil => cases hk2
    | cons ty tys =>
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hwild herr
        subst hwild
        obtain ⟨e, he⟩ := herr
        exact ⟨e, by simp [checkTupleSlots, checkOneTarget, he]⟩
      | succ k' =>
        simp only [List.getElem_cons_succ] at hwild herr
        unfold checkTupleSlots
        cases h1 : checkOneTarget retTy bt ty tyEnv with
        | err e => exact ⟨e, rfl⟩
        | ok p =>
          obtain ⟨item, tyEnv1⟩ := p
          have ⟨e2, he2⟩ := ih tys tyEnv1 k' (Nat.lt_of_succ_lt_succ hk1)
            (Nat.lt_of_succ_lt_succ hk2) hwild herr
          exact ⟨e2, by simp [he2]⟩

/--
  **Theorem (Tuple Wildcard Unhandled Failure Rejection)**:
  In any multi-target tuple destructuring `(..., _, ...) = e`, if ANY wildcard slot `k` has
  a hybrid union type containing a failure atom `a ∉ retAtoms retTy`, `checkBindTargets`
  strictly rejects the binding!
-/
theorem checkBindTargets_tuple_rejects_wild_unhandled (retTy : S1Type)
    (targets : List BindTarget) (elems : List S1Type) (tyEnv : TyEnv)
    (hlen : targets.length = elems.length) (hmulti : targets.length ≠ 1)
    (k : Nat) (hk : k < targets.length) (hk2 : k < elems.length) (hwild : targets[k] = .wild)
    (a : AtomId)
    (hna : (classifyUnion elems[k]).hasNonAtom = true)
    (hmem : a ∈ (classifyUnion elems[k]).atoms)
    (hnot : a ∉ retAtoms retTy) :
    ∃ e, checkBindTargets retTy targets (.tuple elems) tyEnv = .err e := by
  obtain ⟨u, hu, _, _⟩ := checkWildDiscard_rejects_unhandled_hybrid retTy elems[k] a hna hmem hnot
  cases targets with
  | nil => cases hk
  | cons t0 ts =>
    cases ts with
    | nil => simp at hmulti
    | cons t1 ts' =>
      simp only [checkBindTargets]
      have hne : (elems.length != (t0 :: t1 :: ts').length) = false := by
        simp [hlen]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact checkTupleSlots_rejects_bad_slot retTy (t0 :: t1 :: ts') elems tyEnv k hk
        hk2 hwild ⟨.unhandledFailure u, hu⟩

/--
  **Theorem (Tuple Wildcard Pure Multi-Atom Union Rejection)**:
  In any multi-target tuple destructuring `(..., _, ...) = e`, if ANY wildcard slot `k` has
  a pure multi-atom union (`hasNonAtom = false ∧ atomCount ≥ 2`, e.g. `#saved | #diskFull`),
  `checkBindTargets` strictly rejects the binding for EVERY `retTy`!
-/
theorem checkBindTargets_tuple_rejects_wild_multi_atom (retTy : S1Type)
    (targets : List BindTarget) (elems : List S1Type) (tyEnv : TyEnv)
    (hlen : targets.length = elems.length) (hmulti : targets.length ≠ 1)
    (k : Nat) (hk : k < targets.length) (hk2 : k < elems.length) (hwild : targets[k] = .wild)
    (hna : (classifyUnion elems[k]).hasNonAtom = false)
    (hcnt : (classifyUnion elems[k]).atomCount ≥ 2) :
    ∃ e, checkBindTargets retTy targets (.tuple elems) tyEnv = .err e := by
  have herr := checkWildDiscard_rejects_pure_multi_atom retTy elems[k] hna hcnt
  cases targets with
  | nil => cases hk
  | cons t0 ts =>
    cases ts with
    | nil => simp at hmulti
    | cons t1 ts' =>
      simp only [checkBindTargets]
      have hne : (elems.length != (t0 :: t1 :: ts').length) = false := by
        simp [hlen]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact checkTupleSlots_rejects_bad_slot retTy (t0 :: t1 :: ts') elems tyEnv k hk
        hk2 hwild ⟨.multiAtomUnion, herr⟩

theorem checkOneTarget_sound {retTy : S1Type} {bt : BindTarget} {ty : S1Type}
    {tyEnv tyEnv' : TyEnv} {item : BindTarget × WildGuard}
    {valEnv : ValEnv} {v : Val}
    (hok : checkOneTarget retTy bt ty tyEnv = .ok (item, tyEnv'))
    (henv : EnvHasType valEnv tyEnv)
    (hv : ValHasType v ty) :
    (∀ a, execOneTarget item.1 item.2 ty v valEnv ≠ .silentFailureDrop a) ∧
    (execOneTarget item.1 item.2 ty v valEnv ≠ .runtimeArityFault) ∧
    (∀ valEnv', execOneTarget item.1 item.2 ty v valEnv = .ok valEnv' →
      EnvHasType valEnv' tyEnv') ∧
    (∀ rv, execOneTarget item.1 item.2 ty v valEnv = .earlyReturn rv →
      ∃ a, valAtomId? rv = some a ∧ a ∈ retAtoms retTy) := by
  cases bt with
  | wild =>
    unfold checkOneTarget at hok
    cases hchk : checkWildDiscard retTy ty with
    | err e => simp [hchk] at hok
    | ok g =>
      simp only [hchk, CheckRes.ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      obtain ⟨hnodrop, hret, _⟩ := execWildDiscard_sound hchk hv
      unfold execOneTarget
      cases hex : execWildDiscard ty g v with
      | cont =>
        refine ⟨(fun _ h => by cases h), (fun h => by cases h), ?_, (fun _ h => by cases h)⟩
        intro _ h; injection h with h'; subst h'; exact henv
      | earlyReturn rv =>
        obtain ⟨_, a, hva, haret⟩ := hret rv hex
        refine ⟨(fun _ h => by cases h), (fun h => by cases h), (fun _ h => by cases h), ?_⟩
        intro rv' h; injection h with h'; subst h'; exact ⟨a, hva, haret⟩
      | silentFailureDrop a =>
        exact absurd hex (hnodrop a)
  | name x =>
    unfold checkOneTarget at hok
    simp only [CheckRes.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp only [execOneTarget]
    refine ⟨(fun _ h => by cases h), (fun h => by cases h), ?_, (fun _ h => by cases h)⟩
    intro valEnv' h
    injection h with h'
    subst h'
    exact PairwiseRel.cons ⟨rfl, hv⟩ henv

theorem checkTupleSlots_sound {retTy : S1Type}
    {bts : List BindTarget} {tys : List S1Type}
    {tyEnv tyEnv' : TyEnv} {plan : List (BindTarget × WildGuard)}
    {valEnv : ValEnv} {vs : List Val}
    (hok : checkTupleSlots retTy bts tys tyEnv = .ok (plan, tyEnv'))
    (henv : EnvHasType valEnv tyEnv)
    (hvs : PairwiseRel ValHasType vs tys) :
    (∀ a, execTupleSlots plan tys vs valEnv ≠ .silentFailureDrop a) ∧
    (execTupleSlots plan tys vs valEnv ≠ .runtimeArityFault) ∧
    (∀ valEnv', execTupleSlots plan tys vs valEnv = .ok valEnv' →
      EnvHasType valEnv' tyEnv') ∧
    (∀ rv, execTupleSlots plan tys vs valEnv = .earlyReturn rv →
      ∃ a, valAtomId? rv = some a ∧ a ∈ retAtoms retTy) := by
  induction bts generalizing tys tyEnv tyEnv' plan valEnv vs with
  | nil =>
    cases tys with
    | nil =>
      cases hvs with
      | nil =>
        simp only [checkTupleSlots, CheckRes.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        simp only [execTupleSlots]
        refine ⟨(fun _ h => by cases h), (fun h => by cases h), ?_, (fun _ h => by cases h)⟩
        intro _ h; injection h with h'; subst h'; exact henv
    | cons _ _ =>
      simp [checkTupleSlots] at hok
  | cons bt bts ih =>
    cases tys with
    | nil => simp [checkTupleSlots] at hok
    | cons ty tys =>
      cases hvs with
      | cons hv hvs_rest =>
        unfold checkTupleSlots at hok
        cases h1 : checkOneTarget retTy bt ty tyEnv with
        | err e => simp [h1] at hok
        | ok p1 =>
          obtain ⟨item, tyEnv1⟩ := p1
          simp only [h1] at hok
          cases h2 : checkTupleSlots retTy bts tys tyEnv1 with
          | err e => simp [h2] at hok
          | ok p2 =>
            obtain ⟨rest, tyEnv2⟩ := p2
            simp only [h2, CheckRes.ok.injEq, Prod.mk.injEq] at hok
            obtain ⟨rfl, rfl⟩ := hok
            obtain ⟨hnd1, har1, hok1, hret1⟩ := checkOneTarget_sound h1 henv hv
            simp only [execTupleSlots]
            cases hex1 : execOneTarget item.1 item.2 ty _ valEnv with
            | ok valEnv1 =>
              have henv1 := hok1 valEnv1 hex1
              exact ih h2 henv1 hvs_rest
            | earlyReturn rv =>
              have hr := hret1 rv hex1
              refine ⟨(fun _ h => by cases h), (fun h => by cases h), (fun _ h => by cases h), ?_⟩
              intro rv' h; injection h with h'; subst h'; exact hr
            | silentFailureDrop a =>
              exact absurd hex1 (hnd1 a)
            | runtimeArityFault =>
              exact absurd hex1 har1

theorem checkTupleSlots_plan_length {retTy : S1Type}
    {bts : List BindTarget} {tys : List S1Type}
    {tyEnv tyEnv' : TyEnv} {plan : List (BindTarget × WildGuard)}
    (hok : checkTupleSlots retTy bts tys tyEnv = .ok (plan, tyEnv')) :
    plan.length = bts.length := by
  induction bts generalizing tys tyEnv tyEnv' plan with
  | nil =>
    cases tys with
    | nil =>
      simp only [checkTupleSlots, CheckRes.ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, _⟩ := hok; rfl
    | cons _ _ => simp [checkTupleSlots] at hok
  | cons bt bts ih =>
    cases tys with
    | nil => simp [checkTupleSlots] at hok
    | cons ty tys =>
      unfold checkTupleSlots at hok
      cases h1 : checkOneTarget retTy bt ty tyEnv with
      | err _ => simp [h1] at hok
      | ok p1 =>
        obtain ⟨item, tyEnv1⟩ := p1
        simp only [h1] at hok
        cases h2 : checkTupleSlots retTy bts tys tyEnv1 with
        | err _ => simp [h2] at hok
        | ok p2 =>
          obtain ⟨rest, tyEnv2⟩ := p2
          simp only [h2, CheckRes.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, _⟩ := hok
          simp [ih h2]

/--
  **Theorem (Full Statement Binding Operational Soundness — `_ = e` and `(a, _) = e`)**:
  For any single or multi-target binding statement accepted by `checkBindTargets`, executing
  the lowered plan on a well-typed runtime value `v` in a well-typed environment `valEnv`:
  1. NEVER produces `.silentFailureDrop a` for any failure atom `a`.
  2. NEVER produces `.runtimeArityFault`.
  3. On normal completion (`.ok valEnv'`), preserves full environment typing `EnvHasType valEnv' tyEnv'`.
  4. On early return (`.earlyReturn rv`), `rv` is a failure atom `a ∈ retAtoms retTy`.
-/
theorem execBindTargets_sound {retTy rhsTy : S1Type} {targets : List BindTarget}
    {tyEnv tyEnv' : TyEnv} {plan : List (BindTarget × WildGuard)}
    {valEnv : ValEnv} {v : Val}
    (hok : checkBindTargets retTy targets rhsTy tyEnv = .ok (plan, tyEnv'))
    (henv : EnvHasType valEnv tyEnv)
    (hv : ValHasType v rhsTy) :
    (∀ a, execBindTargets plan rhsTy v valEnv ≠ .silentFailureDrop a) ∧
    (execBindTargets plan rhsTy v valEnv ≠ .runtimeArityFault) ∧
    (∀ valEnv', execBindTargets plan rhsTy v valEnv = .ok valEnv' →
      EnvHasType valEnv' tyEnv') ∧
    (∀ rv, execBindTargets plan rhsTy v valEnv = .earlyReturn rv →
      ∃ a, valAtomId? rv = some a ∧ a ∈ retAtoms retTy) := by
  cases targets with
  | nil =>
    unfold checkBindTargets at hok
    cases rhsTy with
    | tuple elems =>
      cases hne : (elems.length != 0) with
      | true =>
        simp only [List.length_nil, hne, ↓reduceIte] at hok
        cases hok
      | false =>
        simp only [List.length_nil, hne, Bool.false_eq_true, ↓reduceIte] at hok
        have hlen := checkTupleSlots_plan_length hok
        cases plan with
        | nil =>
          cases hv with
          | tTuple vs _ hvs =>
            simp only [execBindTargets]
            exact checkTupleSlots_sound hok henv hvs
        | cons _ _ => simp at hlen
    | int => simp at hok
    | bool => simp at hok
    | str => simp at hok
    | atom _ => simp at hok
    | atomVal _ _ => simp at hok
    | union _ => simp at hok
  | cons t0 ts =>
    cases ts with
    | nil =>
      unfold checkBindTargets at hok
      cases h1 : checkOneTarget retTy t0 rhsTy tyEnv with
      | err _ => simp [h1] at hok
      | ok p1 =>
        obtain ⟨item, tyEnv1⟩ := p1
        simp only [h1, CheckRes.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        simp only [execBindTargets]
        exact checkOneTarget_sound h1 henv hv
    | cons t1 ts' =>
      unfold checkBindTargets at hok
      cases rhsTy with
      | tuple elems =>
        cases hne : (elems.length != (t0 :: t1 :: ts').length) with
        | true =>
          simp only [hne, ↓reduceIte] at hok
          cases hok
        | false =>
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
          have hlen := checkTupleSlots_plan_length hok
          cases plan with
          | nil => simp at hlen
          | cons p0 ps =>
            cases ps with
            | nil => simp at hlen
            | cons p1 ps' =>
              cases hv with
              | tTuple vs _ hvs =>
                simp only [execBindTargets]
                exact checkTupleSlots_sound hok henv hvs
      | int => simp at hok
      | bool => simp at hok
      | str => simp at hok
      | atom _ => simp at hok
      | atomVal _ _ => simp at hok
      | union _ => simp at hok

/-! ## 6. Frontend Block & Top-Level Discard Collection (`check.infer_ctrl.wild`) -/

/-- Block statement model for `collect_discarded_block_atoms` (`check/infer_ctrl/wild.zed`). -/
inductive BlockStmt where
  | bind (targets : List BindTarget) (rhsTy : S1Type)
  | bareExpr (exprTy : S1Type) (alwaysReturns : Bool)
  | ret (exprTy : S1Type)
  | brk
  deriving Repr

/-- Extracts loose failure atoms from `ty` strictly by type (`loose_atoms_of`). -/
def looseAtomsOf (ty : S1Type) : List AtomId :=
  (classifyUnion ty).atoms

/-- Collects loose atoms from wildcard slots of a tuple type (`union_bind_discard_atoms`). -/
def collectTupleWildAtoms : List BindTarget → List S1Type → List AtomId
  | [], _ => []
  | _, [] => []
  | .wild :: bts, ty :: tys => looseAtomsOf ty ++ collectTupleWildAtoms bts tys
  | .name _ :: bts, _ :: tys => collectTupleWildAtoms bts tys

/-- Collects loose atoms discarded by `targets = rhsTy` (`union_bind_discard_atoms`). -/
def bindDiscardAtoms (targets : List BindTarget) (rhsTy : S1Type) : List AtomId :=
  match targets with
  | [.wild] => looseAtomsOf rhsTy
  | [_]     => []
  | _       =>
    match rhsTy with
    | .tuple elems =>
      if elems.length == targets.length then collectTupleWildAtoms targets elems else []
    | _ => []

/-- Collects all loose failure atoms discarded by block statements up to first divergence. -/
def collectDiscardedBlockAtoms : List BlockStmt → List AtomId
  | [] => []
  | .ret _ :: _ => []
  | .brk :: _ => []
  | .bareExpr ty true :: _ => looseAtomsOf ty
  | .bareExpr ty false :: rest => looseAtomsOf ty ++ collectDiscardedBlockAtoms rest
  | .bind targets rhsTy :: rest =>
    bindDiscardAtoms targets rhsTy ++ collectDiscardedBlockAtoms rest

/-- Top-level discard check (`check_top_level_discard_atoms`): accepts iff no loose atoms exist. -/
def checkTopLevelDiscardOk (targets : List BindTarget) (rhsTy : S1Type) : Bool :=
  (bindDiscardAtoms targets rhsTy).isEmpty

theorem collectTupleWildAtoms_mem_of_wild (bts : List BindTarget) (tys : List S1Type)
    (k : Nat) (hk1 : k < bts.length) (hk2 : k < tys.length)
    (hwild : bts[k] = .wild) (a : AtomId) (ha : a ∈ looseAtomsOf tys[k]) :
    a ∈ collectTupleWildAtoms bts tys := by
  induction bts generalizing tys k with
  | nil => cases hk1
  | cons bt bts ih =>
    cases tys with
    | nil => cases hk2
    | cons ty tys =>
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hwild ha
        subst hwild
        simp [collectTupleWildAtoms, ha]
      | succ k' =>
        simp only [List.getElem_cons_succ] at hwild ha
        have hrec := ih tys k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2) hwild ha
        cases bt <;> simp [collectTupleWildAtoms, hrec]

/-- Top-level `_ = (int | #a)` is rejected for EVERY user-defined atom `a : AtomId`. -/
theorem topLevel_rejects_any_user_atom_wild (a : AtomId) :
    checkTopLevelDiscardOk [.wild] (.union [.int, .atom a]) = false := by
  simp [checkTopLevelDiscardOk, bindDiscardAtoms, looseAtomsOf, classifyUnion,
    flattenUnion, flattenUnion.flattenUnionList, classifyMembers, atomIdOf?]

/-- Top-level `_ = (#a | #b)` is rejected for EVERY pair of atoms `a, b : AtomId`. -/
theorem topLevel_rejects_multi_atom_wild (a b : AtomId) :
    checkTopLevelDiscardOk [.wild] (.union [.atom a, .atom b]) = false := by
  simp [checkTopLevelDiscardOk, bindDiscardAtoms, looseAtomsOf, classifyUnion,
    flattenUnion, flattenUnion.flattenUnionList, classifyMembers, atomIdOf?]

/-- Top-level `(x, _) = (int, int | #a)` is rejected for EVERY user-defined atom `a : AtomId`. -/
theorem topLevel_rejects_tuple_wild_user_atom (x : VarId) (a : AtomId) :
    checkTopLevelDiscardOk [.name x, .wild] (.tuple [.int, .union [.int, .atom a]]) = false := by
  simp [checkTopLevelDiscardOk, bindDiscardAtoms, collectTupleWildAtoms, looseAtomsOf,
    classifyUnion, flattenUnion, flattenUnion.flattenUnionList, classifyMembers, atomIdOf?]

/--
  **Frontend–Stage-1 Agreement Theorem**:
  For any hybrid union `ety` (`hasNonAtom = true`, `atomCount ≥ 1`) and any pure return type
  `retTy` (`retAtoms retTy = []`), BOTH the frontend `checkTopLevelDiscardOk` AND Stage-1
  `checkWildDiscard` reject `_ = ety`.
-/
theorem frontend_stage1_agreement_hybrid (retTy ety : S1Type)
    (hna : (classifyUnion ety).hasNonAtom = true)
    (hcnt : (classifyUnion ety).atomCount ≥ 1)
    (hpure : retAtoms retTy = []) :
    checkTopLevelDiscardOk [.wild] ety = false ∧
    ∃ u, checkWildDiscard retTy ety = .err (.unhandledFailure u) := by
  have hlen : (classifyUnion ety).atoms.length ≥ 1 := by
    rw [← classifyUnion_atomCount_eq_length]; exact hcnt
  cases hm : (classifyUnion ety).atoms with
  | nil => rw [hm] at hlen; simp at hlen
  | cons a rest =>
    have hmem : a ∈ (classifyUnion ety).atoms := by rw [hm]; exact List.mem_cons_self
    have hnot : a ∉ retAtoms retTy := by rw [hpure]; simp
    obtain ⟨u, hu, _, _⟩ := checkWildDiscard_rejects_unhandled_hybrid retTy ety a hna hmem hnot
    refine ⟨?_, ⟨u, hu⟩⟩
    unfold checkTopLevelDiscardOk bindDiscardAtoms looseAtomsOf
    rw [hm]; rfl

/-! ## 7. Constructive Negative Controls & Bug Refutations (≥ 3 Required; 6 Provided) -/

/--
  Pre-S85 buggy wildcard checker: only checks a hardcoded list of builtin failure atom names
  (`[#divByZero, #outOfBounds, #notFound]`), ignoring user-defined atoms like `#tooBig` and
  silently discarding pure multi-atom unions!
-/
def buggyHardcodedBuiltins : List AtomId :=
  [atomDivByZero, atomOutOfBounds, atomNotFound]

def buggyNameHardcodedCheck (retTy : S1Type) (ety : S1Type) : CheckRes WildGuard :=
  let um := classifyUnion ety
  let matched := um.atoms.filter (fun a => buggyHardcodedBuiltins.contains a)
  if !um.hasNonAtom || matched.isEmpty then
    .ok .noop
  else
    match findFirstUnhandled (retAtoms retTy) matched with
    | some u => .err (.unhandledFailure u)
    | none   => .ok (.propagate matched)

/--
  **Negative Control 1 (Pre-S85 Bug Refutation — Name-Hardcoded Checker Is Unsound)**:
  The pre-S85 hardcoded-name checker accepts `_ = (x : int | #tooBig)` inside a function
  returning `int`, emitting `.noop` and causing `.silentFailureDrop atomTooBig` at runtime!
  In contrast, S85 `checkWildDiscard` strictly rejects it with `.err (.unhandledFailure atomTooBig)`.
-/
theorem neg_control_1_buggy_hardcoded_checker_unsound :
    let ety := S1Type.union [.int, .atom atomTooBig]
    buggyNameHardcodedCheck .int ety = .ok .noop ∧
    ValHasType (.vAtom atomTooBig) ety ∧
    execWildDiscard ety .noop (.vAtom atomTooBig) = .silentFailureDrop atomTooBig ∧
    checkWildDiscard .int ety = .err (.unhandledFailure atomTooBig) := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  exact ValHasType.tUnion (.vAtom atomTooBig) (.atom atomTooBig) [.int, .atom atomTooBig]
    (List.mem_cons_of_mem _ List.mem_cons_self) (ValHasType.tAtom atomTooBig)

/--
  **Negative Control 2 (S85 Rejects All User-Defined Custom Failure Atoms on `_ = e`)**:
  Verifies concrete rejection of `#tooBig`, `#timeout`, `#badKeyError`, and payload atom
  `#customPayload(str)` in `_ = e` when `retTy = int`.
-/
theorem neg_control_2_custom_failure_atoms_rejected_on_wild :
    checkWildDiscard .int (.union [.int, .atom atomTooBig]) =
      .err (.unhandledFailure atomTooBig) ∧
    checkWildDiscard .int (.union [.int, .atom atomTimeout]) =
      .err (.unhandledFailure atomTimeout) ∧
    checkWildDiscard .int (.union [.int, .atom atomBadKeyError]) =
      .err (.unhandledFailure atomBadKeyError) ∧
    checkWildDiscard .int (.union [.int, .atomVal atomCustomPayload .str]) =
      .err (.unhandledFailure atomCustomPayload) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/--
  **Negative Control 3 (Pure Multi-Atom Union `#saved | #diskFull` Rejected Even If Return Admits Both)**:
  Silent discard of a pure multi-atom union is unconditionally rejected with `.err .multiAtomUnion`,
  both when `retTy = int` and even when `retTy = #saved | #diskFull`.
-/
theorem neg_control_3_pure_multi_atom_union_rejected :
    let multiTy := S1Type.union [.atom atomSaved, .atom atomDiskFull]
    checkWildDiscard .int multiTy = .err .multiAtomUnion ∧
    checkWildDiscard multiTy multiTy = .err .multiAtomUnion := by
  exact ⟨rfl, rfl⟩

/--
  **Negative Control 4 (Tuple Destructuring `(a, _) = e` and `(_, b) = e` Rejects Wildcard Failure Slots)**:
  Concrete rejection when a wildcard slot in a tuple carries a user-defined failure atom
  (`#tooBig`, `#timeout`) or a pure multi-atom union (`#saved | #diskFull`).
-/
theorem neg_control_4_tuple_wildcard_discards_rejected :
    checkBindTargets .int [.name 0, .wild]
      (.tuple [.int, .union [.int, .atom atomTooBig]]) [] =
      .err (.unhandledFailure atomTooBig) ∧
    checkBindTargets .int [.wild, .name 1]
      (.tuple [.union [.int, .atom atomTimeout], .int]) [] =
      .err (.unhandledFailure atomTimeout) ∧
    checkBindTargets .int [.name 0, .wild]
      (.tuple [.int, .union [.atom atomSaved, .atom atomDiskFull]]) [] =
      .err .multiAtomUnion := by
  exact ⟨rfl, rfl, rfl⟩

/-- Buggy tuple binder that emits `.noop` on wildcard slots without calling `checkWildDiscard`. -/
def buggyTupleBindPlan (targets : List BindTarget) : List (BindTarget × WildGuard) :=
  targets.map (fun bt => (bt, .noop))

/--
  **Negative Control 5 (Buggy Tuple Binder Omitting Wildcard Check Is Unsound)**:
  Omitting `checkWildDiscard` on slot 1 of `(a, _) = (7, #tooBig)` allows
  `.silentFailureDrop atomTooBig` at runtime on a well-typed tuple value, refuting soundness.
-/
theorem neg_control_5_buggy_tuple_binder_unsound :
    let rhsTy := S1Type.tuple [.int, .union [.int, .atom atomTooBig]]
    let v     := Val.vTuple [.vInt 7, .vAtom atomTooBig]
    let plan  := buggyTupleBindPlan [.name 0, .wild]
    ValHasType v rhsTy ∧
    execBindTargets plan rhsTy v [] = .silentFailureDrop atomTooBig ∧
    checkBindTargets .int [.name 0, .wild] rhsTy [] =
      .err (.unhandledFailure atomTooBig) := by
  refine ⟨?_, rfl, rfl⟩
  apply ValHasType.tTuple
  apply PairwiseRel.cons (ValHasType.tInt 7)
  apply PairwiseRel.cons
  · exact ValHasType.tUnion (.vAtom atomTooBig) (.atom atomTooBig) [.int, .atom atomTooBig]
      (List.mem_cons_of_mem _ List.mem_cons_self) (ValHasType.tAtom atomTooBig)
  · exact PairwiseRel.nil

/--
  **Positive Control 6 (Legitimate Propagation, Named Binding Preservation, and Safe Non-Failure Discards)**:
  1. `_ = (int | #tooBig)` in `retTy = int | #tooBig` is accepted with `.propagate [atomTooBig]`
     and early-returns `.vAtom atomTooBig` at runtime.
  2. `(a, _) = (int | #tooBig, int)` in `retTy = int` is accepted because `#tooBig` is bound
     to `a` (preserving its full union type) while only pure `int` is discarded.
  3. `_ = int` (pure non-atom) and `_ = #ok` (singleton atom) are accepted with `.noop`.
-/
theorem pos_control_6_legitimate_propagation_and_safe_discards :
    let tyBig := S1Type.union [.int, .atom atomTooBig]
    checkWildDiscard tyBig tyBig = .ok (.propagate [atomTooBig]) ∧
    execWildDiscard tyBig (.propagate [atomTooBig]) (.vAtom atomTooBig) =
      .earlyReturn (.vAtom atomTooBig) ∧
    checkBindTargets .int [.name 0, .wild] (.tuple [tyBig, .int]) [] =
      .ok ([(.name 0, .noop), (.wild, .noop)], [(0, tyBig)]) ∧
    checkWildDiscard .int .int = .ok .noop ∧
    checkWildDiscard .int (.atom atomOk) = .ok .noop := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. Master Soundness Theorem & Zero-Trust Axiom Audit -/

/--
  **Master Soundness Theorem (S85 — Unignorable User-Defined Failure Atom Discard Rejection)**:
  Combines all static, operational, symmetry, tuple-destructuring, frontend-agreement, and
  negative-control guarantees for Zed's S85 wildcard and tuple discard checker.
-/
theorem s85_unhandled_failure_discard_master_soundness :
    -- (1) Hybrid union unhandled failure rejection (for ANY user-defined atom)
    (∀ retTy ety a,
      (classifyUnion ety).hasNonAtom = true →
      a ∈ (classifyUnion ety).atoms →
      a ∉ retAtoms retTy →
      ∃ u, checkWildDiscard retTy ety = .err (.unhandledFailure u) ∧
           u ∈ (classifyUnion ety).atoms ∧ u ∉ retAtoms retTy) ∧
    -- (2) Pure multi-atom union unconditional rejection
    (∀ retTy ety,
      (classifyUnion ety).hasNonAtom = false →
      (classifyUnion ety).atomCount ≥ 2 →
      checkWildDiscard retTy ety = .err .multiAtomUnion) ∧
    -- (3) Atom alpha-renaming invariance (zero hardcoded atom names)
    (∀ (f : AtomId → AtomId), (∀ x y, f x = f y → x = y) → ∀ retTy ety,
      (∃ g, checkWildDiscard (renameType f retTy) (renameType f ety) = .ok g) ↔
      (∃ g, checkWildDiscard retTy ety = .ok g)) ∧
    -- (4) Operational soundness for wildcard `_ = e`: zero silent failure drops
    (∀ retTy ety guard v,
      checkWildDiscard retTy ety = .ok guard →
      ValHasType v ety →
      (∀ a, execWildDiscard ety guard v ≠ .silentFailureDrop a) ∧
      (∀ rv, execWildDiscard ety guard v = .earlyReturn rv →
        rv = v ∧ ∃ a, valAtomId? rv = some a ∧ a ∈ retAtoms retTy)) ∧
    -- (5) Operational soundness for single & tuple `(a, _) = e`: zero silent drops, type preservation
    (∀ retTy rhsTy targets tyEnv tyEnv' plan valEnv v,
      checkBindTargets retTy targets rhsTy tyEnv = .ok (plan, tyEnv') →
      EnvHasType valEnv tyEnv →
      ValHasType v rhsTy →
      (∀ a, execBindTargets plan rhsTy v valEnv ≠ .silentFailureDrop a) ∧
      (execBindTargets plan rhsTy v valEnv ≠ .runtimeArityFault) ∧
      (∀ valEnv', execBindTargets plan rhsTy v valEnv = .ok valEnv' →
        EnvHasType valEnv' tyEnv') ∧
      (∀ rv, execBindTargets plan rhsTy v valEnv = .earlyReturn rv →
        ∃ a, valAtomId? rv = some a ∧ a ∈ retAtoms retTy)) ∧
    -- (6) Frontend & Stage-1 agreement on hybrid unions with pure return type
    (∀ retTy ety,
      (classifyUnion ety).hasNonAtom = true →
      (classifyUnion ety).atomCount ≥ 1 →
      retAtoms retTy = [] →
      checkTopLevelDiscardOk [.wild] ety = false ∧
      ∃ u, checkWildDiscard retTy ety = .err (.unhandledFailure u)) ∧
    -- (7) Pre-S85 hardcoded-name bug refuted constructively
    (let ety := S1Type.union [.int, .atom atomTooBig]
     buggyNameHardcodedCheck .int ety = .ok .noop ∧
     execWildDiscard ety .noop (.vAtom atomTooBig) = .silentFailureDrop atomTooBig ∧
     checkWildDiscard .int ety = .err (.unhandledFailure atomTooBig)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro retTy ety a hna hmem hnot
    exact checkWildDiscard_rejects_unhandled_hybrid retTy ety a hna hmem hnot
  · intro retTy ety hna hcnt
    exact checkWildDiscard_rejects_pure_multi_atom retTy ety hna hcnt
  · intro f hinj retTy ety
    exact checkWildDiscard_rename_invariance f hinj retTy ety
  · intro retTy ety guard v hok hv
    obtain ⟨h1, h2, _⟩ := execWildDiscard_sound hok hv
    exact ⟨h1, h2⟩
  · intro retTy rhsTy targets tyEnv tyEnv' plan valEnv v hok henv hv
    exact execBindTargets_sound hok henv hv
  · intro retTy ety hna hcnt hpure
    exact frontend_stage1_agreement_hybrid retTy ety hna hcnt hpure
  · obtain ⟨h1, _, h3, h4⟩ := neg_control_1_buggy_hardcoded_checker_unsound
    exact ⟨h1, h3, h4⟩

#print axioms ZedVerify.UnhandledFailureDiscardRejectSound.s85_unhandled_failure_discard_master_soundness

end ZedVerify.UnhandledFailureDiscardRejectSound
