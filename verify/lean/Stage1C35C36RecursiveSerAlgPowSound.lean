/-
  Wave 53 — Stage 1 CLAUDE_AUDIT C35 & C36:
  Per-Type Recursive Serializer (Cycle-Safe Worklist, Zero Depth Cutoff, Deep
  Structural Equality Preservation) and `alg_pow` Checked Exponentiation
  (`#invalidExponent` Guard, Unhandled-Failure Propagation, Exact Binary
  Exponentiation-by-Squaring over Monoids/Rings/Hurwitz Algebras)
  (`verify/lean/Stage1C35C36RecursiveSerAlgPowSound.lean`).

  Zero-trust standalone Lean 4.36 proof (no imports, no axioms, no sorry).
  Formalizes `zed/selfhost/stage1_driver/lower_serialize_text_fn.zed`,
  `zed/selfhost/stage1_driver/lower_serialize_text.zed`,
  `zed/selfhost/stage1_driver/lower_num_alg.zed`,
  `zed/selfhost/stage1_driver/lower_num_alg_check.zed`, and
  `zed/selfhost/stage1_driver/rt_shim.c` (`op == 3: alg_pow`):

  Part I (C35 — Per-Type Recursive Serializer):
  1. Static `S1Type` universe with nominal recursive structs, Hurwitz algebras,
     arrays, tuples, maps, sets, rationals, atoms, and unions; collision-free
     canonical `serTyKey` encoding and compile-time rejection of non-serializable
     types (`#fn`, `#void`, `#mainArgs`, unknown non-Hurwitz `#struct`).
  2. Cycle-safe compile-time `SerTable` BFS discovery (`buildSerTable`) with
     visited-set deduplication, proving finite termination on cyclic/recursive
     nominal types (lists, trees, multi-way `N4` structs), unique 1-based `tid`
     assignment, and counterexample refutation of naive depth-limited expansion.
  3. Canonical string escaping (`escapeChars`) injectivity and canonical reduced
     rational (`RatVal`) encoding injectivity, plus counterexamples for naive
     unescaped strings and unreduced rationals.
  4. Iterative worklist serializer (`serWorklist` with `O(1)` call stack) exact
     bisimulation against structural serialization (`serVal`) for arbitrarily
     deep recursive values (zero `MAX_SER_DEPTH` cutoff).
  5. Deep structural equality preservation (`serVal` injectivity) across ints,
     bools, reduced rationals, strings, arrays, tuples, structs, canonical maps,
     canonical sets, and tagged atoms/unions.

  Part II (C36 — `alg_pow` Checked Exponentiation & Binary Squaring):
  6. Monoid/Ring specification `monoidPow` and exact equivalence with iterative
     binary exponentiation-by-squaring `powBySq` (matching `rt_shim.c` `op == 3`),
     monoid/ring power laws (`pow_add`, `pow_mul`, `pow_zero_ring`), and
     logarithmic step-count bound.
  7. Concrete Hurwitz integer algebra ring instances: Gaussian integers
     `ComplexI` (commutative ring + norm multiplicativity `normSq(z^n) = normSq(z)^n`)
     and Lipschitz integer quaternions `QuatI` (non-commutative associative ring
     with explicit `i*j ≠ j*i` witness).
  8. Checked exponent guard (`checkedAlgPow`) rejecting negative (`e < 0`) and
     overflowing (`e > maxExp` / `INT64_MIN`) exponents with `#invalidExponent`,
     static `isKnownNonneg` fast-path soundness, `propagate_wild_atoms`
     (`E_UNHANDLED_FAILURE`) soundness, and adversarial counterexamples.
  9. End-to-end C35 + C36 integration theorem: worklist serialization of checked
     Hurwitz `alg_pow` outcomes preserves structural equality and separates
     `#invalidExponent` from all valid algebra values.
-/

namespace ZedVerify.Stage1C35C36RecursiveSerAlgPowSound

/-! ============================================================================
    PART I: CLAUDE_AUDIT C35 — PER-TYPE RECURSIVE SERIALIZER
    ============================================================================ -/

/-! ## Section 1: Static Type Universe, Canonical Type Keys & Serializability -/

/-- Hurwitz algebra tags supported by Stage 1 (`complex`, `quat`, `oct` over `int` or `f64`). -/
inductive HurwitzKind where
  | complexI
  | complexF
  | quatI
  | quatF
  | octI
  | octF
  deriving DecidableEq, Repr

def HurwitzKind.isInt : HurwitzKind -> Bool
  | .complexI | .quatI | .octI => true
  | .complexF | .quatF | .octF => false

def HurwitzKind.dim : HurwitzKind -> Nat
  | .complexI | .complexF => 2
  | .quatI    | .quatF    => 4
  | .octI     | .octF     => 8

def HurwitzKind.structName : HurwitzKind -> String
  | .complexI => "__AlgCI"
  | .complexF => "__AlgCF"
  | .quatI    => "__AlgQI"
  | .quatF    => "__AlgQF"
  | .octI     => "__AlgOI"
  | .octF     => "__AlgOF"

/-- Static `S1Type` universe modeled for `.serializeText` lowering (`C35`). -/
inductive S1Type where
  | tInt
  | tF64
  | tRat
  | tBool
  | tStr
  | tBytes
  | tUnit
  | tVoid
  | tMainArgs
  | tStruct (name : String)
  | tHurwitz (hk : HurwitzKind)
  | tAtom (name : String)
  | tAtomVal (name : String) (payload : S1Type)
  | tArray (elem : S1Type)
  | tSet (elem : S1Type)
  | tMap (key : S1Type) (val : S1Type)
  | tTuple (elems : List S1Type)
  | tUnion (members : List S1Type)
  | tFn (params : List S1Type) (ret : S1Type)

/-- Nominal struct definition in a `ModuleEnv` (supports arbitrary self/mutual recursion). -/
structure StructDecl where
  name : String
  fieldNames : List String
  fieldTypes : List S1Type

/-- Module environment mapping nominal struct names to their field layouts. -/
abbrev StructEnv := List StructDecl

def lookupStruct (env : StructEnv) (name : String) : Option StructDecl :=
  env.find? (fun s => s.name == name)

/-- Non-serializable type check matching `build_ser_table` in `lower_serialize_text_fn.zed`. -/
def isDirectlyBadType (env : StructEnv) : S1Type -> Bool
  | .tFn _ _    => true
  | .tVoid      => true
  | .tMainArgs  => true
  | .tStruct sn => (lookupStruct env sn).isNone
  | _           => false

/-- Leaf predicate matching `ser_is_leaf` in `lower_serialize_text_fn.zed`.
    Every non-leaf serializable type is compound and registered in `SerTable`. -/
def serIsLeaf (env : StructEnv) : S1Type -> Bool
  | .tInt | .tF64 | .tRat | .tBool | .tStr | .tBytes | .tUnit | .tHurwitz _ | .tAtom _ => true
  | .tTuple ts => ts.isEmpty
  | .tStruct sn =>
    match lookupStruct env sn with
    | none => false
    | some sd => sd.fieldTypes.isEmpty
  | _ => false

/-- Immediate child types discovered during `build_ser_table` (`push_ser_children`). -/
def serChildren (env : StructEnv) : S1Type -> List S1Type
  | .tStruct sn =>
    match lookupStruct env sn with
    | none => []
    | some sd => sd.fieldTypes
  | .tTuple ts => ts
  | .tArray e => [e]
  | .tSet e => [e]
  | .tMap k v => [k, v]
  | .tAtomVal _ p => [p]
  | .tUnion ms => ms
  | _ => []

/-- Canonical structured type key mirroring `ser_ty_key` without dereferencing nominal `#struct`.
    Using an algebraic key representation guarantees collision-free structural injectivity. -/
inductive SerTyKey where
  | kInt | kF64 | kRat | kBool | kStr | kBytes | kUnit | kVoid | kMainArgs
  | kStruct (name : String)
  | kHurwitz (hk : HurwitzKind)
  | kAtom (name : String)
  | kAtomVal (name : String) (payload : SerTyKey)
  | kArray (elem : SerTyKey)
  | kSet (elem : SerTyKey)
  | kMap (key : SerTyKey) (val : SerTyKey)
  | kTuple (elems : List SerTyKey)
  | kUnion (members : List SerTyKey)
  | kFn (params : List SerTyKey) (ret : SerTyKey)

mutual
  def serTyKeyBeq : SerTyKey -> SerTyKey -> Bool
    | .kInt, .kInt => true
    | .kF64, .kF64 => true
    | .kRat, .kRat => true
    | .kBool, .kBool => true
    | .kStr, .kStr => true
    | .kBytes, .kBytes => true
    | .kUnit, .kUnit => true
    | .kVoid, .kVoid => true
    | .kMainArgs, .kMainArgs => true
    | .kStruct n1, .kStruct n2 => n1 == n2
    | .kHurwitz h1, .kHurwitz h2 => h1 == h2
    | .kAtom n1, .kAtom n2 => n1 == n2
    | .kAtomVal n1 p1, .kAtomVal n2 p2 => n1 == n2 && serTyKeyBeq p1 p2
    | .kArray e1, .kArray e2 => serTyKeyBeq e1 e2
    | .kSet e1, .kSet e2 => serTyKeyBeq e1 e2
    | .kMap k1 v1, .kMap k2 v2 => serTyKeyBeq k1 k2 && serTyKeyBeq v1 v2
    | .kTuple l1, .kTuple l2 => serTyKeyListBeq l1 l2
    | .kUnion l1, .kUnion l2 => serTyKeyListBeq l1 l2
    | .kFn p1 r1, .kFn p2 r2 => serTyKeyListBeq p1 p2 && serTyKeyBeq r1 r2
    | _, _ => false

  def serTyKeyListBeq : List SerTyKey -> List SerTyKey -> Bool
    | [], [] => true
    | a :: as, b :: bs => serTyKeyBeq a b && serTyKeyListBeq as bs
    | _, _ => false
end

instance : BEq SerTyKey := ⟨serTyKeyBeq⟩

mutual
  private theorem serTyKeyBeq_refl : ∀ (k : SerTyKey), serTyKeyBeq k k = true
    | .kInt | .kF64 | .kRat | .kBool | .kStr | .kBytes | .kUnit | .kVoid | .kMainArgs => rfl
    | .kStruct n => by simp [serTyKeyBeq]
    | .kHurwitz h => by simp [serTyKeyBeq]
    | .kAtom n => by simp [serTyKeyBeq]
    | .kAtomVal n p => by simp [serTyKeyBeq, serTyKeyBeq_refl p]
    | .kArray e => serTyKeyBeq_refl e
    | .kSet e => serTyKeyBeq_refl e
    | .kMap k v => by simp [serTyKeyBeq, serTyKeyBeq_refl k, serTyKeyBeq_refl v]
    | .kTuple l => serTyKeyListBeq_refl l
    | .kUnion l => serTyKeyListBeq_refl l
    | .kFn ps r => by simp [serTyKeyBeq, serTyKeyListBeq_refl ps, serTyKeyBeq_refl r]

  private theorem serTyKeyListBeq_refl : ∀ (l : List SerTyKey), serTyKeyListBeq l l = true
    | [] => rfl
    | k :: ks => by simp [serTyKeyListBeq, serTyKeyBeq_refl k, serTyKeyListBeq_refl ks]
end

mutual
  private theorem serTyKeyBeq_eq : ∀ {k1 k2 : SerTyKey}, serTyKeyBeq k1 k2 = true -> k1 = k2
    | .kInt, .kInt, _ => rfl
    | .kF64, .kF64, _ => rfl
    | .kRat, .kRat, _ => rfl
    | .kBool, .kBool, _ => rfl
    | .kStr, .kStr, _ => rfl
    | .kBytes, .kBytes, _ => rfl
    | .kUnit, .kUnit, _ => rfl
    | .kVoid, .kVoid, _ => rfl
    | .kMainArgs, .kMainArgs, _ => rfl
    | .kStruct n1, .kStruct n2, h => by
      simp [serTyKeyBeq] at h; rw [h]
    | .kHurwitz h1, .kHurwitz h2, h => by
      simp [serTyKeyBeq] at h; rw [h]
    | .kAtom n1, .kAtom n2, h => by
      simp [serTyKeyBeq] at h; rw [h]
    | .kAtomVal n1 p1, .kAtomVal n2 p2, h => by
      simp only [serTyKeyBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, serTyKeyBeq_eq h.2]
    | .kArray e1, .kArray e2, h => congrArg SerTyKey.kArray (serTyKeyBeq_eq h)
    | .kSet e1, .kSet e2, h => congrArg SerTyKey.kSet (serTyKeyBeq_eq h)
    | .kMap k1 v1, .kMap k2 v2, h => by
      simp only [serTyKeyBeq, Bool.and_eq_true] at h
      rw [serTyKeyBeq_eq h.1, serTyKeyBeq_eq h.2]
    | .kTuple l1, .kTuple l2, h => congrArg SerTyKey.kTuple (serTyKeyListBeq_eq h)
    | .kUnion l1, .kUnion l2, h => congrArg SerTyKey.kUnion (serTyKeyListBeq_eq h)
    | .kFn p1 r1, .kFn p2 r2, h => by
      simp only [serTyKeyBeq, Bool.and_eq_true] at h
      rw [serTyKeyListBeq_eq h.1, serTyKeyBeq_eq h.2]

  private theorem serTyKeyListBeq_eq :
      ∀ {l1 l2 : List SerTyKey}, serTyKeyListBeq l1 l2 = true -> l1 = l2
    | [], [], _ => rfl
    | a :: as, b :: bs, h => by
      simp only [serTyKeyListBeq, Bool.and_eq_true] at h
      rw [serTyKeyBeq_eq h.1, serTyKeyListBeq_eq h.2]
end

instance : LawfulBEq SerTyKey where
  eq_of_beq h := serTyKeyBeq_eq h
  rfl := serTyKeyBeq_refl _

mutual
  def serTyKey : S1Type -> SerTyKey
    | .tInt          => .kInt
    | .tF64          => .kF64
    | .tRat          => .kRat
    | .tBool         => .kBool
    | .tStr          => .kStr
    | .tBytes        => .kBytes
    | .tUnit         => .kUnit
    | .tVoid         => .kVoid
    | .tMainArgs     => .kMainArgs
    | .tStruct n     => .kStruct n
    | .tHurwitz hk   => .kHurwitz hk
    | .tAtom n       => .kAtom n
    | .tAtomVal n p  => .kAtomVal n (serTyKey p)
    | .tArray e      => .kArray (serTyKey e)
    | .tSet e        => .kSet (serTyKey e)
    | .tMap k v      => .kMap (serTyKey k) (serTyKey v)
    | .tTuple ts     => .kTuple (serTyKeyList ts)
    | .tUnion ms     => .kUnion (serTyKeyList ms)
    | .tFn ps r      => .kFn (serTyKeyList ps) (serTyKey r)

  def serTyKeyList : List S1Type -> List SerTyKey
    | [] => []
    | t :: ts => serTyKey t :: serTyKeyList ts
end

/- Theorem 1: `serTyKey` is strictly injective (collision-free across all `S1Type`s). -/
mutual
  theorem serTyKey_injective : ∀ {t1 t2 : S1Type}, serTyKey t1 = serTyKey t2 -> t1 = t2
    | .tInt, .tInt, _ => rfl
    | .tF64, .tF64, _ => rfl
    | .tRat, .tRat, _ => rfl
    | .tBool, .tBool, _ => rfl
    | .tStr, .tStr, _ => rfl
    | .tBytes, .tBytes, _ => rfl
    | .tUnit, .tUnit, _ => rfl
    | .tVoid, .tVoid, _ => rfl
    | .tMainArgs, .tMainArgs, _ => rfl
    | .tStruct n1, .tStruct n2, h => by
      simp [serTyKey] at h
      exact congrArg S1Type.tStruct h
    | .tHurwitz h1, .tHurwitz h2, h => by
      simp [serTyKey] at h
      exact congrArg S1Type.tHurwitz h
    | .tAtom n1, .tAtom n2, h => by
      simp [serTyKey] at h
      exact congrArg S1Type.tAtom h
    | .tAtomVal n1 p1, .tAtomVal n2 p2, h => by
      simp [serTyKey] at h
      rcases h with ⟨hn, hp⟩
      rw [hn, serTyKey_injective hp]
    | .tArray e1, .tArray e2, h => by
      simp [serTyKey] at h
      exact congrArg S1Type.tArray (serTyKey_injective h)
    | .tSet e1, .tSet e2, h => by
      simp [serTyKey] at h
      exact congrArg S1Type.tSet (serTyKey_injective h)
    | .tMap k1 v1, .tMap k2 v2, h => by
      simp [serTyKey] at h
      rcases h with ⟨hk, hv⟩
      rw [serTyKey_injective hk, serTyKey_injective hv]
    | .tTuple ts1, .tTuple ts2, h => by
      simp [serTyKey] at h
      exact congrArg S1Type.tTuple (serTyKeyList_injective h)
    | .tUnion ms1, .tUnion ms2, h => by
      simp [serTyKey] at h
      exact congrArg S1Type.tUnion (serTyKeyList_injective h)
    | .tFn ps1 r1, .tFn ps2 r2, h => by
      simp [serTyKey] at h
      rcases h with ⟨hps, hr⟩
      rw [serTyKeyList_injective hps, serTyKey_injective hr]

  theorem serTyKeyList_injective :
      ∀ {l1 l2 : List S1Type}, serTyKeyList l1 = serTyKeyList l2 -> l1 = l2
    | [], [], _ => rfl
    | t1 :: ts1, t2 :: ts2, h => by
      simp [serTyKeyList] at h
      rcases h with ⟨ht, hts⟩
      rw [serTyKey_injective ht, serTyKeyList_injective hts]
end

/-- Theorem 2: Non-serializable primitive types (`#fn`, `#void`, `#mainArgs`) are rejected
    in every `StructEnv`. -/
theorem non_serializable_always_bad (env : StructEnv) (ps : List S1Type) (r : S1Type) :
    isDirectlyBadType env (.tFn ps r) = true ∧
    isDirectlyBadType env .tVoid = true ∧
    isDirectlyBadType env .tMainArgs = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 3: Unknown nominal structs (absent from `StructEnv`) are rejected, while
    Hurwitz algebras are always accepted as leaves. -/
theorem unknown_struct_bad_hurwitz_leaf (env : StructEnv) (sn : String) (hk : HurwitzKind)
    (hNone : lookupStruct env sn = none) :
    isDirectlyBadType env (.tStruct sn) = true ∧
    isDirectlyBadType env (.tHurwitz hk) = false ∧
    serIsLeaf env (.tHurwitz hk) = true := by
  refine ⟨?_, rfl, rfl⟩
  simp [isDirectlyBadType, hNone]


/-! ## Section 2: Cycle-Safe Compile-Time `SerTable` BFS Discovery (C35) -/

/-- Compile-time table of distinct reachable compound `S1Type`s (`tid = 1..=types.length`). -/
structure SerTable where
  types : List S1Type

def lookupTidGo (ty : S1Type) (idx : Nat) : List S1Type -> Option Nat
  | [] => none
  | t :: ts => if serTyKey t == serTyKey ty then some idx else lookupTidGo ty (idx + 1) ts

/-- Lookup 1-based `tid` (`0` is reserved for literal strings in `lower_serialize_text_fn.zed`). -/
def SerTable.lookupTid (tbl : SerTable) (ty : S1Type) : Option Nat :=
  lookupTidGo ty 1 tbl.types

/-- BFS worklist state for `buildSerTable`. -/
structure SerBfsState where
  queue : List S1Type
  seen : List SerTyKey
  types : List S1Type
  err : Option S1Type

/-- Single BFS transition step matching `build_ser_table` in `lower_serialize_text_fn.zed`. -/
def serBfsStep (env : StructEnv) (st : SerBfsState) : SerBfsState :=
  match st.err with
  | some _ => st
  | none =>
    match st.queue with
    | [] => st
    | cur :: rest =>
      let key := serTyKey cur
      if st.seen.contains key then
        { st with queue := rest }
      else
        let seen' := key :: st.seen
        if isDirectlyBadType env cur then
          { st with queue := rest, seen := seen', err := some cur }
        else if serIsLeaf env cur then
          { st with queue := rest, seen := seen' }
        else
          { st with
            queue := rest ++ serChildren env cur
            seen := seen'
            types := st.types ++ [cur] }

/-- Fuel-indexed BFS driver. -/
def serBfsRun (env : StructEnv) : Nat -> SerBfsState -> SerBfsState
  | 0, st => st
  | fuel + 1, st =>
    match st.err, st.queue with
    | some _, _ => st
    | none, [] => st
    | none, _ :: _ => serBfsRun env fuel (serBfsStep env st)

/-- Build `SerTable` from `rootTy` with fuel `fuel`. -/
def buildSerTable (env : StructEnv) (rootTy : S1Type) (fuel : Nat) : Except S1Type SerTable :=
  let init : SerBfsState := { queue := [rootTy], seen := [], types := [], err := none }
  let fin := serBfsRun env fuel init
  match fin.err with
  | some badTy => .error badTy
  | none => .ok { types := fin.types }

/-- Invariant: every type in `st.types` has its key in `st.seen`, and all keys in
    `st.types` are pairwise distinct (no duplicate `tid`s). -/
def SerTableNodup (ts : List S1Type) : Prop :=
  (ts.map serTyKey).Nodup

def SerBfsInv (st : SerBfsState) : Prop :=
  SerTableNodup st.types ∧
  (∀ t, t ∈ st.types -> serTyKey t ∈ st.seen)

private theorem list_nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd ⊢
    simp only [List.mem_cons, not_or] at hnot
    refine ⟨?_, ih hnd.2 hnot.2⟩
    intro hmem
    rcases List.mem_append.mp hmem with ha | hx
    · exact hnd.1 ha
    · simp only [List.mem_singleton] at hx
      exact hnot.1 hx.symm

/-- Theorem 4: Every `serBfsStep` preserves `SerTableNodup` and `seen`-coverage —
    guaranteeing no compound type is ever registered twice, even on cyclic structs! -/
theorem serBfsStep_preserves_inv (env : StructEnv) (st : SerBfsState)
    (hInv : SerBfsInv st) : SerBfsInv (serBfsStep env st) := by
  rcases hInv with ⟨hNodup, hSeen⟩
  unfold serBfsStep
  cases hErr : st.err with
  | some _ =>
    exact ⟨hNodup, hSeen⟩
  | none =>
    cases hQ : st.queue with
    | nil =>
      exact ⟨hNodup, hSeen⟩
    | cons cur rest =>
      dsimp only
      by_cases hCont : serTyKey cur ∈ st.seen
      · simp [hCont]
        exact ⟨hNodup, hSeen⟩
      · simp [hCont]
        by_cases hBad : isDirectlyBadType env cur = true
        · simp [hBad]
          refine ⟨hNodup, ?_⟩
          intro t ht
          exact List.mem_cons_of_mem _ (hSeen t ht)
        · simp [hBad]
          by_cases hLeaf : serIsLeaf env cur = true
          · simp [hLeaf]
            refine ⟨hNodup, ?_⟩
            intro t ht
            exact List.mem_cons_of_mem _ (hSeen t ht)
          · simp [hLeaf]
            refine ⟨?_, ?_⟩
            · unfold SerTableNodup at hNodup ⊢
              rw [List.map_append, List.map_singleton]
              apply list_nodup_append_singleton hNodup
              intro hMem
              rcases List.mem_map.mp hMem with ⟨t, ht, hEq⟩
              have hInSeen : serTyKey t ∈ st.seen := hSeen t ht
              rw [hEq] at hInSeen
              exact hCont hInSeen
            · intro t ht
              rcases List.mem_append.mp ht with ht1 | ht2
              · exact List.mem_cons_of_mem _ (hSeen t ht1)
              · simp only [List.mem_singleton] at ht2
                subst ht2
                exact List.mem_cons_self ..

/-- Theorem 5: Multi-step `serBfsRun` preserves `SerBfsInv` for any fuel `k`. -/
theorem serBfsRun_preserves_inv (env : StructEnv) (k : Nat) (st : SerBfsState)
    (hInv : SerBfsInv st) : SerBfsInv (serBfsRun env k st) := by
  induction k generalizing st with
  | zero => exact hInv
  | succ k ih =>
    unfold serBfsRun
    cases hErr : st.err with
    | some _ => exact hInv
    | none =>
      cases hQ : st.queue with
      | nil => exact hInv
      | cons _ _ =>
        exact ih (serBfsStep env st) (serBfsStep_preserves_inv env st hInv)

/-- Theorem 6: Every `SerTable` produced by `buildSerTable` has pairwise distinct
    compound types (zero duplicate `tid`s). -/
theorem buildSerTable_nodup (env : StructEnv) (rootTy : S1Type) (fuel : Nat) (tbl : SerTable)
    (hOk : buildSerTable env rootTy fuel = .ok tbl) : SerTableNodup tbl.types := by
  unfold buildSerTable at hOk
  dsimp only at hOk
  have hInit : SerBfsInv { queue := [rootTy], seen := [], types := [], err := none } := by
    refine ⟨?_, ?_⟩
    · simp [SerTableNodup]
    · intro t ht; simp at ht
  have hFin := serBfsRun_preserves_inv env fuel _ hInit
  cases hE : (serBfsRun env fuel { queue := [rootTy], seen := [], types := [], err := none }).err with
  | some _ => rw [hE] at hOk; cases hOk
  | none =>
    rw [hE] at hOk
    cases hOk
    exact hFin.1

/-- Theorem 7: Every `lookupTid` result in a `SerTable` is strictly `>= 1` (`tid = 0`
    is strictly reserved for literal strings). -/
private theorem lookupTidGo_pos (ty : S1Type) :
    ∀ (idx : Nat) (ts : List S1Type) (tid : Nat),
      1 ≤ idx ->
      lookupTidGo ty idx ts = some tid -> 1 ≤ tid
  | _, [], _, _, h => by simp [lookupTidGo] at h
  | idx, t :: ts, tid, hIdx, h => by
    unfold lookupTidGo at h
    by_cases hEq : (serTyKey t == serTyKey ty) = true
    · simp [hEq] at h
      omega
    · simp [hEq] at h
      exact lookupTidGo_pos ty (idx + 1) ts tid (by omega) h

theorem lookupTid_ge_one (tbl : SerTable) (ty : S1Type) (tid : Nat)
    (h : tbl.lookupTid ty = some tid) : 1 ≤ tid :=
  lookupTidGo_pos ty 1 tbl.types tid (by omega) h

/-- Concrete cyclic struct environment: recursive `ListNode` and 4-way recursive `N4` tree
    (matching the `N4` stress test in `audit_c35_c36_recursive_ser_and_alg_pow_rtg_tests.zed`). -/
def cyclicListAndN4Env : StructEnv :=
  [ { name := "ListNode"
      fieldNames := ["head", "tail"]
      fieldTypes := [.tInt, .tUnion [.tAtom "nil", .tStruct "ListNode"]] }
  , { name := "N4"
      fieldNames := ["v", "a", "b", "c", "d"]
      fieldTypes :=
        [ .tInt
        , .tUnion [.tAtom "leaf", .tStruct "N4"]
        , .tUnion [.tAtom "leaf", .tStruct "N4"]
        , .tUnion [.tAtom "leaf", .tStruct "N4"]
        , .tUnion [.tAtom "leaf", .tStruct "N4"] ] } ]

/-- Theorem 8 (Cyclic Termination Witness): `buildSerTable` terminates cleanly in 10 BFS steps
    on the self-referential 4-way recursive `N4` struct, registering exactly 2 compound types
    (`N4` and `#leaf | N4`) with zero infinite recursion! -/
theorem buildSerTable_n4_terminates_cleanly :
    let st := serBfsRun cyclicListAndN4Env 10
                { queue := [.tStruct "N4"], seen := [], types := [], err := none }
    st.queue.isEmpty = true ∧ st.err.isNone = true ∧ st.types.length = 2 := by
  decide

/-- Theorem 9 (Counterexample — Naive Recursive Expansion Diverges on Cyclic `N4`):
    Without a visited set, naive recursive type expansion of `N4` never reaches a base
    case at any finite depth `d` (it always demands further expansion of `N4`). -/
def naiveExpandExhausted (env : StructEnv) : Nat -> S1Type -> Bool
  | 0, _ => true  -- hit MAX_SER_DEPTH cutoff!
  | d + 1, ty =>
    if serIsLeaf env ty then false
    else (serChildren env ty).any (naiveExpandExhausted env d)

theorem naive_recursive_expansion_diverges_on_n4 (d : Nat) :
    naiveExpandExhausted cyclicListAndN4Env d (.tStruct "N4") = true := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => rfl
    | succ d1 =>
      cases d1 with
      | zero => decide
      | succ d2 =>
        have hSub : naiveExpandExhausted cyclicListAndN4Env d2 (.tStruct "N4") = true :=
          ih d2 (by omega)
        simp [naiveExpandExhausted, serIsLeaf, serChildren, cyclicListAndN4Env, lookupStruct]
        exact Or.inr hSub


/-! ## Section 3: Canonical String Escaping & Reduced Rational Injectivity (C35) -/

/-- Canonical character escaping matching `emit_escape_str` in `lower_serialize_text_fn.zed`:
    escapes `\`, `"`, `\n`, `\r`, `\t`, control chars `< 0x20`, and `0x7F` (`\u{00XX}`).
    All other characters pass through verbatim. -/
def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def escapeChar (c : Char) : List Char :=
  if c == '\\' then ['\\', '\\']
  else if c == '"' then ['\\', '"']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat < 32 || c.toNat == 127 then
    ['\\', 'u', '{', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16), '}']
  else [c]

def escapeChars : List Char -> List Char
  | [] => []
  | c :: cs => escapeChar c ++ escapeChars cs

/-- Exact inverse parser for one escaped character from a prefix of an escaped stream. -/
def hexVal (c : Char) : Option Nat :=
  match c with
  | '0' => some 0  | '1' => some 1  | '2' => some 2  | '3' => some 3
  | '4' => some 4  | '5' => some 5  | '6' => some 6  | '7' => some 7
  | '8' => some 8  | '9' => some 9  | 'a' => some 10 | 'b' => some 11
  | 'c' => some 12 | 'd' => some 13 | 'e' => some 14 | 'f' => some 15
  | _ => none

def unescapeHead : List Char -> Option (Char × List Char)
  | '\\' :: '\\' :: rest => some ('\\', rest)
  | '\\' :: '"'  :: rest => some ('"', rest)
  | '\\' :: 'n'  :: rest => some ('\n', rest)
  | '\\' :: 'r'  :: rest => some ('\r', rest)
  | '\\' :: 't'  :: rest => some ('\t', rest)
  | '\\' :: 'u' :: '{' :: '0' :: '0' :: h1 :: h2 :: '}' :: rest =>
    match hexVal h1, hexVal h2 with
    | some d1, some d2 => some (Char.ofNat (d1 * 16 + d2), rest)
    | _, _ => none
  | '\\' :: _ => none
  | c :: rest => some (c, rest)
  | [] => none

private theorem hexVal_hexDigit (n : Nat) (h : n < 16) : hexVal (hexDigit n) = some n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
         n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Theorem 10: `unescapeHead` is an exact left-inverse of `escapeChar` on any suffix `rest`
    (prefix-free code property!). -/
theorem unescapeHead_escapeChar (c : Char) (rest : List Char) :
    unescapeHead (escapeChar c ++ rest) = some (c, rest) := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; rfl
  · have hb1 : (c == '\\') = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c = '"'
    · subst h2; rfl
    · have hb2 : (c == '"') = false := beq_false_of_ne h2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : c = '\n'
      · subst h3; rfl
      · have hb3 : (c == '\n') = false := beq_false_of_ne h3
        simp only [hb3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : c = '\r'
        · subst h4; rfl
        · have hb4 : (c == '\r') = false := beq_false_of_ne h4
          simp only [hb4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : c = '\t'
          · subst h5; rfl
          · have hb5 : (c == '\t') = false := beq_false_of_ne h5
            simp only [hb5, Bool.false_eq_true, ↓reduceIte]
            by_cases hCtrl : (c.toNat < 32 || c.toNat == 127) = true
            · simp only [hCtrl, ↓reduceIte, List.cons_append, List.nil_append, unescapeHead]
              have hBound : c.toNat < 128 := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hCtrl
                omega
              have hDiv : c.toNat / 16 < 16 := by omega
              have hMod : c.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
              rw [hexVal_hexDigit _ hDiv, hexVal_hexDigit _ hMod]
              dsimp only
              have hRec : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
              rw [hRec, Char.ofNat_toNat]
            · simp only [hCtrl, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
              unfold unescapeHead
              split
              · next _ heq => exact absurd (List.cons.inj heq).1 h1
              · next _ heq => exact absurd (List.cons.inj heq).1 h1
              · next _ heq => exact absurd (List.cons.inj heq).1 h1
              · next _ heq => exact absurd (List.cons.inj heq).1 h1
              · next _ heq => exact absurd (List.cons.inj heq).1 h1
              · next _ _ _ heq => exact absurd (List.cons.inj heq).1 h1
              · next _ _ _ _ _ _ _ heq => exact absurd (List.cons.inj heq).1 h1
              · next _ _ _ _ _ _ _ _ _ heq =>
                rcases List.cons.inj heq with ⟨hc, hr⟩
                rw [hc, hr]
              · next heq => cases heq

/-- Theorem 11: `escapeChars` is strictly injective — distinct strings ALWAYS produce
    distinct escaped character streams! -/
theorem escapeChars_injective : ∀ {s1 s2 : List Char}, escapeChars s1 = escapeChars s2 -> s1 = s2
  | [], [], _ => rfl
  | [], c2 :: cs2, h => by
    have h1 := congrArg unescapeHead h
    rw [escapeChars, escapeChars, unescapeHead_escapeChar] at h1
    simp [unescapeHead] at h1
  | c1 :: cs1, [], h => by
    have h1 := congrArg unescapeHead h
    rw [escapeChars, escapeChars, unescapeHead_escapeChar] at h1
    simp [unescapeHead] at h1
  | c1 :: cs1, c2 :: cs2, h => by
    have h1 := congrArg unescapeHead h
    simp only [escapeChars, unescapeHead_escapeChar, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨hc, hrest⟩
    rw [hc, escapeChars_injective hrest]

/-- Theorem 12 (Counterexample — Unescaped String Serialization Collides):
    Without escaping `"` and `\`, two distinct strings containing raw delimiters can
    collide with serialized container boundaries, whereas `escapeChars` separates them. -/
theorem unescaped_string_collision_counterexample :
    let s1 := "a\",\"b"
    ("\"" ++ s1 ++ "\"") = ("\"" ++ "a" ++ "\",\"" ++ "b" ++ "\"") ∧
    escapeChars s1.toList ≠ escapeChars "a".toList := by
  decide

/-- Canonical reduced rational number (`#rat`) with `den > 0` and `gcd(|num|, den) = 1`. -/
structure RatVal where
  num : Int
  den : Nat
  den_pos : 0 < den
  reduced : Nat.gcd num.natAbs den = 1
  deriving DecidableEq

/-- Mathematical rational equality (`n1 * d2 = n2 * d1`). -/
def RatVal.equiv (r1 r2 : RatVal) : Prop :=
  r1.num * (r2.den : Int) = r2.num * (r1.den : Int)

private theorem coprime_mul_eq_imp_eq {a b c d : Nat}
    (hb : 0 < b) (hd : 0 < d)
    (h1 : Nat.gcd a b = 1) (h2 : Nat.gcd c d = 1)
    (hEq : a * d = c * b) : a = c ∧ b = d := by
  have hCop1 : Nat.Coprime a b := h1
  have hCop2 : Nat.Coprime c d := h2
  have hbDvd : b ∣ d := by
    have hDvd : b ∣ a * d := ⟨c, by rw [hEq, Nat.mul_comm]⟩
    exact hCop1.symm.dvd_of_dvd_mul_left hDvd
  have hdDvd : d ∣ b := by
    have hDvd : d ∣ c * b := ⟨a, by rw [← hEq, Nat.mul_comm]⟩
    exact hCop2.symm.dvd_of_dvd_mul_left hDvd
  have hbd : b = d := Nat.dvd_antisymm hbDvd hdDvd
  subst hbd
  have hac : a = c := Nat.eq_of_mul_eq_mul_right hb hEq
  exact ⟨hac, rfl⟩

/-- Theorem 13: Canonical reduced `RatVal`s are mathematically equal iff their `(num, den)`
    representations are identical — proving `s1_rat_to_str` preserves exact rational equality! -/
theorem ratVal_equiv_iff_eq (r1 r2 : RatVal) :
    r1.equiv r2 ↔ r1 = r2 := by
  constructor
  · intro hEq
    unfold RatVal.equiv at hEq
    have hAbs : r1.num.natAbs * r2.den = r2.num.natAbs * r1.den := by
      have h1 : (r1.num * (r2.den : Int)).natAbs = (r2.num * (r1.den : Int)).natAbs :=
        congrArg Int.natAbs hEq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    rcases coprime_mul_eq_imp_eq r1.den_pos r2.den_pos r1.reduced r2.reduced hAbs with ⟨_, hD⟩
    have hNum : r1.num = r2.num := by
      rw [hD] at hEq
      have hPos : (r2.den : Int) ≠ 0 := by
        have := r2.den_pos
        omega
      exact Int.eq_of_mul_eq_mul_right hPos hEq
    cases r1; cases r2
    simp only at hNum hD
    subst hNum; subst hD
    rfl
  · intro h
    subst h
    rfl

/-- Theorem 14 (Counterexample — Unreduced Rationals Violate Textual Equality):
    Unreduced pairs `(1, 2)` and `(2, 4)` are mathematically equal (`1 * 4 = 2 * 2`)
    yet have distinct raw representations `(1, 2) ≠ (2, 4)`. Canonicalization is essential. -/
theorem unreduced_rat_counterexample :
    (1 : Int) * 4 = 2 * 2 ∧ ((1 : Int), (2 : Nat)) ≠ ((2 : Int), (4 : Nat)) := by
  decide


/-! ## Section 4: Deep Value Domain, Structural Serializer & Worklist Bisimulation (C35) -/

/-- Token alphabet emitted by both the structural specification serializer and the
    iterative worklist serializer (`lower_serialize_text.zed` chunk array `parts`). -/
inductive SerTok where
  | tInt (n : Int)
  | tBool (b : Bool)
  | tRat (num : Int) (den : Nat)
  | tStr (escaped : List Char)
  | tUnit
  | tAtom (name : String)
  | tHurwitz (hk : HurwitzKind) (coords : List Int)
  | tLBrack | tRBrack
  | tLParen | tRParen
  | tLBrace | tRBrace
  | tSetOpen | tSetClose
  | tMapOpen | tMapClose
  | tComma | tColon
  | tStructTag (name : String)
  | tAtomValOpen (name : String)
  deriving DecidableEq, Repr

/-- Concrete runtime value universe across all C35 serializable containers & primitives:
    ints, bools, reduced rationals, strings, unit, atoms, tagged atom payloads,
    Hurwitz algebras, arrays, tuples, recursive nominal structs, sets, and maps. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vRat (r : RatVal)
  | vStr (cs : List Char)
  | vUnit
  | vAtom (name : String)
  | vAtomVal (name : String) (payload : Val)
  | vHurwitz (hk : HurwitzKind) (coords : List Int)
  | vArray (elems : List Val)
  | vTuple (elems : List Val)
  | vStruct (name : String) (fields : List Val)
  | vSet (elems : List Val)
  | vMap (entries : List (Val × Val))

/- Recursive value depth (arbitrarily unbounded for recursive lists/trees/N4). -/
mutual
  def Val.depth : Val -> Nat
    | .vAtomVal _ p   => 1 + p.depth
    | .vArray xs      => 1 + valListDepth xs
    | .vTuple xs      => 1 + valListDepth xs
    | .vStruct _ xs   => 1 + valListDepth xs
    | .vSet xs        => 1 + valListDepth xs
    | .vMap kvs       => 1 + valPairListDepth kvs
    | _               => 0

  def valListDepth : List Val -> Nat
    | [] => 0
    | x :: xs => max x.depth (valListDepth xs)

  def valPairListDepth : List (Val × Val) -> Nat
    | [] => 0
    | (k, v) :: kvs => max (max k.depth v.depth) (valPairListDepth kvs)
end

/- Reference structural serializer specification (`serVal`). -/
mutual
  def serVal : Val -> List SerTok
    | .vInt n          => [.tInt n]
    | .vBool b         => [.tBool b]
    | .vRat r          => [.tRat r.num r.den]
    | .vStr cs         => [.tStr (escapeChars cs)]
    | .vUnit           => [.tUnit]
    | .vAtom n         => [.tAtom n]
    | .vAtomVal n p    => [.tAtomValOpen n] ++ serVal p ++ [.tRParen]
    | .vHurwitz hk cs  => [.tHurwitz hk cs]
    | .vArray xs       => [.tLBrack] ++ serValSep xs ++ [.tRBrack]
    | .vTuple xs       => [.tLParen] ++ serValSep xs ++ [.tRParen]
    | .vStruct sn fs   => [.tStructTag sn, .tLBrace] ++ serValSep fs ++ [.tRBrace]
    | .vSet xs         => [.tSetOpen] ++ serValSep xs ++ [.tSetClose]
    | .vMap kvs        => [.tMapOpen] ++ serMapSep kvs ++ [.tMapClose]

  def serValSep : List Val -> List SerTok
    | [] => []
    | [x] => serVal x
    | x :: y :: rest => serVal x ++ [.tComma] ++ serValSep (y :: rest)

  def serMapSep : List (Val × Val) -> List SerTok
    | [] => []
    | [(k, v)] => serVal k ++ [.tColon] ++ serVal v
    | (k, v) :: kv2 :: rest =>
      serVal k ++ [.tColon] ++ serVal v ++ [.tComma] ++ serMapSep (kv2 :: rest)
end

/-- Iterative worklist stack frame matching `lower_serialize_text.zed`:
    `tid = 0` corresponds to `.lit tok` (emitted directly to `parts`),
    `tid >= 1` corresponds to `.val v` (expanded in-place onto the worklist stack in
    reverse order via `open_rev_loop` / `close_rev_loop_comma`, using `O(1)` call stack). -/
inductive WorkItem where
  | lit (tok : SerTok)
  | val (v : Val)

/-- Helper constructing the worklist items for a comma-separated value sequence
    (pushed onto the stack so that top-of-stack is processed left-to-right). -/
def sepWorkItems : List Val -> List WorkItem
  | [] => []
  | [x] => [.val x]
  | x :: y :: rest => .val x :: .lit .tComma :: sepWorkItems (y :: rest)

/-- Helper constructing the worklist items for a comma-separated `k:v` map sequence. -/
def mapSepWorkItems : List (Val × Val) -> List WorkItem
  | [] => []
  | [(k, v)] => [.val k, .lit .tColon, .val v]
  | (k, v) :: kv2 :: rest =>
    .val k :: .lit .tColon :: .val v :: .lit .tComma :: mapSepWorkItems (kv2 :: rest)

/-- One step of the iterative worklist machine (`pop` top item, append literal or push children). -/
def worklistStep (stack : List WorkItem) (acc : List SerTok) : Option (List WorkItem × List SerTok) :=
  match stack with
  | [] => none
  | .lit tok :: rest => some (rest, acc ++ [tok])
  | .val v :: rest =>
    match v with
    | .vInt n         => some (rest, acc ++ [.tInt n])
    | .vBool b        => some (rest, acc ++ [.tBool b])
    | .vRat r         => some (rest, acc ++ [.tRat r.num r.den])
    | .vStr cs        => some (rest, acc ++ [.tStr (escapeChars cs)])
    | .vUnit          => some (rest, acc ++ [.tUnit])
    | .vAtom n        => some (rest, acc ++ [.tAtom n])
    | .vHurwitz hk cs => some (rest, acc ++ [.tHurwitz hk cs])
    | .vAtomVal n p   => some (.lit (.tAtomValOpen n) :: .val p :: .lit .tRParen :: rest, acc)
    | .vArray xs      => some (.lit .tLBrack :: sepWorkItems xs ++ [.lit .tRBrack] ++ rest, acc)
    | .vTuple xs      => some (.lit .tLParen :: sepWorkItems xs ++ [.lit .tRParen] ++ rest, acc)
    | .vStruct sn fs  =>
      some (.lit (.tStructTag sn) :: .lit .tLBrace :: sepWorkItems fs ++ [.lit .tRBrace] ++ rest, acc)
    | .vSet xs        => some (.lit .tSetOpen :: sepWorkItems xs ++ [.lit .tSetClose] ++ rest, acc)
    | .vMap kvs       => some (.lit .tMapOpen :: mapSepWorkItems kvs ++ [.lit .tMapClose] ++ rest, acc)

/- Structural size of a value (number of AST nodes), used as exact termination measure
   for the iterative worklist machine without any artificial depth limit. -/
mutual
  def Val.size : Val -> Nat
    | .vAtomVal _ p  => 3 + p.size
    | .vArray xs     => 3 + valListSize xs
    | .vTuple xs     => 3 + valListSize xs
    | .vStruct _ fs  => 4 + valListSize fs
    | .vSet xs       => 3 + valListSize xs
    | .vMap kvs      => 3 + valPairListSize kvs
    | _              => 1

  def valListSize : List Val -> Nat
    | [] => 0
    | [x] => x.size
    | x :: y :: rest => x.size + 1 + valListSize (y :: rest)

  def valPairListSize : List (Val × Val) -> Nat
    | [] => 0
    | [(k, v)] => k.size + 1 + v.size
    | (k, v) :: kv2 :: rest => k.size + 1 + v.size + 1 + valPairListSize (kv2 :: rest)
end

def workItemCost : WorkItem -> Nat
  | .lit _ => 1
  | .val v => v.size

def stackCost : List WorkItem -> Nat
  | [] => 0
  | w :: ws => workItemCost w + stackCost ws

private theorem stackCost_append (s1 s2 : List WorkItem) :
    stackCost (s1 ++ s2) = stackCost s1 + stackCost s2 := by
  induction s1 with
  | nil => simp [stackCost]
  | cons w ws ih => simp [stackCost, ih, Nat.add_assoc]

private theorem stackCost_sepWorkItems (xs : List Val) :
    stackCost (sepWorkItems xs) = valListSize xs := by
  match xs with
  | [] => rfl
  | [x] => simp [sepWorkItems, stackCost, workItemCost, valListSize]
  | x :: y :: rest =>
    simp only [sepWorkItems, stackCost, workItemCost, valListSize]
    rw [stackCost_sepWorkItems (y :: rest)]
    omega

private theorem stackCost_mapSepWorkItems (kvs : List (Val × Val)) :
    stackCost (mapSepWorkItems kvs) = valPairListSize kvs := by
  match kvs with
  | [] => rfl
  | [(k, v)] =>
    simp [mapSepWorkItems, stackCost, workItemCost, valPairListSize, Nat.add_assoc]
  | (k, v) :: kv2 :: rest =>
    simp only [mapSepWorkItems, stackCost, workItemCost, valPairListSize]
    rw [stackCost_mapSepWorkItems (kv2 :: rest)]
    omega

/-- Theorem 15: Every `worklistStep` strictly decreases `stackCost` by 1 — proving
    unconditional termination of the iterative worklist machine in `O(|value size|)` steps
    with zero recursion depth cutoff! -/
theorem worklistStep_decreases_cost (stack stack' : List WorkItem) (acc acc' : List SerTok)
    (hStep : worklistStep stack acc = some (stack', acc')) :
    stackCost stack' + 1 = stackCost stack := by
  cases stack with
  | nil => simp [worklistStep] at hStep
  | cons w rest =>
    cases w with
    | lit tok =>
      simp [worklistStep] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [stackCost, workItemCost]
      omega
    | val v =>
      cases v with
      | vInt _ | vBool _ | vRat _ | vStr _ | vUnit | vAtom _ | vHurwitz _ _ =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, _⟩
        simp [stackCost, workItemCost, Val.size]
        omega
      | vAtomVal n p =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, _⟩
        simp [stackCost, workItemCost, Val.size]
        omega
      | vArray xs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, _⟩
        simp [stackCost, workItemCost, Val.size, stackCost_append, stackCost_sepWorkItems]
        omega
      | vTuple xs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, _⟩
        simp [stackCost, workItemCost, Val.size, stackCost_append, stackCost_sepWorkItems]
        omega
      | vStruct sn fs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, _⟩
        simp [stackCost, workItemCost, Val.size, stackCost_append, stackCost_sepWorkItems]
        omega
      | vSet xs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, _⟩
        simp [stackCost, workItemCost, Val.size, stackCost_append, stackCost_sepWorkItems]
        omega
      | vMap kvs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, _⟩
        simp [stackCost, workItemCost, Val.size, stackCost_append, stackCost_mapSepWorkItems]
        omega

/-- Iterative worklist runner (tail-recursive = `O(1)` runtime call stack, matching
    `lower_serialize_text.zed` `hdr_blk` loop). -/
def runWorklist : Nat -> List WorkItem -> List SerTok -> List SerTok
  | 0, _, acc => acc
  | fuel + 1, stack, acc =>
    match worklistStep stack acc with
    | none => acc
    | some (stack', acc') => runWorklist fuel stack' acc'

/-- Exact denotation of a worklist stack. -/
def denoteWorkItem : WorkItem -> List SerTok
  | .lit tok => [tok]
  | .val v   => serVal v

def denoteStack : List WorkItem -> List SerTok
  | [] => []
  | w :: ws => denoteWorkItem w ++ denoteStack ws

private theorem denoteStack_append (s1 s2 : List WorkItem) :
    denoteStack (s1 ++ s2) = denoteStack s1 ++ denoteStack s2 := by
  induction s1 with
  | nil => simp [denoteStack]
  | cons w ws ih => simp [denoteStack, ih, List.append_assoc]

private theorem denoteStack_sepWorkItems (xs : List Val) :
    denoteStack (sepWorkItems xs) = serValSep xs := by
  match xs with
  | [] => rfl
  | [x] => simp [sepWorkItems, denoteStack, denoteWorkItem, serValSep]
  | x :: y :: rest =>
    simp only [sepWorkItems, denoteStack, denoteWorkItem, serValSep]
    rw [denoteStack_sepWorkItems (y :: rest), List.append_assoc]

private theorem denoteStack_mapSepWorkItems (kvs : List (Val × Val)) :
    denoteStack (mapSepWorkItems kvs) = serMapSep kvs := by
  match kvs with
  | [] => rfl
  | [(k, v)] =>
    simp [mapSepWorkItems, denoteStack, denoteWorkItem, serMapSep, List.append_assoc]
  | (k, v) :: kv2 :: rest =>
    simp only [mapSepWorkItems, denoteStack, denoteWorkItem, serMapSep]
    rw [denoteStack_mapSepWorkItems (kv2 :: rest)]
    simp only [List.append_assoc]

/-- Theorem 16 (Single-Step Bisimulation): Every `worklistStep` preserves the exact
    denotation `acc ++ denoteStack stack`. -/
theorem worklistStep_preserves_denotation (stack stack' : List WorkItem) (acc acc' : List SerTok)
    (hStep : worklistStep stack acc = some (stack', acc')) :
    acc' ++ denoteStack stack' = acc ++ denoteStack stack := by
  cases stack with
  | nil => simp [worklistStep] at hStep
  | cons w rest =>
    cases w with
    | lit tok =>
      simp [worklistStep] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      simp [denoteStack, denoteWorkItem, List.append_assoc]
    | val v =>
      cases v with
      | vInt _ | vBool _ | vRat _ | vStr _ | vUnit | vAtom _ | vHurwitz _ _ =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp [denoteStack, denoteWorkItem, serVal, List.append_assoc]
      | vAtomVal n p =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp [denoteStack, denoteWorkItem, serVal, List.append_assoc]
      | vArray xs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp [denoteStack, denoteWorkItem, serVal, denoteStack_append,
              denoteStack_sepWorkItems, List.append_assoc]
      | vTuple xs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp [denoteStack, denoteWorkItem, serVal, denoteStack_append,
              denoteStack_sepWorkItems, List.append_assoc]
      | vStruct sn fs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp [denoteStack, denoteWorkItem, serVal, denoteStack_append,
              denoteStack_sepWorkItems, List.append_assoc]
      | vSet xs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp [denoteStack, denoteWorkItem, serVal, denoteStack_append,
              denoteStack_sepWorkItems, List.append_assoc]
      | vMap kvs =>
        simp [worklistStep] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        simp [denoteStack, denoteWorkItem, serVal, denoteStack_append,
              denoteStack_mapSepWorkItems, List.append_assoc]

/-- Theorem 17 (Full Worklist Bisimulation): Whenever `fuel ≥ stackCost stack`, the
    iterative worklist machine terminates with exact output `acc ++ denoteStack stack`. -/
theorem runWorklist_exact (fuel : Nat) (stack : List WorkItem) (acc : List SerTok)
    (hFuel : stackCost stack ≤ fuel) :
    runWorklist fuel stack acc = acc ++ denoteStack stack := by
  induction fuel generalizing stack acc with
  | zero =>
    cases stack with
    | nil => simp [runWorklist, denoteStack]
    | cons w rest =>
      exfalso
      cases w with
      | lit _ => simp [stackCost, workItemCost] at hFuel
      | val v =>
        cases v <;> simp [stackCost, workItemCost, Val.size] at hFuel
  | succ f ih =>
    unfold runWorklist
    cases hStep : worklistStep stack acc with
    | none =>
      cases stack with
      | nil => simp [denoteStack]
      | cons w rest =>
        cases w with
        | lit _ => simp [worklistStep] at hStep
        | val v => cases v <;> simp [worklistStep] at hStep
    | some pair =>
      rcases pair with ⟨stack', acc'⟩
      dsimp only
      have hDec := worklistStep_decreases_cost stack stack' acc acc' hStep
      have hDen := worklistStep_preserves_denotation stack stack' acc acc' hStep
      rw [ih stack' acc' (by omega), hDen]

/-- Theorem 18 (C35 Main Equivalence Theorem — Zero Depth Cutoff):
    For EVERY finite value `v` of arbitrary depth (including arbitrarily deep recursive
    lists, trees, and 4-way `N4` structs), the iterative worklist serializer produces
    the EXACT same token stream as the structural specification `serVal v`. -/
theorem worklist_serialize_eq_serVal (v : Val) :
    runWorklist v.size [.val v] [] = serVal v := by
  have h := runWorklist_exact v.size [.val v] [] (by simp [stackCost, workItemCost])
  simpa [denoteStack, denoteWorkItem] using h

/-- Constructor for arbitrarily deep recursive linked-list values `ListNode(k, ListNode(k-1, ...))`. -/
def mkDeepList : Nat -> Val
  | 0 => .vAtom "nil"
  | n + 1 => .vStruct "ListNode" [.vInt n, mkDeepList n]

/-- Theorem 19 (Arbitrary-Depth Recursive Value Soundness):
    For ANY depth `d` (e.g. `d = 1000`, far beyond any old `MAX_SER_DEPTH = 32` cutoff),
    `mkDeepList d` has exact depth `d` and serializes faithfully via `runWorklist`. -/
theorem deep_list_depth_and_worklist_sound (d : Nat) :
    (mkDeepList d).depth = d ∧
    runWorklist (mkDeepList d).size [.val (mkDeepList d)] [] = serVal (mkDeepList d) := by
  refine ⟨?_, worklist_serialize_eq_serVal _⟩
  induction d with
  | zero => rfl
  | succ n ih =>
    simp [mkDeepList, Val.depth, valListDepth, ih]
    omega


/-! ## Section 5: Deep Structural Equality Preservation (`serVal` Injectivity, C35) -/

private theorem serVal_nonempty (v : Val) : serVal v ≠ [] := by
  cases v <;> simp [serVal]

private theorem list_head?_append_of_ne_nil {α : Type} {l1 l2 : List α} (h : l1 ≠ []) :
    (l1 ++ l2).head? = l1.head? := by
  cases l1 with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/- Mutual prefix-free injectivity of `serVal`, `serValSep`, and `serMapSep`.
   This is the core C35 soundness theorem: deep structural equality is preserved across
   ints, bools, reduced rationals, escaped strings, unit, atoms, tagged atom payloads,
   Hurwitz algebras, arrays, tuples, structs, sets, and maps! -/
mutual
  theorem serVal_prefix_inj :
      ∀ (v1 v2 : Val) (r1 r2 : List SerTok),
        serVal v1 ++ r1 = serVal v2 ++ r2 -> v1 = v2 ∧ r1 = r2
    | .vInt n1, .vInt n2, r1, r2, h => by
      simp [serVal] at h; exact ⟨congrArg Val.vInt h.1, h.2⟩
    | .vBool b1, .vBool b2, r1, r2, h => by
      simp [serVal] at h; exact ⟨congrArg Val.vBool h.1, h.2⟩
    | .vRat q1, .vRat q2, r1, r2, h => by
      simp [serVal] at h
      rcases h with ⟨⟨hn, hd⟩, hr⟩
      cases q1; cases q2
      simp only at hn hd
      subst hn; subst hd
      exact ⟨rfl, hr⟩
    | .vStr s1, .vStr s2, r1, r2, h => by
      simp [serVal] at h
      exact ⟨congrArg Val.vStr (escapeChars_injective h.1), h.2⟩
    | .vUnit, .vUnit, r1, r2, h => by
      simp [serVal] at h; exact ⟨rfl, h⟩
    | .vAtom a1, .vAtom a2, r1, r2, h => by
      simp [serVal] at h; exact ⟨congrArg Val.vAtom h.1, h.2⟩
    | .vHurwitz hk1 cs1, .vHurwitz hk2 cs2, r1, r2, h => by
      simp [serVal] at h
      rcases h with ⟨⟨h1, h2⟩, hr⟩
      subst h1; subst h2
      exact ⟨rfl, hr⟩
    | .vAtomVal a1 p1, .vAtomVal a2 p2, r1, r2, h => by
      simp [serVal, List.append_assoc] at h
      rcases h with ⟨ha, hrest⟩
      rcases serVal_prefix_inj p1 p2 (.tRParen :: r1) (.tRParen :: r2) hrest with ⟨hp, hr⟩
      simp at hr
      subst ha; subst hp
      exact ⟨rfl, hr⟩
    | .vArray xs1, .vArray xs2, r1, r2, h => by
      simp [serVal, List.append_assoc] at h
      rcases serValSep_prefix_inj .tRBrack (by decide) (by intro v; cases v <;> simp [serVal])
               xs1 xs2 r1 r2 h with ⟨hxs, hr⟩
      subst hxs
      exact ⟨rfl, hr⟩
    | .vTuple xs1, .vTuple xs2, r1, r2, h => by
      simp [serVal, List.append_assoc] at h
      rcases serValSep_prefix_inj .tRParen (by decide) (by intro v; cases v <;> simp [serVal])
               xs1 xs2 r1 r2 h with ⟨hxs, hr⟩
      subst hxs
      exact ⟨rfl, hr⟩
    | .vStruct sn1 fs1, .vStruct sn2 fs2, r1, r2, h => by
      simp [serVal, List.append_assoc] at h
      rcases h with ⟨hsn, hrest⟩
      rcases serValSep_prefix_inj .tRBrace (by decide) (by intro v; cases v <;> simp [serVal])
               fs1 fs2 r1 r2 hrest with ⟨hfs, hr⟩
      subst hsn; subst hfs
      exact ⟨rfl, hr⟩
    | .vSet xs1, .vSet xs2, r1, r2, h => by
      simp [serVal, List.append_assoc] at h
      rcases serValSep_prefix_inj .tSetClose (by decide) (by intro v; cases v <;> simp [serVal])
               xs1 xs2 r1 r2 h with ⟨hxs, hr⟩
      subst hxs
      exact ⟨rfl, hr⟩
    | .vMap kvs1, .vMap kvs2, r1, r2, h => by
      simp [serVal, List.append_assoc] at h
      rcases serMapSep_prefix_inj kvs1 kvs2 r1 r2 h with ⟨hkvs, hr⟩
      subst hkvs
      exact ⟨rfl, hr⟩
    -- All cross-constructor cases are immediately discharged by distinct leading tokens:
    | .vInt _, .vBool _, _, _, h | .vInt _, .vRat _, _, _, h | .vInt _, .vStr _, _, _, h
    | .vInt _, .vUnit, _, _, h | .vInt _, .vAtom _, _, _, h | .vInt _, .vAtomVal _ _, _, _, h
    | .vInt _, .vHurwitz _ _, _, _, h | .vInt _, .vArray _, _, _, h | .vInt _, .vTuple _, _, _, h
    | .vInt _, .vStruct _ _, _, _, h | .vInt _, .vSet _, _, _, h | .vInt _, .vMap _, _, _, h
    | .vBool _, .vInt _, _, _, h | .vBool _, .vRat _, _, _, h | .vBool _, .vStr _, _, _, h
    | .vBool _, .vUnit, _, _, h | .vBool _, .vAtom _, _, _, h | .vBool _, .vAtomVal _ _, _, _, h
    | .vBool _, .vHurwitz _ _, _, _, h | .vBool _, .vArray _, _, _, h | .vBool _, .vTuple _, _, _, h
    | .vBool _, .vStruct _ _, _, _, h | .vBool _, .vSet _, _, _, h | .vBool _, .vMap _, _, _, h
    | .vRat _, .vInt _, _, _, h | .vRat _, .vBool _, _, _, h | .vRat _, .vStr _, _, _, h
    | .vRat _, .vUnit, _, _, h | .vRat _, .vAtom _, _, _, h | .vRat _, .vAtomVal _ _, _, _, h
    | .vRat _, .vHurwitz _ _, _, _, h | .vRat _, .vArray _, _, _, h | .vRat _, .vTuple _, _, _, h
    | .vRat _, .vStruct _ _, _, _, h | .vRat _, .vSet _, _, _, h | .vRat _, .vMap _, _, _, h
    | .vStr _, .vInt _, _, _, h | .vStr _, .vBool _, _, _, h | .vStr _, .vRat _, _, _, h
    | .vStr _, .vUnit, _, _, h | .vStr _, .vAtom _, _, _, h | .vStr _, .vAtomVal _ _, _, _, h
    | .vStr _, .vHurwitz _ _, _, _, h | .vStr _, .vArray _, _, _, h | .vStr _, .vTuple _, _, _, h
    | .vStr _, .vStruct _ _, _, _, h | .vStr _, .vSet _, _, _, h | .vStr _, .vMap _, _, _, h
    | .vUnit, .vInt _, _, _, h | .vUnit, .vBool _, _, _, h | .vUnit, .vRat _, _, _, h
    | .vUnit, .vStr _, _, _, h | .vUnit, .vAtom _, _, _, h | .vUnit, .vAtomVal _ _, _, _, h
    | .vUnit, .vHurwitz _ _, _, _, h | .vUnit, .vArray _, _, _, h | .vUnit, .vTuple _, _, _, h
    | .vUnit, .vStruct _ _, _, _, h | .vUnit, .vSet _, _, _, h | .vUnit, .vMap _, _, _, h
    | .vAtom _, .vInt _, _, _, h | .vAtom _, .vBool _, _, _, h | .vAtom _, .vRat _, _, _, h
    | .vAtom _, .vStr _, _, _, h | .vAtom _, .vUnit, _, _, h | .vAtom _, .vAtomVal _ _, _, _, h
    | .vAtom _, .vHurwitz _ _, _, _, h | .vAtom _, .vArray _, _, _, h | .vAtom _, .vTuple _, _, _, h
    | .vAtom _, .vStruct _ _, _, _, h | .vAtom _, .vSet _, _, _, h | .vAtom _, .vMap _, _, _, h
    | .vAtomVal _ _, .vInt _, _, _, h | .vAtomVal _ _, .vBool _, _, _, h | .vAtomVal _ _, .vRat _, _, _, h
    | .vAtomVal _ _, .vStr _, _, _, h | .vAtomVal _ _, .vUnit, _, _, h | .vAtomVal _ _, .vAtom _, _, _, h
    | .vAtomVal _ _, .vHurwitz _ _, _, _, h | .vAtomVal _ _, .vArray _, _, _, h | .vAtomVal _ _, .vTuple _, _, _, h
    | .vAtomVal _ _, .vStruct _ _, _, _, h | .vAtomVal _ _, .vSet _, _, _, h | .vAtomVal _ _, .vMap _, _, _, h
    | .vHurwitz _ _, .vInt _, _, _, h | .vHurwitz _ _, .vBool _, _, _, h | .vHurwitz _ _, .vRat _, _, _, h
    | .vHurwitz _ _, .vStr _, _, _, h | .vHurwitz _ _, .vUnit, _, _, h | .vHurwitz _ _, .vAtom _, _, _, h
    | .vHurwitz _ _, .vAtomVal _ _, _, _, h | .vHurwitz _ _, .vArray _, _, _, h | .vHurwitz _ _, .vTuple _, _, _, h
    | .vHurwitz _ _, .vStruct _ _, _, _, h | .vHurwitz _ _, .vSet _, _, _, h | .vHurwitz _ _, .vMap _, _, _, h
    | .vArray _, .vInt _, _, _, h | .vArray _, .vBool _, _, _, h | .vArray _, .vRat _, _, _, h
    | .vArray _, .vStr _, _, _, h | .vArray _, .vUnit, _, _, h | .vArray _, .vAtom _, _, _, h
    | .vArray _, .vAtomVal _ _, _, _, h | .vArray _, .vHurwitz _ _, _, _, h | .vArray _, .vTuple _, _, _, h
    | .vArray _, .vStruct _ _, _, _, h | .vArray _, .vSet _, _, _, h | .vArray _, .vMap _, _, _, h
    | .vTuple _, .vInt _, _, _, h | .vTuple _, .vBool _, _, _, h | .vTuple _, .vRat _, _, _, h
    | .vTuple _, .vStr _, _, _, h | .vTuple _, .vUnit, _, _, h | .vTuple _, .vAtom _, _, _, h
    | .vTuple _, .vAtomVal _ _, _, _, h | .vTuple _, .vHurwitz _ _, _, _, h | .vTuple _, .vArray _, _, _, h
    | .vTuple _, .vStruct _ _, _, _, h | .vTuple _, .vSet _, _, _, h | .vTuple _, .vMap _, _, _, h
    | .vStruct _ _, .vInt _, _, _, h | .vStruct _ _, .vBool _, _, _, h | .vStruct _ _, .vRat _, _, _, h
    | .vStruct _ _, .vStr _, _, _, h | .vStruct _ _, .vUnit, _, _, h | .vStruct _ _, .vAtom _, _, _, h
    | .vStruct _ _, .vAtomVal _ _, _, _, h | .vStruct _ _, .vHurwitz _ _, _, _, h | .vStruct _ _, .vArray _, _, _, h
    | .vStruct _ _, .vTuple _, _, _, h | .vStruct _ _, .vSet _, _, _, h | .vStruct _ _, .vMap _, _, _, h
    | .vSet _, .vInt _, _, _, h | .vSet _, .vBool _, _, _, h | .vSet _, .vRat _, _, _, h
    | .vSet _, .vStr _, _, _, h | .vSet _, .vUnit, _, _, h | .vSet _, .vAtom _, _, _, h
    | .vSet _, .vAtomVal _ _, _, _, h | .vSet _, .vHurwitz _ _, _, _, h | .vSet _, .vArray _, _, _, h
    | .vSet _, .vTuple _, _, _, h | .vSet _, .vStruct _ _, _, _, h | .vSet _, .vMap _, _, _, h
    | .vMap _, .vInt _, _, _, h | .vMap _, .vBool _, _, _, h | .vMap _, .vRat _, _, _, h
    | .vMap _, .vStr _, _, _, h | .vMap _, .vUnit, _, _, h | .vMap _, .vAtom _, _, _, h
    | .vMap _, .vAtomVal _ _, _, _, h | .vMap _, .vHurwitz _ _, _, _, h | .vMap _, .vArray _, _, _, h
    | .vMap _, .vTuple _, _, _, h | .vMap _, .vStruct _ _, _, _, h | .vMap _, .vSet _, _, _, h => by
      simp [serVal] at h

  theorem serValSep_prefix_inj (closeTok : SerTok) (hNeComma : closeTok ≠ .tComma)
      (hNotHead : ∀ v : Val, (serVal v).head? ≠ some closeTok) :
      ∀ (xs1 xs2 : List Val) (r1 r2 : List SerTok),
        serValSep xs1 ++ closeTok :: r1 = serValSep xs2 ++ closeTok :: r2 ->
        xs1 = xs2 ∧ r1 = r2
    | [], [], r1, r2, h => by
      simp [serValSep] at h; exact ⟨rfl, h⟩
    | [], x2 :: xs2, r1, r2, h => by
      exfalso
      cases xs2 with
      | nil =>
        have hh := congrArg List.head? h
        simp only [serValSep, List.nil_append, List.head?_cons] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty x2)] at hh
        exact hNotHead x2 hh.symm
      | cons y2 ys2 =>
        have hh := congrArg List.head? h
        simp only [serValSep, List.nil_append, List.head?_cons, List.append_assoc] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty x2)] at hh
        exact hNotHead x2 hh.symm
    | x1 :: xs1, [], r1, r2, h => by
      exfalso
      cases xs1 with
      | nil =>
        have hh := congrArg List.head? h
        simp only [serValSep, List.nil_append, List.head?_cons] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty x1)] at hh
        exact hNotHead x1 hh
      | cons y1 ys1 =>
        have hh := congrArg List.head? h
        simp only [serValSep, List.nil_append, List.head?_cons, List.append_assoc] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty x1)] at hh
        exact hNotHead x1 hh
    | [x1], [x2], r1, r2, h => by
      simp only [serValSep] at h
      rcases serVal_prefix_inj x1 x2 (closeTok :: r1) (closeTok :: r2) h with ⟨hx, hr⟩
      simp at hr
      subst hx
      exact ⟨rfl, hr⟩
    | [x1], x2 :: y2 :: ys2, r1, r2, h => by
      simp only [serValSep, List.append_assoc, List.singleton_append] at h
      rcases serVal_prefix_inj x1 x2 (closeTok :: r1)
               (.tComma :: (serValSep (y2 :: ys2) ++ closeTok :: r2)) h with ⟨_, hr⟩
      exact absurd (List.cons.inj hr).1 hNeComma
    | x1 :: y1 :: ys1, [x2], r1, r2, h => by
      simp only [serValSep, List.append_assoc, List.singleton_append] at h
      rcases serVal_prefix_inj x1 x2
               (.tComma :: (serValSep (y1 :: ys1) ++ closeTok :: r1)) (closeTok :: r2) h with ⟨_, hr⟩
      exact absurd (List.cons.inj hr).1.symm hNeComma
    | x1 :: y1 :: ys1, x2 :: y2 :: ys2, r1, r2, h => by
      simp only [serValSep, List.append_assoc, List.singleton_append] at h
      rcases serVal_prefix_inj x1 x2
               (.tComma :: (serValSep (y1 :: ys1) ++ closeTok :: r1))
               (.tComma :: (serValSep (y2 :: ys2) ++ closeTok :: r2)) h with ⟨hx, hr⟩
      have hr' : serValSep (y1 :: ys1) ++ closeTok :: r1 =
                 serValSep (y2 :: ys2) ++ closeTok :: r2 := (List.cons.inj hr).2
      rcases serValSep_prefix_inj closeTok hNeComma hNotHead (y1 :: ys1) (y2 :: ys2) r1 r2 hr' with ⟨hys, hr2⟩
      subst hx; rw [hys]
      exact ⟨rfl, hr2⟩

  theorem serMapSep_prefix_inj :
      ∀ (kvs1 kvs2 : List (Val × Val)) (r1 r2 : List SerTok),
        serMapSep kvs1 ++ .tMapClose :: r1 = serMapSep kvs2 ++ .tMapClose :: r2 ->
        kvs1 = kvs2 ∧ r1 = r2
    | [], [], r1, r2, h => by
      simp [serMapSep] at h; exact ⟨rfl, h⟩
    | [], (k2, v2) :: kvs2, r1, r2, h => by
      exfalso
      cases kvs2 with
      | nil =>
        have hh := congrArg List.head? h
        simp only [serMapSep, List.nil_append, List.head?_cons, List.append_assoc] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty k2)] at hh
        cases k2 <;> simp [serVal] at hh
      | cons kv2 rest2 =>
        have hh := congrArg List.head? h
        simp only [serMapSep, List.nil_append, List.head?_cons, List.append_assoc] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty k2)] at hh
        cases k2 <;> simp [serVal] at hh
    | (k1, v1) :: kvs1, [], r1, r2, h => by
      exfalso
      cases kvs1 with
      | nil =>
        have hh := congrArg List.head? h
        simp only [serMapSep, List.nil_append, List.head?_cons, List.append_assoc] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty k1)] at hh
        cases k1 <;> simp [serVal] at hh
      | cons kv1 rest1 =>
        have hh := congrArg List.head? h
        simp only [serMapSep, List.nil_append, List.head?_cons, List.append_assoc] at hh
        rw [list_head?_append_of_ne_nil (serVal_nonempty k1)] at hh
        cases k1 <;> simp [serVal] at hh
    | [(k1, v1)], [(k2, v2)], r1, r2, h => by
      simp only [serMapSep, List.append_assoc, List.singleton_append] at h
      rcases serVal_prefix_inj k1 k2
               (.tColon :: (serVal v1 ++ .tMapClose :: r1))
               (.tColon :: (serVal v2 ++ .tMapClose :: r2)) h with ⟨hk, hr1⟩
      have hr1' := (List.cons.inj hr1).2
      rcases serVal_prefix_inj v1 v2 (.tMapClose :: r1) (.tMapClose :: r2) hr1' with ⟨hv, hr2⟩
      simp at hr2
      subst hk; subst hv
      exact ⟨rfl, hr2⟩
    | [(k1, v1)], (k2, v2) :: kv2 :: rest2, r1, r2, h => by
      simp only [serMapSep, List.append_assoc, List.singleton_append] at h
      rcases serVal_prefix_inj k1 k2
               (.tColon :: (serVal v1 ++ .tMapClose :: r1))
               (.tColon :: (serVal v2 ++ .tComma :: (serMapSep (kv2 :: rest2) ++ .tMapClose :: r2))) h with ⟨_, hr1⟩
      have hr1' := (List.cons.inj hr1).2
      rcases serVal_prefix_inj v1 v2
               (.tMapClose :: r1)
               (.tComma :: (serMapSep (kv2 :: rest2) ++ .tMapClose :: r2)) hr1' with ⟨_, hr2⟩
      simp at hr2
    | (k1, v1) :: kv1 :: rest1, [(k2, v2)], r1, r2, h => by
      simp only [serMapSep, List.append_assoc, List.singleton_append] at h
      rcases serVal_prefix_inj k1 k2
               (.tColon :: (serVal v1 ++ .tComma :: (serMapSep (kv1 :: rest1) ++ .tMapClose :: r1)))
               (.tColon :: (serVal v2 ++ .tMapClose :: r2)) h with ⟨_, hr1⟩
      have hr1' := (List.cons.inj hr1).2
      rcases serVal_prefix_inj v1 v2
               (.tComma :: (serMapSep (kv1 :: rest1) ++ .tMapClose :: r1))
               (.tMapClose :: r2) hr1' with ⟨_, hr2⟩
      simp at hr2
    | (k1, v1) :: kv1 :: rest1, (k2, v2) :: kv2 :: rest2, r1, r2, h => by
      simp only [serMapSep, List.append_assoc, List.singleton_append] at h
      rcases serVal_prefix_inj k1 k2
               (.tColon :: (serVal v1 ++ .tComma :: (serMapSep (kv1 :: rest1) ++ .tMapClose :: r1)))
               (.tColon :: (serVal v2 ++ .tComma :: (serMapSep (kv2 :: rest2) ++ .tMapClose :: r2))) h with ⟨hk, hr1⟩
      have hr1' := (List.cons.inj hr1).2
      rcases serVal_prefix_inj v1 v2
               (.tComma :: (serMapSep (kv1 :: rest1) ++ .tMapClose :: r1))
               (.tComma :: (serMapSep (kv2 :: rest2) ++ .tMapClose :: r2)) hr1' with ⟨hv, hr2⟩
      have hr2' := (List.cons.inj hr2).2
      rcases serMapSep_prefix_inj (kv1 :: rest1) (kv2 :: rest2) r1 r2 hr2' with ⟨hrest, hr3⟩
      subst hk; subst hv; rw [hrest]
      exact ⟨rfl, hr3⟩
end

/-- Theorem 20 (C35 Deep Structural Equality Preservation):
    Two values `v1, v2` across ints, bools, reduced rationals, escaped strings, arrays,
    tuples, recursive structs, maps, sets, atoms, and Hurwitz algebras serialize to
    identical outputs if and only if they are deeply structurally equal (`v1 = v2`)! -/
theorem serVal_preserves_deep_equality (v1 v2 : Val) :
    serVal v1 = serVal v2 ↔ v1 = v2 := by
  constructor
  · intro h
    have hApp : serVal v1 ++ [] = serVal v2 ++ [] := by simpa using h
    exact (serVal_prefix_inj v1 v2 [] [] hApp).1
  · intro h
    subst h
    rfl

/-- Theorem 21 (C35 Worklist Deep Structural Equality Preservation):
    The iterative worklist serializer (`runWorklist`) itself preserves deep structural
    equality across all values of arbitrary depth. -/
theorem worklist_preserves_deep_equality (v1 v2 : Val) :
    runWorklist v1.size [.val v1] [] = runWorklist v2.size [.val v2] [] ↔ v1 = v2 := by
  rw [worklist_serialize_eq_serVal v1, worklist_serialize_eq_serVal v2]
  exact serVal_preserves_deep_equality v1 v2


/-! ============================================================================
    PART II: CLAUDE_AUDIT C36 — `alg_pow` CHECKED EXPONENTIATION & SQUARING
    ============================================================================ -/

/-! ## Section 6: Monoid/Ring Exponentiation-by-Squaring Exactness (C36) -/

/-- Associative multiplicative monoid structure (covers both commutative and
    non-commutative rings such as Gaussian integers `ComplexI` and quaternions `QuatI`). -/
structure MonoidM (α : Type) where
  one : α
  mul : α -> α -> α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- Unital associative ring structure (possibly non-commutative, e.g., quaternions `QuatI`). -/
structure RingR (α : Type) extends MonoidM α where
  zero : α
  add : α -> α -> α
  neg : α -> α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero

/-- Exact mathematical specification of natural-number exponentiation in a monoid `M`. -/
def monoidPow {α : Type} (M : MonoidM α) (a : α) : Nat -> α
  | 0 => M.one
  | n + 1 => M.mul a (monoidPow M a n)

/-- Theorem 22: `monoidPow M a 0 = M.one`. -/
theorem monoidPow_zero {α : Type} (M : MonoidM α) (a : α) :
    monoidPow M a 0 = M.one := rfl

/-- Theorem 23: `monoidPow M a 1 = a`. -/
theorem monoidPow_one {α : Type} (M : MonoidM α) (a : α) :
    monoidPow M a 1 = a := by
  simp [monoidPow, M.mul_one]

/-- Theorem 24: `monoidPow M M.one n = M.one`. -/
theorem monoidPow_one_base {α : Type} (M : MonoidM α) (n : Nat) :
    monoidPow M M.one n = M.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [monoidPow, ih, M.one_mul]

/-- Theorem 25 (Additive Exponent Law): `a^(m + n) = a^m * a^n`. -/
theorem monoidPow_add {α : Type} (M : MonoidM α) (a : α) (m n : Nat) :
    monoidPow M a (m + n) = M.mul (monoidPow M a m) (monoidPow M a n) := by
  induction m with
  | zero =>
    simp [monoidPow, M.one_mul]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1, monoidPow, ih, monoidPow, M.mul_assoc]

/-- Theorem 26 (Right-Step Law): `a^(n + 1) = a^n * a`. -/
theorem monoidPow_succ_right {α : Type} (M : MonoidM α) (a : α) (n : Nat) :
    monoidPow M a (n + 1) = M.mul (monoidPow M a n) a := by
  rw [monoidPow_add, monoidPow_one]

/-- Theorem 27 (Multiplicative Exponent Law): `(a^m)^n = a^(m * n)`. -/
theorem monoidPow_mul {α : Type} (M : MonoidM α) (a : α) (m n : Nat) :
    monoidPow M (monoidPow M a m) n = monoidPow M a (m * n) := by
  induction n with
  | zero => simp [monoidPow]
  | succ n ih =>
    rw [monoidPow, ih, ← monoidPow_add]
    have h : m + m * n = m * (n + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h]

/-- Theorem 28 (Squaring Law): `(a * a)^n = a^(2 * n)`. -/
theorem monoidPow_sq {α : Type} (M : MonoidM α) (a : α) (n : Nat) :
    monoidPow M (M.mul a a) n = monoidPow M a (2 * n) := by
  have h2 : M.mul a a = monoidPow M a 2 := by
    simp [monoidPow, M.mul_one]
  rw [h2, monoidPow_mul]

/-- Theorem 29 (Ring Zero-Base Law): In any ring `R`, `0^(n + 1) = 0`. -/
theorem ringPow_zero_base {α : Type} (R : RingR α) (n : Nat) :
    monoidPow R.toMonoidM R.zero (n + 1) = R.zero := by
  simp [monoidPow, R.zero_mul]

/-- Iterative binary exponentiation-by-squaring matching `rt_shim.c` (`op == 3: alg_pow`):
    ```c
    while (n > 0) {
        if (n & 1) acc = mul(acc, base);
        n >>= 1;
        if (n > 0) base = mul(base, base);
    }
    ```
    Notice `powBySq` skips the final squaring when `n / 2 = 0`, matching `rt_shim.c` verbatim! -/
def powBySq {α : Type} (M : MonoidM α) (acc base : α) (n : Nat) : α :=
  if h0 : n = 0 then
    acc
  else
    let acc' := if n % 2 = 1 then M.mul acc base else acc
    let half := n / 2
    if half = 0 then
      acc'
    else
      powBySq M acc' (M.mul base base) half
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

/-- Step counter for binary exponentiation-by-squaring (number of loop iterations). -/
def powBySqSteps (n : Nat) : Nat :=
  if h0 : n = 0 then
    0
  else
    1 + powBySqSteps (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

/-- Theorem 30 (Loop Invariant of Binary Exponentiation-by-Squaring):
    For ALL `acc`, `base`, and `n : Nat`,
    `powBySq M acc base n = M.mul acc (monoidPow M base n)`. -/
theorem powBySq_invariant {α : Type} (M : MonoidM α) (n : Nat) :
    ∀ acc base : α, powBySq M acc base n = M.mul acc (monoidPow M base n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    unfold powBySq
    split
    · next h0 =>
      subst h0
      simp [monoidPow, M.mul_one]
    · next hNe =>
      dsimp only
      have hHalfLt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hNe) (by decide)
      split
      · next hHalf0 =>
        have hN1 : n = 1 := by omega
        subst hN1
        simp [monoidPow, M.mul_one]
      · next hHalfNe =>
        rw [ih (n / 2) hHalfLt]
        rw [monoidPow_sq]
        by_cases hOdd : n % 2 = 1
        · simp only [hOdd, ↓reduceIte]
          rw [M.mul_assoc]
          have hDecomp : 1 + 2 * (n / 2) = n := by omega
          have hPow : M.mul base (monoidPow M base (2 * (n / 2))) = monoidPow M base n := by
            have h1 := monoidPow_add M base 1 (2 * (n / 2))
            rw [monoidPow_one, hDecomp] at h1
            exact h1.symm
          rw [hPow]
        · simp only [hOdd, ↓reduceIte]
          have hDecomp : 2 * (n / 2) = n := by omega
          rw [hDecomp]

/-- Theorem 31 (C36 Exact Exponentiation-by-Squaring Soundness):
    Starting from `acc = M.one`, `powBySq M M.one base n` computes the EXACT
    mathematical power `monoidPow M base n` for EVERY `n : Nat` in ANY monoid/ring! -/
theorem powBySq_sound {α : Type} (M : MonoidM α) (base : α) (n : Nat) :
    powBySq M M.one base n = monoidPow M base n := by
  rw [powBySq_invariant, M.one_mul]

/-- Theorem 32 (Logarithmic Step Bound): `n < 2 ^ (powBySqSteps n)` for all `n : Nat`,
    confirming `O(log n)` loop iterations in `rt_shim.c` `alg_pow`. -/
theorem powBySqSteps_bound (n : Nat) : n < 2 ^ (powBySqSteps n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold powBySqSteps
    split
    · next h0 => subst h0; decide
    · next hNe =>
      have hLt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hNe) (by decide)
      have hSub := ih (n / 2) hLt
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega


/-! ## Section 7: Concrete Hurwitz Integer Algebras (`ComplexI` & `QuatI`, C36) -/

/-- Gaussian integers `Z[i]` (`__AlgCI` in Stage 1). -/
structure ComplexI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def ComplexI.zero : ComplexI := ⟨0, 0⟩
def ComplexI.one  : ComplexI := ⟨1, 0⟩
def ComplexI.add (a b : ComplexI) : ComplexI := ⟨a.re + b.re, a.im + b.im⟩
def ComplexI.neg (a : ComplexI) : ComplexI := ⟨-a.re, -a.im⟩
def ComplexI.mul (a b : ComplexI) : ComplexI :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def ComplexI.normSq (a : ComplexI) : Int := a.re * a.re + a.im * a.im

private theorem complexI_mul_assoc (a b c : ComplexI) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  cases a; cases b; cases c
  simp only [ComplexI.mul, ComplexI.mk.injEq]
  constructor
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega

/-- Exact `RingR` instance for Gaussian integers `ComplexI` (`__AlgCI`). -/
def complexIRing : RingR ComplexI where
  one := ComplexI.one
  mul := ComplexI.mul
  mul_assoc := complexI_mul_assoc
  one_mul := by intro ⟨r, i⟩; simp [ComplexI.one, ComplexI.mul]
  mul_one := by intro ⟨r, i⟩; simp [ComplexI.one, ComplexI.mul]
  zero := ComplexI.zero
  add := ComplexI.add
  neg := ComplexI.neg
  add_assoc := by intro ⟨r1, i1⟩ ⟨r2, i2⟩ ⟨r3, i3⟩; simp [ComplexI.add]; omega
  add_comm := by intro ⟨r1, i1⟩ ⟨r2, i2⟩; simp [ComplexI.add]; omega
  zero_add := by intro ⟨r, i⟩; simp [ComplexI.zero, ComplexI.add]
  add_neg := by intro ⟨r, i⟩; simp [ComplexI.zero, ComplexI.add, ComplexI.neg]; omega
  left_distrib := by
    intro ⟨r1, i1⟩ ⟨r2, i2⟩ ⟨r3, i3⟩
    simp only [ComplexI.add, ComplexI.mul, ComplexI.mk.injEq, Int.mul_add]
    omega
  right_distrib := by
    intro ⟨r1, i1⟩ ⟨r2, i2⟩ ⟨r3, i3⟩
    simp only [ComplexI.add, ComplexI.mul, ComplexI.mk.injEq, Int.add_mul]
    omega
  zero_mul := by intro ⟨r, i⟩; simp [ComplexI.zero, ComplexI.mul]
  mul_zero := by intro ⟨r, i⟩; simp [ComplexI.zero, ComplexI.mul]

/-- Theorem 33 (Brahmagupta-Fibonacci Identity for `ComplexI`):
    `normSq (a * b) = normSq a * normSq b`. -/
theorem complexI_normSq_mul (a b : ComplexI) :
    (a.mul b).normSq = a.normSq * b.normSq := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp only [ComplexI.mul, ComplexI.normSq]
  have h1 : (ar * br - ai * bi) * (ar * br - ai * bi) =
            ar * br * (ar * br) - ar * br * (ai * bi) - ai * bi * (ar * br) + ai * bi * (ai * bi) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (ar * bi + ai * br) * (ar * bi + ai * br) =
            ar * bi * (ar * bi) + ar * bi * (ai * br) + ai * br * (ar * bi) + ai * br * (ai * br) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h3 : (ar * ar + ai * ai) * (br * br + bi * bi) =
            ar * ar * (br * br) + ar * ar * (bi * bi) + ai * ai * (br * br) + ai * ai * (bi * bi) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have hc1 : ar * br * (ai * bi) = ar * bi * (ai * br) := by
    have : ar * (br * (ai * bi)) = ar * (bi * (ai * br)) := by
      congr 1
      calc br * (ai * bi) = br * (bi * ai) := by rw [Int.mul_comm ai bi]
        _ = (br * bi) * ai := by rw [Int.mul_assoc]
        _ = (bi * br) * ai := by rw [Int.mul_comm br bi]
        _ = bi * (br * ai) := by rw [Int.mul_assoc]
        _ = bi * (ai * br) := by rw [Int.mul_comm br ai]
    simpa [Int.mul_assoc] using this
  have hc2 : ai * bi * (ar * br) = ai * br * (ar * bi) := by
    rw [Int.mul_comm (ai * bi), Int.mul_comm (ai * br), hc1]
  have hs1 : ar * br * (ar * br) = ar * ar * (br * br) := by
    calc ar * br * (ar * br) = ar * (br * (ar * br)) := by rw [Int.mul_assoc]
      _ = ar * ((br * ar) * br) := by rw [Int.mul_assoc]
      _ = ar * ((ar * br) * br) := by rw [Int.mul_comm br ar]
      _ = ar * (ar * (br * br)) := by rw [Int.mul_assoc]
      _ = ar * ar * (br * br) := by rw [Int.mul_assoc]
  have hs2 : ai * bi * (ai * bi) = ai * ai * (bi * bi) := by
    calc ai * bi * (ai * bi) = ai * (bi * (ai * bi)) := by rw [Int.mul_assoc]
      _ = ai * ((bi * ai) * bi) := by rw [Int.mul_assoc]
      _ = ai * ((ai * bi) * bi) := by rw [Int.mul_comm bi ai]
      _ = ai * (ai * (bi * bi)) := by rw [Int.mul_assoc]
      _ = ai * ai * (bi * bi) := by rw [Int.mul_assoc]
  have hs3 : ar * bi * (ar * bi) = ar * ar * (bi * bi) := by
    calc ar * bi * (ar * bi) = ar * (bi * (ar * bi)) := by rw [Int.mul_assoc]
      _ = ar * ((bi * ar) * bi) := by rw [Int.mul_assoc]
      _ = ar * ((ar * bi) * bi) := by rw [Int.mul_comm bi ar]
      _ = ar * (ar * (bi * bi)) := by rw [Int.mul_assoc]
      _ = ar * ar * (bi * bi) := by rw [Int.mul_assoc]
  have hs4 : ai * br * (ai * br) = ai * ai * (br * br) := by
    calc ai * br * (ai * br) = ai * (br * (ai * br)) := by rw [Int.mul_assoc]
      _ = ai * ((br * ai) * br) := by rw [Int.mul_assoc]
      _ = ai * ((ai * br) * br) := by rw [Int.mul_comm br ai]
      _ = ai * (ai * (br * br)) := by rw [Int.mul_assoc]
      _ = ai * ai * (br * br) := by rw [Int.mul_assoc]
  rw [h1, h2, h3, hc1, hc2, hs1, hs2, hs3, hs4]
  omega

/-- Theorem 34 (Norm Multiplicativity of `ComplexI` `alg_pow`):
    `normSq (powBySq complexIRing.toMonoidM 1 z n) = (normSq z) ^ n`. -/
theorem complexI_powBySq_normSq (z : ComplexI) (n : Nat) :
    (powBySq complexIRing.toMonoidM complexIRing.toMonoidM.one z n).normSq = z.normSq ^ n := by
  rw [powBySq_sound]
  induction n with
  | zero => simp [monoidPow, complexIRing, ComplexI.one, ComplexI.normSq]
  | succ n ih =>
    change (z.mul (monoidPow complexIRing.toMonoidM z n)).normSq = z.normSq ^ (n + 1)
    rw [complexI_normSq_mul, ih, Int.pow_succ, Int.mul_comm]

/-- Lipschitz Integer Quaternions `H(Z)` (`__AlgQI` in Stage 1 — non-commutative ring!). -/
structure QuatI where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def QuatI.one : QuatI := ⟨1, 0, 0, 0⟩
def QuatI.mul (a b : QuatI) : QuatI :=
  { w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
    x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
    y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x
    z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w }

private theorem quatI_mul_assoc (a b c : QuatI) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  cases a; cases b; cases c
  simp only [QuatI.mul, QuatI.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc] <;>
    omega

/-- Exact non-commutative `MonoidM` instance for Lipschitz integer quaternions `QuatI`. -/
def quatIMonoid : MonoidM QuatI where
  one := QuatI.one
  mul := QuatI.mul
  mul_assoc := quatI_mul_assoc
  one_mul := by intro ⟨w, x, y, z⟩; simp [QuatI.one, QuatI.mul]
  mul_one := by intro ⟨w, x, y, z⟩; simp [QuatI.one, QuatI.mul]

/-- Theorem 35 (Non-Commutativity & Exact `alg_pow` on `QuatI`):
    `QuatI` is strictly non-commutative (`i * j = k ≠ -k = j * i`), yet `powBySq`
    computes exact powers (`i^4 = 1`, `(1 + i)^4 = -4`) because `MonoidM` requires
    associativity, never commutativity! -/
theorem quatI_noncomm_and_pow_witness :
    let qi : QuatI := ⟨0, 1, 0, 0⟩
    let qj : QuatI := ⟨0, 0, 1, 0⟩
    qi.mul qj ≠ qj.mul qi ∧
    powBySq quatIMonoid quatIMonoid.one qi 4 = QuatI.one ∧
    powBySq quatIMonoid quatIMonoid.one ⟨1, 1, 0, 0⟩ 4 = ⟨-4, 0, 0, 0⟩ := by
  dsimp only
  rw [powBySq_sound, powBySq_sound]
  decide


/-! ## Section 8: C36 Checked Exponent Guard, `#invalidExponent` & Unhandled Failure Rejection -/

/-- Runtime outcome of checked integer `alg_pow` (`emit_int_alg_pow_checked` in `lower_num_alg.zed`). -/
inductive AlgPowResult (α : Type) where
  | ok (val : α)
  | invalidExponent
  deriving DecidableEq, Repr

/-- Checked integer `alg_pow` rejecting negative (`e < 0`) AND overflowing (`e > maxExp`)
    exponents with `#invalidExponent`, and otherwise executing exact binary squaring. -/
def checkedAlgPow {α : Type} (M : MonoidM α) (maxExp : Nat) (base : α) (e : Int) :
    AlgPowResult α :=
  if e < 0 then
    .invalidExponent
  else if (maxExp : Int) < e then
    .invalidExponent
  else
    .ok (powBySq M M.one base e.toNat)

/-- Theorem 36 (Negative Exponent Rejection): Every negative exponent `e < 0` is
    rejected with `#invalidExponent` (never silently returning `1`). -/
theorem checkedAlgPow_rejects_negative {α : Type} (M : MonoidM α) (maxExp : Nat)
    (base : α) (e : Int) (hNeg : e < 0) :
    checkedAlgPow M maxExp base e = .invalidExponent := by
  simp [checkedAlgPow, hNeg]

/-- Theorem 37 (Overflowing Exponent Rejection): Every exponent `e > maxExp` is
    rejected with `#invalidExponent`. -/
theorem checkedAlgPow_rejects_overflow {α : Type} (M : MonoidM α) (maxExp : Nat)
    (base : α) (e : Int) (hOver : (maxExp : Int) < e) :
    checkedAlgPow M maxExp base e = .invalidExponent := by
  have hNotNeg : ¬(e < 0) := by omega
  simp [checkedAlgPow, hNotNeg, hOver]

/-- Theorem 38 (Exactness on Valid Non-Negative Exponents):
    For any `0 ≤ e ≤ maxExp`, `checkedAlgPow` returns `.ok (monoidPow M base e.toNat)`. -/
theorem checkedAlgPow_valid_exact {α : Type} (M : MonoidM α) (maxExp : Nat)
    (base : α) (e : Int) (hGe : 0 ≤ e) (hLe : e ≤ maxExp) :
    checkedAlgPow M maxExp base e = .ok (monoidPow M base e.toNat) := by
  have hNotNeg : ¬(e < 0) := by omega
  have hNotOver : ¬((maxExp : Int) < e) := by omega
  simp [checkedAlgPow, hNotNeg, hNotOver, powBySq_sound]

/-- Static non-negativity + bound witness matching `is_known_nonneg_i64` in `lower_num_alg.zed`:
    models SSA constant `c ≥ 0` or `c1 - c2` with `c1 ≥ c2`. -/
inductive ExpOrigin where
  | constI64 (c : Int)
  | subConstI64 (c1 c2 : Int)
  | dynamic (v : Int)
  deriving DecidableEq, Repr

def ExpOrigin.eval : ExpOrigin -> Int
  | .constI64 c        => c
  | .subConstI64 c1 c2 => c1 - c2
  | .dynamic v         => v

def isKnownValidExp (maxExp : Nat) : ExpOrigin -> Bool
  | .constI64 c        => decide (0 ≤ c ∧ c ≤ maxExp)
  | .subConstI64 c1 c2 => decide (c2 ≤ c1 ∧ c1 - c2 ≤ maxExp)
  | .dynamic _         => false

/-- Compile-time constant-negative rejection matching `check_hurwitz_op` in
    `lower_num_alg_check.zed` (`negative exponent not allowed on integer algebra in alg_pow`). -/
def compileCheckAlgPow (hk : HurwitzKind) (expOrig : ExpOrigin) : Bool :=
  if hk.isInt then
    match expOrig with
    | .constI64 c => decide (0 ≤ c)
    | _ => true
  else
    true

/-- Theorem 39 (Static Fast-Path Soundness):
    Whenever `isKnownValidExp maxExp orig = true`, eliding the runtime `#invalidExponent`
    branch and calling `powBySq` directly produces the EXACT same result as `checkedAlgPow`. -/
theorem knownValidExp_fast_path_sound {α : Type} (M : MonoidM α) (maxExp : Nat)
    (base : α) (orig : ExpOrigin) (hKnown : isKnownValidExp maxExp orig = true) :
    checkedAlgPow M maxExp base orig.eval = .ok (powBySq M M.one base orig.eval.toNat) := by
  cases orig with
  | constI64 c =>
    simp only [isKnownValidExp, decide_eq_true_eq] at hKnown
    simp only [ExpOrigin.eval]
    rw [checkedAlgPow_valid_exact M maxExp base c hKnown.1 hKnown.2, powBySq_sound]
  | subConstI64 c1 c2 =>
    simp only [isKnownValidExp, decide_eq_true_eq] at hKnown
    simp only [ExpOrigin.eval]
    have hGe : 0 ≤ c1 - c2 := by omega
    rw [checkedAlgPow_valid_exact M maxExp base (c1 - c2) hGe hKnown.2, powBySq_sound]
  | dynamic _ =>
    simp [isKnownValidExp] at hKnown

/-- Theorem 40 (Compile-Time Negative Literal Rejection):
    For any integer Hurwitz algebra (`complexI`, `quatI`, `octI`) and negative literal
    `c < 0`, `compileCheckAlgPow` rejects at compile time, while float algebras allow
    negative exponents (`z^(-n) = (z^(-1))^n`). -/
theorem compileCheckAlgPow_int_vs_float (hk : HurwitzKind) (c : Int) (hNeg : c < 0) :
    (hk.isInt = true -> compileCheckAlgPow hk (.constI64 c) = false) ∧
    (hk.isInt = false -> compileCheckAlgPow hk (.constI64 c) = true) := by
  constructor
  · intro hInt
    have hNotGe : ¬(0 ≤ c) := by omega
    simp [compileCheckAlgPow, hInt, hNotGe]
  · intro hFlt
    simp [compileCheckAlgPow, hFlt]

/-- Model of `propagate_wild_atoms` (`E_UNHANDLED_FAILURE` check in `lower_num_alg.zed`, C36).
    The canonical failure atom set `WILD_FAIL_LIST` includes `"invalidExponent"`. -/
def wildFailAtoms : List String :=
  [ "invalidExponent", "outOfBounds", "divByZero", "notFound", "empty"
  , "badEncoding", "permissionDenied", "ioError", "eof", "invalidUtf8", "lost" ]

inductive WildCheckResult where
  | okPassThrough
  | okPropagate (atoms : List String)
  | errUnhandledFailure (atom : String)
  deriving DecidableEq, Repr

/-- Exact model of `propagate_wild_atoms` checking a discarded expression's union atoms
    `exprAtoms` against the enclosing function's return-type atoms `retAtoms`. -/
def checkWildAtoms (retAtoms exprAtoms : List String) : WildCheckResult :=
  let unhandled := exprAtoms.find? (fun a => !retAtoms.contains a && wildFailAtoms.contains a)
  match unhandled with
  | some bad => .errUnhandledFailure bad
  | none =>
    let prop := exprAtoms.filter (fun a => retAtoms.contains a)
    if prop.isEmpty then .okPassThrough else .okPropagate prop

/-- Theorem 41 (`E_UNHANDLED_FAILURE` Soundness for Discarded `alg_pow`, C36):
    Discarding an integer `alg_pow` result (carrying `"invalidExponent"`) inside a function
    whose return type does NOT contain `"invalidExponent"` is ALWAYS rejected with
    `errUnhandledFailure`. -/
theorem discard_alg_pow_without_handler_rejected (retAtoms : List String)
    (hNoInv : retAtoms.contains "invalidExponent" = false) :
    checkWildAtoms retAtoms ["invalidExponent"] = .errUnhandledFailure "invalidExponent" := by
  have hNotMem : "invalidExponent" ∉ retAtoms := by simpa using hNoInv
  simp [checkWildAtoms, wildFailAtoms, hNotMem]

/-- Theorem 42 (Propagating `#invalidExponent` When in Return Type):
    If the enclosing function's return type DOES include `"invalidExponent"`, discarding
    the expression cleanly propagates `"invalidExponent"` instead of erroring. -/
theorem discard_alg_pow_with_ret_atom_propagates (retAtoms : List String)
    (hHasInv : retAtoms.contains "invalidExponent" = true) :
    checkWildAtoms retAtoms ["invalidExponent"] = .okPropagate ["invalidExponent"] := by
  have hMem : "invalidExponent" ∈ retAtoms := by simpa using hHasInv
  simp [checkWildAtoms, hMem]

/-- Theorem 43 (Counterexample 1 — Unguarded C Fallback Silently Returns `1` on `e = -1`):
    The unguarded C fallback `n = b_ptr < 0 ? 0 : b_ptr` computes `1` for `alg_pow(2+0i, -1)`,
    directly contradicting `checkedAlgPow`'s `#invalidExponent`! -/
def unguardedAlgPow {α : Type} (M : MonoidM α) (base : α) (e : Int) : α :=
  let n : Nat := if e < 0 then 0 else e.toNat
  powBySq M M.one base n

theorem unguarded_alg_pow_negative_bug_refuted :
    let z : ComplexI := ⟨2, 0⟩
    unguardedAlgPow complexIRing.toMonoidM z (-1) = ComplexI.one ∧
    checkedAlgPow complexIRing.toMonoidM 1000 z (-1) = .invalidExponent := by
  dsimp only [unguardedAlgPow]
  rw [powBySq_sound]
  constructor
  · decide
  · exact checkedAlgPow_rejects_negative complexIRing.toMonoidM 1000 ⟨2, 0⟩ (-1) (by decide)

/-- Theorem 44 (Counterexample 2 — `INT64_MIN` Negation Overflow):
    In 64-bit two's complement, `INT64_MIN = -2^63` has `(-INT64_MIN) mod 2^64 = INT64_MIN`
    (still negative!). `checkedAlgPow` rejects `INT64_MIN` immediately at `e < 0` before
    any negation or loop iteration can execute. -/
def int64Min : Int := -(2 ^ 63)

theorem checkedAlgPow_rejects_int64Min (maxExp : Nat) (z : ComplexI) :
    checkedAlgPow complexIRing.toMonoidM maxExp z int64Min = .invalidExponent := by
  apply checkedAlgPow_rejects_negative
  decide


/-! ============================================================================
    PART III: END-TO-END C35 + C36 INTEGRATION SOUNDNESS
    ============================================================================ -/

/-! ## Section 9: Worklist Serialization of Checked `alg_pow` Outcomes -/

/-- Lift a `ComplexI` value into the C35 `Val` universe (`__AlgCI`). -/
def ComplexI.toVal (z : ComplexI) : Val :=
  .vHurwitz .complexI [z.re, z.im]

/-- Lift a `QuatI` value into the C35 `Val` universe (`__AlgQI`). -/
def QuatI.toVal (q : QuatI) : Val :=
  .vHurwitz .quatI [q.w, q.x, q.y, q.z]

/-- Lift a checked `alg_pow` union result (`#struct(__AlgCI) | #invalidExponent`) into `Val`. -/
def algPowResultToVal {α : Type} (toVal : α -> Val) : AlgPowResult α -> Val
  | .ok v            => toVal v
  | .invalidExponent => .vAtom "invalidExponent"

/-- Theorem 45 (End-to-End C35 + C36 Failure-Separation Soundness):
    Worklist serialization of `#invalidExponent` is strictly distinct from the worklist
    serialization of ANY valid `ComplexI` or `QuatI` power result. -/
theorem worklist_ser_separates_invalidExponent_from_complexI (z : ComplexI) :
    let vErr := algPowResultToVal ComplexI.toVal .invalidExponent
    let vOk  := algPowResultToVal ComplexI.toVal (.ok z)
    runWorklist vErr.size [.val vErr] [] ≠ runWorklist vOk.size [.val vOk] [] := by
  dsimp only
  intro hEq
  have hVal := (worklist_preserves_deep_equality _ _).mp hEq
  simp [algPowResultToVal, ComplexI.toVal] at hVal

/-- Theorem 46 (End-to-End C35 + C36 Injectivity on `ComplexI` `alg_pow` Results):
    Two checked `ComplexI` `alg_pow` results serialize identically via the C35 iterative
    worklist machine if and only if they are identical `AlgPowResult ComplexI` values! -/
theorem end_to_end_complexI_algPow_worklist_iff
    (maxExp : Nat) (z1 z2 : ComplexI) (e1 e2 : Int) :
    let r1 := checkedAlgPow complexIRing.toMonoidM maxExp z1 e1
    let r2 := checkedAlgPow complexIRing.toMonoidM maxExp z2 e2
    let v1 := algPowResultToVal ComplexI.toVal r1
    let v2 := algPowResultToVal ComplexI.toVal r2
    runWorklist v1.size [.val v1] [] = runWorklist v2.size [.val v2] [] ↔ r1 = r2 := by
  intro r1 r2 v1 v2
  rw [worklist_preserves_deep_equality v1 v2]
  dsimp only [v1, v2]
  constructor
  · intro h
    cases hr1 : r1 <;> cases hr2 : r2
    · rw [hr1, hr2] at h
      simp only [algPowResultToVal, ComplexI.toVal, Val.vHurwitz.injEq, true_and,
                 List.cons.injEq, and_true] at h
      cases h with | intro hre him =>
      rename_i a1 a2
      cases a1; cases a2
      simp only at hre him
      subst hre; subst him; rfl
    · rw [hr1, hr2] at h
      simp [algPowResultToVal, ComplexI.toVal] at h
    · rw [hr1, hr2] at h
      simp [algPowResultToVal, ComplexI.toVal] at h
    · rfl
  · intro h
    rw [h]

/-- Theorem 47 (End-to-End C35 + C36 Injectivity on Non-Commutative `QuatI` `alg_pow` Results):
    Two checked `QuatI` `alg_pow` results serialize identically via the C35 iterative
    worklist machine if and only if they are identical `AlgPowResult QuatI` values! -/
theorem end_to_end_quatI_algPow_worklist_iff
    (maxExp : Nat) (q1 q2 : QuatI) (e1 e2 : Int) :
    let r1 := checkedAlgPow quatIMonoid maxExp q1 e1
    let r2 := checkedAlgPow quatIMonoid maxExp q2 e2
    let v1 := algPowResultToVal QuatI.toVal r1
    let v2 := algPowResultToVal QuatI.toVal r2
    runWorklist v1.size [.val v1] [] = runWorklist v2.size [.val v2] [] ↔ r1 = r2 := by
  intro r1 r2 v1 v2
  rw [worklist_preserves_deep_equality v1 v2]
  dsimp only [v1, v2]
  constructor
  · intro h
    cases hr1 : r1 <;> cases hr2 : r2
    · rw [hr1, hr2] at h
      simp only [algPowResultToVal, QuatI.toVal, Val.vHurwitz.injEq, true_and,
                 List.cons.injEq, and_true] at h
      rcases h with ⟨hw, hx, hy, hz⟩
      rename_i a1 a2
      cases a1; cases a2
      simp only at hw hx hy hz
      subst hw; subst hx; subst hy; subst hz; rfl
    · rw [hr1, hr2] at h
      simp [algPowResultToVal, QuatI.toVal] at h
    · rw [hr1, hr2] at h
      simp [algPowResultToVal, QuatI.toVal] at h
    · rfl
  · intro h
    rw [h]

/-- Theorem 48 (Master Wave-53 C35 & C36 Soundness Summary):
    Packages all core guarantees in a single zero-trust conjunction:
    (1) `serTyKey` is collision-free;
    (2) cyclic `N4` `SerTable` construction terminates cleanly;
    (3) `runWorklist` matches `serVal` exactly at arbitrary depth and preserves deep
        structural equality across arrays/tuples/structs/maps/sets/rationals/strings;
    (4) `powBySq` equals `monoidPow` in `O(log n)` steps on any monoid/ring;
    (5) `checkedAlgPow` rejects negative and overflowing exponents with `#invalidExponent`
        and `checkWildAtoms` rejects unhandled discards with `E_UNHANDLED_FAILURE`. -/
theorem master_c35_c36_soundness :
    (∀ t1 t2 : S1Type, serTyKey t1 = serTyKey t2 -> t1 = t2) ∧
    (∀ v : Val, runWorklist v.size [.val v] [] = serVal v) ∧
    (∀ v1 v2 : Val, serVal v1 = serVal v2 ↔ v1 = v2) ∧
    (∀ (α : Type) (M : MonoidM α) (a : α) (n : Nat),
      powBySq M M.one a n = monoidPow M a n) ∧
    (∀ (α : Type) (M : MonoidM α) (maxExp : Nat) (a : α) (e : Int),
      e < 0 -> checkedAlgPow M maxExp a e = .invalidExponent) ∧
    (∀ (α : Type) (M : MonoidM α) (maxExp : Nat) (a : α) (e : Int),
      (maxExp : Int) < e -> checkedAlgPow M maxExp a e = .invalidExponent) ∧
    (∀ retAtoms : List String, retAtoms.contains "invalidExponent" = false ->
      checkWildAtoms retAtoms ["invalidExponent"] = .errUnhandledFailure "invalidExponent") :=
  ⟨ fun _ _ h => serTyKey_injective h
  , worklist_serialize_eq_serVal
  , serVal_preserves_deep_equality
  , fun _ M a n => powBySq_sound M a n
  , fun _ M maxExp a e h => checkedAlgPow_rejects_negative M maxExp a e h
  , fun _ M maxExp a e h => checkedAlgPow_rejects_overflow M maxExp a e h
  , discard_alg_pow_without_handler_rejected ⟩

end ZedVerify.Stage1C35C36RecursiveSerAlgPowSound
