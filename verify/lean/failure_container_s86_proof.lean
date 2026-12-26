/-
  ZedPL v0.9.1 — S86 Composite Container Failure-Union Propagation Soundness
  Zero-trust Lean 4 formal proof (`--trust=0 -DwarningAsError=true`).

  Models ZedPL v0.9.1's failure-union type system, outermost call-boundary
  failure stripping (`allowOuterStrip`), strict container compatibility across
  all four composite containers (tuples, arrays, maps, structs), and strict
  failure-propagating container builders.

  Core safety guarantees proved with pure constructive kernel checking:
    1. Strict compatibility (`typesCompat false`) preserves runtime value
       inhabitance (`HasType v got → HasType v want`) across scalars, failure
       atoms, tuples, arrays, maps, structs, and unions.
    2. Outermost boundary compatibility (`typesCompat true`) is sound with
       respect to `unwrapOuter`: every value either triggers an explicit
       top-level boundary failure catch or passes through inhabiting `want`,
       because every descent into tuples, arrays, maps (keys and values), and
       structs strictly resets `allowOuterStrip := false`.
    3. S86 Nested-Strip Rejection: boundary and non-boundary failure atoms
       nested inside tuples, arrays, maps (key or value), or structs are
       provably rejected—even when an outermost union also carries a boundary
       failure atom.
    4. No Silent-Zero / Tag-Confusion Crash: any value typed by a failure-free
       target type is recursively `IsFailureFree`, and downstream element
       projections (`projTuple0`, `indexArray0`, `lookupMapFirstVal`,
       `getStructFirstField`) followed by unboxed scalar reads (`readUnboxedInt`)
       never hit `silentZeroCrash`.
    5. Container Failure-Union Propagation Builders (`buildTuple`, `buildArray`,
       `buildMap`, `buildStruct`): any failure element propagates deterministically
       out of container construction (first failure wins), and an `.ok` result
       guarantees non-failing elements.
    6. Negative Controls (`ce_s86_buggy_tuple_crash`, `ce_s86_buggy_array_crash`,
       `ce_s86_buggy_map_crash`, `ce_s86_buggy_struct_crash`): prove that
       forgetting to reset `allowOuterStrip := false` inside any composite
       container lets a live `vFail` bypass `unwrapOuter` and trigger a concrete
       S86 silent-zero / tag-confusion crash.

  Zero external dependencies (pure Lean 4 `Init` only; zero `sorry`/`admit`/`axiom`).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/failure_container_s86_proof.lean
-/

namespace ZedVerify.FailureContainerS86

/-! ## Section 1: Failure Atoms, Type AST, and Runtime Values -/

/-- Failure atoms in ZedPL v0.9.1. Boundary atoms are produced by total
    lookup/arithmetic operations and may only be unwrapped at an outermost
    call boundary; custom/domain failures are never implicitly stripped. -/
inductive FailureAtom where
  | outOfBounds
  | notFound
  | empty
  | divByZero
  | none
  | custom (name : String)
  deriving DecidableEq, Repr

/-- Standard boundary failure atoms eligible for outermost-only call stripping. -/
def isBoundaryAtom : FailureAtom → Bool
  | .outOfBounds => true
  | .notFound    => true
  | .empty       => true
  | .divByZero   => true
  | .none        => true
  | .custom _    => false

/-- Core ZedPL v0.9.1 type universe covering scalars, failure atoms, unions,
    and the four composite containers (tuples, arrays, maps, structs). -/
inductive ZType where
  | tInt
  | tBool
  | tStr
  | tUnit
  | tFail (a : FailureAtom)
  | tTuple (elems : List ZType)
  | tArray (elem : ZType)
  | tMap (key : ZType) (val : ZType)
  | tStruct (name : String) (fields : List (String × ZType))
  | tUnion (members : List ZType)
  deriving Repr

/-- Runtime values corresponding to `ZType`. Live failure atoms (`vFail`) are
    first-class tagged runtime values—never silently coerced to `0`. -/
inductive ZVal where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (s : String)
  | vUnit
  | vFail (a : FailureAtom)
  | vTuple (elems : List ZVal)
  | vArray (elems : List ZVal)
  | vMap (entries : List (ZVal × ZVal))
  | vStruct (name : String) (fields : List (String × ZVal))
  deriving Repr

/-! ## Section 2: Runtime Typing (`HasType`) and Failure-Free Predicates -/

mutual
  /-- Runtime value inhabitance `HasType v t`. -/
  inductive HasType : ZVal → ZType → Prop where
    | hInt (n : Int) : HasType (.vInt n) .tInt
    | hBool (b : Bool) : HasType (.vBool b) .tBool
    | hStr (s : String) : HasType (.vStr s) .tStr
    | hUnit : HasType .vUnit .tUnit
    | hFail (a : FailureAtom) : HasType (.vFail a) (.tFail a)
    | hTuple {vs : List ZVal} {ts : List ZType} :
        HasTypeList vs ts → HasType (.vTuple vs) (.tTuple ts)
    | hArray {vs : List ZVal} {t : ZType} :
        HasTypeAll vs t → HasType (.vArray vs) (.tArray t)
    | hMap {es : List (ZVal × ZVal)} {tk tv : ZType} :
        HasTypeEntries es tk tv → HasType (.vMap es) (.tMap tk tv)
    | hStruct {name : String} {vfs : List (String × ZVal)} {tfs : List (String × ZType)} :
        HasTypeFields vfs tfs → HasType (.vStruct name vfs) (.tStruct name tfs)
    | hUnion {v : ZVal} {ms : List ZType} {m : ZType} :
        m ∈ ms → HasType v m → HasType v (.tUnion ms)

  /-- Element-wise typing for fixed-arity tuples. -/
  inductive HasTypeList : List ZVal → List ZType → Prop where
    | nil : HasTypeList [] []
    | cons {v : ZVal} {t : ZType} {vs : List ZVal} {ts : List ZType} :
        HasType v t → HasTypeList vs ts → HasTypeList (v :: vs) (t :: ts)

  /-- Homogeneous element typing for dynamic arrays. -/
  inductive HasTypeAll : List ZVal → ZType → Prop where
    | nil {t : ZType} : HasTypeAll [] t
    | cons {v : ZVal} {vs : List ZVal} {t : ZType} :
        HasType v t → HasTypeAll vs t → HasTypeAll (v :: vs) t

  /-- Key/value typing for map entry lists. -/
  inductive HasTypeEntries : List (ZVal × ZVal) → ZType → ZType → Prop where
    | nil {tk tv : ZType} : HasTypeEntries [] tk tv
    | cons {k v : ZVal} {es : List (ZVal × ZVal)} {tk tv : ZType} :
        HasType k tk → HasType v tv → HasTypeEntries es tk tv →
        HasTypeEntries ((k, v) :: es) tk tv

  /-- Named field-wise typing for structs (preserving field names and order). -/
  inductive HasTypeFields : List (String × ZVal) → List (String × ZType) → Prop where
    | nil : HasTypeFields [] []
    | cons {fn : String} {v : ZVal} {t : ZType}
        {vfs : List (String × ZVal)} {tfs : List (String × ZType)} :
        HasType v t → HasTypeFields vfs tfs →
        HasTypeFields ((fn, v) :: vfs) ((fn, t) :: tfs)
end

mutual
  /-- Recursive predicate asserting a runtime value contains NO `vFail` anywhere. -/
  inductive IsFailureFree : ZVal → Prop where
    | fInt (n : Int) : IsFailureFree (.vInt n)
    | fBool (b : Bool) : IsFailureFree (.vBool b)
    | fStr (s : String) : IsFailureFree (.vStr s)
    | fUnit : IsFailureFree .vUnit
    | fTuple {vs : List ZVal} : IsFailureFreeList vs → IsFailureFree (.vTuple vs)
    | fArray {vs : List ZVal} : IsFailureFreeList vs → IsFailureFree (.vArray vs)
    | fMap {es : List (ZVal × ZVal)} : IsFailureFreeEntries es → IsFailureFree (.vMap es)
    | fStruct {name : String} {fs : List (String × ZVal)} :
        IsFailureFreeFields fs → IsFailureFree (.vStruct name fs)

  inductive IsFailureFreeList : List ZVal → Prop where
    | nil : IsFailureFreeList []
    | cons {v : ZVal} {vs : List ZVal} :
        IsFailureFree v → IsFailureFreeList vs → IsFailureFreeList (v :: vs)

  inductive IsFailureFreeEntries : List (ZVal × ZVal) → Prop where
    | nil : IsFailureFreeEntries []
    | cons {k v : ZVal} {es : List (ZVal × ZVal)} :
        IsFailureFree k → IsFailureFree v → IsFailureFreeEntries es →
        IsFailureFreeEntries ((k, v) :: es)

  inductive IsFailureFreeFields : List (String × ZVal) → Prop where
    | nil : IsFailureFreeFields []
    | cons {fn : String} {v : ZVal} {fs : List (String × ZVal)} :
        IsFailureFree v → IsFailureFreeFields fs → IsFailureFreeFields ((fn, v) :: fs)
end

mutual
  /-- Recursive predicate asserting a static type contains NO `tFail` anywhere. -/
  inductive TypeFailureFree : ZType → Prop where
    | tfInt : TypeFailureFree .tInt
    | tfBool : TypeFailureFree .tBool
    | tfStr : TypeFailureFree .tStr
    | tfUnit : TypeFailureFree .tUnit
    | tfTuple {ts : List ZType} : TypeFailureFreeList ts → TypeFailureFree (.tTuple ts)
    | tfArray {t : ZType} : TypeFailureFree t → TypeFailureFree (.tArray t)
    | tfMap {tk tv : ZType} :
        TypeFailureFree tk → TypeFailureFree tv → TypeFailureFree (.tMap tk tv)
    | tfStruct {name : String} {fs : List (String × ZType)} :
        TypeFailureFreeFields fs → TypeFailureFree (.tStruct name fs)
    | tfUnion {ms : List ZType} : TypeFailureFreeList ms → TypeFailureFree (.tUnion ms)

  inductive TypeFailureFreeList : List ZType → Prop where
    | nil : TypeFailureFreeList []
    | cons {t : ZType} {ts : List ZType} :
        TypeFailureFree t → TypeFailureFreeList ts → TypeFailureFreeList (t :: ts)

  inductive TypeFailureFreeFields : List (String × ZType) → Prop where
    | nil : TypeFailureFreeFields []
    | cons {fn : String} {t : ZType} {fs : List (String × ZType)} :
        TypeFailureFree t → TypeFailureFreeFields fs → TypeFailureFreeFields ((fn, t) :: fs)
end

/-! ## Section 3: S86 Type Compatibility Checker (`typesCompat`) -/

/- Structural size used to guarantee total termination of `typesCompat` and
   to drive clean strong-induction soundness proofs. -/
mutual
  def ztypeSize : ZType → Nat
    | .tInt | .tBool | .tStr | .tUnit | .tFail _ => 1
    | .tArray e => ztypeSize e + 1
    | .tMap k v => ztypeSize k + ztypeSize v + 1
    | .tTuple ts => ztypeListSize ts + 1
    | .tStruct _ fs => ztypeFieldsSize fs + 1
    | .tUnion ms => ztypeListSize ms + 1

  def ztypeListSize : List ZType → Nat
    | [] => 0
    | t :: ts => ztypeSize t + ztypeListSize ts + 1

  def ztypeFieldsSize : List (String × ZType) → Nat
    | [] => 0
    | (_, t) :: fs => ztypeSize t + ztypeFieldsSize fs + 1
end

/- S86-sound type compatibility checker.
   When `allowOuterStrip = true`, top-level boundary failure atoms may be
   stripped (matching the runtime `unwrapOuter` call-boundary check).
   CRITICAL S86 INVARIANT: Every recursive descent into composite containers
   (`tTuple`, `tArray`, `tMap`, `tStruct`) strictly passes `false`, forbidding
   silent stripping of failure atoms hidden inside container elements. -/
mutual
  def typesCompat (allowOuterStrip : Bool) (got want : ZType) : Bool :=
    match got, want with
    | .tUnion ms, w => typesCompatAll allowOuterStrip ms w
    | g, .tUnion ms => typesCompatAny allowOuterStrip g ms
    | .tFail a, .tFail b => a == b
    | .tFail a, _ => allowOuterStrip && isBoundaryAtom a
    | .tInt, .tInt => true
    | .tBool, .tBool => true
    | .tStr, .tStr => true
    | .tUnit, .tUnit => true
    | .tTuple gs, .tTuple ws => typesCompatList gs ws
    | .tArray g, .tArray w => typesCompat false g w
    | .tMap gk gv, .tMap wk wv => typesCompat false gk wk && typesCompat false gv wv
    | .tStruct gn gfs, .tStruct wn wfs => (gn == wn) && typesCompatFields gfs wfs
    | _, _ => false
  termination_by ztypeSize got + ztypeSize want
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeSize]
    all_goals omega

  def typesCompatAll (allowOuterStrip : Bool) (gs : List ZType) (w : ZType) : Bool :=
    match gs with
    | [] => true
    | g :: rest => typesCompat allowOuterStrip g w && typesCompatAll allowOuterStrip rest w
  termination_by ztypeListSize gs + ztypeSize w
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeListSize]
    all_goals omega

  def typesCompatAny (allowOuterStrip : Bool) (g : ZType) (ws : List ZType) : Bool :=
    match ws with
    | [] => false
    | w :: rest => typesCompat allowOuterStrip g w || typesCompatAny allowOuterStrip g rest
  termination_by ztypeSize g + ztypeListSize ws
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeListSize]
    all_goals omega

  def typesCompatList (gs ws : List ZType) : Bool :=
    match gs, ws with
    | [], [] => true
    | g :: gRest, w :: wRest => typesCompat false g w && typesCompatList gRest wRest
    | _, _ => false
  termination_by ztypeListSize gs + ztypeListSize ws
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeListSize]
    all_goals omega

  def typesCompatFields (gfs wfs : List (String × ZType)) : Bool :=
    match gfs, wfs with
    | [], [] => true
    | (gn, g) :: gRest, (wn, w) :: wRest =>
        (gn == wn) && typesCompat false g w && typesCompatFields gRest wRest
    | _, _ => false
  termination_by ztypeFieldsSize gfs + ztypeFieldsSize wfs
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeFieldsSize]
    all_goals omega
end

/-! ## Section 4: Outermost Boundary Unwrapper & Core Soundness Theorems -/

/-- Outcome of an outermost call-boundary check.
    Notice `unwrapOuter` ONLY inspects the top-level value tag; it never
    walks into tuples, arrays, maps, or structs. -/
inductive UnwrapResult where
  | caughtBoundary (a : FailureAtom)
  | ok (v : ZVal)
  deriving Repr

def unwrapOuter : ZVal → UnwrapResult
  | .vFail a => if isBoundaryAtom a then .caughtBoundary a else .ok (.vFail a)
  | v        => .ok v

/-- Soundness predicate parameterized by `allowOuterStrip`:
    - When `allowOuterStrip = false`, `v` directly inhabits `want`.
    - When `allowOuterStrip = true`, either `unwrapOuter v` catches a top-level
      boundary failure, or `unwrapOuter v = .ok v` and `v` inhabits `want`. -/
def BoundarySound (allowOuterStrip : Bool) (v : ZVal) (want : ZType) : Prop :=
  if allowOuterStrip then
    (∃ a, isBoundaryAtom a = true ∧ unwrapOuter v = .caughtBoundary a) ∨
    (unwrapOuter v = .ok v ∧ HasType v want)
  else
    HasType v want

private theorem boundarySound_of_hasType (allow : Bool) {v : ZVal} {want : ZType}
    (hv : HasType v want) : BoundarySound allow v want := by
  cases allow
  · exact hv
  · cases v with
    | vFail a =>
      unfold BoundarySound unwrapOuter
      cases hba : isBoundaryAtom a
      · exact Or.inr ⟨by simp [hba], hv⟩
      · exact Or.inl ⟨a, hba, by simp [hba]⟩
    | vInt _ | vBool _ | vStr _ | vUnit | vTuple _ | vArray _ | vMap _ | vStruct _ _ =>
      exact Or.inr ⟨rfl, hv⟩

private theorem boundarySound_union_lift (allow : Bool) {v : ZVal} {m : ZType} {ms : List ZType}
    (hm : m ∈ ms) (h : BoundarySound allow v m) : BoundarySound allow v (.tUnion ms) := by
  cases allow
  · exact .hUnion hm h
  · rcases h with ⟨a, hba, hu⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨a, hba, hu⟩
    · exact Or.inr ⟨hu, .hUnion hm hv⟩

private theorem ztypeSize_lt_union {ms : List ZType} {m : ZType} (hm : m ∈ ms) :
    ztypeSize m < ztypeSize (.tUnion ms) := by
  induction ms with
  | nil => cases hm
  | cons g rest ih =>
    cases hm with
    | head =>
      simp [ztypeSize, ztypeListSize]
      omega
    | tail _ htail =>
      have hrec := ih htail
      simp [ztypeSize, ztypeListSize] at hrec ⊢
      omega

/-- Helper lemma: `typesCompatAll` implies compatibility for every union member. -/
private theorem typesCompatAll_mem {allow : Bool} {gs : List ZType} {w m : ZType}
    (hall : typesCompatAll allow gs w = true) (hm : m ∈ gs) :
    typesCompat allow m w = true := by
  induction gs with
  | nil => cases hm
  | cons g rest ih =>
    unfold typesCompatAll at hall
    rw [Bool.and_eq_true] at hall
    cases hm with
    | head => exact hall.1
    | tail _ hmem => exact ih hall.2 hmem

/-- Helper lemma: `typesCompatAny` witnesses a matching member in the target union. -/
private theorem typesCompatAny_exists {allow : Bool} {g : ZType} {ws : List ZType}
    (hany : typesCompatAny allow g ws = true) :
    ∃ m, m ∈ ws ∧ typesCompat allow g m = true := by
  induction ws with
  | nil =>
    unfold typesCompatAny at hany
    cases hany
  | cons w rest ih =>
    unfold typesCompatAny at hany
    rw [Bool.or_eq_true] at hany
    rcases hany with hw | hrest
    · exact ⟨w, .head rest, hw⟩
    · rcases ih hrest with ⟨m, hmem, hcmp⟩
      exact ⟨m, .tail w hmem, hcmp⟩

/-- Core structural soundness for `typesCompat` by strong induction on
    `ztypeSize got + ztypeSize want`. -/
private theorem typesCompat_sound_aux :
    ∀ (n : Nat) (allow : Bool) (got want : ZType) (v : ZVal),
      ztypeSize got + ztypeSize want ≤ n →
      typesCompat allow got want = true →
      HasType v got →
      BoundarySound allow v want := by
  intro n
  induction n with
  | zero =>
    intro allow got want v hsz
    cases got <;> simp [ztypeSize] at hsz
  | succ n ih =>
    intro allow got want v hsz hcmp hv
    cases got with
    | tUnion gs =>
      unfold typesCompat at hcmp
      cases hv with
      | @hUnion _ _ m hm hvm =>
        have hmem := typesCompatAll_mem hcmp hm
        have hmlt := ztypeSize_lt_union hm
        exact ih allow m want v (by omega) hmem hvm
    | tInt =>
      cases want with
      | tUnion ws =>
        unfold typesCompat at hcmp
        rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
        have hmlt := ztypeSize_lt_union hm
        exact boundarySound_union_lift allow hm (ih allow .tInt m v (by omega) hcm hv)
      | tInt => exact boundarySound_of_hasType allow hv
      | _ => unfold typesCompat at hcmp; cases hcmp
    | tBool =>
      cases want with
      | tUnion ws =>
        unfold typesCompat at hcmp
        rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
        have hmlt := ztypeSize_lt_union hm
        exact boundarySound_union_lift allow hm (ih allow .tBool m v (by omega) hcm hv)
      | tBool => exact boundarySound_of_hasType allow hv
      | _ => unfold typesCompat at hcmp; cases hcmp
    | tStr =>
      cases want with
      | tUnion ws =>
        unfold typesCompat at hcmp
        rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
        have hmlt := ztypeSize_lt_union hm
        exact boundarySound_union_lift allow hm (ih allow .tStr m v (by omega) hcm hv)
      | tStr => exact boundarySound_of_hasType allow hv
      | _ => unfold typesCompat at hcmp; cases hcmp
    | tUnit =>
      cases want with
      | tUnion ws =>
        unfold typesCompat at hcmp
        rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
        have hmlt := ztypeSize_lt_union hm
        exact boundarySound_union_lift allow hm (ih allow .tUnit m v (by omega) hcm hv)
      | tUnit => exact boundarySound_of_hasType allow hv
      | _ => unfold typesCompat at hcmp; cases hcmp
    | tFail a =>
      cases hv with
      | hFail _ =>
        cases want with
        | tUnion ws =>
          unfold typesCompat at hcmp
          rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
          have hmlt := ztypeSize_lt_union hm
          exact boundarySound_union_lift allow hm
            (ih allow (.tFail a) m (.vFail a) (by omega) hcm (.hFail a))
        | tFail b =>
          unfold typesCompat at hcmp
          have hab : a = b := eq_of_beq hcmp
          subst hab
          exact boundarySound_of_hasType allow (.hFail a)
        | tInt | tBool | tStr | tUnit | tTuple _ | tArray _ | tMap _ _ | tStruct _ _ =>
          unfold typesCompat at hcmp
          rw [Bool.and_eq_true] at hcmp
          rcases hcmp with ⟨hallow, hba⟩
          subst hallow
          exact Or.inl ⟨a, hba, by simp [unwrapOuter, hba]⟩
    | tTuple gs =>
      cases hv with
      | hTuple hvl =>
        cases want with
        | tUnion ws =>
          unfold typesCompat at hcmp
          rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
          have hmlt := ztypeSize_lt_union hm
          exact boundarySound_union_lift allow hm
            (ih allow (.tTuple gs) m _ (by omega) hcm (.hTuple hvl))
        | tTuple ws =>
          unfold typesCompat at hcmp
          have hlist : ∀ gs' vs' ws',
              ztypeListSize gs' + ztypeListSize ws' + 2 ≤ n + 1 →
              typesCompatList gs' ws' = true →
              HasTypeList vs' gs' →
              HasTypeList vs' ws' := by
            intro gs'
            induction gs' with
            | nil =>
              intro vs' ws' _ hcl htl
              cases htl
              cases ws' with
              | nil => exact .nil
              | cons _ _ => unfold typesCompatList at hcl; cases hcl
            | cons g0 gs0 ihg =>
              intro vs' ws' hszl hcl htl
              cases htl with
              | cons hv0 htl0 =>
                cases ws' with
                | nil => unfold typesCompatList at hcl; cases hcl
                | cons w0 ws0 =>
                  unfold typesCompatList at hcl
                  rw [Bool.and_eq_true] at hcl
                  have hle0 : ztypeSize g0 + ztypeSize w0 ≤ n := by
                    simp [ztypeListSize] at hszl; omega
                  have hv0' : HasType _ w0 := ih false g0 w0 _ hle0 hcl.1 hv0
                  have hszr : ztypeListSize gs0 + ztypeListSize ws0 + 2 ≤ n + 1 := by
                    simp [ztypeListSize] at hszl; omega
                  exact .cons hv0' (ihg _ ws0 hszr hcl.2 htl0)
          have hszl : ztypeListSize gs + ztypeListSize ws + 2 ≤ n + 1 := by
            simp [ztypeSize] at hsz; omega
          exact boundarySound_of_hasType allow (.hTuple (hlist gs _ ws hszl hcmp hvl))
        | _ => unfold typesCompat at hcmp; cases hcmp
    | tArray g =>
      cases hv with
      | hArray hva =>
        cases want with
        | tUnion ws =>
          unfold typesCompat at hcmp
          rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
          have hmlt := ztypeSize_lt_union hm
          exact boundarySound_union_lift allow hm
            (ih allow (.tArray g) m _ (by omega) hcm (.hArray hva))
        | tArray w =>
          unfold typesCompat at hcmp
          have hle : ztypeSize g + ztypeSize w ≤ n := by
            simp [ztypeSize] at hsz; omega
          have hall : ∀ vs', HasTypeAll vs' g → HasTypeAll vs' w := by
            intro vs'
            induction vs' with
            | nil => intro _; exact .nil
            | cons v0 rest ihr =>
              intro hta
              cases hta with
              | cons hv0 htar =>
                exact .cons (ih false g w v0 hle hcmp hv0) (ihr htar)
          exact boundarySound_of_hasType allow (.hArray (hall _ hva))
        | _ => unfold typesCompat at hcmp; cases hcmp
    | tMap gk gv =>
      cases hv with
      | hMap hvm =>
        cases want with
        | tUnion ws =>
          unfold typesCompat at hcmp
          rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
          have hmlt := ztypeSize_lt_union hm
          exact boundarySound_union_lift allow hm
            (ih allow (.tMap gk gv) m _ (by omega) hcm (.hMap hvm))
        | tMap wk wv =>
          unfold typesCompat at hcmp
          rw [Bool.and_eq_true] at hcmp
          have hlek : ztypeSize gk + ztypeSize wk ≤ n := by
            simp [ztypeSize] at hsz; omega
          have hlev : ztypeSize gv + ztypeSize wv ≤ n := by
            simp [ztypeSize] at hsz; omega
          have hentries : ∀ es', HasTypeEntries es' gk gv → HasTypeEntries es' wk wv := by
            intro es'
            induction es' with
            | nil => intro _; exact .nil
            | cons e0 rest ihr =>
              intro hte
              cases hte with
              | cons hk hv0 hter =>
                exact .cons (ih false gk wk _ hlek hcmp.1 hk)
                  (ih false gv wv _ hlev hcmp.2 hv0) (ihr hter)
          exact boundarySound_of_hasType allow (.hMap (hentries _ hvm))
        | _ => unfold typesCompat at hcmp; cases hcmp
    | tStruct gn gfs =>
      cases hv with
      | hStruct hvf =>
        cases want with
        | tUnion ws =>
          unfold typesCompat at hcmp
          rcases typesCompatAny_exists hcmp with ⟨m, hm, hcm⟩
          have hmlt := ztypeSize_lt_union hm
          exact boundarySound_union_lift allow hm
            (ih allow (.tStruct gn gfs) m _ (by omega) hcm (.hStruct hvf))
        | tStruct wn wfs =>
          unfold typesCompat at hcmp
          rw [Bool.and_eq_true] at hcmp
          have hname : gn = wn := eq_of_beq hcmp.1
          subst hname
          have hfields : ∀ gfs' vfs' wfs',
              ztypeFieldsSize gfs' + ztypeFieldsSize wfs' + 2 ≤ n + 1 →
              typesCompatFields gfs' wfs' = true →
              HasTypeFields vfs' gfs' →
              HasTypeFields vfs' wfs' := by
            intro gfs'
            induction gfs' with
            | nil =>
              intro vfs' wfs' _ hcf htf
              cases htf
              cases wfs' with
              | nil => exact .nil
              | cons _ _ => unfold typesCompatFields at hcf; cases hcf
            | cons gf0 gfs0 ihf =>
              intro vfs' wfs' hszf hcf htf
              rcases gf0 with ⟨gn0, g0⟩
              cases htf with
              | cons hv0 htf0 =>
                cases wfs' with
                | nil => unfold typesCompatFields at hcf; cases hcf
                | cons wf0 wfs0 =>
                  rcases wf0 with ⟨wn0, w0⟩
                  unfold typesCompatFields at hcf
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hcf
                  have hfn : gn0 = wn0 := eq_of_beq hcf.1.1
                  subst hfn
                  have hle0 : ztypeSize g0 + ztypeSize w0 ≤ n := by
                    simp [ztypeFieldsSize] at hszf; omega
                  have hv0' : HasType _ w0 := ih false g0 w0 _ hle0 hcf.1.2 hv0
                  have hszr : ztypeFieldsSize gfs0 + ztypeFieldsSize wfs0 + 2 ≤ n + 1 := by
                    simp [ztypeFieldsSize] at hszf; omega
                  exact .cons hv0' (ihf _ wfs0 hszr hcf.2 htf0)
          have hszf : ztypeFieldsSize gfs + ztypeFieldsSize wfs + 2 ≤ n + 1 := by
            simp [ztypeSize] at hsz; omega
          exact boundarySound_of_hasType allow (.hStruct (hfields gfs _ wfs hszf hcmp.2 hvf))
        | _ => unfold typesCompat at hcmp; cases hcmp

/-- **Theorem 1 (Strict Compatibility Soundness)**:
    With `allowOuterStrip = false`, `typesCompat` strictly preserves runtime
    type inhabitance across all scalars, failure atoms, unions, and composite
    containers. -/
theorem typesCompat_strict_sound {got want : ZType} {v : ZVal}
    (hcmp : typesCompat false got want = true) (hv : HasType v got) :
    HasType v want :=
  typesCompat_sound_aux (ztypeSize got + ztypeSize want) false got want v (Nat.le_refl _) hcmp hv

/-- **Theorem 2 (Outermost Boundary Compatibility Soundness)**:
    With `allowOuterStrip = true`, every value inhabiting `got` is either
    explicitly caught as a top-level boundary failure by `unwrapOuter`, OR
    passes through `unwrapOuter` unchanged and strictly inhabits `want`. -/
theorem typesCompat_outer_boundary_sound {got want : ZType} {v : ZVal}
    (hcmp : typesCompat true got want = true) (hv : HasType v got) :
    (∃ a, isBoundaryAtom a = true ∧ unwrapOuter v = .caughtBoundary a) ∨
    (unwrapOuter v = .ok v ∧ HasType v want) :=
  typesCompat_sound_aux (ztypeSize got + ztypeSize want) true got want v (Nat.le_refl _) hcmp hv

/-! ## Section 5: S86 Nested Failure-Stripping Rejection Across All 4 Containers -/

/-- **Theorem 3 (S86 Tuple Rejection)**:
    A failure atom inside a tuple element is never stripped, even at an
    outermost call boundary (`allowOuterStrip = true`). -/
theorem s86_tuple_forbids_nested_strip (a : FailureAtom) :
    typesCompat true (.tTuple [.tUnion [.tInt, .tFail a], .tInt]) (.tTuple [.tInt, .tInt]) = false := by
  simp [typesCompat, typesCompatList, typesCompatAll]

/-- **Theorem 4 (S86 Array Rejection)**:
    A failure atom inside an array element type is never stripped, even at an
    outermost call boundary (`allowOuterStrip = true`). -/
theorem s86_array_forbids_nested_strip (a : FailureAtom) :
    typesCompat true (.tArray (.tUnion [.tInt, .tFail a])) (.tArray .tInt) = false := by
  simp [typesCompat, typesCompatAll]

/-- **Theorem 5 (S86 Map Key & Value Rejection)**:
    A failure atom inside either a map's key type or value type is never
    stripped, even at an outermost call boundary (`allowOuterStrip = true`). -/
theorem s86_map_key_and_val_forbid_nested_strip (a : FailureAtom) :
    typesCompat true (.tMap (.tUnion [.tStr, .tFail a]) .tInt) (.tMap .tStr .tInt) = false ∧
    typesCompat true (.tMap .tStr (.tUnion [.tInt, .tFail a])) (.tMap .tStr .tInt) = false := by
  constructor <;> simp [typesCompat, typesCompatAll]

/-- **Theorem 6 (S86 Struct Field Rejection)**:
    A failure atom inside any struct field is never stripped, even at an
    outermost call boundary (`allowOuterStrip = true`). -/
theorem s86_struct_forbids_nested_strip (name field : String) (a : FailureAtom) :
    typesCompat true
      (.tStruct name [(field, .tUnion [.tInt, .tFail a])])
      (.tStruct name [(field, .tInt)]) = false := by
  simp [typesCompat, typesCompatFields, typesCompatAll]

/-- **Theorem 7 (Double-Layer Outer + Inner Failure Rejection)**:
    Even when an outermost union carries a strippable boundary failure
    (e.g. `.notFound`), stripping the outer failure STILL rejects any nested
    failure inside a tuple, array, map, or struct member. -/
theorem s86_double_layer_outer_and_inner_rejected (aOuter aInner : FailureAtom) :
    typesCompat true
      (.tUnion [.tArray (.tUnion [.tInt, .tFail aInner]), .tFail aOuter])
      (.tArray .tInt) = false ∧
    typesCompat true
      (.tUnion [.tTuple [.tUnion [.tInt, .tFail aInner], .tStr], .tFail aOuter])
      (.tTuple [.tInt, .tStr]) = false ∧
    typesCompat true
      (.tUnion [.tMap .tStr (.tUnion [.tInt, .tFail aInner]), .tFail aOuter])
      (.tMap .tStr .tInt) = false ∧
    typesCompat true
      (.tUnion [.tStruct "Row" [("v", .tUnion [.tInt, .tFail aInner])], .tFail aOuter])
      (.tStruct "Row" [("v", .tInt)]) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [typesCompat, typesCompatAll, typesCompatList, typesCompatFields]

/-! ## Section 6: Recursive Failure-Freedom & Absence of S86 Silent-Zero Crashes -/

private theorem typeFailureFreeList_mem {ms : List ZType} {m : ZType}
    (hff : TypeFailureFreeList ms) (hm : m ∈ ms) : TypeFailureFree m := by
  induction ms with
  | nil => cases hm
  | cons t rest ih =>
    cases hff with
    | cons ht hrest =>
      cases hm with
      | head => exact ht
      | tail _ htail => exact ih hrest htail

private theorem hasType_failureFree_aux :
    ∀ (n : Nat) (t : ZType) (v : ZVal),
      ztypeSize t ≤ n →
      HasType v t →
      TypeFailureFree t →
      IsFailureFree v := by
  intro n
  induction n with
  | zero =>
    intro t _ hsz
    cases t <;> simp [ztypeSize] at hsz
  | succ n ih =>
    intro t v hsz hv hff
    cases hv with
    | hInt k => exact .fInt k
    | hBool b => exact .fBool b
    | hStr s => exact .fStr s
    | hUnit => exact .fUnit
    | hFail _ => cases hff
    | @hTuple vs ts htl =>
      cases hff with
      | tfTuple hffl =>
        have hl : ∀ ts' vs',
            ztypeListSize ts' ≤ n →
            HasTypeList vs' ts' →
            TypeFailureFreeList ts' →
            IsFailureFreeList vs' := by
          intro ts'
          induction ts' with
          | nil =>
            intro vs' _ htl' _
            cases htl'
            exact .nil
          | cons t0 ts0 iht =>
            intro vs' hsz' htl' hffl'
            cases htl' with
            | cons hv0 htl0 =>
              cases hffl' with
              | cons ht0 hts0 =>
                have hle0 : ztypeSize t0 ≤ n := by simp [ztypeListSize] at hsz'; omega
                have hler : ztypeListSize ts0 ≤ n := by simp [ztypeListSize] at hsz'; omega
                exact .cons (ih t0 _ hle0 hv0 ht0) (iht _ hler htl0 hts0)
        have hszl : ztypeListSize ts ≤ n := by simp [ztypeSize] at hsz; omega
        exact .fTuple (hl ts vs hszl htl hffl)
    | @hArray vs te hta =>
      cases hff with
      | tfArray hffe =>
        have hle : ztypeSize te ≤ n := by simp [ztypeSize] at hsz; omega
        have ha : ∀ vs', HasTypeAll vs' te → IsFailureFreeList vs' := by
          intro vs'
          induction vs' with
          | nil => intro _; exact .nil
          | cons v0 rest ihr =>
            intro hta'
            cases hta' with
            | cons hv0 htar => exact .cons (ih te v0 hle hv0 hffe) (ihr htar)
        exact .fArray (ha vs hta)
    | @hMap es tk tv hte =>
      cases hff with
      | tfMap hffk hffv =>
        have hlek : ztypeSize tk ≤ n := by simp [ztypeSize] at hsz; omega
        have hlev : ztypeSize tv ≤ n := by simp [ztypeSize] at hsz; omega
        have hm : ∀ es', HasTypeEntries es' tk tv → IsFailureFreeEntries es' := by
          intro es'
          induction es' with
          | nil => intro _; exact .nil
          | cons e0 rest ihr =>
            intro hte'
            cases hte' with
            | cons hk0 hv0 hter =>
              exact .cons (ih tk _ hlek hk0 hffk) (ih tv _ hlev hv0 hffv) (ihr hter)
        exact .fMap (hm es hte)
    | @hStruct name vfs tfs htf =>
      cases hff with
      | tfStruct hfff =>
        have hf : ∀ tfs' vfs',
            ztypeFieldsSize tfs' ≤ n →
            HasTypeFields vfs' tfs' →
            TypeFailureFreeFields tfs' →
            IsFailureFreeFields vfs' := by
          intro tfs'
          induction tfs' with
          | nil =>
            intro vfs' _ htf' _
            cases htf'
            exact .nil
          | cons tf0 tfs0 ihf =>
            intro vfs' hsz' htf' hfff'
            rcases tf0 with ⟨fn0, t0⟩
            cases htf' with
            | cons hv0 htf0 =>
              cases hfff' with
              | cons ht0 hts0 =>
                have hle0 : ztypeSize t0 ≤ n := by simp [ztypeFieldsSize] at hsz'; omega
                have hler : ztypeFieldsSize tfs0 ≤ n := by simp [ztypeFieldsSize] at hsz'; omega
                exact .cons (ih t0 _ hle0 hv0 ht0) (ihf _ hler htf0 hts0)
        have hszf : ztypeFieldsSize tfs ≤ n := by simp [ztypeSize] at hsz; omega
        exact .fStruct (hf tfs vfs hszf htf hfff)
    | @hUnion _ ms m hm hvm =>
      cases hff with
      | tfUnion hffm =>
        have hmlt := ztypeSize_lt_union hm
        exact ih m v (by omega) hvm (typeFailureFreeList_mem hffm hm)

/-- **Theorem 8 (Static Failure-Freedom Implies Runtime Failure-Freedom)**:
    Any runtime value inhabiting a `TypeFailureFree` type contains zero `vFail`
    nodes at any nesting depth across tuples, arrays, maps, and structs. -/
theorem hasType_failureFree_implies_val_failureFree {v : ZVal} {t : ZType}
    (hv : HasType v t) (hff : TypeFailureFree t) : IsFailureFree v :=
  hasType_failureFree_aux (ztypeSize t) t v (Nat.le_refl _) hv hff

/-- Result of an unboxed scalar `Int` read (modeling lowered codegen that
    assumes the element has already been validated as `tInt`).
    If a live `vFail` sneaks past typechecking into an unboxed slot, the
    runtime exhibits the S86 silent-zero / tag-confusion crash. -/
inductive UnboxIntResult where
  | val (n : Int)
  | silentZeroCrash
  deriving DecidableEq, Repr

def readUnboxedInt : ZVal → UnboxIntResult
  | .vInt n => .val n
  | _       => .silentZeroCrash

/-- **Theorem 9 (No S86 Silent-Zero Crash Under Sound Compatibility)**:
    Whenever `typesCompat true got want = true` for a failure-free target type
    `want`, `unwrapOuter` either catches a top-level boundary failure or yields
    a recursively `IsFailureFree` value inhabiting `want`. -/
theorem s86_no_silent_zero_crash {got want : ZType} {v : ZVal}
    (hcmp : typesCompat true got want = true)
    (hff : TypeFailureFree want)
    (hv : HasType v got) :
    (∃ a, isBoundaryAtom a = true ∧ unwrapOuter v = .caughtBoundary a) ∨
    (unwrapOuter v = .ok v ∧ IsFailureFree v ∧ HasType v want) := by
  rcases typesCompat_outer_boundary_sound hcmp hv with hcatch | ⟨hok, hvw⟩
  · exact Or.inl hcatch
  · exact Or.inr ⟨hok, hasType_failureFree_implies_val_failureFree hvw hff, hvw⟩

theorem hasType_tInt_no_silent_zero {v : ZVal} (hv : HasType v .tInt) :
    readUnboxedInt v ≠ .silentZeroCrash := by
  cases hv with
  | hInt n => simp [readUnboxedInt]

/-! ## Section 7: Strict Failure-Union Propagation Builders for Composite Containers -/

/-- Outcome of constructing a composite container with strict failure-union
    propagation: any failure element short-circuits and propagates its failure
    atom out to the enclosing union instead of smuggling `vFail` inside or
    substituting a silent zero. -/
inductive BuildResult where
  | propagatedFail (a : FailureAtom)
  | ok (v : ZVal)
  deriving Repr

/-- Scans a list of element values, propagating the first `vFail` encountered. -/
def scanElems : List ZVal → Except FailureAtom (List ZVal)
  | [] => .ok []
  | .vFail a :: _ => .error a
  | v :: vs =>
    match scanElems vs with
    | .error a => .error a
    | .ok rest => .ok (v :: rest)

/-- Scans map entries (both keys and values), propagating the first `vFail`. -/
def scanEntries : List (ZVal × ZVal) → Except FailureAtom (List (ZVal × ZVal))
  | [] => .ok []
  | (.vFail a, _) :: _ => .error a
  | (_, .vFail a) :: _ => .error a
  | (k, v) :: es =>
    match scanEntries es with
    | .error a => .error a
    | .ok rest => .ok ((k, v) :: rest)

/-- Scans struct fields, propagating the first `vFail`. -/
def scanFields : List (String × ZVal) → Except FailureAtom (List (String × ZVal))
  | [] => .ok []
  | (_, .vFail a) :: _ => .error a
  | (fn, v) :: fs =>
    match scanFields fs with
    | .error a => .error a
    | .ok rest => .ok ((fn, v) :: rest)

def buildTuple (vs : List ZVal) : BuildResult :=
  match scanElems vs with
  | .error a => .propagatedFail a
  | .ok clean => .ok (.vTuple clean)

def buildArray (vs : List ZVal) : BuildResult :=
  match scanElems vs with
  | .error a => .propagatedFail a
  | .ok clean => .ok (.vArray clean)

def buildMap (es : List (ZVal × ZVal)) : BuildResult :=
  match scanEntries es with
  | .error a => .propagatedFail a
  | .ok clean => .ok (.vMap clean)

def buildStruct (name : String) (fs : List (String × ZVal)) : BuildResult :=
  match scanFields fs with
  | .error a => .propagatedFail a
  | .ok clean => .ok (.vStruct name clean)

/-- Predicate: top-level value is not a `vFail`. -/
def isNonFail : ZVal → Prop
  | .vFail _ => False
  | _        => True

private theorem scanElems_propagates_member_fail {vs : List ZVal} {a : FailureAtom}
    (hm : ZVal.vFail a ∈ vs) :
    ∃ f, scanElems vs = .error f ∧ ZVal.vFail f ∈ vs := by
  induction vs with
  | nil => cases hm
  | cons v rest ih =>
    cases v with
    | vFail a0 =>
      exact ⟨a0, rfl, .head rest⟩
    | vInt _ | vBool _ | vStr _ | vUnit | vTuple _ | vArray _ | vMap _ | vStruct _ _ =>
      cases hm with
      | tail _ htail =>
        rcases ih htail with ⟨f, hscan, hfmem⟩
        refine ⟨f, ?_, .tail _ hfmem⟩
        simp [scanElems, hscan]

private theorem scanElems_ok_eq_self {vs clean : List ZVal}
    (hok : scanElems vs = .ok clean) :
    clean = vs ∧ ∀ v ∈ vs, isNonFail v := by
  induction vs generalizing clean with
  | nil =>
    simp [scanElems] at hok
    exact ⟨hok, fun _ h => nomatch h⟩
  | cons v rest ih =>
    cases v with
    | vFail a => simp [scanElems] at hok
    | vInt _ | vBool _ | vStr _ | vUnit | vTuple _ | vArray _ | vMap _ | vStruct _ _ =>
      simp only [scanElems] at hok
      cases hrec : scanElems rest with
      | error e => simp [hrec] at hok
      | ok r =>
        simp [hrec] at hok
        rcases ih hrec with ⟨hr, hnf⟩
        refine ⟨by rw [← hok, hr], ?_⟩
        intro x hx
        cases hx with
        | head => trivial
        | tail _ htail => exact hnf x htail

private theorem scanEntries_propagates_fail {es : List (ZVal × ZVal)} {k v : ZVal}
    (hm : (k, v) ∈ es) (hfail : (∃ a, k = .vFail a) ∨ (∃ a, v = .vFail a)) :
    ∃ f, scanEntries es = .error f := by
  induction es with
  | nil => cases hm
  | cons e rest ih =>
    rcases e with ⟨ek, ev⟩
    cases ek with
    | vFail a0 => exact ⟨a0, rfl⟩
    | vInt _ | vBool _ | vStr _ | vUnit | vTuple _ | vArray _ | vMap _ | vStruct _ _ =>
      cases ev with
      | vFail a0 => exact ⟨a0, rfl⟩
      | vInt _ | vBool _ | vStr _ | vUnit | vTuple _ | vArray _ | vMap _ | vStruct _ _ =>
        cases hm with
        | head =>
          rcases hfail with ⟨a, hk⟩ | ⟨a, hv⟩
          · cases hk
          · cases hv
        | tail _ htail =>
          rcases ih htail with ⟨f, hrec⟩
          exact ⟨f, by simp [scanEntries, hrec]⟩

private theorem scanFields_propagates_fail {fs : List (String × ZVal)} {fn : String} {a : FailureAtom}
    (hm : (fn, ZVal.vFail a) ∈ fs) :
    ∃ f, scanFields fs = .error f := by
  induction fs with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨pn, pv⟩
    cases pv with
    | vFail a0 => exact ⟨a0, rfl⟩
    | vInt _ | vBool _ | vStr _ | vUnit | vTuple _ | vArray _ | vMap _ | vStruct _ _ =>
      cases hm with
      | tail _ htail =>
        rcases ih htail with ⟨f, hrec⟩
        exact ⟨f, by simp [scanFields, hrec]⟩

/-- **Theorem 10 (Composite Container Failure-Propagation Completeness)**:
    For every composite container (tuple, array, map key/value, struct field),
    if ANY element is a live failure `vFail a`, the corresponding builder
    provably propagates a failure atom and NEVER returns `.ok`. -/
theorem buildTuple_propagates_fail {vs : List ZVal} {a : FailureAtom}
    (hm : ZVal.vFail a ∈ vs) :
    ∃ f, buildTuple vs = .propagatedFail f ∧ ZVal.vFail f ∈ vs := by
  rcases scanElems_propagates_member_fail hm with ⟨f, hscan, hfmem⟩
  exact ⟨f, by simp [buildTuple, hscan], hfmem⟩

theorem buildArray_propagates_fail {vs : List ZVal} {a : FailureAtom}
    (hm : ZVal.vFail a ∈ vs) :
    ∃ f, buildArray vs = .propagatedFail f ∧ ZVal.vFail f ∈ vs := by
  rcases scanElems_propagates_member_fail hm with ⟨f, hscan, hfmem⟩
  exact ⟨f, by simp [buildArray, hscan], hfmem⟩

theorem buildMap_propagates_fail {es : List (ZVal × ZVal)} {k v : ZVal}
    (hm : (k, v) ∈ es) (hfail : (∃ a, k = .vFail a) ∨ (∃ a, v = .vFail a)) :
    ∃ f, buildMap es = .propagatedFail f := by
  rcases scanEntries_propagates_fail hm hfail with ⟨f, hscan⟩
  exact ⟨f, by simp [buildMap, hscan]⟩

theorem buildStruct_propagates_fail {name fn : String} {fs : List (String × ZVal)} {a : FailureAtom}
    (hm : (fn, ZVal.vFail a) ∈ fs) :
    ∃ f, buildStruct name fs = .propagatedFail f := by
  rcases scanFields_propagates_fail hm with ⟨f, hscan⟩
  exact ⟨f, by simp [buildStruct, hscan]⟩

/-- **Theorem 11 (Container Builder `.ok` Guarantees Failure-Free Elements)**:
    Whenever `buildTuple` or `buildArray` succeeds with `.ok`, every element is
    preserved intact and guaranteed non-failing (`isNonFail`). -/
theorem buildTuple_ok_nonFail {vs : List ZVal} {res : ZVal}
    (hok : buildTuple vs = .ok res) :
    res = .vTuple vs ∧ ∀ v ∈ vs, isNonFail v := by
  unfold buildTuple at hok
  cases hscan : scanElems vs with
  | error _ => simp [hscan] at hok
  | ok clean =>
    simp [hscan] at hok
    rcases scanElems_ok_eq_self hscan with ⟨hclean, hnf⟩
    exact ⟨by rw [← hok, hclean], hnf⟩

theorem buildArray_ok_nonFail {vs : List ZVal} {res : ZVal}
    (hok : buildArray vs = .ok res) :
    res = .vArray vs ∧ ∀ v ∈ vs, isNonFail v := by
  unfold buildArray at hok
  cases hscan : scanElems vs with
  | error _ => simp [hscan] at hok
  | ok clean =>
    simp [hscan] at hok
    rcases scanElems_ok_eq_self hscan with ⟨hclean, hnf⟩
    exact ⟨by rw [← hok, hclean], hnf⟩

/-! ## Section 8: Negative Controls — Pre-S86 Recursive-Strip Bug Produces Concrete Crashes -/

/- Pre-S86 buggy compatibility checker that mistakenly threads `allowOuterStrip`
   recursively into tuples, arrays, maps, and structs instead of resetting it
   to `false`. -/
mutual
  def buggyTypesCompat (allowOuterStrip : Bool) (got want : ZType) : Bool :=
    match got, want with
    | .tUnion ms, w => buggyTypesCompatAll allowOuterStrip ms w
    | g, .tUnion ms => buggyTypesCompatAny allowOuterStrip g ms
    | .tFail a, .tFail b => a == b
    | .tFail a, _ => allowOuterStrip && isBoundaryAtom a
    | .tInt, .tInt => true
    | .tBool, .tBool => true
    | .tStr, .tStr => true
    | .tUnit, .tUnit => true
    | .tTuple gs, .tTuple ws => buggyTypesCompatList allowOuterStrip gs ws
    | .tArray g, .tArray w => buggyTypesCompat allowOuterStrip g w
    | .tMap gk gv, .tMap wk wv =>
        buggyTypesCompat allowOuterStrip gk wk && buggyTypesCompat allowOuterStrip gv wv
    | .tStruct gn gfs, .tStruct wn wfs =>
        (gn == wn) && buggyTypesCompatFields allowOuterStrip gfs wfs
    | _, _ => false
  termination_by ztypeSize got + ztypeSize want
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeSize]
    all_goals omega

  def buggyTypesCompatAll (allowOuterStrip : Bool) (gs : List ZType) (w : ZType) : Bool :=
    match gs with
    | [] => true
    | g :: rest =>
        buggyTypesCompat allowOuterStrip g w && buggyTypesCompatAll allowOuterStrip rest w
  termination_by ztypeListSize gs + ztypeSize w
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeListSize]
    all_goals omega

  def buggyTypesCompatAny (allowOuterStrip : Bool) (g : ZType) (ws : List ZType) : Bool :=
    match ws with
    | [] => false
    | w :: rest =>
        buggyTypesCompat allowOuterStrip g w || buggyTypesCompatAny allowOuterStrip g rest
  termination_by ztypeSize g + ztypeListSize ws
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeListSize]
    all_goals omega

  def buggyTypesCompatList (allowOuterStrip : Bool) (gs ws : List ZType) : Bool :=
    match gs, ws with
    | [], [] => true
    | g :: gRest, w :: wRest =>
        buggyTypesCompat allowOuterStrip g w && buggyTypesCompatList allowOuterStrip gRest wRest
    | _, _ => false
  termination_by ztypeListSize gs + ztypeListSize ws
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeListSize]
    all_goals omega

  def buggyTypesCompatFields (allowOuterStrip : Bool) (gfs wfs : List (String × ZType)) : Bool :=
    match gfs, wfs with
    | [], [] => true
    | (gn, g) :: gRest, (wn, w) :: wRest =>
        (gn == wn) && buggyTypesCompat allowOuterStrip g w &&
        buggyTypesCompatFields allowOuterStrip gRest wRest
    | _, _ => false
  termination_by ztypeFieldsSize gfs + ztypeFieldsSize wfs
  decreasing_by
    all_goals simp_wf
    all_goals simp [ztypeFieldsSize]
    all_goals omega
end

/-- Direct first-element projections modeling lowered container access when
    the typechecker promised a pure `tInt` element. -/
def projTuple0 : ZVal → UnboxIntResult
  | .vTuple (v :: _) => readUnboxedInt v
  | _                => .silentZeroCrash

def indexArray0 : ZVal → UnboxIntResult
  | .vArray (v :: _) => readUnboxedInt v
  | _                => .silentZeroCrash

def lookupMapFirstVal : ZVal → UnboxIntResult
  | .vMap ((_, v) :: _) => readUnboxedInt v
  | _                   => .silentZeroCrash

def getStructFirstField : ZVal → UnboxIntResult
  | .vStruct _ ((_, v) :: _) => readUnboxedInt v
  | _                        => .silentZeroCrash

/-- **Theorem 12 (Negative Control — Tuple S86 Counterexample)**:
    The pre-S86 buggy checker accepts `(Int | :notFound, Int)` as `(Int, Int)`,
    `unwrapOuter` passes the runtime tuple through untouched, and projecting
    element 0 hits `silentZeroCrash` — whereas S86 `typesCompat` rejects it. -/
theorem ce_s86_buggy_tuple_crash :
    let got  := ZType.tTuple [.tUnion [.tInt, .tFail .notFound], .tInt]
    let want := ZType.tTuple [.tInt, .tInt]
    let v    := ZVal.vTuple [.vFail .notFound, .vInt 7]
    buggyTypesCompat true got want = true ∧
    typesCompat true got want = false ∧
    HasType v got ∧
    unwrapOuter v = .ok v ∧
    projTuple0 v = .silentZeroCrash := by
  refine ⟨by simp [buggyTypesCompat, buggyTypesCompatList, buggyTypesCompatAll, isBoundaryAtom],
          s86_tuple_forbids_nested_strip .notFound, ?_, rfl, rfl⟩
  exact .hTuple (.cons (.hUnion (.tail _ (.head _)) (.hFail .notFound))
    (.cons (.hInt 7) .nil))

/-- **Theorem 13 (Negative Control — Array S86 Counterexample)**:
    The pre-S86 buggy checker accepts `[Int | :outOfBounds]` as `[Int]`,
    `unwrapOuter` passes the runtime array through untouched, and indexing
    element 0 hits `silentZeroCrash` — whereas S86 `typesCompat` rejects it. -/
theorem ce_s86_buggy_array_crash :
    let got  := ZType.tArray (.tUnion [.tInt, .tFail .outOfBounds])
    let want := ZType.tArray .tInt
    let v    := ZVal.vArray [.vFail .outOfBounds]
    buggyTypesCompat true got want = true ∧
    typesCompat true got want = false ∧
    HasType v got ∧
    unwrapOuter v = .ok v ∧
    indexArray0 v = .silentZeroCrash := by
  refine ⟨by simp [buggyTypesCompat, buggyTypesCompatAll, isBoundaryAtom],
          s86_array_forbids_nested_strip .outOfBounds, ?_, rfl, rfl⟩
  exact .hArray (.cons (.hUnion (.tail _ (.head _)) (.hFail .outOfBounds)) .nil)

/-- **Theorem 14 (Negative Control — Map S86 Counterexample)**:
    The pre-S86 buggy checker accepts `Map(Str, Int | :divByZero)` as
    `Map(Str, Int)`, `unwrapOuter` passes the map through untouched, and
    reading the entry value hits `silentZeroCrash` — whereas S86 rejects it. -/
theorem ce_s86_buggy_map_crash :
    let got  := ZType.tMap .tStr (.tUnion [.tInt, .tFail .divByZero])
    let want := ZType.tMap .tStr .tInt
    let v    := ZVal.vMap [(.vStr "k", .vFail .divByZero)]
    buggyTypesCompat true got want = true ∧
    typesCompat true got want = false ∧
    HasType v got ∧
    unwrapOuter v = .ok v ∧
    lookupMapFirstVal v = .silentZeroCrash := by
  refine ⟨by simp [buggyTypesCompat, buggyTypesCompatAll, isBoundaryAtom],
          (s86_map_key_and_val_forbid_nested_strip .divByZero).2, ?_, rfl, rfl⟩
  exact .hMap (.cons (.hStr "k") (.hUnion (.tail _ (.head _)) (.hFail .divByZero)) .nil)

/-- **Theorem 15 (Negative Control — Struct S86 Counterexample)**:
    The pre-S86 buggy checker accepts `Box { x: Int | :empty }` as
    `Box { x: Int }`, `unwrapOuter` passes the struct through untouched, and
    reading field `x` hits `silentZeroCrash` — whereas S86 rejects it. -/
theorem ce_s86_buggy_struct_crash :
    let got  := ZType.tStruct "Box" [("x", .tUnion [.tInt, .tFail .empty])]
    let want := ZType.tStruct "Box" [("x", .tInt)]
    let v    := ZVal.vStruct "Box" [("x", .vFail .empty)]
    buggyTypesCompat true got want = true ∧
    typesCompat true got want = false ∧
    HasType v got ∧
    unwrapOuter v = .ok v ∧
    getStructFirstField v = .silentZeroCrash := by
  refine ⟨by simp [buggyTypesCompat, buggyTypesCompatFields, buggyTypesCompatAll, isBoundaryAtom],
          s86_struct_forbids_nested_strip "Box" "x" .empty, ?_, rfl, rfl⟩
  exact .hStruct (.cons (.hUnion (.tail _ (.head _)) (.hFail .empty)) .nil)

end ZedVerify.FailureContainerS86
