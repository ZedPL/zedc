/-
  Wave w74 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Tier2StackLocalFixedArrBoundsSound.lean

  Tier-2 Frame-Local Header-Free Fixed-Size Array Stack Promotion (`1 <= N <= 64`):
  Formalizes Zed's Tier-2 stack promotion of frame-local, linearly owned,
  compile-time-fixed-size arrays with `1 <= N <= 64`, proving:
    1. Exact semantic equivalence to Perceus heap-allocated arrays on all
       in-bounds reads (`0 <= i < N`) and writes,
    2. Exact `#outOfBounds` preservation on all out-of-bounds signed indices
       (`i < 0 || i >= N`), using the compile-time constant length `N` without
       any runtime length header word,
    3. ZERO heap allocations (`heapAllocs = 0`) and ZERO header words
       (`headerWords = 0`, eliding both the Perceus RC header word and the
       runtime length header word),
    4. ZERO `dup` and ZERO `drop` RC operations (`dupOps = 0`, `dropOps = 0`)
       for all promoted Tier-2 stack-local fixed-size arrays,
    5. Constructive negative-control counterexamples proving that relaxing the
       `i < 0` check, the `1 <= N <= 64` size gate, static-length requirement,
       unique linear ownership (`dupArr`), or frame-local non-escape guard
       breaks soundness or `#outOfBounds` preservation.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Tier2StackLocalFixedArrBoundsSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Tier2StackLocalFixedArrBoundsSound.lean
-/

namespace ZedVerify.Tier2StackLocalFixedArrBoundsSound

/-! ## Section 1: Fixed-Size Array Bounds (`1 <= N <= 64`) & Tier-2 Promotion Gate -/

/-- Minimum fixed array length eligible for Tier-2 stack promotion. -/
def tier2MinArrLen : Nat := 1

/-- Maximum fixed array length eligible for Tier-2 stack promotion. -/
def tier2MaxArrLen : Nat := 64

/-- Array shape known at an allocation site. -/
inductive ArrShape where
  | fixedArr (len : Nat)
  | dynArr (len : Nat)
  deriving DecidableEq, Repr

/-- Number of 64-bit element payload words occupied by an array shape. -/
def ArrShape.payloadWords : ArrShape → Nat
  | .fixedArr n => n
  | .dynArr n   => n

/-- Compile-time fixed length, if statically known. -/
def ArrShape.staticLen : ArrShape → Option Nat
  | .fixedArr n => some n
  | .dynArr _   => none

/-- Static ownership classification for an array allocation site. -/
inductive ArrOwnership where
  | linearLocal
  | sharedRC
  deriving DecidableEq, Repr

/-- Static escape classification for an array allocation site. -/
inductive ArrEscape where
  | frameLocal
  | escapesReturn
  | escapesGlobal
  | escapesCall
  deriving DecidableEq, Repr

/-- Lowering placement selected by the Tier-2 stack promotion pass. -/
inductive ArrPlacement where
  | heapRC
  | tier2StackHeaderFree
  deriving DecidableEq, Repr

/-- Header words per allocation: 2 on Perceus heap (`rc` + `len`), 0 on Tier-2 stack. -/
def headerWordsOf : ArrPlacement → Nat
  | .heapRC               => 2
  | .tier2StackHeaderFree => 0

/-- RC header words per allocation: 1 on Perceus heap, 0 on Tier-2 stack. -/
def rcHeaderWordsOf : ArrPlacement → Nat
  | .heapRC               => 1
  | .tier2StackHeaderFree => 0

/-- Total machine words allocated (header + payload) for a placement and shape. -/
def totalWordsOf (pl : ArrPlacement) (sh : ArrShape) : Nat :=
  headerWordsOf pl + sh.payloadWords

/-- Static allocation profile attached to each `allocArr` instruction. -/
structure ArrAllocProfile where
  shape : ArrShape
  ownership : ArrOwnership
  escape : ArrEscape
  deriving DecidableEq, Repr

/-- Decidable Tier-2 size-range predicate: `1 <= N <= 64`. -/
def inTier2SizeRange (n : Nat) : Bool :=
  decide (tier2MinArrLen ≤ n ∧ n ≤ tier2MaxArrLen)

/-- Fail-closed gate for Tier-2 frame-local header-free fixed-size array stack promotion. -/
def canPromoteTier2Arr (p : ArrAllocProfile) : Bool :=
  match p.shape with
  | .fixedArr n =>
      inTier2SizeRange n &&
      (p.ownership == .linearLocal) &&
      (p.escape == .frameLocal)
  | .dynArr _ => false

/-- Placement selector driven by `canPromoteTier2Arr`. -/
def selectArrPlacement (p : ArrAllocProfile) : ArrPlacement :=
  if canPromoteTier2Arr p then .tier2StackHeaderFree else .heapRC

theorem inTier2SizeRange_iff (n : Nat) :
    inTier2SizeRange n = true ↔ 1 ≤ n ∧ n ≤ 64 := by
  unfold inTier2SizeRange tier2MinArrLen tier2MaxArrLen
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem canPromoteTier2Arr_iff (p : ArrAllocProfile) :
    canPromoteTier2Arr p = true ↔
      ∃ n, p.shape = .fixedArr n ∧ 1 ≤ n ∧ n ≤ 64 ∧
           p.ownership = .linearLocal ∧ p.escape = .frameLocal := by
  cases hS : p.shape with
  | fixedArr n =>
      cases hO : p.ownership <;> cases hE : p.escape <;>
        (simp [canPromoteTier2Arr, inTier2SizeRange, tier2MinArrLen, tier2MaxArrLen, hS, hO, hE];
         try exact ⟨of_decide_eq_true, decide_eq_true⟩)
  | dynArr n =>
      simp [canPromoteTier2Arr, hS]

theorem selectArrPlacement_headerWords_zero (p : ArrAllocProfile)
    (h : canPromoteTier2Arr p = true) :
    headerWordsOf (selectArrPlacement p) = 0 ∧
    rcHeaderWordsOf (selectArrPlacement p) = 0 := by
  simp [selectArrPlacement, h, headerWordsOf, rcHeaderWordsOf]

theorem selectArrPlacement_saves_two_header_words (p : ArrAllocProfile)
    (h : canPromoteTier2Arr p = true) :
    totalWordsOf (selectArrPlacement p) p.shape + 2 = totalWordsOf .heapRC p.shape := by
  simp [selectArrPlacement, h, totalWordsOf, headerWordsOf, Nat.add_comm]

theorem selectArrPlacement_payload_preserved (p : ArrAllocProfile)
    (h : canPromoteTier2Arr p = true) :
    totalWordsOf (selectArrPlacement p) p.shape = p.shape.payloadWords := by
  simp [selectArrPlacement, h, totalWordsOf, headerWordsOf]

theorem canPromoteTier2Arr_rejects_zero (p : ArrAllocProfile)
    (h : p.shape = .fixedArr 0) :
    canPromoteTier2Arr p = false := by
  simp [canPromoteTier2Arr, h, inTier2SizeRange, tier2MinArrLen, tier2MaxArrLen]

theorem canPromoteTier2Arr_rejects_gt64 (p : ArrAllocProfile) {n : Nat}
    (h : p.shape = .fixedArr n) (hgt : 64 < n) :
    canPromoteTier2Arr p = false := by
  have hnot : ¬ (1 ≤ n ∧ n ≤ 64) := by omega
  simp [canPromoteTier2Arr, h, inTier2SizeRange, tier2MinArrLen, tier2MaxArrLen, hnot]

/-! ## Section 2: Signed-Index Bounds Checking & Exact `#outOfBounds` Semantics -/

/-- Outcome of indexing an array with a signed integer `i : Int`. -/
inductive ReadResult where
  | val (v : Int)
  | outOfBounds
  deriving DecidableEq, Repr

/-- Decidable signed out-of-bounds predicate: `i < 0 || i >= N`. -/
def isOobIndex (n : Nat) (i : Int) : Bool :=
  decide (i < 0 ∨ i ≥ (n : Int))

/-- Reference heap-allocated array read using runtime `elems.length`. -/
def heapArrRead (elems : List Int) (i : Int) : ReadResult :=
  if isOobIndex elems.length i then .outOfBounds
  else
    match elems[i.toNat]? with
    | some v => .val v
    | none   => .outOfBounds

/-- Tier-2 header-free stack array read using compile-time constant length `N`. -/
def stackArrRead (N : Nat) (elems : List Int) (i : Int) : ReadResult :=
  if isOobIndex N i then .outOfBounds
  else
    match elems[i.toNat]? with
    | some v => .val v
    | none   => .outOfBounds

/-- Unsafe stack read that omits the `i < 0` lower-bound check (for negative control CE1). -/
def stackArrReadUnsafeNoNegCheck (N : Nat) (elems : List Int) (i : Int) : ReadResult :=
  if decide (i ≥ (N : Int)) then .outOfBounds
  else
    match elems[i.toNat]? with
    | some v => .val v
    | none   => .outOfBounds

/-- Functional list element update preserving length. -/
def setListAt : List Int → Nat → Int → Option (List Int)
  | [], _, _          => none
  | _ :: xs, 0, v     => some (v :: xs)
  | x :: xs, k + 1, v =>
      match setListAt xs k v with
      | none     => none
      | some xs' => some (x :: xs')

/-- Reference heap-allocated array write with signed bounds check. -/
def heapArrWrite (elems : List Int) (i : Int) (v : Int) : Option (List Int) :=
  if isOobIndex elems.length i then none
  else setListAt elems i.toNat v

/-- Tier-2 header-free stack array write using compile-time constant length `N`. -/
def stackArrWrite (N : Nat) (elems : List Int) (i : Int) (v : Int) : Option (List Int) :=
  if isOobIndex N i then none
  else setListAt elems i.toNat v

theorem isOobIndex_true_iff (n : Nat) (i : Int) :
    isOobIndex n i = true ↔ i < 0 ∨ i ≥ (n : Int) := by
  simp [isOobIndex]

theorem isOobIndex_false_iff (n : Nat) (i : Int) :
    isOobIndex n i = false ↔ 0 ≤ i ∧ i < (n : Int) := by
  simp [isOobIndex]

theorem toNat_lt_of_inBounds {n : Nat} {i : Int} (h0 : 0 ≤ i) (hlt : i < (n : Int)) :
    i.toNat < n := by
  omega

theorem stackArrRead_eq_heapArrRead {N : Nat} {elems : List Int}
    (hlen : elems.length = N) (i : Int) :
    stackArrRead N elems i = heapArrRead elems i := by
  simp [stackArrRead, heapArrRead, hlen]

theorem stackArrRead_inBounds_exact {N : Nat} {elems : List Int} {i : Int}
    (hlen : elems.length = N) (h0 : 0 ≤ i) (hlt : i < (N : Int)) :
    let hk : i.toNat < elems.length := by omega
    stackArrRead N elems i = .val (elems[i.toNat]'hk) ∧
    heapArrRead elems i = .val (elems[i.toNat]'hk) := by
  have hk : i.toNat < elems.length := by omega
  have hoobN : isOobIndex N i = false := (isOobIndex_false_iff N i).mpr ⟨h0, hlt⟩
  have hoobL : isOobIndex elems.length i = false := by rw [hlen]; exact hoobN
  have hget : elems[i.toNat]? = some (elems[i.toNat]'hk) := List.getElem?_eq_getElem hk
  constructor
  · simp [stackArrRead, hoobN, hget]
  · simp [heapArrRead, hoobL, hget]

theorem stackArrRead_neg_outOfBounds (N : Nat) (elems : List Int) {i : Int}
    (hneg : i < 0) :
    stackArrRead N elems i = .outOfBounds ∧ heapArrRead elems i = .outOfBounds := by
  have h1 : isOobIndex N i = true := (isOobIndex_true_iff N i).mpr (Or.inl hneg)
  have h2 : isOobIndex elems.length i = true :=
    (isOobIndex_true_iff elems.length i).mpr (Or.inl hneg)
  simp [stackArrRead, heapArrRead, h1, h2]

theorem stackArrRead_ge_outOfBounds {N : Nat} {elems : List Int}
    (hlen : elems.length = N) {i : Int} (hge : i ≥ (N : Int)) :
    stackArrRead N elems i = .outOfBounds ∧ heapArrRead elems i = .outOfBounds := by
  have h1 : isOobIndex N i = true := (isOobIndex_true_iff N i).mpr (Or.inr hge)
  have h2 : isOobIndex elems.length i = true := by rw [hlen]; exact h1
  simp [stackArrRead, heapArrRead, h1, h2]

theorem stackArrRead_oob_iff {N : Nat} {elems : List Int}
    (hlen : elems.length = N) (i : Int) :
    stackArrRead N elems i = .outOfBounds ↔ (i < 0 ∨ i ≥ (N : Int)) := by
  constructor
  · intro h
    by_cases hoob : i < 0 ∨ i ≥ (N : Int)
    · exact hoob
    · exfalso
      have h0 : 0 ≤ i := by omega
      have hlt : i < (N : Int) := by omega
      have hex := (stackArrRead_inBounds_exact hlen h0 hlt).1
      rw [hex] at h
      cases h
  · intro hoob
    rcases hoob with hneg | hge
    · exact (stackArrRead_neg_outOfBounds N elems hneg).1
    · exact (stackArrRead_ge_outOfBounds hlen hge).1

theorem setListAt_length {xs xs' : List Int} {k : Nat} {v : Int}
    (h : setListAt xs k v = some xs') :
    xs'.length = xs.length := by
  induction xs generalizing k xs' with
  | nil => simp [setListAt] at h
  | cons x tl ih =>
      cases k with
      | zero =>
          simp [setListAt] at h
          subst h
          rfl
      | succ k' =>
          simp only [setListAt] at h
          cases hrec : setListAt tl k' v with
          | none => rw [hrec] at h; cases h
          | some tl' =>
              rw [hrec] at h
              injection h with heq
              subst heq
              simp [ih hrec]

theorem stackArrWrite_eq_heapArrWrite {N : Nat} {elems : List Int}
    (hlen : elems.length = N) (i : Int) (v : Int) :
    stackArrWrite N elems i v = heapArrWrite elems i v := by
  simp [stackArrWrite, heapArrWrite, hlen]

theorem stackArrWrite_length {N : Nat} {elems elems' : List Int} {i v : Int}
    (hlen : elems.length = N) (hw : stackArrWrite N elems i v = some elems') :
    elems'.length = N := by
  unfold stackArrWrite at hw
  cases hoob : isOobIndex N i with
  | true => rw [hoob] at hw; cases hw
  | false =>
      rw [hoob] at hw
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      rw [setListAt_length hw, hlen]

/-! ## Section 3: Concrete Frame IR & Decidable Tier-2 Frame-Local Array Verifier -/

abbrev Var := Nat

/-- Concrete activation-frame IR for fixed-size and dynamic array operations. -/
inductive Instr where
  | constInt (dst : Var) (v : Int)
  | allocArr (dst : Var) (prof : ArrAllocProfile) (init : List Int)
  | arrGet (dst : Var) (arrVar : Var) (idxVar : Var)
  | arrSet (arrVar : Var) (idxVar : Var) (valVar : Var)
  | arrLen (dst : Var) (arrVar : Var)
  | dupArr (dst : Var) (src : Var)
  | dropArr (src : Var)
  | storeGlobal (src : Var)
  | addInt (dst : Var) (a b : Var)
  | retVar (src : Var)
  deriving DecidableEq, Repr

/-- Abstract value classification tracked by the Tier-2 frame-local verifier. -/
inductive AbsVal where
  | uninit
  | scalar
  | heapArr
  | stackArr (oid : Nat) (len : Nat)
  deriving DecidableEq, Repr

def AbsVal.isStackArr : AbsVal → Bool
  | .stackArr _ _ => true
  | _             => false

/-- Abstract state for Tier-2 frame-local fixed-size array verification. -/
structure AbsState where
  vars : Var → AbsVal
  nextId : Nat

def AbsState.empty : AbsState :=
  { vars := fun _ => .uninit, nextId := 0 }

def setAbsVar (m : Var → AbsVal) (x : Var) (v : AbsVal) : Var → AbsVal :=
  fun y => if y == x then v else m y

private theorem setAbsVar_eq (m : Var → AbsVal) (x : Var) (v : AbsVal) :
    setAbsVar m x v x = v := by
  simp [setAbsVar]

private theorem setAbsVar_ne (m : Var → AbsVal) (x y : Var) (v : AbsVal) (h : y ≠ x) :
    setAbsVar m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setAbsVar, hbeq]

/--
  Decidable single-instruction Tier-2 verifier enforcing:
    1. No live `stackArr` variable is overwritten without an explicit `dropArr`.
    2. `allocArr` with `canPromoteTier2Arr prof = true` checks `init.length == n`
       where `1 <= n <= 64`, and assigns a fresh unique `.stackArr st.nextId n`.
    3. `dupArr` is forbidden on `.stackArr` (zero `dup` ops, unique linear ownership).
    4. `storeGlobal` and `retVar` are forbidden on `.stackArr` (strict frame-locality).
    5. `dropArr` ends a `.stackArr`'s lifetime with zero runtime RC drop ops.
-/
def checkTier2Instr (st : AbsState) (ins : Instr) : Option AbsState :=
  match ins with
  | .constInt dst _ =>
      if (st.vars dst).isStackArr then none
      else some { st with vars := setAbsVar st.vars dst .scalar }
  | .allocArr dst prof init =>
      if (st.vars dst).isStackArr then none
      else if init.length != prof.shape.payloadWords then none
      else
        match prof.shape with
        | .fixedArr n =>
            if canPromoteTier2Arr prof then
              some { vars := setAbsVar st.vars dst (.stackArr st.nextId n),
                     nextId := st.nextId + 1 }
            else
              some { vars := setAbsVar st.vars dst .heapArr,
                     nextId := st.nextId + 1 }
        | .dynArr _ =>
            some { vars := setAbsVar st.vars dst .heapArr,
                   nextId := st.nextId + 1 }
  | .arrGet dst arrVar idxVar =>
      if (st.vars dst).isStackArr then none
      else
        match st.vars arrVar, st.vars idxVar with
        | .stackArr _ _, .scalar => some { st with vars := setAbsVar st.vars dst .scalar }
        | .heapArr, .scalar      => some { st with vars := setAbsVar st.vars dst .scalar }
        | _, _                   => none
  | .arrSet arrVar idxVar valVar =>
      match st.vars arrVar, st.vars idxVar, st.vars valVar with
      | .stackArr _ _, .scalar, .scalar => some st
      | .heapArr, .scalar, .scalar      => some st
      | _, _, _                         => none
  | .arrLen dst arrVar =>
      if (st.vars dst).isStackArr then none
      else
        match st.vars arrVar with
        | .stackArr _ _ => some { st with vars := setAbsVar st.vars dst .scalar }
        | .heapArr      => some { st with vars := setAbsVar st.vars dst .scalar }
        | _             => none
  | .dupArr dst src =>
      if (st.vars dst).isStackArr then none
      else
        match st.vars src with
        | .heapArr => some { st with vars := setAbsVar st.vars dst .heapArr }
        | _        => none
  | .dropArr src =>
      match st.vars src with
      | .stackArr _ _ => some { st with vars := setAbsVar st.vars src .uninit }
      | .heapArr      => some { st with vars := setAbsVar st.vars src .uninit }
      | _             => none
  | .storeGlobal src =>
      match st.vars src with
      | .heapArr => some st
      | _        => none
  | .addInt dst a b =>
      if (st.vars dst).isStackArr then none
      else
        match st.vars a, st.vars b with
        | .scalar, .scalar => some { st with vars := setAbsVar st.vars dst .scalar }
        | _, _             => none
  | .retVar src =>
      match st.vars src with
      | .scalar  => some st
      | .heapArr => some st
      | _        => none

/-- Decidable whole-program Tier-2 verifier. -/
def checkTier2Prog (st : AbsState) : List Instr → Option AbsState
  | [] => some st
  | ins :: rest =>
      match checkTier2Instr st ins with
      | none     => none
      | some st' => checkTier2Prog st' rest

/-- Well-formedness invariant on abstract Tier-2 states:
    1. Every live `stackArr` ID is `< nextId` and its static length satisfies `1 <= len <= 64`.
    2. Every live `stackArr` ID has at most ONE owning variable (strict uniqueness). -/
structure AbsWellFormed (st : AbsState) : Prop where
  bounded : ∀ v oid len, st.vars v = .stackArr oid len →
    oid < st.nextId ∧ 1 ≤ len ∧ len ≤ 64
  uniqueOwner : ∀ v1 v2 oid len1 len2,
    st.vars v1 = .stackArr oid len1 → st.vars v2 = .stackArr oid len2 → v1 = v2

theorem absWellFormed_empty : AbsWellFormed AbsState.empty := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ h; simp [AbsState.empty] at h
  · intro _ _ _ _ _ h _; simp [AbsState.empty] at h

private theorem absWellFormed_setNonStack {st : AbsState} (hwf : AbsWellFormed st)
    (dst : Var) (av : AbsVal) (hns : av.isStackArr = false) :
    AbsWellFormed { st with vars := setAbsVar st.vars dst av } := by
  refine ⟨?_, ?_⟩
  · intro v oid len hv
    dsimp only at hv ⊢
    by_cases hvd : v = dst
    · subst hvd; rw [setAbsVar_eq] at hv; rw [hv] at hns; cases hns
    · rw [setAbsVar_ne _ _ _ _ hvd] at hv; exact hwf.bounded v oid len hv
  · intro v1 v2 oid len1 len2 h1 h2
    dsimp only at h1 h2
    by_cases h1d : v1 = dst
    · subst h1d; rw [setAbsVar_eq] at h1; rw [h1] at hns; cases hns
    · by_cases h2d : v2 = dst
      · subst h2d; rw [setAbsVar_eq] at h2; rw [h2] at hns; cases hns
      · rw [setAbsVar_ne _ _ _ _ h1d] at h1
        rw [setAbsVar_ne _ _ _ _ h2d] at h2
        exact hwf.uniqueOwner v1 v2 oid len1 len2 h1 h2

private theorem absWellFormed_setHeapFresh {st : AbsState} (hwf : AbsWellFormed st)
    (dst : Var) :
    AbsWellFormed { vars := setAbsVar st.vars dst .heapArr, nextId := st.nextId + 1 } := by
  refine ⟨?_, ?_⟩
  · intro v oid len hv
    dsimp only at hv ⊢
    by_cases hvd : v = dst
    · subst hvd; rw [setAbsVar_eq] at hv; cases hv
    · rw [setAbsVar_ne _ _ _ _ hvd] at hv
      have hb := hwf.bounded v oid len hv
      exact ⟨Nat.lt_succ_of_lt hb.1, hb.2.1, hb.2.2⟩
  · intro v1 v2 oid len1 len2 h1 h2
    dsimp only at h1 h2
    by_cases h1d : v1 = dst
    · subst h1d; rw [setAbsVar_eq] at h1; cases h1
    · by_cases h2d : v2 = dst
      · subst h2d; rw [setAbsVar_eq] at h2; cases h2
      · rw [setAbsVar_ne _ _ _ _ h1d] at h1
        rw [setAbsVar_ne _ _ _ _ h2d] at h2
        exact hwf.uniqueOwner v1 v2 oid len1 len2 h1 h2

private theorem absWellFormed_setStackFresh {st : AbsState} (hwf : AbsWellFormed st)
    (dst : Var) {len : Nat} (hlo : 1 ≤ len) (hhi : len ≤ 64) :
    AbsWellFormed { vars := setAbsVar st.vars dst (.stackArr st.nextId len),
                    nextId := st.nextId + 1 } := by
  refine ⟨?_, ?_⟩
  · intro v oid l hv
    dsimp only at hv ⊢
    by_cases hvd : v = dst
    · subst hvd; rw [setAbsVar_eq] at hv
      injection hv with hoid hlen
      subst hoid; subst hlen
      exact ⟨Nat.lt_succ_self st.nextId, hlo, hhi⟩
    · rw [setAbsVar_ne _ _ _ _ hvd] at hv
      have hb := hwf.bounded v oid l hv
      exact ⟨Nat.lt_succ_of_lt hb.1, hb.2.1, hb.2.2⟩
  · intro v1 v2 oid l1 l2 h1 h2
    dsimp only at h1 h2
    by_cases h1d : v1 = dst
    · subst h1d; rw [setAbsVar_eq] at h1
      injection h1 with hoid1 _
      by_cases h2d : v2 = v1
      · exact h2d.symm
      · rw [setAbsVar_ne _ _ _ _ h2d] at h2
        have hlt := (hwf.bounded v2 oid l2 h2).1
        omega
    · by_cases h2d : v2 = dst
      · subst h2d; rw [setAbsVar_eq] at h2
        injection h2 with hoid2 _
        rw [setAbsVar_ne _ _ _ _ h1d] at h1
        have hlt := (hwf.bounded v1 oid l1 h1).1
        omega
      · rw [setAbsVar_ne _ _ _ _ h1d] at h1
        rw [setAbsVar_ne _ _ _ _ h2d] at h2
        exact hwf.uniqueOwner v1 v2 oid l1 l2 h1 h2

theorem checkTier2Instr_preserves_wf {st st' : AbsState} {ins : Instr}
    (hwf : AbsWellFormed st) (hchk : checkTier2Instr st ins = some st') :
    AbsWellFormed st' := by
  cases ins with
  | constInt dst v =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · injection hchk with heq; subst heq
        exact absWellFormed_setNonStack hwf dst .scalar rfl
  | allocArr dst prof init =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · split at hchk
        · cases hchk
        · cases hS : prof.shape with
          | fixedArr n =>
              rw [hS] at hchk
              dsimp only at hchk
              cases hprom : canPromoteTier2Arr prof with
              | true =>
                  rw [hprom] at hchk
                  simp only [↓reduceIte] at hchk
                  injection hchk with heq; subst heq
                  have hiff := (canPromoteTier2Arr_iff prof).mp hprom
                  rcases hiff with ⟨n', hS', hlo, hhi, _, _⟩
                  rw [hS] at hS'
                  injection hS' with hnn
                  subst hnn
                  exact absWellFormed_setStackFresh hwf dst hlo hhi
              | false =>
                  rw [hprom] at hchk
                  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
                  injection hchk with heq; subst heq
                  exact absWellFormed_setHeapFresh hwf dst
          | dynArr n =>
              rw [hS] at hchk
              dsimp only at hchk
              injection hchk with heq; subst heq
              exact absWellFormed_setHeapFresh hwf dst
  | arrGet dst arrVar idxVar =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · split at hchk <;> cases hchk
        · exact absWellFormed_setNonStack hwf dst .scalar rfl
        · exact absWellFormed_setNonStack hwf dst .scalar rfl
  | arrSet arrVar idxVar valVar =>
      simp only [checkTier2Instr] at hchk
      split at hchk <;> cases hchk
      · exact hwf
      · exact hwf
  | arrLen dst arrVar =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · split at hchk <;> cases hchk
        · exact absWellFormed_setNonStack hwf dst .scalar rfl
        · exact absWellFormed_setNonStack hwf dst .scalar rfl
  | dupArr dst src =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · split at hchk <;> cases hchk
        exact absWellFormed_setNonStack hwf dst .heapArr rfl
  | dropArr src =>
      simp only [checkTier2Instr] at hchk
      split at hchk <;> cases hchk
      · exact absWellFormed_setNonStack hwf src .uninit rfl
      · exact absWellFormed_setNonStack hwf src .uninit rfl
  | storeGlobal src =>
      simp only [checkTier2Instr] at hchk
      split at hchk <;> cases hchk
      exact hwf
  | addInt dst a b =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · split at hchk <;> cases hchk
        exact absWellFormed_setNonStack hwf dst .scalar rfl
  | retVar src =>
      simp only [checkTier2Instr] at hchk
      split at hchk <;> cases hchk
      · exact hwf
      · exact hwf

theorem checkTier2Prog_preserves_wf {st st' : AbsState} {prog : List Instr}
    (hwf : AbsWellFormed st) (hchk : checkTier2Prog st prog = some st') :
    AbsWellFormed st' := by
  induction prog generalizing st with
  | nil =>
      simp [checkTier2Prog] at hchk
      subst hchk; exact hwf
  | cons ins rest ih =>
      simp only [checkTier2Prog] at hchk
      cases h1 : checkTier2Instr st ins with
      | none => rw [h1] at hchk; cases hchk
      | some st1 =>
          rw [h1] at hchk
          exact ih (checkTier2Instr_preserves_wf hwf h1) hchk

/-! ## Section 4: Dual-World Concrete Operational Semantics -/

/-- Exact cost accounting for heap allocations, header words, and RC `dup`/`drop` ops. -/
structure CostMetrics where
  heapAllocs    : Nat := 0
  stackAllocs   : Nat := 0
  headerWords   : Nat := 0
  payloadWords  : Nat := 0
  dupOps        : Nat := 0
  dropOps       : Nat := 0
  elidedDropOps : Nat := 0
  deriving DecidableEq, Repr

/-- Zero-overhead predicate: zero heap allocations, zero header words, zero `dup`/`drop` ops. -/
def ZeroHeapAndRc (m : CostMetrics) : Prop :=
  m.heapAllocs = 0 ∧ m.headerWords = 0 ∧ m.dupOps = 0 ∧ m.dropOps = 0

/-- Perceus heap-allocated array object (carries RC + runtime length header). -/
structure HeapArrObj where
  rc : Nat
  elems : List Int
  live : Bool
  deriving DecidableEq, Repr

/-- Tier-2 header-free stack array slot: structurally carries ZERO RC word and ZERO len word. -/
structure StackArrSlot where
  elems : List Int
  live : Bool
  deriving DecidableEq, Repr

/-- Runtime values in the reference Perceus heap machine. -/
inductive HVal where
  | uninit
  | intVal (v : Int)
  | outOfBounds
  | heapRef (oid : Nat)
  deriving DecidableEq, Repr

/-- Runtime values in the Tier-2 header-free stack machine. -/
inductive TVal where
  | uninit
  | intVal (v : Int)
  | outOfBounds
  | heapRef (oid : Nat)
  | stackSlot (oid : Nat) (staticLen : Nat)
  deriving DecidableEq, Repr

/-- Observable program result values (including Zed `#outOfBounds`). -/
inductive ObsVal where
  | intVal (v : Int)
  | outOfBounds
  | heapRef (oid : Nat)
  deriving DecidableEq, Repr

/-- Machine trap reasons. -/
inductive TrapKind where
  | typeError
  | useAfterFree
  | sharedMutation
  | illegalStackDup
  | escapingStackRef
  | danglingStackReturn
  deriving DecidableEq, Repr

/-- Reference Perceus heap machine state. -/
structure HeapState where
  env : Var → HVal
  heap : Nat → Option HeapArrObj
  globals : List ObsVal
  nextId : Nat
  metrics : CostMetrics

def HeapState.empty : HeapState :=
  { env := fun _ => .uninit, heap := fun _ => none, globals := [], nextId := 0, metrics := {} }

def setHEnv (m : Var → HVal) (x : Var) (v : HVal) : Var → HVal :=
  fun y => if y == x then v else m y

def setHeap (m : Nat → Option HeapArrObj) (oid : Nat) (v : Option HeapArrObj) :
    Nat → Option HeapArrObj :=
  fun k => if k == oid then v else m k

inductive HStepOutcome where
  | cont (st : HeapState)
  | returned (v : ObsVal) (st : HeapState)
  | trap (k : TrapKind)

/-- Single-step execution in the reference Perceus heap array machine. -/
def stepHeap (st : HeapState) (ins : Instr) : HStepOutcome :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setHEnv st.env dst (.intVal v) }
  | .allocArr dst _ init =>
      let oid := st.nextId
      let obj : HeapArrObj := { rc := 1, elems := init, live := true }
      let m := st.metrics
      let m' : CostMetrics :=
        { m with
          heapAllocs := m.heapAllocs + 1
          headerWords := m.headerWords + 2
          payloadWords := m.payloadWords + init.length }
      .cont { st with
        env := setHEnv st.env dst (.heapRef oid)
        heap := setHeap st.heap oid (some obj)
        nextId := oid + 1
        metrics := m' }
  | .arrGet dst arrVar idxVar =>
      match st.env arrVar, st.env idxVar with
      | .heapRef oid, .intVal idx =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                match heapArrRead obj.elems idx with
                | .val v       => .cont { st with env := setHEnv st.env dst (.intVal v) }
                | .outOfBounds => .cont { st with env := setHEnv st.env dst .outOfBounds }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | .heapRef _, .outOfBounds =>
          .cont { st with env := setHEnv st.env dst .outOfBounds }
      | _, _ => .trap .typeError
  | .arrSet arrVar idxVar valVar =>
      match st.env arrVar, st.env idxVar, st.env valVar with
      | .heapRef oid, .intVal idx, .intVal v =>
          match st.heap oid with
          | some obj =>
              if !obj.live || obj.rc == 0 then .trap .useAfterFree
              else if obj.rc != 1 then .trap .sharedMutation
              else
                match heapArrWrite obj.elems idx v with
                | some elems' =>
                    .cont { st with heap := setHeap st.heap oid (some { obj with elems := elems' }) }
                | none => .returned .outOfBounds st
          | none => .trap .useAfterFree
      | .heapRef _, .outOfBounds, _ => .returned .outOfBounds st
      | .heapRef _, _, .outOfBounds => .returned .outOfBounds st
      | _, _, _ => .trap .typeError
  | .arrLen dst arrVar =>
      match st.env arrVar with
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                .cont { st with env := setHEnv st.env dst (.intVal (obj.elems.length : Int)) }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .dupArr dst src =>
      match st.env src with
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let obj' := { obj with rc := obj.rc + 1 }
                let m := st.metrics
                .cont { st with
                  env := setHEnv st.env dst (.heapRef oid)
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with dupOps := m.dupOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .dropArr src =>
      match st.env src with
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let newRc := obj.rc - 1
                let obj' := { obj with rc := newRc, live := decide (newRc > 0) }
                let m := st.metrics
                .cont { st with
                  env := setHEnv st.env src .uninit
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with dropOps := m.dropOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .storeGlobal src =>
      match st.env src with
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                .cont { st with globals := st.globals ++ [.heapRef oid] }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .addInt dst a b =>
      match st.env a, st.env b with
      | .intVal va, .intVal vb => .cont { st with env := setHEnv st.env dst (.intVal (va + vb)) }
      | .outOfBounds, _        => .cont { st with env := setHEnv st.env dst .outOfBounds }
      | _, .outOfBounds        => .cont { st with env := setHEnv st.env dst .outOfBounds }
      | _, _                   => .trap .typeError
  | .retVar src =>
      match st.env src with
      | .intVal v    => .returned (.intVal v) st
      | .outOfBounds => .returned .outOfBounds st
      | .heapRef oid => .returned (.heapRef oid) st
      | .uninit      => .trap .typeError

/-- Multi-step execution in the reference Perceus heap machine. -/
def execHeap (st : HeapState) : List Instr → HStepOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepHeap st ins with
      | .cont st'      => execHeap st' rest
      | .returned v s' => .returned v s'
      | .trap k        => .trap k

/-- Tier-2 frame-local header-free fixed-size array stack machine state. -/
structure Tier2State where
  env : Var → TVal
  heap : Nat → Option HeapArrObj
  stack : Nat → Option StackArrSlot
  globals : List ObsVal
  nextId : Nat
  metrics : CostMetrics

def Tier2State.empty : Tier2State :=
  { env := fun _ => .uninit
    heap := fun _ => none
    stack := fun _ => none
    globals := []
    nextId := 0
    metrics := {} }

def setTEnv (m : Var → TVal) (x : Var) (v : TVal) : Var → TVal :=
  fun y => if y == x then v else m y

def setStack (m : Nat → Option StackArrSlot) (oid : Nat) (v : Option StackArrSlot) :
    Nat → Option StackArrSlot :=
  fun k => if k == oid then v else m k

inductive TStepOutcome where
  | cont (st : Tier2State)
  | returned (v : ObsVal) (st : Tier2State)
  | trap (k : TrapKind)

/-- Single-step execution in the Tier-2 header-free stack-promoted array machine. -/
def stepTier2 (st : Tier2State) (ins : Instr) : TStepOutcome :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setTEnv st.env dst (.intVal v) }
  | .allocArr dst prof init =>
      let oid := st.nextId
      let m := st.metrics
      match prof.shape with
      | .fixedArr n =>
          if canPromoteTier2Arr prof then
            let slot : StackArrSlot := { elems := init, live := true }
            let m' : CostMetrics :=
              { m with
                stackAllocs := m.stackAllocs + 1
                payloadWords := m.payloadWords + init.length }
            .cont { st with
              env := setTEnv st.env dst (.stackSlot oid n)
              stack := setStack st.stack oid (some slot)
              nextId := oid + 1
              metrics := m' }
          else
            let obj : HeapArrObj := { rc := 1, elems := init, live := true }
            let m' : CostMetrics :=
              { m with
                heapAllocs := m.heapAllocs + 1
                headerWords := m.headerWords + 2
                payloadWords := m.payloadWords + init.length }
            .cont { st with
              env := setTEnv st.env dst (.heapRef oid)
              heap := setHeap st.heap oid (some obj)
              nextId := oid + 1
              metrics := m' }
      | .dynArr _ =>
          let obj : HeapArrObj := { rc := 1, elems := init, live := true }
          let m' : CostMetrics :=
            { m with
              heapAllocs := m.heapAllocs + 1
              headerWords := m.headerWords + 2
              payloadWords := m.payloadWords + init.length }
          .cont { st with
            env := setTEnv st.env dst (.heapRef oid)
            heap := setHeap st.heap oid (some obj)
            nextId := oid + 1
            metrics := m' }
  | .arrGet dst arrVar idxVar =>
      match st.env arrVar, st.env idxVar with
      | .stackSlot oid n, .intVal idx =>
          match st.stack oid with
          | some slot =>
              if slot.live then
                match stackArrRead n slot.elems idx with
                | .val v       => .cont { st with env := setTEnv st.env dst (.intVal v) }
                | .outOfBounds => .cont { st with env := setTEnv st.env dst .outOfBounds }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | .stackSlot _ _, .outOfBounds =>
          .cont { st with env := setTEnv st.env dst .outOfBounds }
      | .heapRef oid, .intVal idx =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                match heapArrRead obj.elems idx with
                | .val v       => .cont { st with env := setTEnv st.env dst (.intVal v) }
                | .outOfBounds => .cont { st with env := setTEnv st.env dst .outOfBounds }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | .heapRef _, .outOfBounds =>
          .cont { st with env := setTEnv st.env dst .outOfBounds }
      | _, _ => .trap .typeError
  | .arrSet arrVar idxVar valVar =>
      match st.env arrVar, st.env idxVar, st.env valVar with
      | .stackSlot oid n, .intVal idx, .intVal v =>
          match st.stack oid with
          | some slot =>
              if !slot.live then .trap .useAfterFree
              else
                match stackArrWrite n slot.elems idx v with
                | some elems' =>
                    .cont { st with stack := setStack st.stack oid (some { slot with elems := elems' }) }
                | none => .returned .outOfBounds st
          | none => .trap .useAfterFree
      | .stackSlot _ _, .outOfBounds, _ => .returned .outOfBounds st
      | .stackSlot _ _, _, .outOfBounds => .returned .outOfBounds st
      | .heapRef oid, .intVal idx, .intVal v =>
          match st.heap oid with
          | some obj =>
              if !obj.live || obj.rc == 0 then .trap .useAfterFree
              else if obj.rc != 1 then .trap .sharedMutation
              else
                match heapArrWrite obj.elems idx v with
                | some elems' =>
                    .cont { st with heap := setHeap st.heap oid (some { obj with elems := elems' }) }
                | none => .returned .outOfBounds st
          | none => .trap .useAfterFree
      | .heapRef _, .outOfBounds, _ => .returned .outOfBounds st
      | .heapRef _, _, .outOfBounds => .returned .outOfBounds st
      | _, _, _ => .trap .typeError
  | .arrLen dst arrVar =>
      match st.env arrVar with
      | .stackSlot oid n =>
          match st.stack oid with
          | some slot =>
              if slot.live then
                .cont { st with env := setTEnv st.env dst (.intVal (n : Int)) }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                .cont { st with env := setTEnv st.env dst (.intVal (obj.elems.length : Int)) }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .dupArr dst src =>
      match st.env src with
      | .stackSlot _ _ => .trap .illegalStackDup
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let obj' := { obj with rc := obj.rc + 1 }
                let m := st.metrics
                .cont { st with
                  env := setTEnv st.env dst (.heapRef oid)
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with dupOps := m.dupOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .dropArr src =>
      match st.env src with
      | .stackSlot oid _ =>
          match st.stack oid with
          | some slot =>
              if slot.live then
                let m := st.metrics
                .cont { st with
                  env := setTEnv st.env src .uninit
                  stack := setStack st.stack oid (some { slot with live := false })
                  metrics := { m with elidedDropOps := m.elidedDropOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let newRc := obj.rc - 1
                let obj' := { obj with rc := newRc, live := decide (newRc > 0) }
                let m := st.metrics
                .cont { st with
                  env := setTEnv st.env src .uninit
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with dropOps := m.dropOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .storeGlobal src =>
      match st.env src with
      | .stackSlot _ _ => .trap .escapingStackRef
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                .cont { st with globals := st.globals ++ [.heapRef oid] }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .addInt dst a b =>
      match st.env a, st.env b with
      | .intVal va, .intVal vb => .cont { st with env := setTEnv st.env dst (.intVal (va + vb)) }
      | .outOfBounds, _        => .cont { st with env := setTEnv st.env dst .outOfBounds }
      | _, .outOfBounds        => .cont { st with env := setTEnv st.env dst .outOfBounds }
      | _, _                   => .trap .typeError
  | .retVar src =>
      match st.env src with
      | .intVal v      => .returned (.intVal v) st
      | .outOfBounds   => .returned .outOfBounds st
      | .heapRef oid   => .returned (.heapRef oid) st
      | .stackSlot _ _ => .trap .danglingStackReturn
      | .uninit        => .trap .typeError

/-- Multi-step execution in the Tier-2 header-free stack machine. -/
def execTier2 (st : Tier2State) : List Instr → TStepOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepTier2 st ins with
      | .cont st'      => execTier2 st' rest
      | .returned v s' => .returned v s'
      | .trap k        => .trap k

/-- Hypothetical UNSAFE machine omitting the `i < 0` check on `arrGet` (Negative Control CE1). -/
def stepTier2UnsafeNoNegCheck (st : Tier2State) (ins : Instr) : TStepOutcome :=
  match ins with
  | .arrGet dst arrVar idxVar =>
      match st.env arrVar, st.env idxVar with
      | .stackSlot oid n, .intVal idx =>
          match st.stack oid with
          | some slot =>
              if slot.live then
                match stackArrReadUnsafeNoNegCheck n slot.elems idx with
                | .val v       => .cont { st with env := setTEnv st.env dst (.intVal v) }
                | .outOfBounds => .cont { st with env := setTEnv st.env dst .outOfBounds }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _, _ => stepTier2 st ins
  | _ => stepTier2 st ins

def execTier2UnsafeNoNegCheck (st : Tier2State) : List Instr → TStepOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepTier2UnsafeNoNegCheck st ins with
      | .cont st'      => execTier2UnsafeNoNegCheck st' rest
      | .returned v s' => .returned v s'
      | .trap k        => .trap k

/-- Hypothetical UNSAFE machine silently aliasing a header-free stack slot on `dupArr`
    without an RC counter (Negative Control CE5). -/
def stepTier2UnsafeAlias (st : Tier2State) (ins : Instr) : TStepOutcome :=
  match ins with
  | .dupArr dst src =>
      match st.env src with
      | .stackSlot oid n => .cont { st with env := setTEnv st.env dst (.stackSlot oid n) }
      | _                => stepTier2 st ins
  | _ => stepTier2 st ins

def execTier2UnsafeAlias (st : Tier2State) : List Instr → TStepOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepTier2UnsafeAlias st ins with
      | .cont st'      => execTier2UnsafeAlias st' rest
      | .returned v s' => .returned v s'
      | .trap k        => .trap k

/-! ## Section 5: Simulation Relation, Bisimulation & Zero-Overhead Soundness Theorems -/

/-- Exact cost-accounting relation between reference heap execution and Tier-2 stack execution. -/
structure CostRel (hm tm : CostMetrics) : Prop where
  allocConservation : tm.heapAllocs + tm.stackAllocs = hm.heapAllocs
  headerSavings     : tm.headerWords + 2 * tm.stackAllocs = hm.headerWords
  dupExact          : tm.dupOps = hm.dupOps
  dropSavings       : tm.dropOps + tm.elidedDropOps = hm.dropOps
  payloadExact      : tm.payloadWords = hm.payloadWords

theorem costRel_empty : CostRel {} {} := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/--
  Core bisimulation relation linking a verified abstract state `abs`, a reference
  Perceus heap state `hSt`, and a Tier-2 header-free stack state `tSt`.
-/
structure SimRel (abs : AbsState) (hSt : HeapState) (tSt : Tier2State) : Prop where
  wf : AbsWellFormed abs
  nextIdH : hSt.nextId = abs.nextId
  nextIdT : tSt.nextId = abs.nextId
  freshH : ∀ oid, abs.nextId ≤ oid → hSt.heap oid = none
  freshTHeap : ∀ oid, abs.nextId ≤ oid → tSt.heap oid = none
  freshTStack : ∀ oid, abs.nextId ≤ oid → tSt.stack oid = none
  varRel : ∀ v,
    match abs.vars v with
    | .uninit => hSt.env v = .uninit ∧ tSt.env v = .uninit
    | .scalar =>
        (∃ n, hSt.env v = .intVal n ∧ tSt.env v = .intVal n) ∨
        (hSt.env v = .outOfBounds ∧ tSt.env v = .outOfBounds)
    | .heapArr =>
        ∃ oid, hSt.env v = .heapRef oid ∧ tSt.env v = .heapRef oid ∧
               oid < abs.nextId ∧ tSt.stack oid = none
    | .stackArr oid len =>
        hSt.env v = .heapRef oid ∧
        tSt.env v = .stackSlot oid len ∧
        tSt.heap oid = none ∧
        ∃ elems, elems.length = len ∧
                 hSt.heap oid = some { rc := 1, elems := elems, live := true } ∧
                 tSt.stack oid = some { elems := elems, live := true }
  nonPromHeapEq : ∀ oid, tSt.stack oid = none → hSt.heap oid = tSt.heap oid
  globalsEq : hSt.globals = tSt.globals
  costRel : CostRel hSt.metrics tSt.metrics

theorem simRel_empty : SimRel AbsState.empty HeapState.empty Tier2State.empty := by
  refine ⟨absWellFormed_empty, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, costRel_empty⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _; simp [AbsState.empty, HeapState.empty, Tier2State.empty]
  · intro _ _; rfl

/-- Outcome equivalence between reference heap execution and Tier-2 stack execution. -/
inductive OutcomeRel (abs' : AbsState) : HStepOutcome → TStepOutcome → Prop where
  | cont {hSt' tSt'} (h : SimRel abs' hSt' tSt') :
      OutcomeRel abs' (.cont hSt') (.cont tSt')
  | returned {v hSt' tSt'} (h : SimRel abs' hSt' tSt') :
      OutcomeRel abs' (.returned v hSt') (.returned v tSt')
  | trap {k} : OutcomeRel abs' (.trap k) (.trap k)

private theorem setHEnv_eq (m : Var → HVal) (x : Var) (v : HVal) : setHEnv m x v x = v := by
  simp [setHEnv]

private theorem setHEnv_ne (m : Var → HVal) (x y : Var) (v : HVal) (h : y ≠ x) :
    setHEnv m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setHEnv, hbeq]

private theorem setTEnv_eq (m : Var → TVal) (x : Var) (v : TVal) : setTEnv m x v x = v := by
  simp [setTEnv]

private theorem setTEnv_ne (m : Var → TVal) (x y : Var) (v : TVal) (h : y ≠ x) :
    setTEnv m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setTEnv, hbeq]

private theorem setHeap_eq (m : Nat → Option HeapArrObj) (x : Nat) (v : Option HeapArrObj) :
    setHeap m x v x = v := by
  simp [setHeap]

private theorem setHeap_ne (m : Nat → Option HeapArrObj) (x y : Nat) (v : Option HeapArrObj)
    (h : y ≠ x) : setHeap m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setHeap, hbeq]

private theorem setStack_eq (m : Nat → Option StackArrSlot) (x : Nat) (v : Option StackArrSlot) :
    setStack m x v x = v := by
  simp [setStack]

private theorem setStack_ne (m : Nat → Option StackArrSlot) (x y : Nat) (v : Option StackArrSlot)
    (h : y ≠ x) : setStack m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setStack, hbeq]

/-- Helper: assigning a matching scalar (`intVal` or `outOfBounds`) preserves `SimRel`. -/
private theorem simRel_setScalar {abs : AbsState} {hSt : HeapState} {tSt : Tier2State}
    (hsim : SimRel abs hSt tSt) (dst : Var) (hv : HVal) (tv : TVal)
    (hmatch : (∃ n, hv = .intVal n ∧ tv = .intVal n) ∨ (hv = .outOfBounds ∧ tv = .outOfBounds))
    (hwf' : AbsWellFormed { abs with vars := setAbsVar abs.vars dst .scalar }) :
    SimRel { abs with vars := setAbsVar abs.vars dst .scalar }
           { hSt with env := setHEnv hSt.env dst hv }
           { tSt with env := setTEnv tSt.env dst tv } := by
  refine ⟨hwf', hsim.nextIdH, hsim.nextIdT, hsim.freshH, hsim.freshTHeap, hsim.freshTStack,
          ?_, hsim.nonPromHeapEq, hsim.globalsEq, hsim.costRel⟩
  intro x; dsimp only
  by_cases hxd : x = dst
  · subst hxd
    rw [setAbsVar_eq, setHEnv_eq, setTEnv_eq]
    exact hmatch
  · rw [setAbsVar_ne _ _ _ _ hxd]
    have hrx := hsim.varRel x
    cases hax : abs.vars x <;> rw [hax] at hrx
    · exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hrx.1,
             by rw [setTEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
    · rcases hrx with ⟨n, hh, ht⟩ | ⟨hh, ht⟩
      · exact Or.inl ⟨n, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                         by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
      · exact Or.inr ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                      by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
    · rcases hrx with ⟨oid, hh, ht, hlt, hst⟩
      exact ⟨oid, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                  by rw [setTEnv_ne _ _ _ _ hxd]; exact ht, hlt, hst⟩
    · rcases hrx with ⟨hh, ht, hth, el, hlen, hhh, hts⟩
      exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
             by rw [setTEnv_ne _ _ _ _ hxd]; exact ht, hth, el, hlen, hhh, hts⟩

/-- Helper: allocating a non-promoted heap array in both machines preserves `SimRel`. -/
private theorem simRel_allocHeap {abs : AbsState} {hSt : HeapState} {tSt : Tier2State}
    (hsim : SimRel abs hSt tSt) (dst : Var) (init : List Int)
    (hwf' : AbsWellFormed { vars := setAbsVar abs.vars dst .heapArr, nextId := abs.nextId + 1 }) :
    let oid := hSt.nextId
    let obj : HeapArrObj := { rc := 1, elems := init, live := true }
    let hm' : CostMetrics :=
      { hSt.metrics with
        heapAllocs := hSt.metrics.heapAllocs + 1
        headerWords := hSt.metrics.headerWords + 2
        payloadWords := hSt.metrics.payloadWords + init.length }
    let tm' : CostMetrics :=
      { tSt.metrics with
        heapAllocs := tSt.metrics.heapAllocs + 1
        headerWords := tSt.metrics.headerWords + 2
        payloadWords := tSt.metrics.payloadWords + init.length }
    SimRel { vars := setAbsVar abs.vars dst .heapArr, nextId := abs.nextId + 1 }
           { hSt with env := setHEnv hSt.env dst (.heapRef oid),
                      heap := setHeap hSt.heap oid (some obj),
                      nextId := oid + 1, metrics := hm' }
           { tSt with env := setTEnv tSt.env dst (.heapRef tSt.nextId),
                      heap := setHeap tSt.heap tSt.nextId (some obj),
                      nextId := tSt.nextId + 1, metrics := tm' } := by
  dsimp only
  have hidH := hsim.nextIdH
  have hidT := hsim.nextIdT
  have hidEq : tSt.nextId = hSt.nextId := by omega
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsim.globalsEq, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · intro oid hge; dsimp only at hge ⊢
    have hne : oid ≠ hSt.nextId := by omega
    rw [setHeap_ne _ _ _ _ hne]
    exact hsim.freshH oid (by omega)
  · intro oid hge; dsimp only at hge ⊢
    have hne : oid ≠ tSt.nextId := by omega
    rw [setHeap_ne _ _ _ _ hne]
    exact hsim.freshTHeap oid (by omega)
  · intro oid hge; dsimp only at hge ⊢
    exact hsim.freshTStack oid (by omega)
  · intro x; dsimp only
    by_cases hxd : x = dst
    · subst hxd
      rw [setAbsVar_eq, setHEnv_eq, setTEnv_eq, hidEq]
      refine ⟨hSt.nextId, rfl, rfl, by omega, ?_⟩
      exact hsim.freshTStack hSt.nextId (by omega)
    · rw [setAbsVar_ne _ _ _ _ hxd]
      have hrx := hsim.varRel x
      cases hax : abs.vars x <;> rw [hax] at hrx
      · exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hrx.1,
               by rw [setTEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
      · rcases hrx with ⟨n, hh, ht⟩ | ⟨hh, ht⟩
        · exact Or.inl ⟨n, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                           by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
        · exact Or.inr ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                        by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
      · rcases hrx with ⟨oid, hh, ht, hlt, hst⟩
        exact ⟨oid, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                    by rw [setTEnv_ne _ _ _ _ hxd]; exact ht, Nat.lt_succ_of_lt hlt, hst⟩
      · rename_i oid' len'
        rcases hrx with ⟨hh, ht, hth, el, hlen, hhh, hts⟩
        have hb := (hsim.wf.bounded x oid' len' hax).1
        have hneH : oid' ≠ hSt.nextId := by omega
        have hneT : oid' ≠ tSt.nextId := by omega
        exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
               by rw [setTEnv_ne _ _ _ _ hxd]; exact ht,
               by rw [setHeap_ne _ _ _ _ hneT]; exact hth,
               el, hlen,
               by rw [setHeap_ne _ _ _ _ hneH]; exact hhh,
               hts⟩
  · intro oid hst; dsimp only at hst ⊢
    by_cases heq : oid = hSt.nextId
    · subst heq
      rw [setHeap_eq, hidEq, setHeap_eq]
    · have heqT : oid ≠ tSt.nextId := by omega
      rw [setHeap_ne _ _ _ _ heq, setHeap_ne _ _ _ _ heqT]
      exact hsim.nonPromHeapEq oid hst
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; have h := hsim.costRel.allocConservation; omega
    · dsimp only; have h := hsim.costRel.headerSavings; omega
    · exact hsim.costRel.dupExact
    · exact hsim.costRel.dropSavings
    · dsimp only; have h := hsim.costRel.payloadExact; omega

/--
  Single-step bisimulation theorem: every instruction accepted by `checkTier2Instr`
  executes in lockstep between the reference Perceus heap array machine and the
  Tier-2 header-free stack-promoted fixed-size array machine, preserving exact
  in-bounds reads, exact `#outOfBounds` outcomes, globals, traps, and `CostRel`.
-/
theorem step_bisimulation {abs abs' : AbsState} {hSt : HeapState} {tSt : Tier2State} {ins : Instr}
    (hsim : SimRel abs hSt tSt)
    (hchk : checkTier2Instr abs ins = some abs') :
    OutcomeRel abs' (stepHeap hSt ins) (stepTier2 tSt ins) := by
  have hwf' := checkTier2Instr_preserves_wf hsim.wf hchk
  cases ins with
  | constInt dst v =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · injection hchk with heq; subst heq
        exact .cont (simRel_setScalar hsim dst (.intVal v) (.intVal v) (Or.inl ⟨v, rfl, rfl⟩) hwf')
  | allocArr dst prof init =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · split at hchk
        · cases hchk
        · rename_i hnotStk hlenCheck
          have hlenEq : init.length = prof.shape.payloadWords := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenCheck
            exact hlenCheck
          cases hS : prof.shape with
          | fixedArr n =>
              rw [hS] at hchk hlenEq
              dsimp only [ArrShape.payloadWords] at hlenEq
              dsimp only at hchk
              cases hprom : canPromoteTier2Arr prof with
              | true =>
                  rw [hprom] at hchk
                  simp only [↓reduceIte] at hchk
                  injection hchk with heq; subst heq
                  simp only [stepHeap, stepTier2, hS, hprom, ↓reduceIte]
                  apply OutcomeRel.cont
                  have hidH := hsim.nextIdH
                  have hidT := hsim.nextIdT
                  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsim.globalsEq, ?_⟩
                  · dsimp only; omega
                  · dsimp only; omega
                  · intro oid hge; dsimp only at hge ⊢
                    have hne : oid ≠ hSt.nextId := by omega
                    rw [setHeap_ne _ _ _ _ hne]
                    exact hsim.freshH oid (by omega)
                  · intro oid hge; dsimp only at hge ⊢
                    exact hsim.freshTHeap oid (by omega)
                  · intro oid hge; dsimp only at hge ⊢
                    have hne : oid ≠ tSt.nextId := by omega
                    rw [setStack_ne _ _ _ _ hne]
                    exact hsim.freshTStack oid (by omega)
                  · intro x; dsimp only
                    by_cases hxd : x = dst
                    · subst hxd
                      rw [setAbsVar_eq, setHEnv_eq, setTEnv_eq]
                      refine ⟨by rw [hidH], by rw [hidT],
                              hsim.freshTHeap abs.nextId (Nat.le_refl _),
                              init, hlenEq, ?_, ?_⟩
                      · rw [← hidH, setHeap_eq]
                      · rw [← hidT, setStack_eq]
                    · rw [setAbsVar_ne _ _ _ _ hxd]
                      have hrx := hsim.varRel x
                      cases hax : abs.vars x <;> rw [hax] at hrx
                      · exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hrx.1,
                               by rw [setTEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
                      · rcases hrx with ⟨k, hh, ht⟩ | ⟨hh, ht⟩
                        · exact Or.inl ⟨k, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                                           by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
                        · exact Or.inr ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                                        by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
                      · rcases hrx with ⟨oid, hh, ht, hlt, hst⟩
                        have hneT : oid ≠ tSt.nextId := by omega
                        exact ⟨oid, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                                    by rw [setTEnv_ne _ _ _ _ hxd]; exact ht,
                                    Nat.lt_succ_of_lt hlt,
                                    by rw [setStack_ne _ _ _ _ hneT]; exact hst⟩
                      · rename_i oid' len'
                        rcases hrx with ⟨hh, ht, hth, el, hl, hhh, hts⟩
                        have hb := (hsim.wf.bounded x oid' len' hax).1
                        have hneH : oid' ≠ hSt.nextId := by omega
                        have hneT : oid' ≠ tSt.nextId := by omega
                        exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                               by rw [setTEnv_ne _ _ _ _ hxd]; exact ht,
                               hth, el, hl,
                               by rw [setHeap_ne _ _ _ _ hneH]; exact hhh,
                               by rw [setStack_ne _ _ _ _ hneT]; exact hts⟩
                  · intro oid hst; dsimp only at hst ⊢
                    by_cases heq : oid = tSt.nextId
                    · subst heq; rw [setStack_eq] at hst; cases hst
                    · rw [setStack_ne _ _ _ _ heq] at hst
                      have heqH : oid ≠ hSt.nextId := by omega
                      rw [setHeap_ne _ _ _ _ heqH]
                      exact hsim.nonPromHeapEq oid hst
                  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    · dsimp only; have h := hsim.costRel.allocConservation; omega
                    · dsimp only; have h := hsim.costRel.headerSavings; omega
                    · exact hsim.costRel.dupExact
                    · exact hsim.costRel.dropSavings
                    · dsimp only; have h := hsim.costRel.payloadExact; omega
              | false =>
                  rw [hprom] at hchk
                  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
                  injection hchk with heq; subst heq
                  simp only [stepHeap, stepTier2, hS, hprom, Bool.false_eq_true, ↓reduceIte]
                  exact .cont (simRel_allocHeap hsim dst init hwf')
          | dynArr n =>
              rw [hS] at hchk
              dsimp only at hchk
              injection hchk with heq; subst heq
              simp only [stepHeap, stepTier2, hS]
              exact .cont (simRel_allocHeap hsim dst init hwf')
  | arrGet dst arrVar idxVar =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases ha : abs.vars arrVar <;> cases hi : abs.vars idxVar <;>
          rw [ha, hi] at hchk <;> cases hchk
        · -- heapArr, scalar
          have hra := hsim.varRel arrVar; rw [ha] at hra
          have hri := hsim.varRel idxVar; rw [hi] at hri
          rcases hra with ⟨oid, hha, hta, _, hstNone⟩
          have hheq := hsim.nonPromHeapEq oid hstNone
          rcases hri with ⟨idx, hhi, hti⟩ | ⟨hhi, hti⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hheq]
            cases hobj : tSt.heap oid with
            | none => exact .trap
            | some obj =>
                dsimp only
                cases hlive : (obj.live && decide (obj.rc > 0)) with
                | false => simp; exact .trap
                | true =>
                    simp only [↓reduceIte]
                    cases hrd : heapArrRead obj.elems idx with
                    | val v =>
                        exact .cont (simRel_setScalar hsim dst (.intVal v) (.intVal v)
                          (Or.inl ⟨v, rfl, rfl⟩) hwf')
                    | outOfBounds =>
                        exact .cont (simRel_setScalar hsim dst .outOfBounds .outOfBounds
                          (Or.inr ⟨rfl, rfl⟩) hwf')
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti]
            exact .cont (simRel_setScalar hsim dst .outOfBounds .outOfBounds
              (Or.inr ⟨rfl, rfl⟩) hwf')
        · -- stackArr oid len, scalar
          have hra := hsim.varRel arrVar; rw [ha] at hra
          have hri := hsim.varRel idxVar; rw [hi] at hri
          rcases hra with ⟨hha, hta, _, elems, hlen, hhh, hts⟩
          rcases hri with ⟨idx, hhi, hti⟩ | ⟨hhi, hti⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhh, hts]
            have hreadEq : stackArrRead _ elems idx = heapArrRead elems idx :=
              stackArrRead_eq_heapArrRead hlen idx
            rw [hreadEq]
            cases hrd : heapArrRead elems idx with
            | val v =>
                simp only [Nat.lt_one_iff, decide_true, Bool.and_self, ↓reduceIte]
                exact .cont (simRel_setScalar hsim dst (.intVal v) (.intVal v)
                  (Or.inl ⟨v, rfl, rfl⟩) hwf')
            | outOfBounds =>
                simp only [Nat.lt_one_iff, decide_true, Bool.and_self, ↓reduceIte]
                exact .cont (simRel_setScalar hsim dst .outOfBounds .outOfBounds
                  (Or.inr ⟨rfl, rfl⟩) hwf')
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti]
            exact .cont (simRel_setScalar hsim dst .outOfBounds .outOfBounds
              (Or.inr ⟨rfl, rfl⟩) hwf')
  | arrSet arrVar idxVar valVar =>
      simp only [checkTier2Instr] at hchk
      cases ha : abs.vars arrVar <;> cases hi : abs.vars idxVar <;> cases hv : abs.vars valVar <;>
        rw [ha, hi, hv] at hchk <;> cases hchk
      · -- heapArr, scalar, scalar
        have hra := hsim.varRel arrVar; rw [ha] at hra
        have hri := hsim.varRel idxVar; rw [hi] at hri
        have hrv := hsim.varRel valVar; rw [hv] at hrv
        rcases hra with ⟨oid, hha, hta, _, hstNone⟩
        have hheq := hsim.nonPromHeapEq oid hstNone
        rcases hri with ⟨idx, hhi, hti⟩ | ⟨hhi, hti⟩
        · rcases hrv with ⟨val, hhv, htv⟩ | ⟨hhv, htv⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv, hheq]
            cases hobj : tSt.heap oid with
            | none => exact .trap
            | some obj =>
                dsimp only
                by_cases hdead : (!obj.live || obj.rc == 0) = true
                · simp [hdead]; exact .trap
                · simp only [hdead, Bool.false_eq_true, ↓reduceIte]
                  by_cases hrc : (obj.rc != 1) = true
                  · simp [hrc]; exact .trap
                  · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
                    cases hwr : heapArrWrite obj.elems idx val with
                    | none => exact .returned hsim
                    | some elems' =>
                        apply OutcomeRel.cont
                        refine ⟨hsim.wf, hsim.nextIdH, hsim.nextIdT, ?_, ?_, hsim.freshTStack,
                                ?_, ?_, hsim.globalsEq, hsim.costRel⟩
                        · intro k hge; dsimp only at hge ⊢
                          have hne : k ≠ oid := by
                            intro heq; subst heq
                            have hf := hsim.freshTHeap k hge
                            rw [hobj] at hf; cases hf
                          rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshH k hge
                        · intro k hge; dsimp only at hge ⊢
                          have hne : k ≠ oid := by
                            intro heq; subst heq
                            have hf := hsim.freshTHeap k hge
                            rw [hobj] at hf; cases hf
                          rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshTHeap k hge
                        · intro x; dsimp only
                          have hrx := hsim.varRel x
                          cases hax : abs.vars x <;> rw [hax] at hrx
                          · exact hrx
                          · exact hrx
                          · exact hrx
                          · rename_i oid' len'
                            rcases hrx with ⟨hh, ht, hth, el, hl, hhh, hts⟩
                            have hne : oid' ≠ oid := by
                              intro heq; subst heq; rw [hstNone] at hts; cases hts
                            exact ⟨hh, ht, by rw [setHeap_ne _ _ _ _ hne]; exact hth,
                                   el, hl, by rw [setHeap_ne _ _ _ _ hne]; exact hhh, hts⟩
                        · intro k hst; dsimp only at hst ⊢
                          by_cases hk : k = oid
                          · subst hk; rw [setHeap_eq, setHeap_eq]
                          · rw [setHeap_ne _ _ _ _ hk, setHeap_ne _ _ _ _ hk]
                            exact hsim.nonPromHeapEq k hst
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv]
            exact .returned hsim
        · rcases hrv with ⟨val, hhv, htv⟩ | ⟨hhv, htv⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv]
            exact .returned hsim
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv]
            exact .returned hsim
      · -- stackArr oid len, scalar, scalar
        rename_i oid len
        have hra := hsim.varRel arrVar; rw [ha] at hra
        have hri := hsim.varRel idxVar; rw [hi] at hri
        have hrv := hsim.varRel valVar; rw [hv] at hrv
        rcases hra with ⟨hha, hta, hthNone, elems, hlen, hhh, hts⟩
        rcases hri with ⟨idx, hhi, hti⟩ | ⟨hhi, hti⟩
        · rcases hrv with ⟨val, hhv, htv⟩ | ⟨hhv, htv⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv, hhh, hts]
            have hwrEq : stackArrWrite len elems idx val = heapArrWrite elems idx val :=
              stackArrWrite_eq_heapArrWrite hlen idx val
            rw [hwrEq]
            cases hwr : heapArrWrite elems idx val with
            | none =>
                simp only [Bool.not_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                exact .returned hsim
            | some elems' =>
                simp only [Bool.not_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                have hlen' : elems'.length = len := by
                  rw [← hwrEq] at hwr
                  exact stackArrWrite_length hlen hwr
                apply OutcomeRel.cont
                refine ⟨hsim.wf, hsim.nextIdH, hsim.nextIdT, ?_, hsim.freshTHeap, ?_,
                        ?_, ?_, hsim.globalsEq, hsim.costRel⟩
                · intro k hge; dsimp only at hge ⊢
                  have hlt := (hsim.wf.bounded arrVar oid len ha).1
                  have hne : k ≠ oid := by omega
                  rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshH k hge
                · intro k hge; dsimp only at hge ⊢
                  have hlt := (hsim.wf.bounded arrVar oid len ha).1
                  have hne : k ≠ oid := by omega
                  rw [setStack_ne _ _ _ _ hne]; exact hsim.freshTStack k hge
                · intro x; dsimp only
                  have hrx := hsim.varRel x
                  cases hax : abs.vars x <;> rw [hax] at hrx
                  · exact hrx
                  · exact hrx
                  · rcases hrx with ⟨k, hh, ht, hlt, hst⟩
                    have hne : k ≠ oid := by
                      intro heq; subst heq; rw [hts] at hst; cases hst
                    exact ⟨k, hh, ht, hlt, by rw [setStack_ne _ _ _ _ hne]; exact hst⟩
                  · rename_i oid' len'
                    rcases hrx with ⟨hh, ht, hth, el, hl, hhhx, htsx⟩
                    by_cases hoid : oid' = oid
                    · subst hoid
                      have hxe : x = arrVar := hsim.wf.uniqueOwner x arrVar oid' len' len hax ha
                      subst hxe
                      rw [ha] at hax; injection hax with _ hll; subst hll
                      exact ⟨hh, ht, hth, elems', hlen', setHeap_eq _ _ _, setStack_eq _ _ _⟩
                    · exact ⟨hh, ht, hth, el, hl,
                             by rw [setHeap_ne _ _ _ _ hoid]; exact hhhx,
                             by rw [setStack_ne _ _ _ _ hoid]; exact htsx⟩
                · intro k hst; dsimp only at hst ⊢
                  by_cases hk : k = oid
                  · subst hk; rw [setStack_eq] at hst; cases hst
                  · rw [setStack_ne _ _ _ _ hk] at hst
                    rw [setHeap_ne _ _ _ _ hk]
                    exact hsim.nonPromHeapEq k hst
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv]
            exact .returned hsim
        · rcases hrv with ⟨val, hhv, htv⟩ | ⟨hhv, htv⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv]
            exact .returned hsim
          · simp only [stepHeap, stepTier2, hha, hta, hhi, hti, hhv, htv]
            exact .returned hsim
  | arrLen dst arrVar =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases ha : abs.vars arrVar <;> rw [ha] at hchk <;> cases hchk
        · -- heapArr
          have hra := hsim.varRel arrVar; rw [ha] at hra
          rcases hra with ⟨oid, hha, hta, _, hstNone⟩
          have hheq := hsim.nonPromHeapEq oid hstNone
          simp only [stepHeap, stepTier2, hha, hta, hheq]
          cases hobj : tSt.heap oid with
          | none => exact .trap
          | some obj =>
              dsimp only
              cases hlive : (obj.live && decide (obj.rc > 0)) with
              | false => simp; exact .trap
              | true =>
                  simp only [↓reduceIte]
                  exact .cont (simRel_setScalar hsim dst
                    (.intVal (obj.elems.length : Int))
                    (.intVal (obj.elems.length : Int))
                    (Or.inl ⟨(obj.elems.length : Int), rfl, rfl⟩) hwf')
        · -- stackArr oid len
          rename_i oid len
          have hra := hsim.varRel arrVar; rw [ha] at hra
          rcases hra with ⟨hha, hta, _, elems, hlen, hhh, hts⟩
          simp only [stepHeap, stepTier2, hha, hta, hhh, hts, hlen,
                     Nat.lt_one_iff, decide_true, Bool.and_self, ↓reduceIte]
          exact .cont (simRel_setScalar hsim dst (.intVal (len : Int)) (.intVal (len : Int))
            (Or.inl ⟨(len : Int), rfl, rfl⟩) hwf')
  | dupArr dst src =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
        have hrs := hsim.varRel src; rw [hs] at hrs
        rcases hrs with ⟨oid, hhs, hts, hlt, hstNone⟩
        have hheq := hsim.nonPromHeapEq oid hstNone
        simp only [stepHeap, stepTier2, hhs, hts, hheq]
        cases hobj : tSt.heap oid with
        | none => exact .trap
        | some obj =>
            dsimp only
            cases hlive : (obj.live && decide (obj.rc > 0)) with
            | false => simp; exact .trap
            | true =>
                simp only [↓reduceIte]
                apply OutcomeRel.cont
                refine ⟨hwf', hsim.nextIdH, hsim.nextIdT, ?_, ?_, hsim.freshTStack,
                        ?_, ?_, hsim.globalsEq, ?_⟩
                · intro k hge; dsimp only at hge ⊢
                  have hne : k ≠ oid := by omega
                  rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshH k hge
                · intro k hge; dsimp only at hge ⊢
                  have hne : k ≠ oid := by omega
                  rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshTHeap k hge
                · intro x; dsimp only
                  by_cases hxd : x = dst
                  · subst hxd
                    rw [setAbsVar_eq, setHEnv_eq, setTEnv_eq]
                    exact ⟨oid, rfl, rfl, hlt, hstNone⟩
                  · rw [setAbsVar_ne _ _ _ _ hxd]
                    have hrx := hsim.varRel x
                    cases hax : abs.vars x <;> rw [hax] at hrx
                    · exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hrx.1,
                             by rw [setTEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
                    · rcases hrx with ⟨n, hh, ht⟩ | ⟨hh, ht⟩
                      · exact Or.inl ⟨n, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                                         by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
                      · exact Or.inr ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                                      by rw [setTEnv_ne _ _ _ _ hxd]; exact ht⟩
                    · rcases hrx with ⟨k, hh, ht, hklt, hkst⟩
                      exact ⟨k, by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                                by rw [setTEnv_ne _ _ _ _ hxd]; exact ht, hklt, hkst⟩
                    · rename_i oid' len'
                      rcases hrx with ⟨hh, ht, hth, el, hl, hhhx, htsx⟩
                      have hne : oid' ≠ oid := by
                        intro heq; subst heq; rw [hstNone] at htsx; cases htsx
                      exact ⟨by rw [setHEnv_ne _ _ _ _ hxd]; exact hh,
                             by rw [setTEnv_ne _ _ _ _ hxd]; exact ht,
                             by rw [setHeap_ne _ _ _ _ hne]; exact hth,
                             el, hl,
                             by rw [setHeap_ne _ _ _ _ hne]; exact hhhx, htsx⟩
                · intro k hst; dsimp only at hst ⊢
                  by_cases hk : k = oid
                  · subst hk; rw [setHeap_eq, setHeap_eq]
                  · rw [setHeap_ne _ _ _ _ hk, setHeap_ne _ _ _ _ hk]
                    exact hsim.nonPromHeapEq k hst
                · refine ⟨hsim.costRel.allocConservation, hsim.costRel.headerSavings,
                          ?_, hsim.costRel.dropSavings, hsim.costRel.payloadExact⟩
                  dsimp only; have h := hsim.costRel.dupExact; omega
  | dropArr src =>
      simp only [checkTier2Instr] at hchk
      cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
      · -- heapArr
        have hrs := hsim.varRel src; rw [hs] at hrs
        rcases hrs with ⟨oid, hhs, hts, hlt, hstNone⟩
        have hheq := hsim.nonPromHeapEq oid hstNone
        simp only [stepHeap, stepTier2, hhs, hts, hheq]
        cases hobj : tSt.heap oid with
        | none => exact .trap
        | some obj =>
            dsimp only
            cases hlive : (obj.live && decide (obj.rc > 0)) with
            | false => simp; exact .trap
            | true =>
                simp only [↓reduceIte]
                apply OutcomeRel.cont
                refine ⟨hwf', hsim.nextIdH, hsim.nextIdT, ?_, ?_, hsim.freshTStack,
                        ?_, ?_, hsim.globalsEq, ?_⟩
                · intro k hge; dsimp only at hge ⊢
                  have hne : k ≠ oid := by omega
                  rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshH k hge
                · intro k hge; dsimp only at hge ⊢
                  have hne : k ≠ oid := by omega
                  rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshTHeap k hge
                · intro x; dsimp only
                  by_cases hxs : x = src
                  · subst hxs; rw [setAbsVar_eq, setHEnv_eq, setTEnv_eq]; exact ⟨rfl, rfl⟩
                  · rw [setAbsVar_ne _ _ _ _ hxs]
                    have hrx := hsim.varRel x
                    cases hax : abs.vars x <;> rw [hax] at hrx
                    · exact ⟨by rw [setHEnv_ne _ _ _ _ hxs]; exact hrx.1,
                             by rw [setTEnv_ne _ _ _ _ hxs]; exact hrx.2⟩
                    · rcases hrx with ⟨n, hh, ht⟩ | ⟨hh, ht⟩
                      · exact Or.inl ⟨n, by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                                         by rw [setTEnv_ne _ _ _ _ hxs]; exact ht⟩
                      · exact Or.inr ⟨by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                                      by rw [setTEnv_ne _ _ _ _ hxs]; exact ht⟩
                    · rcases hrx with ⟨k, hh, ht, hklt, hkst⟩
                      exact ⟨k, by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                                by rw [setTEnv_ne _ _ _ _ hxs]; exact ht, hklt, hkst⟩
                    · rename_i oid' len'
                      rcases hrx with ⟨hh, ht, hth, el, hl, hhhx, htsx⟩
                      have hne : oid' ≠ oid := by
                        intro heq; subst heq; rw [hstNone] at htsx; cases htsx
                      exact ⟨by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                             by rw [setTEnv_ne _ _ _ _ hxs]; exact ht,
                             by rw [setHeap_ne _ _ _ _ hne]; exact hth,
                             el, hl,
                             by rw [setHeap_ne _ _ _ _ hne]; exact hhhx, htsx⟩
                · intro k hst; dsimp only at hst ⊢
                  by_cases hk : k = oid
                  · subst hk; rw [setHeap_eq, setHeap_eq]
                  · rw [setHeap_ne _ _ _ _ hk, setHeap_ne _ _ _ _ hk]
                    exact hsim.nonPromHeapEq k hst
                · refine ⟨hsim.costRel.allocConservation, hsim.costRel.headerSavings,
                          hsim.costRel.dupExact, ?_, hsim.costRel.payloadExact⟩
                  dsimp only; have h := hsim.costRel.dropSavings; omega
      · -- stackArr oid len: zero runtime RC drop op!
        rename_i oid len
        have hrs := hsim.varRel src; rw [hs] at hrs
        rcases hrs with ⟨hhs, hts, _, elems, hlen, hhh, hst⟩
        have hlt := (hsim.wf.bounded src oid len hs).1
        simp only [stepHeap, stepTier2, hhs, hts, hhh, hst,
                   Nat.lt_one_iff, decide_true, Bool.and_self, ↓reduceIte]
        apply OutcomeRel.cont
        refine ⟨hwf', hsim.nextIdH, hsim.nextIdT, ?_, hsim.freshTHeap, ?_,
                ?_, ?_, hsim.globalsEq, ?_⟩
        · intro k hge; dsimp only at hge ⊢
          have hne : k ≠ oid := by omega
          rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshH k hge
        · intro k hge; dsimp only at hge ⊢
          have hne : k ≠ oid := by omega
          rw [setStack_ne _ _ _ _ hne]; exact hsim.freshTStack k hge
        · intro x; dsimp only
          by_cases hxs : x = src
          · subst hxs; rw [setAbsVar_eq, setHEnv_eq, setTEnv_eq]; exact ⟨rfl, rfl⟩
          · rw [setAbsVar_ne _ _ _ _ hxs]
            have hrx := hsim.varRel x
            cases hax : abs.vars x <;> rw [hax] at hrx
            · exact ⟨by rw [setHEnv_ne _ _ _ _ hxs]; exact hrx.1,
                     by rw [setTEnv_ne _ _ _ _ hxs]; exact hrx.2⟩
            · rcases hrx with ⟨n, hh, ht⟩ | ⟨hh, ht⟩
              · exact Or.inl ⟨n, by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                                 by rw [setTEnv_ne _ _ _ _ hxs]; exact ht⟩
              · exact Or.inr ⟨by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                              by rw [setTEnv_ne _ _ _ _ hxs]; exact ht⟩
            · rcases hrx with ⟨k, hh, ht, hklt, hkst⟩
              have hne : k ≠ oid := by
                intro heq; subst heq; rw [hst] at hkst; cases hkst
              exact ⟨k, by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                        by rw [setTEnv_ne _ _ _ _ hxs]; exact ht, hklt,
                        by rw [setStack_ne _ _ _ _ hne]; exact hkst⟩
            · rename_i oid' len'
              rcases hrx with ⟨hh, ht, hth, el, hl, hhhx, htsx⟩
              have hne : oid' ≠ oid := by
                intro heq; subst heq
                exact hxs (hsim.wf.uniqueOwner x src oid' len' len hax hs)
              exact ⟨by rw [setHEnv_ne _ _ _ _ hxs]; exact hh,
                     by rw [setTEnv_ne _ _ _ _ hxs]; exact ht,
                     hth, el, hl,
                     by rw [setHeap_ne _ _ _ _ hne]; exact hhhx,
                     by rw [setStack_ne _ _ _ _ hne]; exact htsx⟩
        · intro k hstk; dsimp only at hstk ⊢
          by_cases hk : k = oid
          · subst hk; rw [setStack_eq] at hstk; cases hstk
          · rw [setStack_ne _ _ _ _ hk] at hstk
            rw [setHeap_ne _ _ _ _ hk]
            exact hsim.nonPromHeapEq k hstk
        · refine ⟨hsim.costRel.allocConservation, hsim.costRel.headerSavings,
                  hsim.costRel.dupExact, ?_, hsim.costRel.payloadExact⟩
          dsimp only; have h := hsim.costRel.dropSavings; omega
  | storeGlobal src =>
      simp only [checkTier2Instr] at hchk
      cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
      have hrs := hsim.varRel src; rw [hs] at hrs
      rcases hrs with ⟨oid, hhs, hts, _, hstNone⟩
      have hheq := hsim.nonPromHeapEq oid hstNone
      simp only [stepHeap, stepTier2, hhs, hts, hheq]
      cases hobj : tSt.heap oid with
      | none => exact .trap
      | some obj =>
          dsimp only
          cases hlive : (obj.live && decide (obj.rc > 0)) with
          | false => simp; exact .trap
          | true =>
              simp only [↓reduceIte]
              apply OutcomeRel.cont
              refine ⟨hsim.wf, hsim.nextIdH, hsim.nextIdT, hsim.freshH,
                      hsim.freshTHeap, hsim.freshTStack, hsim.varRel,
                      hsim.nonPromHeapEq, ?_, hsim.costRel⟩
              simp [hsim.globalsEq]
  | addInt dst a b =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases ha : abs.vars a <;> cases hb : abs.vars b <;>
          rw [ha, hb] at hchk <;> cases hchk
        have hra := hsim.varRel a; rw [ha] at hra
        have hrb := hsim.varRel b; rw [hb] at hrb
        rcases hra with ⟨va, hha, hta⟩ | ⟨hha, hta⟩
        · rcases hrb with ⟨vb, hhb, htb⟩ | ⟨hhb, htb⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhb, htb]
            exact .cont (simRel_setScalar hsim dst (.intVal (va + vb)) (.intVal (va + vb))
              (Or.inl ⟨va + vb, rfl, rfl⟩) hwf')
          · simp only [stepHeap, stepTier2, hha, hta, hhb, htb]
            exact .cont (simRel_setScalar hsim dst .outOfBounds .outOfBounds
              (Or.inr ⟨rfl, rfl⟩) hwf')
        · rcases hrb with ⟨vb, hhb, htb⟩ | ⟨hhb, htb⟩
          · simp only [stepHeap, stepTier2, hha, hta, hhb, htb]
            exact .cont (simRel_setScalar hsim dst .outOfBounds .outOfBounds
              (Or.inr ⟨rfl, rfl⟩) hwf')
          · simp only [stepHeap, stepTier2, hha, hta, hhb, htb]
            exact .cont (simRel_setScalar hsim dst .outOfBounds .outOfBounds
              (Or.inr ⟨rfl, rfl⟩) hwf')
  | retVar src =>
      simp only [checkTier2Instr] at hchk
      cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
      · -- scalar
        have hrs := hsim.varRel src; rw [hs] at hrs
        rcases hrs with ⟨v, hhs, hts⟩ | ⟨hhs, hts⟩
        · simp only [stepHeap, stepTier2, hhs, hts]; exact .returned hsim
        · simp only [stepHeap, stepTier2, hhs, hts]; exact .returned hsim
      · -- heapArr
        have hrs := hsim.varRel src; rw [hs] at hrs
        rcases hrs with ⟨oid, hhs, hts, _, _⟩
        simp only [stepHeap, stepTier2, hhs, hts]; exact .returned hsim

/-- Multi-step lockstep bisimulation across arbitrary verified programs. -/
theorem exec_bisimulation {abs abs' : AbsState} {hSt : HeapState} {tSt : Tier2State}
    {prog : List Instr}
    (hsim : SimRel abs hSt tSt)
    (hchk : checkTier2Prog abs prog = some abs') :
    ∃ absMid, OutcomeRel absMid (execHeap hSt prog) (execTier2 tSt prog) := by
  induction prog generalizing abs hSt tSt with
  | nil =>
      simp [checkTier2Prog] at hchk; subst hchk
      exact ⟨abs, .cont hsim⟩
  | cons ins rest ih =>
      simp only [checkTier2Prog] at hchk
      cases h1 : checkTier2Instr abs ins with
      | none => rw [h1] at hchk; cases hchk
      | some abs1 =>
          rw [h1] at hchk
          have hstep := step_bisimulation hsim h1
          generalize hh : stepHeap hSt ins = ho at hstep
          generalize ht : stepTier2 tSt ins = to at hstep
          simp only [execHeap, execTier2, hh, ht]
          cases hstep with
          | cont hsim1 => exact ih hsim1 hchk
          | returned hsim1 => exact ⟨abs1, .returned hsim1⟩
          | trap => exact ⟨abs1, .trap⟩

/-- Predicate: every `allocArr` in `prog` satisfies `canPromoteTier2Arr`. -/
def allAllocsTier2Promoted : List Instr → Bool
  | [] => true
  | .allocArr _ prof _ :: rest => canPromoteTier2Arr prof && allAllocsTier2Promoted rest
  | _ :: rest => allAllocsTier2Promoted rest

/-- Invariant: no variable in `abs` holds a `.heapArr`. -/
def NoHeapArrs (abs : AbsState) : Prop :=
  ∀ v, abs.vars v ≠ .heapArr

theorem noHeapArrs_empty : NoHeapArrs AbsState.empty := by
  intro _ h; simp [AbsState.empty] at h

theorem zeroHeapAndRc_empty : ZeroHeapAndRc {} := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Per-instruction promotion hypothesis. -/
def instrPromoted : Instr → Prop
  | .allocArr _ prof _ => canPromoteTier2Arr prof = true
  | _ => True

/-- Single-step zero-heap and zero-`dup`/`drop` preservation for purely Tier-2 promoted code. -/
theorem stepTier2_pure_zero_heap_zero_rc
    {abs abs' : AbsState} {hSt : HeapState} {tSt : Tier2State} {ins : Instr}
    (hsim : SimRel abs hSt tSt)
    (hnh : NoHeapArrs abs)
    (hz : ZeroHeapAndRc tSt.metrics)
    (hprom : instrPromoted ins)
    (hchk : checkTier2Instr abs ins = some abs') :
    NoHeapArrs abs' ∧
    (match stepTier2 tSt ins with
     | .cont tSt'       => ZeroHeapAndRc tSt'.metrics
     | .returned _ tSt' => ZeroHeapAndRc tSt'.metrics
     | .trap _          => True) := by
  cases ins with
  | constInt dst v =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · injection hchk with heq; subst heq
        refine ⟨?_, hz⟩
        intro x; dsimp only
        by_cases hxd : x = dst
        · subst hxd; rw [setAbsVar_eq]; intro h; cases h
        · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnh x
  | allocArr dst prof init =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · split at hchk
        · cases hchk
        · dsimp only [instrPromoted] at hprom
          have hiff := (canPromoteTier2Arr_iff prof).mp hprom
          rcases hiff with ⟨n, hS, _, _, _, _⟩
          rw [hS] at hchk
          dsimp only at hchk
          rw [hprom] at hchk
          simp only [↓reduceIte] at hchk
          injection hchk with heq; subst heq
          refine ⟨?_, ?_⟩
          · intro x; dsimp only
            by_cases hxd : x = dst
            · subst hxd; rw [setAbsVar_eq]; intro h; cases h
            · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnh x
          · simp only [stepTier2, hS, hprom, ↓reduceIte]
            exact hz
  | arrGet dst arrVar idxVar =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases ha : abs.vars arrVar <;> cases hi : abs.vars idxVar <;>
          rw [ha, hi] at hchk <;> cases hchk
        · exact absurd ha (hnh arrVar)
        · refine ⟨?_, ?_⟩
          · intro x; dsimp only
            by_cases hxd : x = dst
            · subst hxd; rw [setAbsVar_eq]; intro h; cases h
            · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnh x
          · have hra := hsim.varRel arrVar; rw [ha] at hra
            have hri := hsim.varRel idxVar; rw [hi] at hri
            rcases hra with ⟨_, hta, _, elems, _, _, hts⟩
            rcases hri with ⟨idx, _, hti⟩ | ⟨_, hti⟩
            · simp only [stepTier2, hta, hti, hts, ↓reduceIte]
              cases stackArrRead _ elems idx <;> exact hz
            · simp only [stepTier2, hta, hti]; exact hz
  | arrSet arrVar idxVar valVar =>
      simp only [checkTier2Instr] at hchk
      cases ha : abs.vars arrVar <;> cases hi : abs.vars idxVar <;> cases hv : abs.vars valVar <;>
        rw [ha, hi, hv] at hchk <;> cases hchk
      · exact absurd ha (hnh arrVar)
      · refine ⟨hnh, ?_⟩
        have hra := hsim.varRel arrVar; rw [ha] at hra
        have hri := hsim.varRel idxVar; rw [hi] at hri
        have hrv := hsim.varRel valVar; rw [hv] at hrv
        rcases hra with ⟨_, hta, _, elems, _, _, hts⟩
        rcases hri with ⟨idx, _, hti⟩ | ⟨_, hti⟩
        · rcases hrv with ⟨val, _, htv⟩ | ⟨_, htv⟩
          · simp only [stepTier2, hta, hti, htv, hts, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases stackArrWrite _ elems idx val <;> exact hz
          · simp only [stepTier2, hta, hti, htv]; exact hz
        · rcases hrv with ⟨val, _, htv⟩ | ⟨_, htv⟩
          · simp only [stepTier2, hta, hti, htv]; exact hz
          · simp only [stepTier2, hta, hti, htv]; exact hz
  | arrLen dst arrVar =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases ha : abs.vars arrVar <;> rw [ha] at hchk <;> cases hchk
        · exact absurd ha (hnh arrVar)
        · refine ⟨?_, ?_⟩
          · intro x; dsimp only
            by_cases hxd : x = dst
            · subst hxd; rw [setAbsVar_eq]; intro h; cases h
            · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnh x
          · have hra := hsim.varRel arrVar; rw [ha] at hra
            rcases hra with ⟨_, hta, _, _, _, _, hts⟩
            simp only [stepTier2, hta, hts, ↓reduceIte]; exact hz
  | dupArr dst src =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
        exact absurd hs (hnh src)
  | dropArr src =>
      simp only [checkTier2Instr] at hchk
      cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
      · exact absurd hs (hnh src)
      · refine ⟨?_, ?_⟩
        · intro x; dsimp only
          by_cases hxs : x = src
          · subst hxs; rw [setAbsVar_eq]; intro h; cases h
          · rw [setAbsVar_ne _ _ _ _ hxs]; exact hnh x
        · have hrs := hsim.varRel src; rw [hs] at hrs
          rcases hrs with ⟨_, hts, _, _, _, _, hstk⟩
          simp only [stepTier2, hts, hstk, ↓reduceIte]
          exact hz
  | storeGlobal src =>
      simp only [checkTier2Instr] at hchk
      cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
      exact absurd hs (hnh src)
  | addInt dst a b =>
      simp only [checkTier2Instr] at hchk
      split at hchk
      · cases hchk
      · cases ha : abs.vars a <;> cases hb : abs.vars b <;>
          rw [ha, hb] at hchk <;> cases hchk
        refine ⟨?_, ?_⟩
        · intro x; dsimp only
          by_cases hxd : x = dst
          · subst hxd; rw [setAbsVar_eq]; intro h; cases h
          · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnh x
        · have hra := hsim.varRel a; rw [ha] at hra
          have hrb := hsim.varRel b; rw [hb] at hrb
          rcases hra with ⟨_, _, hta⟩ | ⟨_, hta⟩
          · rcases hrb with ⟨_, _, htb⟩ | ⟨_, htb⟩
            · simp only [stepTier2, hta, htb]; exact hz
            · simp only [stepTier2, hta, htb]; exact hz
          · rcases hrb with ⟨_, _, htb⟩ | ⟨_, htb⟩
            · simp only [stepTier2, hta, htb]; exact hz
            · simp only [stepTier2, hta, htb]; exact hz
  | retVar src =>
      simp only [checkTier2Instr] at hchk
      cases hs : abs.vars src <;> rw [hs] at hchk <;> cases hchk
      · refine ⟨hnh, ?_⟩
        have hrs := hsim.varRel src; rw [hs] at hrs
        rcases hrs with ⟨_, _, hts⟩ | ⟨_, hts⟩
        · simp only [stepTier2, hts]; exact hz
        · simp only [stepTier2, hts]; exact hz
      · exact absurd hs (hnh src)

/-- Multi-step zero-heap and zero-`dup`/`drop` theorem for purely Tier-2 promoted programs. -/
theorem execTier2_pure_zero_heap_zero_rc
    {abs abs' : AbsState} {hSt : HeapState} {tSt : Tier2State} {prog : List Instr}
    (hsim : SimRel abs hSt tSt)
    (hnh : NoHeapArrs abs)
    (hz : ZeroHeapAndRc tSt.metrics)
    (hprom : allAllocsTier2Promoted prog = true)
    (hchk : checkTier2Prog abs prog = some abs') :
    match execTier2 tSt prog with
    | .cont tSt'       => ZeroHeapAndRc tSt'.metrics
    | .returned _ tSt' => ZeroHeapAndRc tSt'.metrics
    | .trap _          => True := by
  induction prog generalizing abs hSt tSt with
  | nil => exact hz
  | cons ins rest ih =>
      simp only [checkTier2Prog] at hchk
      cases h1 : checkTier2Instr abs ins with
      | none => rw [h1] at hchk; cases hchk
      | some abs1 =>
          rw [h1] at hchk
          have hpromPair : instrPromoted ins ∧ allAllocsTier2Promoted rest = true := by
            cases ins with
            | allocArr _ prof _ =>
                simp only [allAllocsTier2Promoted, Bool.and_eq_true] at hprom
                exact ⟨hprom.1, hprom.2⟩
            | _ =>
                simp only [allAllocsTier2Promoted] at hprom
                exact ⟨trivial, hprom⟩
          have hstep := step_bisimulation hsim h1
          have hz1 := stepTier2_pure_zero_heap_zero_rc hsim hnh hz hpromPair.1 h1
          have hz1m := hz1.2
          generalize hh : stepHeap hSt ins = ho at hstep
          generalize ht : stepTier2 tSt ins = to at hstep hz1m
          simp only [execTier2, ht]
          cases hstep with
          | cont hsim1 =>
              exact ih hsim1 hz1.1 hz1m hpromPair.2 hchk
          | returned _ => exact hz1m
          | trap => exact trivial

/--
  MASTER SOUNDNESS THEOREM — Tier-2 Frame-Local Header-Free Fixed-Size Array Stack Promotion:
  For any program `prog` accepted by `checkTier2Prog AbsState.empty prog` whose array
  allocations satisfy `canPromoteTier2Arr` (`1 <= N <= 64`, `linearLocal`, `frameLocal`):
    1. Exact operational bisimulation with the reference Perceus heap-allocated array machine
       (identical in-bounds reads, identical `#outOfBounds` outcomes on `i < 0 || i >= N`,
       identical lengths, identical globals, and identical traps),
    2. ZERO heap allocations (`heapAllocs = 0`),
    3. ZERO header words (`headerWords = 0`),
    4. ZERO `dup` ops (`dupOps = 0`) and ZERO `drop` ops (`dropOps = 0`).
-/
theorem master_tier2_stack_local_fixed_arr_bounds_sound {prog : List Instr} {abs' : AbsState}
    (hprom : allAllocsTier2Promoted prog = true)
    (hchk : checkTier2Prog AbsState.empty prog = some abs') :
    (∃ absMid, OutcomeRel absMid (execHeap HeapState.empty prog)
                                 (execTier2 Tier2State.empty prog)) ∧
    (match execTier2 Tier2State.empty prog with
     | .cont tSt'       => ZeroHeapAndRc tSt'.metrics
     | .returned _ tSt' => ZeroHeapAndRc tSt'.metrics
     | .trap _          => True) := by
  exact ⟨exec_bisimulation simRel_empty hchk,
         execTier2_pure_zero_heap_zero_rc simRel_empty noHeapArrs_empty
           zeroHeapAndRc_empty hprom hchk⟩

/-! ## Section 6: Positive Witnesses & Constructive Negative-Control Counterexamples (`decide`) -/

private def tier2FixedProf (n : Nat) : ArrAllocProfile :=
  { shape := .fixedArr n, ownership := .linearLocal, escape := .frameLocal }

private def escapingFixedProf (n : Nat) : ArrAllocProfile :=
  { shape := .fixedArr n, ownership := .sharedRC, escape := .escapesGlobal }

private def hReturnVal : HStepOutcome → Option ObsVal
  | .returned v _ => some v | _ => none

private def tReturnVal : TStepOutcome → Option ObsVal
  | .returned v _ => some v | _ => none

private def tTrapOf : TStepOutcome → Option TrapKind
  | .trap k => some k | _ => none

private def hMetricsOf : HStepOutcome → Option CostMetrics
  | .cont st       => some st.metrics
  | .returned _ st => some st.metrics
  | .trap _        => none

private def tMetricsOf : TStepOutcome → Option CostMetrics
  | .cont st       => some st.metrics
  | .returned _ st => some st.metrics
  | .trap _        => none

/-- Witness 1: Tier-2 promoted fixed-size array (`N = 4`) with in-bounds write, in-bounds reads,
    and `arrLen`: exact equivalence (`154`), zero heap allocs, zero headers, zero `dup`/`drop`. -/
theorem witness1_tier2_inBounds_read_write_zero_overhead :
    let prog : List Instr :=
      [ .allocArr 0 (tier2FixedProf 4) [10, 20, 30, 40]
      , .constInt 1 2
      , .constInt 2 100
      , .arrSet 0 1 2
      , .constInt 3 0
      , .arrGet 4 0 3
      , .arrGet 5 0 1
      , .arrLen 6 0
      , .addInt 7 4 5
      , .addInt 8 7 6
      , .constInt 9 3
      , .arrGet 10 0 9
      , .addInt 11 8 10
      , .dropArr 0
      , .retVar 11 ]
    (checkTier2Prog AbsState.empty prog).isSome = true ∧
    allAllocsTier2Promoted prog = true ∧
    hReturnVal (execHeap HeapState.empty prog) = some (.intVal 154) ∧
    tReturnVal (execTier2 Tier2State.empty prog) = some (.intVal 154) ∧
    hMetricsOf (execHeap HeapState.empty prog) =
      some { heapAllocs := 1, stackAllocs := 0, headerWords := 2, payloadWords := 4,
             dupOps := 0, dropOps := 1, elidedDropOps := 0 } ∧
    tMetricsOf (execTier2 Tier2State.empty prog) =
      some { heapAllocs := 0, stackAllocs := 1, headerWords := 0, payloadWords := 4,
             dupOps := 0, dropOps := 0, elidedDropOps := 1 } := by decide

/-- Witness 2: Boundary lengths `N = 1` and `N = 64` both pass `canPromoteTier2Arr`
    and preserve exact reads with zero heap allocations and zero `dup`/`drop`. -/
theorem witness2_tier2_boundary_lengths_1_and_64 :
    canPromoteTier2Arr (tier2FixedProf 1) = true ∧
    canPromoteTier2Arr (tier2FixedProf 64) = true ∧
    let prog : List Instr :=
      [ .allocArr 0 (tier2FixedProf 1) [77]
      , .constInt 1 0
      , .arrGet 2 0 1
      , .dropArr 0
      , .retVar 2 ]
    (checkTier2Prog AbsState.empty prog).isSome = true ∧
    allAllocsTier2Promoted prog = true ∧
    hReturnVal (execHeap HeapState.empty prog) = some (.intVal 77) ∧
    tReturnVal (execTier2 Tier2State.empty prog) = some (.intVal 77) ∧
    tMetricsOf (execTier2 Tier2State.empty prog) =
      some { heapAllocs := 0, stackAllocs := 1, headerWords := 0, payloadWords := 1,
             dupOps := 0, dropOps := 0, elidedDropOps := 1 } := by decide

/-- Witness 3: Negative index `i = -1` preserves `#outOfBounds` identically on both machines,
    with zero heap allocations and zero `dup`/`drop`. -/
theorem witness3_neg_index_preserves_outOfBounds :
    let prog : List Instr :=
      [ .allocArr 0 (tier2FixedProf 4) [10, 20, 30, 40]
      , .constInt 1 (-1)
      , .arrGet 2 0 1
      , .dropArr 0
      , .retVar 2 ]
    (checkTier2Prog AbsState.empty prog).isSome = true ∧
    allAllocsTier2Promoted prog = true ∧
    hReturnVal (execHeap HeapState.empty prog) = some .outOfBounds ∧
    tReturnVal (execTier2 Tier2State.empty prog) = some .outOfBounds ∧
    tMetricsOf (execTier2 Tier2State.empty prog) =
      some { heapAllocs := 0, stackAllocs := 1, headerWords := 0, payloadWords := 4,
             dupOps := 0, dropOps := 0, elidedDropOps := 1 } := by decide

/-- Witness 4: Upper-bound index `i = 4` (`i >= N`) preserves `#outOfBounds` identically
    on both machines, with zero heap allocations and zero `dup`/`drop`. -/
theorem witness4_ge_len_preserves_outOfBounds :
    let prog : List Instr :=
      [ .allocArr 0 (tier2FixedProf 4) [10, 20, 30, 40]
      , .constInt 1 4
      , .arrGet 2 0 1
      , .dropArr 0
      , .retVar 2 ]
    (checkTier2Prog AbsState.empty prog).isSome = true ∧
    allAllocsTier2Promoted prog = true ∧
    hReturnVal (execHeap HeapState.empty prog) = some .outOfBounds ∧
    tReturnVal (execTier2 Tier2State.empty prog) = some .outOfBounds ∧
    tMetricsOf (execTier2 Tier2State.empty prog) =
      some { heapAllocs := 0, stackAllocs := 1, headerWords := 0, payloadWords := 4,
             dupOps := 0, dropOps := 0, elidedDropOps := 1 } := by decide

/-- Witness 5: Mixed program with BOTH an escaping shared heap array and a Tier-2 promoted
    stack-local array: selective promotion gives identical return value `42` while eliminating
    heap alloc, header words, and drop op for the promoted array. -/
theorem witness5_mixed_heap_and_tier2_stack :
    let prog : List Instr :=
      [ .allocArr 0 (escapingFixedProf 1) [30]
      , .dupArr 1 0
      , .storeGlobal 1
      , .allocArr 2 (tier2FixedProf 1) [12]
      , .constInt 3 0
      , .arrGet 4 0 3
      , .arrGet 5 2 3
      , .addInt 6 4 5
      , .dropArr 2
      , .dropArr 0
      , .retVar 6 ]
    (checkTier2Prog AbsState.empty prog).isSome = true ∧
    hReturnVal (execHeap HeapState.empty prog) = some (.intVal 42) ∧
    tReturnVal (execTier2 Tier2State.empty prog) = some (.intVal 42) ∧
    hMetricsOf (execHeap HeapState.empty prog) =
      some { heapAllocs := 2, stackAllocs := 0, headerWords := 4, payloadWords := 2,
             dupOps := 1, dropOps := 2, elidedDropOps := 0 } ∧
    tMetricsOf (execTier2 Tier2State.empty prog) =
      some { heapAllocs := 1, stackAllocs := 1, headerWords := 2, payloadWords := 2,
             dupOps := 1, dropOps := 1, elidedDropOps := 1 } := by decide

/-- CE1 (Negative-Control Counterexample — Omitting `i < 0` Check Breaks `#outOfBounds`):
    If a Tier-2 stack machine omits the `i < 0` check and converts `i` directly via `i.toNat`,
    indexing with `i = -1` silently returns `42` (element 0) instead of `#outOfBounds`,
    violating equivalence to `execHeap` (which returns `#outOfBounds`). -/
theorem ce1_omitting_neg_bound_check_breaks_outOfBounds :
    let prog : List Instr :=
      [ .allocArr 0 (tier2FixedProf 2) [42, 99]
      , .constInt 1 (-1)
      , .arrGet 2 0 1
      , .dropArr 0
      , .retVar 2 ]
    hReturnVal (execHeap HeapState.empty prog) = some .outOfBounds ∧
    tReturnVal (execTier2 Tier2State.empty prog) = some .outOfBounds ∧
    tReturnVal (execTier2UnsafeNoNegCheck Tier2State.empty prog) = some (.intVal 42) ∧
    tReturnVal (execTier2UnsafeNoNegCheck Tier2State.empty prog) ≠
      hReturnVal (execHeap HeapState.empty prog) := by decide

/-- CE2 (Negative-Control Counterexample — Size Upper Bound `N = 65 > 64` Rejected):
    An array of length `65` exceeds the Tier-2 `1 <= N <= 64` stack promotion ceiling
    and must remain on `.heapRC` with `headerWords = 2`. -/
theorem ce2_size_above_64_cannot_promote :
    let bigProf := tier2FixedProf 65
    canPromoteTier2Arr bigProf = false ∧
    selectArrPlacement bigProf = .heapRC ∧
    headerWordsOf (selectArrPlacement bigProf) = 2 := by decide

/-- CE3 (Negative-Control Counterexample — Size Lower Bound `N = 0 < 1` Rejected):
    A zero-length fixed array (`N = 0`) fails `1 <= N <= 64` and is rejected by
    `canPromoteTier2Arr`, remaining on `.heapRC`. -/
theorem ce3_size_zero_cannot_promote :
    let zeroProf := tier2FixedProf 0
    canPromoteTier2Arr zeroProf = false ∧
    selectArrPlacement zeroProf = .heapRC := by decide

/-- CE4 (Negative-Control Counterexample — Dynamic Array `dynArr` Rejected):
    A dynamic-length array (`dynArr 8`) cannot be promoted to header-free stack storage
    even when uniquely owned and frame-local, because its length is not a compile-time constant. -/
theorem ce4_dynArr_cannot_promote :
    let dynProf : ArrAllocProfile :=
      { shape := .dynArr 8, ownership := .linearLocal, escape := .frameLocal }
    canPromoteTier2Arr dynProf = false ∧
    selectArrPlacement dynProf = .heapRC := by decide

/-- CE5 (Negative-Control Counterexample — Aliasing `dupArr` Causes Use-After-Free):
    `checkTier2Prog` rejects `dupArr` on a Tier-2 stack array (`= none`); `execTier2` traps
    `.illegalStackDup`, and a hypothetical machine that silently aliases the header-free stack
    slot (`execTier2UnsafeAlias`) traps `.useAfterFree` after `dropArr` whereas `execHeap`
    retains `rc = 1` and returns `77`. -/
theorem ce5_aliasing_stack_arr_causes_use_after_free :
    let prog : List Instr :=
      [ .allocArr 0 (tier2FixedProf 2) [77, 88]
      , .dupArr 1 0
      , .dropArr 0
      , .constInt 2 0
      , .arrGet 3 1 2
      , .retVar 3 ]
    checkTier2Prog AbsState.empty prog = none ∧
    hReturnVal (execHeap HeapState.empty prog) = some (.intVal 77) ∧
    tTrapOf (execTier2 Tier2State.empty prog) = some .illegalStackDup ∧
    tTrapOf (execTier2UnsafeAlias Tier2State.empty prog) = some .useAfterFree := by decide

/-- CE6 (Negative-Control Counterexample — Frame Escape via Return or Global Store Rejected):
    Returning or globally storing a Tier-2 stack array is rejected by `canPromoteTier2Arr` and
    `checkTier2Prog`; forcing promotion traps `.danglingStackReturn` / `.escapingStackRef`
    while `execHeap` validly succeeds. -/
theorem ce6_frame_escape_return_and_global_rejected :
    let retEscapeProf : ArrAllocProfile :=
      { shape := .fixedArr 2, ownership := .linearLocal, escape := .escapesReturn }
    let retProg : List Instr :=
      [ .allocArr 0 (tier2FixedProf 2) [1, 2]
      , .retVar 0 ]
    let globProg : List Instr :=
      [ .allocArr 0 (tier2FixedProf 2) [5, 6]
      , .storeGlobal 0
      , .constInt 1 0
      , .arrGet 2 0 1
      , .retVar 2 ]
    canPromoteTier2Arr retEscapeProf = false ∧
    checkTier2Prog AbsState.empty retProg = none ∧
    hReturnVal (execHeap HeapState.empty retProg) = some (.heapRef 0) ∧
    tTrapOf (execTier2 Tier2State.empty retProg) = some .danglingStackReturn ∧
    checkTier2Prog AbsState.empty globProg = none ∧
    hReturnVal (execHeap HeapState.empty globProg) = some (.intVal 5) ∧
    tTrapOf (execTier2 Tier2State.empty globProg) = some .escapingStackRef := by decide

end ZedVerify.Tier2StackLocalFixedArrBoundsSound
