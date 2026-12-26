/-
  Wave 74 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Tier3CallerSretReturnZeroHeapSound.lean

  Tier-3 Caller-Owned `sret` Return Slot Lowering (Zero-Heap Soundness):
  Formalizes Zed's Tier-3 caller-owned `sret` return-slot lowering for `> 4`-word
  structs and tuples that escape their callee ONLY via E1 (direct return), proving:
    1. Exact word-for-word value equivalence between the reference Perceus
       heap-boxed return machine (`RefState`) and the Tier-3 caller-owned `sret`
       stack-slot machine (`SretState`) across both callee execution and
       arbitrary caller instruction sequences (including mixed programs with
       both Tier-3 `sret` calls and standard Perceus heap-boxed calls),
    2. ZERO heap allocations (`heapAllocs = 0`) for all lowered Tier-3 `sret`
       returns when the caller keeps the returned slot frame-local,
    3. ZERO RC header words (`headerWords = 0`, saving 1 RC header word per
       lowered return) and ZERO RC `dup`/`drop` operations (`rcOps = 0`),
    4. Exact preservation of observable globals and trap behavior,
    5. Constructive positive end-to-end witnesses and six negative-control
       counterexample theorems (`decide`) proving that weakening ANY guard
       (`> 4` words, E1-only callee escape, frame-local caller use, single
       linear ownership, or `sret` slot disjointness) is rejected and breaks
       soundness if forced.

  Structure:
    - Section 0: Self-Contained List Helpers.
    - Section 1: Aggregate Shapes, Word-Count Tiers (`> 4` words), Escape Lattice
                 (E0–E4), Caller Use Classes, and Fail-Closed Tier-3 `sret` Gate.
    - Section 2: Concrete Callee & Caller IR and Decidable Verifiers
                 (`checkCalleeE1`, `checkCallerFrameLocal`) with Unique-Owner
                 Well-Formedness Invariants.
    - Section 3: Dual-World Concrete Operational Semantics:
                 * Reference Perceus Heap-Boxed Return Machine (`RefState`)
                 * Tier-3 Caller-Owned `sret` Stack-Slot Machine (`SretState`)
                 * Unchecked Aliasing / Clobbering Machines (for negative controls)
    - Section 4: Callee Exact Value Equivalence, Fallback Heap-Shift Lemma,
                 Caller Bisimulation (`CallerSimRel`), Zero-Heap / Zero-RC
                 Overhead Theorems, and Master Soundness Theorem.
    - Section 5: Positive End-to-End Witnesses & Six Constructive Negative-Control
                 Counterexample Theorems (`decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Tier3CallerSretReturnZeroHeapSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Tier3CallerSretReturnZeroHeapSound.lean
-/

namespace ZedVerify.Tier3CallerSretReturnZeroHeapSound

/-! ## Section 0: Self-Contained List Helpers -/

/-- Total 0-indexed list lookup returning `Option α`. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Total 0-indexed list update returning `Option (List α)` (fails iff out of bounds). -/
def listSet? {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match listSet? xs n v with
      | none => none
      | some xs' => some (x :: xs')

theorem listGet?_some_lt {α : Type} :
    ∀ {l : List α} {i : Nat} {x : α}, listGet? l i = some x → i < l.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, n + 1, _, h => Nat.succ_lt_succ (listGet?_some_lt h)

theorem listGet?_exists {α : Type} :
    ∀ (l : List α) (i : Nat), i < l.length → ∃ x, listGet? l i = some x
  | [], _, h => by cases h
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, i + 1, h => listGet?_exists xs i (Nat.lt_of_succ_lt_succ h)

theorem listSet?_exists {α : Type} :
    ∀ (l : List α) (i : Nat) (v : α), i < l.length → ∃ l', listSet? l i v = some l'
  | [], _, _, h => by cases h
  | _ :: xs, 0, v, _ => ⟨v :: xs, rfl⟩
  | x :: xs, i + 1, v, h => by
      obtain ⟨xs', hxs'⟩ := listSet?_exists xs i v (Nat.lt_of_succ_lt_succ h)
      exact ⟨x :: xs', by simp [listSet?, hxs']⟩

theorem listSet?_length {α : Type} :
    ∀ {xs xs' : List α} {idx : Nat} {v : α},
      listSet? xs idx v = some xs' → xs'.length = xs.length
  | [], _, _, _, h => by cases h
  | _ :: xs, xs', 0, v, h => by
      simp [listSet?] at h; cases h; rfl
  | x :: xs, xs', n + 1, v, h => by
      simp only [listSet?] at h
      cases hrec : listSet? xs n v with
      | none => rw [hrec] at h; cases h
      | some tail =>
          rw [hrec] at h; cases h
          simp [listSet?_length hrec]

theorem listGet?_listSet?_eq {α : Type} :
    ∀ {xs xs' : List α} {idx : Nat} {v : α},
      listSet? xs idx v = some xs' → listGet? xs' idx = some v
  | [], _, _, _, h => by cases h
  | _ :: xs, xs', 0, v, h => by
      simp [listSet?] at h; cases h; rfl
  | x :: xs, xs', n + 1, v, h => by
      simp only [listSet?] at h
      cases hrec : listSet? xs n v with
      | none => rw [hrec] at h; cases h
      | some tail =>
          rw [hrec] at h; cases h
          simp only [listGet?]
          exact listGet?_listSet?_eq hrec

theorem listGet?_listSet?_ne {α : Type} :
    ∀ {xs xs' : List α} {i j : Nat} {v : α},
      listSet? xs i v = some xs' → j ≠ i → listGet? xs' j = listGet? xs j
  | [], _, _, _, _, h, _ => by cases h
  | _ :: xs, xs', 0, j, v, h, hne => by
      simp [listSet?] at h; cases h
      cases j with
      | zero => exact absurd rfl hne
      | succ _ => rfl
  | x :: xs, xs', i + 1, j, v, h, hne => by
      simp only [listSet?] at h
      cases hrec : listSet? xs i v with
      | none => rw [hrec] at h; cases h
      | some tail =>
          rw [hrec] at h; cases h
          cases j with
          | zero => rfl
          | succ k =>
              have hki : k ≠ i := fun hk => hne (congrArg Nat.succ hk)
              simp only [listGet?]
              exact listGet?_listSet?_ne hrec hki

theorem listGet?_append_left {α : Type} :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → listGet? (xs ++ ys) i = listGet? xs i
  | [], _, _, h => by cases h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => by
      simp only [List.cons_append, listGet?]
      exact listGet?_append_left xs ys i (Nat.lt_of_succ_lt_succ h)

theorem listGet?_append_right {α : Type} :
    ∀ (xs ys : List α) (k : Nat), listGet? (xs ++ ys) (xs.length + k) = listGet? ys k
  | [], ys, k => by simp
  | _ :: xs, ys, k => by
      simp only [List.cons_append, List.length_cons, Nat.succ_add, listGet?]
      exact listGet?_append_right xs ys k

theorem listGet?_append_right_zero {α : Type} :
    ∀ (xs : List α) (y : α) (ys : List α), listGet? (xs ++ y :: ys) xs.length = some y
  | [], _, _ => rfl
  | _ :: xs, y, ys => by
      simp only [List.cons_append, List.length_cons, listGet?]
      exact listGet?_append_right_zero xs y ys

theorem listSet?_append_right {α : Type} :
    ∀ (xs ys : List α) (k : Nat) (v : α),
      listSet? (xs ++ ys) (xs.length + k) v =
        (listSet? ys k v).map (fun ys' => xs ++ ys')
  | [], ys, k, v => by
      simp only [List.nil_append, List.length_nil, Nat.zero_add]
      cases listSet? ys k v <;> rfl
  | x :: xs, ys, k, v => by
      simp only [List.cons_append, List.length_cons, Nat.succ_add, listSet?]
      rw [listSet?_append_right xs ys k v]
      cases listSet? ys k v <;> rfl

/-! ## Section 1: Aggregate Shapes, Word-Count Tiers, Escape Lattice & Tier-3 `sret` Gate -/

/-- Aggregate value kinds considered by return-slot lowering. -/
inductive AggregateKind where
  | structAgg
  | tupleAgg
  | dynArray
  deriving DecidableEq, Repr

/-- Layout descriptor for a returned aggregate. -/
structure AggregateLayout where
  kind : AggregateKind
  wordCount : Nat
  deriving DecidableEq, Repr

/-- True iff the aggregate is a statically sized struct or tuple. -/
def AggregateLayout.isStaticStructOrTuple (l : AggregateLayout) : Bool :=
  match l.kind with
  | .structAgg => true
  | .tupleAgg  => true
  | .dynArray  => false

/-- True iff the aggregate exceeds the 4-word register-return SROA threshold (`> 4` words). -/
def AggregateLayout.isTier3Wide (l : AggregateLayout) : Bool :=
  decide (l.wordCount > 4)

/-- Static escape lattice for callee-allocated aggregates (E0–E4). -/
inductive EscapeClass where
  | e0FrameLocal       -- E0: never leaves callee frame
  | e1ReturnOnly       -- E1: escapes callee ONLY via direct function return
  | e2HeapStore        -- E2: stored into heap object or global root
  | e3ClosureCapture   -- E3: captured by an escaping closure
  | e4AddrTakenUnknown -- E4: address taken / unknown external escape
  deriving DecidableEq, Repr

/-- Caller-side disposition of the returned `sret` slot. -/
inductive CallerUseClass where
  | callerFrameLocal    -- stays strictly within caller's stack frame, unique linear owner
  | callerEscapesGlobal -- stored into a global or heap container by caller
  | callerReReturns     -- pointer returned out of caller frame
  | callerSharedAlias   -- duplicated / aliased inside caller
  deriving DecidableEq, Repr

/-- Callee-side static profile for a return-candidate aggregate. -/
structure CalleeSretProfile where
  layout : AggregateLayout
  calleeEscape : EscapeClass
  linearUnique : Bool
  withinStackLimit : Bool
  hasFinalizer : Bool
  deriving DecidableEq, Repr

/-- Call-site static profile combining callee E1 eligibility with caller frame-locality. -/
structure CallSiteProfile where
  callee : CalleeSretProfile
  callerUse : CallerUseClass
  sretSlotDisjoint : Bool
  deriving DecidableEq, Repr

/-- Selected return lowering strategy. -/
inductive ReturnLowering where
  | heapBoxedRC
  | tier3CallerSret
  deriving DecidableEq, Repr

/-- Number of RC header words required by a return lowering (1 for heap box, 0 for `sret`). -/
def headerWordsOf : ReturnLowering → Nat
  | .heapBoxedRC     => 1
  | .tier3CallerSret => 0

/-- Fail-closed callee gate: `> 4`-word static struct/tuple escaping ONLY via E1. -/
def calleeEligibleForTier3Sret (p : CalleeSretProfile) : Bool :=
  p.layout.isStaticStructOrTuple &&
  p.layout.isTier3Wide &&
  (p.calleeEscape == .e1ReturnOnly) &&
  p.linearUnique &&
  p.withinStackLimit &&
  !p.hasFinalizer

/-- Fail-closed call-site gate: callee eligible + caller keeps slot frame-local + slot disjoint. -/
def canLowerTier3CallerSret (cs : CallSiteProfile) : Bool :=
  calleeEligibleForTier3Sret cs.callee &&
  (cs.callerUse == .callerFrameLocal) &&
  cs.sretSlotDisjoint

/-- Return lowering selector driven by `canLowerTier3CallerSret`. -/
def selectLowering (cs : CallSiteProfile) : ReturnLowering :=
  if canLowerTier3CallerSret cs then .tier3CallerSret else .heapBoxedRC

theorem calleeEligibleForTier3Sret_iff (p : CalleeSretProfile) :
    calleeEligibleForTier3Sret p = true ↔
      p.layout.isStaticStructOrTuple = true ∧
      p.layout.wordCount > 4 ∧
      p.calleeEscape = .e1ReturnOnly ∧
      p.linearUnique = true ∧
      p.withinStackLimit = true ∧
      p.hasFinalizer = false := by
  unfold calleeEligibleForTier3Sret AggregateLayout.isTier3Wide
  cases hE : p.calleeEscape <;> cases hF : p.hasFinalizer <;> simp [and_assoc]

theorem canLowerTier3CallerSret_iff (cs : CallSiteProfile) :
    canLowerTier3CallerSret cs = true ↔
      calleeEligibleForTier3Sret cs.callee = true ∧
      cs.callerUse = .callerFrameLocal ∧
      cs.sretSlotDisjoint = true := by
  unfold canLowerTier3CallerSret
  cases hU : cs.callerUse <;> simp

theorem selectLowering_headerWords_zero (cs : CallSiteProfile)
    (h : canLowerTier3CallerSret cs = true) :
    headerWordsOf (selectLowering cs) = 0 := by
  simp [selectLowering, h, headerWordsOf]

theorem selectLowering_requires_gt4_words (cs : CallSiteProfile)
    (h : canLowerTier3CallerSret cs = true) :
    cs.callee.layout.wordCount > 4 := by
  have h1 := (canLowerTier3CallerSret_iff cs).mp h
  exact ((calleeEligibleForTier3Sret_iff cs.callee).mp h1.1).2.1

theorem selectLowering_requires_e1_only (cs : CallSiteProfile)
    (h : canLowerTier3CallerSret cs = true) :
    cs.callee.calleeEscape = .e1ReturnOnly := by
  have h1 := (canLowerTier3CallerSret_iff cs).mp h
  exact ((calleeEligibleForTier3Sret_iff cs.callee).mp h1.1).2.2.1

theorem selectLowering_requires_caller_frame_local (cs : CallSiteProfile)
    (h : canLowerTier3CallerSret cs = true) :
    cs.callerUse = .callerFrameLocal := by
  exact ((canLowerTier3CallerSret_iff cs).mp h).2.1

/-! ## Section 2: Concrete Callee & Caller IR and Decidable Verifiers -/

abbrev Var := Nat

/-- Callee IR instructions for constructing, mutating, and returning a `> 4`-word aggregate. -/
inductive CalleeInstr where
  | constInt (dst : Var) (v : Int)
  | allocRetAgg (dst : Var) (prof : CalleeSretProfile) (init : List Int)
  | readField (dst : Var) (src : Var) (idx : Nat)
  | writeField (target : Var) (idx : Nat) (valVar : Var)
  | computeAdd (dst : Var) (a b : Var)
  | storeToGlobal (src : Var)
  | dupAgg (dst : Var) (src : Var)
  | retAgg (src : Var)
  deriving DecidableEq, Repr

/-- Caller IR instructions invoking callees and manipulating returned aggregates. -/
inductive CallerInstr where
  | constInt (dst : Var) (v : Int)
  | callAgg (dst : Var) (cs : CallSiteProfile) (calleeProg : List CalleeInstr)
  | readField (dst : Var) (src : Var) (idx : Nat)
  | writeField (target : Var) (idx : Nat) (valVar : Var)
  | moveVar (dst : Var) (src : Var)
  | dupVar (dst : Var) (src : Var)
  | dropVar (src : Var)
  | storeToGlobal (src : Var)
  | computeAdd (dst : Var) (a b : Var)
  | retScalar (src : Var)
  | retHandle (src : Var)
  deriving DecidableEq, Repr

/-! ### 2.1 Callee E1-Only Abstract Verifier -/

/-- Abstract value in the callee E1-only escape verifier. -/
inductive CalleeAbsVal where
  | uninit
  | scalar
  | retCand (words : Nat)
  deriving DecidableEq, Repr

def CalleeAbsVal.isRetCand : CalleeAbsVal → Bool
  | .retCand _ => true
  | _ => false

/-- Abstract state for verifying that a callee's return aggregate escapes ONLY via E1. -/
structure CalleeAbsState where
  vars : Var → CalleeAbsVal
  allocated : Bool
  retWords : Nat
  returned : Bool

def CalleeAbsState.empty : CalleeAbsState :=
  { vars := fun _ => .uninit, allocated := false, retWords := 0, returned := false }

def setCalleeAbsVar (m : Var → CalleeAbsVal) (x : Var) (v : CalleeAbsVal) : Var → CalleeAbsVal :=
  fun y => if y == x then v else m y

private theorem setCalleeAbsVar_eq (m : Var → CalleeAbsVal) (x : Var) (v : CalleeAbsVal) :
    setCalleeAbsVar m x v x = v := by
  simp [setCalleeAbsVar]

private theorem setCalleeAbsVar_ne (m : Var → CalleeAbsVal) (x y : Var) (v : CalleeAbsVal)
    (h : y ≠ x) : setCalleeAbsVar m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setCalleeAbsVar, hbeq]

/--
  Decidable single-instruction callee E1 verifier enforcing:
    1. Exactly one `allocRetAgg` satisfying `calleeEligibleForTier3Sret prof` and
       `init.length = prof.layout.wordCount`.
    2. The return candidate is never overwritten, never duplicated (`dupAgg`), and
       never stored to a global (`storeToGlobal` — blocks E2 escape).
    3. `retAgg src` returns that exact unique `retCand` (E1 return only).
    4. No instructions follow `retAgg`.
-/
def checkCalleeInstr (expectedWords : Nat) (st : CalleeAbsState) (ins : CalleeInstr) :
    Option CalleeAbsState :=
  if st.returned then none
  else
    match ins with
    | .constInt dst _ =>
        if (st.vars dst).isRetCand then none
        else some { st with vars := setCalleeAbsVar st.vars dst .scalar }
    | .allocRetAgg dst prof init =>
        if st.allocated then none
        else if (st.vars dst).isRetCand then none
        else if !calleeEligibleForTier3Sret prof then none
        else if prof.layout.wordCount != expectedWords then none
        else if init.length != prof.layout.wordCount then none
        else some { vars := setCalleeAbsVar st.vars dst (.retCand prof.layout.wordCount)
                  , allocated := true
                  , retWords := prof.layout.wordCount
                  , returned := false }
    | .readField dst src _ =>
        if (st.vars dst).isRetCand then none
        else
          match st.vars src with
          | .retCand _ => some { st with vars := setCalleeAbsVar st.vars dst .scalar }
          | _ => none
    | .writeField target _ valVar =>
        match st.vars target, st.vars valVar with
        | .retCand _, .scalar => some st
        | _, _ => none
    | .computeAdd dst a b =>
        if (st.vars dst).isRetCand then none
        else
          match st.vars a, st.vars b with
          | .scalar, .scalar => some { st with vars := setCalleeAbsVar st.vars dst .scalar }
          | _, _ => none
    | .storeToGlobal src =>
        match st.vars src with
        | .scalar => some st
        | _ => none
    | .dupAgg _ _ =>
        none
    | .retAgg src =>
        match st.vars src with
        | .retCand w =>
            if w == expectedWords then some { st with returned := true }
            else none
        | _ => none

/-- Decidable whole-callee verifier: checks all instructions and requires E1 return. -/
def checkCalleeLoop (expectedWords : Nat) (st : CalleeAbsState) :
    List CalleeInstr → Option CalleeAbsState
  | [] => if st.allocated && st.returned then some st else none
  | ins :: rest =>
      match checkCalleeInstr expectedWords st ins with
      | none => none
      | some st' => checkCalleeLoop expectedWords st' rest

/-- Entry point for verifying a callee body against expected word count `expectedWords`. -/
def checkCalleeE1 (expectedWords : Nat) (prog : List CalleeInstr) : Bool :=
  (checkCalleeLoop expectedWords CalleeAbsState.empty prog).isSome

/-- Well-formedness invariant of `CalleeAbsState`: unique `retCand` owner, only after alloc. -/
structure CalleeAbsWF (st : CalleeAbsState) : Prop where
  onlyAfterAlloc : ∀ v w, st.vars v = .retCand w → st.allocated = true ∧ w = st.retWords
  uniqueRetCand : ∀ v1 v2 w1 w2,
    st.vars v1 = .retCand w1 → st.vars v2 = .retCand w2 → v1 = v2

theorem calleeAbsWF_empty : CalleeAbsWF CalleeAbsState.empty := by
  refine ⟨?_, ?_⟩
  · intro v w h; simp [CalleeAbsState.empty] at h
  · intro v1 v2 w1 w2 h1; simp [CalleeAbsState.empty] at h1

/-! ### 2.2 Caller Frame-Local Abstract Verifier -/

/-- Abstract value tracked by the caller-side frame-local verifier. -/
inductive CallerAbsVal where
  | uninit
  | scalar
  | heapRef
  | sretSlot (sid : Nat) (words : Nat)
  deriving DecidableEq, Repr

def CallerAbsVal.isSretSlot : CallerAbsVal → Bool
  | .sretSlot _ _ => true
  | _ => false

/-- Abstract state for the caller-side frame-local `sret` verifier. -/
structure CallerAbsState where
  vars : Var → CallerAbsVal
  nextSlot : Nat

def CallerAbsState.empty : CallerAbsState :=
  { vars := fun _ => .uninit, nextSlot := 0 }

def setCallerAbsVar (m : Var → CallerAbsVal) (x : Var) (v : CallerAbsVal) :
    Var → CallerAbsVal :=
  fun y => if y == x then v else m y

private theorem setCallerAbsVar_eq (m : Var → CallerAbsVal) (x : Var) (v : CallerAbsVal) :
    setCallerAbsVar m x v x = v := by
  simp [setCallerAbsVar]

private theorem setCallerAbsVar_ne (m : Var → CallerAbsVal) (x y : Var) (v : CallerAbsVal)
    (h : y ≠ x) : setCallerAbsVar m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setCallerAbsVar, hbeq]

/--
  Decidable single-instruction caller frame-local verifier enforcing:
    1. No live `sretSlot` is silently overwritten (prevents leaks / clobbering).
    2. When `canLowerTier3CallerSret cs = true`, the callee MUST pass `checkCalleeE1`,
       and `dst` receives a fresh unique `.sretSlot st.nextSlot words` (advancing `nextSlot`).
    3. `dupVar`, `storeToGlobal`, and `retHandle` are FORBIDDEN on `.sretSlot` values
       (guarantees the returned `sret` slot stays strictly frame-local and uniquely owned).
    4. `moveVar` transfers unique ownership of `.sretSlot` and clears the source.
    5. `dropVar` consumes the unique `.sretSlot` owner.
-/
def checkCallerInstr (st : CallerAbsState) (ins : CallerInstr) : Option CallerAbsState :=
  match ins with
  | .constInt dst _ =>
      if (st.vars dst).isSretSlot then none
      else some { st with vars := setCallerAbsVar st.vars dst .scalar }
  | .callAgg dst cs calleeProg =>
      if (st.vars dst).isSretSlot then none
      else if canLowerTier3CallerSret cs then
        if checkCalleeE1 cs.callee.layout.wordCount calleeProg then
          some { vars := setCallerAbsVar st.vars dst (.sretSlot st.nextSlot cs.callee.layout.wordCount)
               , nextSlot := st.nextSlot + 1 }
        else none
      else
        some { vars := setCallerAbsVar st.vars dst .heapRef
             , nextSlot := st.nextSlot }
  | .readField dst src _ =>
      if (st.vars dst).isSretSlot then none
      else
        match st.vars src with
        | .sretSlot _ _ | .heapRef =>
            some { st with vars := setCallerAbsVar st.vars dst .scalar }
        | _ => none
  | .writeField target _ valVar =>
      match st.vars target, st.vars valVar with
      | .sretSlot _ _, .scalar => some st
      | .heapRef, .scalar => some st
      | _, _ => none
  | .moveVar dst src =>
      if dst == src then none
      else if (st.vars dst).isSretSlot then none
      else
        match st.vars src with
        | .sretSlot sid w =>
            let m1 := setCallerAbsVar st.vars src .uninit
            some { st with vars := setCallerAbsVar m1 dst (.sretSlot sid w) }
        | .heapRef =>
            let m1 := setCallerAbsVar st.vars src .uninit
            some { st with vars := setCallerAbsVar m1 dst .heapRef }
        | .scalar =>
            let m1 := setCallerAbsVar st.vars src .uninit
            some { st with vars := setCallerAbsVar m1 dst .scalar }
        | .uninit => none
  | .dupVar dst src =>
      if (st.vars dst).isSretSlot then none
      else
        match st.vars src with
        | .heapRef => some { st with vars := setCallerAbsVar st.vars dst .heapRef }
        | _ => none
  | .dropVar src =>
      match st.vars src with
      | .sretSlot _ _ => some { st with vars := setCallerAbsVar st.vars src .uninit }
      | .heapRef => some { st with vars := setCallerAbsVar st.vars src .uninit }
      | _ => none
  | .storeToGlobal src =>
      match st.vars src with
      | .scalar | .heapRef => some st
      | _ => none
  | .computeAdd dst a b =>
      if (st.vars dst).isSretSlot then none
      else
        match st.vars a, st.vars b with
        | .scalar, .scalar => some { st with vars := setCallerAbsVar st.vars dst .scalar }
        | _, _ => none
  | .retScalar src =>
      match st.vars src with
      | .scalar => some st
      | _ => none
  | .retHandle src =>
      match st.vars src with
      | .heapRef => some st
      | _ => none

/-- Decidable whole-caller frame-local verifier. -/
def checkCallerFrameLocal (st : CallerAbsState) : List CallerInstr → Option CallerAbsState
  | [] => some st
  | ins :: rest =>
      match checkCallerInstr st ins with
      | none => none
      | some st' => checkCallerFrameLocal st' rest

/-- Predicate: every `callAgg` in `prog` is eligible for Tier-3 caller-owned `sret` lowering. -/
def allCallsTier3Sret : List CallerInstr → Bool
  | [] => true
  | .callAgg _ cs _ :: rest => canLowerTier3CallerSret cs && allCallsTier3Sret rest
  | _ :: rest => allCallsTier3Sret rest

/-- Well-formedness invariant of `CallerAbsState`: bounded slot IDs and unique slot ownership. -/
structure CallerAbsWF (st : CallerAbsState) : Prop where
  idBounded : ∀ v sid w, st.vars v = .sretSlot sid w → sid < st.nextSlot
  uniqueOwner : ∀ v1 v2 sid w1 w2,
    st.vars v1 = .sretSlot sid w1 → st.vars v2 = .sretSlot sid w2 → v1 = v2

theorem callerAbsWF_empty : CallerAbsWF CallerAbsState.empty := by
  refine ⟨?_, ?_⟩
  · intro v sid w h; simp [CallerAbsState.empty] at h
  · intro v1 v2 sid w1 w2 h1; simp [CallerAbsState.empty] at h1

private theorem callerAbsWF_set_nonSret {st : CallerAbsState} {dst : Var}
    {v : CallerAbsVal} {ns : Nat}
    (hwf : CallerAbsWF st) (hn : ∀ sid w, v ≠ .sretSlot sid w) (hle : st.nextSlot ≤ ns) :
    CallerAbsWF { vars := setCallerAbsVar st.vars dst v, nextSlot := ns } := by
  refine ⟨?_, ?_⟩
  · intro x sid w hx; dsimp only at hx ⊢
    by_cases hxd : x = dst
    · subst hxd; rw [setCallerAbsVar_eq] at hx; exact absurd hx (hn sid w)
    · rw [setCallerAbsVar_ne _ _ _ _ hxd] at hx
      have hb := hwf.idBounded x sid w hx; omega
  · intro v1 v2 sid w1 w2 h1 h2; dsimp only at h1 h2
    by_cases hv1 : v1 = dst
    · subst hv1; rw [setCallerAbsVar_eq] at h1; exact absurd h1 (hn sid w1)
    · by_cases hv2 : v2 = dst
      · subst hv2; rw [setCallerAbsVar_eq] at h2; exact absurd h2 (hn sid w2)
      · rw [setCallerAbsVar_ne _ _ _ _ hv1] at h1
        rw [setCallerAbsVar_ne _ _ _ _ hv2] at h2
        exact hwf.uniqueOwner v1 v2 sid w1 w2 h1 h2

/-- `checkCallerInstr` preserves `CallerAbsWF` (unique frame-local `sret` ownership). -/
theorem checkCallerInstr_preserves_wf {st st' : CallerAbsState} {ins : CallerInstr}
    (hwf : CallerAbsWF st) (hchk : checkCallerInstr st ins = some st') :
    CallerAbsWF st' := by
  cases ins with
  | constInt dst v =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · cases hchk
        exact callerAbsWF_set_nonSret hwf (fun _ _ h => by cases h) (Nat.le_refl _)
  | callAgg dst cs calleeProg =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · split at hchk
          · cases hchk
            refine ⟨?_, ?_⟩
            · intro x sid w hx; dsimp only at hx ⊢
              by_cases hxd : x = dst
              · subst hxd; rw [setCallerAbsVar_eq] at hx; cases hx; omega
              · rw [setCallerAbsVar_ne _ _ _ _ hxd] at hx
                have hb := hwf.idBounded x sid w hx; omega
            · intro v1 v2 sid w1 w2 h1 h2; dsimp only at h1 h2
              by_cases hv1 : v1 = dst
              · by_cases hv2 : v2 = dst
                · exact hv1.trans hv2.symm
                · rw [hv1, setCallerAbsVar_eq] at h1; cases h1
                  rw [setCallerAbsVar_ne _ _ _ _ hv2] at h2
                  have hb := hwf.idBounded v2 st.nextSlot w2 h2; omega
              · by_cases hv2 : v2 = dst
                · rw [hv2, setCallerAbsVar_eq] at h2; cases h2
                  rw [setCallerAbsVar_ne _ _ _ _ hv1] at h1
                  have hb := hwf.idBounded v1 st.nextSlot w1 h1; omega
                · rw [setCallerAbsVar_ne _ _ _ _ hv1] at h1
                  rw [setCallerAbsVar_ne _ _ _ _ hv2] at h2
                  exact hwf.uniqueOwner v1 v2 sid w1 w2 h1 h2
          · contradiction
        · cases hchk
          exact callerAbsWF_set_nonSret hwf (fun _ _ h => by cases h) (Nat.le_refl _)
  | readField dst src idx =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk <;> try contradiction
        all_goals
          cases hchk
          exact callerAbsWF_set_nonSret hwf (fun _ _ h => by cases h) (Nat.le_refl _)
  | writeField target idx valVar =>
      simp only [checkCallerInstr] at hchk
      split at hchk <;> try contradiction
      all_goals cases hchk; exact hwf
  | moveVar dst src =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · contradiction
        · cases hsrc : st.vars src with
          | sretSlot sid w =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              refine ⟨?_, ?_⟩
              · intro x sid' w' hx; dsimp only at hx ⊢
                by_cases hxd : x = dst
                · subst hxd; rw [setCallerAbsVar_eq] at hx; cases hx
                  exact hwf.idBounded src sid w hsrc
                · rw [setCallerAbsVar_ne _ _ _ _ hxd] at hx
                  by_cases hxs : x = src
                  · subst hxs; rw [setCallerAbsVar_eq] at hx; cases hx
                  · rw [setCallerAbsVar_ne _ _ _ _ hxs] at hx
                    exact hwf.idBounded x sid' w' hx
              · intro v1 v2 sid' w1 w2 h1 h2; dsimp only at h1 h2
                by_cases hv1 : v1 = dst
                · by_cases hv2 : v2 = dst
                  · exact hv1.trans hv2.symm
                  · rw [hv1, setCallerAbsVar_eq] at h1; cases h1
                    rw [setCallerAbsVar_ne _ _ _ _ hv2] at h2
                    by_cases hv2s : v2 = src
                    · rw [hv2s, setCallerAbsVar_eq] at h2; cases h2
                    · rw [setCallerAbsVar_ne _ _ _ _ hv2s] at h2
                      exact absurd (hwf.uniqueOwner v2 src sid w2 w h2 hsrc) hv2s
                · rw [setCallerAbsVar_ne _ _ _ _ hv1] at h1
                  by_cases hv1s : v1 = src
                  · rw [hv1s, setCallerAbsVar_eq] at h1; cases h1
                  · rw [setCallerAbsVar_ne _ _ _ _ hv1s] at h1
                    by_cases hv2 : v2 = dst
                    · rw [hv2, setCallerAbsVar_eq] at h2; cases h2
                      exact absurd (hwf.uniqueOwner v1 src sid w1 w h1 hsrc) hv1s
                    · rw [setCallerAbsVar_ne _ _ _ _ hv2] at h2
                      by_cases hv2s : v2 = src
                      · rw [hv2s, setCallerAbsVar_eq] at h2; cases h2
                      · rw [setCallerAbsVar_ne _ _ _ _ hv2s] at h2
                        exact hwf.uniqueOwner v1 v2 sid' w1 w2 h1 h2
          | heapRef =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have hwf1 := callerAbsWF_set_nonSret hwf (dst := src) (v := .uninit)
                (fun _ _ h => by cases h) (Nat.le_refl _)
              exact callerAbsWF_set_nonSret hwf1 (dst := dst) (v := .heapRef)
                (fun _ _ h => by cases h) (Nat.le_refl _)
          | scalar =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have hwf1 := callerAbsWF_set_nonSret hwf (dst := src) (v := .uninit)
                (fun _ _ h => by cases h) (Nat.le_refl _)
              exact callerAbsWF_set_nonSret hwf1 (dst := dst) (v := .scalar)
                (fun _ _ h => by cases h) (Nat.le_refl _)
          | uninit =>
              rw [hsrc] at hchk; simp at hchk
  | dupVar dst src =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk <;> try contradiction
        cases hchk
        exact callerAbsWF_set_nonSret hwf (fun _ _ h => by cases h) (Nat.le_refl _)
  | dropVar src =>
      simp only [checkCallerInstr] at hchk
      split at hchk <;> try contradiction
      all_goals
        cases hchk
        exact callerAbsWF_set_nonSret hwf (fun _ _ h => by cases h) (Nat.le_refl _)
  | storeToGlobal src =>
      simp only [checkCallerInstr] at hchk
      split at hchk <;> try contradiction
      all_goals cases hchk; exact hwf
  | computeAdd dst a b =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk <;> try contradiction
        cases hchk
        exact callerAbsWF_set_nonSret hwf (fun _ _ h => by cases h) (Nat.le_refl _)
  | retScalar src =>
      simp only [checkCallerInstr] at hchk
      split at hchk <;> try contradiction
      cases hchk; exact hwf
  | retHandle src =>
      simp only [checkCallerInstr] at hchk
      split at hchk <;> try contradiction
      cases hchk; exact hwf

/-! ## Section 3: Dual-World Concrete Operational Semantics -/

abbrev HeapId := Nat
abbrev SlotId := Nat

/-- Runtime traps observable by both machines (or indicating safety violations when forced). -/
inductive TrapKind where
  | uninitVar
  | typeMismatch
  | outOfBounds
  | useAfterFree
  | calleeDidNotReturn
  | illegalSretDup
  | escapingSretRef
  | danglingSretReturn
  | invalidSretCall
  deriving DecidableEq, Repr

/-- Exact runtime cost & allocation metrics tracked identically by both machines. -/
structure CostMetrics where
  heapAllocs : Nat
  stackAllocs : Nat
  headerWords : Nat
  payloadWords : Nat
  rcOps : Nat
  elidedRcOps : Nat
  deriving DecidableEq, Repr

def CostMetrics.zero : CostMetrics :=
  { heapAllocs := 0, stackAllocs := 0, headerWords := 0, payloadWords := 0
  , rcOps := 0, elidedRcOps := 0 }

/-- Zero heap allocation and zero RC overhead predicate. -/
def ZeroHeapAndRc (m : CostMetrics) : Prop :=
  m.heapAllocs = 0 ∧ m.headerWords = 0 ∧ m.rcOps = 0

/-- Heap object with Perceus RC counter (`rc = 0` means freed). -/
structure HeapObj where
  rc : Nat
  fields : List Int
  deriving DecidableEq, Repr

/-- Header-free caller-owned stack `sret` slot (`alive = false` after `dropVar`). -/
structure SretSlot where
  alive : Bool
  fields : List Int
  deriving DecidableEq, Repr

/-- Concrete runtime value in either machine. -/
inductive Val where
  | uninit
  | imm (n : Int)
  | heapRef (hid : HeapId)
  | sretRef (sid : SlotId)
  deriving DecidableEq, Repr

/-- Observable value (scalars or heap handles; `sretRef` is never observably returned). -/
inductive ObsVal where
  | imm (n : Int)
  | heapRef (hid : HeapId)
  deriving DecidableEq, Repr

def mapObsVal (f : HeapId → HeapId) : ObsVal → ObsVal
  | .imm n => .imm n
  | .heapRef h => .heapRef (f h)

def setVal (env : Var → Val) (x : Var) (v : Val) : Var → Val :=
  fun y => if y == x then v else env y

private theorem setVal_eq (env : Var → Val) (x : Var) (v : Val) :
    setVal env x v x = v := by
  simp [setVal]

private theorem setVal_ne (env : Var → Val) (x y : Var) (v : Val) (h : y ≠ x) :
    setVal env x v y = env y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setVal, hbeq]

/-! ### 3.1 Shared Heap Operations -/

def allocHeapObj (heap : List HeapObj) (fields : List Int) : HeapId × List HeapObj :=
  (heap.length, heap ++ [{ rc := 1, fields := fields }])

def readHeapField (heap : List HeapObj) (hid : HeapId) (idx : Nat) : Except TrapKind Int :=
  match listGet? heap hid with
  | none => .error .useAfterFree
  | some obj =>
      if obj.rc == 0 then .error .useAfterFree
      else
        match listGet? obj.fields idx with
        | none => .error .outOfBounds
        | some v => .ok v

def writeHeapField (heap : List HeapObj) (hid : HeapId) (idx : Nat) (v : Int) :
    Except TrapKind (List HeapObj) :=
  match listGet? heap hid with
  | none => .error .useAfterFree
  | some obj =>
      if obj.rc == 0 then .error .useAfterFree
      else
        match listSet? obj.fields idx v with
        | none => .error .outOfBounds
        | some fs' =>
            match listSet? heap hid { obj with fields := fs' } with
            | none => .error .useAfterFree
            | some heap' => .ok heap'

def dupHeapObj (heap : List HeapObj) (hid : HeapId) : Except TrapKind (List HeapObj) :=
  match listGet? heap hid with
  | none => .error .useAfterFree
  | some obj =>
      if obj.rc == 0 then .error .useAfterFree
      else
        match listSet? heap hid { obj with rc := obj.rc + 1 } with
        | none => .error .useAfterFree
        | some heap' => .ok heap'

def dropHeapObj (heap : List HeapObj) (hid : HeapId) : Except TrapKind (List HeapObj) :=
  match listGet? heap hid with
  | none => .error .useAfterFree
  | some obj =>
      if obj.rc == 0 then .error .useAfterFree
      else
        match listSet? heap hid { obj with rc := obj.rc - 1 } with
        | none => .error .useAfterFree
        | some heap' => .ok heap'

/-! ### 3.2 Caller-Owned `sret` Slot Operations (Header-Free, Zero RC) -/

def allocSretSlot (slots : List SretSlot) (fields : List Int) : SlotId × List SretSlot :=
  (slots.length, slots ++ [{ alive := true, fields := fields }])

def readSretField (slots : List SretSlot) (sid : SlotId) (idx : Nat) : Except TrapKind Int :=
  match listGet? slots sid with
  | none => .error .useAfterFree
  | some sl =>
      if !sl.alive then .error .useAfterFree
      else
        match listGet? sl.fields idx with
        | none => .error .outOfBounds
        | some v => .ok v

def writeSretField (slots : List SretSlot) (sid : SlotId) (idx : Nat) (v : Int) :
    Except TrapKind (List SretSlot) :=
  match listGet? slots sid with
  | none => .error .useAfterFree
  | some sl =>
      if !sl.alive then .error .useAfterFree
      else
        match listSet? sl.fields idx v with
        | none => .error .outOfBounds
        | some fs' =>
            match listSet? slots sid { sl with fields := fs' } with
            | none => .error .useAfterFree
            | some slots' => .ok slots'

def dropSretSlot (slots : List SretSlot) (sid : SlotId) : Except TrapKind (List SretSlot) :=
  match listGet? slots sid with
  | none => .error .useAfterFree
  | some sl =>
      if !sl.alive then .error .useAfterFree
      else
        match listSet? slots sid { sl with alive := false } with
        | none => .error .useAfterFree
        | some slots' => .ok slots'

/-! ### 3.3 Callee Execution: Reference Heap-Boxed vs. Caller-Owned `sret` Slot -/

/-- State during reference Perceus heap-boxed callee execution. -/
structure CalleeRefState where
  env : Var → Val
  heap : List HeapObj
  globals : List ObsVal
  metrics : CostMetrics

/-- Outcome of executing a callee under reference heap-boxed semantics. -/
inductive CalleeRefOutcome where
  | returned (hid : HeapId) (heap : List HeapObj) (globals : List ObsVal) (metrics : CostMetrics)
  | trap (k : TrapKind)
  deriving DecidableEq, Repr

inductive CalleeRefStep where
  | cont (st : CalleeRefState)
  | returned (hid : HeapId) (st : CalleeRefState)
  | trap (k : TrapKind)

def stepCalleeRef (st : CalleeRefState) (ins : CalleeInstr) : CalleeRefStep :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setVal st.env dst (.imm v) }
  | .allocRetAgg dst _ init =>
      let (hid, heap') := allocHeapObj st.heap init
      let m' := { st.metrics with
                    heapAllocs := st.metrics.heapAllocs + 1
                    headerWords := st.metrics.headerWords + 1
                    payloadWords := st.metrics.payloadWords + init.length }
      .cont { st with env := setVal st.env dst (.heapRef hid), heap := heap', metrics := m' }
  | .readField dst src idx =>
      match st.env src with
      | .heapRef hid =>
          match readHeapField st.heap hid idx with
          | .error k => .trap k
          | .ok v => .cont { st with env := setVal st.env dst (.imm v) }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .writeField target idx valVar =>
      match st.env target, st.env valVar with
      | .heapRef hid, .imm v =>
          match writeHeapField st.heap hid idx v with
          | .error k => .trap k
          | .ok heap' => .cont { st with heap := heap' }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .computeAdd dst a b =>
      match st.env a, st.env b with
      | .imm va, .imm vb => .cont { st with env := setVal st.env dst (.imm (va + vb)) }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .storeToGlobal src =>
      match st.env src with
      | .imm v => .cont { st with globals := st.globals ++ [.imm v] }
      | .heapRef hid =>
          match dupHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with heap := heap', globals := st.globals ++ [.heapRef hid], metrics := m' }
      | .uninit => .trap .uninitVar
      | .sretRef _ => .trap .escapingSretRef
  | .dupAgg dst src =>
      match st.env src with
      | .heapRef hid =>
          match dupHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with env := setVal st.env dst (.heapRef hid), heap := heap', metrics := m' }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .retAgg src =>
      match st.env src with
      | .heapRef hid => .returned hid st
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch

def execCalleeRefLoop (st : CalleeRefState) : List CalleeInstr → CalleeRefOutcome
  | [] => .trap .calleeDidNotReturn
  | ins :: rest =>
      match stepCalleeRef st ins with
      | .cont st' => execCalleeRefLoop st' rest
      | .returned hid st' => .returned hid st'.heap st'.globals st'.metrics
      | .trap k => .trap k

def execCalleeRef (heap : List HeapObj) (globals : List ObsVal) (metrics : CostMetrics)
    (prog : List CalleeInstr) : CalleeRefOutcome :=
  execCalleeRefLoop { env := fun _ => .uninit, heap := heap, globals := globals, metrics := metrics } prog

/-- State during Tier-3 caller-owned `sret` callee execution. -/
structure CalleeSretState where
  env : Var → Val
  slots : List SretSlot
  sretSid : SlotId
  slotInit : Bool
  globals : List ObsVal
  metrics : CostMetrics

inductive CalleeSretOutcome where
  | returned (sid : SlotId) (slots : List SretSlot) (globals : List ObsVal) (metrics : CostMetrics)
  | trap (k : TrapKind)
  deriving DecidableEq, Repr

inductive CalleeSretStep where
  | cont (st : CalleeSretState)
  | returned (sid : SlotId) (st : CalleeSretState)
  | trap (k : TrapKind)

def stepCalleeSret (st : CalleeSretState) (ins : CalleeInstr) : CalleeSretStep :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setVal st.env dst (.imm v) }
  | .allocRetAgg dst _ init =>
      if st.slotInit then .trap .invalidSretCall
      else
        let (sid, slots') := allocSretSlot st.slots init
        let m' := { st.metrics with
                      stackAllocs := st.metrics.stackAllocs + 1
                      payloadWords := st.metrics.payloadWords + init.length }
        .cont { st with env := setVal st.env dst (.sretRef sid)
                      , slots := slots'
                      , sretSid := sid
                      , slotInit := true
                      , metrics := m' }
  | .readField dst src idx =>
      match st.env src with
      | .sretRef sid =>
          match readSretField st.slots sid idx with
          | .error k => .trap k
          | .ok v => .cont { st with env := setVal st.env dst (.imm v) }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .writeField target idx valVar =>
      match st.env target, st.env valVar with
      | .sretRef sid, .imm v =>
          match writeSretField st.slots sid idx v with
          | .error k => .trap k
          | .ok slots' => .cont { st with slots := slots' }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .computeAdd dst a b =>
      match st.env a, st.env b with
      | .imm va, .imm vb => .cont { st with env := setVal st.env dst (.imm (va + vb)) }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .storeToGlobal src =>
      match st.env src with
      | .imm v => .cont { st with globals := st.globals ++ [.imm v] }
      | .sretRef _ => .trap .escapingSretRef
      | .uninit => .trap .uninitVar
      | .heapRef _ => .trap .typeMismatch
  | .dupAgg _ src =>
      match st.env src with
      | .sretRef _ => .trap .illegalSretDup
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .retAgg src =>
      match st.env src with
      | .sretRef sid => .returned sid st
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch

def execCalleeSretLoop (st : CalleeSretState) : List CalleeInstr → CalleeSretOutcome
  | [] => .trap .calleeDidNotReturn
  | ins :: rest =>
      match stepCalleeSret st ins with
      | .cont st' => execCalleeSretLoop st' rest
      | .returned sid st' => .returned sid st'.slots st'.globals st'.metrics
      | .trap k => .trap k

def execCalleeSret (slots : List SretSlot) (globals : List ObsVal) (metrics : CostMetrics)
    (prog : List CalleeInstr) : CalleeSretOutcome :=
  execCalleeSretLoop
    { env := fun _ => .uninit, slots := slots, sretSid := slots.length
    , slotInit := false, globals := globals, metrics := metrics }
    prog

/-! ### 3.4 Caller Execution: Reference Perceus vs. Tier-3 Caller-Owned `sret` -/

/-- Caller machine state for the Reference Perceus heap-boxed machine. -/
structure RefState where
  env : Var → Val
  heap : List HeapObj
  globals : List ObsVal
  metrics : CostMetrics

def RefState.empty : RefState :=
  { env := fun _ => .uninit, heap := [], globals := [], metrics := CostMetrics.zero }

inductive RefOutcome where
  | cont (st : RefState)
  | returned (v : ObsVal) (st : RefState)
  | trap (k : TrapKind)

def stepCallerRef (st : RefState) (ins : CallerInstr) : RefOutcome :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setVal st.env dst (.imm v) }
  | .callAgg dst _ calleeProg =>
      match execCalleeRef st.heap st.globals st.metrics calleeProg with
      | .trap k => .trap k
      | .returned hid heap' globals' metrics' =>
          .cont { env := setVal st.env dst (.heapRef hid)
                , heap := heap', globals := globals', metrics := metrics' }
  | .readField dst src idx =>
      match st.env src with
      | .heapRef hid =>
          match readHeapField st.heap hid idx with
          | .error k => .trap k
          | .ok v => .cont { st with env := setVal st.env dst (.imm v) }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .writeField target idx valVar =>
      match st.env target, st.env valVar with
      | .heapRef hid, .imm v =>
          match writeHeapField st.heap hid idx v with
          | .error k => .trap k
          | .ok heap' => .cont { st with heap := heap' }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .moveVar dst src =>
      match st.env src with
      | .uninit => .trap .uninitVar
      | v =>
          let env1 := setVal st.env src .uninit
          .cont { st with env := setVal env1 dst v }
  | .dupVar dst src =>
      match st.env src with
      | .heapRef hid =>
          match dupHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with env := setVal st.env dst (.heapRef hid), heap := heap', metrics := m' }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .dropVar src =>
      match st.env src with
      | .heapRef hid =>
          match dropHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with env := setVal st.env src .uninit, heap := heap', metrics := m' }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .storeToGlobal src =>
      match st.env src with
      | .imm v => .cont { st with globals := st.globals ++ [.imm v] }
      | .heapRef hid =>
          match dupHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with heap := heap', globals := st.globals ++ [.heapRef hid], metrics := m' }
      | .uninit => .trap .uninitVar
      | .sretRef _ => .trap .escapingSretRef
  | .computeAdd dst a b =>
      match st.env a, st.env b with
      | .imm va, .imm vb => .cont { st with env := setVal st.env dst (.imm (va + vb)) }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .retScalar src =>
      match st.env src with
      | .imm v => .returned (.imm v) st
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .retHandle src =>
      match st.env src with
      | .heapRef hid => .returned (.heapRef hid) st
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch

def execCallerRef (st : RefState) : List CallerInstr → RefOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepCallerRef st ins with
      | .cont st' => execCallerRef st' rest
      | .returned v st' => .returned v st'
      | .trap k => .trap k

/-- Caller machine state for the Tier-3 Caller-Owned `sret` Return Machine. -/
structure SretState where
  env : Var → Val
  heap : List HeapObj
  slots : List SretSlot
  globals : List ObsVal
  metrics : CostMetrics

def SretState.empty : SretState :=
  { env := fun _ => .uninit, heap := [], slots := [], globals := [], metrics := CostMetrics.zero }

inductive SretOutcome where
  | cont (st : SretState)
  | returned (v : ObsVal) (st : SretState)
  | trap (k : TrapKind)

def stepCallerSret (st : SretState) (ins : CallerInstr) : SretOutcome :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setVal st.env dst (.imm v) }
  | .callAgg dst cs calleeProg =>
      if canLowerTier3CallerSret cs then
        match execCalleeSret st.slots st.globals st.metrics calleeProg with
        | .trap k => .trap k
        | .returned sid slots' globals' metrics' =>
            .cont { st with env := setVal st.env dst (.sretRef sid)
                          , slots := slots', globals := globals', metrics := metrics' }
      else
        match execCalleeRef st.heap st.globals st.metrics calleeProg with
        | .trap k => .trap k
        | .returned hid heap' globals' metrics' =>
            .cont { st with env := setVal st.env dst (.heapRef hid)
                          , heap := heap', globals := globals', metrics := metrics' }
  | .readField dst src idx =>
      match st.env src with
      | .sretRef sid =>
          match readSretField st.slots sid idx with
          | .error k => .trap k
          | .ok v => .cont { st with env := setVal st.env dst (.imm v) }
      | .heapRef hid =>
          match readHeapField st.heap hid idx with
          | .error k => .trap k
          | .ok v => .cont { st with env := setVal st.env dst (.imm v) }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .writeField target idx valVar =>
      match st.env target, st.env valVar with
      | .sretRef sid, .imm v =>
          match writeSretField st.slots sid idx v with
          | .error k => .trap k
          | .ok slots' => .cont { st with slots := slots' }
      | .heapRef hid, .imm v =>
          match writeHeapField st.heap hid idx v with
          | .error k => .trap k
          | .ok heap' => .cont { st with heap := heap' }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .moveVar dst src =>
      match st.env src with
      | .uninit => .trap .uninitVar
      | v =>
          let env1 := setVal st.env src .uninit
          .cont { st with env := setVal env1 dst v }
  | .dupVar dst src =>
      match st.env src with
      | .heapRef hid =>
          match dupHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with env := setVal st.env dst (.heapRef hid), heap := heap', metrics := m' }
      | .sretRef _ => .trap .illegalSretDup
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .dropVar src =>
      match st.env src with
      | .sretRef sid =>
          match dropSretSlot st.slots sid with
          | .error k => .trap k
          | .ok slots' =>
              let m' := { st.metrics with elidedRcOps := st.metrics.elidedRcOps + 1 }
              .cont { st with env := setVal st.env src .uninit, slots := slots', metrics := m' }
      | .heapRef hid =>
          match dropHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with env := setVal st.env src .uninit, heap := heap', metrics := m' }
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .storeToGlobal src =>
      match st.env src with
      | .imm v => .cont { st with globals := st.globals ++ [.imm v] }
      | .heapRef hid =>
          match dupHeapObj st.heap hid with
          | .error k => .trap k
          | .ok heap' =>
              let m' := { st.metrics with rcOps := st.metrics.rcOps + 1 }
              .cont { st with heap := heap', globals := st.globals ++ [.heapRef hid], metrics := m' }
      | .sretRef _ => .trap .escapingSretRef
      | .uninit => .trap .uninitVar
  | .computeAdd dst a b =>
      match st.env a, st.env b with
      | .imm va, .imm vb => .cont { st with env := setVal st.env dst (.imm (va + vb)) }
      | .uninit, _ | _, .uninit => .trap .uninitVar
      | _, _ => .trap .typeMismatch
  | .retScalar src =>
      match st.env src with
      | .imm v => .returned (.imm v) st
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch
  | .retHandle src =>
      match st.env src with
      | .heapRef hid => .returned (.heapRef hid) st
      | .sretRef _ => .trap .danglingSretReturn
      | .uninit => .trap .uninitVar
      | _ => .trap .typeMismatch

def execCallerSret (st : SretState) : List CallerInstr → SretOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepCallerSret st ins with
      | .cont st' => execCallerSret st' rest
      | .returned v st' => .returned v st'
      | .trap k => .trap k

/-- Unchecked aliasing variant of `stepCallerSret` that silently aliases `sretRef` on `dupVar`
    (used ONLY in Negative Control CE5 to prove silent aliasing causes `.useAfterFree`). -/
def stepCallerSretUnsafeAlias (st : SretState) (ins : CallerInstr) : SretOutcome :=
  match ins with
  | .dupVar dst src =>
      match st.env src with
      | .sretRef sid => .cont { st with env := setVal st.env dst (.sretRef sid) }
      | _ => stepCallerSret st ins
  | _ => stepCallerSret st ins

def execCallerSretUnsafeAlias (st : SretState) : List CallerInstr → SretOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepCallerSretUnsafeAlias st ins with
      | .cont st' => execCallerSretUnsafeAlias st' rest
      | .returned v st' => .returned v st'
      | .trap k => .trap k

/-- Minimal model of a 5-word struct transformer `out[0] := 999; out[1] := inp[0] + 1`
    comparing reference fresh allocation (non-aliasing) against an aliased `sret` slot
    where `out` aliases `inp` (violating `sretSlotDisjoint = true`, used in CE6). -/
def runDisjointRefTransform (inp : List Int) : List Int :=
  match listGet? inp 0 with
  | some x0 => [999, x0 + 1, 0, 0, 0]
  | none => [0, 0, 0, 0, 0]

def runAliasedSretTransform (sharedSlot : List Int) : List Int :=
  let afterWrite0 := match listSet? sharedSlot 0 999 with | some s => s | none => sharedSlot
  let clobberedX0 := match listGet? afterWrite0 0 with | some v => v | none => 0
  match listSet? afterWrite0 1 (clobberedX0 + 1) with | some s => s | none => afterWrite0

/-! ## Section 4: Callee Value Equivalence, Caller Bisimulation & Zero-Heap Soundness -/

/-! ### 4.1 Callee Exact Value Equivalence & Zero-Heap Proof -/

/-- Simulation relation between reference heap-boxed callee state and caller-owned `sret` callee state. -/
structure CalleeSimRel (abs : CalleeAbsState) (rSt : CalleeRefState) (sSt : CalleeSretState)
    (heap0 : List HeapObj) (slots0 : List SretSlot)
    (rGlob0 sGlob0 : List ObsVal) (sM0 : CostMetrics) : Prop where
  wf : CalleeAbsWF abs
  globalsExt : ∃ newScalars : List Int,
      rSt.globals = rGlob0 ++ newScalars.map ObsVal.imm ∧
      sSt.globals = sGlob0 ++ newScalars.map ObsVal.imm
  slotInitEq : sSt.slotInit = abs.allocated
  notAllocMem : abs.allocated = false →
      rSt.heap = heap0 ∧ sSt.slots = slots0
  allocMem : abs.allocated = true →
      rSt.heap.length = heap0.length + 1 ∧
      sSt.slots.length = slots0.length + 1 ∧
      sSt.sretSid = slots0.length ∧
      (∀ i, i < heap0.length → listGet? rSt.heap i = listGet? heap0 i) ∧
      (∀ i, i < slots0.length → listGet? sSt.slots i = listGet? slots0 i) ∧
      (∃ fields,
        listGet? rSt.heap heap0.length = some { rc := 1, fields := fields } ∧
        listGet? sSt.slots slots0.length = some { alive := true, fields := fields } ∧
        fields.length = abs.retWords)
  varRel : ∀ v,
    match abs.vars v with
    | .uninit => rSt.env v = .uninit ∧ sSt.env v = .uninit
    | .scalar => ∃ n, rSt.env v = .imm n ∧ sSt.env v = .imm n
    | .retCand _ => rSt.env v = .heapRef heap0.length ∧ sSt.env v = .sretRef slots0.length
  sretZeroHeapDelta : sSt.metrics.heapAllocs = sM0.heapAllocs
  sretZeroHeaderDelta : sSt.metrics.headerWords = sM0.headerWords
  sretZeroRcDelta : sSt.metrics.rcOps = sM0.rcOps

private theorem calleeSimRel_init (heap0 : List HeapObj) (slots0 : List SretSlot)
    (rGlob0 sGlob0 : List ObsVal) (rM sM : CostMetrics) :
    CalleeSimRel CalleeAbsState.empty
      { env := fun _ => .uninit, heap := heap0, globals := rGlob0, metrics := rM }
      { env := fun _ => .uninit, slots := slots0, sretSid := slots0.length
      , slotInit := false, globals := sGlob0, metrics := sM }
      heap0 slots0 rGlob0 sGlob0 sM :=
  { wf := calleeAbsWF_empty
  , globalsExt := ⟨[], by simp, by simp⟩
  , slotInitEq := rfl
  , notAllocMem := fun _ => ⟨rfl, rfl⟩
  , allocMem := (fun h => by cases h)
  , varRel := fun _ => ⟨rfl, rfl⟩
  , sretZeroHeapDelta := rfl
  , sretZeroHeaderDelta := rfl
  , sretZeroRcDelta := rfl }

/-- Callee step simulation: every verified callee instruction preserves `CalleeSimRel`,
    produces identical values/traps, and adds ZERO heap allocations or RC ops in `sret`. -/
theorem callee_step_sim {expectedWords : Nat} {abs abs' : CalleeAbsState}
    {heap0 : List HeapObj} {slots0 : List SretSlot}
    {rGlob0 sGlob0 : List ObsVal} {sM0 : CostMetrics}
    {rSt : CalleeRefState} {sSt : CalleeSretState} {ins : CalleeInstr}
    (hsim : CalleeSimRel abs rSt sSt heap0 slots0 rGlob0 sGlob0 sM0)
    (hchk : checkCalleeInstr expectedWords abs ins = some abs') :
    match stepCalleeRef rSt ins, stepCalleeSret sSt ins with
    | .cont rSt', .cont sSt' =>
        CalleeSimRel abs' rSt' sSt' heap0 slots0 rGlob0 sGlob0 sM0
    | .returned hid rSt', .returned sid sSt' =>
        hid = heap0.length ∧
        sid = slots0.length ∧
        rSt'.heap.length = heap0.length + 1 ∧
        sSt'.slots.length = slots0.length + 1 ∧
        (∃ newScalars : List Int,
          rSt'.globals = rGlob0 ++ newScalars.map ObsVal.imm ∧
          sSt'.globals = sGlob0 ++ newScalars.map ObsVal.imm) ∧
        (∀ i, i < heap0.length → listGet? rSt'.heap i = listGet? heap0 i) ∧
        (∀ i, i < slots0.length → listGet? sSt'.slots i = listGet? slots0 i) ∧
        (∃ fields,
          listGet? rSt'.heap hid = some { rc := 1, fields := fields } ∧
          listGet? sSt'.slots sid = some { alive := true, fields := fields } ∧
          fields.length = expectedWords) ∧
        sSt'.metrics.heapAllocs = sM0.heapAllocs ∧
        sSt'.metrics.headerWords = sM0.headerWords ∧
        sSt'.metrics.rcOps = sM0.rcOps
    | .trap kr, .trap ks => kr = ks
    | _, _ => False := by
  simp only [checkCalleeInstr] at hchk
  split at hchk
  · contradiction
  · cases ins with
    | constInt dst v =>
        simp only at hchk
        split at hchk
        · contradiction
        · cases hchk
          simp only [stepCalleeRef, stepCalleeSret]
          refine { wf := ?_, globalsExt := hsim.globalsExt, slotInitEq := hsim.slotInitEq
                 , notAllocMem := hsim.notAllocMem, allocMem := hsim.allocMem, varRel := ?_
                 , sretZeroHeapDelta := hsim.sretZeroHeapDelta
                 , sretZeroHeaderDelta := hsim.sretZeroHeaderDelta
                 , sretZeroRcDelta := hsim.sretZeroRcDelta }
          · refine ⟨?_, ?_⟩
            · intro x w hx; dsimp only at hx
              by_cases hxd : x = dst
              · subst hxd; rw [setCalleeAbsVar_eq] at hx; cases hx
              · rw [setCalleeAbsVar_ne _ _ _ _ hxd] at hx; exact hsim.wf.onlyAfterAlloc x w hx
            · intro v1 v2 w1 w2 h1 h2; dsimp only at h1 h2
              by_cases hv1 : v1 = dst
              · subst hv1; rw [setCalleeAbsVar_eq] at h1; cases h1
              · by_cases hv2 : v2 = dst
                · subst hv2; rw [setCalleeAbsVar_eq] at h2; cases h2
                · rw [setCalleeAbsVar_ne _ _ _ _ hv1] at h1
                  rw [setCalleeAbsVar_ne _ _ _ _ hv2] at h2
                  exact hsim.wf.uniqueRetCand v1 v2 w1 w2 h1 h2
          · intro x; dsimp only
            by_cases hxd : x = dst
            · subst hxd; rw [setCalleeAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨v, rfl, rfl⟩
            · rw [setCalleeAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
              exact hsim.varRel x
    | allocRetAgg dst prof init =>
        simp only at hchk
        split at hchk
        · contradiction
        · rename_i hNotAlloc
          have hAllocF : abs.allocated = false := by cases hA : abs.allocated <;> simp_all
          split at hchk
          · contradiction
          · split at hchk
            · contradiction
            · split at hchk
              · contradiction
              · split at hchk
                · contradiction
                · rename_i _ _ _ hLenEq
                  have hInitLen : init.length = prof.layout.wordCount := by
                    simp [bne_iff_ne] at hLenEq; exact hLenEq
                  cases hchk
                  have hSlotInitF : sSt.slotInit = false := by rw [hsim.slotInitEq, hAllocF]
                  have ⟨hHeapEq, hSlotsEq⟩ := hsim.notAllocMem hAllocF
                  simp only [stepCalleeRef, stepCalleeSret, hSlotInitF, Bool.false_eq_true, ↓reduceIte,
                             allocHeapObj, allocSretSlot, hHeapEq, hSlotsEq]
                  refine { wf := ?_, globalsExt := hsim.globalsExt, slotInitEq := rfl
                         , notAllocMem := (fun h => by cases h), allocMem := ?_, varRel := ?_
                         , sretZeroHeapDelta := hsim.sretZeroHeapDelta
                         , sretZeroHeaderDelta := hsim.sretZeroHeaderDelta
                         , sretZeroRcDelta := hsim.sretZeroRcDelta }
                  · refine ⟨?_, ?_⟩
                    · intro x w hx; dsimp only at hx
                      by_cases hxd : x = dst
                      · subst hxd; rw [setCalleeAbsVar_eq] at hx; cases hx; exact ⟨rfl, rfl⟩
                      · rw [setCalleeAbsVar_ne _ _ _ _ hxd] at hx
                        have hA := (hsim.wf.onlyAfterAlloc x w hx).1; rw [hAllocF] at hA; cases hA
                    · intro v1 v2 w1 w2 h1 h2; dsimp only at h1 h2
                      by_cases hv1 : v1 = dst
                      · by_cases hv2 : v2 = dst
                        · exact hv1.trans hv2.symm
                        · rw [setCalleeAbsVar_ne _ _ _ _ hv2] at h2
                          have hA := (hsim.wf.onlyAfterAlloc v2 w2 h2).1; rw [hAllocF] at hA; cases hA
                      · rw [setCalleeAbsVar_ne _ _ _ _ hv1] at h1
                        have hA := (hsim.wf.onlyAfterAlloc v1 w1 h1).1; rw [hAllocF] at hA; cases hA
                  · intro _
                    refine ⟨by simp, by simp, rfl,
                            fun i hi => listGet?_append_left heap0 _ i hi,
                            fun i hi => listGet?_append_left slots0 _ i hi,
                            ⟨init, listGet?_append_right_zero heap0 _ [],
                             listGet?_append_right_zero slots0 _ [], hInitLen⟩⟩
                  · intro x; dsimp only
                    by_cases hxd : x = dst
                    · subst hxd; rw [setCalleeAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨rfl, rfl⟩
                    · rw [setCalleeAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                      exact hsim.varRel x
    | readField dst src idx =>
        simp only at hchk
        split at hchk
        · contradiction
        · cases hsrc : abs.vars src with
          | retCand w =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have ⟨hAllocT, _⟩ := hsim.wf.onlyAfterAlloc src w hsrc
              have ⟨_, _, _, _, _, fields, hH, hS, _⟩ := hsim.allocMem hAllocT
              have hvr := hsim.varRel src; rw [hsrc] at hvr
              simp only [stepCalleeRef, stepCalleeSret, hvr.1, hvr.2,
                         readHeapField, readSretField, hH, hS]
              cases listGet? fields idx with
              | none => simp
              | some val =>
                  simp only
                  refine { wf := ?_, globalsExt := hsim.globalsExt, slotInitEq := hsim.slotInitEq
                         , notAllocMem := hsim.notAllocMem, allocMem := hsim.allocMem, varRel := ?_
                         , sretZeroHeapDelta := hsim.sretZeroHeapDelta
                         , sretZeroHeaderDelta := hsim.sretZeroHeaderDelta
                         , sretZeroRcDelta := hsim.sretZeroRcDelta }
                  · refine ⟨?_, ?_⟩
                    · intro x wx hx; dsimp only at hx
                      by_cases hxd : x = dst
                      · subst hxd; rw [setCalleeAbsVar_eq] at hx; cases hx
                      · rw [setCalleeAbsVar_ne _ _ _ _ hxd] at hx; exact hsim.wf.onlyAfterAlloc x wx hx
                    · intro v1 v2 w1 w2 h1 h2; dsimp only at h1 h2
                      by_cases hv1 : v1 = dst
                      · subst hv1; rw [setCalleeAbsVar_eq] at h1; cases h1
                      · by_cases hv2 : v2 = dst
                        · subst hv2; rw [setCalleeAbsVar_eq] at h2; cases h2
                        · rw [setCalleeAbsVar_ne _ _ _ _ hv1] at h1
                          rw [setCalleeAbsVar_ne _ _ _ _ hv2] at h2
                          exact hsim.wf.uniqueRetCand v1 v2 w1 w2 h1 h2
                  · intro x; dsimp only
                    by_cases hxd : x = dst
                    · subst hxd; rw [setCalleeAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨val, rfl, rfl⟩
                    · rw [setCalleeAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                      exact hsim.varRel x
          | uninit => rw [hsrc] at hchk; simp at hchk
          | scalar => rw [hsrc] at hchk; simp at hchk
    | writeField target idx valVar =>
        simp only at hchk
        cases hT : abs.vars target with
        | retCand w =>
            cases hV : abs.vars valVar with
            | scalar =>
                rw [hT, hV] at hchk; simp at hchk; cases hchk
                have ⟨hAllocT, _⟩ := hsim.wf.onlyAfterAlloc target w hT
                have ⟨hHLen, hSLen, hSid, hHPre, hSPre, fields, hH, hS, hFLen⟩ := hsim.allocMem hAllocT
                have hvrT := hsim.varRel target; rw [hT] at hvrT
                have hvrV := hsim.varRel valVar; rw [hV] at hvrV
                rcases hvrV with ⟨val, hrV, hsV⟩
                simp only [stepCalleeRef, stepCalleeSret, hvrT.1, hvrT.2, hrV, hsV,
                           writeHeapField, writeSretField, hH, hS]
                cases hSetF : listSet? fields idx val with
                | none => simp
                | some fs' =>
                    simp only
                    obtain ⟨heap', hSetH⟩ := listSet?_exists rSt.heap heap0.length { rc := 1, fields := fs' } (by omega)
                    obtain ⟨slots', hSetS⟩ := listSet?_exists sSt.slots slots0.length { alive := true, fields := fs' } (by omega)
                    simp only [hSetH, hSetS]
                    exact { wf := hsim.wf, globalsExt := hsim.globalsExt, slotInitEq := hsim.slotInitEq
                          , notAllocMem := (fun h => by rw [hAllocT] at h; cases h)
                          , allocMem := fun _ =>
                              ⟨by rw [listSet?_length hSetH, hHLen],
                               by rw [listSet?_length hSetS, hSLen],
                               hSid,
                               fun i hi => by rw [listGet?_listSet?_ne hSetH (by omega)]; exact hHPre i hi,
                               fun i hi => by rw [listGet?_listSet?_ne hSetS (by omega)]; exact hSPre i hi,
                               ⟨fs', listGet?_listSet?_eq hSetH,
                                listGet?_listSet?_eq hSetS,
                                by rw [listSet?_length hSetF, hFLen]⟩⟩
                          , varRel := hsim.varRel
                          , sretZeroHeapDelta := hsim.sretZeroHeapDelta
                          , sretZeroHeaderDelta := hsim.sretZeroHeaderDelta
                          , sretZeroRcDelta := hsim.sretZeroRcDelta }
            | uninit => rw [hT, hV] at hchk; simp at hchk
            | retCand _ => rw [hT, hV] at hchk; simp at hchk
        | uninit => rw [hT] at hchk; simp at hchk
        | scalar => rw [hT] at hchk; simp at hchk
    | computeAdd dst a b =>
        simp only at hchk
        split at hchk
        · contradiction
        · cases ha : abs.vars a with
          | scalar =>
              cases hb : abs.vars b with
              | scalar =>
                  rw [ha, hb] at hchk; simp at hchk; cases hchk
                  have hva := hsim.varRel a; rw [ha] at hva; rcases hva with ⟨va, hra, hsa⟩
                  have hvb := hsim.varRel b; rw [hb] at hvb; rcases hvb with ⟨vb, hrb, hsb⟩
                  simp only [stepCalleeRef, stepCalleeSret, hra, hsa, hrb, hsb]
                  refine { wf := ?_, globalsExt := hsim.globalsExt, slotInitEq := hsim.slotInitEq
                         , notAllocMem := hsim.notAllocMem, allocMem := hsim.allocMem, varRel := ?_
                         , sretZeroHeapDelta := hsim.sretZeroHeapDelta
                         , sretZeroHeaderDelta := hsim.sretZeroHeaderDelta
                         , sretZeroRcDelta := hsim.sretZeroRcDelta }
                  · refine ⟨?_, ?_⟩
                    · intro x w hx; dsimp only at hx
                      by_cases hxd : x = dst
                      · subst hxd; rw [setCalleeAbsVar_eq] at hx; cases hx
                      · rw [setCalleeAbsVar_ne _ _ _ _ hxd] at hx; exact hsim.wf.onlyAfterAlloc x w hx
                    · intro v1 v2 w1 w2 h1 h2; dsimp only at h1 h2
                      by_cases hv1 : v1 = dst
                      · subst hv1; rw [setCalleeAbsVar_eq] at h1; cases h1
                      · by_cases hv2 : v2 = dst
                        · subst hv2; rw [setCalleeAbsVar_eq] at h2; cases h2
                        · rw [setCalleeAbsVar_ne _ _ _ _ hv1] at h1
                          rw [setCalleeAbsVar_ne _ _ _ _ hv2] at h2
                          exact hsim.wf.uniqueRetCand v1 v2 w1 w2 h1 h2
                  · intro x; dsimp only
                    by_cases hxd : x = dst
                    · subst hxd; rw [setCalleeAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨va + vb, rfl, rfl⟩
                    · rw [setCalleeAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                      exact hsim.varRel x
              | uninit => rw [ha, hb] at hchk; simp at hchk
              | retCand _ => rw [ha, hb] at hchk; simp at hchk
          | uninit => rw [ha] at hchk; simp at hchk
          | retCand _ => rw [ha] at hchk; simp at hchk
    | storeToGlobal src =>
        simp only at hchk
        cases hsrc : abs.vars src with
        | scalar =>
            rw [hsrc] at hchk; simp at hchk; cases hchk
            have hvs := hsim.varRel src; rw [hsrc] at hvs; rcases hvs with ⟨v, hrv, hsv⟩
            simp only [stepCalleeRef, stepCalleeSret, hrv, hsv]
            obtain ⟨ns, hrg, hsg⟩ := hsim.globalsExt
            exact { wf := hsim.wf
                  , globalsExt := ⟨ns ++ [v], by simp [hrg, List.append_assoc], by simp [hsg, List.append_assoc]⟩
                  , slotInitEq := hsim.slotInitEq
                  , notAllocMem := hsim.notAllocMem
                  , allocMem := hsim.allocMem
                  , varRel := hsim.varRel
                  , sretZeroHeapDelta := hsim.sretZeroHeapDelta
                  , sretZeroHeaderDelta := hsim.sretZeroHeaderDelta
                  , sretZeroRcDelta := hsim.sretZeroRcDelta }
        | uninit => rw [hsrc] at hchk; simp at hchk
        | retCand _ => rw [hsrc] at hchk; simp at hchk
    | dupAgg _ _ =>
        simp at hchk
    | retAgg src =>
        simp only at hchk
        cases hsrc : abs.vars src with
        | retCand w =>
            rw [hsrc] at hchk; simp only at hchk
            split at hchk
            · rename_i hweq
              have hw : w = expectedWords := by simp at hweq; exact hweq
              cases hchk
              have ⟨hAllocT, hwRet⟩ := hsim.wf.onlyAfterAlloc src w hsrc
              have ⟨hHLen, hSLen, _, hHPre, hSPre, fields, hH, hS, hFLen⟩ := hsim.allocMem hAllocT
              have hvr := hsim.varRel src; rw [hsrc] at hvr
              simp only [stepCalleeRef, stepCalleeSret, hvr.1, hvr.2]
              refine ⟨trivial, trivial, hHLen, hSLen, hsim.globalsExt, hHPre, hSPre,
                      ⟨fields, hH, hS, by omega⟩,
                      hsim.sretZeroHeapDelta, hsim.sretZeroHeaderDelta, hsim.sretZeroRcDelta⟩
            · contradiction
        | uninit => rw [hsrc] at hchk; simp at hchk
        | scalar => rw [hsrc] at hchk; simp at hchk

private theorem callee_loop_sim {expectedWords : Nat} {abs abs' : CalleeAbsState}
    {heap0 : List HeapObj} {slots0 : List SretSlot}
    {rGlob0 sGlob0 : List ObsVal} {sM0 : CostMetrics}
    {rSt : CalleeRefState} {sSt : CalleeSretState} :
    ∀ {prog : List CalleeInstr},
      CalleeSimRel abs rSt sSt heap0 slots0 rGlob0 sGlob0 sM0 →
      checkCalleeLoop expectedWords abs prog = some abs' →
      match execCalleeRefLoop rSt prog, execCalleeSretLoop sSt prog with
      | .returned hid heap' globals' _, .returned sid slots' globalsS' metricsS' =>
          hid = heap0.length ∧
          sid = slots0.length ∧
          heap'.length = heap0.length + 1 ∧
          slots'.length = slots0.length + 1 ∧
          (∃ newScalars : List Int,
            globals' = rGlob0 ++ newScalars.map ObsVal.imm ∧
            globalsS' = sGlob0 ++ newScalars.map ObsVal.imm) ∧
          (∀ i, i < heap0.length → listGet? heap' i = listGet? heap0 i) ∧
          (∀ i, i < slots0.length → listGet? slots' i = listGet? slots0 i) ∧
          (∃ fields,
            listGet? heap' hid = some { rc := 1, fields := fields } ∧
            listGet? slots' sid = some { alive := true, fields := fields } ∧
            fields.length = expectedWords) ∧
          metricsS'.heapAllocs = sM0.heapAllocs ∧
          metricsS'.headerWords = sM0.headerWords ∧
          metricsS'.rcOps = sM0.rcOps
      | .trap kr, .trap ks => kr = ks
      | _, _ => False
  | [], _, hchk => by
      simp only [checkCalleeLoop] at hchk
      split at hchk
      · simp [execCalleeRefLoop, execCalleeSretLoop]
      · contradiction
  | ins :: rest, hsim, hchk => by
      simp only [checkCalleeLoop] at hchk
      cases hstep : checkCalleeInstr expectedWords abs ins with
      | none => rw [hstep] at hchk; cases hchk
      | some absMid =>
          rw [hstep] at hchk
          have hStepSim := callee_step_sim hsim hstep
          simp only [execCalleeRefLoop, execCalleeSretLoop]
          cases hr : stepCalleeRef rSt ins with
          | cont rSt' =>
              cases hs : stepCalleeSret sSt ins with
              | cont sSt' =>
                  simp only [hr, hs] at hStepSim
                  exact callee_loop_sim hStepSim hchk
              | returned _ _ => simp only [hr, hs] at hStepSim
              | trap _ => simp only [hr, hs] at hStepSim
          | returned _ _ =>
              cases hs : stepCalleeSret sSt ins with
              | cont _ => simp only [hr, hs] at hStepSim
              | returned _ _ => simp only [hr, hs] at hStepSim; exact hStepSim
              | trap _ => simp only [hr, hs] at hStepSim
          | trap _ =>
              cases hs : stepCalleeSret sSt ins with
              | cont _ => simp only [hr, hs] at hStepSim
              | returned _ _ => simp only [hr, hs] at hStepSim
              | trap _ => simp only [hr, hs] at hStepSim; exact hStepSim

/-- **Callee Exact Value Equivalence & Zero-Heap Allocation Theorem**:
    For any callee body verified by `checkCalleeE1 expectedWords prog = true`,
    executing it with a caller-owned `sret` slot produces the EXACT same payload
    fields word-for-word, identical appended globals, identical traps, preserves
    all existing heap/stack memory, and performs ZERO heap allocations, ZERO RC
    header words, and ZERO RC ops! -/
theorem callee_sret_exact_value_equiv {expectedWords : Nat}
    {heap0 : List HeapObj} {slots0 : List SretSlot}
    {rGlob0 sGlob0 : List ObsVal} {rM sM : CostMetrics} {prog : List CalleeInstr}
    (hchk : checkCalleeE1 expectedWords prog = true) :
    match execCalleeRef heap0 rGlob0 rM prog, execCalleeSret slots0 sGlob0 sM prog with
    | .returned hid heap' globals' _, .returned sid slots' globalsS' metricsS' =>
        hid = heap0.length ∧
        sid = slots0.length ∧
        heap'.length = heap0.length + 1 ∧
        slots'.length = slots0.length + 1 ∧
        (∃ newScalars : List Int,
          globals' = rGlob0 ++ newScalars.map ObsVal.imm ∧
          globalsS' = sGlob0 ++ newScalars.map ObsVal.imm) ∧
        (∀ i, i < heap0.length → listGet? heap' i = listGet? heap0 i) ∧
        (∀ i, i < slots0.length → listGet? slots' i = listGet? slots0 i) ∧
        (∃ fields,
          listGet? heap' hid = some { rc := 1, fields := fields } ∧
          listGet? slots' sid = some { alive := true, fields := fields } ∧
          fields.length = expectedWords) ∧
        metricsS'.heapAllocs = sM.heapAllocs ∧
        metricsS'.headerWords = sM.headerWords ∧
        metricsS'.rcOps = sM.rcOps
    | .trap kr, .trap ks => kr = ks
    | _, _ => False := by
  unfold checkCalleeE1 at hchk
  cases hloop : checkCalleeLoop expectedWords CalleeAbsState.empty prog with
  | none => rw [hloop] at hchk; cases hchk
  | some _ =>
      exact callee_loop_sim (calleeSimRel_init heap0 slots0 rGlob0 sGlob0 rM sM) hloop

/-! ### 4.2 Heap-Shift Parametricity for Fallback Heap-Boxed Calls -/

/-- Relation between two `CalleeRefState`s executing the same fallback heap-boxed callee
    on top of different existing heap prefixes `rHeap0` and `sHeap0`. -/
structure CalleeHeapShiftRel (rHeap0 sHeap0 : List HeapObj)
    (rGlob0 sGlob0 : List ObsVal) (rSt sSt : CalleeRefState)
    (deltaHeap : List HeapObj) (deltaGlobals : List ObsVal) : Prop where
  rHeapEq : rSt.heap = rHeap0 ++ deltaHeap
  sHeapEq : sSt.heap = sHeap0 ++ deltaHeap
  deltaGlobalsBounded : ∀ g : ObsVal, g ∈ deltaGlobals →
      match g with
      | .imm _ => True
      | .heapRef k => k < deltaHeap.length
  rGlobEq : rSt.globals = rGlob0 ++ deltaGlobals.map (mapObsVal (fun k => rHeap0.length + k))
  sGlobEq : sSt.globals = sGlob0 ++ deltaGlobals.map (mapObsVal (fun k => sHeap0.length + k))
  envRel : ∀ v,
    match sSt.env v with
    | .uninit => rSt.env v = .uninit
    | .imm n => rSt.env v = .imm n
    | .heapRef h => ∃ k, k < deltaHeap.length ∧ h = sHeap0.length + k ∧ rSt.env v = .heapRef (rHeap0.length + k)
    | .sretRef _ => False

private theorem readHeapField_append_right (base delta : List HeapObj) (k idx : Nat) :
    readHeapField (base ++ delta) (base.length + k) idx = readHeapField delta k idx := by
  simp [readHeapField, listGet?_append_right]

private theorem writeHeapField_append_right (base delta : List HeapObj) (k idx : Nat) (v : Int) :
    writeHeapField (base ++ delta) (base.length + k) idx v =
      (writeHeapField delta k idx v).map (fun d' => base ++ d') := by
  unfold writeHeapField
  rw [listGet?_append_right]
  cases listGet? delta k with
  | none => rfl
  | some obj =>
      dsimp only
      split
      · rfl
      · cases listSet? obj.fields idx v with
        | none => rfl
        | some fs' =>
            dsimp only
            rw [listSet?_append_right]
            cases listSet? delta k { obj with fields := fs' } <;> rfl

private theorem dupHeapObj_append_right (base delta : List HeapObj) (k : Nat) :
    dupHeapObj (base ++ delta) (base.length + k) =
      (dupHeapObj delta k).map (fun d' => base ++ d') := by
  unfold dupHeapObj
  rw [listGet?_append_right]
  cases listGet? delta k with
  | none => rfl
  | some obj =>
      dsimp only
      split
      · rfl
      · rw [listSet?_append_right]
        cases listSet? delta k { obj with rc := obj.rc + 1 } <;> rfl

private theorem callee_heapShift_step {rHeap0 sHeap0 : List HeapObj}
    {rGlob0 sGlob0 : List ObsVal} {rSt sSt : CalleeRefState}
    {deltaHeap : List HeapObj} {deltaGlobals : List ObsVal} {ins : CalleeInstr}
    (hrel : CalleeHeapShiftRel rHeap0 sHeap0 rGlob0 sGlob0 rSt sSt deltaHeap deltaGlobals) :
    match stepCalleeRef rSt ins, stepCalleeRef sSt ins with
    | .cont rSt', .cont sSt' =>
        ∃ dH' dG', CalleeHeapShiftRel rHeap0 sHeap0 rGlob0 sGlob0 rSt' sSt' dH' dG'
    | .returned hr rSt', .returned hs sSt' =>
        ∃ (dH : List HeapObj) (dG : List ObsVal) (k : Nat),
          k < dH.length ∧
          hr = rHeap0.length + k ∧
          hs = sHeap0.length + k ∧
          rSt'.heap = rHeap0 ++ dH ∧
          sSt'.heap = sHeap0 ++ dH ∧
          (∀ g : ObsVal, g ∈ dG → match g with | .imm _ => True | .heapRef j => j < dH.length) ∧
          rSt'.globals = rGlob0 ++ dG.map (mapObsVal (fun j => rHeap0.length + j)) ∧
          sSt'.globals = sGlob0 ++ dG.map (mapObsVal (fun j => sHeap0.length + j))
    | .trap kr, .trap ks => kr = ks
    | _, _ => False := by
  cases ins with
  | constInt dst v =>
      simp only [stepCalleeRef]
      refine ⟨deltaHeap, deltaGlobals,
              hrel.rHeapEq, hrel.sHeapEq, hrel.deltaGlobalsBounded, hrel.rGlobEq, hrel.sGlobEq, ?_⟩
      intro x
      by_cases hxd : x = dst
      · subst hxd; simp [setVal_eq]
      · simp only [setVal_ne _ _ _ _ hxd]; exact hrel.envRel x
  | allocRetAgg dst _ init =>
      simp only [stepCalleeRef, allocHeapObj, hrel.rHeapEq, hrel.sHeapEq,
                 List.length_append, List.append_assoc]
      refine ⟨deltaHeap ++ [{ rc := 1, fields := init }], deltaGlobals,
              rfl, rfl, ?_, hrel.rGlobEq, hrel.sGlobEq, ?_⟩
      · intro g hg
        have hb := hrel.deltaGlobalsBounded g hg
        cases g with
        | imm _ => trivial
        | heapRef j => dsimp only at hb ⊢; exact Nat.lt_trans hb (by simp)
      · intro x
        by_cases hxd : x = dst
        · subst hxd; simp only [setVal_eq]
          exact ⟨deltaHeap.length, by simp, rfl, rfl⟩
        · simp only [setVal_ne _ _ _ _ hxd]
          have h := hrel.envRel x
          cases hsx : sSt.env x with
          | uninit => rw [hsx] at h; exact h
          | imm n => rw [hsx] at h; exact h
          | heapRef hid =>
              rw [hsx] at h
              obtain ⟨k, hlt, hh, hr⟩ := h
              exact ⟨k, by simp; omega, hh, hr⟩
          | sretRef _ => rw [hsx] at h; exact False.elim h
  | readField dst src idx =>
      have hsrc := hrel.envRel src
      cases hsx : sSt.env src with
      | uninit => rw [hsx] at hsrc; simp [stepCalleeRef, hsx, hsrc]
      | imm n => rw [hsx] at hsrc; simp [stepCalleeRef, hsx, hsrc]
      | sretRef _ => rw [hsx] at hsrc; exact False.elim hsrc
      | heapRef hid =>
          rw [hsx] at hsrc
          obtain ⟨k, _, hh, hr⟩ := hsrc
          simp only [stepCalleeRef, hsx, hr, hh, hrel.rHeapEq, hrel.sHeapEq,
                     readHeapField_append_right]
          cases readHeapField deltaHeap k idx with
          | error e => simp
          | ok val =>
              simp only
              refine ⟨deltaHeap, deltaGlobals,
                      rfl, rfl, hrel.deltaGlobalsBounded, hrel.rGlobEq, hrel.sGlobEq, ?_⟩
              intro x
              by_cases hxd : x = dst
              · subst hxd; simp [setVal_eq]
              · simp only [setVal_ne _ _ _ _ hxd]; exact hrel.envRel x
  | writeField target idx valVar =>
      have ht := hrel.envRel target
      have hv := hrel.envRel valVar
      cases hst : sSt.env target with
      | uninit => rw [hst] at ht; simp [stepCalleeRef, hst, ht]
      | imm _ =>
          rw [hst] at ht
          cases hsv : sSt.env valVar with
          | uninit => rw [hsv] at hv; simp [stepCalleeRef, hst, ht, hsv, hv]
          | imm _ => rw [hsv] at hv; simp [stepCalleeRef, hst, ht, hsv, hv]
          | heapRef _ =>
              rw [hsv] at hv; obtain ⟨_, _, _, hr⟩ := hv
              simp [stepCalleeRef, hst, ht, hsv, hr]
          | sretRef _ => rw [hsv] at hv; exact False.elim hv
      | sretRef _ => rw [hst] at ht; exact False.elim ht
      | heapRef hid =>
          rw [hst] at ht; obtain ⟨k, _, hh, hr⟩ := ht
          cases hsv : sSt.env valVar with
          | uninit => rw [hsv] at hv; simp [stepCalleeRef, hst, hr, hsv, hv]
          | heapRef _ =>
              rw [hsv] at hv; obtain ⟨_, _, _, hrv⟩ := hv
              simp [stepCalleeRef, hst, hr, hsv, hrv]
          | sretRef _ => rw [hsv] at hv; exact False.elim hv
          | imm val =>
              rw [hsv] at hv
              simp only [stepCalleeRef, hst, hr, hh, hsv, hv, hrel.rHeapEq, hrel.sHeapEq,
                         writeHeapField_append_right]
              cases hw : writeHeapField deltaHeap k idx val with
              | error e => simp [Except.map]
              | ok d' =>
                  simp only [Except.map]
                  have hdLen : d'.length = deltaHeap.length := by
                    unfold writeHeapField at hw
                    cases h1 : listGet? deltaHeap k with
                    | none => rw [h1] at hw; cases hw
                    | some obj =>
                        rw [h1] at hw; dsimp only at hw
                        split at hw
                        · cases hw
                        · cases h2 : listSet? obj.fields idx val with
                          | none => rw [h2] at hw; cases hw
                          | some fs' =>
                              rw [h2] at hw; dsimp only at hw
                              cases h3 : listSet? deltaHeap k { obj with fields := fs' } with
                              | none => rw [h3] at hw; cases hw
                              | some l' => rw [h3] at hw; cases hw; exact listSet?_length h3
                  refine ⟨d', deltaGlobals, rfl, rfl, ?_, hrel.rGlobEq, hrel.sGlobEq, ?_⟩
                  · intro g hg
                    have hb := hrel.deltaGlobalsBounded g hg
                    cases g with
                    | imm _ => trivial
                    | heapRef j => dsimp only at hb ⊢; rw [hdLen]; exact hb
                  · intro x
                    have hx := hrel.envRel x
                    cases hsx : sSt.env x with
                    | uninit => rw [hsx] at hx; exact hx
                    | imm n => rw [hsx] at hx; exact hx
                    | heapRef h =>
                        rw [hsx] at hx; obtain ⟨j, hj, h1, h2⟩ := hx
                        exact ⟨j, by omega, h1, h2⟩
                    | sretRef _ => rw [hsx] at hx; exact False.elim hx
  | computeAdd dst a b =>
      have ha := hrel.envRel a
      have hb := hrel.envRel b
      cases hsa : sSt.env a with
      | uninit => rw [hsa] at ha; simp [stepCalleeRef, hsa, ha]
      | heapRef _ =>
          rw [hsa] at ha; obtain ⟨_, _, _, hra⟩ := ha
          cases hsb : sSt.env b with
          | uninit => rw [hsb] at hb; simp [stepCalleeRef, hsa, hra, hsb, hb]
          | imm _ => rw [hsb] at hb; simp [stepCalleeRef, hsa, hra, hsb, hb]
          | heapRef _ => rw [hsb] at hb; obtain ⟨_, _, _, hrb⟩ := hb; simp [stepCalleeRef, hsa, hra, hsb, hrb]
          | sretRef _ => rw [hsb] at hb; exact False.elim hb
      | sretRef _ => rw [hsa] at ha; exact False.elim ha
      | imm va =>
          rw [hsa] at ha
          cases hsb : sSt.env b with
          | uninit => rw [hsb] at hb; simp [stepCalleeRef, hsa, ha, hsb, hb]
          | heapRef _ => rw [hsb] at hb; obtain ⟨_, _, _, hrb⟩ := hb; simp [stepCalleeRef, hsa, ha, hsb, hrb]
          | sretRef _ => rw [hsb] at hb; exact False.elim hb
          | imm vb =>
              rw [hsb] at hb
              simp only [stepCalleeRef, hsa, ha, hsb, hb]
              refine ⟨deltaHeap, deltaGlobals,
                      hrel.rHeapEq, hrel.sHeapEq, hrel.deltaGlobalsBounded, hrel.rGlobEq, hrel.sGlobEq, ?_⟩
              intro x
              by_cases hxd : x = dst
              · subst hxd; simp [setVal_eq]
              · simp only [setVal_ne _ _ _ _ hxd]; exact hrel.envRel x
  | storeToGlobal src =>
      have hsrc := hrel.envRel src
      cases hsx : sSt.env src with
      | uninit => rw [hsx] at hsrc; simp [stepCalleeRef, hsx, hsrc]
      | sretRef _ => rw [hsx] at hsrc; exact False.elim hsrc
      | imm v =>
          rw [hsx] at hsrc
          simp only [stepCalleeRef, hsx, hsrc]
          refine ⟨deltaHeap, deltaGlobals ++ [.imm v], hrel.rHeapEq, hrel.sHeapEq, ?_,
                  by simp [hrel.rGlobEq, mapObsVal, List.append_assoc],
                  by simp [hrel.sGlobEq, mapObsVal, List.append_assoc],
                  hrel.envRel⟩
          intro g hg
          rcases List.mem_append.mp hg with hg1 | hg2
          · exact hrel.deltaGlobalsBounded g hg1
          · simp at hg2; subst hg2; trivial
      | heapRef hid =>
          rw [hsx] at hsrc
          obtain ⟨k, hlt, hh, hr⟩ := hsrc
          simp only [stepCalleeRef, hsx, hr, hh, hrel.rHeapEq, hrel.sHeapEq, dupHeapObj_append_right]
          cases hd : dupHeapObj deltaHeap k with
          | error e => simp [Except.map]
          | ok d' =>
              simp only [Except.map]
              have hdLen : d'.length = deltaHeap.length := by
                unfold dupHeapObj at hd
                cases h1 : listGet? deltaHeap k with
                | none => rw [h1] at hd; cases hd
                | some obj =>
                    rw [h1] at hd; dsimp only at hd
                    split at hd
                    · cases hd
                    · cases h2 : listSet? deltaHeap k { obj with rc := obj.rc + 1 } with
                      | none => rw [h2] at hd; cases hd
                      | some l' => rw [h2] at hd; cases hd; exact listSet?_length h2
              refine ⟨d', deltaGlobals ++ [.heapRef k], rfl, rfl, ?_,
                      by simp [hrel.rGlobEq, mapObsVal, List.append_assoc],
                      by simp [hrel.sGlobEq, mapObsVal, List.append_assoc], ?_⟩
              · intro g hg
                rcases List.mem_append.mp hg with hg1 | hg2
                · have hb := hrel.deltaGlobalsBounded g hg1
                  cases g with
                  | imm _ => trivial
                  | heapRef j => dsimp only at hb ⊢; rw [hdLen]; exact hb
                · simp at hg2; subst hg2; dsimp only; rw [hdLen]; exact hlt
              · intro x
                have hx := hrel.envRel x
                cases hsx' : sSt.env x with
                | uninit => rw [hsx'] at hx; exact hx
                | imm n => rw [hsx'] at hx; exact hx
                | heapRef h =>
                    rw [hsx'] at hx; obtain ⟨j, hj, h1, h2⟩ := hx
                    exact ⟨j, by omega, h1, h2⟩
                | sretRef _ => rw [hsx'] at hx; exact False.elim hx
  | dupAgg dst src =>
      have hsrc := hrel.envRel src
      cases hsx : sSt.env src with
      | uninit => rw [hsx] at hsrc; simp [stepCalleeRef, hsx, hsrc]
      | imm _ => rw [hsx] at hsrc; simp [stepCalleeRef, hsx, hsrc]
      | sretRef _ => rw [hsx] at hsrc; exact False.elim hsrc
      | heapRef hid =>
          rw [hsx] at hsrc
          obtain ⟨k, hlt, hh, hr⟩ := hsrc
          simp only [stepCalleeRef, hsx, hr, hh, hrel.rHeapEq, hrel.sHeapEq, dupHeapObj_append_right]
          cases hd : dupHeapObj deltaHeap k with
          | error e => simp [Except.map]
          | ok d' =>
              simp only [Except.map]
              have hdLen : d'.length = deltaHeap.length := by
                unfold dupHeapObj at hd
                cases h1 : listGet? deltaHeap k with
                | none => rw [h1] at hd; cases hd
                | some obj =>
                    rw [h1] at hd; dsimp only at hd
                    split at hd
                    · cases hd
                    · cases h2 : listSet? deltaHeap k { obj with rc := obj.rc + 1 } with
                      | none => rw [h2] at hd; cases hd
                      | some l' => rw [h2] at hd; cases hd; exact listSet?_length h2
              refine ⟨d', deltaGlobals, rfl, rfl, ?_, hrel.rGlobEq, hrel.sGlobEq, ?_⟩
              · intro g hg
                have hb := hrel.deltaGlobalsBounded g hg
                cases g with
                | imm _ => trivial
                | heapRef j => dsimp only at hb ⊢; rw [hdLen]; exact hb
              · intro x
                by_cases hxd : x = dst
                · subst hxd; simp only [setVal_eq]
                  exact ⟨k, by omega, rfl, rfl⟩
                · simp only [setVal_ne _ _ _ _ hxd]
                  have hx := hrel.envRel x
                  cases hsx' : sSt.env x with
                  | uninit => rw [hsx'] at hx; exact hx
                  | imm n => rw [hsx'] at hx; exact hx
                  | heapRef h =>
                      rw [hsx'] at hx; obtain ⟨j, hj, h1, h2⟩ := hx
                      exact ⟨j, by omega, h1, h2⟩
                  | sretRef _ => rw [hsx'] at hx; exact False.elim hx
  | retAgg src =>
      have hsrc := hrel.envRel src
      cases hsx : sSt.env src with
      | uninit => rw [hsx] at hsrc; simp [stepCalleeRef, hsx, hsrc]
      | imm _ => rw [hsx] at hsrc; simp [stepCalleeRef, hsx, hsrc]
      | sretRef _ => rw [hsx] at hsrc; exact False.elim hsrc
      | heapRef hid =>
          rw [hsx] at hsrc
          obtain ⟨k, hlt, hh, hr⟩ := hsrc
          simp only [stepCalleeRef, hsx, hr, hh]
          exact ⟨deltaHeap, deltaGlobals, k, hlt, rfl, rfl,
                 hrel.rHeapEq, hrel.sHeapEq, hrel.deltaGlobalsBounded, hrel.rGlobEq, hrel.sGlobEq⟩

private theorem callee_heapShift_loop {rHeap0 sHeap0 : List HeapObj}
    {rGlob0 sGlob0 : List ObsVal} {rSt sSt : CalleeRefState}
    {dH : List HeapObj} {dG : List ObsVal} :
    ∀ {prog : List CalleeInstr},
      CalleeHeapShiftRel rHeap0 sHeap0 rGlob0 sGlob0 rSt sSt dH dG →
      match execCalleeRefLoop rSt prog, execCalleeRefLoop sSt prog with
      | .returned hr rH' rG' _, .returned hs sH' sG' _ =>
          ∃ (deltaHeap : List HeapObj) (deltaGlobals : List ObsVal) (k : Nat),
            k < deltaHeap.length ∧
            hr = rHeap0.length + k ∧
            hs = sHeap0.length + k ∧
            rH' = rHeap0 ++ deltaHeap ∧
            sH' = sHeap0 ++ deltaHeap ∧
            (∀ g : ObsVal, g ∈ deltaGlobals → match g with | .imm _ => True | .heapRef j => j < deltaHeap.length) ∧
            rG' = rGlob0 ++ deltaGlobals.map (mapObsVal (fun j => rHeap0.length + j)) ∧
            sG' = sGlob0 ++ deltaGlobals.map (mapObsVal (fun j => sHeap0.length + j))
      | .trap kr, .trap ks => kr = ks
      | _, _ => False
  | [], _ => by simp [execCalleeRefLoop]
  | ins :: rest, hrel => by
      have hstep := callee_heapShift_step (ins := ins) hrel
      simp only [execCalleeRefLoop]
      cases hr : stepCalleeRef rSt ins with
      | cont rSt' =>
          cases hs : stepCalleeRef sSt ins with
          | cont sSt' =>
              simp only [hr, hs] at hstep
              obtain ⟨dH', dG', hrel'⟩ := hstep
              exact callee_heapShift_loop hrel'
          | returned _ _ => simp only [hr, hs] at hstep
          | trap _ => simp only [hr, hs] at hstep
      | returned _ _ =>
          cases hs : stepCalleeRef sSt ins with
          | cont _ => simp only [hr, hs] at hstep
          | returned _ _ => simp only [hr, hs] at hstep; exact hstep
          | trap _ => simp only [hr, hs] at hstep
      | trap _ =>
          cases hs : stepCalleeRef sSt ins with
          | cont _ => simp only [hr, hs] at hstep
          | returned _ _ => simp only [hr, hs] at hstep
          | trap _ => simp only [hr, hs] at hstep; exact hstep

theorem execCalleeRef_heapShift (rHeap0 sHeap0 : List HeapObj)
    (rGlob0 sGlob0 : List ObsVal) (rM sM : CostMetrics) (prog : List CalleeInstr) :
    match execCalleeRef rHeap0 rGlob0 rM prog, execCalleeRef sHeap0 sGlob0 sM prog with
    | .returned hr rH' rG' _, .returned hs sH' sG' _ =>
        ∃ (deltaHeap : List HeapObj) (deltaGlobals : List ObsVal) (k : Nat),
          k < deltaHeap.length ∧
          hr = rHeap0.length + k ∧
          hs = sHeap0.length + k ∧
          rH' = rHeap0 ++ deltaHeap ∧
          sH' = sHeap0 ++ deltaHeap ∧
          (∀ g : ObsVal, g ∈ deltaGlobals → match g with | .imm _ => True | .heapRef j => j < deltaHeap.length) ∧
          rG' = rGlob0 ++ deltaGlobals.map (mapObsVal (fun j => rHeap0.length + j)) ∧
          sG' = sGlob0 ++ deltaGlobals.map (mapObsVal (fun j => sHeap0.length + j))
    | .trap kr, .trap ks => kr = ks
    | _, _ => False := by
  apply callee_heapShift_loop (dH := []) (dG := [])
  exact ⟨by simp, by simp, (fun _ h => by cases h), by simp, by simp, fun _ => rfl⟩

/-! ### 4.3 Caller Bisimulation (`CallerSimRel`) & Multi-Step Soundness -/

/-- Simulation relation between Reference Perceus caller state (`RefState`) and
    Tier-3 Caller-Owned `sret` caller state (`SretState`), parameterized by
    `slotMap : SlotId → HeapId` and `heapMap : HeapId → HeapId`. -/
structure CallerSimRel (slotMap : SlotId → HeapId) (heapMap : HeapId → HeapId)
    (abs : CallerAbsState) (rSt : RefState) (sSt : SretState) : Prop where
  wf : CallerAbsWF abs
  nextSlotEq : abs.nextSlot = sSt.slots.length
  slotDisjointHeap : ∀ sid shid, sid < sSt.slots.length → shid < sSt.heap.length →
      slotMap sid ≠ heapMap shid
  slotMapInj : ∀ s1 s2, s1 < sSt.slots.length → s2 < sSt.slots.length →
      slotMap s1 = slotMap s2 → s1 = s2
  heapMapInj : ∀ h1 h2, h1 < sSt.heap.length → h2 < sSt.heap.length →
      heapMap h1 = heapMap h2 → h1 = h2
  slotMapBounded : ∀ sid, sid < sSt.slots.length → slotMap sid < rSt.heap.length
  heapMapBounded : ∀ hid, hid < sSt.heap.length → heapMap hid < rSt.heap.length
  slotRel : ∀ sid sl, listGet? sSt.slots sid = some sl →
      if sl.alive then
        listGet? rSt.heap (slotMap sid) = some { rc := 1, fields := sl.fields }
      else
        ∃ obj, listGet? rSt.heap (slotMap sid) = some obj ∧ obj.rc = 0
  heapRel : ∀ hid obj, listGet? sSt.heap hid = some obj →
      listGet? rSt.heap (heapMap hid) = some obj
  globalsBounded : ∀ g : ObsVal, g ∈ sSt.globals →
      match g with | .imm _ => True | .heapRef h => h < sSt.heap.length
  globalsRel : rSt.globals = sSt.globals.map (mapObsVal heapMap)
  varRel : ∀ v,
    match abs.vars v with
    | .uninit => rSt.env v = .uninit ∧ sSt.env v = .uninit
    | .scalar => ∃ n, rSt.env v = .imm n ∧ sSt.env v = .imm n
    | .sretSlot sid _ =>
        rSt.env v = .heapRef (slotMap sid) ∧ sSt.env v = .sretRef sid
    | .heapRef =>
        ∃ hid, hid < sSt.heap.length ∧
          rSt.env v = .heapRef (heapMap hid) ∧ sSt.env v = .heapRef hid

/-- Observable outcome relation between `RefOutcome` and `SretOutcome`. -/
def CallerOutcomeRel (abs : CallerAbsState) : RefOutcome → SretOutcome → Prop
  | .cont rSt, .cont sSt => ∃ sm hm, CallerSimRel sm hm abs rSt sSt
  | .returned (.imm vr) rSt, .returned (.imm vs) sSt =>
      vr = vs ∧ ∃ sm hm, CallerSimRel sm hm abs rSt sSt
  | .returned (.heapRef hr) rSt, .returned (.heapRef hs) sSt =>
      ∃ sm hm, CallerSimRel sm hm abs rSt sSt ∧ hr = hm hs
  | .trap kr, .trap ks => kr = ks
  | _, _ => False

theorem callerSimRel_empty :
    CallerSimRel (fun s => s) (fun h => h) CallerAbsState.empty RefState.empty SretState.empty :=
  { wf := callerAbsWF_empty
  , nextSlotEq := rfl
  , slotDisjointHeap := fun _ _ h _ => by simp [SretState.empty] at h
  , slotMapInj := fun _ _ h _ _ => by simp [SretState.empty] at h
  , heapMapInj := fun _ _ h _ _ => by simp [SretState.empty] at h
  , slotMapBounded := fun _ h => by simp [SretState.empty] at h
  , heapMapBounded := fun _ h => by simp [SretState.empty] at h
  , slotRel := (fun _ _ h => by cases h)
  , heapRel := (fun _ _ h => by cases h)
  , globalsBounded := (fun _ h => by cases h)
  , globalsRel := rfl
  , varRel := fun _ => ⟨rfl, rfl⟩ }

private theorem map_obsVal_ext (f g : HeapId → HeapId) (gs : List ObsVal)
    (h : ∀ x : ObsVal, x ∈ gs → match x with | .imm _ => True | .heapRef hid => f hid = g hid) :
    gs.map (mapObsVal f) = gs.map (mapObsVal g) := by
  induction gs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      rw [hxs]
      cases x with
      | imm _ => rfl
      | heapRef hid => dsimp only at hx; simp [mapObsVal, hx]

/-- Single-step caller bisimulation: every instruction accepted by `checkCallerInstr`
    executes in lockstep between `stepCallerRef` and `stepCallerSret`, preserving
    `CallerSimRel` and producing identical return values and traps. -/
theorem caller_step_bisimulation {sm : SlotId → HeapId} {hm : HeapId → HeapId}
    {abs abs' : CallerAbsState} {rSt : RefState} {sSt : SretState} {ins : CallerInstr}
    (hsim : CallerSimRel sm hm abs rSt sSt)
    (hchk : checkCallerInstr abs ins = some abs') :
    CallerOutcomeRel abs' (stepCallerRef rSt ins) (stepCallerSret sSt ins) := by
  have hwf' := checkCallerInstr_preserves_wf hsim.wf hchk
  cases ins with
  | constInt dst v =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · cases hchk
        simp only [stepCallerRef, stepCallerSret, CallerOutcomeRel]
        refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                hsim.slotRel, hsim.heapRel, hsim.globalsBounded, hsim.globalsRel, ?_⟩
        intro x; dsimp only
        by_cases hxd : x = dst
        · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨v, rfl, rfl⟩
        · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
          exact hsim.varRel x
  | callAgg dst cs calleeProg =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · rename_i hTier3
          split at hchk
          · rename_i hCalleeOk
            cases hchk
            simp only [stepCallerRef, stepCallerSret, hTier3, ↓reduceIte]
            have hCal := callee_sret_exact_value_equiv (heap0 := rSt.heap) (slots0 := sSt.slots)
              (rGlob0 := rSt.globals) (sGlob0 := sSt.globals) (rM := rSt.metrics)
              (sM := sSt.metrics) hCalleeOk
            cases hr : execCalleeRef rSt.heap rSt.globals rSt.metrics calleeProg with
            | trap kr =>
                cases hs : execCalleeSret sSt.slots sSt.globals sSt.metrics calleeProg with
                | trap ks => simp only [hr, hs] at hCal; exact hCal
                | returned _ _ _ _ => simp only [hr, hs] at hCal
            | returned hid heap' rGlob' rM' =>
                cases hs : execCalleeSret sSt.slots sSt.globals sSt.metrics calleeProg with
                | trap ks => simp only [hr, hs] at hCal
                | returned sid slots' sGlob' sM' =>
                    simp only [hr, hs] at hCal
                    obtain ⟨hHid, hSid, hHLen, hSLen, ⟨newSc, hrG, hsG⟩, hHPre, hSPre,
                            ⟨fields, hHNew, hSNew, _⟩, _, _, _⟩ := hCal
                    simp only [CallerOutcomeRel]
                    let sm' : SlotId → HeapId := fun s => if s == sSt.slots.length then rSt.heap.length else sm s
                    refine ⟨sm', hm, hwf', by dsimp only; have := hsim.nextSlotEq; omega,
                            ?_, ?_, hsim.heapMapInj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro s h hsLt hhLt
                      dsimp only at hsLt hhLt
                      by_cases hseq : s = sSt.slots.length
                      · subst hseq; simp only [sm', beq_self_eq_true, ↓reduceIte]
                        exact Nat.ne_of_gt (hsim.heapMapBounded h hhLt)
                      · have hbf : (s == sSt.slots.length) = false := beq_false_of_ne hseq
                        simp only [sm', hbf, Bool.false_eq_true, ↓reduceIte]
                        exact hsim.slotDisjointHeap s h (by rw [hSLen] at hsLt; omega) hhLt
                    · intro s1 s2 h1 h2 heq
                      dsimp only at h1 h2
                      by_cases hs1 : s1 = sSt.slots.length
                      · by_cases hs2 : s2 = sSt.slots.length
                        · exact hs1.trans hs2.symm
                        · have hbf2 : (s2 == sSt.slots.length) = false := beq_false_of_ne hs2
                          simp only [sm', hs1, beq_self_eq_true, ↓reduceIte, hbf2, Bool.false_eq_true] at heq
                          have hb := hsim.slotMapBounded s2 (by rw [hSLen] at h2; omega); exact absurd heq (Nat.ne_of_gt hb)
                      · by_cases hs2 : s2 = sSt.slots.length
                        · have hbf1 : (s1 == sSt.slots.length) = false := beq_false_of_ne hs1
                          simp only [sm', hs2, beq_self_eq_true, ↓reduceIte, hbf1, Bool.false_eq_true] at heq
                          have hb := hsim.slotMapBounded s1 (by rw [hSLen] at h1; omega); exact absurd heq (Nat.ne_of_lt hb)
                        · have hbf1 : (s1 == sSt.slots.length) = false := beq_false_of_ne hs1
                          have hbf2 : (s2 == sSt.slots.length) = false := beq_false_of_ne hs2
                          simp only [sm', hbf1, hbf2, Bool.false_eq_true, ↓reduceIte] at heq
                          exact hsim.slotMapInj s1 s2 (by rw [hSLen] at h1; omega) (by rw [hSLen] at h2; omega) heq
                    · intro s hsLt
                      dsimp only at hsLt ⊢
                      by_cases hseq : s = sSt.slots.length
                      · subst hseq; simp only [sm', beq_self_eq_true, ↓reduceIte]; rw [hHLen]; exact Nat.lt_succ_self _
                      · have hbf : (s == sSt.slots.length) = false := beq_false_of_ne hseq
                        simp only [sm', hbf, Bool.false_eq_true, ↓reduceIte]
                        have hb := hsim.slotMapBounded s (by rw [hSLen] at hsLt; omega); rw [hHLen]; exact Nat.lt_succ_of_lt hb
                    · intro h hhLt
                      dsimp only at hhLt ⊢
                      have hb := hsim.heapMapBounded h hhLt; rw [hHLen]; exact Nat.lt_succ_of_lt hb
                    · intro s sl hsl
                      dsimp only at hsl ⊢
                      have hsLt := listGet?_some_lt hsl
                      by_cases hseq : s = sSt.slots.length
                      · subst hseq
                        simp only [sm', beq_self_eq_true, ↓reduceIte]
                        rw [hSid] at hSNew; rw [hHid] at hHNew
                        rw [hSNew] at hsl; cases hsl
                        simp [hHNew]
                      · have hbf : (s == sSt.slots.length) = false := beq_false_of_ne hseq
                        simp only [sm', hbf, Bool.false_eq_true, ↓reduceIte]
                        have hsLt0 : s < sSt.slots.length := by omega
                        rw [hSPre s hsLt0] at hsl
                        have hmb := hsim.slotMapBounded s hsLt0
                        rw [hHPre (sm s) hmb]
                        exact hsim.slotRel s sl hsl
                    · intro h obj hobj
                      dsimp only at hobj ⊢
                      have hhLt := listGet?_some_lt hobj
                      have hmb := hsim.heapMapBounded h hhLt
                      rw [hHPre (hm h) hmb]
                      exact hsim.heapRel h obj hobj
                    · intro g hg
                      dsimp only at hg ⊢
                      rw [hsG] at hg
                      rcases List.mem_append.mp hg with hg1 | hg2
                      · exact hsim.globalsBounded g hg1
                      · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hg2; trivial
                    · dsimp only
                      rw [hrG, hsG, List.map_append, hsim.globalsRel]
                      congr 1
                      induction newSc with
                      | nil => rfl
                      | cons a as ih => simp [mapObsVal]
                    · intro x; dsimp only
                      by_cases hxd : x = dst
                      · subst hxd
                        rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]
                        simp [hsim.nextSlotEq, sm', hHid, hSid]
                      · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                        have hv := hsim.varRel x
                        cases habx : abs.vars x with
                        | uninit => rw [habx] at hv; exact hv
                        | scalar => rw [habx] at hv; exact hv
                        | heapRef => rw [habx] at hv; exact hv
                        | sretSlot sid0 w0 =>
                            rw [habx] at hv
                            have hlt0 : sid0 < sSt.slots.length := by
                              have hb := hsim.wf.idBounded x sid0 w0 habx
                              have hne := hsim.nextSlotEq; omega
                            have hbf : (sid0 == sSt.slots.length) = false := beq_false_of_ne (by omega)
                            simp only [sm', hbf, Bool.false_eq_true, ↓reduceIte]
                            exact hv
          · contradiction
        · rename_i hNotTier3
          cases hchk
          simp only [stepCallerRef, stepCallerSret, hNotTier3, Bool.false_eq_true, ↓reduceIte]
          have hShift := execCalleeRef_heapShift rSt.heap sSt.heap rSt.globals sSt.globals
            rSt.metrics sSt.metrics calleeProg
          cases hr : execCalleeRef rSt.heap rSt.globals rSt.metrics calleeProg with
          | trap kr =>
              cases hs : execCalleeRef sSt.heap sSt.globals sSt.metrics calleeProg with
              | trap ks => simp only [hr, hs] at hShift; exact hShift
              | returned _ _ _ _ => simp only [hr, hs] at hShift
          | returned hrid rH' rG' rM' =>
              cases hs : execCalleeRef sSt.heap sSt.globals sSt.metrics calleeProg with
              | trap ks => simp only [hr, hs] at hShift
              | returned hsid sH' sG' sM' =>
                  simp only [hr, hs] at hShift
                  obtain ⟨dH, dG, k, hkLt, hridEq, hsidEq, hrHEq, hsHEq, hdGBnd, hrGEq, hsGEq⟩ := hShift
                  simp only [CallerOutcomeRel]
                  let hm' : HeapId → HeapId := fun h =>
                    if h < sSt.heap.length then hm h else rSt.heap.length + (h - sSt.heap.length)
                  refine ⟨sm, hm', hwf', hsim.nextSlotEq, ?_, hsim.slotMapInj, ?_, ?_, ?_,
                          ?_, ?_, ?_, ?_, ?_⟩
                  · intro s h hsLt hhLt
                    dsimp only at hsLt hhLt
                    by_cases hh0 : h < sSt.heap.length
                    · simp only [hm', hh0, ↓reduceIte]; exact hsim.slotDisjointHeap s h hsLt hh0
                    · simp only [hm', hh0, ↓reduceIte]
                      have hb := hsim.slotMapBounded s hsLt
                      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _))
                  · intro h1 h2 hh1 hh2 heq
                    dsimp only at hh1 hh2
                    by_cases ha1 : h1 < sSt.heap.length
                    · by_cases ha2 : h2 < sSt.heap.length
                      · simp only [hm', ha1, ha2, ↓reduceIte] at heq
                        exact hsim.heapMapInj h1 h2 ha1 ha2 heq
                      · simp only [hm', ha1, ha2, ↓reduceIte] at heq
                        have hb := hsim.heapMapBounded h1 ha1; exact absurd heq (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)))
                    · by_cases ha2 : h2 < sSt.heap.length
                      · simp only [hm', ha1, ha2, ↓reduceIte] at heq
                        have hb := hsim.heapMapBounded h2 ha2; exact absurd heq (Nat.ne_of_gt (Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)))
                      · simp only [hm', ha1, ha2, ↓reduceIte] at heq; have hsub := Nat.add_left_cancel heq; omega
                  · intro s hsLt
                    dsimp only at hsLt ⊢
                    rw [hrHEq, List.length_append]
                    exact Nat.lt_of_lt_of_le (hsim.slotMapBounded s hsLt) (Nat.le_add_right _ _)
                  · intro h hhLt
                    dsimp only at hhLt ⊢
                    rw [hrHEq, List.length_append]
                    rw [hsHEq, List.length_append] at hhLt
                    by_cases hh0 : h < sSt.heap.length
                    · simp only [hm', hh0, ↓reduceIte]
                      have hb := hsim.heapMapBounded h hh0; exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)
                    · simp only [hm', hh0, ↓reduceIte]; exact Nat.add_lt_add_left (by omega) _
                  · intro s sl hsl
                    dsimp only at hsl ⊢
                    have hsLt := listGet?_some_lt hsl
                    have hmb := hsim.slotMapBounded s hsLt
                    rw [hrHEq, listGet?_append_left rSt.heap dH (sm s) hmb]
                    exact hsim.slotRel s sl hsl
                  · intro h obj hobj
                    dsimp only at hobj ⊢
                    rw [hsHEq] at hobj
                    rw [hrHEq]
                    by_cases hh0 : h < sSt.heap.length
                    · simp only [hm', hh0, ↓reduceIte]
                      rw [listGet?_append_left sSt.heap dH h hh0] at hobj
                      have hmb := hsim.heapMapBounded h hh0
                      rw [listGet?_append_left rSt.heap dH (hm h) hmb]
                      exact hsim.heapRel h obj hobj
                    · simp only [hm', hh0, ↓reduceIte]
                      have heq : h = sSt.heap.length + (h - sSt.heap.length) := by omega
                      rw [heq, listGet?_append_right] at hobj
                      rw [listGet?_append_right]
                      exact hobj
                  · intro g hg
                    dsimp only at hg ⊢
                    rw [hsGEq] at hg
                    rw [hsHEq, List.length_append]
                    rcases List.mem_append.mp hg with hg1 | hg2
                    · have hb := hsim.globalsBounded g hg1
                      cases g with
                      | imm _ => trivial
                      | heapRef h => dsimp only at hb ⊢; exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)
                    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg2
                      have hb := hdGBnd g0 hg0
                      cases g0 with
                      | imm _ => trivial
                      | heapRef j => dsimp only [mapObsVal] at hb ⊢; exact Nat.add_lt_add_left hb _
                  · dsimp only
                    rw [hrGEq, hsGEq, List.map_append]
                    congr 1
                    · rw [hsim.globalsRel]
                      apply map_obsVal_ext
                      intro g hg
                      have hb := hsim.globalsBounded g hg
                      cases g with
                      | imm _ => trivial
                      | heapRef h => dsimp only at hb ⊢; simp [hm', hb]
                    · rw [List.map_map]
                      apply List.map_congr_left
                      intro g _
                      cases g with
                      | imm _ => rfl
                      | heapRef j =>
                          have hnot : ¬ (sSt.heap.length + j < sSt.heap.length) := by omega
                          simp only [Function.comp, mapObsVal, hm', hnot, ↓reduceIte]
                          rw [Nat.add_sub_cancel_left]
                  · intro x; dsimp only
                    by_cases hxd : x = dst
                    · subst hxd
                      rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]
                      refine ⟨hsid, by rw [hsidEq, hsHEq, List.length_append]; exact Nat.add_lt_add_left hkLt _, ?_, rfl⟩
                      simp only [hm', hridEq, hsidEq]
                      have hnot : ¬ (sSt.heap.length + k < sSt.heap.length) := by omega
                      simp only [hnot, ↓reduceIte]
                      rw [Nat.add_sub_cancel_left]
                    · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                      have hv := hsim.varRel x
                      cases habx : abs.vars x with
                      | uninit => rw [habx] at hv; exact hv
                      | scalar => rw [habx] at hv; exact hv
                      | sretSlot _ _ => rw [habx] at hv; exact hv
                      | heapRef =>
                          rw [habx] at hv
                          obtain ⟨hid0, hlt0, hrv, hsv⟩ := hv
                          refine ⟨hid0, by rw [hsHEq, List.length_append]; omega, ?_, hsv⟩
                          simp only [hm', hlt0, ↓reduceIte]
                          exact hrv
  | readField dst src idx =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · cases hsrc : abs.vars src with
        | sretSlot sid w =>
            rw [hsrc] at hchk; simp at hchk; cases hchk
            have hvr := hsim.varRel src; rw [hsrc] at hvr
            simp only [stepCallerRef, stepCallerSret, hvr.1, hvr.2, readHeapField, readSretField]
            have hlt : sid < sSt.slots.length := by
              have hb := hsim.wf.idBounded src sid w hsrc; have := hsim.nextSlotEq; omega
            obtain ⟨sl, hsl⟩ := listGet?_exists sSt.slots sid hlt
            rw [hsl]
            have hsr := hsim.slotRel sid sl hsl
            cases hal : sl.alive with
            | false =>
                rw [hal] at hsr; simp at hsr
                obtain ⟨obj, hobj, hrc0⟩ := hsr
                simp [hal, hobj, hrc0, CallerOutcomeRel]
            | true =>
                rw [hal] at hsr; simp at hsr
                simp only [hal, hsr]
                cases listGet? sl.fields idx with
                | none => simp [CallerOutcomeRel]
                | some val =>
                    simp [CallerOutcomeRel]
                    refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                            hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                            hsim.slotRel, hsim.heapRel, hsim.globalsBounded, hsim.globalsRel, ?_⟩
                    intro x; dsimp only
                    by_cases hxd : x = dst
                    · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨val, rfl, rfl⟩
                    · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                      exact hsim.varRel x
        | heapRef =>
            rw [hsrc] at hchk; simp at hchk; cases hchk
            have hvr := hsim.varRel src; rw [hsrc] at hvr
            obtain ⟨hid, hlt, hrv, hsv⟩ := hvr
            simp only [stepCallerRef, stepCallerSret, hrv, hsv, readHeapField]
            obtain ⟨obj, hobj⟩ := listGet?_exists sSt.heap hid hlt
            rw [hobj]
            have hhr := hsim.heapRel hid obj hobj
            simp only [hhr]
            by_cases hrc : obj.rc == 0
            · simp [hrc, CallerOutcomeRel]
            · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
              cases listGet? obj.fields idx with
              | none => simp [CallerOutcomeRel]
              | some val =>
                  simp only [CallerOutcomeRel]
                  refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                          hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                          hsim.slotRel, hsim.heapRel, hsim.globalsBounded, hsim.globalsRel, ?_⟩
                  intro x; dsimp only
                  by_cases hxd : x = dst
                  · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨val, rfl, rfl⟩
                  · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                    exact hsim.varRel x
        | uninit => rw [hsrc] at hchk; simp at hchk
        | scalar => rw [hsrc] at hchk; simp at hchk
  | writeField target idx valVar =>
      simp only [checkCallerInstr] at hchk
      cases hT : abs.vars target with
      | sretSlot sid w =>
          cases hV : abs.vars valVar with
          | scalar =>
              rw [hT, hV] at hchk; simp at hchk; cases hchk
              have hvrT := hsim.varRel target; rw [hT] at hvrT
              have hvrV := hsim.varRel valVar; rw [hV] at hvrV
              obtain ⟨val, hrV, hsV⟩ := hvrV
              simp only [stepCallerRef, stepCallerSret, hvrT.1, hvrT.2, hrV, hsV,
                         writeHeapField, writeSretField]
              have hsidLt : sid < sSt.slots.length := by
                have hb := hsim.wf.idBounded target sid w hT; have := hsim.nextSlotEq; omega
              obtain ⟨sl, hsl⟩ := listGet?_exists sSt.slots sid hsidLt
              rw [hsl]
              have hsr := hsim.slotRel sid sl hsl
              cases hal : sl.alive with
              | false =>
                  rw [hal] at hsr; simp at hsr
                  obtain ⟨obj, hobj, hrc0⟩ := hsr
                  simp [hal, hobj, hrc0, CallerOutcomeRel]
              | true =>
                  rw [hal] at hsr; simp at hsr
                  simp only [hal, hsr]
                  cases hSetF : listSet? sl.fields idx val with
                  | none => simp [CallerOutcomeRel]
                  | some fs' =>
                      simp only
                      have hmb := hsim.slotMapBounded sid hsidLt
                      obtain ⟨heap', hSetH⟩ := listSet?_exists rSt.heap (sm sid) { rc := 1, fields := fs' } hmb
                      obtain ⟨slots', hSetS⟩ := listSet?_exists sSt.slots sid { alive := true, fields := fs' } hsidLt
                      simp [hSetH, hSetS, CallerOutcomeRel]
                      have hHLen := listSet?_length hSetH
                      have hSLen := listSet?_length hSetS
                      refine ⟨sm, hm, hwf', by rw [hSLen]; exact hsim.nextSlotEq,
                              fun s h hs1 hh1 => hsim.slotDisjointHeap s h (by dsimp only at hs1; rw [hSLen] at hs1; omega) hh1,
                              fun s1 s2 h1 h2 => hsim.slotMapInj s1 s2 (by dsimp only at h1; rw [hSLen] at h1; omega) (by dsimp only at h2; rw [hSLen] at h2; omega),
                              hsim.heapMapInj,
                              fun s hs1 => by dsimp only at hs1 ⊢; rw [hHLen]; exact hsim.slotMapBounded s (by rw [hSLen] at hs1; omega),
                              fun h hh1 => by dsimp only at hh1 ⊢; rw [hHLen]; exact hsim.heapMapBounded h hh1,
                              ?_, ?_, hsim.globalsBounded, hsim.globalsRel, hsim.varRel⟩
                      · intro s sl' hsl'
                        by_cases hseq : s = sid
                        · subst hseq
                          rw [listGet?_listSet?_eq hSetS] at hsl'; cases hsl'
                          simp [listGet?_listSet?_eq hSetH]
                        · rw [listGet?_listSet?_ne hSetS hseq] at hsl'
                          have hsLt' := listGet?_some_lt hsl'
                          have hneMap : sm s ≠ sm sid :=
                            fun h => hseq (hsim.slotMapInj s sid hsLt' hsidLt h)
                          rw [listGet?_listSet?_ne hSetH hneMap]
                          exact hsim.slotRel s sl' hsl'
                      · intro h obj hobj
                        have hhLt := listGet?_some_lt hobj
                        have hneMap : hm h ≠ sm sid :=
                          Ne.symm (hsim.slotDisjointHeap sid h hsidLt hhLt)
                        rw [listGet?_listSet?_ne hSetH hneMap]
                        exact hsim.heapRel h obj hobj
          | uninit => rw [hT, hV] at hchk; simp at hchk
          | heapRef => rw [hT, hV] at hchk; simp at hchk
          | sretSlot _ _ => rw [hT, hV] at hchk; simp at hchk
      | heapRef =>
          cases hV : abs.vars valVar with
          | scalar =>
              rw [hT, hV] at hchk; simp at hchk; cases hchk
              have hvrT := hsim.varRel target; rw [hT] at hvrT
              obtain ⟨hid, hhidLt, hrT, hsT⟩ := hvrT
              have hvrV := hsim.varRel valVar; rw [hV] at hvrV
              obtain ⟨val, hrV, hsV⟩ := hvrV
              simp only [stepCallerRef, stepCallerSret, hrT, hsT, hrV, hsV, writeHeapField]
              obtain ⟨obj, hobj⟩ := listGet?_exists sSt.heap hid hhidLt
              rw [hobj]
              have hhr := hsim.heapRel hid obj hobj
              simp only [hhr]
              by_cases hrc : obj.rc == 0
              · simp [hrc, CallerOutcomeRel]
              · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
                cases hSetF : listSet? obj.fields idx val with
                | none => simp [CallerOutcomeRel]
                | some fs' =>
                    simp only
                    have hmb := hsim.heapMapBounded hid hhidLt
                    obtain ⟨rH', hSetR⟩ := listSet?_exists rSt.heap (hm hid) { obj with fields := fs' } hmb
                    obtain ⟨sH', hSetS⟩ := listSet?_exists sSt.heap hid { obj with fields := fs' } hhidLt
                    simp only [hSetR, hSetS, CallerOutcomeRel]
                    have hrLen := listSet?_length hSetR
                    have hsLen := listSet?_length hSetS
                    refine ⟨sm, hm, hwf', hsim.nextSlotEq,
                            fun s h hs1 hh1 => hsim.slotDisjointHeap s h hs1 (by dsimp only at hh1; rw [hsLen] at hh1; omega),
                            hsim.slotMapInj,
                            fun h1 h2 hh1 hh2 => hsim.heapMapInj h1 h2 (by dsimp only at hh1; rw [hsLen] at hh1; omega) (by dsimp only at hh2; rw [hsLen] at hh2; omega),
                            fun s hs1 => by dsimp only at hs1 ⊢; rw [hrLen]; exact hsim.slotMapBounded s hs1,
                            fun h hh1 => by dsimp only at hh1 ⊢; rw [hrLen]; exact hsim.heapMapBounded h (by rw [hsLen] at hh1; omega),
                            ?_, ?_,
                            fun g hg => by
                              have hb := hsim.globalsBounded g hg
                              cases g with | imm _ => trivial | heapRef h => dsimp only at hb ⊢; rw [hsLen] at *; omega,
                            hsim.globalsRel, ?_⟩
                    · intro s sl hsl
                      have hsLt := listGet?_some_lt hsl
                      have hneMap : sm s ≠ hm hid := hsim.slotDisjointHeap s hid hsLt hhidLt
                      rw [listGet?_listSet?_ne hSetR hneMap]
                      exact hsim.slotRel s sl hsl
                    · intro h obj' hobj'
                      by_cases hheq : h = hid
                      · subst hheq
                        rw [listGet?_listSet?_eq hSetS] at hobj'; cases hobj'
                        exact listGet?_listSet?_eq hSetR
                      · rw [listGet?_listSet?_ne hSetS hheq] at hobj'
                        have hhLt' := listGet?_some_lt hobj'
                        have hneMap : hm h ≠ hm hid :=
                          fun heqMap => hheq (hsim.heapMapInj h hid hhLt' hhidLt heqMap)
                        rw [listGet?_listSet?_ne hSetR hneMap]
                        exact hsim.heapRel h obj' hobj'
                    · intro x
                      have hx := hsim.varRel x
                      cases habx : abs.vars x with
                      | uninit => rw [habx] at hx; exact hx
                      | scalar => rw [habx] at hx; exact hx
                      | sretSlot _ _ => rw [habx] at hx; exact hx
                      | heapRef =>
                          rw [habx] at hx; obtain ⟨h0, hl0, h1, h2⟩ := hx
                          exact ⟨h0, by rw [hsLen]; exact hl0, h1, h2⟩
          | uninit => rw [hT, hV] at hchk; simp at hchk
          | heapRef => rw [hT, hV] at hchk; simp at hchk
          | sretSlot _ _ => rw [hT, hV] at hchk; simp at hchk
      | uninit => rw [hT] at hchk; simp at hchk
      | scalar => rw [hT] at hchk; simp at hchk
  | moveVar dst src =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · contradiction
        · cases hsrc : abs.vars src with
          | uninit => rw [hsrc] at hchk; simp at hchk
          | scalar =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have hvr := hsim.varRel src; rw [hsrc] at hvr; obtain ⟨n, hrv, hsv⟩ := hvr
              simp only [stepCallerRef, stepCallerSret, hrv, hsv, CallerOutcomeRel]
              refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                      hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                      hsim.slotRel, hsim.heapRel, hsim.globalsBounded, hsim.globalsRel, ?_⟩
              intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨n, rfl, rfl⟩
              · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                by_cases hxs : x = src
                · subst hxs; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨rfl, rfl⟩
                · rw [setCallerAbsVar_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs]
                  exact hsim.varRel x
          | sretSlot sid w =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have hvr := hsim.varRel src; rw [hsrc] at hvr
              simp only [stepCallerRef, stepCallerSret, hvr.1, hvr.2, CallerOutcomeRel]
              refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                      hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                      hsim.slotRel, hsim.heapRel, hsim.globalsBounded, hsim.globalsRel, ?_⟩
              intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨rfl, rfl⟩
              · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                by_cases hxs : x = src
                · subst hxs; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨rfl, rfl⟩
                · rw [setCallerAbsVar_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs]
                  exact hsim.varRel x
          | heapRef =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have hvr := hsim.varRel src; rw [hsrc] at hvr
              obtain ⟨hid, hlt, hrv, hsv⟩ := hvr
              simp only [stepCallerRef, stepCallerSret, hrv, hsv, CallerOutcomeRel]
              refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                      hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                      hsim.slotRel, hsim.heapRel, hsim.globalsBounded, hsim.globalsRel, ?_⟩
              intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨hid, hlt, rfl, rfl⟩
              · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                by_cases hxs : x = src
                · subst hxs; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨rfl, rfl⟩
                · rw [setCallerAbsVar_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs]
                  exact hsim.varRel x
  | dupVar dst src =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · cases hsrc : abs.vars src with
        | heapRef =>
            rw [hsrc] at hchk; simp at hchk; cases hchk
            have hvr := hsim.varRel src; rw [hsrc] at hvr
            obtain ⟨hid, hhidLt, hrv, hsv⟩ := hvr
            simp only [stepCallerRef, stepCallerSret, hrv, hsv, dupHeapObj]
            obtain ⟨obj, hobj⟩ := listGet?_exists sSt.heap hid hhidLt
            rw [hobj]
            have hhr := hsim.heapRel hid obj hobj
            simp only [hhr]
            by_cases hrc : obj.rc == 0
            · simp [hrc, CallerOutcomeRel]
            · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
              have hmb := hsim.heapMapBounded hid hhidLt
              obtain ⟨rH', hSetR⟩ := listSet?_exists rSt.heap (hm hid) { obj with rc := obj.rc + 1 } hmb
              obtain ⟨sH', hSetS⟩ := listSet?_exists sSt.heap hid { obj with rc := obj.rc + 1 } hhidLt
              simp only [hSetR, hSetS, CallerOutcomeRel]
              have hrLen := listSet?_length hSetR
              have hsLen := listSet?_length hSetS
              refine ⟨sm, hm, hwf', hsim.nextSlotEq,
                      fun s h hs1 hh1 => hsim.slotDisjointHeap s h hs1 (by dsimp only at hh1; rw [hsLen] at hh1; omega),
                      hsim.slotMapInj,
                      fun h1 h2 hh1 hh2 => hsim.heapMapInj h1 h2 (by dsimp only at hh1; rw [hsLen] at hh1; omega) (by dsimp only at hh2; rw [hsLen] at hh2; omega),
                      fun s hs1 => by dsimp only at hs1 ⊢; rw [hrLen]; exact hsim.slotMapBounded s hs1,
                      fun h hh1 => by dsimp only at hh1 ⊢; rw [hrLen]; exact hsim.heapMapBounded h (by rw [hsLen] at hh1; omega),
                      ?_, ?_,
                      fun g hg => by
                        have hb := hsim.globalsBounded g hg
                        cases g with | imm _ => trivial | heapRef h => dsimp only at hb ⊢; rw [hsLen] at *; omega,
                      hsim.globalsRel, ?_⟩
              · intro s sl hsl
                have hsLt := listGet?_some_lt hsl
                have hneMap : sm s ≠ hm hid := hsim.slotDisjointHeap s hid hsLt hhidLt
                rw [listGet?_listSet?_ne hSetR hneMap]; exact hsim.slotRel s sl hsl
              · intro h obj' hobj'
                by_cases hheq : h = hid
                · subst hheq; rw [listGet?_listSet?_eq hSetS] at hobj'; cases hobj'
                  exact listGet?_listSet?_eq hSetR
                · rw [listGet?_listSet?_ne hSetS hheq] at hobj'
                  have hhLt' := listGet?_some_lt hobj'
                  have hneMap : hm h ≠ hm hid :=
                    fun heqMap => hheq (hsim.heapMapInj h hid hhLt' hhidLt heqMap)
                  rw [listGet?_listSet?_ne hSetR hneMap]; exact hsim.heapRel h obj' hobj'
              · intro x; dsimp only
                by_cases hxd : x = dst
                · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]
                  exact ⟨hid, by rw [hsLen]; exact hhidLt, rfl, rfl⟩
                · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                  have hx := hsim.varRel x
                  cases habx : abs.vars x with
                  | uninit => rw [habx] at hx; exact hx
                  | scalar => rw [habx] at hx; exact hx
                  | sretSlot _ _ => rw [habx] at hx; exact hx
                  | heapRef =>
                      rw [habx] at hx; obtain ⟨h0, hl0, h1, h2⟩ := hx
                      exact ⟨h0, by rw [hsLen]; exact hl0, h1, h2⟩
        | uninit => rw [hsrc] at hchk; simp at hchk
        | scalar => rw [hsrc] at hchk; simp at hchk
        | sretSlot _ _ => rw [hsrc] at hchk; simp at hchk
  | dropVar src =>
      simp only [checkCallerInstr] at hchk
      cases hsrc : abs.vars src with
      | sretSlot sid w =>
          rw [hsrc] at hchk; simp at hchk; cases hchk
          have hvr := hsim.varRel src; rw [hsrc] at hvr
          simp only [stepCallerRef, stepCallerSret, hvr.1, hvr.2, dropHeapObj, dropSretSlot]
          have hsidLt : sid < sSt.slots.length := by
            have hb := hsim.wf.idBounded src sid w hsrc; have := hsim.nextSlotEq; omega
          obtain ⟨sl, hsl⟩ := listGet?_exists sSt.slots sid hsidLt
          rw [hsl]
          have hsr := hsim.slotRel sid sl hsl
          cases hal : sl.alive with
          | false =>
              rw [hal] at hsr; simp at hsr
              obtain ⟨obj, hobj, hrc0⟩ := hsr
              simp [hal, hobj, hrc0, CallerOutcomeRel]
          | true =>
              rw [hal] at hsr; simp at hsr
              have hmb := hsim.slotMapBounded sid hsidLt
              obtain ⟨rH', hSetH⟩ := listSet?_exists rSt.heap (sm sid) { rc := 0, fields := sl.fields } hmb
              obtain ⟨slots', hSetS⟩ := listSet?_exists sSt.slots sid { sl with alive := false } hsidLt
              simp [hal, hsr, hSetH, hSetS, CallerOutcomeRel]
              have hrLen := listSet?_length hSetH
              have hsLen := listSet?_length hSetS
              refine ⟨sm, hm, hwf', by rw [hsLen]; exact hsim.nextSlotEq,
                      fun s h hs1 hh1 => hsim.slotDisjointHeap s h (by dsimp only at hs1; rw [hsLen] at hs1; omega) hh1,
                      fun s1 s2 h1 h2 => hsim.slotMapInj s1 s2 (by dsimp only at h1; rw [hsLen] at h1; omega) (by dsimp only at h2; rw [hsLen] at h2; omega),
                      hsim.heapMapInj,
                      fun s hs1 => by dsimp only at hs1 ⊢; rw [hrLen]; exact hsim.slotMapBounded s (by rw [hsLen] at hs1; omega),
                      fun h hh1 => by dsimp only at hh1 ⊢; rw [hrLen]; exact hsim.heapMapBounded h hh1,
                      ?_, ?_, hsim.globalsBounded, hsim.globalsRel, ?_⟩
              · intro s sl' hsl'
                by_cases hseq : s = sid
                · subst hseq
                  rw [listGet?_listSet?_eq hSetS] at hsl'; cases hsl'
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨{ rc := 0, fields := sl.fields }, listGet?_listSet?_eq hSetH, rfl⟩
                · rw [listGet?_listSet?_ne hSetS hseq] at hsl'
                  have hsLt' := listGet?_some_lt hsl'
                  have hneMap : sm s ≠ sm sid :=
                    fun h => hseq (hsim.slotMapInj s sid hsLt' hsidLt h)
                  rw [listGet?_listSet?_ne hSetH hneMap]
                  exact hsim.slotRel s sl' hsl'
              · intro h obj hobj
                have hhLt := listGet?_some_lt hobj
                have hneMap : hm h ≠ sm sid :=
                  Ne.symm (hsim.slotDisjointHeap sid h hsidLt hhLt)
                rw [listGet?_listSet?_ne hSetH hneMap]
                exact hsim.heapRel h obj hobj
              · intro x; dsimp only
                by_cases hxs : x = src
                · subst hxs; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨rfl, rfl⟩
                · rw [setCallerAbsVar_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs]
                  exact hsim.varRel x
      | heapRef =>
          rw [hsrc] at hchk; simp at hchk; cases hchk
          have hvr := hsim.varRel src; rw [hsrc] at hvr
          obtain ⟨hid, hhidLt, hrv, hsv⟩ := hvr
          simp only [stepCallerRef, stepCallerSret, hrv, hsv, dropHeapObj]
          obtain ⟨obj, hobj⟩ := listGet?_exists sSt.heap hid hhidLt
          rw [hobj]
          have hhr := hsim.heapRel hid obj hobj
          simp only [hhr]
          by_cases hrc : obj.rc == 0
          · simp [hrc, CallerOutcomeRel]
          · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
            have hmb := hsim.heapMapBounded hid hhidLt
            obtain ⟨rH', hSetR⟩ := listSet?_exists rSt.heap (hm hid) { obj with rc := obj.rc - 1 } hmb
            obtain ⟨sH', hSetS⟩ := listSet?_exists sSt.heap hid { obj with rc := obj.rc - 1 } hhidLt
            simp only [hSetR, hSetS, CallerOutcomeRel]
            have hrLen := listSet?_length hSetR
            have hsLen := listSet?_length hSetS
            refine ⟨sm, hm, hwf', hsim.nextSlotEq,
                    fun s h hs1 hh1 => hsim.slotDisjointHeap s h hs1 (by dsimp only at hh1; rw [hsLen] at hh1; omega),
                    hsim.slotMapInj,
                    fun h1 h2 hh1 hh2 => hsim.heapMapInj h1 h2 (by dsimp only at hh1; rw [hsLen] at hh1; omega) (by dsimp only at hh2; rw [hsLen] at hh2; omega),
                    fun s hs1 => by dsimp only at hs1 ⊢; rw [hrLen]; exact hsim.slotMapBounded s hs1,
                    fun h hh1 => by dsimp only at hh1 ⊢; rw [hrLen]; exact hsim.heapMapBounded h (by rw [hsLen] at hh1; omega),
                    ?_, ?_,
                    fun g hg => by
                      have hb := hsim.globalsBounded g hg
                      cases g with | imm _ => trivial | heapRef h => dsimp only at hb ⊢; rw [hsLen] at *; omega,
                    hsim.globalsRel, ?_⟩
            · intro s sl hsl
              have hsLt := listGet?_some_lt hsl
              have hneMap : sm s ≠ hm hid := hsim.slotDisjointHeap s hid hsLt hhidLt
              rw [listGet?_listSet?_ne hSetR hneMap]; exact hsim.slotRel s sl hsl
            · intro h obj' hobj'
              by_cases hheq : h = hid
              · subst hheq; rw [listGet?_listSet?_eq hSetS] at hobj'; cases hobj'
                exact listGet?_listSet?_eq hSetR
              · rw [listGet?_listSet?_ne hSetS hheq] at hobj'
                have hhLt' := listGet?_some_lt hobj'
                have hneMap : hm h ≠ hm hid :=
                  fun heqMap => hheq (hsim.heapMapInj h hid hhLt' hhidLt heqMap)
                rw [listGet?_listSet?_ne hSetR hneMap]; exact hsim.heapRel h obj' hobj'
            · intro x; dsimp only
              by_cases hxs : x = src
              · subst hxs; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨rfl, rfl⟩
              · rw [setCallerAbsVar_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs, setVal_ne _ _ _ _ hxs]
                have hx := hsim.varRel x
                cases habx : abs.vars x with
                | uninit => rw [habx] at hx; exact hx
                | scalar => rw [habx] at hx; exact hx
                | sretSlot _ _ => rw [habx] at hx; exact hx
                | heapRef =>
                    rw [habx] at hx; obtain ⟨h0, hl0, h1, h2⟩ := hx
                    exact ⟨h0, by rw [hsLen]; exact hl0, h1, h2⟩
      | uninit => rw [hsrc] at hchk; simp at hchk
      | scalar => rw [hsrc] at hchk; simp at hchk
  | storeToGlobal src =>
      simp only [checkCallerInstr] at hchk
      cases hsrc : abs.vars src with
      | scalar =>
          rw [hsrc] at hchk; simp at hchk; cases hchk
          have hvr := hsim.varRel src; rw [hsrc] at hvr; obtain ⟨v, hrv, hsv⟩ := hvr
          simp only [stepCallerRef, stepCallerSret, hrv, hsv, CallerOutcomeRel]
          refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                  hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                  hsim.slotRel, hsim.heapRel, ?_,
                  by simp [hsim.globalsRel, mapObsVal], hsim.varRel⟩
          intro g hg
          rcases List.mem_append.mp hg with hg1 | hg2
          · exact hsim.globalsBounded g hg1
          · simp at hg2; subst hg2; trivial
      | heapRef =>
          rw [hsrc] at hchk; simp at hchk; cases hchk
          have hvr := hsim.varRel src; rw [hsrc] at hvr
          obtain ⟨hid, hhidLt, hrv, hsv⟩ := hvr
          simp only [stepCallerRef, stepCallerSret, hrv, hsv, dupHeapObj]
          obtain ⟨obj, hobj⟩ := listGet?_exists sSt.heap hid hhidLt
          rw [hobj]
          have hhr := hsim.heapRel hid obj hobj
          simp only [hhr]
          by_cases hrc : obj.rc == 0
          · simp [hrc, CallerOutcomeRel]
          · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
            have hmb := hsim.heapMapBounded hid hhidLt
            obtain ⟨rH', hSetR⟩ := listSet?_exists rSt.heap (hm hid) { obj with rc := obj.rc + 1 } hmb
            obtain ⟨sH', hSetS⟩ := listSet?_exists sSt.heap hid { obj with rc := obj.rc + 1 } hhidLt
            simp only [hSetR, hSetS, CallerOutcomeRel]
            have hrLen := listSet?_length hSetR
            have hsLen := listSet?_length hSetS
            refine ⟨sm, hm, hwf', hsim.nextSlotEq,
                    fun s h hs1 hh1 => hsim.slotDisjointHeap s h hs1 (by dsimp only at hh1; rw [hsLen] at hh1; omega),
                    hsim.slotMapInj,
                    fun h1 h2 hh1 hh2 => hsim.heapMapInj h1 h2 (by dsimp only at hh1; rw [hsLen] at hh1; omega) (by dsimp only at hh2; rw [hsLen] at hh2; omega),
                    fun s hs1 => by dsimp only at hs1 ⊢; rw [hrLen]; exact hsim.slotMapBounded s hs1,
                    fun h hh1 => by dsimp only at hh1 ⊢; rw [hrLen]; exact hsim.heapMapBounded h (by rw [hsLen] at hh1; omega),
                    ?_, ?_, ?_,
                    by simp [hsim.globalsRel, mapObsVal], ?_⟩
            · intro s sl hsl
              have hsLt := listGet?_some_lt hsl
              have hneMap : sm s ≠ hm hid := hsim.slotDisjointHeap s hid hsLt hhidLt
              rw [listGet?_listSet?_ne hSetR hneMap]; exact hsim.slotRel s sl hsl
            · intro h obj' hobj'
              by_cases hheq : h = hid
              · subst hheq; rw [listGet?_listSet?_eq hSetS] at hobj'; cases hobj'
                exact listGet?_listSet?_eq hSetR
              · rw [listGet?_listSet?_ne hSetS hheq] at hobj'
                have hhLt' := listGet?_some_lt hobj'
                have hneMap : hm h ≠ hm hid :=
                  fun heqMap => hheq (hsim.heapMapInj h hid hhLt' hhidLt heqMap)
                rw [listGet?_listSet?_ne hSetR hneMap]; exact hsim.heapRel h obj' hobj'
            · intro g hg
              rcases List.mem_append.mp hg with hg1 | hg2
              · have hb := hsim.globalsBounded g hg1
                cases g with | imm _ => trivial | heapRef h => dsimp only at hb ⊢; rw [hsLen] at *; omega
              · simp at hg2; subst hg2; dsimp only; rw [hsLen]; exact hhidLt
            · intro x
              have hx := hsim.varRel x
              cases habx : abs.vars x with
              | uninit => rw [habx] at hx; exact hx
              | scalar => rw [habx] at hx; exact hx
              | sretSlot _ _ => rw [habx] at hx; exact hx
              | heapRef =>
                  rw [habx] at hx; obtain ⟨h0, hl0, h1, h2⟩ := hx
                  exact ⟨h0, by rw [hsLen]; exact hl0, h1, h2⟩
      | uninit => rw [hsrc] at hchk; simp at hchk
      | sretSlot _ _ => rw [hsrc] at hchk; simp at hchk
  | computeAdd dst a b =>
      simp only [checkCallerInstr] at hchk
      split at hchk
      · contradiction
      · cases ha : abs.vars a with
        | scalar =>
            cases hb : abs.vars b with
            | scalar =>
                rw [ha, hb] at hchk; simp at hchk; cases hchk
                have hva := hsim.varRel a; rw [ha] at hva; obtain ⟨va, hra, hsa⟩ := hva
                have hvb := hsim.varRel b; rw [hb] at hvb; obtain ⟨vb, hrb, hsb⟩ := hvb
                simp only [stepCallerRef, stepCallerSret, hra, hsa, hrb, hsb, CallerOutcomeRel]
                refine ⟨sm, hm, hwf', hsim.nextSlotEq, hsim.slotDisjointHeap,
                        hsim.slotMapInj, hsim.heapMapInj, hsim.slotMapBounded, hsim.heapMapBounded,
                        hsim.slotRel, hsim.heapRel, hsim.globalsBounded, hsim.globalsRel, ?_⟩
                intro x; dsimp only
                by_cases hxd : x = dst
                · subst hxd; rw [setCallerAbsVar_eq, setVal_eq, setVal_eq]; exact ⟨va + vb, rfl, rfl⟩
                · rw [setCallerAbsVar_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd, setVal_ne _ _ _ _ hxd]
                  exact hsim.varRel x
            | uninit => rw [ha, hb] at hchk; simp at hchk
            | heapRef => rw [ha, hb] at hchk; simp at hchk
            | sretSlot _ _ => rw [ha, hb] at hchk; simp at hchk
        | uninit => rw [ha] at hchk; simp at hchk
        | heapRef => rw [ha] at hchk; simp at hchk
        | sretSlot _ _ => rw [ha] at hchk; simp at hchk
  | retScalar src =>
      simp only [checkCallerInstr] at hchk
      cases hsrc : abs.vars src with
      | scalar =>
          rw [hsrc] at hchk; simp at hchk; cases hchk
          have hvr := hsim.varRel src; rw [hsrc] at hvr; obtain ⟨v, hrv, hsv⟩ := hvr
          simp only [stepCallerRef, stepCallerSret, hrv, hsv, CallerOutcomeRel]
          exact ⟨trivial, sm, hm, hsim⟩
      | uninit => rw [hsrc] at hchk; simp at hchk
      | heapRef => rw [hsrc] at hchk; simp at hchk
      | sretSlot _ _ => rw [hsrc] at hchk; simp at hchk
  | retHandle src =>
      simp only [checkCallerInstr] at hchk
      cases hsrc : abs.vars src with
      | heapRef =>
          rw [hsrc] at hchk; simp at hchk; cases hchk
          have hvr := hsim.varRel src; rw [hsrc] at hvr
          obtain ⟨hid, _, hrv, hsv⟩ := hvr
          simp only [stepCallerRef, stepCallerSret, hrv, hsv, CallerOutcomeRel]
          exact ⟨sm, hm, hsim, rfl⟩
      | uninit => rw [hsrc] at hchk; simp at hchk
      | scalar => rw [hsrc] at hchk; simp at hchk
      | sretSlot _ _ => rw [hsrc] at hchk; simp at hchk

/-- **Multi-Step Caller Bisimulation Theorem**:
    Any caller program verified by `checkCallerFrameLocal` executes in exact bisimulation
    between `execCallerRef` (Perceus heap-boxed returns) and `execCallerSret` (Tier-3
    caller-owned `sret` returns), yielding identical observable return values, globals,
    and traps. -/
theorem caller_exec_bisimulation {sm : SlotId → HeapId} {hm : HeapId → HeapId}
    {abs abs' : CallerAbsState} {rSt : RefState} {sSt : SretState} :
    ∀ {prog : List CallerInstr},
      CallerSimRel sm hm abs rSt sSt →
      checkCallerFrameLocal abs prog = some abs' →
      ∃ absMid, CallerOutcomeRel absMid (execCallerRef rSt prog) (execCallerSret sSt prog)
  | [], hsim, hchk => by
      simp [checkCallerFrameLocal] at hchk; subst hchk
      exact ⟨abs, sm, hm, hsim⟩
  | ins :: rest, hsim, hchk => by
      simp only [checkCallerFrameLocal] at hchk
      cases hstep : checkCallerInstr abs ins with
      | none => rw [hstep] at hchk; cases hchk
      | some absMid =>
          rw [hstep] at hchk
          have hStepSim := caller_step_bisimulation hsim hstep
          simp only [execCallerRef, execCallerSret]
          cases hr : stepCallerRef rSt ins with
          | cont rSt' =>
              cases hs : stepCallerSret sSt ins with
              | cont sSt' =>
                  simp only [hr, hs, CallerOutcomeRel] at hStepSim
                  obtain ⟨sm', hm', hsim'⟩ := hStepSim
                  exact caller_exec_bisimulation hsim' hchk
              | returned _ _ => simp only [hr, hs, CallerOutcomeRel] at hStepSim
              | trap _ => simp only [hr, hs, CallerOutcomeRel] at hStepSim
          | returned vr rSt' =>
              cases hs : stepCallerSret sSt ins with
              | cont _ => simp only [hr, hs, CallerOutcomeRel] at hStepSim
              | returned vs sSt' =>
                  simp only [hr, hs] at hStepSim
                  exact ⟨absMid, hStepSim⟩
              | trap _ => simp only [hr, hs, CallerOutcomeRel] at hStepSim
          | trap kr =>
              cases hs : stepCallerSret sSt ins with
              | cont _ => simp only [hr, hs, CallerOutcomeRel] at hStepSim
              | returned _ _ => simp only [hr, hs, CallerOutcomeRel] at hStepSim
              | trap ks =>
                  simp only [hr, hs] at hStepSim
                  exact ⟨absMid, hStepSim⟩

/-! ### 4.4 Zero Heap Allocation & Zero RC Overhead Soundness Theorem -/

/-- No live variable in `abs` holds a `.heapRef`. -/
def NoHeapRefs (abs : CallerAbsState) : Prop :=
  ∀ v, abs.vars v ≠ .heapRef

theorem noHeapRefs_empty : NoHeapRefs CallerAbsState.empty := by
  intro v h; simp [CallerAbsState.empty] at h

theorem zeroHeapAndRc_empty : ZeroHeapAndRc SretState.empty.metrics := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Zero Heap Allocation & Zero RC Overhead Theorem**:
    If every call in a verified caller program is eligible for Tier-3 caller-owned `sret`
    lowering (`allCallsTier3Sret prog = true`) and the caller keeps all returned slots
    frame-local (`checkCallerFrameLocal`), then `execCallerSret` performs:
      - ZERO heap allocations (`heapAllocs = 0`),
      - ZERO RC header words (`headerWords = 0`),
      - ZERO RC operations (`rcOps = 0`),
      - AND the caller's heap remains completely empty (`sSt'.heap = []`)! -/
theorem caller_execSret_zero_heap_zero_rc {abs abs' : CallerAbsState} {sSt : SretState} :
    ∀ {prog : List CallerInstr},
      NoHeapRefs abs →
      sSt.heap = [] →
      ZeroHeapAndRc sSt.metrics →
      allCallsTier3Sret prog = true →
      checkCallerFrameLocal abs prog = some abs' →
      match execCallerSret sSt prog with
      | .cont sSt' => ZeroHeapAndRc sSt'.metrics ∧ sSt'.heap = []
      | .returned _ sSt' => ZeroHeapAndRc sSt'.metrics ∧ sSt'.heap = []
      | .trap _ => True
  | [], _, hEmptyH, hZero, _, _ => ⟨hZero, hEmptyH⟩
  | ins :: rest, hNoH, hEmptyH, hZero, hAll, hchk => by
      simp only [checkCallerFrameLocal] at hchk
      cases hstep : checkCallerInstr abs ins with
      | none => rw [hstep] at hchk; cases hchk
      | some absMid =>
          rw [hstep] at hchk
          have hStepPres :
              NoHeapRefs absMid ∧
              allCallsTier3Sret rest = true ∧
              match stepCallerSret sSt ins with
              | .cont sSt' => ZeroHeapAndRc sSt'.metrics ∧ sSt'.heap = []
              | .returned _ sSt' => ZeroHeapAndRc sSt'.metrics ∧ sSt'.heap = []
              | .trap _ => True := by
            cases ins with
            | constInt dst v =>
                simp only [checkCallerInstr] at hstep
                split at hstep
                · contradiction
                · cases hstep
                  refine ⟨?_, hAll, hZero, hEmptyH⟩
                  intro x; dsimp only
                  by_cases hxd : x = dst
                  · subst hxd; simp [setCallerAbsVar_eq]
                  · rw [setCallerAbsVar_ne _ _ _ _ hxd]; exact hNoH x
            | callAgg dst cs calleeProg =>
                simp only [allCallsTier3Sret, Bool.and_eq_true] at hAll
                obtain ⟨hTier3, hAllRest⟩ := hAll
                simp only [checkCallerInstr, hTier3, ↓reduceIte] at hstep
                split at hstep
                · contradiction
                · split at hstep
                  · rename_i hCalOk
                    cases hstep
                    refine ⟨?_, hAllRest, ?_⟩
                    · intro x; dsimp only
                      by_cases hxd : x = dst
                      · subst hxd; simp [setCallerAbsVar_eq]
                      · rw [setCallerAbsVar_ne _ _ _ _ hxd]; exact hNoH x
                    · simp only [stepCallerSret, hTier3, ↓reduceIte]
                      have hCal := callee_sret_exact_value_equiv (heap0 := []) (slots0 := sSt.slots)
                        (rGlob0 := sSt.globals) (sGlob0 := sSt.globals) (rM := sSt.metrics)
                        (sM := sSt.metrics) hCalOk
                      cases hs : execCalleeSret sSt.slots sSt.globals sSt.metrics calleeProg with
                      | trap _ => trivial
                      | returned sid slots' globals' metrics' =>
                          cases hr : execCalleeRef [] sSt.globals sSt.metrics calleeProg with
                          | trap _ => simp [hr, hs] at hCal
                          | returned hid heap' rGlob' rM' =>
                              simp only [hr, hs] at hCal
                              obtain ⟨_, _, _, _, _, _, _, _, hZH, hZHdr, hZRc⟩ := hCal
                              exact ⟨⟨by rw [hZH]; exact hZero.1,
                                      by rw [hZHdr]; exact hZero.2.1,
                                      by rw [hZRc]; exact hZero.2.2⟩, hEmptyH⟩
                  · contradiction
            | readField dst src idx =>
                simp only [checkCallerInstr] at hstep
                split at hstep
                · contradiction
                · split at hstep <;> try contradiction
                  all_goals
                    cases hstep
                    refine ⟨?_, hAll, ?_⟩
                    · intro x; dsimp only
                      by_cases hxd : x = dst
                      · subst hxd; simp [setCallerAbsVar_eq]
                      · rw [setCallerAbsVar_ne _ _ _ _ hxd]; exact hNoH x
                    · simp only [stepCallerSret]
                      cases sSt.env src with
                      | sretRef sid =>
                          dsimp only
                          cases readSretField sSt.slots sid idx with
                          | error _ => trivial
                          | ok _ => exact ⟨hZero, hEmptyH⟩
                      | heapRef hid =>
                          dsimp only
                          cases readHeapField sSt.heap hid idx with
                          | error _ => trivial
                          | ok _ => exact ⟨hZero, hEmptyH⟩
                      | uninit => trivial
                      | imm _ => trivial
            | writeField target idx valVar =>
                simp only [checkCallerInstr] at hstep
                split at hstep <;> try contradiction
                · cases hstep
                  refine ⟨hNoH, hAll, ?_⟩
                  simp only [stepCallerSret]
                  cases sSt.env target with
                  | uninit => trivial
                  | imm _ =>
                      cases sSt.env valVar <;> trivial
                  | heapRef hid =>
                      cases sSt.env valVar with
                      | imm v => simp only [hEmptyH, writeHeapField, listGet?]
                      | uninit => trivial
                      | heapRef _ => trivial
                      | sretRef _ => trivial
                  | sretRef sid =>
                      cases sSt.env valVar with
                      | imm v =>
                          dsimp only
                          cases writeSretField sSt.slots sid idx v with
                          | error _ => trivial
                          | ok _ => exact ⟨hZero, hEmptyH⟩
                      | uninit => trivial
                      | heapRef _ => trivial
                      | sretRef _ => trivial
                · rename_i hH _
                  exact absurd hH (hNoH target)
            | moveVar dst src =>
                simp only [checkCallerInstr] at hstep
                split at hstep
                · contradiction
                · split at hstep
                  · contradiction
                  · cases hsrc : abs.vars src with
                    | uninit => rw [hsrc] at hstep; simp at hstep
                    | heapRef => exact absurd hsrc (hNoH src)
                    | scalar =>
                        rw [hsrc] at hstep; simp at hstep; cases hstep
                        refine ⟨?_, hAll, ?_⟩
                        · intro x; dsimp only
                          by_cases hxd : x = dst
                          · subst hxd; simp [setCallerAbsVar_eq]
                          · rw [setCallerAbsVar_ne _ _ _ _ hxd]
                            by_cases hxs : x = src
                            · subst hxs; simp [setCallerAbsVar_eq]
                            · rw [setCallerAbsVar_ne _ _ _ _ hxs]; exact hNoH x
                        · simp only [stepCallerSret]
                          cases sSt.env src <;> simp [hZero, hEmptyH]
                    | sretSlot sid w =>
                        rw [hsrc] at hstep; simp at hstep; cases hstep
                        refine ⟨?_, hAll, ?_⟩
                        · intro x; dsimp only
                          by_cases hxd : x = dst
                          · subst hxd; simp [setCallerAbsVar_eq]
                          · rw [setCallerAbsVar_ne _ _ _ _ hxd]
                            by_cases hxs : x = src
                            · subst hxs; simp [setCallerAbsVar_eq]
                            · rw [setCallerAbsVar_ne _ _ _ _ hxs]; exact hNoH x
                        · simp only [stepCallerSret]
                          cases sSt.env src <;> simp [hZero, hEmptyH]
            | dupVar dst src =>
                simp only [checkCallerInstr] at hstep
                split at hstep
                · contradiction
                · cases hsrc : abs.vars src with
                  | heapRef => exact absurd hsrc (hNoH src)
                  | uninit => rw [hsrc] at hstep; simp at hstep
                  | scalar => rw [hsrc] at hstep; simp at hstep
                  | sretSlot _ _ => rw [hsrc] at hstep; simp at hstep
            | dropVar src =>
                simp only [checkCallerInstr] at hstep
                cases hsrc : abs.vars src with
                | heapRef => exact absurd hsrc (hNoH src)
                | uninit => rw [hsrc] at hstep; simp at hstep
                | scalar => rw [hsrc] at hstep; simp at hstep
                | sretSlot sid w =>
                    rw [hsrc] at hstep; simp at hstep; cases hstep
                    refine ⟨?_, hAll, ?_⟩
                    · intro x; dsimp only
                      by_cases hxs : x = src
                      · subst hxs; simp [setCallerAbsVar_eq]
                      · rw [setCallerAbsVar_ne _ _ _ _ hxs]; exact hNoH x
                    · simp only [stepCallerSret]
                      cases sSt.env src with
                      | sretRef sid' =>
                          dsimp only
                          cases dropSretSlot sSt.slots sid' with
                          | error _ => trivial
                          | ok slots' => exact ⟨hZero, hEmptyH⟩
                      | heapRef hid => simp only [hEmptyH, dropHeapObj, listGet?]
                      | uninit => trivial
                      | imm _ => trivial
            | storeToGlobal src =>
                simp only [checkCallerInstr] at hstep
                cases hsrc : abs.vars src with
                | heapRef => exact absurd hsrc (hNoH src)
                | uninit => rw [hsrc] at hstep; simp at hstep
                | sretSlot _ _ => rw [hsrc] at hstep; simp at hstep
                | scalar =>
                    rw [hsrc] at hstep; simp at hstep; cases hstep
                    refine ⟨hNoH, hAll, ?_⟩
                    simp only [stepCallerSret]
                    cases sSt.env src with
                    | imm _ => exact ⟨hZero, hEmptyH⟩
                    | heapRef hid => rw [hEmptyH]; simp [dupHeapObj, listGet?]
                    | sretRef _ => trivial
                    | uninit => trivial
            | computeAdd dst a b =>
                simp only [checkCallerInstr] at hstep
                split at hstep
                · contradiction
                · split at hstep <;> try contradiction
                  cases hstep
                  refine ⟨?_, hAll, ?_⟩
                  · intro x; dsimp only
                    by_cases hxd : x = dst
                    · subst hxd; simp [setCallerAbsVar_eq]
                    · rw [setCallerAbsVar_ne _ _ _ _ hxd]; exact hNoH x
                  · simp only [stepCallerSret]
                    cases sSt.env a <;> cases sSt.env b <;> simp [hZero, hEmptyH]
            | retScalar src =>
                simp only [checkCallerInstr] at hstep
                split at hstep <;> try contradiction
                cases hstep
                refine ⟨hNoH, hAll, ?_⟩
                simp only [stepCallerSret]
                cases sSt.env src <;> simp [hZero, hEmptyH]
            | retHandle src =>
                simp only [checkCallerInstr] at hstep
                cases hsrc : abs.vars src with
                | heapRef => exact absurd hsrc (hNoH src)
                | uninit => rw [hsrc] at hstep; simp at hstep
                | scalar => rw [hsrc] at hstep; simp at hstep
                | sretSlot _ _ => rw [hsrc] at hstep; simp at hstep
          obtain ⟨hNoHMid, hAllRest, hStepZero⟩ := hStepPres
          simp only [execCallerSret]
          cases hs : stepCallerSret sSt ins with
          | cont sSt' =>
              simp only [hs] at hStepZero
              exact caller_execSret_zero_heap_zero_rc hNoHMid hStepZero.2 hStepZero.1 hAllRest hchk
          | returned v sSt' =>
              simp only [hs] at hStepZero
              exact hStepZero
          | trap _ => trivial

/-- **Master Soundness Theorem (`master_tier3_caller_sret_return_zero_heap_sound`)**:
    For every caller program verified by `checkCallerFrameLocal` whose calls all satisfy
    `canLowerTier3CallerSret` (`> 4`-word structs/tuples escaping callee ONLY via E1,
    kept frame-local by the caller with disjoint `sret` slots):
      1. Exact value, global, and trap bisimulation with the reference Perceus
         heap-boxed return machine (`CallerOutcomeRel`),
      2. ZERO heap allocations (`heapAllocs = 0`), ZERO RC header words (`headerWords = 0`),
         ZERO RC operations (`rcOps = 0`), and empty heap (`heap = []`) throughout execution. -/
theorem master_tier3_caller_sret_return_zero_heap_sound {prog : List CallerInstr}
    {abs' : CallerAbsState}
    (hAll : allCallsTier3Sret prog = true)
    (hchk : checkCallerFrameLocal CallerAbsState.empty prog = some abs') :
    (∃ absMid, CallerOutcomeRel absMid (execCallerRef RefState.empty prog)
                                       (execCallerSret SretState.empty prog)) ∧
    (match execCallerSret SretState.empty prog with
     | .cont sSt' => ZeroHeapAndRc sSt'.metrics ∧ sSt'.heap = []
     | .returned _ sSt' => ZeroHeapAndRc sSt'.metrics ∧ sSt'.heap = []
     | .trap _ => True) := by
  exact ⟨caller_exec_bisimulation callerSimRel_empty hchk,
         caller_execSret_zero_heap_zero_rc noHeapRefs_empty rfl zeroHeapAndRc_empty hAll hchk⟩

/-! ## Section 5: Positive End-to-End Witnesses & Negative-Control Counterexamples (`decide`) -/

private def tier3StructCalleeProf (n : Nat) : CalleeSretProfile :=
  { layout := { kind := .structAgg, wordCount := n }
  , calleeEscape := .e1ReturnOnly
  , linearUnique := true
  , withinStackLimit := true
  , hasFinalizer := false }

private def tier3TupleCalleeProf (n : Nat) : CalleeSretProfile :=
  { layout := { kind := .tupleAgg, wordCount := n }
  , calleeEscape := .e1ReturnOnly
  , linearUnique := true
  , withinStackLimit := true
  , hasFinalizer := false }

private def tier3StructCallSite (n : Nat) : CallSiteProfile :=
  { callee := tier3StructCalleeProf n
  , callerUse := .callerFrameLocal
  , sretSlotDisjoint := true }

private def tier3TupleCallSite (n : Nat) : CallSiteProfile :=
  { callee := tier3TupleCalleeProf n
  , callerUse := .callerFrameLocal
  , sretSlotDisjoint := true }

private def escapingE2CallSite (n : Nat) : CallSiteProfile :=
  { callee := { layout := { kind := .structAgg, wordCount := n }
              , calleeEscape := .e2HeapStore
              , linearUnique := true
              , withinStackLimit := true
              , hasFinalizer := false }
  , callerUse := .callerFrameLocal
  , sretSlotDisjoint := true }

private def refRetVal : RefOutcome → Option ObsVal
  | .returned v _ => some v | _ => none

private def sretRetVal : SretOutcome → Option ObsVal
  | .returned v _ => some v | _ => none

private def sretTrapOf : SretOutcome → Option TrapKind
  | .trap k => some k | _ => none

private def refMetricsOf : RefOutcome → Option CostMetrics
  | .cont st => some st.metrics
  | .returned _ st => some st.metrics
  | .trap _ => none

private def sretMetricsOf : SretOutcome → Option CostMetrics
  | .cont st => some st.metrics
  | .returned _ st => some st.metrics
  | .trap _ => none

/-- Positive Witness 1: 5-word struct (`> 4` words) constructed & mutated in callee,
    escaping ONLY via E1, consumed & dropped frame-locally in caller.
    Exact return value `120` with 0 heap allocs, 0 RC header words, and 0 RC ops
    (vs. Perceus 1 heap alloc, 1 header word, 1 RC drop op). -/
theorem witness1_5word_struct_e1_sret_zero_heap :
    let callee : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3StructCalleeProf 5) [10, 20, 30, 40, 50]
      , .constInt 1 110
      , .writeField 0 4 1
      , .retAgg 0 ]
    let caller : List CallerInstr :=
      [ .callAgg 0 (tier3StructCallSite 5) callee
      , .readField 1 0 0
      , .readField 2 0 4
      , .computeAdd 3 1 2
      , .dropVar 0
      , .retScalar 3 ]
    (checkCallerFrameLocal CallerAbsState.empty caller).isSome = true ∧
    allCallsTier3Sret caller = true ∧
    refRetVal (execCallerRef RefState.empty caller) = some (.imm 120) ∧
    sretRetVal (execCallerSret SretState.empty caller) = some (.imm 120) ∧
    refMetricsOf (execCallerRef RefState.empty caller) =
      some { heapAllocs := 1, stackAllocs := 0, headerWords := 1, payloadWords := 5
           , rcOps := 1, elidedRcOps := 0 } ∧
    sretMetricsOf (execCallerSret SretState.empty caller) =
      some { heapAllocs := 0, stackAllocs := 1, headerWords := 0, payloadWords := 5
           , rcOps := 0, elidedRcOps := 1 } := by decide

/-- Positive Witness 2: Two Tier-3 `> 4`-word returns (a 6-word tuple + an 8-word struct)
    in the same caller frame with `moveVar`, field reads/writes, and `dropVar`.
    Exact return value `707`, 0 heap allocs, 0 RC header words, 0 RC ops
    (saving 2 heap allocs, 2 RC headers, and 2 RC drop ops). -/
theorem witness2_two_wide_returns_tuple_and_struct_zero_heap :
    let calleeTuple6 : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3TupleCalleeProf 6) [1, 2, 3, 4, 5, 7]
      , .retAgg 0 ]
    let calleeStruct8 : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3StructCalleeProf 8) [100, 200, 300, 400, 500, 600, 700, 800]
      , .retAgg 0 ]
    let caller : List CallerInstr :=
      [ .callAgg 0 (tier3TupleCallSite 6) calleeTuple6
      , .callAgg 1 (tier3StructCallSite 8) calleeStruct8
      , .moveVar 2 0
      , .readField 3 2 5
      , .readField 4 1 6
      , .computeAdd 5 3 4
      , .dropVar 2
      , .dropVar 1
      , .retScalar 5 ]
    (checkCallerFrameLocal CallerAbsState.empty caller).isSome = true ∧
    allCallsTier3Sret caller = true ∧
    refRetVal (execCallerRef RefState.empty caller) = some (.imm 707) ∧
    sretRetVal (execCallerSret SretState.empty caller) = some (.imm 707) ∧
    refMetricsOf (execCallerRef RefState.empty caller) =
      some { heapAllocs := 2, stackAllocs := 0, headerWords := 2, payloadWords := 14
           , rcOps := 2, elidedRcOps := 0 } ∧
    sretMetricsOf (execCallerSret SretState.empty caller) =
      some { heapAllocs := 0, stackAllocs := 2, headerWords := 0, payloadWords := 14
           , rcOps := 0, elidedRcOps := 2 } := by decide

/-- Positive Witness 3: Mixed caller program combining ONE Tier-3 E1 `sret` 5-word struct
    and ONE E2-escaping 5-word struct (stored to global inside callee).
    Selective lowering preserves exact return value `55` while eliminating the E1 struct's
    heap allocation, RC header word, and drop RC op. -/
theorem witness3_mixed_tier3_sret_and_escaping_e2_selective :
    let calleeE2 : List CalleeInstr :=
      [ .allocRetAgg 0 (escapingE2CallSite 5).callee [11, 22, 33, 44, 55]
      , .storeToGlobal 0
      , .retAgg 0 ]
    let calleeE1 : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3StructCalleeProf 5) [1, 2, 3, 4, 44]
      , .retAgg 0 ]
    let caller : List CallerInstr :=
      [ .callAgg 0 (escapingE2CallSite 5) calleeE2
      , .callAgg 1 (tier3StructCallSite 5) calleeE1
      , .readField 2 0 0
      , .readField 3 1 4
      , .computeAdd 4 2 3
      , .dropVar 1
      , .dropVar 0
      , .retScalar 4 ]
    (checkCallerFrameLocal CallerAbsState.empty caller).isSome = true ∧
    refRetVal (execCallerRef RefState.empty caller) = some (.imm 55) ∧
    sretRetVal (execCallerSret SretState.empty caller) = some (.imm 55) ∧
    refMetricsOf (execCallerRef RefState.empty caller) =
      some { heapAllocs := 2, stackAllocs := 0, headerWords := 2, payloadWords := 10
           , rcOps := 3, elidedRcOps := 0 } ∧
    sretMetricsOf (execCallerSret SretState.empty caller) =
      some { heapAllocs := 1, stackAllocs := 1, headerWords := 1, payloadWords := 10
           , rcOps := 2, elidedRcOps := 1 } := by decide

/-! ### Negative-Control Counterexamples (`decide`) -/

/-- CE1 (`> 4` Word-Count Guard):
    A 4-word struct (`wordCount = 4`, NOT `> 4`) is rejected by `calleeEligibleForTier3Sret`
    and `canLowerTier3CallerSret` (falls outside Tier-3 `sret`, handled by register SROA). -/
theorem ce1_le4_word_struct_rejected_by_tier3_sret :
    let cs4 := tier3StructCallSite 4
    calleeEligibleForTier3Sret cs4.callee = false ∧
    canLowerTier3CallerSret cs4 = false ∧
    selectLowering cs4 = .heapBoxedRC := by decide

/-- CE2 (Callee E1-Only Escape Guard):
    A 5-word struct that escapes via E2 (`storeToGlobal` inside callee) is rejected by
    `checkCalleeE1` and `checkCallerFrameLocal`; forcing Tier-3 `sret` execution traps
    with `.escapingSretRef` while Perceus succeeds and returns `15`. -/
theorem ce2_callee_e2_global_escape_rejected_and_traps :
    let badCallee : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3StructCalleeProf 5) [15, 2, 3, 4, 5]
      , .storeToGlobal 0
      , .retAgg 0 ]
    let forcedCaller : List CallerInstr :=
      [ .callAgg 0 (tier3StructCallSite 5) badCallee
      , .readField 1 0 0
      , .dropVar 0
      , .retScalar 1 ]
    checkCalleeE1 5 badCallee = false ∧
    checkCallerFrameLocal CallerAbsState.empty forcedCaller = none ∧
    refRetVal (execCallerRef RefState.empty forcedCaller) = some (.imm 15) ∧
    sretTrapOf (execCallerSret SretState.empty forcedCaller) = some .escapingSretRef := by decide

/-- CE3 (Caller Frame-Local Guard — Global Escape):
    A 5-word struct returned via E1 where the caller stores the returned `sret` handle
    into a global is rejected by `canLowerTier3CallerSret` (when annotated) and by
    `checkCallerFrameLocal`; forcing Tier-3 `sret` traps with `.escapingSretRef` while
    Perceus succeeds and returns `77`. -/
theorem ce3_caller_global_escape_rejected_and_traps :
    let badCs : CallSiteProfile :=
      { callee := tier3StructCalleeProf 5
      , callerUse := .callerEscapesGlobal
      , sretSlotDisjoint := true }
    let goodCallee : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3StructCalleeProf 5) [77, 1, 2, 3, 4]
      , .retAgg 0 ]
    let forcedCaller : List CallerInstr :=
      [ .callAgg 0 (tier3StructCallSite 5) goodCallee
      , .storeToGlobal 0
      , .readField 1 0 0
      , .retScalar 1 ]
    canLowerTier3CallerSret badCs = false ∧
    checkCallerFrameLocal CallerAbsState.empty forcedCaller = none ∧
    refRetVal (execCallerRef RefState.empty forcedCaller) = some (.imm 77) ∧
    sretTrapOf (execCallerSret SretState.empty forcedCaller) = some .escapingSretRef := by decide

/-- CE4 (Caller Frame-Local Guard — Dangling `sret` Return):
    Returning the caller-owned `sret` handle out of the caller's own frame (`retHandle`)
    is rejected by `checkCallerFrameLocal`; forcing Tier-3 `sret` traps with
    `.danglingSretReturn` (stack frame popped!) while Perceus validly returns `.heapRef 0`. -/
theorem ce4_caller_dangling_sret_return_rejected_and_traps :
    let goodCallee : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3StructCalleeProf 5) [1, 2, 3, 4, 5]
      , .retAgg 0 ]
    let forcedCaller : List CallerInstr :=
      [ .callAgg 0 (tier3StructCallSite 5) goodCallee
      , .retHandle 0 ]
    checkCallerFrameLocal CallerAbsState.empty forcedCaller = none ∧
    refRetVal (execCallerRef RefState.empty forcedCaller) = some (.heapRef 0) ∧
    sretTrapOf (execCallerSret SretState.empty forcedCaller) = some .danglingSretReturn := by decide

/-- CE5 (Caller Linear Ownership Guard — `dupVar` Alias Causes Use-After-Free):
    Duplicating a header-free `sret` slot in the caller is rejected by `checkCallerFrameLocal`;
    forcing it traps with `.illegalSretDup` in `execCallerSret`, and silently aliasing it
    in `execCallerSretUnsafeAlias` causes `.useAfterFree` after dropping the first alias,
    whereas Perceus retains `rc = 1` and returns `42`. -/
theorem ce5_caller_dup_alias_use_after_free :
    let goodCallee : List CalleeInstr :=
      [ .allocRetAgg 0 (tier3StructCalleeProf 5) [42, 1, 2, 3, 4]
      , .retAgg 0 ]
    let forcedCaller : List CallerInstr :=
      [ .callAgg 0 (tier3StructCallSite 5) goodCallee
      , .dupVar 1 0
      , .dropVar 0
      , .readField 2 1 0
      , .retScalar 2 ]
    checkCallerFrameLocal CallerAbsState.empty forcedCaller = none ∧
    refRetVal (execCallerRef RefState.empty forcedCaller) = some (.imm 42) ∧
    sretTrapOf (execCallerSret SretState.empty forcedCaller) = some .illegalSretDup ∧
    sretTrapOf (execCallerSretUnsafeAlias SretState.empty forcedCaller) = some .useAfterFree := by decide

/-- CE6 (`sret` Slot Disjointness Guard — Aliasing Input Argument Clobbers Result):
    Violating `sretSlotDisjoint = false` is rejected by `canLowerTier3CallerSret`.
    Constructively, if a caller passes an `sret` slot that aliases an input 5-word struct
    `[10, 20, 30, 40, 50]`, writing `out[0] := 999` before reading `inp[0]` corrupts
    `out[1]` to `1000` instead of the exact reference value `11` (`[999, 1000, ...] ≠ [999, 11, ...]`). -/
theorem ce6_sret_slot_aliasing_arg_clobbers_value :
    let aliasedCs : CallSiteProfile :=
      { callee := tier3StructCalleeProf 5
      , callerUse := .callerFrameLocal
      , sretSlotDisjoint := false }
    let inp : List Int := [10, 20, 30, 40, 50]
    canLowerTier3CallerSret aliasedCs = false ∧
    runDisjointRefTransform inp = [999, 11, 0, 0, 0] ∧
    runAliasedSretTransform inp = [999, 1000, 30, 40, 50] ∧
    runAliasedSretTransform inp ≠ runDisjointRefTransform inp := by decide

end ZedVerify.Tier3CallerSretReturnZeroHeapSound
