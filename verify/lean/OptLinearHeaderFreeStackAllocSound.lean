/-
  Wave 72 — Zero-Trust Lean 4.36.0 Formal Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptLinearHeaderFreeStackAllocSound.lean

  Beyond-Perceus Non-Escaping Linear Value Zero-RC Header-Free Stack Allocation:
  Formalizes Zed's static linear-ownership and non-escape promotion pass, proving
  that values with single linear ownership, statically bounded layout, and no
  escaping aliases require:
    1. ZERO reference-count (RC) header words (`headerWords = 0`, saving 1 word
       per promoted allocation relative to Perceus's 1-word RC header),
    2. ZERO `dup`/`drop` RC operations (`rcOps = 0` for all promoted values),
    3. ZERO heap allocations (`heapAllocs = 0` for all promoted values),
    4. Exact operational bisimulation with the reference Perceus RC heap machine
       (identical return values, identical globals, identical traps, and identical
       observable behavior across arbitrary instruction sequences, including mixed
       programs containing both promoted linear stack values and heap RC values).

  Structure:
    - Section 1: Value Shapes, Memory Layouts, Ownership & Escape Lattices, and
                 the Fail-Closed Promotion Gate (`canElideHeaderToStack`).
    - Section 2: Concrete Frame IR (`Instr`) and Decidable Linear Non-Escape
                 Verifier (`checkLinearInstr`, `checkLinearProg`) with `AbsWellFormed`
                 preservation (unique linear ownership invariant).
    - Section 3: Dual-World Concrete Operational Semantics:
                 * Reference Perceus RC Heap Machine (`PerceusState`, `stepPerceus`)
                 * Header-Free Linear Stack Machine (`OptState`, `stepOpt`)
                 * Unchecked Aliasing Stack Machine (`stepOptUnsafeAlias`, for
                   negative-control use-after-free counterexample)
    - Section 4: Simulation Relation (`SimRel`), Step-by-Step & Multi-Step
                 Bisimulation Theorems, and Exact Cost/Zero-Overhead Corollaries
                 (`execOpt_pure_linear_zero_rc_zero_heap`,
                  `master_linear_header_free_stack_sound`).
    - Section 5: Positive End-to-End Witnesses & Six Constructive Negative-Control
                 Counterexample Theorems (`decide`) proving no safety guard can be
                 weakened.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptLinearHeaderFreeStackAllocSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptLinearHeaderFreeStackAllocSound.lean
-/

namespace ZedVerify.OptLinearHeaderFreeStackAllocSound

/-! ## Section 1: Value Shapes, Layouts, Ownership/Escape Lattice & Promotion Gate -/

/-- Aggregate value shapes analyzed by Beyond-Perceus linear stack promotion. -/
inductive ValShape where
  | structVal (fields : Nat)
  | tupleVal (arity : Nat)
  | fixedVec (len : Nat)
  | dynBuf (len : Nat)
  deriving DecidableEq, Repr

/-- Number of 64-bit payload words occupied by a value shape. -/
def ValShape.payloadWords : ValShape → Nat
  | .structVal n => n
  | .tupleVal n  => n
  | .fixedVec n  => n
  | .dynBuf n    => n

/-- True iff the aggregate has a compile-time-fixed stack-allocatable size. -/
def ValShape.hasStaticSize : ValShape → Bool
  | .structVal _ => true
  | .tupleVal _  => true
  | .fixedVec _  => true
  | .dynBuf _    => false

/-- Static ownership classification for an allocation site. -/
inductive OwnershipKind where
  | linearUnique
  | sharedRC
  | borrowedAlias
  deriving DecidableEq, Repr

/-- Static escape classification for an allocation site. -/
inductive EscapeKind where
  | frameLocal
  | escapesReturn
  | escapesHeapStore
  | escapesCall
  | escapesAddrTaken
  deriving DecidableEq, Repr

/-- Lowering placement selected by the Beyond-Perceus pass. -/
inductive Placement where
  | heapRC
  | stackHeaderFree
  deriving DecidableEq, Repr

/-- Number of RC header words required by a placement (1 for Perceus heap, 0 for stack). -/
def headerWordsOf : Placement → Nat
  | .heapRC          => 1
  | .stackHeaderFree => 0

/-- Total machine words allocated (RC header + payload) for a placement and shape. -/
def totalWordsOf (pl : Placement) (sh : ValShape) : Nat :=
  headerWordsOf pl + sh.payloadWords

/-- Static allocation profile attached to each `alloc` instruction. -/
structure AllocProfile where
  shape : ValShape
  ownership : OwnershipKind
  escape : EscapeKind
  withinStackLimit : Bool
  deriving DecidableEq, Repr

def isSingleLinearOwner (o : OwnershipKind) : Bool :=
  match o with
  | .linearUnique => true
  | _ => false

def isNonEscaping (e : EscapeKind) : Bool :=
  match e with
  | .frameLocal => true
  | _ => false

/-- Fail-closed gate for zero-RC header-free stack allocation. -/
def canElideHeaderToStack (p : AllocProfile) : Bool :=
  p.shape.hasStaticSize &&
  isSingleLinearOwner p.ownership &&
  isNonEscaping p.escape &&
  p.withinStackLimit

/-- Placement selector driven by `canElideHeaderToStack`. -/
def selectPlacement (p : AllocProfile) : Placement :=
  if canElideHeaderToStack p then .stackHeaderFree else .heapRC

theorem canElideHeaderToStack_iff (p : AllocProfile) :
    canElideHeaderToStack p = true ↔
      p.shape.hasStaticSize = true ∧
      p.ownership = .linearUnique ∧
      p.escape = .frameLocal ∧
      p.withinStackLimit = true := by
  unfold canElideHeaderToStack isSingleLinearOwner isNonEscaping
  cases hO : p.ownership <;> cases hE : p.escape <;> simp

theorem selectPlacement_headerWords_zero (p : AllocProfile)
    (h : canElideHeaderToStack p = true) :
    headerWordsOf (selectPlacement p) = 0 := by
  simp [selectPlacement, h, headerWordsOf]

theorem selectPlacement_saves_one_header_word (p : AllocProfile)
    (h : canElideHeaderToStack p = true) :
    totalWordsOf (selectPlacement p) p.shape + 1 = totalWordsOf .heapRC p.shape := by
  simp [selectPlacement, h, totalWordsOf, headerWordsOf, Nat.add_comm]

theorem selectPlacement_payload_preserved (p : AllocProfile)
    (h : canElideHeaderToStack p = true) :
    totalWordsOf (selectPlacement p) p.shape = p.shape.payloadWords := by
  simp [selectPlacement, h, totalWordsOf, headerWordsOf]

/-! ## Section 2: Concrete Frame IR & Decidable Linear Non-Escape Verifier -/

abbrev Var := Nat

/-- Concrete activation-frame IR instructions. -/
inductive Instr where
  | constInt (dst : Var) (v : Int)
  | alloc (dst : Var) (prof : AllocProfile) (init : List Int)
  | readField (dst : Var) (src : Var) (idx : Nat)
  | writeField (target : Var) (idx : Nat) (valVar : Var)
  | moveVar (dst : Var) (src : Var)
  | dupVar (dst : Var) (src : Var)
  | dropVar (src : Var)
  | storeToGlobal (src : Var)
  | computeAdd (dst : Var) (a b : Var)
  | retVar (src : Var)
  deriving DecidableEq, Repr

/-- Abstract value classification tracked by the static linear verifier. -/
inductive AbsVal where
  | uninit
  | scalar
  | heapRef
  | linearLocal (oid : Nat)
  deriving DecidableEq, Repr

def AbsVal.isLinearLocal : AbsVal → Bool
  | .linearLocal _ => true
  | _ => false

/-- Decidable abstract state for linear ownership and non-escape checking. -/
structure AbsState where
  vars : Var → AbsVal
  nextId : Nat

def AbsState.empty : AbsState :=
  { vars := fun _ => .uninit, nextId := 0 }

def setAbsVar (m : Var → AbsVal) (x : Var) (v : AbsVal) : Var → AbsVal :=
  fun y => if y == x then v else m y

/--
  Decidable single-instruction verifier enforcing:
    1. No live linear-local owner is silently overwritten (prevents leaks).
    2. `dupVar` is forbidden on linear-local values (enforces single ownership).
    3. `storeToGlobal` and `retVar` are forbidden on linear-local values (enforces non-escape).
    4. `moveVar` transfers unique ownership and invalidates the source variable.
    5. `dropVar` consumes the unique linear owner.
-/
def checkLinearInstr (st : AbsState) (ins : Instr) : Option AbsState :=
  match ins with
  | .constInt dst _ =>
      if (st.vars dst).isLinearLocal then none
      else some { st with vars := setAbsVar st.vars dst .scalar }
  | .alloc dst prof init =>
      if (st.vars dst).isLinearLocal then none
      else if init.length != prof.shape.payloadWords then none
      else if canElideHeaderToStack prof then
        some { vars := setAbsVar st.vars dst (.linearLocal st.nextId), nextId := st.nextId + 1 }
      else
        some { vars := setAbsVar st.vars dst .heapRef, nextId := st.nextId + 1 }
  | .readField dst src _ =>
      if (st.vars dst).isLinearLocal then none
      else
        match st.vars src with
        | .linearLocal _ | .heapRef =>
            some { st with vars := setAbsVar st.vars dst .scalar }
        | _ => none
  | .writeField target _ valVar =>
      match st.vars target, st.vars valVar with
      | .linearLocal _, .scalar => some st
      | .heapRef, .scalar => some st
      | _, _ => none
  | .moveVar dst src =>
      if dst == src then none
      else if (st.vars dst).isLinearLocal then none
      else
        match st.vars src with
        | .linearLocal oid =>
            let m1 := setAbsVar st.vars src .uninit
            some { st with vars := setAbsVar m1 dst (.linearLocal oid) }
        | .heapRef =>
            let m1 := setAbsVar st.vars src .uninit
            some { st with vars := setAbsVar m1 dst .heapRef }
        | .scalar =>
            let m1 := setAbsVar st.vars src .uninit
            some { st with vars := setAbsVar m1 dst .scalar }
        | .uninit => none
  | .dupVar dst src =>
      if (st.vars dst).isLinearLocal then none
      else
        match st.vars src with
        | .heapRef => some { st with vars := setAbsVar st.vars dst .heapRef }
        | _ => none
  | .dropVar src =>
      match st.vars src with
      | .linearLocal _ => some { st with vars := setAbsVar st.vars src .uninit }
      | .heapRef => some { st with vars := setAbsVar st.vars src .uninit }
      | _ => none
  | .storeToGlobal src =>
      match st.vars src with
      | .scalar | .heapRef => some st
      | _ => none
  | .computeAdd dst a b =>
      if (st.vars dst).isLinearLocal then none
      else
        match st.vars a, st.vars b with
        | .scalar, .scalar => some { st with vars := setAbsVar st.vars dst .scalar }
        | _, _ => none
  | .retVar src =>
      match st.vars src with
      | .scalar | .heapRef => some st
      | _ => none

/-- Decidable whole-program linear non-escape verifier. -/
def checkLinearProg (st : AbsState) : List Instr → Option AbsState
  | [] => some st
  | ins :: rest =>
      match checkLinearInstr st ins with
      | none => none
      | some st' => checkLinearProg st' rest

/-- Well-formedness invariant of `AbsState`: bounded linear IDs and unique linear ownership. -/
structure AbsWellFormed (st : AbsState) : Prop where
  idBounded : ∀ v oid, st.vars v = .linearLocal oid → oid < st.nextId
  uniqueOwner : ∀ v1 v2 oid, st.vars v1 = .linearLocal oid → st.vars v2 = .linearLocal oid → v1 = v2

theorem absWellFormed_empty : AbsWellFormed AbsState.empty := by
  refine ⟨?_, ?_⟩
  · intro v oid h; simp [AbsState.empty] at h
  · intro v1 v2 oid h1; simp [AbsState.empty] at h1

private theorem setAbsVar_eq (m : Var → AbsVal) (x : Var) (v : AbsVal) :
    setAbsVar m x v x = v := by
  simp [setAbsVar]

private theorem setAbsVar_ne (m : Var → AbsVal) (x y : Var) (v : AbsVal) (h : y ≠ x) :
    setAbsVar m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setAbsVar, hbeq]

private theorem absWellFormed_set_nonLinear {st : AbsState} {dst : Var} {v : AbsVal} {nid : Nat}
    (hwf : AbsWellFormed st) (hn : ∀ oid, v ≠ .linearLocal oid) (hle : st.nextId ≤ nid) :
    AbsWellFormed { vars := setAbsVar st.vars dst v, nextId := nid } := by
  refine ⟨?_, ?_⟩
  · intro x oid hx; dsimp only at hx ⊢
    by_cases hxd : x = dst
    · subst hxd; rw [setAbsVar_eq] at hx; exact absurd hx (hn oid)
    · rw [setAbsVar_ne _ _ _ _ hxd] at hx
      have hb := hwf.idBounded x oid hx; omega
  · intro v1 v2 oid h1 h2; dsimp only at h1 h2
    by_cases hv1 : v1 = dst
    · subst hv1; rw [setAbsVar_eq] at h1; exact absurd h1 (hn oid)
    · by_cases hv2 : v2 = dst
      · subst hv2; rw [setAbsVar_eq] at h2; exact absurd h2 (hn oid)
      · rw [setAbsVar_ne _ _ _ _ hv1] at h1
        rw [setAbsVar_ne _ _ _ _ hv2] at h2
        exact hwf.uniqueOwner v1 v2 oid h1 h2

/-- `checkLinearInstr` preserves `AbsWellFormed` (single unique owner per linear ID). -/
theorem checkLinearInstr_preserves_wf {st st' : AbsState} {ins : Instr}
    (hwf : AbsWellFormed st) (hchk : checkLinearInstr st ins = some st') :
    AbsWellFormed st' := by
  cases ins with
  | constInt dst v =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · cases hchk
        exact absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (Nat.le_refl _)
  | alloc dst prof init =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · contradiction
        · split at hchk
          · cases hchk
            refine ⟨?_, ?_⟩
            · intro x oid hx; dsimp only at hx ⊢
              by_cases hxd : x = dst
              · subst hxd; rw [setAbsVar_eq] at hx; cases hx; omega
              · rw [setAbsVar_ne _ _ _ _ hxd] at hx
                have hb := hwf.idBounded x oid hx; omega
            · intro v1 v2 oid h1 h2; dsimp only at h1 h2
              by_cases hv1 : v1 = dst
              · by_cases hv2 : v2 = dst
                · exact hv1.trans hv2.symm
                · rw [hv1, setAbsVar_eq] at h1; cases h1
                  rw [setAbsVar_ne _ _ _ _ hv2] at h2
                  have hb := hwf.idBounded v2 st.nextId h2; omega
              · by_cases hv2 : v2 = dst
                · rw [hv2, setAbsVar_eq] at h2; cases h2
                  rw [setAbsVar_ne _ _ _ _ hv1] at h1
                  have hb := hwf.idBounded v1 st.nextId h1; omega
                · rw [setAbsVar_ne _ _ _ _ hv1] at h1
                  rw [setAbsVar_ne _ _ _ _ hv2] at h2
                  exact hwf.uniqueOwner v1 v2 oid h1 h2
          · cases hchk
            exact absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (by omega)
  | readField dst src idx =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk <;> try contradiction
        all_goals
          cases hchk
          exact absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (Nat.le_refl _)
  | writeField target idx valVar =>
      simp only [checkLinearInstr] at hchk
      split at hchk <;> try contradiction
      all_goals cases hchk; exact hwf
  | moveVar dst src =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · contradiction
        · cases hsrc : st.vars src with
          | linearLocal lid =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              refine ⟨?_, ?_⟩
              · intro x oid hx; dsimp only at hx ⊢
                by_cases hxd : x = dst
                · subst hxd; rw [setAbsVar_eq] at hx; cases hx
                  exact hwf.idBounded src lid hsrc
                · rw [setAbsVar_ne _ _ _ _ hxd] at hx
                  by_cases hxs : x = src
                  · subst hxs; rw [setAbsVar_eq] at hx; cases hx
                  · rw [setAbsVar_ne _ _ _ _ hxs] at hx
                    exact hwf.idBounded x oid hx
              · intro v1 v2 oid h1 h2; dsimp only at h1 h2
                by_cases hv1 : v1 = dst
                · by_cases hv2 : v2 = dst
                  · exact hv1.trans hv2.symm
                  · rw [hv1, setAbsVar_eq] at h1; cases h1
                    rw [setAbsVar_ne _ _ _ _ hv2] at h2
                    by_cases hv2s : v2 = src
                    · rw [hv2s, setAbsVar_eq] at h2; cases h2
                    · rw [setAbsVar_ne _ _ _ _ hv2s] at h2
                      exact absurd (hwf.uniqueOwner v2 src lid h2 hsrc) hv2s
                · rw [setAbsVar_ne _ _ _ _ hv1] at h1
                  by_cases hv1s : v1 = src
                  · rw [hv1s, setAbsVar_eq] at h1; cases h1
                  · rw [setAbsVar_ne _ _ _ _ hv1s] at h1
                    by_cases hv2 : v2 = dst
                    · rw [hv2, setAbsVar_eq] at h2; cases h2
                      exact absurd (hwf.uniqueOwner v1 src lid h1 hsrc) hv1s
                    · rw [setAbsVar_ne _ _ _ _ hv2] at h2
                      by_cases hv2s : v2 = src
                      · rw [hv2s, setAbsVar_eq] at h2; cases h2
                      · rw [setAbsVar_ne _ _ _ _ hv2s] at h2
                        exact hwf.uniqueOwner v1 v2 oid h1 h2
          | heapRef =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have hwf1 : AbsWellFormed { vars := setAbsVar st.vars src .uninit, nextId := st.nextId } :=
                absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (Nat.le_refl _)
              exact absWellFormed_set_nonLinear hwf1 (fun _ h => by cases h) (Nat.le_refl _)
          | scalar =>
              rw [hsrc] at hchk; simp at hchk; cases hchk
              have hwf1 : AbsWellFormed { vars := setAbsVar st.vars src .uninit, nextId := st.nextId } :=
                absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (Nat.le_refl _)
              exact absWellFormed_set_nonLinear hwf1 (fun _ h => by cases h) (Nat.le_refl _)
          | uninit =>
              rw [hsrc] at hchk; simp at hchk
  | dupVar dst src =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk <;> try contradiction
        cases hchk
        exact absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (Nat.le_refl _)
  | dropVar src =>
      simp only [checkLinearInstr] at hchk
      split at hchk <;> try contradiction
      all_goals
        cases hchk
        exact absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (Nat.le_refl _)
  | storeToGlobal src =>
      simp only [checkLinearInstr] at hchk
      split at hchk <;> try contradiction
      all_goals cases hchk; exact hwf
  | computeAdd dst a b =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk <;> try contradiction
        cases hchk
        exact absWellFormed_set_nonLinear hwf (fun _ h => by cases h) (Nat.le_refl _)
  | retVar src =>
      simp only [checkLinearInstr] at hchk
      split at hchk <;> try contradiction
      all_goals cases hchk; exact hwf

/-! ## Section 3: Dual-World Operational Semantics (Perceus Heap vs Header-Free Stack) -/

/-- Exact resource-accounting counters tracked by both machines. -/
structure CostMetrics where
  heapAllocs : Nat := 0
  stackAllocs : Nat := 0
  headerWords : Nat := 0
  payloadWords : Nat := 0
  rcOps : Nat := 0
  elidedRcOps : Nat := 0
  deriving DecidableEq, Repr

/-- Perceus heap object carrying a mandatory 1-word reference count header (`rc`). -/
structure HeapObj where
  rc : Nat
  payload : List Int
  live : Bool
  deriving DecidableEq, Repr

/-- Beyond-Perceus header-free stack slot: structurally carries ZERO RC header words. -/
structure StackSlot where
  payload : List Int
  live : Bool
  deriving DecidableEq, Repr

/-- Runtime values in the reference Perceus RC heap machine. -/
inductive PVal where
  | uninit
  | imm (v : Int)
  | heapRef (oid : Nat)
  deriving DecidableEq, Repr

/-- Runtime values in the Beyond-Perceus header-free stack machine. -/
inductive OVal where
  | uninit
  | imm (v : Int)
  | heapRef (oid : Nat)
  | stackRef (oid : Nat)
  deriving DecidableEq, Repr

/-- Machine trap reasons. -/
inductive TrapKind where
  | typeError
  | useAfterFree
  | oobField
  | sharedMutation
  | illegalStackDup
  | escapingStackRef
  | danglingStackReturn
  deriving DecidableEq, Repr

/-- Observable frame return value (cannot contain a stack address). -/
inductive ObsVal where
  | imm (v : Int)
  | heapRef (oid : Nat)
  deriving DecidableEq, Repr

def setListAt : List Int → Nat → Int → Option (List Int)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match setListAt xs n v with
      | none => none
      | some xs' => some (x :: xs')

/-- Reference Perceus RC heap machine state. -/
structure PerceusState where
  env : Var → PVal
  heap : Nat → Option HeapObj
  globals : List ObsVal
  nextId : Nat
  metrics : CostMetrics

def PerceusState.empty : PerceusState :=
  { env := fun _ => .uninit, heap := fun _ => none, globals := [], nextId := 0, metrics := {} }

def setPEnv (m : Var → PVal) (x : Var) (v : PVal) : Var → PVal :=
  fun y => if y == x then v else m y

def setHeap (m : Nat → Option HeapObj) (oid : Nat) (v : Option HeapObj) :
    Nat → Option HeapObj :=
  fun k => if k == oid then v else m k

inductive PStepOutcome where
  | cont (st : PerceusState)
  | returned (v : ObsVal) (st : PerceusState)
  | trap (k : TrapKind)

/-- Single-step execution in the reference Perceus RC heap machine. -/
def stepPerceus (st : PerceusState) (ins : Instr) : PStepOutcome :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setPEnv st.env dst (.imm v) }
  | .alloc dst _ init =>
      let oid := st.nextId
      let obj : HeapObj := { rc := 1, payload := init, live := true }
      let m := st.metrics
      let m' : CostMetrics :=
        { m with
          heapAllocs := m.heapAllocs + 1
          headerWords := m.headerWords + 1
          payloadWords := m.payloadWords + init.length }
      .cont { st with
        env := setPEnv st.env dst (.heapRef oid)
        heap := setHeap st.heap oid (some obj)
        nextId := oid + 1
        metrics := m' }
  | .readField dst src idx =>
      match st.env src with
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                match obj.payload[idx]? with
                | some v => .cont { st with env := setPEnv st.env dst (.imm v) }
                | none => .trap .oobField
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .writeField target idx valVar =>
      match st.env target, st.env valVar with
      | .heapRef oid, .imm v =>
          match st.heap oid with
          | some obj =>
              if !obj.live || obj.rc == 0 then .trap .useAfterFree
              else if obj.rc != 1 then .trap .sharedMutation
              else
                match setListAt obj.payload idx v with
                | some pl' =>
                    .cont { st with heap := setHeap st.heap oid (some { obj with payload := pl' }) }
                | none => .trap .oobField
          | none => .trap .useAfterFree
      | _, _ => .trap .typeError
  | .moveVar dst src =>
      let v := st.env src
      let e1 := setPEnv st.env src .uninit
      .cont { st with env := setPEnv e1 dst v }
  | .dupVar dst src =>
      match st.env src with
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let obj' := { obj with rc := obj.rc + 1 }
                let m := st.metrics
                .cont { st with
                  env := setPEnv st.env dst (.heapRef oid)
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with rcOps := m.rcOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .dropVar src =>
      match st.env src with
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let newRc := obj.rc - 1
                let obj' := { obj with rc := newRc, live := newRc > 0 }
                let m := st.metrics
                .cont { st with
                  env := setPEnv st.env src .uninit
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with rcOps := m.rcOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .storeToGlobal src =>
      match st.env src with
      | .imm v => .cont { st with globals := ObsVal.imm v :: st.globals }
      | .heapRef oid => .cont { st with globals := ObsVal.heapRef oid :: st.globals }
      | .uninit => .trap .typeError
  | .computeAdd dst a b =>
      match st.env a, st.env b with
      | .imm x, .imm y => .cont { st with env := setPEnv st.env dst (.imm (x + y)) }
      | _, _ => .trap .typeError
  | .retVar src =>
      match st.env src with
      | .imm v => .returned (.imm v) st
      | .heapRef oid => .returned (.heapRef oid) st
      | .uninit => .trap .typeError

/-- Multi-step execution in the reference Perceus RC heap machine. -/
def execPerceus (st : PerceusState) : List Instr → PStepOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepPerceus st ins with
      | .cont st' => execPerceus st' rest
      | .returned v st' => .returned v st'
      | .trap k => .trap k

/-- Beyond-Perceus header-free stack machine state. -/
structure OptState where
  env : Var → OVal
  heap : Nat → Option HeapObj
  stack : Nat → Option StackSlot
  globals : List ObsVal
  nextId : Nat
  metrics : CostMetrics

def OptState.empty : OptState :=
  { env := fun _ => .uninit, heap := fun _ => none, stack := fun _ => none,
    globals := [], nextId := 0, metrics := {} }

def setOEnv (m : Var → OVal) (x : Var) (v : OVal) : Var → OVal :=
  fun y => if y == x then v else m y

def setStack (m : Nat → Option StackSlot) (oid : Nat) (v : Option StackSlot) :
    Nat → Option StackSlot :=
  fun k => if k == oid then v else m k

inductive OStepOutcome where
  | cont (st : OptState)
  | returned (v : ObsVal) (st : OptState)
  | trap (k : TrapKind)

/--
  Single-step execution in the Beyond-Perceus header-free stack machine.
  Promoted allocations use `StackSlot` (0 RC header words, 0 heap allocs, 0 RC ops on drop).
-/
def stepOpt (st : OptState) (ins : Instr) : OStepOutcome :=
  match ins with
  | .constInt dst v =>
      .cont { st with env := setOEnv st.env dst (.imm v) }
  | .alloc dst prof init =>
      let oid := st.nextId
      let m := st.metrics
      if canElideHeaderToStack prof then
        let slot : StackSlot := { payload := init, live := true }
        let m' : CostMetrics :=
          { m with
            stackAllocs := m.stackAllocs + 1
            payloadWords := m.payloadWords + init.length }
        .cont { st with
          env := setOEnv st.env dst (.stackRef oid)
          stack := setStack st.stack oid (some slot)
          nextId := oid + 1
          metrics := m' }
      else
        let obj : HeapObj := { rc := 1, payload := init, live := true }
        let m' : CostMetrics :=
          { m with
            heapAllocs := m.heapAllocs + 1
            headerWords := m.headerWords + 1
            payloadWords := m.payloadWords + init.length }
        .cont { st with
          env := setOEnv st.env dst (.heapRef oid)
          heap := setHeap st.heap oid (some obj)
          nextId := oid + 1
          metrics := m' }
  | .readField dst src idx =>
      match st.env src with
      | .stackRef oid =>
          match st.stack oid with
          | some slot =>
              if slot.live then
                match slot.payload[idx]? with
                | some v => .cont { st with env := setOEnv st.env dst (.imm v) }
                | none => .trap .oobField
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                match obj.payload[idx]? with
                | some v => .cont { st with env := setOEnv st.env dst (.imm v) }
                | none => .trap .oobField
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .writeField target idx valVar =>
      match st.env target, st.env valVar with
      | .stackRef oid, .imm v =>
          match st.stack oid with
          | some slot =>
              if !slot.live then .trap .useAfterFree
              else
                match setListAt slot.payload idx v with
                | some pl' =>
                    .cont { st with stack := setStack st.stack oid (some { slot with payload := pl' }) }
                | none => .trap .oobField
          | none => .trap .useAfterFree
      | .heapRef oid, .imm v =>
          match st.heap oid with
          | some obj =>
              if !obj.live || obj.rc == 0 then .trap .useAfterFree
              else if obj.rc != 1 then .trap .sharedMutation
              else
                match setListAt obj.payload idx v with
                | some pl' =>
                    .cont { st with heap := setHeap st.heap oid (some { obj with payload := pl' }) }
                | none => .trap .oobField
          | none => .trap .useAfterFree
      | _, _ => .trap .typeError
  | .moveVar dst src =>
      let v := st.env src
      let e1 := setOEnv st.env src .uninit
      .cont { st with env := setOEnv e1 dst v }
  | .dupVar dst src =>
      match st.env src with
      | .stackRef _ => .trap .illegalStackDup
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let obj' := { obj with rc := obj.rc + 1 }
                let m := st.metrics
                .cont { st with
                  env := setOEnv st.env dst (.heapRef oid)
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with rcOps := m.rcOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .dropVar src =>
      match st.env src with
      | .stackRef oid =>
          match st.stack oid with
          | some slot =>
              if slot.live then
                let slot' := { slot with live := false }
                let m := st.metrics
                .cont { st with
                  env := setOEnv st.env src .uninit
                  stack := setStack st.stack oid (some slot')
                  metrics := { m with elidedRcOps := m.elidedRcOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | .heapRef oid =>
          match st.heap oid with
          | some obj =>
              if obj.live && obj.rc > 0 then
                let newRc := obj.rc - 1
                let obj' := { obj with rc := newRc, live := newRc > 0 }
                let m := st.metrics
                .cont { st with
                  env := setOEnv st.env src .uninit
                  heap := setHeap st.heap oid (some obj')
                  metrics := { m with rcOps := m.rcOps + 1 } }
              else .trap .useAfterFree
          | none => .trap .useAfterFree
      | _ => .trap .typeError
  | .storeToGlobal src =>
      match st.env src with
      | .imm v => .cont { st with globals := ObsVal.imm v :: st.globals }
      | .heapRef oid => .cont { st with globals := ObsVal.heapRef oid :: st.globals }
      | .stackRef _ => .trap .escapingStackRef
      | .uninit => .trap .typeError
  | .computeAdd dst a b =>
      match st.env a, st.env b with
      | .imm x, .imm y => .cont { st with env := setOEnv st.env dst (.imm (x + y)) }
      | _, _ => .trap .typeError
  | .retVar src =>
      match st.env src with
      | .imm v => .returned (.imm v) st
      | .heapRef oid => .returned (.heapRef oid) st
      | .stackRef _ => .trap .danglingStackReturn
      | .uninit => .trap .typeError

/-- Multi-step execution in the Beyond-Perceus header-free stack machine. -/
def execOpt (st : OptState) : List Instr → OStepOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepOpt st ins with
      | .cont st' => execOpt st' rest
      | .returned v st' => .returned v st'
      | .trap k => .trap k

/--
  Hypothetical UNSAFE header-free stack machine that silently allows `dupVar` to
  alias a header-free stack slot without an RC counter. Used in Negative Control CE1b
  to demonstrate that dropping one alias causes a real use-after-free on the other.
-/
def stepOptUnsafeAlias (st : OptState) (ins : Instr) : OStepOutcome :=
  match ins with
  | .dupVar dst src =>
      match st.env src with
      | .stackRef oid =>
          .cont { st with env := setOEnv st.env dst (.stackRef oid) }
      | _ => stepOpt st ins
  | _ => stepOpt st ins

def execOptUnsafeAlias (st : OptState) : List Instr → OStepOutcome
  | [] => .cont st
  | ins :: rest =>
      match stepOptUnsafeAlias st ins with
      | .cont st' => execOptUnsafeAlias st' rest
      | .returned v st' => .returned v st'
      | .trap k => .trap k

/-! ## Section 4: Bisimulation Invariant (`SimRel`), Soundness & Zero-Overhead Theorems -/

/-- Exact cost-accounting relation between Perceus heap execution and header-free stack execution. -/
structure CostRel (pm om : CostMetrics) : Prop where
  allocConservation : om.heapAllocs + om.stackAllocs = pm.heapAllocs
  headerSavings : om.headerWords + om.stackAllocs = pm.headerWords
  rcSavings : om.rcOps + om.elidedRcOps = pm.rcOps
  payloadExact : om.payloadWords = pm.payloadWords

theorem costRel_empty : CostRel {} {} := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/--
  Core bisimulation relation linking an abstract verified state `abs`, a reference
  Perceus heap state `pSt`, and a Beyond-Perceus header-free stack state `oSt`.
-/
structure SimRel (abs : AbsState) (pSt : PerceusState) (oSt : OptState) : Prop where
  wf : AbsWellFormed abs
  nextIdP : pSt.nextId = abs.nextId
  nextIdO : oSt.nextId = abs.nextId
  freshP : ∀ oid, abs.nextId ≤ oid → pSt.heap oid = none
  freshOHeap : ∀ oid, abs.nextId ≤ oid → oSt.heap oid = none
  freshOStack : ∀ oid, abs.nextId ≤ oid → oSt.stack oid = none
  varRel : ∀ v,
    match abs.vars v with
    | .uninit => pSt.env v = .uninit ∧ oSt.env v = .uninit
    | .scalar => ∃ n, pSt.env v = .imm n ∧ oSt.env v = .imm n
    | .heapRef => ∃ oid, pSt.env v = .heapRef oid ∧ oSt.env v = .heapRef oid ∧
                         oid < abs.nextId ∧ oSt.stack oid = none
    | .linearLocal oid =>
        pSt.env v = .heapRef oid ∧
        oSt.env v = .stackRef oid ∧
        oSt.heap oid = none ∧
        ∃ payload, pSt.heap oid = some { rc := 1, payload := payload, live := true } ∧
                   oSt.stack oid = some { payload := payload, live := true }
  nonPromHeapEq : ∀ oid, oSt.stack oid = none → pSt.heap oid = oSt.heap oid
  globalsEq : pSt.globals = oSt.globals
  costRel : CostRel pSt.metrics oSt.metrics

theorem simRel_empty : SimRel AbsState.empty PerceusState.empty OptState.empty := by
  refine ⟨absWellFormed_empty, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, costRel_empty⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _; simp [AbsState.empty, PerceusState.empty, OptState.empty]
  · intro _ _; rfl

/-- Outcome equivalence between reference Perceus execution and header-free stack execution. -/
inductive OutcomeRel (abs' : AbsState) : PStepOutcome → OStepOutcome → Prop where
  | cont {pSt' oSt'} (h : SimRel abs' pSt' oSt') : OutcomeRel abs' (.cont pSt') (.cont oSt')
  | returned {v pSt' oSt'} (h : SimRel abs' pSt' oSt') :
      OutcomeRel abs' (.returned v pSt') (.returned v oSt')
  | trap {k} : OutcomeRel abs' (.trap k) (.trap k)

private theorem setPEnv_eq (m : Var → PVal) (x : Var) (v : PVal) : setPEnv m x v x = v := by
  simp [setPEnv]

private theorem setPEnv_ne (m : Var → PVal) (x y : Var) (v : PVal) (h : y ≠ x) :
    setPEnv m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setPEnv, hbeq]

private theorem setOEnv_eq (m : Var → OVal) (x : Var) (v : OVal) : setOEnv m x v x = v := by
  simp [setOEnv]

private theorem setOEnv_ne (m : Var → OVal) (x y : Var) (v : OVal) (h : y ≠ x) :
    setOEnv m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setOEnv, hbeq]

private theorem setHeap_eq (m : Nat → Option HeapObj) (x : Nat) (v : Option HeapObj) :
    setHeap m x v x = v := by
  simp [setHeap]

private theorem setHeap_ne (m : Nat → Option HeapObj) (x y : Nat) (v : Option HeapObj)
    (h : y ≠ x) : setHeap m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setHeap, hbeq]

private theorem setStack_eq (m : Nat → Option StackSlot) (x : Nat) (v : Option StackSlot) :
    setStack m x v x = v := by
  simp [setStack]

private theorem setStack_ne (m : Nat → Option StackSlot) (x y : Nat) (v : Option StackSlot)
    (h : y ≠ x) : setStack m x v y = m y := by
  have hbeq : (y == x) = false := beq_false_of_ne h
  simp [setStack, hbeq]

/-- Helper: setting a single scalar variable preserves `SimRel`. -/
private theorem simRel_setScalar {abs : AbsState} {pSt : PerceusState} {oSt : OptState}
    (hsim : SimRel abs pSt oSt)
    (dst : Var) (val : Int)
    (hwf' : AbsWellFormed { abs with vars := setAbsVar abs.vars dst .scalar }) :
    SimRel { abs with vars := setAbsVar abs.vars dst .scalar }
           { pSt with env := setPEnv pSt.env dst (.imm val) }
           { oSt with env := setOEnv oSt.env dst (.imm val) } := by
  refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, hsim.freshP, hsim.freshOHeap, hsim.freshOStack,
          ?_, hsim.nonPromHeapEq, hsim.globalsEq, hsim.costRel⟩
  intro x; dsimp only
  by_cases hxd : x = dst
  · subst hxd; simp [setAbsVar, setPEnv, setOEnv]
  · rw [setAbsVar_ne _ _ _ _ hxd]
    have hrx := hsim.varRel x
    cases hax : abs.vars x <;> rw [hax] at hrx
    · exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hrx.1,
             by rw [setOEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
    · rcases hrx with ⟨n, hp, ho⟩
      exact ⟨n, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                by rw [setOEnv_ne _ _ _ _ hxd]; exact ho⟩
    · rcases hrx with ⟨oid, hp, ho, hlt, hst⟩
      exact ⟨oid, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                  by rw [setOEnv_ne _ _ _ _ hxd]; exact ho, hlt, hst⟩
    · rcases hrx with ⟨hp, ho, hoh, pl, hph, hos⟩
      exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
             by rw [setOEnv_ne _ _ _ _ hxd]; exact ho, hoh, pl, hph, hos⟩

/--
  Single-step bisimulation theorem: every instruction accepted by `checkLinearInstr`
  executes in lockstep between the Perceus RC heap machine and the header-free stack
  machine, preserving `SimRel`, exact observables, exact traps, and `CostRel`.
-/
theorem step_bisimulation {abs abs' : AbsState} {pSt : PerceusState} {oSt : OptState} {ins : Instr}
    (hsim : SimRel abs pSt oSt)
    (hchk : checkLinearInstr abs ins = some abs') :
    OutcomeRel abs' (stepPerceus pSt ins) (stepOpt oSt ins) := by
  have hwf' : AbsWellFormed abs' := checkLinearInstr_preserves_wf hsim.wf hchk
  cases ins with
  | constInt dst v =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · cases hchk
        simp only [stepPerceus, stepOpt]
        exact OutcomeRel.cont (simRel_setScalar hsim dst v hwf')
  | alloc dst prof init =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · contradiction
        · by_cases helide : canElideHeaderToStack prof = true
          · simp only [helide, ↓reduceIte] at hchk; cases hchk
            simp only [stepPerceus, stepOpt, helide, ↓reduceIte, hsim.nextIdP, hsim.nextIdO]
            apply OutcomeRel.cont
            refine ⟨hwf', rfl, rfl, ?_, ?_, ?_, ?_, ?_, hsim.globalsEq, ?_⟩
            · intro oid hid; dsimp only at hid ⊢
              have hne : oid ≠ abs.nextId := by omega
              rw [setHeap_ne _ _ _ _ hne]
              exact hsim.freshP oid (by omega)
            · intro oid hid; dsimp only at hid ⊢
              exact hsim.freshOHeap oid (by omega)
            · intro oid hid; dsimp only at hid ⊢
              have hne : oid ≠ abs.nextId := by omega
              rw [setStack_ne _ _ _ _ hne]
              exact hsim.freshOStack oid (by omega)
            · intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd
                rw [setAbsVar_eq]
                dsimp only
                rw [setPEnv_eq, setOEnv_eq, setHeap_eq, setStack_eq]
                exact ⟨rfl, rfl, hsim.freshOHeap abs.nextId (Nat.le_refl _), init, rfl, rfl⟩
              · rw [setAbsVar_ne _ _ _ _ hxd]
                have hrx := hsim.varRel x
                cases hax : abs.vars x <;> rw [hax] at hrx
                · exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hrx.1,
                         by rw [setOEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
                · rcases hrx with ⟨n, hp, ho⟩
                  exact ⟨n, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                            by rw [setOEnv_ne _ _ _ _ hxd]; exact ho⟩
                · rcases hrx with ⟨oid, hp, ho, hlt, hst⟩
                  have hne : oid ≠ abs.nextId := by omega
                  exact ⟨oid, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                              by rw [setOEnv_ne _ _ _ _ hxd]; exact ho,
                              by omega, by rw [setStack_ne _ _ _ _ hne]; exact hst⟩
                · rename_i oid
                  have hlt : oid < abs.nextId := hsim.wf.idBounded x oid hax
                  have hne : oid ≠ abs.nextId := by omega
                  rcases hrx with ⟨hp, ho, hoh, pl, hph, hos⟩
                  exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                         by rw [setOEnv_ne _ _ _ _ hxd]; exact ho,
                         hoh, pl,
                         by rw [setHeap_ne _ _ _ _ hne]; exact hph,
                         by rw [setStack_ne _ _ _ _ hne]; exact hos⟩
            · intro oid hst; dsimp only at hst ⊢
              by_cases hid : oid = abs.nextId
              · subst hid; rw [setStack_eq] at hst; cases hst
              · rw [setStack_ne _ _ _ _ hid] at hst
                rw [setHeap_ne _ _ _ _ hid]
                exact hsim.nonPromHeapEq oid hst
            · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
              · have := hsim.costRel.allocConservation; omega
              · have := hsim.costRel.headerSavings; omega
              · exact hsim.costRel.rcSavings
              · have := hsim.costRel.payloadExact; omega
          · have helideF : canElideHeaderToStack prof = false := by
              cases h : canElideHeaderToStack prof
              · rfl
              · exact absurd h helide
            simp only [helideF, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk
            simp only [stepPerceus, stepOpt, helideF, Bool.false_eq_true, ↓reduceIte,
                       hsim.nextIdP, hsim.nextIdO]
            apply OutcomeRel.cont
            refine ⟨hwf', rfl, rfl, ?_, ?_, ?_, ?_, ?_, hsim.globalsEq, ?_⟩
            · intro oid hid; dsimp only at hid ⊢
              have hne : oid ≠ abs.nextId := by omega
              rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshP oid (by omega)
            · intro oid hid; dsimp only at hid ⊢
              have hne : oid ≠ abs.nextId := by omega
              rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshOHeap oid (by omega)
            · intro oid hid; dsimp only at hid ⊢
              exact hsim.freshOStack oid (by omega)
            · intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd
                rw [setAbsVar_eq]; dsimp only
                rw [setPEnv_eq, setOEnv_eq]
                exact ⟨abs.nextId, rfl, rfl, by omega, hsim.freshOStack abs.nextId (Nat.le_refl _)⟩
              · rw [setAbsVar_ne _ _ _ _ hxd]
                have hrx := hsim.varRel x
                cases hax : abs.vars x <;> rw [hax] at hrx
                · exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hrx.1,
                         by rw [setOEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
                · rcases hrx with ⟨n, hp, ho⟩
                  exact ⟨n, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                            by rw [setOEnv_ne _ _ _ _ hxd]; exact ho⟩
                · rcases hrx with ⟨oid, hp, ho, hlt, hst⟩
                  exact ⟨oid, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                              by rw [setOEnv_ne _ _ _ _ hxd]; exact ho, by omega, hst⟩
                · rename_i oid
                  have hlt : oid < abs.nextId := hsim.wf.idBounded x oid hax
                  have hne : oid ≠ abs.nextId := by omega
                  rcases hrx with ⟨hp, ho, hoh, pl, hph, hos⟩
                  exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hp,
                         by rw [setOEnv_ne _ _ _ _ hxd]; exact ho,
                         by rw [setHeap_ne _ _ _ _ hne]; exact hoh, pl,
                         by rw [setHeap_ne _ _ _ _ hne]; exact hph, hos⟩
            · intro oid hst; dsimp only at hst ⊢
              by_cases hid : oid = abs.nextId
              · subst hid; simp [setHeap]
              · rw [setHeap_ne _ _ _ _ hid, setHeap_ne _ _ _ _ hid]
                exact hsim.nonPromHeapEq oid hst
            · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
              · have := hsim.costRel.allocConservation; omega
              · have := hsim.costRel.headerSavings; omega
              · exact hsim.costRel.rcSavings
              · have := hsim.costRel.payloadExact; omega
  | readField dst src idx =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · have hrsrc := hsim.varRel src
        cases hasrc : abs.vars src <;> rw [hasrc] at hchk hrsrc <;> try contradiction
        · cases hchk
          rcases hrsrc with ⟨oid, hp, ho, _, hst⟩
          have hheq : pSt.heap oid = oSt.heap oid := hsim.nonPromHeapEq oid hst
          simp only [stepPerceus, stepOpt, hp, ho, hheq]
          cases hobj : oSt.heap oid with
          | none => exact OutcomeRel.trap
          | some obj =>
              by_cases hlive : (obj.live && decide (obj.rc > 0)) = true
              · simp only [hlive, ↓reduceIte]
                cases hget : obj.payload[idx]? with
                | none => exact OutcomeRel.trap
                | some v => exact OutcomeRel.cont (simRel_setScalar hsim dst v hwf')
              · simp only [hlive, Bool.false_eq_true, ↓reduceIte]; exact OutcomeRel.trap
        · cases hchk
          rcases hrsrc with ⟨hp, ho, _, pl, hph, hos⟩
          simp only [stepPerceus, stepOpt, hp, ho, hph, hos]
          cases hget : pl[idx]? with
          | none => exact OutcomeRel.trap
          | some v => exact OutcomeRel.cont (simRel_setScalar hsim dst v hwf')
  | writeField target idx valVar =>
      simp only [checkLinearInstr] at hchk
      have hrt := hsim.varRel target
      have hrv := hsim.varRel valVar
      cases hat : abs.vars target <;> cases hav : abs.vars valVar <;>
        rw [hat, hav] at hchk <;> try contradiction
      · cases hchk
        rw [hat] at hrt; rw [hav] at hrv
        rcases hrt with ⟨oid, hp, ho, hlt, hst⟩
        rcases hrv with ⟨v, hpv, hov⟩
        have hheq : pSt.heap oid = oSt.heap oid := hsim.nonPromHeapEq oid hst
        simp only [stepPerceus, stepOpt, hp, ho, hpv, hov, hheq]
        cases hobj : oSt.heap oid with
        | none => exact OutcomeRel.trap
        | some obj =>
            by_cases hdead : (!obj.live || obj.rc == 0) = true
            · simp only [hdead, ↓reduceIte]; exact OutcomeRel.trap
            · simp only [hdead, Bool.false_eq_true, ↓reduceIte]
              by_cases hsh : (obj.rc != 1) = true
              · simp only [hsh, ↓reduceIte]; exact OutcomeRel.trap
              · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
                cases hset : setListAt obj.payload idx v with
                | none => exact OutcomeRel.trap
                | some pl' =>
                    apply OutcomeRel.cont
                    refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, ?_, ?_, hsim.freshOStack,
                            ?_, ?_, hsim.globalsEq, hsim.costRel⟩
                    · intro oid2 hid2; dsimp only
                      have hne : oid2 ≠ oid := by omega
                      rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshP oid2 hid2
                    · intro oid2 hid2; dsimp only
                      have hne : oid2 ≠ oid := by omega
                      rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshOHeap oid2 hid2
                    · intro x; dsimp only
                      have hrx := hsim.varRel x
                      cases hax : abs.vars x <;> rw [hax] at hrx
                      · exact hrx
                      · exact hrx
                      · exact hrx
                      · rename_i oid2
                        rcases hrx with ⟨hp2, ho2, hoh2, pl2, hph2, hos2⟩
                        have hne : oid2 ≠ oid := by
                          intro heq; subst heq; rw [hst] at hos2; contradiction
                        exact ⟨hp2, ho2,
                               by rw [setHeap_ne _ _ _ _ hne]; exact hoh2, pl2,
                               by rw [setHeap_ne _ _ _ _ hne]; exact hph2, hos2⟩
                    · intro oid2 hst2; dsimp only at hst2 ⊢
                      by_cases hid2 : oid2 = oid
                      · subst hid2; simp [setHeap]
                      · rw [setHeap_ne _ _ _ _ hid2, setHeap_ne _ _ _ _ hid2]
                        exact hsim.nonPromHeapEq oid2 hst2
      · rename_i oid
        cases hchk
        rw [hat] at hrt; rw [hav] at hrv
        rcases hrt with ⟨hp, ho, hoh, pl, hph, hos⟩
        rcases hrv with ⟨v, hpv, hov⟩
        have hlt : oid < abs.nextId := hsim.wf.idBounded target oid hat
        simp only [stepPerceus, stepOpt, hp, ho, hpv, hov, hph, hos]
        cases hset : setListAt pl idx v with
        | none => exact OutcomeRel.trap
        | some pl' =>
            apply OutcomeRel.cont
            refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, ?_, hsim.freshOHeap, ?_,
                    ?_, ?_, hsim.globalsEq, hsim.costRel⟩
            · intro oid2 hid2; dsimp only
              have hne : oid2 ≠ oid := by omega
              rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshP oid2 hid2
            · intro oid2 hid2; dsimp only
              have hne : oid2 ≠ oid := by omega
              rw [setStack_ne _ _ _ _ hne]; exact hsim.freshOStack oid2 hid2
            · intro x; dsimp only
              have hrx := hsim.varRel x
              cases hax : abs.vars x <;> rw [hax] at hrx
              · exact hrx
              · exact hrx
              · rcases hrx with ⟨oid2, hp2, ho2, hlt2, hst2⟩
                have hne : oid2 ≠ oid := by
                  intro heq; subst heq; rw [hst2] at hos; contradiction
                exact ⟨oid2, hp2, ho2, hlt2, by rw [setStack_ne _ _ _ _ hne]; exact hst2⟩
              · rename_i oid2
                by_cases hxt : x = target
                · subst hxt
                  rw [hat] at hax; cases hax
                  exact ⟨hp, ho, hoh, pl', setHeap_eq _ _ _, setStack_eq _ _ _⟩
                · rcases hrx with ⟨hp2, ho2, hoh2, pl2, hph2, hos2⟩
                  have hne : oid2 ≠ oid := by
                    intro heq; subst heq
                    exact hxt (hsim.wf.uniqueOwner x target oid2 hax hat)
                  exact ⟨hp2, ho2, hoh2, pl2,
                         by rw [setHeap_ne _ _ _ _ hne]; exact hph2,
                         by rw [setStack_ne _ _ _ _ hne]; exact hos2⟩
            · intro oid2 hst2; dsimp only at hst2 ⊢
              by_cases hid2 : oid2 = oid
              · subst hid2; rw [setStack_eq] at hst2; cases hst2
              · rw [setStack_ne _ _ _ _ hid2] at hst2
                rw [setHeap_ne _ _ _ _ hid2]
                exact hsim.nonPromHeapEq oid2 hst2
  | moveVar dst src =>
      simp only [checkLinearInstr] at hchk
      by_cases hds : dst = src
      · subst hds; simp at hchk
      · have hdsF : (dst == src) = false := beq_false_of_ne hds
        rw [hdsF] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        split at hchk
        · contradiction
        · have hrsrc := hsim.varRel src
          cases hasrc : abs.vars src <;> rw [hasrc] at hchk hrsrc <;> try contradiction
          all_goals
            cases hchk
            simp only [stepPerceus, stepOpt]
            apply OutcomeRel.cont
            refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, hsim.freshP, hsim.freshOHeap,
                    hsim.freshOStack, ?_, hsim.nonPromHeapEq, hsim.globalsEq, hsim.costRel⟩
            intro x; dsimp only
            by_cases hxd : x = dst
            · subst hxd
              rw [setAbsVar_eq, setPEnv_eq, setOEnv_eq]
              exact hrsrc
            · rw [setAbsVar_ne _ _ _ _ hxd]
              by_cases hxs : x = src
              · subst hxs
                rw [setAbsVar_eq]; dsimp only
                exact ⟨by rw [setPEnv_ne _ _ _ _ hxd, setPEnv_eq],
                       by rw [setOEnv_ne _ _ _ _ hxd, setOEnv_eq]⟩
              · rw [setAbsVar_ne _ _ _ _ hxs]
                have hrx := hsim.varRel x
                cases hax : abs.vars x <;> rw [hax] at hrx
                · exact ⟨by rw [setPEnv_ne _ _ _ _ hxd, setPEnv_ne _ _ _ _ hxs]; exact hrx.1,
                         by rw [setOEnv_ne _ _ _ _ hxd, setOEnv_ne _ _ _ _ hxs]; exact hrx.2⟩
                · rcases hrx with ⟨n, hp2, ho2⟩
                  exact ⟨n, by rw [setPEnv_ne _ _ _ _ hxd, setPEnv_ne _ _ _ _ hxs]; exact hp2,
                            by rw [setOEnv_ne _ _ _ _ hxd, setOEnv_ne _ _ _ _ hxs]; exact ho2⟩
                · rcases hrx with ⟨oid2, hp2, ho2, hlt2, hst2⟩
                  exact ⟨oid2, by rw [setPEnv_ne _ _ _ _ hxd, setPEnv_ne _ _ _ _ hxs]; exact hp2,
                               by rw [setOEnv_ne _ _ _ _ hxd, setOEnv_ne _ _ _ _ hxs]; exact ho2,
                               hlt2, hst2⟩
                · rcases hrx with ⟨hp2, ho2, hoh2, pl2, hph2, hos2⟩
                  exact ⟨by rw [setPEnv_ne _ _ _ _ hxd, setPEnv_ne _ _ _ _ hxs]; exact hp2,
                         by rw [setOEnv_ne _ _ _ _ hxd, setOEnv_ne _ _ _ _ hxs]; exact ho2,
                         hoh2, pl2, hph2, hos2⟩
  | dupVar dst src =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · have hrsrc := hsim.varRel src
        cases hasrc : abs.vars src <;> rw [hasrc] at hchk hrsrc <;> try contradiction
        cases hchk
        rcases hrsrc with ⟨oid, hp, ho, hlt, hst⟩
        have hheq : pSt.heap oid = oSt.heap oid := hsim.nonPromHeapEq oid hst
        simp only [stepPerceus, stepOpt, hp, ho, hheq]
        cases hobj : oSt.heap oid with
        | none => exact OutcomeRel.trap
        | some obj =>
            by_cases hlive : (obj.live && decide (obj.rc > 0)) = true
            · simp only [hlive, ↓reduceIte]
              apply OutcomeRel.cont
              refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, ?_, ?_, hsim.freshOStack,
                      ?_, ?_, hsim.globalsEq, ?_⟩
              · intro oid2 hid2; dsimp only at hid2 ⊢
                have hne : oid2 ≠ oid := by omega
                rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshP oid2 hid2
              · intro oid2 hid2; dsimp only at hid2 ⊢
                have hne : oid2 ≠ oid := by omega
                rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshOHeap oid2 hid2
              · intro x; dsimp only
                by_cases hxd : x = dst
                · subst hxd
                  rw [setAbsVar_eq]; dsimp only
                  rw [setPEnv_eq, setOEnv_eq]
                  exact ⟨oid, rfl, rfl, hlt, hst⟩
                · rw [setAbsVar_ne _ _ _ _ hxd]
                  have hrx := hsim.varRel x
                  cases hax : abs.vars x <;> rw [hax] at hrx
                  · exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hrx.1,
                           by rw [setOEnv_ne _ _ _ _ hxd]; exact hrx.2⟩
                  · rcases hrx with ⟨n, hp2, ho2⟩
                    exact ⟨n, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp2,
                              by rw [setOEnv_ne _ _ _ _ hxd]; exact ho2⟩
                  · rcases hrx with ⟨oid2, hp2, ho2, hlt2, hst2⟩
                    exact ⟨oid2, by rw [setPEnv_ne _ _ _ _ hxd]; exact hp2,
                                 by rw [setOEnv_ne _ _ _ _ hxd]; exact ho2, hlt2, hst2⟩
                  · rename_i oid2
                    rcases hrx with ⟨hp2, ho2, hoh2, pl2, hph2, hos2⟩
                    have hne : oid2 ≠ oid := by
                      intro heq; subst heq; rw [hst] at hos2; contradiction
                    exact ⟨by rw [setPEnv_ne _ _ _ _ hxd]; exact hp2,
                           by rw [setOEnv_ne _ _ _ _ hxd]; exact ho2,
                           by rw [setHeap_ne _ _ _ _ hne]; exact hoh2, pl2,
                           by rw [setHeap_ne _ _ _ _ hne]; exact hph2, hos2⟩
              · intro oid2 hst2; dsimp only at hst2 ⊢
                by_cases hid2 : oid2 = oid
                · subst hid2; simp [setHeap]
                · rw [setHeap_ne _ _ _ _ hid2, setHeap_ne _ _ _ _ hid2]
                  exact hsim.nonPromHeapEq oid2 hst2
              · refine ⟨hsim.costRel.allocConservation, hsim.costRel.headerSavings,
                        ?_, hsim.costRel.payloadExact⟩
                dsimp only; have := hsim.costRel.rcSavings; omega
            · simp only [hlive, Bool.false_eq_true, ↓reduceIte]; exact OutcomeRel.trap
  | dropVar src =>
      simp only [checkLinearInstr] at hchk
      have hrsrc := hsim.varRel src
      cases hasrc : abs.vars src <;> rw [hasrc] at hchk hrsrc <;> try contradiction
      · -- heapRef drop
        cases hchk
        rcases hrsrc with ⟨oid, hp, ho, hlt, hst⟩
        have hheq : pSt.heap oid = oSt.heap oid := hsim.nonPromHeapEq oid hst
        simp only [stepPerceus, stepOpt, hp, ho, hheq]
        cases hobj : oSt.heap oid with
        | none => exact OutcomeRel.trap
        | some obj =>
            by_cases hlive : (obj.live && decide (obj.rc > 0)) = true
            · simp only [hlive, ↓reduceIte]
              apply OutcomeRel.cont
              refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, ?_, ?_, hsim.freshOStack,
                      ?_, ?_, hsim.globalsEq, ?_⟩
              · intro oid2 hid2; dsimp only at hid2 ⊢
                have hne : oid2 ≠ oid := by omega
                rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshP oid2 hid2
              · intro oid2 hid2; dsimp only at hid2 ⊢
                have hne : oid2 ≠ oid := by omega
                rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshOHeap oid2 hid2
              · intro x; dsimp only
                by_cases hxs : x = src
                · subst hxs; simp [setAbsVar, setPEnv, setOEnv]
                · rw [setAbsVar_ne _ _ _ _ hxs]
                  have hrx := hsim.varRel x
                  cases hax : abs.vars x <;> rw [hax] at hrx
                  · exact ⟨by rw [setPEnv_ne _ _ _ _ hxs]; exact hrx.1,
                           by rw [setOEnv_ne _ _ _ _ hxs]; exact hrx.2⟩
                  · rcases hrx with ⟨n, hp2, ho2⟩
                    exact ⟨n, by rw [setPEnv_ne _ _ _ _ hxs]; exact hp2,
                              by rw [setOEnv_ne _ _ _ _ hxs]; exact ho2⟩
                  · rcases hrx with ⟨oid2, hp2, ho2, hlt2, hst2⟩
                    exact ⟨oid2, by rw [setPEnv_ne _ _ _ _ hxs]; exact hp2,
                                 by rw [setOEnv_ne _ _ _ _ hxs]; exact ho2, hlt2, hst2⟩
                  · rename_i oid2
                    rcases hrx with ⟨hp2, ho2, hoh2, pl2, hph2, hos2⟩
                    have hne : oid2 ≠ oid := by
                      intro heq; subst heq; rw [hst] at hos2; contradiction
                    exact ⟨by rw [setPEnv_ne _ _ _ _ hxs]; exact hp2,
                           by rw [setOEnv_ne _ _ _ _ hxs]; exact ho2,
                           by rw [setHeap_ne _ _ _ _ hne]; exact hoh2, pl2,
                           by rw [setHeap_ne _ _ _ _ hne]; exact hph2, hos2⟩
              · intro oid2 hst2; dsimp only at hst2 ⊢
                by_cases hid2 : oid2 = oid
                · subst hid2; simp [setHeap]
                · rw [setHeap_ne _ _ _ _ hid2, setHeap_ne _ _ _ _ hid2]
                  exact hsim.nonPromHeapEq oid2 hst2
              · refine ⟨hsim.costRel.allocConservation, hsim.costRel.headerSavings,
                        ?_, hsim.costRel.payloadExact⟩
                dsimp only; have := hsim.costRel.rcSavings; omega
            · simp only [hlive, Bool.false_eq_true, ↓reduceIte]; exact OutcomeRel.trap
      · -- linearLocal drop: ZERO RC ops in OptState!
        rename_i oid
        cases hchk
        rcases hrsrc with ⟨hp, ho, hoh, pl, hph, hos⟩
        have hlt : oid < abs.nextId := hsim.wf.idBounded src oid hasrc
        simp only [stepPerceus, stepOpt, hp, ho, hph, hos]
        apply OutcomeRel.cont
        refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, ?_, hsim.freshOHeap, ?_,
                ?_, ?_, hsim.globalsEq, ?_⟩
        · intro oid2 hid2; dsimp only at hid2 ⊢
          have hne : oid2 ≠ oid := by omega
          rw [setHeap_ne _ _ _ _ hne]; exact hsim.freshP oid2 hid2
        · intro oid2 hid2; dsimp only at hid2 ⊢
          have hne : oid2 ≠ oid := by omega
          rw [setStack_ne _ _ _ _ hne]; exact hsim.freshOStack oid2 hid2
        · intro x; dsimp only
          by_cases hxs : x = src
          · subst hxs; simp [setAbsVar, setPEnv, setOEnv]
          · rw [setAbsVar_ne _ _ _ _ hxs]
            have hrx := hsim.varRel x
            cases hax : abs.vars x <;> rw [hax] at hrx
            · exact ⟨by rw [setPEnv_ne _ _ _ _ hxs]; exact hrx.1,
                     by rw [setOEnv_ne _ _ _ _ hxs]; exact hrx.2⟩
            · rcases hrx with ⟨n, hp2, ho2⟩
              exact ⟨n, by rw [setPEnv_ne _ _ _ _ hxs]; exact hp2,
                        by rw [setOEnv_ne _ _ _ _ hxs]; exact ho2⟩
            · rcases hrx with ⟨oid2, hp2, ho2, hlt2, hst2⟩
              have hne : oid2 ≠ oid := by
                intro heq; subst heq; rw [hst2] at hos; contradiction
              exact ⟨oid2, by rw [setPEnv_ne _ _ _ _ hxs]; exact hp2,
                           by rw [setOEnv_ne _ _ _ _ hxs]; exact ho2,
                           hlt2, by rw [setStack_ne _ _ _ _ hne]; exact hst2⟩
            · rename_i oid2
              rcases hrx with ⟨hp2, ho2, hoh2, pl2, hph2, hos2⟩
              have hne : oid2 ≠ oid := by
                intro heq; subst heq
                exact hxs (hsim.wf.uniqueOwner x src oid2 hax hasrc)
              exact ⟨by rw [setPEnv_ne _ _ _ _ hxs]; exact hp2,
                     by rw [setOEnv_ne _ _ _ _ hxs]; exact ho2,
                     hoh2, pl2,
                     by rw [setHeap_ne _ _ _ _ hne]; exact hph2,
                     by rw [setStack_ne _ _ _ _ hne]; exact hos2⟩
        · intro oid2 hst2; dsimp only at hst2 ⊢
          by_cases hid2 : oid2 = oid
          · subst hid2; rw [setStack_eq] at hst2; cases hst2
          · rw [setStack_ne _ _ _ _ hid2] at hst2
            rw [setHeap_ne _ _ _ _ hid2]
            exact hsim.nonPromHeapEq oid2 hst2
        · refine ⟨hsim.costRel.allocConservation, hsim.costRel.headerSavings,
                  ?_, hsim.costRel.payloadExact⟩
          dsimp only; have := hsim.costRel.rcSavings; omega
  | storeToGlobal src =>
      simp only [checkLinearInstr] at hchk
      have hrsrc := hsim.varRel src
      cases hasrc : abs.vars src <;> rw [hasrc] at hchk hrsrc <;> try contradiction
      · cases hchk
        rcases hrsrc with ⟨n, hp, ho⟩
        simp only [stepPerceus, stepOpt, hp, ho]
        apply OutcomeRel.cont
        refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, hsim.freshP, hsim.freshOHeap, hsim.freshOStack,
                hsim.varRel, hsim.nonPromHeapEq, by simp [hsim.globalsEq], hsim.costRel⟩
      · cases hchk
        rcases hrsrc with ⟨oid, hp, ho, _, _⟩
        simp only [stepPerceus, stepOpt, hp, ho]
        apply OutcomeRel.cont
        refine ⟨hwf', hsim.nextIdP, hsim.nextIdO, hsim.freshP, hsim.freshOHeap, hsim.freshOStack,
                hsim.varRel, hsim.nonPromHeapEq, by simp [hsim.globalsEq], hsim.costRel⟩
  | computeAdd dst a b =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · have hra := hsim.varRel a
        have hrb := hsim.varRel b
        cases ha : abs.vars a <;> cases hb : abs.vars b <;>
          rw [ha, hb] at hchk <;> try contradiction
        cases hchk
        rw [ha] at hra; rw [hb] at hrb
        rcases hra with ⟨va, hpa, hoa⟩
        rcases hrb with ⟨vb, hpb, hob⟩
        simp only [stepPerceus, stepOpt, hpa, hpb, hoa, hob]
        exact OutcomeRel.cont (simRel_setScalar hsim dst (va + vb) hwf')
  | retVar src =>
      simp only [checkLinearInstr] at hchk
      have hrsrc := hsim.varRel src
      cases hasrc : abs.vars src <;> rw [hasrc] at hchk hrsrc <;> try contradiction
      · cases hchk
        rcases hrsrc with ⟨n, hp, ho⟩
        simp only [stepPerceus, stepOpt, hp, ho]
        exact OutcomeRel.returned hsim
      · cases hchk
        rcases hrsrc with ⟨oid, hp, ho, _, _⟩
        simp only [stepPerceus, stepOpt, hp, ho]
        exact OutcomeRel.returned hsim

/--
  Multi-step bisimulation theorem: any verified instruction sequence executes with
  identical observable return values, globals, traps, and exact cost conservation.
-/
theorem exec_bisimulation {abs abs' : AbsState} {pSt : PerceusState} {oSt : OptState}
    {prog : List Instr}
    (hsim : SimRel abs pSt oSt)
    (hchk : checkLinearProg abs prog = some abs') :
    ∃ absMid, OutcomeRel absMid (execPerceus pSt prog) (execOpt oSt prog) := by
  induction prog generalizing abs pSt oSt with
  | nil =>
      simp only [checkLinearProg] at hchk; cases hchk
      exact ⟨abs', OutcomeRel.cont hsim⟩
  | cons ins rest ih =>
      simp only [checkLinearProg] at hchk
      cases h1 : checkLinearInstr abs ins with
      | none => rw [h1] at hchk; contradiction
      | some abs1 =>
          rw [h1] at hchk
          have hstep := step_bisimulation hsim h1
          generalize hP : stepPerceus pSt ins = rP at hstep
          generalize hO : stepOpt oSt ins = rO at hstep
          cases hstep with
          | cont hsim1 =>
              simp only [execPerceus, execOpt, hP, hO]
              exact ih hsim1 hchk
          | returned hsim1 =>
              simp only [execPerceus, execOpt, hP, hO]
              exact ⟨abs1, OutcomeRel.returned hsim1⟩
          | trap =>
              simp only [execPerceus, execOpt, hP, hO]
              exact ⟨abs1, OutcomeRel.trap⟩

/-! ### Zero-RC, Zero-Header, Zero-Heap-Allocation Theorems for Pure Linear Programs -/

/-- Decidable predicate: every `alloc` in the program satisfies `canElideHeaderToStack`. -/
def allAllocsLinearPromoted : List Instr → Bool
  | [] => true
  | .alloc _ prof _ :: rest => canElideHeaderToStack prof && allAllocsLinearPromoted rest
  | _ :: rest => allAllocsLinearPromoted rest

/-- Predicate: abstract state contains zero heap references. -/
def NoHeapRefs (abs : AbsState) : Prop :=
  ∀ v, abs.vars v ≠ .heapRef

theorem noHeapRefs_empty : NoHeapRefs AbsState.empty := by
  intro v; simp [AbsState.empty]

/-- Invariant: zero heap allocations, zero RC header words, and zero RC operations. -/
def ZeroHeapAndRc (m : CostMetrics) : Prop :=
  m.heapAllocs = 0 ∧ m.headerWords = 0 ∧ m.rcOps = 0

theorem zeroHeapAndRc_empty : ZeroHeapAndRc {} := ⟨rfl, rfl, rfl⟩

/--
  Single-step zero-overhead preservation: when `allAllocsLinearPromoted` holds and no
  heap refs exist, `stepOpt` performs ZERO heap allocations, allocates ZERO RC header
  words, and executes ZERO `dup`/`drop` RC operations.
-/
theorem stepOpt_zero_heap_and_rc {abs abs' : AbsState} {pSt : PerceusState} {oSt : OptState}
    {ins : Instr}
    (hsim : SimRel abs pSt oSt)
    (hnoheap : NoHeapRefs abs)
    (hzero : ZeroHeapAndRc oSt.metrics)
    (hprom : allAllocsLinearPromoted [ins] = true)
    (hchk : checkLinearInstr abs ins = some abs') :
    NoHeapRefs abs' ∧
    (match stepOpt oSt ins with
     | .cont oSt' => ZeroHeapAndRc oSt'.metrics
     | .returned _ oSt' => ZeroHeapAndRc oSt'.metrics
     | .trap _ => True) := by
  cases ins with
  | constInt dst v =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · cases hchk
        refine ⟨?_, hzero⟩
        intro x; dsimp only
        by_cases hxd : x = dst
        · subst hxd; simp [setAbsVar]
        · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnoheap x
  | alloc dst prof init =>
      simp only [allAllocsLinearPromoted, Bool.and_true] at hprom
      simp only [checkLinearInstr, hprom, ↓reduceIte] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · contradiction
        · cases hchk
          refine ⟨?_, ?_⟩
          · intro x; dsimp only
            by_cases hxd : x = dst
            · subst hxd; simp [setAbsVar]
            · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnoheap x
          · simp only [stepOpt, hprom, ↓reduceIte]
            exact hzero
  | readField dst src idx =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · have hns := hnoheap src
        cases hasrc : abs.vars src with
        | uninit => rw [hasrc] at hchk; contradiction
        | scalar => rw [hasrc] at hchk; contradiction
        | heapRef => exact absurd hasrc hns
        | linearLocal _ =>
            rw [hasrc] at hchk; cases hchk
            refine ⟨?_, ?_⟩
            · intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd; simp [setAbsVar]
              · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnoheap x
            · have hrsrc := hsim.varRel src; rw [hasrc] at hrsrc
              rcases hrsrc with ⟨_, ho, _, pl, _, hos⟩
              simp only [stepOpt, ho, hos]
              cases pl[idx]? <;> trivial
  | writeField target idx valVar =>
      simp only [checkLinearInstr] at hchk
      have hnt := hnoheap target
      cases hat : abs.vars target with
      | uninit => rw [hat] at hchk; contradiction
      | scalar => rw [hat] at hchk; contradiction
      | heapRef => exact absurd hat hnt
      | linearLocal _ =>
          cases hav : abs.vars valVar with
          | scalar =>
              rw [hat, hav] at hchk; cases hchk
              refine ⟨hnoheap, ?_⟩
              have hrt := hsim.varRel target; rw [hat] at hrt
              have hrv := hsim.varRel valVar; rw [hav] at hrv
              rcases hrt with ⟨_, ho, _, pl, _, hos⟩
              rcases hrv with ⟨v, _, hov⟩
              simp only [stepOpt, ho, hov, hos]
              cases setListAt pl idx v <;> trivial
          | uninit | heapRef | linearLocal _ => rw [hat, hav] at hchk; contradiction
  | moveVar dst src =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · split at hchk
        · contradiction
        · have hns := hnoheap src
          cases hasrc : abs.vars src with
          | uninit => rw [hasrc] at hchk; contradiction
          | heapRef => exact absurd hasrc hns
          | scalar =>
              rw [hasrc] at hchk; cases hchk
              refine ⟨?_, hzero⟩
              intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd; simp [setAbsVar]
              · rw [setAbsVar_ne _ _ _ _ hxd]
                by_cases hxs : x = src
                · subst hxs; simp [setAbsVar]
                · rw [setAbsVar_ne _ _ _ _ hxs]; exact hnoheap x
          | linearLocal _ =>
              rw [hasrc] at hchk; cases hchk
              refine ⟨?_, hzero⟩
              intro x; dsimp only
              by_cases hxd : x = dst
              · subst hxd; simp [setAbsVar]
              · rw [setAbsVar_ne _ _ _ _ hxd]
                by_cases hxs : x = src
                · subst hxs; simp [setAbsVar]
                · rw [setAbsVar_ne _ _ _ _ hxs]; exact hnoheap x
  | dupVar dst src =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · have hns := hnoheap src
        cases hasrc : abs.vars src with
        | heapRef => exact absurd hasrc hns
        | uninit | scalar | linearLocal _ => rw [hasrc] at hchk; contradiction
  | dropVar src =>
      simp only [checkLinearInstr] at hchk
      have hns := hnoheap src
      cases hasrc : abs.vars src with
      | uninit | scalar => rw [hasrc] at hchk; contradiction
      | heapRef => exact absurd hasrc hns
      | linearLocal _ =>
          rw [hasrc] at hchk; cases hchk
          refine ⟨?_, ?_⟩
          · intro x; dsimp only
            by_cases hxs : x = src
            · subst hxs; simp [setAbsVar]
            · rw [setAbsVar_ne _ _ _ _ hxs]; exact hnoheap x
          · have hrsrc := hsim.varRel src; rw [hasrc] at hrsrc
            rcases hrsrc with ⟨_, ho, _, pl, _, hos⟩
            simp only [stepOpt, ho, hos]
            exact hzero
  | storeToGlobal src =>
      simp only [checkLinearInstr] at hchk
      have hns := hnoheap src
      cases hasrc : abs.vars src with
      | uninit | linearLocal _ => rw [hasrc] at hchk; contradiction
      | heapRef => exact absurd hasrc hns
      | scalar =>
          rw [hasrc] at hchk; cases hchk
          refine ⟨hnoheap, ?_⟩
          have hrsrc := hsim.varRel src; rw [hasrc] at hrsrc
          rcases hrsrc with ⟨n, _, ho⟩
          simp only [stepOpt, ho]
          exact hzero
  | computeAdd dst a b =>
      simp only [checkLinearInstr] at hchk
      split at hchk
      · contradiction
      · cases ha : abs.vars a <;> cases hb : abs.vars b <;>
          rw [ha, hb] at hchk <;> try contradiction
        cases hchk
        refine ⟨?_, ?_⟩
        · intro x; dsimp only
          by_cases hxd : x = dst
          · subst hxd; simp [setAbsVar]
          · rw [setAbsVar_ne _ _ _ _ hxd]; exact hnoheap x
        · have hra := hsim.varRel a; rw [ha] at hra
          have hrb := hsim.varRel b; rw [hb] at hrb
          rcases hra with ⟨va, _, hoa⟩
          rcases hrb with ⟨vb, _, hob⟩
          simp only [stepOpt, hoa, hob]
          exact hzero
  | retVar src =>
      simp only [checkLinearInstr] at hchk
      have hns := hnoheap src
      cases hasrc : abs.vars src with
      | uninit | linearLocal _ => rw [hasrc] at hchk; contradiction
      | heapRef => exact absurd hasrc hns
      | scalar =>
          rw [hasrc] at hchk; cases hchk
          refine ⟨hnoheap, ?_⟩
          have hrsrc := hsim.varRel src; rw [hasrc] at hrsrc
          rcases hrsrc with ⟨n, _, ho⟩
          simp only [stepOpt, ho]
          exact hzero

/--
  Multi-step zero-overhead theorem: any verified program whose allocations satisfy
  `canElideHeaderToStack` executes on the Beyond-Perceus stack machine with:
    * `heapAllocs = 0`
    * `headerWords = 0`
    * `rcOps = 0`
-/
theorem execOpt_pure_linear_zero_rc_zero_heap {abs abs' : AbsState}
    {pSt : PerceusState} {oSt : OptState} {prog : List Instr}
    (hsim : SimRel abs pSt oSt)
    (hnoheap : NoHeapRefs abs)
    (hzero : ZeroHeapAndRc oSt.metrics)
    (hprom : allAllocsLinearPromoted prog = true)
    (hchk : checkLinearProg abs prog = some abs') :
    match execOpt oSt prog with
    | .cont oSt' => ZeroHeapAndRc oSt'.metrics
    | .returned _ oSt' => ZeroHeapAndRc oSt'.metrics
    | .trap _ => True := by
  induction prog generalizing abs pSt oSt with
  | nil => exact hzero
  | cons ins rest ih =>
      simp only [checkLinearProg] at hchk
      cases h1 : checkLinearInstr abs ins with
      | none => rw [h1] at hchk; contradiction
      | some abs1 =>
          rw [h1] at hchk
          have hpromIns : allAllocsLinearPromoted [ins] = true := by
            cases ins <;> simp [allAllocsLinearPromoted] at hprom ⊢
            exact hprom.1
          have hpromRest : allAllocsLinearPromoted rest = true := by
            cases ins <;> simp [allAllocsLinearPromoted] at hprom ⊢ <;> first | exact hprom | exact hprom.2
          have ⟨hnoheap1, hzero1⟩ := stepOpt_zero_heap_and_rc hsim hnoheap hzero hpromIns h1
          have hstep := step_bisimulation hsim h1
          generalize hP : stepPerceus pSt ins = rP at hstep
          generalize hO : stepOpt oSt ins = rO at hstep hzero1
          cases hstep with
          | cont hsim1 =>
              simp only [execOpt, hO]
              exact ih hsim1 hnoheap1 hzero1 hpromRest hchk
          | returned hsim1 =>
              simp only [execOpt, hO]
              exact hzero1
          | trap =>
              simp only [execOpt, hO]

/--
  Master Soundness Theorem (Wave 72):
  Starting from empty initial states, for any program `prog` accepted by
  `checkLinearProg AbsState.empty prog` whose allocations satisfy `canElideHeaderToStack`:
    1. Exact semantic bisimulation with the reference Perceus RC heap machine
       (identical return value, identical globals, identical traps),
    2. ZERO heap allocations (`heapAllocs = 0`),
    3. ZERO RC header words (`headerWords = 0`),
    4. ZERO `dup`/`drop` RC operations (`rcOps = 0`),
    5. Exact conservation of payload words and full RC/header savings relative to Perceus.
-/
theorem master_linear_header_free_stack_sound {prog : List Instr} {abs' : AbsState}
    (hprom : allAllocsLinearPromoted prog = true)
    (hchk : checkLinearProg AbsState.empty prog = some abs') :
    (∃ absMid, OutcomeRel absMid (execPerceus PerceusState.empty prog)
                                 (execOpt OptState.empty prog)) ∧
    (match execOpt OptState.empty prog with
     | .cont oSt' => ZeroHeapAndRc oSt'.metrics
     | .returned _ oSt' => ZeroHeapAndRc oSt'.metrics
     | .trap _ => True) := by
  exact ⟨exec_bisimulation simRel_empty hchk,
         execOpt_pure_linear_zero_rc_zero_heap simRel_empty noHeapRefs_empty
           zeroHeapAndRc_empty hprom hchk⟩

/-! ## Section 5: Positive End-to-End Witnesses & Negative-Control Counterexamples (`decide`) -/

private def linStructProf (n : Nat) : AllocProfile :=
  { shape := .structVal n, ownership := .linearUnique, escape := .frameLocal,
    withinStackLimit := true }

private def linTupleProf (n : Nat) : AllocProfile :=
  { shape := .tupleVal n, ownership := .linearUnique, escape := .frameLocal,
    withinStackLimit := true }

private def sharedHeapProf (n : Nat) : AllocProfile :=
  { shape := .structVal n, ownership := .sharedRC, escape := .escapesHeapStore,
    withinStackLimit := true }

private def pReturnVal : PStepOutcome → Option ObsVal
  | .returned v _ => some v | _ => none

private def oReturnVal : OStepOutcome → Option ObsVal
  | .returned v _ => some v | _ => none

private def oTrapOf : OStepOutcome → Option TrapKind
  | .trap k => some k | _ => none

private def pMetricsOf : PStepOutcome → Option CostMetrics
  | .cont st => some st.metrics
  | .returned _ st => some st.metrics
  | .trap _ => none

private def oMetricsOf : OStepOutcome → Option CostMetrics
  | .cont st => some st.metrics
  | .returned _ st => some st.metrics
  | .trap _ => none

/-- Witness 1: Linear 3-field struct with read, in-place write, linear move, and drop.
    Identical return value `110`, with 0 heap allocs, 0 RC header words, and 0 RC ops. -/
theorem witness1_linear_struct_zero_rc_zero_heap :
    let prog : List Instr :=
      [ .alloc 0 (linStructProf 3) [10, 20, 30]
      , .constInt 1 80
      , .writeField 0 1 1
      , .moveVar 2 0
      , .readField 3 2 1
      , .readField 4 2 2
      , .computeAdd 5 3 4
      , .dropVar 2
      , .retVar 5 ]
    (checkLinearProg AbsState.empty prog).isSome = true ∧
    allAllocsLinearPromoted prog = true ∧
    pReturnVal (execPerceus PerceusState.empty prog) = some (.imm 110) ∧
    oReturnVal (execOpt OptState.empty prog) = some (.imm 110) ∧
    pMetricsOf (execPerceus PerceusState.empty prog) =
      some { heapAllocs := 1, stackAllocs := 0, headerWords := 1, payloadWords := 3,
             rcOps := 1, elidedRcOps := 0 } ∧
    oMetricsOf (execOpt OptState.empty prog) =
      some { heapAllocs := 0, stackAllocs := 1, headerWords := 0, payloadWords := 3,
             rcOps := 0, elidedRcOps := 1 } := by decide

/-- Witness 2: Two linear aggregates (struct + tuple) with zero heap allocs, zero RC headers,
    and zero RC ops (saving 2 heap allocs, 2 RC header words, and 2 RC drop ops). -/
theorem witness2_two_linear_aggregates_zero_overhead :
    let prog : List Instr :=
      [ .alloc 0 (linStructProf 2) [7, 13]
      , .alloc 1 (linTupleProf 2) [100, 200]
      , .readField 2 0 0
      , .readField 3 1 1
      , .computeAdd 4 2 3
      , .dropVar 0
      , .dropVar 1
      , .retVar 4 ]
    (checkLinearProg AbsState.empty prog).isSome = true ∧
    allAllocsLinearPromoted prog = true ∧
    pReturnVal (execPerceus PerceusState.empty prog) = some (.imm 207) ∧
    oReturnVal (execOpt OptState.empty prog) = some (.imm 207) ∧
    pMetricsOf (execPerceus PerceusState.empty prog) =
      some { heapAllocs := 2, stackAllocs := 0, headerWords := 2, payloadWords := 4,
             rcOps := 2, elidedRcOps := 0 } ∧
    oMetricsOf (execOpt OptState.empty prog) =
      some { heapAllocs := 0, stackAllocs := 2, headerWords := 0, payloadWords := 4,
             rcOps := 0, elidedRcOps := 2 } := by decide

/-- Witness 3: Mixed program with BOTH a shared escaping heap object (`dupVar` + `storeToGlobal`)
    and a non-escaping linear stack struct. Selective promotion gives identical return value `42`
    while eliminating the linear struct's heap allocation, header word, and drop RC op. -/
theorem witness3_mixed_heap_and_linear_stack_selective :
    let prog : List Instr :=
      [ .alloc 0 (sharedHeapProf 1) [30]
      , .dupVar 1 0
      , .storeToGlobal 1
      , .alloc 2 (linStructProf 1) [12]
      , .readField 3 0 0
      , .readField 4 2 0
      , .computeAdd 5 3 4
      , .dropVar 2
      , .dropVar 0
      , .retVar 5 ]
    (checkLinearProg AbsState.empty prog).isSome = true ∧
    pReturnVal (execPerceus PerceusState.empty prog) = some (.imm 42) ∧
    oReturnVal (execOpt OptState.empty prog) = some (.imm 42) ∧
    pMetricsOf (execPerceus PerceusState.empty prog) =
      some { heapAllocs := 2, stackAllocs := 0, headerWords := 2, payloadWords := 2,
             rcOps := 3, elidedRcOps := 0 } ∧
    oMetricsOf (execOpt OptState.empty prog) =
      some { heapAllocs := 1, stackAllocs := 1, headerWords := 1, payloadWords := 2,
             rcOps := 2, elidedRcOps := 1 } := by decide

/-- CE1a (Ownership Guard — `dupVar` trap):
    Weakening single-linear-ownership to allow `dupVar` on a promoted stack value is rejected
    by `checkLinearProg`; forcing promotion causes `.illegalStackDup` while Perceus returns `84`. -/
theorem ce1a_weakening_ownership_dup_traps :
    let prog : List Instr :=
      [ .alloc 0 (linStructProf 1) [42]
      , .dupVar 1 0
      , .readField 2 0 0
      , .readField 3 1 0
      , .computeAdd 4 2 3
      , .dropVar 0
      , .dropVar 1
      , .retVar 4 ]
    checkLinearProg AbsState.empty prog = none ∧
    pReturnVal (execPerceus PerceusState.empty prog) = some (.imm 84) ∧
    oTrapOf (execOpt OptState.empty prog) = some .illegalStackDup := by decide

/-- CE1b (Ownership Guard — Silent Aliasing Causes Use-After-Free):
    If a header-free stack machine silently aliases a stack slot on `dupVar` (without an RC
    header), dropping the first alias frees the slot and reading the second alias triggers
    `.useAfterFree`, whereas Perceus retains `rc = 1` and returns `42`. -/
theorem ce1b_unchecked_stack_alias_use_after_free :
    let prog : List Instr :=
      [ .alloc 0 (linStructProf 1) [42]
      , .dupVar 1 0
      , .dropVar 0
      , .readField 2 1 0
      , .retVar 2 ]
    checkLinearProg AbsState.empty prog = none ∧
    pReturnVal (execPerceus PerceusState.empty prog) = some (.imm 42) ∧
    oTrapOf (execOptUnsafeAlias OptState.empty prog) = some .useAfterFree := by decide

/-- CE2 (Return Escape Guard):
    Returning a handle to a frame-local header-free stack slot is rejected by `checkLinearProg`
    (and `canElideHeaderToStack` rejects `.escapesReturn`); forcing promotion causes
    `.danglingStackReturn` while Perceus validly returns `.heapRef 0`. -/
theorem ce2_weakening_return_escape_dangling :
    let badProf : AllocProfile :=
      { shape := .structVal 2, ownership := .linearUnique, escape := .escapesReturn,
        withinStackLimit := true }
    let forcedProg : List Instr :=
      [ .alloc 0 (linStructProf 2) [1, 2]
      , .retVar 0 ]
    canElideHeaderToStack badProf = false ∧
    checkLinearProg AbsState.empty forcedProg = none ∧
    pReturnVal (execPerceus PerceusState.empty forcedProg) = some (.heapRef 0) ∧
    oTrapOf (execOpt OptState.empty forcedProg) = some .danglingStackReturn := by decide

/-- CE3 (Global / Heap-Store Escape Guard):
    Storing a header-free stack handle into a global root is rejected by `checkLinearProg`
    (and `canElideHeaderToStack` rejects `.escapesHeapStore`); forcing promotion causes
    `.escapingStackRef` while Perceus succeeds and returns `9`. -/
theorem ce3_weakening_global_escape_traps :
    let badProf : AllocProfile :=
      { shape := .structVal 1, ownership := .linearUnique, escape := .escapesHeapStore,
        withinStackLimit := true }
    let forcedProg : List Instr :=
      [ .alloc 0 (linStructProf 1) [9]
      , .storeToGlobal 0
      , .readField 1 0 0
      , .retVar 1 ]
    canElideHeaderToStack badProf = false ∧
    checkLinearProg AbsState.empty forcedProg = none ∧
    pReturnVal (execPerceus PerceusState.empty forcedProg) = some (.imm 9) ∧
    oTrapOf (execOpt OptState.empty forcedProg) = some .escapingStackRef := by decide

/-- CE4 (Static Size Guard):
    Dynamic buffers (`ValShape.dynBuf`) fail `canElideHeaderToStack` even when uniquely owned
    and frame-local, remaining on the Perceus heap with 1 RC header word. -/
theorem ce4_dynBuf_cannot_promote_to_header_free_stack :
    let dynProf : AllocProfile :=
      { shape := .dynBuf 16, ownership := .linearUnique, escape := .frameLocal,
        withinStackLimit := true }
    canElideHeaderToStack dynProf = false ∧
    selectPlacement dynProf = .heapRC ∧
    headerWordsOf (selectPlacement dynProf) = 1 := by decide

/-- CE5 (Linear Overwrite / Leak Guard):
    Overwriting a variable holding a live linear-local value without first dropping or moving
    it is rejected by `checkLinearProg` (`= none`), preventing silent resource leaks. -/
theorem ce5_overwriting_live_linear_owner_rejected :
    let leakProg : List Instr :=
      [ .alloc 0 (linStructProf 1) [5]
      , .constInt 0 99
      , .retVar 0 ]
    checkLinearProg AbsState.empty leakProg = none := by decide

end ZedVerify.OptLinearHeaderFreeStackAllocSound
