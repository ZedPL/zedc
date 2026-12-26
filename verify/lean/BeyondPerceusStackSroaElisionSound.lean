/-
  Wave 94 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w94_lean_08_sroa_stack_frame_rc`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusStackSroaElisionSound.lean

  Beyond-Perceus Non-Escaping Stack-Local Array/Struct + `sret` Promotion & RC Elision Soundness:
  Formalizes Zed's Beyond-Perceus Tier-2 header-free stack-local array/struct promotion
  (`ir_opt_stack_local_arr.zed`, `ir_opt_sroa_stack_agg.zed`, `ir_opt_sroa_rc.zed`) and
  Tier-3 caller-owned `sret` promotion (`ir_opt_sret_and_frame_arena.zed`), proving:
    1. Fail-Closed Promotion Gate: Enforces all 6 Zed escape edges (E1 return, E2 heap store,
       E3 closure capture, E4 non-RO call / `#any` / FFI / COW mutator, E5 Port/channel/thread
       boundary, E6 loop backedge escape), size bounds (1..=64 scalar array elements, 1..=16
       scalar struct fields, 5..=16-word E1-only `sret` structs), zero RC-bearing children,
       single-owner non-aliasing, and verbatim `@cryptosafe` skip.
    2. Exact Heap Live-Object Accounting: Proves that the operational `liveObjects` counter in
       both the Reference Perceus Heap-RC Machine (`RefState`) and the Beyond-Perceus Promoted
       Stack-SROA/`sret` Machine (`OptState`) equals the exact count of alive heap cells
       (`countLiveBelow`), and satisfies the conservation identity
       `liveObjects + rcFreeCount = totalHeapAllocs`.
    3. Lockstep Bisimulation (`SimRel`): Proves that syntax-directed promotion (`promoteStmt`)
       replacing eligible `allocHeap` with header-free `allocStack`/`initSret` and eliding
       corresponding `rcInc`/`rcDec` preserves:
       - exact scalar register equality,
       - exact element/field value equality for all promoted stack-local and `sret` aggregates,
       - exact heap cell & RC equality for all non-promoted heap objects,
       - exact live-object decomposition `rs.liveObjects = os.liveObjects + promotedLiveCount`,
       across straight-line sequences, `if`/`match` diamonds, and arbitrary counted loops.
    4. Master Exit Live-Zero Theorem (`promoted_elision_preserves_exit_live_zero`):
       Whenever the Reference Perceus execution exits with exact `liveObjects = 0`, the
       Beyond-Perceus promoted execution with RC inc/dec elision ALSO exits with exact
       `liveObjects = 0` (and conversely when promoted objects are balanced,
       `os.liveObjects = 0 ↔ rs.liveObjects = 0`), with zero heap allocations and zero RC
       operations for all promoted aggregates.
    5. Caller-Callee `sret` Composition & Sequential Call Chains: Proves exact word-for-word
       return equivalence and exact `liveObjects = 0` on both callee exit and caller exit,
       and zero cumulative leak across arbitrary sequential function call chains.
    6. Constructive Positive Witnesses (W1–W4) and Six Negative-Control Counterexample
       Theorems (CE1–CE6) verified via `decide` / kernel reduction.

  Pure Lean 4 `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusStackSroaElisionSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/BeyondPerceusStackSroaElisionSound.lean
-/

namespace ZedVerify.BeyondPerceusStackSroaElisionSound

/-! ## Section 0: Self-Contained List & Map Utilities -/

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
    | some xs' => some (x :: xs')
    | none => none

theorem listGet?_set_eq {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α) (xs' : List α),
      listSet? xs i v = some xs' → listGet? xs' i = some v
  | [], _, _, _, h => by simp [listSet?] at h
  | _ :: xs, 0, v, xs', h => by
    simp [listSet?] at h
    subst h
    rfl
  | x :: xs, i + 1, v, xs', h => by
    simp [listSet?] at h
    cases hs : listSet? xs i v with
    | none => rw [hs] at h; contradiction
    | some ys =>
      rw [hs] at h
      injection h with hxs
      subst hxs
      exact listGet?_set_eq xs i v ys hs

theorem listGet?_set_ne {α : Type} :
    ∀ (xs : List α) (i j : Nat) (v : α) (xs' : List α),
      i ≠ j → listSet? xs i v = some xs' → listGet? xs' j = listGet? xs j
  | [], _, _, _, _, _, h => by simp [listSet?] at h
  | _ :: _, 0, 0, _, _, hne, _ => absurd rfl hne
  | _ :: xs, 0, _ + 1, v, xs', _, h => by
    simp [listSet?] at h
    subst h
    rfl
  | x :: xs, i + 1, 0, v, xs', _, h => by
    simp [listSet?] at h
    cases hs : listSet? xs i v with
    | none => rw [hs] at h; contradiction
    | some ys =>
      rw [hs] at h
      injection h with hxs
      subst hxs
      rfl
  | x :: xs, i + 1, j + 1, v, xs', hne, h => by
    simp [listSet?] at h
    cases hs : listSet? xs i v with
    | none => rw [hs] at h; contradiction
    | some ys =>
      rw [hs] at h
      injection h with hxs
      subst hxs
      exact listGet?_set_ne xs i j v ys (fun heq => hne (congrArg Nat.succ heq)) hs

theorem listSet?_length {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α) (xs' : List α),
      listSet? xs i v = some xs' → xs'.length = xs.length
  | [], _, _, _, h => by simp [listSet?] at h
  | _ :: xs, 0, v, xs', h => by
    simp [listSet?] at h
    subst h
    rfl
  | x :: xs, i + 1, v, xs', h => by
    simp [listSet?] at h
    cases hs : listSet? xs i v with
    | none => rw [hs] at h; contradiction
    | some ys =>
      rw [hs] at h
      injection h with hxs
      subst hxs
      simp [listSet?_length xs i v ys hs]

/-- Functional partial map update. -/
def updMap {α β : Type} [DecidableEq α] (m : α → Option β) (k : α) (v : Option β) : α → Option β :=
  fun x => if x = k then v else m x

theorem updMap_eq {α β : Type} [DecidableEq α] (m : α → Option β) (k : α) (v : Option β) :
    updMap m k v k = v := by
  simp [updMap]

theorem updMap_ne {α β : Type} [DecidableEq α] (m : α → Option β) (k x : α) (v : Option β)
    (h : x ≠ k) : updMap m k v x = m x := by
  simp [updMap, h]

/-- Functional total map update. -/
def updTotal {α β : Type} [DecidableEq α] (m : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else m x

theorem updTotal_eq {α β : Type} [DecidableEq α] (m : α → β) (k : α) (v : β) :
    updTotal m k v k = v := by
  simp [updTotal]

theorem updTotal_ne {α β : Type} [DecidableEq α] (m : α → β) (k x : α) (v : β)
    (h : x ≠ k) : updTotal m k v x = m x := by
  simp [updTotal, h]

/-! ## Section 1: Aggregate Kinds, Escape Lattice (E1–E6), and Fail-Closed Promotion Gate -/

/-- Aggregate shapes eligible for Beyond-Perceus Tier-2 stack-local or Tier-3 `sret` promotion. -/
inductive AggKind where
  | stackArray (len : Nat)    -- Tier-2 fixed-size scalar array: 1 ≤ len ≤ 64
  | stackStruct (fields : Nat) -- Tier-2 scalar struct: 1 ≤ fields ≤ 16
  | sretStruct (words : Nat)   -- Tier-3 caller-owned `sret` struct: 5 ≤ words ≤ 16
  deriving DecidableEq, Repr

/-- Word / element arity of an aggregate kind. -/
def AggKind.arity : AggKind → Nat
  | .stackArray n => n
  | .stackStruct n => n
  | .sretStruct n => n

/-- Size bounds matching Zed's Tier-2 (`1..=64` array, `1..=16` struct) and Tier-3 (`5..=16` sret). -/
def isValidShape : AggKind → Bool
  | .stackArray n => decide (1 ≤ n ∧ n ≤ 64)
  | .stackStruct n => decide (1 ≤ n ∧ n ≤ 16)
  | .sretStruct n => decide (5 ≤ n ∧ n ≤ 16)

/-- Complete 6-edge Zed escape & safety summary for a candidate allocation. -/
structure EscapeSummary where
  e1Return : Bool         -- E1: direct function return
  e2HeapStore : Bool      -- E2: stored into heap object or global
  e3ClosureCapture : Bool -- E3: captured by escaping closure
  e4NonRoCall : Bool      -- E4: passed to non-RO call, `#any`, FFI, or COW mutator
  e5PortBoundary : Bool   -- E5: crosses Port / channel / thread boundary
  e6LoopBackedge : Bool   -- E6: escapes across loop backedge
  hasRcChildren : Bool    -- contains RC-managed subfields (requires recursive drop)
  isCryptoSafe : Bool     -- enclosing function is `@cryptosafe` (must skip verbatim)
  isAliased : Bool        -- multiple linear owners / non-unique alias
  deriving DecidableEq, Repr

/-- Strictly non-escaping: none of E1..E6 occur. -/
def noEscape (e : EscapeSummary) : Bool :=
  !e.e1Return && !e.e2HeapStore && !e.e3ClosureCapture &&
  !e.e4NonRoCall && !e.e5PortBoundary && !e.e6LoopBackedge

/-- E1-only escape: escapes callee solely via direct return; E2..E6 are all false. -/
def e1OnlyEscape (e : EscapeSummary) : Bool :=
  e.e1Return && !e.e2HeapStore && !e.e3ClosureCapture &&
  !e.e4NonRoCall && !e.e5PortBoundary && !e.e6LoopBackedge

/-- Common header-free safety preconditions (no RC children, not `@cryptosafe`, unique owner). -/
def headerFreeSafe (e : EscapeSummary) : Bool :=
  !e.hasRcChildren && !e.isCryptoSafe && !e.isAliased

/-- Fail-closed Tier-2 stack-local array/struct promotion gate. -/
def canPromoteStackLocal (k : AggKind) (e : EscapeSummary) : Bool :=
  match k with
  | .stackArray _ => isValidShape k && noEscape e && headerFreeSafe e
  | .stackStruct _ => isValidShape k && noEscape e && headerFreeSafe e
  | .sretStruct _ => false

/-- Fail-closed Tier-3 caller-owned `sret` promotion gate (5..=16-word E1-only structs). -/
def canPromoteSret (k : AggKind) (e : EscapeSummary) : Bool :=
  match k with
  | .sretStruct _ => isValidShape k && e1OnlyEscape e && headerFreeSafe e
  | _ => false

/-- Unified Beyond-Perceus stack/sret promotion gate. -/
def canPromote (k : AggKind) (e : EscapeSummary) : Bool :=
  canPromoteStackLocal k e || canPromoteSret k e

/-- `@cryptosafe` functions are never promoted (skipped verbatim). -/
theorem cryptosafe_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.isCryptoSafe = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, headerFreeSafe, h]

/-- RC-bearing children block header-free promotion (prevents child-object leaks). -/
theorem rcChildren_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.hasRcChildren = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, headerFreeSafe, h]

/-- Aliased allocations are rejected by the promotion gate. -/
theorem aliased_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.isAliased = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, headerFreeSafe, h]

/-- E2 heap store blocks both Tier-2 stack-local and Tier-3 `sret` promotion. -/
theorem e2_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.e2HeapStore = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, noEscape, e1OnlyEscape, h]

/-- E3 closure capture blocks both Tier-2 stack-local and Tier-3 `sret` promotion. -/
theorem e3_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.e3ClosureCapture = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, noEscape, e1OnlyEscape, h]

/-- E4 non-RO call / `#any` / FFI blocks promotion. -/
theorem e4_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.e4NonRoCall = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, noEscape, e1OnlyEscape, h]

/-- E5 Port/channel/thread boundary blocks promotion. -/
theorem e5_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.e5PortBoundary = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, noEscape, e1OnlyEscape, h]

/-- E6 loop backedge escape blocks promotion. -/
theorem e6_blocks_promotion (k : AggKind) (e : EscapeSummary)
    (h : e.e6LoopBackedge = true) : canPromote k e = false := by
  cases k <;> simp [canPromote, canPromoteStackLocal, canPromoteSret, noEscape, e1OnlyEscape, h]

/-- E1 return blocks Tier-2 stack-local promotion (must use Tier-3 `sret` or heap). -/
theorem e1_blocks_stackLocal (k : AggKind) (e : EscapeSummary)
    (h : e.e1Return = true) : canPromoteStackLocal k e = false := by
  cases k <;> simp [canPromoteStackLocal, noEscape, h]

/-- Tier-2 stack-local and Tier-3 `sret` promotion are mutually exclusive. -/
theorem stackLocal_sret_disjoint (k : AggKind) (e : EscapeSummary) :
    ¬ (canPromoteStackLocal k e = true ∧ canPromoteSret k e = true) := by
  cases k <;> simp [canPromoteStackLocal, canPromoteSret]

/-- Zero-length arrays and oversized arrays (>64) are rejected. -/
theorem array_bounds_enforced (n : Nat) (e : EscapeSummary)
    (h : n = 0 ∨ n > 64) : canPromote (.stackArray n) e = false := by
  rcases h with rfl | hgt
  · simp [canPromote, canPromoteStackLocal, canPromoteSret, isValidShape]
  · have hnd : ¬ (1 ≤ n ∧ n ≤ 64) := by omega
    simp [canPromote, canPromoteStackLocal, canPromoteSret, isValidShape, hnd]

/-- `sret` structs outside 5..=16 words are rejected (≤4 words use register pairs; >16 stay heap). -/
theorem sret_bounds_enforced (w : Nat) (e : EscapeSummary)
    (h : w ≤ 4 ∨ w > 16) : canPromote (.sretStruct w) e = false := by
  have hnd : ¬ (5 ≤ w ∧ w ≤ 16) := by omega
  simp [canPromote, canPromoteStackLocal, canPromoteSret, isValidShape, hnd]

/-! ## Section 2: Concrete IR, Reference Perceus Machine, and Beyond-Perceus Promoted Machine -/

abbrev Var := Nat
abbrev Loc := Nat
abbrev Val := Int

/-- Heap-allocated Perceus cell with explicit RC header and liveness flag. -/
structure HeapCell where
  rc : Nat
  kind : AggKind
  elems : List Val
  alive : Bool
  deriving DecidableEq, Repr

/-- Header-free Tier-2 stack-frame aggregate (no RC header word, reclaimed on frame exit). -/
structure StackCell where
  kind : AggKind
  elems : List Val
  deriving DecidableEq, Repr

/-- Header-free Tier-3 caller-owned `sret` slot (no RC header word, owned by caller frame). -/
structure SretSlot where
  words : Nat
  elems : List Val
  initialized : Bool
  deriving DecidableEq, Repr

/-- Beyond-Perceus IR instructions (covering both pre-promotion and post-promotion forms). -/
inductive BpInstr where
  | allocHeap (dst : Var) (kind : AggKind) (init : List Val)
  | allocStack (dst : Var) (kind : AggKind) (init : List Val)
  | initSret (dst : Var) (words : Nat) (init : List Val)
  | rcInc (v : Var)
  | rcDec (v : Var)
  | elidedRcInc (v : Var)
  | elidedRcDec (v : Var)
  | loadElem (dst : Var) (agg : Var) (idx : Nat)
  | storeElem (agg : Var) (idx : Nat) (val : Val)
  | nop
  deriving DecidableEq, Repr

/-- Structured control-flow statements (straight-line, `if`/`match` diamonds, counted loops). -/
inductive BpStmt where
  | skip
  | instr (i : BpInstr)
  | seq (s1 s2 : BpStmt)
  | ite (cond : Bool) (tBranch eBranch : BpStmt)
  | loop (iters : Nat) (body : BpStmt)
  deriving DecidableEq, Repr

/-- Reference Perceus Heap-RC Machine state. -/
structure RefState where
  heap : Nat → Option HeapCell
  env : Var → Option Nat
  scalars : Var → Val
  nextLoc : Nat
  liveObjects : Nat
  totalHeapAllocs : Nat
  rcIncCount : Nat
  rcDecCount : Nat
  rcFreeCount : Nat
  fault : Bool

/-- Initial empty Reference Perceus state (liveObjects = 0). -/
def RefState.empty : RefState :=
  { heap := fun _ => none
    env := fun _ => none
    scalars := fun _ => 0
    nextLoc := 0
    liveObjects := 0
    totalHeapAllocs := 0
    rcIncCount := 0
    rcDecCount := 0
    rcFreeCount := 0
    fault := false }

/-- Beyond-Perceus Promoted Stack-SROA + `sret` Machine state. -/
structure OptState where
  heap : Nat → Option HeapCell
  stack : Nat → Option StackCell
  sretSlot : Option SretSlot
  envHeap : Var → Option Nat
  envStack : Var → Option Nat
  envSret : Option Var
  scalars : Var → Val
  nextHeapLoc : Nat
  nextStackLoc : Nat
  liveObjects : Nat
  totalHeapAllocs : Nat
  rcIncCount : Nat
  rcDecCount : Nat
  rcFreeCount : Nat
  elidedRcOps : Nat
  fault : Bool

/-- Initial empty Beyond-Perceus state (liveObjects = 0). -/
def OptState.empty : OptState :=
  { heap := fun _ => none
    stack := fun _ => none
    sretSlot := none
    envHeap := fun _ => none
    envStack := fun _ => none
    envSret := none
    scalars := fun _ => 0
    nextHeapLoc := 0
    nextStackLoc := 0
    liveObjects := 0
    totalHeapAllocs := 0
    rcIncCount := 0
    rcDecCount := 0
    rcFreeCount := 0
    elidedRcOps := 0
    fault := false }

/-- Reference Perceus single-instruction operational semantics. -/
def stepRef (st : RefState) (ins : BpInstr) : RefState :=
  if st.fault then st
  else
    match ins with
    | .allocHeap dst kind init =>
      { st with
        heap := updMap st.heap st.nextLoc (some { rc := 1, kind := kind, elems := init, alive := true })
        env := updMap st.env dst (some st.nextLoc)
        nextLoc := st.nextLoc + 1
        liveObjects := st.liveObjects + 1
        totalHeapAllocs := st.totalHeapAllocs + 1 }
    | .allocStack _ _ _ => { st with fault := true } -- Reference machine has no stack-promoted ops
    | .initSret _ _ _ => { st with fault := true }   -- Reference machine has no sret-promoted ops
    | .rcInc v =>
      match st.env v with
      | some loc =>
        match st.heap loc with
        | some cell =>
          if cell.alive then
            { st with
              heap := updMap st.heap loc (some { cell with rc := cell.rc + 1 })
              rcIncCount := st.rcIncCount + 1 }
          else { st with fault := true }
        | none => { st with fault := true }
      | none => { st with fault := true }
    | .rcDec v =>
      match st.env v with
      | some loc =>
        match st.heap loc with
        | some cell =>
          if cell.alive && cell.rc > 0 then
            if cell.rc == 1 then
              { st with
                heap := updMap st.heap loc (some { cell with rc := 0, alive := false })
                liveObjects := st.liveObjects - 1
                rcDecCount := st.rcDecCount + 1
                rcFreeCount := st.rcFreeCount + 1 }
            else
              { st with
                heap := updMap st.heap loc (some { cell with rc := cell.rc - 1 })
                rcDecCount := st.rcDecCount + 1 }
          else { st with fault := true }
        | none => { st with fault := true }
      | none => { st with fault := true }
    | .elidedRcInc _ => { st with fault := true }
    | .elidedRcDec _ => { st with fault := true }
    | .loadElem dst agg idx =>
      match st.env agg with
      | some loc =>
        match st.heap loc with
        | some cell =>
          if cell.alive then
            match listGet? cell.elems idx with
            | some val => { st with scalars := updTotal st.scalars dst val }
            | none => { st with fault := true }
          else { st with fault := true }
        | none => { st with fault := true }
      | none => { st with fault := true }
    | .storeElem agg idx val =>
      match st.env agg with
      | some loc =>
        match st.heap loc with
        | some cell =>
          if cell.alive then
            match listSet? cell.elems idx val with
            | some elems' =>
              { st with heap := updMap st.heap loc (some { cell with elems := elems' }) }
            | none => { st with fault := true }
          else { st with fault := true }
        | none => { st with fault := true }
      | none => { st with fault := true }
    | .nop => st

/-- Structurally recursive state-transition iterator (kernel-reducible for `decide`). -/
def repeatState {σ : Type} (f : σ → σ) : Nat → σ → σ
  | 0, st => st
  | n + 1, st => repeatState f n (f st)

/-- Reference Perceus statement evaluation (structurally recursive). -/
def evalRef (st : RefState) : BpStmt → RefState
  | .skip => st
  | .instr i => stepRef st i
  | .seq s1 s2 => evalRef (evalRef st s1) s2
  | .ite cond tBranch eBranch => if cond then evalRef st tBranch else evalRef st eBranch
  | .loop n body => repeatState (fun s => evalRef s body) n st

/-- Beyond-Perceus Promoted Stack-SROA + `sret` single-instruction operational semantics. -/
def stepOpt (st : OptState) (ins : BpInstr) : OptState :=
  if st.fault then st
  else
    match ins with
    | .allocHeap dst kind init =>
      { st with
        heap := updMap st.heap st.nextHeapLoc (some { rc := 1, kind := kind, elems := init, alive := true })
        envHeap := updMap st.envHeap dst (some st.nextHeapLoc)
        nextHeapLoc := st.nextHeapLoc + 1
        liveObjects := st.liveObjects + 1
        totalHeapAllocs := st.totalHeapAllocs + 1 }
    | .allocStack dst kind init =>
      { st with
        stack := updMap st.stack st.nextStackLoc (some { kind := kind, elems := init })
        envStack := updMap st.envStack dst (some st.nextStackLoc)
        nextStackLoc := st.nextStackLoc + 1 }
    | .initSret dst words init =>
      { st with
        sretSlot := some { words := words, elems := init, initialized := true }
        envSret := some dst }
    | .rcInc v =>
      match st.envHeap v with
      | some loc =>
        match st.heap loc with
        | some cell =>
          if cell.alive then
            { st with
              heap := updMap st.heap loc (some { cell with rc := cell.rc + 1 })
              rcIncCount := st.rcIncCount + 1 }
          else { st with fault := true }
        | none => { st with fault := true }
      | none => { st with fault := true }
    | .rcDec v =>
      match st.envHeap v with
      | some loc =>
        match st.heap loc with
        | some cell =>
          if cell.alive && cell.rc > 0 then
            if cell.rc == 1 then
              { st with
                heap := updMap st.heap loc (some { cell with rc := 0, alive := false })
                liveObjects := st.liveObjects - 1
                rcDecCount := st.rcDecCount + 1
                rcFreeCount := st.rcFreeCount + 1 }
            else
              { st with
                heap := updMap st.heap loc (some { cell with rc := cell.rc - 1 })
                rcDecCount := st.rcDecCount + 1 }
          else { st with fault := true }
        | none => { st with fault := true }
      | none => { st with fault := true }
    | .elidedRcInc _ =>
      { st with elidedRcOps := st.elidedRcOps + 1 }
    | .elidedRcDec _ =>
      { st with elidedRcOps := st.elidedRcOps + 1 }
    | .loadElem dst agg idx =>
      if st.envSret == some agg then
        match st.sretSlot with
        | some slot =>
          if slot.initialized then
            match listGet? slot.elems idx with
            | some val => { st with scalars := updTotal st.scalars dst val }
            | none => { st with fault := true }
          else { st with fault := true }
        | none => { st with fault := true }
      else
        match st.envStack agg with
        | some sl =>
          match st.stack sl with
          | some scell =>
            match listGet? scell.elems idx with
            | some val => { st with scalars := updTotal st.scalars dst val }
            | none => { st with fault := true }
          | none => { st with fault := true }
        | none =>
          match st.envHeap agg with
          | some loc =>
            match st.heap loc with
            | some cell =>
              if cell.alive then
                match listGet? cell.elems idx with
                | some val => { st with scalars := updTotal st.scalars dst val }
                | none => { st with fault := true }
              else { st with fault := true }
            | none => { st with fault := true }
          | none => { st with fault := true }
    | .storeElem agg idx val =>
      if st.envSret == some agg then
        match st.sretSlot with
        | some slot =>
          if slot.initialized then
            match listSet? slot.elems idx val with
            | some elems' =>
              { st with sretSlot := some { slot with elems := elems' } }
            | none => { st with fault := true }
          else { st with fault := true }
        | none => { st with fault := true }
      else
        match st.envStack agg with
        | some sl =>
          match st.stack sl with
          | some scell =>
            match listSet? scell.elems idx val with
            | some elems' =>
              { st with stack := updMap st.stack sl (some { scell with elems := elems' }) }
            | none => { st with fault := true }
          | none => { st with fault := true }
        | none =>
          match st.envHeap agg with
          | some loc =>
            match st.heap loc with
            | some cell =>
              if cell.alive then
                match listSet? cell.elems idx val with
                | some elems' =>
                  { st with heap := updMap st.heap loc (some { cell with elems := elems' }) }
                | none => { st with fault := true }
              else { st with fault := true }
            | none => { st with fault := true }
          | none => { st with fault := true }
    | .nop => st

/-- Beyond-Perceus statement evaluation (structurally recursive). -/
def evalOpt (st : OptState) : BpStmt → OptState
  | .skip => st
  | .instr i => stepOpt st i
  | .seq s1 s2 => evalOpt (evalOpt st s1) s2
  | .ite cond tBranch eBranch => if cond then evalOpt st tBranch else evalOpt st eBranch
  | .loop n body => repeatState (fun s => evalOpt s body) n st

/-! ## Section 3: Exact Live-Object Counting & Heap Conservation Invariants -/

/-- Exact count of alive heap cells at addresses `< n` satisfying predicate `pred`. -/
def countLiveWhere (h : Nat → Option HeapCell) (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    countLiveWhere h pred n +
      match h n with
      | some c => if c.alive && pred n then 1 else 0
      | none => 0

/-- Exact count of all alive heap cells at addresses `< n`. -/
def countLiveBelow (h : Nat → Option HeapCell) (n : Nat) : Nat :=
  countLiveWhere h (fun _ => true) n

theorem countLiveWhere_ext (h1 h2 : Nat → Option HeapCell) (p1 p2 : Nat → Bool) :
    ∀ n, (∀ l, l < n → h1 l = h2 l ∧ p1 l = p2 l) →
      countLiveWhere h1 p1 n = countLiveWhere h2 p2 n
  | 0, _ => rfl
  | n + 1, heq => by
    simp only [countLiveWhere]
    have hprev : countLiveWhere h1 p1 n = countLiveWhere h2 p2 n :=
      countLiveWhere_ext h1 h2 p1 p2 n (fun l hl => heq l (Nat.lt_succ_of_lt hl))
    have hlast := heq n (Nat.lt_succ_self n)
    rw [hprev, hlast.1, hlast.2]

theorem countLiveWhere_partition (h : Nat → Option HeapCell) (p : Nat → Bool) :
    ∀ n, countLiveBelow h n =
      countLiveWhere h p n + countLiveWhere h (fun l => !p l) n
  | 0 => rfl
  | n + 1 => by
    simp only [countLiveBelow, countLiveWhere]
    have ih := countLiveWhere_partition h p n
    simp only [countLiveBelow] at ih
    cases h n with
    | none => simp [ih]
    | some c =>
      rcases c with ⟨_, _, _, al⟩
      dsimp only
      cases al <;> (by_cases hpn : p n = true <;> simp [hpn] <;> omega)

theorem countLiveWhere_upd_same_alive (h : Nat → Option HeapCell) (p : Nat → Bool)
    (loc : Nat) (c c' : HeapCell) (hget : h loc = some c) (hal : c'.alive = c.alive) :
    ∀ n, countLiveWhere (updMap h loc (some c')) p n = countLiveWhere h p n
  | 0 => rfl
  | n + 1 => by
    simp only [countLiveWhere]
    have ih := countLiveWhere_upd_same_alive h p loc c c' hget hal n
    rw [ih]
    by_cases hln : n = loc
    · subst hln
      rw [updMap_eq, hget]
      dsimp only
      rw [hal]
    · rw [updMap_ne _ _ _ _ hln]

theorem countLiveWhere_upd_free (h : Nat → Option HeapCell) (p : Nat → Bool)
    (loc : Nat) (c c' : HeapCell) (hget : h loc = some c)
    (hal1 : c.alive = true) (hal2 : c'.alive = false) :
    ∀ n, loc < n →
      countLiveWhere (updMap h loc (some c')) p n + (if p loc then 1 else 0) =
      countLiveWhere h p n
  | 0, hlt => absurd hlt (Nat.not_lt_zero loc)
  | n + 1, hlt => by
    simp only [countLiveWhere]
    by_cases hln : n = loc
    · subst hln
      have heq : countLiveWhere (updMap h n (some c')) p n = countLiveWhere h p n :=
        countLiveWhere_ext _ _ _ _ n (fun l hl => ⟨updMap_ne _ _ _ _ (Nat.ne_of_lt hl), rfl⟩)
      rw [heq, updMap_eq, hget]
      dsimp only
      rw [hal1, hal2]
      cases p n <;> simp <;> omega
    · have hlt' : loc < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hln)
      have ih := countLiveWhere_upd_free h p loc c c' hget hal1 hal2 n hlt'
      rw [updMap_ne _ _ _ _ hln]
      omega

theorem countLiveWhere_alloc_top (h : Nat → Option HeapCell) (p : Nat → Bool)
    (n : Nat) (c : HeapCell) (hal : c.alive = true) :
    countLiveWhere (updMap h n (some c)) p (n + 1) =
    countLiveWhere h p n + (if p n then 1 else 0) := by
  simp only [countLiveWhere]
  have heq : countLiveWhere (updMap h n (some c)) p n = countLiveWhere h p n :=
    countLiveWhere_ext _ _ _ _ n (fun l hl => ⟨updMap_ne _ _ _ _ (Nat.ne_of_lt hl), rfl⟩)
  rw [heq, updMap_eq]
  dsimp only
  rw [hal]
  cases p n <;> simp

/-- Well-formedness invariant of the Reference Perceus heap machine. -/
structure RefWf (st : RefState) : Prop where
  fresh_above : ∀ l, l ≥ st.nextLoc → st.heap l = none
  env_in_bounds : ∀ v l, st.env v = some l → l < st.nextLoc
  live_exact : st.liveObjects = countLiveBelow st.heap st.nextLoc
  conservation : st.liveObjects + st.rcFreeCount = st.totalHeapAllocs

theorem RefWf.empty : RefWf RefState.empty :=
  { fresh_above := fun _ _ => rfl
    env_in_bounds := fun _ _ h => by simp [RefState.empty] at h
    live_exact := rfl
    conservation := rfl }

/-- Well-formedness invariant of the Beyond-Perceus promoted machine. -/
structure OptWf (st : OptState) : Prop where
  fresh_heap_above : ∀ l, l ≥ st.nextHeapLoc → st.heap l = none
  fresh_stack_above : ∀ l, l ≥ st.nextStackLoc → st.stack l = none
  envHeap_in_bounds : ∀ v l, st.envHeap v = some l → l < st.nextHeapLoc
  envStack_in_bounds : ∀ v l, st.envStack v = some l → l < st.nextStackLoc
  live_exact : st.liveObjects = countLiveBelow st.heap st.nextHeapLoc
  conservation : st.liveObjects + st.rcFreeCount = st.totalHeapAllocs

theorem OptWf.empty : OptWf OptState.empty :=
  { fresh_heap_above := fun _ _ => rfl
    fresh_stack_above := fun _ _ => rfl
    envHeap_in_bounds := fun _ _ h => by simp [OptState.empty] at h
    envStack_in_bounds := fun _ _ h => by simp [OptState.empty] at h
    live_exact := rfl
    conservation := rfl }

theorem stepRef_preserves_wf (st : RefState) (ins : BpInstr) (hwf : RefWf st) :
    RefWf (stepRef st ins) := by
  cases hf : st.fault with
  | true => simp only [stepRef, hf, ↓reduceIte]; exact hwf
  | false =>
    simp only [stepRef, hf, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | allocHeap dst kind init =>
      dsimp only
      refine
        { fresh_above := fun l hl => by
            dsimp only at *
            rw [updMap_ne _ _ _ _ (by omega)]
            exact hwf.fresh_above l (by omega)
          env_in_bounds := fun v l hv => by
            dsimp only at *
            by_cases hvd : v = dst
            · subst hvd; rw [updMap_eq] at hv; injection hv with hl; omega
            · rw [updMap_ne _ _ _ _ hvd] at hv
              exact Nat.lt_succ_of_lt (hwf.env_in_bounds v l hv)
          live_exact := by
            dsimp only at *
            simp only [countLiveBelow]
            rw [countLiveWhere_alloc_top st.heap (fun _ => true) st.nextLoc _ rfl]
            simp only [ite_true]
            have := hwf.live_exact
            simp only [countLiveBelow] at this
            omega
          conservation := by
            dsimp only at *
            have := hwf.conservation
            omega }
    | allocStack _ _ _ => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | initSret _ _ _ => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | rcInc v =>
      dsimp only
      cases hve : st.env v with
      | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
      | some loc =>
        dsimp only
        cases hhl : st.heap loc with
        | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some cell =>
          dsimp only
          by_cases hal : cell.alive = true
          · simp only [hal, ↓reduceIte]
            have hloc_lt := hwf.env_in_bounds v loc hve
            refine
              { fresh_above := fun l hl => by
                  dsimp only at *
                  rw [updMap_ne _ _ _ _ (by omega)]
                  exact hwf.fresh_above l hl
                env_in_bounds := hwf.env_in_bounds
                live_exact := by
                  dsimp only at *
                  simp only [countLiveBelow]
                  rw [countLiveWhere_upd_same_alive st.heap (fun _ => true) loc cell _ hhl (by simp [hal])]
                  exact hwf.live_exact
                conservation := hwf.conservation }
          · simp only [hal]
            exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | rcDec v =>
      dsimp only
      cases hve : st.env v with
      | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
      | some loc =>
        dsimp only
        cases hhl : st.heap loc with
        | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some cell =>
          dsimp only
          by_cases hok : (cell.alive && decide (cell.rc > 0)) = true
          · simp only [hok, ↓reduceIte]
            have hal : cell.alive = true := by
              cases hca : cell.alive <;> simp [hca] at hok; rfl
            have hloc_lt := hwf.env_in_bounds v loc hve
            by_cases hrc1 : (cell.rc == 1) = true
            · simp only [hrc1, ↓reduceIte]
              have hfree := countLiveWhere_upd_free st.heap (fun _ => true) loc cell
                { cell with rc := 0, alive := false } hhl hal rfl st.nextLoc hloc_lt
              simp only [ite_true] at hfree
              have hlive_eq := hwf.live_exact
              simp only [countLiveBelow] at hlive_eq
              have hpos : st.liveObjects ≥ 1 := by omega
              refine
                { fresh_above := fun l hl => by
                    dsimp only at *
                    rw [updMap_ne _ _ _ _ (by omega)]
                    exact hwf.fresh_above l hl
                  env_in_bounds := hwf.env_in_bounds
                  live_exact := by
                    dsimp only at *
                    simp only [countLiveBelow]
                    omega
                  conservation := by
                    dsimp only at *
                    have := hwf.conservation
                    omega }
            · simp [hrc1]
              refine
                { fresh_above := fun l hl => by
                    dsimp only at *
                    rw [updMap_ne _ _ _ _ (by omega)]
                    exact hwf.fresh_above l hl
                  env_in_bounds := hwf.env_in_bounds
                  live_exact := by
                    simp only [countLiveBelow]
                    rw [countLiveWhere_upd_same_alive st.heap (fun _ => true) loc cell _ hhl (by simp [hal])]
                    exact hwf.live_exact
                  conservation := hwf.conservation }
          · simp only [hok]
            exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | elidedRcInc _ => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | elidedRcDec _ => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | loadElem dst agg idx =>
      dsimp only
      cases st.env agg with
      | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
      | some loc =>
        dsimp only
        cases st.heap loc with
        | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some cell =>
          dsimp only
          by_cases hal : cell.alive = true
          · simp only [hal, ↓reduceIte]
            cases listGet? cell.elems idx <;> exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
          · simp only [hal]; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | storeElem agg idx val =>
      dsimp only
      cases hve : st.env agg with
      | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
      | some loc =>
        dsimp only
        cases hhl : st.heap loc with
        | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some cell =>
          dsimp only
          by_cases hal : cell.alive = true
          · simp only [hal, ↓reduceIte]
            cases listSet? cell.elems idx val with
            | none => dsimp only; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
            | some elems' =>
              dsimp only
              have hloc_lt := hwf.env_in_bounds agg loc hve
              refine
                { fresh_above := fun l hl => by
                    dsimp only at *
                    rw [updMap_ne _ _ _ _ (by omega)]
                    exact hwf.fresh_above l hl
                  env_in_bounds := hwf.env_in_bounds
                  live_exact := by
                    dsimp only at *
                    simp only [countLiveBelow]
                    rw [countLiveWhere_upd_same_alive st.heap (fun _ => true) loc cell _ hhl (by simp [hal])]
                    exact hwf.live_exact
                  conservation := hwf.conservation }
          · simp only [hal]; exact ⟨hwf.fresh_above, hwf.env_in_bounds, hwf.live_exact, hwf.conservation⟩
    | nop => dsimp only; exact hwf

theorem evalRef_preserves_wf (st : RefState) (s : BpStmt) (hwf : RefWf st) :
    RefWf (evalRef st s) := by
  induction s generalizing st with
  | skip => simp only [evalRef]; exact hwf
  | instr i => simp only [evalRef]; exact stepRef_preserves_wf st i hwf
  | seq s1 s2 ih1 ih2 => simp only [evalRef]; exact ih2 (evalRef st s1) (ih1 st hwf)
  | ite cond t e iht ihe =>
    simp only [evalRef]
    split
    · exact iht st hwf
    · exact ihe st hwf
  | loop n body ih =>
    simp only [evalRef]
    induction n generalizing st with
    | zero => exact hwf
    | succ k ihk => exact ihk (evalRef st body) (ih st hwf)

theorem stepOpt_preserves_wf (st : OptState) (ins : BpInstr) (hwf : OptWf st) :
    OptWf (stepOpt st ins) := by
  cases hf : st.fault with
  | true => simp only [stepOpt, hf, ↓reduceIte]; exact hwf
  | false =>
    simp only [stepOpt, hf, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | allocHeap dst kind init =>
      dsimp only
      refine
        { fresh_heap_above := fun l hl => by
            dsimp only at *
            rw [updMap_ne _ _ _ _ (by omega)]
            exact hwf.fresh_heap_above l (by omega)
          fresh_stack_above := hwf.fresh_stack_above
          envHeap_in_bounds := fun v l hv => by
            dsimp only at *
            by_cases hvd : v = dst
            · subst hvd; rw [updMap_eq] at hv; injection hv with hl; omega
            · rw [updMap_ne _ _ _ _ hvd] at hv
              exact Nat.lt_succ_of_lt (hwf.envHeap_in_bounds v l hv)
          envStack_in_bounds := hwf.envStack_in_bounds
          live_exact := by
            dsimp only at *
            simp only [countLiveBelow]
            rw [countLiveWhere_alloc_top st.heap (fun _ => true) st.nextHeapLoc _ rfl]
            simp only [ite_true]
            have := hwf.live_exact
            simp only [countLiveBelow] at this
            omega
          conservation := by
            dsimp only at *
            have := hwf.conservation
            omega }
    | allocStack dst kind init =>
      dsimp only
      refine
        { fresh_heap_above := hwf.fresh_heap_above
          fresh_stack_above := fun l hl => by
            dsimp only at *
            rw [updMap_ne _ _ _ _ (by omega)]
            exact hwf.fresh_stack_above l (by omega)
          envHeap_in_bounds := hwf.envHeap_in_bounds
          envStack_in_bounds := fun v l hv => by
            dsimp only at *
            by_cases hvd : v = dst
            · subst hvd; rw [updMap_eq] at hv; injection hv with hl; omega
            · rw [updMap_ne _ _ _ _ hvd] at hv
              exact Nat.lt_succ_of_lt (hwf.envStack_in_bounds v l hv)
          live_exact := hwf.live_exact
          conservation := hwf.conservation }
    | initSret _ _ _ => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
    | rcInc v =>
      dsimp only
      cases hve : st.envHeap v with
      | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
      | some loc =>
        dsimp only
        cases hhl : st.heap loc with
        | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some cell =>
          dsimp only
          by_cases hal : cell.alive = true
          · simp only [hal, ↓reduceIte]
            have hloc_lt := hwf.envHeap_in_bounds v loc hve
            refine
              { fresh_heap_above := fun l hl => by
                  dsimp only at *
                  rw [updMap_ne _ _ _ _ (by omega)]
                  exact hwf.fresh_heap_above l hl
                fresh_stack_above := hwf.fresh_stack_above
                envHeap_in_bounds := hwf.envHeap_in_bounds
                envStack_in_bounds := hwf.envStack_in_bounds
                live_exact := by
                  dsimp only at *
                  simp only [countLiveBelow]
                  rw [countLiveWhere_upd_same_alive st.heap (fun _ => true) loc cell _ hhl (by simp [hal])]
                  exact hwf.live_exact
                conservation := hwf.conservation }
          · simp only [hal]; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
    | rcDec v =>
      dsimp only
      cases hve : st.envHeap v with
      | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
      | some loc =>
        dsimp only
        cases hhl : st.heap loc with
        | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some cell =>
          dsimp only
          by_cases hok : (cell.alive && decide (cell.rc > 0)) = true
          · simp only [hok, ↓reduceIte]
            have hal : cell.alive = true := by
              cases hca : cell.alive <;> simp [hca] at hok; rfl
            have hloc_lt := hwf.envHeap_in_bounds v loc hve
            by_cases hrc1 : (cell.rc == 1) = true
            · simp only [hrc1, ↓reduceIte]
              have hfree := countLiveWhere_upd_free st.heap (fun _ => true) loc cell
                { cell with rc := 0, alive := false } hhl hal rfl st.nextHeapLoc hloc_lt
              simp only [ite_true] at hfree
              have hlive_eq := hwf.live_exact
              simp only [countLiveBelow] at hlive_eq
              have hpos : st.liveObjects ≥ 1 := by omega
              refine
                { fresh_heap_above := fun l hl => by
                    dsimp only at *
                    rw [updMap_ne _ _ _ _ (by omega)]
                    exact hwf.fresh_heap_above l hl
                  fresh_stack_above := hwf.fresh_stack_above
                  envHeap_in_bounds := hwf.envHeap_in_bounds
                  envStack_in_bounds := hwf.envStack_in_bounds
                  live_exact := by
                    dsimp only at *
                    simp only [countLiveBelow]
                    omega
                  conservation := by
                    dsimp only at *
                    have := hwf.conservation
                    omega }
            · simp [hrc1]
              refine
                { fresh_heap_above := fun l hl => by
                    dsimp only at *
                    rw [updMap_ne _ _ _ _ (by omega)]
                    exact hwf.fresh_heap_above l hl
                  fresh_stack_above := hwf.fresh_stack_above
                  envHeap_in_bounds := hwf.envHeap_in_bounds
                  envStack_in_bounds := hwf.envStack_in_bounds
                  live_exact := by
                    simp only [countLiveBelow]
                    rw [countLiveWhere_upd_same_alive st.heap (fun _ => true) loc cell _ hhl (by simp [hal])]
                    exact hwf.live_exact
                  conservation := hwf.conservation }
          · simp only [hok]; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
    | elidedRcInc _ => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
    | elidedRcDec _ => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
    | loadElem dst agg idx =>
      dsimp only
      by_cases hs : (st.envSret == some agg) = true
      · simp [hs]
        cases st.sretSlot with
        | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some slot =>
          dsimp only
          by_cases hi : slot.initialized = true
          · simp only [hi, ↓reduceIte]
            cases listGet? slot.elems idx <;> exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
          · simp only [hi]; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
      · simp [hs]
        cases st.envStack agg with
        | some sl =>
          dsimp only
          cases st.stack sl with
          | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
          | some sc => dsimp only; cases listGet? sc.elems idx <;> exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
        | none =>
          dsimp only
          cases st.envHeap agg with
          | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
          | some loc =>
            dsimp only
            cases st.heap loc with
            | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
            | some cell =>
              dsimp only
              by_cases hal : cell.alive = true
              · simp only [hal, ↓reduceIte]
                cases listGet? cell.elems idx <;> exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
              · simp only [hal]; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
    | storeElem agg idx val =>
      dsimp only
      by_cases hs : (st.envSret == some agg) = true
      · simp [hs]
        cases st.sretSlot with
        | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
        | some slot =>
          dsimp only
          by_cases hi : slot.initialized = true
          · simp only [hi, ↓reduceIte]
            cases listSet? slot.elems idx val <;> exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
          · simp only [hi]; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
      · simp [hs]
        cases hsl : st.envStack agg with
        | some sl =>
          dsimp only
          cases hsc : st.stack sl with
          | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
          | some sc =>
            dsimp only
            cases listSet? sc.elems idx val with
            | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
            | some elems' =>
              dsimp only
              have hsl_lt := hwf.envStack_in_bounds agg sl hsl
              refine
                { fresh_heap_above := hwf.fresh_heap_above
                  fresh_stack_above := fun l hl => by
                    dsimp only at *
                    rw [updMap_ne _ _ _ _ (by omega)]
                    exact hwf.fresh_stack_above l hl
                  envHeap_in_bounds := hwf.envHeap_in_bounds
                  envStack_in_bounds := hwf.envStack_in_bounds
                  live_exact := hwf.live_exact
                  conservation := hwf.conservation }
        | none =>
          dsimp only
          cases hve : st.envHeap agg with
          | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
          | some loc =>
            dsimp only
            cases hhl : st.heap loc with
            | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
            | some cell =>
              dsimp only
              by_cases hal : cell.alive = true
              · simp only [hal, ↓reduceIte]
                cases listSet? cell.elems idx val with
                | none => dsimp only; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
                | some elems' =>
                  dsimp only
                  have hloc_lt := hwf.envHeap_in_bounds agg loc hve
                  refine
                    { fresh_heap_above := fun l hl => by
                        dsimp only at *
                        rw [updMap_ne _ _ _ _ (by omega)]
                        exact hwf.fresh_heap_above l hl
                      fresh_stack_above := hwf.fresh_stack_above
                      envHeap_in_bounds := hwf.envHeap_in_bounds
                      envStack_in_bounds := hwf.envStack_in_bounds
                      live_exact := by
                        simp only [countLiveBelow]
                        rw [countLiveWhere_upd_same_alive st.heap (fun _ => true) loc cell _ hhl (by simp [hal])]
                        exact hwf.live_exact
                      conservation := hwf.conservation }
              · simp only [hal]; exact ⟨hwf.fresh_heap_above, hwf.fresh_stack_above, hwf.envHeap_in_bounds, hwf.envStack_in_bounds, hwf.live_exact, hwf.conservation⟩
    | nop => dsimp only; exact hwf

theorem evalOpt_preserves_wf (st : OptState) (s : BpStmt) (hwf : OptWf st) :
    OptWf (evalOpt st s) := by
  induction s generalizing st with
  | skip => simp only [evalOpt]; exact hwf
  | instr i => simp only [evalOpt]; exact stepOpt_preserves_wf st i hwf
  | seq s1 s2 ih1 ih2 => simp only [evalOpt]; exact ih2 (evalOpt st s1) (ih1 st hwf)
  | ite cond t e iht ihe =>
    simp only [evalOpt]
    split
    · exact iht st hwf
    · exact ihe st hwf
  | loop n body ih =>
    simp only [evalOpt]
    induction n generalizing st with
    | zero => exact hwf
    | succ k ihk => exact ihk (evalOpt st body) (ih st hwf)

/-! ## Section 4: Beyond-Perceus Promotion Pass & Lockstep Bisimulation -/

/-- Promotion plan specifying which variables are Tier-2 stack-local (`isStack`)
    and which single optional variable is the Tier-3 `sret` return slot (`sretVar`). -/
structure PromoPlan where
  isStack : Var → Bool
  sretVar : Option Var

/-- Predicate: `v` is the designated Tier-3 `sret` variable. -/
def PromoPlan.isSret (plan : PromoPlan) (v : Var) : Bool :=
  plan.sretVar == some v

/-- Predicate: `v` is promoted (either Tier-2 stack-local or Tier-3 `sret`). -/
def PromoPlan.isPromoted (plan : PromoPlan) (v : Var) : Bool :=
  plan.isStack v || plan.isSret v

/-- Plan well-formedness: `sretVar` is disjoint from Tier-2 stack-local variables. -/
def PromoPlan.disjoint (plan : PromoPlan) : Prop :=
  ∀ v, plan.isSret v = true → plan.isStack v = false

/-- Syntax-directed Beyond-Perceus promotion & RC-elision pass on a single instruction. -/
def promoteInstr (plan : PromoPlan) : BpInstr → BpInstr
  | .allocHeap dst kind init =>
    if plan.isSret dst then
      .initSret dst kind.arity init
    else if plan.isStack dst then
      .allocStack dst kind init
    else
      .allocHeap dst kind init
  | .rcInc v =>
    if plan.isPromoted v then .elidedRcInc v else .rcInc v
  | .rcDec v =>
    if plan.isPromoted v then .elidedRcDec v else .rcDec v
  | ins => ins

/-- Syntax-directed Beyond-Perceus promotion & RC-elision pass on a statement. -/
def promoteStmt (plan : PromoPlan) : BpStmt → BpStmt
  | .skip => .skip
  | .instr i => .instr (promoteInstr plan i)
  | .seq s1 s2 => .seq (promoteStmt plan s1) (promoteStmt plan s2)
  | .ite cond t e => .ite cond (promoteStmt plan t) (promoteStmt plan e)
  | .loop n body => .loop n (promoteStmt plan body)

/-- Reference-IR source predicate: pre-promotion IR contains only Perceus instructions. -/
def isRefInstr : BpInstr → Prop
  | .allocHeap _ _ _ => True
  | .rcInc _ => True
  | .rcDec _ => True
  | .loadElem _ _ _ => True
  | .storeElem _ _ _ => True
  | .nop => True
  | _ => False

def isRefStmt : BpStmt → Prop
  | .skip => True
  | .instr i => isRefInstr i
  | .seq s1 s2 => isRefStmt s1 ∧ isRefStmt s2
  | .ite _ t e => isRefStmt t ∧ isRefStmt e
  | .loop _ b => isRefStmt b

/-- Static check: no promoted variable ever flows to a live `rcInc` or `rcDec` after promotion
    (`verify_no_header_free_to_rc`). -/
def noHeaderFreeToRc (plan : PromoPlan) : BpStmt → Prop
  | .skip => True
  | .instr (.rcInc v) => plan.isPromoted v = false
  | .instr (.rcDec v) => plan.isPromoted v = false
  | .instr _ => True
  | .seq s1 s2 => noHeaderFreeToRc plan s1 ∧ noHeaderFreeToRc plan s2
  | .ite _ t e => noHeaderFreeToRc plan t ∧ noHeaderFreeToRc plan e
  | .loop _ b => noHeaderFreeToRc plan b

/-- Theorem: `promoteStmt` always satisfies `noHeaderFreeToRc` (header-free pointers never reach RC). -/
theorem promoteStmt_noHeaderFreeToRc (plan : PromoPlan) (s : BpStmt) :
    noHeaderFreeToRc plan (promoteStmt plan s) := by
  induction s with
  | skip => trivial
  | instr i =>
    cases i with
    | allocHeap dst kind init =>
      simp only [promoteStmt, promoteInstr]
      split
      · trivial
      · split <;> trivial
    | rcInc v =>
      simp only [promoteStmt, promoteInstr]
      cases hp : plan.isPromoted v <;> simp [noHeaderFreeToRc, hp]
    | rcDec v =>
      simp only [promoteStmt, promoteInstr]
      cases hp : plan.isPromoted v <;> simp [noHeaderFreeToRc, hp]
    | _ => trivial
  | seq s1 s2 ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite _ _ _ iht ihe => exact ⟨iht, ihe⟩
  | loop _ _ ih => exact ih

/-- Concrete lockstep bisimulation invariant between Reference Perceus (`rs`) and
    Beyond-Perceus Promoted (`os`) states, parameterized by ghost promotion-location
    tag `promLoc` and non-promoted heap correspondence `locMap`. -/
structure SimRel (plan : PromoPlan) (promLoc : Nat → Bool) (locMap : Nat → Option Nat)
    (rs : RefState) (os : OptState) : Prop where
  ref_wf : RefWf rs
  opt_wf : OptWf os
  plan_disj : plan.disjoint
  fault_eq : rs.fault = os.fault
  scalars_eq : ∀ v, rs.scalars v = os.scalars v
  -- Exact live-object decomposition:
  -- Reference live heap objects = Promoted live heap objects + Non-promoted live heap objects (= os.liveObjects)
  live_decomp : rs.liveObjects = os.liveObjects + countLiveWhere rs.heap promLoc rs.nextLoc
  prom_above_false : ∀ l, l ≥ rs.nextLoc → promLoc l = false
  -- Non-promoted heap correspondence
  locMap_bounds : ∀ rl ol, locMap rl = some ol → rl < rs.nextLoc ∧ ol < os.nextHeapLoc
  locMap_nonprom : ∀ rl ol, locMap rl = some ol → promLoc rl = false
  locMap_inj : ∀ rl1 rl2 ol, locMap rl1 = some ol → locMap rl2 = some ol → rl1 = rl2
  heap_corr : ∀ rl ol, locMap rl = some ol → rs.heap rl = os.heap ol
  -- Environment separation & value correspondence
  env_nonprom_none : ∀ v, plan.isPromoted v = false →
    (rs.env v = none ↔ os.envHeap v = none)
  env_nonprom_some : ∀ v rl, plan.isPromoted v = false → rs.env v = some rl →
    promLoc rl = false ∧ ∃ ol, locMap rl = some ol ∧ os.envHeap v = some ol
  env_nonprom_no_stack : ∀ v, plan.isPromoted v = false → os.envStack v = none
  env_sret_opt : ∀ v, os.envSret = some v → plan.isSret v = true
  -- Tier-2 promoted stack-local variables
  env_stack_prom : ∀ v rl, plan.isStack v = true → rs.env v = some rl →
    promLoc rl = true ∧
    (∀ ro, rs.heap rl = some ro → ro.alive = true →
      ∃ sl sc, os.envStack v = some sl ∧ os.stack sl = some sc ∧
        sc.kind = ro.kind ∧ sc.elems = ro.elems)
  -- Linear non-aliasing for promoted variables (distinct live promoted vars own distinct locs)
  prom_env_disj : ∀ v1 v2 rl, plan.isPromoted v1 = true → plan.isPromoted v2 = true →
    rs.env v1 = some rl → rs.env v2 = some rl → v1 = v2
  stack_env_inj : ∀ v1 v2 sl, os.envStack v1 = some sl → os.envStack v2 = some sl → v1 = v2
  -- Tier-3 promoted `sret` variable
  env_sret_prom : ∀ v rl, plan.isSret v = true → rs.env v = some rl →
    promLoc rl = true ∧ os.envSret = some v ∧
    (∀ ro, rs.heap rl = some ro → ro.alive = true →
      ∃ slot, os.sretSlot = some slot ∧ slot.initialized = true ∧ slot.elems = ro.elems)

/-- Existential wrapper hiding ghost maps `(promLoc, locMap)`. -/
def SimRelEx (plan : PromoPlan) (rs : RefState) (os : OptState) : Prop :=
  ∃ promLoc locMap, SimRel plan promLoc locMap rs os

/-- Initial empty states satisfy `SimRelEx` for any disjoint promotion plan. -/
theorem SimRelEx.empty (plan : PromoPlan) (hdisj : plan.disjoint) :
    SimRelEx plan RefState.empty OptState.empty := by
  refine ⟨fun _ => false, fun _ => none, ?_⟩
  refine
    { ref_wf := RefWf.empty
      opt_wf := OptWf.empty
      plan_disj := hdisj
      fault_eq := rfl
      scalars_eq := fun _ => rfl
      live_decomp := rfl
      prom_above_false := fun _ _ => rfl
      locMap_bounds := fun _ _ h => by contradiction
      locMap_nonprom := fun _ _ h => by contradiction
      locMap_inj := fun _ _ _ h _ => by contradiction
      heap_corr := fun _ _ h => by contradiction
      env_nonprom_none := fun _ _ => Iff.rfl
      env_nonprom_some := fun _ _ _ h => by simp [RefState.empty] at h
      env_nonprom_no_stack := fun _ _ => rfl
      env_sret_opt := fun _ h => by simp [OptState.empty] at h
      env_stack_prom := fun _ _ _ h => by simp [RefState.empty] at h
      prom_env_disj := fun _ _ _ _ _ h => by simp [RefState.empty] at h
      stack_env_inj := fun _ _ _ h => by simp [OptState.empty] at h
      env_sret_prom := fun _ _ _ h => by simp [RefState.empty] at h }

/-! ### Helper Lemmas for Lockstep Instruction Simulation -/

private theorem not_isSret_of_isStack {plan : PromoPlan} (hdisj : plan.disjoint) {v : Var}
    (hs : plan.isStack v = true) : plan.isSret v = false := by
  cases hsr : plan.isSret v with
  | false => rfl
  | true => exact absurd hs (by rw [hdisj v hsr]; decide)

private theorem isPromoted_of_isStack {plan : PromoPlan} {v : Var}
    (hs : plan.isStack v = true) : plan.isPromoted v = true := by
  simp [PromoPlan.isPromoted, hs]

private theorem isPromoted_of_isSret {plan : PromoPlan} {v : Var}
    (hs : plan.isSret v = true) : plan.isPromoted v = true := by
  simp [PromoPlan.isPromoted, hs]

private theorem isStack_false_of_nonprom {plan : PromoPlan} {v : Var}
    (h : plan.isPromoted v = false) : plan.isStack v = false := by
  simp [PromoPlan.isPromoted] at h
  exact h.1

private theorem isSret_false_of_nonprom {plan : PromoPlan} {v : Var}
    (h : plan.isPromoted v = false) : plan.isSret v = false := by
  simp [PromoPlan.isPromoted] at h
  exact h.2

private theorem sret_unique {plan : PromoPlan} {v1 v2 : Var}
    (h1 : plan.isSret v1 = true) (h2 : plan.isSret v2 = true) : v1 = v2 := by
  simp [PromoPlan.isSret] at h1 h2
  rw [h1] at h2
  injection h2

/-- Single-instruction lockstep bisimulation:
    For any reference Perceus instruction `i`, if `rs` and `os` are related by `SimRelEx plan`,
    and the reference step does not fault, then `stepRef rs i` and `stepOpt os (promoteInstr plan i)`
    remain related by `SimRelEx plan`! -/
theorem step_sim_preserves (plan : PromoPlan) (rs : RefState) (os : OptState) (i : BpInstr)
    (href : isRefInstr i)
    (hsim : SimRelEx plan rs os)
    (hnofault : (stepRef rs i).fault = false) :
    SimRelEx plan (stepRef rs i) (stepOpt os (promoteInstr plan i)) := by
  rcases hsim with ⟨promLoc, locMap, hS⟩
  have hrf : rs.fault = false := by
    by_cases hf : rs.fault = true
    · simp [stepRef, hf] at hnofault
    · cases hrf' : rs.fault <;> simp_all
  have hof : os.fault = false := by rw [← hS.fault_eq, hrf]
  have hwfR' := stepRef_preserves_wf rs i hS.ref_wf
  have hwfO' := stepOpt_preserves_wf os (promoteInstr plan i) hS.opt_wf
  cases i with
  | allocHeap dst kind init =>
    simp only [promoteInstr] at hwfO' ⊢
    by_cases hsret : plan.isSret dst = true
    · -- Case 1a: Tier-3 `sret` promotion (`allocHeap` -> `initSret`)
      simp only [hsret, ↓reduceIte] at hwfO' ⊢
      let promLoc' : Nat → Bool := fun l => if l = rs.nextLoc then true else promLoc l
      have hprom_eq_below : ∀ l, l < rs.nextLoc → promLoc' l = promLoc l := fun l hl => by
        simp [promLoc', Nat.ne_of_lt hl]
      refine ⟨promLoc', locMap, ?_⟩
      simp only [stepRef, stepOpt, hrf, hof, Bool.false_eq_true, ↓reduceIte] at hwfR' hwfO' ⊢
      refine
        { ref_wf := hwfR'
          opt_wf := hwfO'
          plan_disj := hS.plan_disj
          fault_eq := rfl
          scalars_eq := hS.scalars_eq
          live_decomp := by
            dsimp only at *
            rw [countLiveWhere_alloc_top rs.heap promLoc' rs.nextLoc _ rfl]
            have hce := countLiveWhere_ext rs.heap rs.heap promLoc' promLoc rs.nextLoc
              (fun l hl => ⟨rfl, hprom_eq_below l hl⟩)
            rw [hce]
            simp only [promLoc', ↓reduceIte]
            have := hS.live_decomp
            omega
          prom_above_false := fun l hl => by
            dsimp only at *
            have hne : l ≠ rs.nextLoc := by omega
            simp only [promLoc', hne, ↓reduceIte]
            exact hS.prom_above_false l (by omega)
          locMap_bounds := fun rl ol h =>
            ⟨Nat.lt_succ_of_lt (hS.locMap_bounds rl ol h).1, (hS.locMap_bounds rl ol h).2⟩
          locMap_nonprom := fun rl ol h => by
            rw [hprom_eq_below rl (hS.locMap_bounds rl ol h).1]
            exact hS.locMap_nonprom rl ol h
          locMap_inj := hS.locMap_inj
          heap_corr := fun rl ol h => by
            dsimp only at *
            have hlt := (hS.locMap_bounds rl ol h).1
            rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)]
            exact hS.heap_corr rl ol h
          env_nonprom_none := fun v hv => by
            dsimp only at *
            have hvd : v ≠ dst := fun heq => by
              subst heq; exact absurd (isPromoted_of_isSret hsret) (by rw [hv]; decide)
            rw [updMap_ne _ _ _ _ hvd]
            exact hS.env_nonprom_none v hv
          env_nonprom_some := fun v rl hv hve => by
            dsimp only at *
            have hvd : v ≠ dst := fun heq => by
              subst heq; exact absurd (isPromoted_of_isSret hsret) (by rw [hv]; decide)
            rw [updMap_ne _ _ _ _ hvd] at hve
            rcases hS.env_nonprom_some v rl hv hve with ⟨hnp, ol, hm, hoe⟩
            have hlt := (hS.locMap_bounds rl ol hm).1
            exact ⟨by rw [hprom_eq_below rl hlt]; exact hnp, ol, hm, hoe⟩
          env_nonprom_no_stack := hS.env_nonprom_no_stack
          env_sret_opt := fun v hv => by
            injection hv with hvd; subst hvd; exact hsret
          env_stack_prom := fun v rl hvs hve => by
            dsimp only at *
            have hvd : v ≠ dst := fun heq => by
              subst heq; exact absurd hvs (by rw [hS.plan_disj v hsret]; decide)
            rw [updMap_ne _ _ _ _ hvd] at hve
            rcases hS.env_stack_prom v rl hvs hve with ⟨hp, hval⟩
            have hlt := hS.ref_wf.env_in_bounds v rl hve
            refine ⟨by rw [hprom_eq_below rl hlt]; exact hp, fun ro hget hal => ?_⟩
            rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)] at hget
            exact hval ro hget hal
          prom_env_disj := fun v1 v2 rl hp1 hp2 he1 he2 => by
            dsimp only at *
            by_cases h1 : v1 = dst <;> by_cases h2 : v2 = dst
            · rw [h1, h2]
            · subst h1
              rw [updMap_eq] at he1; injection he1 with hrl; subst hrl
              rw [updMap_ne _ _ _ _ h2] at he2
              exact absurd (hS.ref_wf.env_in_bounds v2 rs.nextLoc he2) (Nat.lt_irrefl _)
            · subst h2
              rw [updMap_eq] at he2; injection he2 with hrl; subst hrl
              rw [updMap_ne _ _ _ _ h1] at he1
              exact absurd (hS.ref_wf.env_in_bounds v1 rs.nextLoc he1) (Nat.lt_irrefl _)
            · rw [updMap_ne _ _ _ _ h1] at he1
              rw [updMap_ne _ _ _ _ h2] at he2
              exact hS.prom_env_disj v1 v2 rl hp1 hp2 he1 he2
          stack_env_inj := hS.stack_env_inj
          env_sret_prom := fun v rl hvs hve => by
            dsimp only at *
            have hvd : v = dst := sret_unique hvs hsret
            subst hvd
            rw [updMap_eq] at hve; injection hve with hrl; subst hrl
            refine ⟨by simp [promLoc'], rfl, fun ro hget _ => ?_⟩
            rw [updMap_eq] at hget; injection hget with hro; subst hro
            exact ⟨_, rfl, rfl, rfl⟩ }
    · by_cases hstk : plan.isStack dst = true
      · -- Case 1b: Tier-2 stack-local promotion (`allocHeap` -> `allocStack`)
        simp only [hsret, hstk, Bool.false_eq_true, ↓reduceIte] at hwfO' ⊢
        let promLoc' : Nat → Bool := fun l => if l = rs.nextLoc then true else promLoc l
        have hprom_eq_below : ∀ l, l < rs.nextLoc → promLoc' l = promLoc l := fun l hl => by
          simp [promLoc', Nat.ne_of_lt hl]
        refine ⟨promLoc', locMap, ?_⟩
        simp only [stepRef, stepOpt, hrf, hof, Bool.false_eq_true, ↓reduceIte] at hwfR' hwfO' ⊢
        refine
          { ref_wf := hwfR'
            opt_wf := hwfO'
            plan_disj := hS.plan_disj
            fault_eq := rfl
            scalars_eq := hS.scalars_eq
            live_decomp := by
              dsimp only at *
              rw [countLiveWhere_alloc_top rs.heap promLoc' rs.nextLoc _ rfl]
              have hce := countLiveWhere_ext rs.heap rs.heap promLoc' promLoc rs.nextLoc
                (fun l hl => ⟨rfl, hprom_eq_below l hl⟩)
              rw [hce]
              simp only [promLoc', ↓reduceIte]
              have := hS.live_decomp
              omega
            prom_above_false := fun l hl => by
              dsimp only at *
              have hne : l ≠ rs.nextLoc := by omega
              simp only [promLoc', hne, ↓reduceIte]
              exact hS.prom_above_false l (by omega)
            locMap_bounds := fun rl ol h =>
              ⟨Nat.lt_succ_of_lt (hS.locMap_bounds rl ol h).1, (hS.locMap_bounds rl ol h).2⟩
            locMap_nonprom := fun rl ol h => by
              rw [hprom_eq_below rl (hS.locMap_bounds rl ol h).1]
              exact hS.locMap_nonprom rl ol h
            locMap_inj := hS.locMap_inj
            heap_corr := fun rl ol h => by
              dsimp only at *
              have hlt := (hS.locMap_bounds rl ol h).1
              rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)]
              exact hS.heap_corr rl ol h
            env_nonprom_none := fun v hv => by
              dsimp only at *
              have hvd : v ≠ dst := fun heq => by
                subst heq; exact absurd (isPromoted_of_isStack hstk) (by rw [hv]; decide)
              rw [updMap_ne _ _ _ _ hvd]
              exact hS.env_nonprom_none v hv
            env_nonprom_some := fun v rl hv hve => by
              dsimp only at *
              have hvd : v ≠ dst := fun heq => by
                subst heq; exact absurd (isPromoted_of_isStack hstk) (by rw [hv]; decide)
              rw [updMap_ne _ _ _ _ hvd] at hve
              rcases hS.env_nonprom_some v rl hv hve with ⟨hnp, ol, hm, hoe⟩
              have hlt := (hS.locMap_bounds rl ol hm).1
              exact ⟨by rw [hprom_eq_below rl hlt]; exact hnp, ol, hm, hoe⟩
            env_nonprom_no_stack := fun v hv => by
              dsimp only at *
              have hvd : v ≠ dst := fun heq => by
                subst heq; exact absurd (isPromoted_of_isStack hstk) (by rw [hv]; decide)
              rw [updMap_ne _ _ _ _ hvd]
              exact hS.env_nonprom_no_stack v hv
            env_sret_opt := hS.env_sret_opt
            env_stack_prom := fun v rl hvs hve => by
              dsimp only at *
              by_cases hvd : v = dst
              · subst hvd
                rw [updMap_eq] at hve; injection hve with hrl; subst hrl
                refine ⟨by simp [promLoc'], fun ro hget _ => ?_⟩
                rw [updMap_eq] at hget; injection hget with hro; subst hro
                exact ⟨os.nextStackLoc, _, updMap_eq _ _ _, updMap_eq _ _ _, rfl, rfl⟩
              · rw [updMap_ne _ _ _ _ hvd] at hve
                rcases hS.env_stack_prom v rl hvs hve with ⟨hp, hval⟩
                have hlt := hS.ref_wf.env_in_bounds v rl hve
                refine ⟨by rw [hprom_eq_below rl hlt]; exact hp, fun ro hget hal => ?_⟩
                rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)] at hget
                rcases hval ro hget hal with ⟨sl, sc, hsl, hsc, hk, he⟩
                have hsl_lt := hS.opt_wf.envStack_in_bounds v sl hsl
                exact ⟨sl, sc, by rw [updMap_ne _ _ _ _ hvd]; exact hsl,
                  by rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hsl_lt)]; exact hsc, hk, he⟩
            prom_env_disj := fun v1 v2 rl hp1 hp2 he1 he2 => by
              dsimp only at *
              by_cases h1 : v1 = dst <;> by_cases h2 : v2 = dst
              · rw [h1, h2]
              · subst h1
                rw [updMap_eq] at he1; injection he1 with hrl; subst hrl
                rw [updMap_ne _ _ _ _ h2] at he2
                exact absurd (hS.ref_wf.env_in_bounds v2 rs.nextLoc he2) (Nat.lt_irrefl _)
              · subst h2
                rw [updMap_eq] at he2; injection he2 with hrl; subst hrl
                rw [updMap_ne _ _ _ _ h1] at he1
                exact absurd (hS.ref_wf.env_in_bounds v1 rs.nextLoc he1) (Nat.lt_irrefl _)
              · rw [updMap_ne _ _ _ _ h1] at he1
                rw [updMap_ne _ _ _ _ h2] at he2
                exact hS.prom_env_disj v1 v2 rl hp1 hp2 he1 he2
            stack_env_inj := fun v1 v2 sl h1 h2 => by
              dsimp only at *
              by_cases hv1 : v1 = dst <;> by_cases hv2 : v2 = dst
              · rw [hv1, hv2]
              · subst hv1
                rw [updMap_eq] at h1; injection h1 with hsl; subst hsl
                rw [updMap_ne _ _ _ _ hv2] at h2
                exact absurd (hS.opt_wf.envStack_in_bounds v2 os.nextStackLoc h2) (Nat.lt_irrefl _)
              · subst hv2
                rw [updMap_eq] at h2; injection h2 with hsl; subst hsl
                rw [updMap_ne _ _ _ _ hv1] at h1
                exact absurd (hS.opt_wf.envStack_in_bounds v1 os.nextStackLoc h1) (Nat.lt_irrefl _)
              · rw [updMap_ne _ _ _ _ hv1] at h1
                rw [updMap_ne _ _ _ _ hv2] at h2
                exact hS.stack_env_inj v1 v2 sl h1 h2
            env_sret_prom := fun v rl hvs hve => by
              dsimp only at *
              have hvd : v ≠ dst := fun heq => by
                subst heq; exact absurd hvs (by rw [not_isSret_of_isStack hS.plan_disj hstk]; decide)
              rw [updMap_ne _ _ _ _ hvd] at hve
              rcases hS.env_sret_prom v rl hvs hve with ⟨hp, hos, hval⟩
              have hlt := hS.ref_wf.env_in_bounds v rl hve
              refine ⟨by rw [hprom_eq_below rl hlt]; exact hp, hos, fun ro hget hal => ?_⟩
              rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)] at hget
              exact hval ro hget hal }
      · -- Case 1c: Non-promoted heap allocation (`allocHeap` -> `allocHeap`)
        simp only [hsret, hstk, Bool.false_eq_true, ↓reduceIte] at hwfO' ⊢
        have hdst_nonprom : plan.isPromoted dst = false := by
          simp [PromoPlan.isPromoted, hstk, hsret]
        refine ⟨promLoc, updMap locMap rs.nextLoc (some os.nextHeapLoc), ?_⟩
        simp only [stepRef, stepOpt, hrf, hof, Bool.false_eq_true, ↓reduceIte] at hwfR' hwfO' ⊢
        refine
          { ref_wf := hwfR'
            opt_wf := hwfO'
            plan_disj := hS.plan_disj
            fault_eq := rfl
            scalars_eq := hS.scalars_eq
            live_decomp := by
              dsimp only at *
              rw [countLiveWhere_alloc_top rs.heap promLoc rs.nextLoc _ rfl]
              have hpf := hS.prom_above_false rs.nextLoc (Nat.le_refl _)
              simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have := hS.live_decomp
              omega
            prom_above_false := fun l hl => by dsimp only at *; exact hS.prom_above_false l (by omega)
            locMap_bounds := fun rl ol h => by
              dsimp only at *
              by_cases hrl : rl = rs.nextLoc
              · subst hrl; rw [updMap_eq] at h; injection h with hol; omega
              · rw [updMap_ne _ _ _ _ hrl] at h
                have hb := hS.locMap_bounds rl ol h
                exact ⟨Nat.lt_succ_of_lt hb.1, Nat.lt_succ_of_lt hb.2⟩
            locMap_nonprom := fun rl ol h => by
              by_cases hrl : rl = rs.nextLoc
              · subst hrl; exact hS.prom_above_false rs.nextLoc (Nat.le_refl _)
              · rw [updMap_ne _ _ _ _ hrl] at h
                exact hS.locMap_nonprom rl ol h
            locMap_inj := fun rl1 rl2 ol h1 h2 => by
              by_cases hr1 : rl1 = rs.nextLoc <;> by_cases hr2 : rl2 = rs.nextLoc
              · rw [hr1, hr2]
              · subst hr1
                rw [updMap_eq] at h1; injection h1 with hol; subst hol
                rw [updMap_ne _ _ _ _ hr2] at h2
                exact absurd (hS.locMap_bounds rl2 os.nextHeapLoc h2).2 (Nat.lt_irrefl _)
              · subst hr2
                rw [updMap_eq] at h2; injection h2 with hol; subst hol
                rw [updMap_ne _ _ _ _ hr1] at h1
                exact absurd (hS.locMap_bounds rl1 os.nextHeapLoc h1).2 (Nat.lt_irrefl _)
              · rw [updMap_ne _ _ _ _ hr1] at h1
                rw [updMap_ne _ _ _ _ hr2] at h2
                exact hS.locMap_inj rl1 rl2 ol h1 h2
            heap_corr := fun rl ol h => by
              dsimp only at *
              by_cases hrl : rl = rs.nextLoc
              · subst hrl
                rw [updMap_eq] at h; injection h with hol; subst hol
                rw [updMap_eq, updMap_eq]
              · rw [updMap_ne _ _ _ _ hrl] at h
                have hb := hS.locMap_bounds rl ol h
                rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hb.1), updMap_ne _ _ _ _ (Nat.ne_of_lt hb.2)]
                exact hS.heap_corr rl ol h
            env_nonprom_none := fun v hv => by
              dsimp only at *
              by_cases hvd : v = dst
              · subst hvd; simp [updMap_eq]
              · rw [updMap_ne _ _ _ _ hvd, updMap_ne _ _ _ _ hvd]
                exact hS.env_nonprom_none v hv
            env_nonprom_some := fun v rl hv hve => by
              dsimp only at *
              by_cases hvd : v = dst
              · subst hvd
                rw [updMap_eq] at hve; injection hve with hrl; subst hrl
                exact ⟨hS.prom_above_false rs.nextLoc (Nat.le_refl _),
                  os.nextHeapLoc, updMap_eq _ _ _, updMap_eq _ _ _⟩
              · rw [updMap_ne _ _ _ _ hvd] at hve
                rcases hS.env_nonprom_some v rl hv hve with ⟨hnp, ol, hm, hoe⟩
                have hlt := (hS.locMap_bounds rl ol hm).1
                exact ⟨hnp, ol, by rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)]; exact hm,
                  by rw [updMap_ne _ _ _ _ hvd]; exact hoe⟩
            env_nonprom_no_stack := hS.env_nonprom_no_stack
            env_sret_opt := hS.env_sret_opt
            env_stack_prom := fun v rl hvs hve => by
              dsimp only at *
              have hvd : v ≠ dst := fun heq => by
                subst heq; exact absurd hvs hstk
              rw [updMap_ne _ _ _ _ hvd] at hve
              rcases hS.env_stack_prom v rl hvs hve with ⟨hp, hval⟩
              have hlt := hS.ref_wf.env_in_bounds v rl hve
              refine ⟨hp, fun ro hget hal => ?_⟩
              rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)] at hget
              exact hval ro hget hal
            prom_env_disj := fun v1 v2 rl hp1 hp2 he1 he2 => by
              dsimp only at *
              have h1 : v1 ≠ dst := fun heq => by
                subst heq; exact absurd hp1 (by rw [hdst_nonprom]; decide)
              have h2 : v2 ≠ dst := fun heq => by
                subst heq; exact absurd hp2 (by rw [hdst_nonprom]; decide)
              rw [updMap_ne _ _ _ _ h1] at he1
              rw [updMap_ne _ _ _ _ h2] at he2
              exact hS.prom_env_disj v1 v2 rl hp1 hp2 he1 he2
            stack_env_inj := hS.stack_env_inj
            env_sret_prom := fun v rl hvs hve => by
              dsimp only at *
              have hvd : v ≠ dst := fun heq => by
                subst heq; exact absurd hvs hsret
              rw [updMap_ne _ _ _ _ hvd] at hve
              rcases hS.env_sret_prom v rl hvs hve with ⟨hp, hos, hval⟩
              have hlt := hS.ref_wf.env_in_bounds v rl hve
              refine ⟨hp, hos, fun ro hget hal => ?_⟩
              rw [updMap_ne _ _ _ _ (Nat.ne_of_lt hlt)] at hget
              exact hval ro hget hal }
  | rcInc v =>
    simp only [promoteInstr] at hwfO' ⊢
    simp only [stepRef, hrf, Bool.false_eq_true, ↓reduceIte] at hnofault hwfR' ⊢
    cases hve : rs.env v with
    | none => rw [hve] at hnofault; contradiction
    | some rl =>
      simp only [hve] at hnofault hwfR' ⊢
      cases hhl : rs.heap rl with
      | none => simp only [hhl] at hnofault; contradiction
      | some cell =>
        simp only [hhl] at hnofault hwfR' ⊢
        by_cases hal : cell.alive = true
        · simp only [hal, ↓reduceIte] at hnofault hwfR' ⊢
          by_cases hprom : plan.isPromoted v = true
          · -- Case 2a: Promoted `rcInc` -> `elidedRcInc`
            simp only [hprom, ↓reduceIte, stepOpt, hof, Bool.false_eq_true] at hwfO' ⊢
            refine ⟨promLoc, locMap, ?_⟩
            have hrl_prom : promLoc rl = true := by
              simp only [PromoPlan.isPromoted, Bool.or_eq_true] at hprom
              rcases hprom with hstk | hsr
              · exact (hS.env_stack_prom v rl hstk hve).1
              · exact (hS.env_sret_prom v rl hsr hve).1
            refine
              { ref_wf := hwfR'
                opt_wf := hwfO'
                plan_disj := hS.plan_disj
                fault_eq := rfl
                scalars_eq := hS.scalars_eq
                live_decomp := by
                  dsimp only at *
                  rw [countLiveWhere_upd_same_alive rs.heap promLoc rl cell _ hhl (by simp [hal])]
                  exact hS.live_decomp
                prom_above_false := hS.prom_above_false
                locMap_bounds := hS.locMap_bounds
                locMap_nonprom := hS.locMap_nonprom
                locMap_inj := hS.locMap_inj
                heap_corr := fun rl' ol hm => by
                  dsimp only at *
                  have hne : rl' ≠ rl := fun heq => by
                    subst heq; exact absurd hrl_prom (by rw [hS.locMap_nonprom rl' ol hm]; decide)
                  rw [updMap_ne _ _ _ _ hne]
                  exact hS.heap_corr rl' ol hm
                env_nonprom_none := hS.env_nonprom_none
                env_nonprom_some := hS.env_nonprom_some
                env_nonprom_no_stack := hS.env_nonprom_no_stack
                env_sret_opt := hS.env_sret_opt
                env_stack_prom := fun u ul hus hue => by
                  dsimp only at *
                  rcases hS.env_stack_prom u ul hus hue with ⟨hp, hval⟩
                  refine ⟨hp, fun ro hget hal' => ?_⟩
                  by_cases hul : ul = rl
                  · subst hul
                    rw [updMap_eq] at hget; injection hget with hro; subst hro
                    exact hval cell hhl hal
                  · rw [updMap_ne _ _ _ _ hul] at hget
                    exact hval ro hget hal'
                prom_env_disj := hS.prom_env_disj
                stack_env_inj := hS.stack_env_inj
                env_sret_prom := fun u ul hus hue => by
                  dsimp only at *
                  rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hval⟩
                  refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                  by_cases hul : ul = rl
                  · subst hul
                    rw [updMap_eq] at hget; injection hget with hro; subst hro
                    exact hval cell hhl hal
                  · rw [updMap_ne _ _ _ _ hul] at hget
                    exact hval ro hget hal' }
          · -- Case 2b: Non-promoted `rcInc` -> `rcInc`
            have hnp : plan.isPromoted v = false := by
              cases hp : plan.isPromoted v <;> simp_all
            simp only [hnp, Bool.false_eq_true, ↓reduceIte, stepOpt, hof] at hwfO' ⊢
            rcases hS.env_nonprom_some v rl hnp hve with ⟨hrl_np, ol, hmap, hoe⟩
            have hohl : os.heap ol = some cell := by rw [← hS.heap_corr rl ol hmap, hhl]
            simp only [hoe, hohl, hal, ↓reduceIte] at hwfO' ⊢
            refine ⟨promLoc, locMap, ?_⟩
            refine
              { ref_wf := hwfR'
                opt_wf := hwfO'
                plan_disj := hS.plan_disj
                fault_eq := rfl
                scalars_eq := hS.scalars_eq
                live_decomp := by
                  dsimp only at *
                  rw [countLiveWhere_upd_same_alive rs.heap promLoc rl cell _ hhl (by simp [hal])]
                  exact hS.live_decomp
                prom_above_false := hS.prom_above_false
                locMap_bounds := hS.locMap_bounds
                locMap_nonprom := hS.locMap_nonprom
                locMap_inj := hS.locMap_inj
                heap_corr := fun rl' ol' hm => by
                  dsimp only at *
                  by_cases hrl' : rl' = rl
                  · subst hrl'
                    rw [hmap] at hm; injection hm with hol'; subst hol'
                    rw [updMap_eq, updMap_eq]
                  · have hol' : ol' ≠ ol := fun heq => by
                      subst heq; exact hrl' (hS.locMap_inj rl' rl ol' hm hmap)
                    rw [updMap_ne _ _ _ _ hrl', updMap_ne _ _ _ _ hol']
                    exact hS.heap_corr rl' ol' hm
                env_nonprom_none := hS.env_nonprom_none
                env_nonprom_some := hS.env_nonprom_some
                env_nonprom_no_stack := hS.env_nonprom_no_stack
                env_sret_opt := hS.env_sret_opt
                env_stack_prom := fun u ul hus hue => by
                  dsimp only at *
                  rcases hS.env_stack_prom u ul hus hue with ⟨hp, hval⟩
                  have hne : ul ≠ rl := fun heq => by
                    subst heq; exact absurd hp (by rw [hrl_np]; decide)
                  refine ⟨hp, fun ro hget hal' => ?_⟩
                  rw [updMap_ne _ _ _ _ hne] at hget
                  exact hval ro hget hal'
                prom_env_disj := hS.prom_env_disj
                stack_env_inj := hS.stack_env_inj
                env_sret_prom := fun u ul hus hue => by
                  dsimp only at *
                  rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hval⟩
                  have hne : ul ≠ rl := fun heq => by
                    subst heq; exact absurd hp (by rw [hrl_np]; decide)
                  refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                  rw [updMap_ne _ _ _ _ hne] at hget
                  exact hval ro hget hal' }
        · simp only [hal] at hnofault; contradiction
  | rcDec v =>
    simp only [promoteInstr] at hwfO' ⊢
    simp only [stepRef, hrf, Bool.false_eq_true, ↓reduceIte] at hnofault hwfR' ⊢
    cases hve : rs.env v with
    | none => rw [hve] at hnofault; contradiction
    | some rl =>
      simp only [hve] at hnofault hwfR' ⊢
      cases hhl : rs.heap rl with
      | none => simp only [hhl] at hnofault; contradiction
      | some cell =>
        simp only [hhl] at hnofault hwfR' ⊢
        by_cases hok : (cell.alive && decide (cell.rc > 0)) = true
        · simp only [hok, ↓reduceIte] at hnofault hwfR' ⊢
          have hal : cell.alive = true := by
            cases hca : cell.alive <;> simp [hca] at hok; rfl
          have hrl_lt := hS.ref_wf.env_in_bounds v rl hve
          by_cases hprom : plan.isPromoted v = true
          · -- Case 3a: Promoted `rcDec` -> `elidedRcDec`
            simp only [hprom, ↓reduceIte, stepOpt, hof, Bool.false_eq_true] at hwfO' ⊢
            have hrl_prom : promLoc rl = true := by
              simp only [PromoPlan.isPromoted, Bool.or_eq_true] at hprom
              rcases hprom with hstk | hsr
              · exact (hS.env_stack_prom v rl hstk hve).1
              · exact (hS.env_sret_prom v rl hsr hve).1
            by_cases hrc1 : (cell.rc == 1) = true
            · -- Subcase: reference RC reaches 0 and frees promoted object
              simp only [hrc1, ↓reduceIte] at hwfR' ⊢
              have hfree := countLiveWhere_upd_free rs.heap promLoc rl cell
                { cell with rc := 0, alive := false } hhl hal rfl rs.nextLoc hrl_lt
              simp only [hrl_prom, ↓reduceIte] at hfree
              refine ⟨promLoc, locMap, ?_⟩
              refine
                { ref_wf := hwfR'
                  opt_wf := hwfO'
                  plan_disj := hS.plan_disj
                  fault_eq := rfl
                  scalars_eq := hS.scalars_eq
                  live_decomp := by
                    dsimp only at *
                    have hld := hS.live_decomp
                    omega
                  prom_above_false := hS.prom_above_false
                  locMap_bounds := hS.locMap_bounds
                  locMap_nonprom := hS.locMap_nonprom
                  locMap_inj := hS.locMap_inj
                  heap_corr := fun rl' ol hm => by
                    dsimp only at *
                    have hne : rl' ≠ rl := fun heq => by
                      subst heq; exact absurd hrl_prom (by rw [hS.locMap_nonprom rl' ol hm]; decide)
                    rw [updMap_ne _ _ _ _ hne]
                    exact hS.heap_corr rl' ol hm
                  env_nonprom_none := hS.env_nonprom_none
                  env_nonprom_some := hS.env_nonprom_some
                  env_nonprom_no_stack := hS.env_nonprom_no_stack
                  env_sret_opt := hS.env_sret_opt
                  env_stack_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_stack_prom u ul hus hue with ⟨hp, hval⟩
                    refine ⟨hp, fun ro hget hal' => ?_⟩
                    by_cases hul : ul = rl
                    · subst hul
                      rw [updMap_eq] at hget; injection hget with hro; subst hro
                      simp at hal'
                    · rw [updMap_ne _ _ _ _ hul] at hget
                      exact hval ro hget hal'
                  prom_env_disj := hS.prom_env_disj
                  stack_env_inj := hS.stack_env_inj
                  env_sret_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hval⟩
                    refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                    by_cases hul : ul = rl
                    · subst hul
                      rw [updMap_eq] at hget; injection hget with hro; subst hro
                      simp at hal'
                    · rw [updMap_ne _ _ _ _ hul] at hget
                      exact hval ro hget hal' }
            · -- Subcase: reference RC > 1, decrements but stays alive
              have hrc1f : (cell.rc == 1) = false := by cases h : (cell.rc == 1) <;> simp_all
              simp only [hrc1f, Bool.false_eq_true, ↓reduceIte] at hwfR' ⊢
              refine ⟨promLoc, locMap, ?_⟩
              refine
                { ref_wf := hwfR'
                  opt_wf := hwfO'
                  plan_disj := hS.plan_disj
                  fault_eq := rfl
                  scalars_eq := hS.scalars_eq
                  live_decomp := by
                    dsimp only at *
                    rw [countLiveWhere_upd_same_alive rs.heap promLoc rl cell _ hhl (by simp [hal])]
                    exact hS.live_decomp
                  prom_above_false := hS.prom_above_false
                  locMap_bounds := hS.locMap_bounds
                  locMap_nonprom := hS.locMap_nonprom
                  locMap_inj := hS.locMap_inj
                  heap_corr := fun rl' ol hm => by
                    dsimp only at *
                    have hne : rl' ≠ rl := fun heq => by
                      subst heq; exact absurd hrl_prom (by rw [hS.locMap_nonprom rl' ol hm]; decide)
                    rw [updMap_ne _ _ _ _ hne]
                    exact hS.heap_corr rl' ol hm
                  env_nonprom_none := hS.env_nonprom_none
                  env_nonprom_some := hS.env_nonprom_some
                  env_nonprom_no_stack := hS.env_nonprom_no_stack
                  env_sret_opt := hS.env_sret_opt
                  env_stack_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_stack_prom u ul hus hue with ⟨hp, hval⟩
                    refine ⟨hp, fun ro hget hal' => ?_⟩
                    by_cases hul : ul = rl
                    · subst hul
                      rw [updMap_eq] at hget; injection hget with hro; subst hro
                      exact hval cell hhl hal
                    · rw [updMap_ne _ _ _ _ hul] at hget
                      exact hval ro hget hal'
                  prom_env_disj := hS.prom_env_disj
                  stack_env_inj := hS.stack_env_inj
                  env_sret_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hval⟩
                    refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                    by_cases hul : ul = rl
                    · subst hul
                      rw [updMap_eq] at hget; injection hget with hro; subst hro
                      exact hval cell hhl hal
                    · rw [updMap_ne _ _ _ _ hul] at hget
                      exact hval ro hget hal' }
          · -- Case 3b: Non-promoted `rcDec` -> `rcDec`
            have hnp : plan.isPromoted v = false := by
              cases hp : plan.isPromoted v <;> simp_all
            simp only [hnp, Bool.false_eq_true, ↓reduceIte, stepOpt, hof] at hwfO' ⊢
            rcases hS.env_nonprom_some v rl hnp hve with ⟨hrl_np, ol, hmap, hoe⟩
            have hohl : os.heap ol = some cell := by rw [← hS.heap_corr rl ol hmap, hhl]
            simp only [hoe, hohl, hok, ↓reduceIte] at hwfO' ⊢
            by_cases hrc1 : (cell.rc == 1) = true
            · simp only [hrc1, ↓reduceIte] at hwfR' hwfO' ⊢
              have hfree := countLiveWhere_upd_free rs.heap promLoc rl cell
                { cell with rc := 0, alive := false } hhl hal rfl rs.nextLoc hrl_lt
              simp only [hrl_np, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfree
              have hol_lt := (hS.locMap_bounds rl ol hmap).2
              have hofree := countLiveWhere_upd_free os.heap (fun _ => true) ol cell
                { cell with rc := 0, alive := false } hohl hal rfl os.nextHeapLoc hol_lt
              simp only [ite_true] at hofree
              have holive := hS.opt_wf.live_exact
              simp only [countLiveBelow] at holive
              refine ⟨promLoc, locMap, ?_⟩
              refine
                { ref_wf := hwfR'
                  opt_wf := hwfO'
                  plan_disj := hS.plan_disj
                  fault_eq := rfl
                  scalars_eq := hS.scalars_eq
                  live_decomp := by
                    dsimp only at *
                    have hld := hS.live_decomp
                    omega
                  prom_above_false := hS.prom_above_false
                  locMap_bounds := hS.locMap_bounds
                  locMap_nonprom := hS.locMap_nonprom
                  locMap_inj := hS.locMap_inj
                  heap_corr := fun rl' ol' hm => by
                    dsimp only at *
                    by_cases hrl' : rl' = rl
                    · subst hrl'
                      rw [hmap] at hm; injection hm with hol'; subst hol'
                      rw [updMap_eq, updMap_eq]
                    · have hol' : ol' ≠ ol := fun heq => by
                        subst heq; exact hrl' (hS.locMap_inj rl' rl ol' hm hmap)
                      rw [updMap_ne _ _ _ _ hrl', updMap_ne _ _ _ _ hol']
                      exact hS.heap_corr rl' ol' hm
                  env_nonprom_none := hS.env_nonprom_none
                  env_nonprom_some := hS.env_nonprom_some
                  env_nonprom_no_stack := hS.env_nonprom_no_stack
                  env_sret_opt := hS.env_sret_opt
                  env_stack_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_stack_prom u ul hus hue with ⟨hp, hval⟩
                    have hne : ul ≠ rl := fun heq => by
                      subst heq; exact absurd hp (by rw [hrl_np]; decide)
                    refine ⟨hp, fun ro hget hal' => ?_⟩
                    rw [updMap_ne _ _ _ _ hne] at hget
                    exact hval ro hget hal'
                  prom_env_disj := hS.prom_env_disj
                  stack_env_inj := hS.stack_env_inj
                  env_sret_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hval⟩
                    have hne : ul ≠ rl := fun heq => by
                      subst heq; exact absurd hp (by rw [hrl_np]; decide)
                    refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                    rw [updMap_ne _ _ _ _ hne] at hget
                    exact hval ro hget hal' }
            · have hrc1f : (cell.rc == 1) = false := by cases h : (cell.rc == 1) <;> simp_all
              simp only [hrc1f, Bool.false_eq_true, ↓reduceIte] at hwfR' hwfO' ⊢
              refine ⟨promLoc, locMap, ?_⟩
              refine
                { ref_wf := hwfR'
                  opt_wf := hwfO'
                  plan_disj := hS.plan_disj
                  fault_eq := rfl
                  scalars_eq := hS.scalars_eq
                  live_decomp := by
                    rw [countLiveWhere_upd_same_alive rs.heap promLoc rl cell _ hhl (by simp [hal])]
                    exact hS.live_decomp
                  prom_above_false := hS.prom_above_false
                  locMap_bounds := hS.locMap_bounds
                  locMap_nonprom := hS.locMap_nonprom
                  locMap_inj := hS.locMap_inj
                  heap_corr := fun rl' ol' hm => by
                    dsimp only at *
                    by_cases hrl' : rl' = rl
                    · subst hrl'
                      rw [hmap] at hm; injection hm with hol'; subst hol'
                      rw [updMap_eq, updMap_eq]
                    · have hol' : ol' ≠ ol := fun heq => by
                        subst heq; exact hrl' (hS.locMap_inj rl' rl ol' hm hmap)
                      rw [updMap_ne _ _ _ _ hrl', updMap_ne _ _ _ _ hol']
                      exact hS.heap_corr rl' ol' hm
                  env_nonprom_none := hS.env_nonprom_none
                  env_nonprom_some := hS.env_nonprom_some
                  env_nonprom_no_stack := hS.env_nonprom_no_stack
                  env_sret_opt := hS.env_sret_opt
                  env_stack_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_stack_prom u ul hus hue with ⟨hp, hval⟩
                    have hne : ul ≠ rl := fun heq => by
                      subst heq; exact absurd hp (by rw [hrl_np]; decide)
                    refine ⟨hp, fun ro hget hal' => ?_⟩
                    rw [updMap_ne _ _ _ _ hne] at hget
                    exact hval ro hget hal'
                  prom_env_disj := hS.prom_env_disj
                  stack_env_inj := hS.stack_env_inj
                  env_sret_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hval⟩
                    have hne : ul ≠ rl := fun heq => by
                      subst heq; exact absurd hp (by rw [hrl_np]; decide)
                    refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                    rw [updMap_ne _ _ _ _ hne] at hget
                    exact hval ro hget hal' }
        · simp only [hok] at hnofault; contradiction
  | loadElem dst agg idx =>
    simp only [promoteInstr, stepRef, stepOpt, hrf, hof, Bool.false_eq_true, ↓reduceIte] at hnofault hwfR' hwfO' ⊢
    cases hve : rs.env agg with
    | none => rw [hve] at hnofault; contradiction
    | some rl =>
      simp only [hve] at hnofault hwfR' ⊢
      cases hhl : rs.heap rl with
      | none => simp only [hhl] at hnofault; contradiction
      | some cell =>
        simp only [hhl] at hnofault hwfR' ⊢
        by_cases hal : cell.alive = true
        · simp only [hal, ↓reduceIte] at hnofault hwfR' ⊢
          cases hget : listGet? cell.elems idx with
          | none => simp only [hget] at hnofault hwfR' ⊢; contradiction
          | some val =>
            simp only [hget] at hnofault hwfR' ⊢
            by_cases hsr : plan.isSret agg = true
            · rcases hS.env_sret_prom agg rl hsr hve with ⟨_, hos, hval⟩
              rcases hval cell hhl hal with ⟨slot, hsl, hinit, helems⟩
              have hbeq : (os.envSret == some agg) = true := by simp [hos]
              simp only [hbeq, hsl, hinit, helems, hget, ↓reduceIte] at hwfO' ⊢
              refine ⟨promLoc, locMap, ?_⟩
              refine
                { ref_wf := hwfR'

                  opt_wf := hwfO'

                  plan_disj := hS.plan_disj

                  fault_eq := rfl

                  scalars_eq := fun u => by
                    by_cases hud : u = dst
                    · subst hud; simp [updTotal_eq]
                    · simp [updTotal_ne _ _ _ _ hud, hS.scalars_eq u]

                  live_decomp := hS.live_decomp

                  prom_above_false := hS.prom_above_false

                  locMap_bounds := hS.locMap_bounds

                  locMap_nonprom := hS.locMap_nonprom

                  locMap_inj := hS.locMap_inj

                  heap_corr := hS.heap_corr

                  env_nonprom_none := hS.env_nonprom_none

                  env_nonprom_some := hS.env_nonprom_some

                  env_nonprom_no_stack := hS.env_nonprom_no_stack

                  env_sret_opt := hS.env_sret_opt

                  env_stack_prom := hS.env_stack_prom

                  prom_env_disj := hS.prom_env_disj

                  stack_env_inj := hS.stack_env_inj

                  env_sret_prom := fun u ul hus hue => by simpa [hsl] using hS.env_sret_prom u ul hus hue }
            · have hnosret : (os.envSret == some agg) = false := by
                cases he : os.envSret with
                | none => rfl
                | some w =>
                  have hw : plan.isSret w = true := hS.env_sret_opt w he
                  have hne : w ≠ agg := fun heq => by subst heq; exact hsr hw
                  simp [hne]
              by_cases hstk : plan.isStack agg = true
              · rcases hS.env_stack_prom agg rl hstk hve with ⟨_, hval⟩
                rcases hval cell hhl hal with ⟨sl, sc, hsl, hsc, _, helems⟩
                simp only [hnosret, Bool.false_eq_true, ↓reduceIte, hsl, hsc, helems, hget] at hwfO' ⊢
                refine ⟨promLoc, locMap, ?_⟩
                refine
                  { ref_wf := hwfR'

                    opt_wf := hwfO'

                    plan_disj := hS.plan_disj

                    fault_eq := rfl

                    scalars_eq := fun u => by
                      by_cases hud : u = dst
                      · subst hud; simp [updTotal_eq]
                      · simp [updTotal_ne _ _ _ _ hud, hS.scalars_eq u]

                    live_decomp := hS.live_decomp

                    prom_above_false := hS.prom_above_false

                    locMap_bounds := hS.locMap_bounds

                    locMap_nonprom := hS.locMap_nonprom

                    locMap_inj := hS.locMap_inj

                    heap_corr := hS.heap_corr

                    env_nonprom_none := hS.env_nonprom_none

                    env_nonprom_some := hS.env_nonprom_some

                    env_nonprom_no_stack := hS.env_nonprom_no_stack

                    env_sret_opt := hS.env_sret_opt

                    env_stack_prom := hS.env_stack_prom

                    prom_env_disj := hS.prom_env_disj

                    stack_env_inj := hS.stack_env_inj

                    env_sret_prom := hS.env_sret_prom }
              · have hnp : plan.isPromoted agg = false := by
                  simp [PromoPlan.isPromoted, hstk, hsr]
                rcases hS.env_nonprom_some agg rl hnp hve with ⟨_, ol, hmap, hoe⟩
                have hohl : os.heap ol = some cell := by rw [← hS.heap_corr rl ol hmap, hhl]
                have hnostk := hS.env_nonprom_no_stack agg hnp
                simp only [hnosret, Bool.false_eq_true, ↓reduceIte, hnostk, hoe, hohl, hal, hget] at hwfO' ⊢
                refine ⟨promLoc, locMap, ?_⟩
                refine
                  { ref_wf := hwfR'

                    opt_wf := hwfO'

                    plan_disj := hS.plan_disj

                    fault_eq := rfl

                    scalars_eq := fun u => by
                      by_cases hud : u = dst
                      · subst hud; simp [updTotal_eq]
                      · simp [updTotal_ne _ _ _ _ hud, hS.scalars_eq u]

                    live_decomp := hS.live_decomp

                    prom_above_false := hS.prom_above_false

                    locMap_bounds := hS.locMap_bounds

                    locMap_nonprom := hS.locMap_nonprom

                    locMap_inj := hS.locMap_inj

                    heap_corr := hS.heap_corr

                    env_nonprom_none := hS.env_nonprom_none

                    env_nonprom_some := hS.env_nonprom_some

                    env_nonprom_no_stack := hS.env_nonprom_no_stack

                    env_sret_opt := hS.env_sret_opt

                    env_stack_prom := hS.env_stack_prom

                    prom_env_disj := hS.prom_env_disj

                    stack_env_inj := hS.stack_env_inj

                    env_sret_prom := hS.env_sret_prom }
        · simp only [hal] at hnofault; contradiction
  | storeElem agg idx val =>
    simp only [promoteInstr, stepRef, stepOpt, hrf, hof, Bool.false_eq_true, ↓reduceIte] at hnofault hwfR' hwfO' ⊢
    cases hve : rs.env agg with
    | none => rw [hve] at hnofault; contradiction
    | some rl =>
      simp only [hve] at hnofault hwfR' ⊢
      cases hhl : rs.heap rl with
      | none => simp only [hhl] at hnofault; contradiction
      | some cell =>
        simp only [hhl] at hnofault hwfR' ⊢
        by_cases hal : cell.alive = true
        · simp only [hal, ↓reduceIte] at hnofault hwfR' ⊢
          cases hset : listSet? cell.elems idx val with
          | none => simp only [hset] at hnofault hwfR' ⊢; contradiction
          | some elems' =>
            simp only [hset] at hnofault hwfR' ⊢
            by_cases hsr : plan.isSret agg = true
            · rcases hS.env_sret_prom agg rl hsr hve with ⟨hrl_prom, hos, hval⟩
              rcases hval cell hhl hal with ⟨slot, hsl, hinit, helems⟩
              have hbeq : (os.envSret == some agg) = true := by simp [hos]
              simp only [hbeq, hsl, hinit, helems, hset, ↓reduceIte] at hwfO' ⊢
              refine ⟨promLoc, locMap, ?_⟩
              refine
                { ref_wf := hwfR'
                  opt_wf := hwfO'
                  plan_disj := hS.plan_disj
                  fault_eq := rfl
                  scalars_eq := hS.scalars_eq
                  live_decomp := by
                    dsimp only at *
                    rw [countLiveWhere_upd_same_alive rs.heap promLoc rl cell _ hhl (by simp [hal])]
                    exact hS.live_decomp
                  prom_above_false := hS.prom_above_false
                  locMap_bounds := hS.locMap_bounds
                  locMap_nonprom := hS.locMap_nonprom
                  locMap_inj := hS.locMap_inj
                  heap_corr := fun rl' ol hm => by
                    dsimp only at *
                    have hne : rl' ≠ rl := fun heq => by
                      subst heq; exact absurd hrl_prom (by rw [hS.locMap_nonprom rl' ol hm]; decide)
                    rw [updMap_ne _ _ _ _ hne]
                    exact hS.heap_corr rl' ol hm
                  env_nonprom_none := hS.env_nonprom_none
                  env_nonprom_some := hS.env_nonprom_some
                  env_nonprom_no_stack := hS.env_nonprom_no_stack
                  env_sret_opt := hS.env_sret_opt
                  env_stack_prom := fun u ul hus hue => by
                    dsimp only at *
                    rcases hS.env_stack_prom u ul hus hue with ⟨hp, hv'⟩
                    have hne : ul ≠ rl := fun heq => by
                      subst heq
                      have hu := hS.prom_env_disj u agg ul
                        (isPromoted_of_isStack hus) (isPromoted_of_isSret hsr) hue hve
                      subst hu
                      exact absurd hus (by rw [hS.plan_disj u hsr]; decide)
                    refine ⟨hp, fun ro hget hal' => ?_⟩
                    rw [updMap_ne _ _ _ _ hne] at hget
                    exact hv' ro hget hal'
                  prom_env_disj := hS.prom_env_disj
                  stack_env_inj := hS.stack_env_inj
                  env_sret_prom := fun u ul hus hue => by
                    dsimp only at *
                    have hua : u = agg := sret_unique hus hsr
                    subst hua
                    rw [hve] at hue; injection hue with hul; subst hul
                    refine ⟨hrl_prom, hos, fun ro hget _ => ?_⟩
                    rw [updMap_eq] at hget; injection hget with hro; subst hro
                    exact ⟨_, rfl, by simp, rfl⟩ }
            · have hnosret : (os.envSret == some agg) = false := by
                cases he : os.envSret with
                | none => rfl
                | some w =>
                  have hw : plan.isSret w = true := hS.env_sret_opt w he
                  have hne : w ≠ agg := fun heq => by subst heq; exact hsr hw
                  simp [hne]
              by_cases hstk : plan.isStack agg = true
              · rcases hS.env_stack_prom agg rl hstk hve with ⟨hrl_prom, hval⟩
                rcases hval cell hhl hal with ⟨sl, sc, hsl, hsc, hkind, helems⟩
                simp only [hnosret, Bool.false_eq_true, ↓reduceIte, hsl, hsc, helems, hset] at hwfO' ⊢
                refine ⟨promLoc, locMap, ?_⟩
                refine
                  { ref_wf := hwfR'
                    opt_wf := hwfO'
                    plan_disj := hS.plan_disj
                    fault_eq := rfl
                    scalars_eq := hS.scalars_eq
                    live_decomp := by
                      dsimp only at *
                      rw [countLiveWhere_upd_same_alive rs.heap promLoc rl cell _ hhl (by simp [hal])]
                      exact hS.live_decomp
                    prom_above_false := hS.prom_above_false
                    locMap_bounds := hS.locMap_bounds
                    locMap_nonprom := hS.locMap_nonprom
                    locMap_inj := hS.locMap_inj
                    heap_corr := fun rl' ol hm => by
                      dsimp only at *
                      have hne : rl' ≠ rl := fun heq => by
                        subst heq; exact absurd hrl_prom (by rw [hS.locMap_nonprom rl' ol hm]; decide)
                      rw [updMap_ne _ _ _ _ hne]
                      exact hS.heap_corr rl' ol hm
                    env_nonprom_none := hS.env_nonprom_none
                    env_nonprom_some := hS.env_nonprom_some
                    env_nonprom_no_stack := hS.env_nonprom_no_stack
                    env_sret_opt := hS.env_sret_opt
                    env_stack_prom := fun u ul hus hue => by
                      dsimp only at *
                      by_cases hua : u = agg
                      · subst hua
                        rw [hve] at hue; injection hue with hul; subst hul
                        refine ⟨hrl_prom, fun ro hget _ => ?_⟩
                        rw [updMap_eq] at hget; injection hget with hro; subst hro
                        exact ⟨sl, { sc with elems := elems' }, hsl, updMap_eq _ _ _, hkind, rfl⟩
                      · rcases hS.env_stack_prom u ul hus hue with ⟨hp, hv'⟩
                        have hne : ul ≠ rl := fun heq => by
                          subst heq
                          exact hua (hS.prom_env_disj u agg ul
                            (isPromoted_of_isStack hus) (isPromoted_of_isStack hstk) hue hve)
                        refine ⟨hp, fun ro hget hal' => ?_⟩
                        rw [updMap_ne _ _ _ _ hne] at hget
                        rcases hv' ro hget hal' with ⟨sl', sc', hsl', hsc', hk', he'⟩
                        have hsl_ne : sl' ≠ sl := fun heq => by
                          subst heq; exact hua (hS.stack_env_inj u agg sl' hsl' hsl)
                        exact ⟨sl', sc', hsl', by rw [updMap_ne _ _ _ _ hsl_ne]; exact hsc', hk', he'⟩
                    prom_env_disj := hS.prom_env_disj
                    stack_env_inj := hS.stack_env_inj
                    env_sret_prom := fun u ul hus hue => by
                      dsimp only at *
                      rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hv'⟩
                      have hne : ul ≠ rl := fun heq => by
                        subst heq
                        have hu := hS.prom_env_disj u agg ul
                          (isPromoted_of_isSret hus) (isPromoted_of_isStack hstk) hue hve
                        subst hu
                        exact absurd hstk (by rw [hS.plan_disj u hus]; decide)
                      refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                      rw [updMap_ne _ _ _ _ hne] at hget
                      exact hv' ro hget hal' }
              · have hnp : plan.isPromoted agg = false := by
                  simp [PromoPlan.isPromoted, hstk, hsr]
                rcases hS.env_nonprom_some agg rl hnp hve with ⟨hrl_np, ol, hmap, hoe⟩
                have hohl : os.heap ol = some cell := by rw [← hS.heap_corr rl ol hmap, hhl]
                have hnostk := hS.env_nonprom_no_stack agg hnp
                simp only [hnosret, Bool.false_eq_true, ↓reduceIte, hnostk, hoe, hohl, hal, hset] at hwfO' ⊢
                refine ⟨promLoc, locMap, ?_⟩
                refine
                  { ref_wf := hwfR'
                    opt_wf := hwfO'
                    plan_disj := hS.plan_disj
                    fault_eq := rfl
                    scalars_eq := hS.scalars_eq
                    live_decomp := by
                      dsimp only at *
                      rw [countLiveWhere_upd_same_alive rs.heap promLoc rl cell _ hhl (by simp [hal])]
                      exact hS.live_decomp
                    prom_above_false := hS.prom_above_false
                    locMap_bounds := hS.locMap_bounds
                    locMap_nonprom := hS.locMap_nonprom
                    locMap_inj := hS.locMap_inj
                    heap_corr := fun rl' ol' hm => by
                      dsimp only at *
                      by_cases hrl' : rl' = rl
                      · subst hrl'
                        rw [hmap] at hm; injection hm with hol'; subst hol'
                        rw [updMap_eq, updMap_eq]
                      · have hol' : ol' ≠ ol := fun heq => by
                          subst heq; exact hrl' (hS.locMap_inj rl' rl ol' hm hmap)
                        rw [updMap_ne _ _ _ _ hrl', updMap_ne _ _ _ _ hol']
                        exact hS.heap_corr rl' ol' hm
                    env_nonprom_none := hS.env_nonprom_none
                    env_nonprom_some := hS.env_nonprom_some
                    env_nonprom_no_stack := hS.env_nonprom_no_stack
                    env_sret_opt := hS.env_sret_opt
                    env_stack_prom := fun u ul hus hue => by
                      dsimp only at *
                      rcases hS.env_stack_prom u ul hus hue with ⟨hp, hv'⟩
                      have hne : ul ≠ rl := fun heq => by
                        subst heq; exact absurd hp (by rw [hrl_np]; decide)
                      refine ⟨hp, fun ro hget hal' => ?_⟩
                      rw [updMap_ne _ _ _ _ hne] at hget
                      exact hv' ro hget hal'
                    prom_env_disj := hS.prom_env_disj
                    stack_env_inj := hS.stack_env_inj
                    env_sret_prom := fun u ul hus hue => by
                      dsimp only at *
                      rcases hS.env_sret_prom u ul hus hue with ⟨hp, hos, hv'⟩
                      have hne : ul ≠ rl := fun heq => by
                        subst heq; exact absurd hp (by rw [hrl_np]; decide)
                      refine ⟨hp, hos, fun ro hget hal' => ?_⟩
                      rw [updMap_ne _ _ _ _ hne] at hget
                      exact hv' ro hget hal' }
        · simp only [hal] at hnofault; contradiction
  | nop =>
    simp only [promoteInstr, stepRef, stepOpt, hrf, hof, Bool.false_eq_true, ↓reduceIte]
    exact ⟨promLoc, locMap, hS⟩
  | allocStack _ _ _ => exact absurd href id
  | initSret _ _ _ => exact absurd href id
  | elidedRcInc _ => exact absurd href id
  | elidedRcDec _ => exact absurd href id

/-- Fault monotonicity in the reference machine: once faulted, it stays faulted. -/
theorem stepRef_fault_mono (st : RefState) (i : BpInstr) (hf : st.fault = true) :
    (stepRef st i).fault = true := by
  simp [stepRef, hf]

theorem evalRef_fault_mono (st : RefState) (s : BpStmt) (hf : st.fault = true) :
    (evalRef st s).fault = true := by
  induction s generalizing st with
  | skip => simp only [evalRef]; exact hf
  | instr i => simp only [evalRef]; exact stepRef_fault_mono st i hf
  | seq s1 s2 ih1 ih2 => simp only [evalRef]; exact ih2 (evalRef st s1) (ih1 st hf)
  | ite cond t e iht ihe =>
    simp only [evalRef]
    split
    · exact iht st hf
    · exact ihe st hf
  | loop n body ih =>
    simp only [evalRef]
    induction n generalizing st with
    | zero => exact hf
    | succ k ihk => exact ihk (evalRef st body) (ih st hf)

/-- Statement-level lockstep bisimulation across `skip`, `instr`, `seq`, `ite`, and `loop`. -/
theorem eval_stmt_sim_preserves (plan : PromoPlan) (s : BpStmt) (rs : RefState) (os : OptState)
    (href : isRefStmt s)
    (hsim : SimRelEx plan rs os)
    (hnofault : (evalRef rs s).fault = false) :
    SimRelEx plan (evalRef rs s) (evalOpt os (promoteStmt plan s)) := by
  induction s generalizing rs os with
  | skip => simp only [evalRef, evalOpt, promoteStmt]; exact hsim
  | instr i =>
    simp only [evalRef, evalOpt, promoteStmt] at hnofault ⊢
    exact step_sim_preserves plan rs os i href hsim hnofault
  | seq s1 s2 ih1 ih2 =>
    simp only [evalRef, evalOpt, promoteStmt] at hnofault ⊢
    have hnf1 : (evalRef rs s1).fault = false := by
      cases hf1 : (evalRef rs s1).fault with
      | false => rfl
      | true =>
        have hf2 := evalRef_fault_mono (evalRef rs s1) s2 hf1
        rw [hf2] at hnofault
        contradiction
    have hsim1 := ih1 rs os href.1 hsim hnf1
    exact ih2 (evalRef rs s1) (evalOpt os (promoteStmt plan s1)) href.2 hsim1 hnofault
  | ite cond t e iht ihe =>
    simp only [evalRef, evalOpt, promoteStmt] at hnofault ⊢
    cases cond with
    | true => simp only [↓reduceIte] at hnofault ⊢; exact iht rs os href.1 hsim hnofault
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hnofault ⊢; exact ihe rs os href.2 hsim hnofault
  | loop n body ih =>
    simp only [evalRef, evalOpt, promoteStmt] at hnofault ⊢
    induction n generalizing rs os with
    | zero => exact hsim
    | succ k ihk =>
      simp only [repeatState] at hnofault ⊢
      have hnf1 : (evalRef rs body).fault = false := by
        cases hf1 : (evalRef rs body).fault with
        | false => rfl
        | true =>
          have hf2 := evalRef_fault_mono (evalRef rs body) (.loop k body) hf1
          simp only [evalRef] at hf2
          rw [hf2] at hnofault
          contradiction
      have hsim1 := ih rs os href hsim hnf1
      exact ihk (evalRef rs body) (evalOpt os (promoteStmt plan body)) href hsim1 hnofault

/-! ## Section 5: Master Soundness Theorems (Exact Live-Object Count `0` on Exit) -/

/-- **Master Theorem 1 (`promoted_elision_preserves_exit_live_zero`)**:
    For any fault-free Reference Perceus function body `s` starting from empty heap state
    (`liveObjects = 0`) and any disjoint Tier-2/Tier-3 promotion plan `plan`, if the Reference
    Perceus execution exits with exact `liveObjects = 0`, then the Beyond-Perceus promoted
    execution (with stack-local array/struct + `sret` promotion and RC inc/dec elision) ALSO:
      1. Exits with exact `liveObjects = 0` (`os_exit.liveObjects = 0`),
      2. Has zero live heap objects in its heap map (`countLiveBelow os_exit.heap os_exit.nextHeapLoc = 0`),
      3. Preserves exact scalar register equality (`os_exit.scalars = rs_exit.scalars`),
      4. Never faults (`os_exit.fault = false`),
      5. Never passes a header-free stack/`sret` pointer to a live RC operation. -/
theorem promoted_elision_preserves_exit_live_zero
    (plan : PromoPlan) (s : BpStmt)
    (hdisj : plan.disjoint)
    (href : isRefStmt s)
    (hnofault : (evalRef RefState.empty s).fault = false)
    (hRefExitZero : (evalRef RefState.empty s).liveObjects = 0) :
    let rs := evalRef RefState.empty s
    let os := evalOpt OptState.empty (promoteStmt plan s)
    os.liveObjects = 0 ∧
    countLiveBelow os.heap os.nextHeapLoc = 0 ∧
    os.fault = false ∧
    (∀ v, os.scalars v = rs.scalars v) ∧
    noHeaderFreeToRc plan (promoteStmt plan s) := by
  have hsim := eval_stmt_sim_preserves plan s RefState.empty OptState.empty href
    (SimRelEx.empty plan hdisj) hnofault
  rcases hsim with ⟨promLoc, locMap, hS⟩
  have hosZero : (evalOpt OptState.empty (promoteStmt plan s)).liveObjects = 0 := by
    have hld := hS.live_decomp
    rw [hRefExitZero] at hld
    omega
  refine ⟨hosZero, ?_, ?_, fun v => (hS.scalars_eq v).symm, promoteStmt_noHeaderFreeToRc plan s⟩
  · rw [← hS.opt_wf.live_exact, hosZero]
  · rw [← hS.fault_eq, hnofault]

/-- **Master Theorem 2 (Exact Live-Object Decomposition & Bi-Directional Zero Equivalence)**:
    If all promoted allocations are balanced on exit in the reference execution
    (`countLiveWhere rs.heap promLoc rs.nextLoc = 0`), then `os.liveObjects = rs.liveObjects`;
    in particular `os.liveObjects = 0 ↔ rs.liveObjects = 0`. -/
theorem live_zero_iff_when_promoted_balanced
    (plan : PromoPlan) (promLoc : Nat → Bool) (locMap : Nat → Option Nat)
    (rs : RefState) (os : OptState)
    (hS : SimRel plan promLoc locMap rs os)
    (hPromBal : countLiveWhere rs.heap promLoc rs.nextLoc = 0) :
    os.liveObjects = rs.liveObjects ∧ (os.liveObjects = 0 ↔ rs.liveObjects = 0) := by
  have hld := hS.live_decomp
  rw [hPromBal, Nat.add_zero] at hld
  exact ⟨hld.symm, by omega⟩

/-- **Master Theorem 3 (Pure-Promoted Zero-Heap & Zero-RC Soundness)**:
    If every allocation in `s` is promoted by `plan` (so `promoteStmt plan s` contains zero
    remaining `allocHeap`, `rcInc`, or `rcDec` instructions), then the Beyond-Perceus execution
    performs ZERO heap allocations, ZERO RC increments, ZERO RC decrements, ZERO heap frees,
    and maintains `liveObjects = 0` throughout execution and on function exit! -/
def isPurePromoted : BpStmt → Prop
  | .skip => True
  | .instr (.allocHeap _ _ _) => False
  | .instr (.rcInc _) => False
  | .instr (.rcDec _) => False
  | .instr _ => True
  | .seq s1 s2 => isPurePromoted s1 ∧ isPurePromoted s2
  | .ite _ t e => isPurePromoted t ∧ isPurePromoted e
  | .loop _ b => isPurePromoted b

theorem stepOpt_pure_zero_heap (st : OptState) (i : BpInstr)
    (hpure : isPurePromoted (.instr i)) :
    (stepOpt st i).liveObjects = st.liveObjects ∧
    (stepOpt st i).totalHeapAllocs = st.totalHeapAllocs ∧
    (stepOpt st i).rcIncCount = st.rcIncCount ∧
    (stepOpt st i).rcDecCount = st.rcDecCount ∧
    (stepOpt st i).rcFreeCount = st.rcFreeCount := by
  cases hf : st.fault with
  | true => simp only [stepOpt, hf, ↓reduceIte]; simp
  | false =>
    simp only [stepOpt, hf, Bool.false_eq_true, ↓reduceIte]
    cases i with
    | allocHeap _ _ _ => exact absurd hpure id
    | rcInc _ => exact absurd hpure id
    | rcDec _ => exact absurd hpure id
    | allocStack _ _ _ => simp
    | initSret _ _ _ => simp
    | elidedRcInc _ => simp
    | elidedRcDec _ => simp
    | nop => simp
    | loadElem dst agg idx =>
      dsimp only
      cases hs : (st.envSret == some agg) with
      | true =>
        simp only [↓reduceIte]
        cases st.sretSlot with
        | none => simp
        | some slot =>
          dsimp only
          cases hi : slot.initialized with
          | true =>
            simp only [↓reduceIte]
            cases listGet? slot.elems idx <;> simp
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.envStack agg with
        | some sl =>
          dsimp only
          cases st.stack sl with
          | none => simp
          | some sc => dsimp only; cases listGet? sc.elems idx <;> simp
        | none =>
          dsimp only
          cases st.envHeap agg with
          | none => simp
          | some loc =>
            dsimp only
            cases st.heap loc with
            | none => simp
            | some cell =>
              dsimp only
              cases hal : cell.alive with
              | true =>
                simp only [↓reduceIte]
                cases listGet? cell.elems idx <;> simp
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; simp
    | storeElem agg idx val =>
      dsimp only
      cases hs : (st.envSret == some agg) with
      | true =>
        simp only [↓reduceIte]
        cases st.sretSlot with
        | none => simp
        | some slot =>
          dsimp only
          cases hi : slot.initialized with
          | true =>
            simp only [↓reduceIte]
            cases listSet? slot.elems idx val <;> simp
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.envStack agg with
        | some sl =>
          dsimp only
          cases st.stack sl with
          | none => simp
          | some sc => dsimp only; cases listSet? sc.elems idx val <;> simp
        | none =>
          dsimp only
          cases st.envHeap agg with
          | none => simp
          | some loc =>
            dsimp only
            cases st.heap loc with
            | none => simp
            | some cell =>
              dsimp only
              cases hal : cell.alive with
              | true =>
                simp only [↓reduceIte]
                cases listSet? cell.elems idx val <;> simp
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; simp

theorem evalOpt_pure_zero_heap (st : OptState) (s : BpStmt) (hpure : isPurePromoted s) :
    (evalOpt st s).liveObjects = st.liveObjects ∧
    (evalOpt st s).totalHeapAllocs = st.totalHeapAllocs ∧
    (evalOpt st s).rcIncCount = st.rcIncCount ∧
    (evalOpt st s).rcDecCount = st.rcDecCount ∧
    (evalOpt st s).rcFreeCount = st.rcFreeCount := by
  induction s generalizing st with
  | skip => simp [evalOpt]
  | instr i => simp only [evalOpt]; exact stepOpt_pure_zero_heap st i hpure
  | seq s1 s2 ih1 ih2 =>
    simp only [evalOpt]
    have h1 := ih1 st hpure.1
    have h2 := ih2 (evalOpt st s1) hpure.2
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
           h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩
  | ite cond t e iht ihe =>
    simp only [evalOpt]
    split
    · exact iht st hpure.1
    · exact ihe st hpure.2
  | loop n body ih =>
    simp only [evalOpt]
    induction n generalizing st with
    | zero => simp [repeatState]
    | succ k ihk =>
      simp only [repeatState]
      have h1 := ih st hpure
      have h2 := ihk (evalOpt st body) hpure
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
             h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem pure_promoted_zero_heap_everywhere (s : BpStmt) (hpure : isPurePromoted s) :
    let os := evalOpt OptState.empty s
    os.liveObjects = 0 ∧
    os.totalHeapAllocs = 0 ∧
    os.rcIncCount = 0 ∧
    os.rcDecCount = 0 ∧
    os.rcFreeCount = 0 := by
  exact evalOpt_pure_zero_heap OptState.empty s hpure

/-! ## Section 6: Caller-Callee `sret` Frame Composition & Multi-Call Zero-Leak Chain -/

/-- Function exit frame pop: clears header-free stack & `sret` frame slots in O(1),
    leaving heap state and `liveObjects` completely untouched. -/
def popFrame (st : OptState) : OptState :=
  { st with
    stack := fun _ => none
    sretSlot := none
    envStack := fun _ => none
    envSret := none
    nextStackLoc := 0 }

theorem popFrame_preserves_liveObjects (st : OptState) :
    (popFrame st).liveObjects = st.liveObjects := rfl

theorem popFrame_preserves_wf (st : OptState) (hwf : OptWf st) :
    OptWf (popFrame st) :=
  { fresh_heap_above := hwf.fresh_heap_above
    fresh_stack_above := fun _ _ => rfl
    envHeap_in_bounds := hwf.envHeap_in_bounds
    envStack_in_bounds := fun _ _ h => by simp [popFrame] at h
    live_exact := hwf.live_exact
    conservation := hwf.conservation }

/-- Caller-callee `sret` composition:
    Callee `calleeBody` initializes `sretVar` (e.g. a 5..=16-word struct), mutates/reads fields,
    and returns it via E1 without dropping it; the caller `callerUse` reads/uses `sretVar`
    and drops it on caller exit. Modeling the combined inlined caller-callee execution as
    `BpStmt.seq calleeBody callerUse` proves exact word-for-word value equivalence AND
    `liveObjects = 0` on caller exit (with zero heap allocs and zero RC ops for `sretVar`). -/
theorem caller_callee_sret_exit_live_zero
    (plan : PromoPlan) (sv : Var) (calleeBody callerUse : BpStmt)
    (hdisj : plan.disjoint)
    (hsret : plan.sretVar = some sv)
    (hrefC : isRefStmt calleeBody)
    (hrefU : isRefStmt callerUse)
    (hnofault : (evalRef RefState.empty (.seq calleeBody callerUse)).fault = false)
    (hRefExitZero : (evalRef RefState.empty (.seq calleeBody callerUse)).liveObjects = 0) :
    let combined := BpStmt.seq calleeBody callerUse
    let rs := evalRef RefState.empty combined
    let os := popFrame (evalOpt OptState.empty (promoteStmt plan combined))
    plan.isSret sv = true ∧
    os.liveObjects = 0 ∧
    os.fault = false ∧
    (∀ v, os.scalars v = rs.scalars v) := by
  have hmain := promoted_elision_preserves_exit_live_zero plan (.seq calleeBody callerUse)
    hdisj ⟨hrefC, hrefU⟩ hnofault hRefExitZero
  refine ⟨by simp [PromoPlan.isSret, hsret], hmain.1, hmain.2.2.1, hmain.2.2.2.1⟩

/-- Sequential execution of `k` pure-promoted function calls with O(1) frame pops
    maintains exact `liveObjects = 0` across arbitrary call-chain depth (zero cumulative leak). -/
def runCallChain (st : OptState) : List BpStmt → OptState
  | [] => st
  | fnBody :: rest => runCallChain (popFrame (evalOpt st fnBody)) rest

theorem call_chain_zero_live_on_exit (fns : List BpStmt)
    (hpure : ∀ f ∈ fns, isPurePromoted f) :
    (runCallChain OptState.empty fns).liveObjects = 0 ∧
    (runCallChain OptState.empty fns).totalHeapAllocs = 0 := by
  suffices h : ∀ st, st.liveObjects = 0 → st.totalHeapAllocs = 0 →
      (runCallChain st fns).liveObjects = 0 ∧ (runCallChain st fns).totalHeapAllocs = 0 by
    exact h OptState.empty rfl rfl
  induction fns with
  | nil => intro st hl ha; exact ⟨hl, ha⟩
  | cons fn rest ih =>
    intro st hl ha
    have hfn : isPurePromoted fn := hpure fn (List.mem_cons_self ..)
    have hstep := evalOpt_pure_zero_heap st fn hfn
    apply ih (fun f hf => hpure f (List.mem_cons_of_mem fn hf))
    · simp only [popFrame, hstep.1, hl]
    · simp only [popFrame, hstep.2.1, ha]

/-! ## Section 7: Constructive Positive End-to-End Witnesses (W1–W4) -/

/-- Witness W1: Tier-2 non-escaping 4-element scalar array with balanced `rcInc`/`rcDec`,
    store, and load. Reference Perceus does 1 heap alloc, 1 inc, 2 decs, 1 free -> `liveObjects = 0`.
    Beyond-Perceus promotes to header-free stack slot with 0 heap allocs, 0 RC ops, 3 elided RC ops
    -> `liveObjects = 0` and identical scalar output `42`. -/
def planW1 : PromoPlan := { isStack := fun v => v == 0, sretVar := none }

def progW1 : BpStmt :=
  .seq (.instr (.allocHeap 0 (.stackArray 4) [10, 20, 30, 40]))
  (.seq (.instr (.rcInc 0))
  (.seq (.instr (.storeElem 0 2 42))
  (.seq (.instr (.loadElem 1 0 2))
  (.seq (.instr (.rcDec 0))
        (.instr (.rcDec 0))))))

theorem witness_W1_stack_array_exact :
    let rs := evalRef RefState.empty progW1
    let os := popFrame (evalOpt OptState.empty (promoteStmt planW1 progW1))
    rs.fault = false ∧ os.fault = false ∧
    rs.liveObjects = 0 ∧ os.liveObjects = 0 ∧
    rs.totalHeapAllocs = 1 ∧ os.totalHeapAllocs = 0 ∧
    rs.rcIncCount = 1 ∧ rs.rcDecCount = 2 ∧ rs.rcFreeCount = 1 ∧
    os.rcIncCount = 0 ∧ os.rcDecCount = 0 ∧ os.rcFreeCount = 0 ∧
    os.elidedRcOps = 3 ∧
    rs.scalars 1 = 42 ∧ os.scalars 1 = 42 := by
  decide

/-- Witness W2: Tier-2 non-escaping 3-field scalar struct across an `if` diamond and a 3-iter loop.
    Both machines produce exact scalar `99` and exit with `liveObjects = 0`; Beyond-Perceus
    performs 0 heap allocs and 0 RC ops (eliding 8 RC ops across the loop + drop). -/
def planW2 : PromoPlan := { isStack := fun v => v == 0, sretVar := none }

def progW2 : BpStmt :=
  .seq (.instr (.allocHeap 0 (.stackStruct 3) [1, 2, 3]))
  (.seq (.ite true
          (.instr (.storeElem 0 1 50))
          (.instr (.storeElem 0 1 75)))
  (.seq (.loop 3
          (.seq (.instr (.rcInc 0))
          (.seq (.instr (.storeElem 0 2 99))
                (.instr (.rcDec 0)))))
  (.seq (.instr (.loadElem 1 0 1))
  (.seq (.instr (.loadElem 2 0 2))
        (.instr (.rcDec 0))))))

theorem witness_W2_stack_struct_branch_loop_exact :
    let rs := evalRef RefState.empty progW2
    let os := popFrame (evalOpt OptState.empty (promoteStmt planW2 progW2))
    rs.fault = false ∧ os.fault = false ∧
    rs.liveObjects = 0 ∧ os.liveObjects = 0 ∧
    rs.totalHeapAllocs = 1 ∧ os.totalHeapAllocs = 0 ∧
    os.rcIncCount = 0 ∧ os.rcDecCount = 0 ∧
    os.elidedRcOps = 7 ∧
    rs.scalars 1 = 50 ∧ os.scalars 1 = 50 ∧
    rs.scalars 2 = 99 ∧ os.scalars 2 = 99 := by
  decide

/-- Witness W3: Tier-3 caller-owned `sret` 6-word struct returned from callee to caller,
    mutated in callee, read in caller, and dropped on caller exit. Zero heap allocs,
    zero RC ops, exact word-for-word scalar parity, and `liveObjects = 0` on exit. -/
def planW3 : PromoPlan := { isStack := fun _ => false, sretVar := some 0 }

def calleeW3 : BpStmt :=
  .seq (.instr (.allocHeap 0 (.sretStruct 6) [11, 22, 33, 44, 55, 66]))
       (.instr (.storeElem 0 5 660))

def callerW3 : BpStmt :=
  .seq (.instr (.loadElem 1 0 0))
  (.seq (.instr (.loadElem 2 0 5))
        (.instr (.rcDec 0)))

theorem witness_W3_tier3_sret_caller_callee_exact :
    let combined := BpStmt.seq calleeW3 callerW3
    let rs := evalRef RefState.empty combined
    let os := popFrame (evalOpt OptState.empty (promoteStmt planW3 combined))
    rs.fault = false ∧ os.fault = false ∧
    rs.liveObjects = 0 ∧ os.liveObjects = 0 ∧
    rs.totalHeapAllocs = 1 ∧ os.totalHeapAllocs = 0 ∧
    os.rcIncCount = 0 ∧ os.rcDecCount = 0 ∧
    os.elidedRcOps = 1 ∧
    rs.scalars 1 = 11 ∧ os.scalars 1 = 11 ∧
    rs.scalars 2 = 660 ∧ os.scalars 2 = 660 := by
  decide

/-- Witness W4: Mixed function containing BOTH a promoted Tier-2 stack-local array (var 0)
    AND a non-promoted heap-allocated object (var 1). Promoted array has 0 heap allocs & 0 RC ops,
    while non-promoted heap object retains exact Perceus RC balance and frees cleanly to `liveObjects = 0`. -/
def planW4 : PromoPlan := { isStack := fun v => v == 0, sretVar := none }

def progW4 : BpStmt :=
  .seq (.instr (.allocHeap 0 (.stackArray 2) [7, 8]))
  (.seq (.instr (.allocHeap 1 (.stackStruct 2) [100, 200]))
  (.seq (.instr (.rcInc 0))
  (.seq (.instr (.rcInc 1))
  (.seq (.instr (.loadElem 2 0 1))
  (.seq (.instr (.loadElem 3 1 0))
  (.seq (.instr (.rcDec 0))
  (.seq (.instr (.rcDec 0))
  (.seq (.instr (.rcDec 1))
        (.instr (.rcDec 1))))))))))

theorem witness_W4_mixed_promoted_and_heap_exact :
    let rs := evalRef RefState.empty progW4
    let os := popFrame (evalOpt OptState.empty (promoteStmt planW4 progW4))
    rs.fault = false ∧ os.fault = false ∧
    rs.liveObjects = 0 ∧ os.liveObjects = 0 ∧
    rs.totalHeapAllocs = 2 ∧ os.totalHeapAllocs = 1 ∧
    rs.rcIncCount = 2 ∧ os.rcIncCount = 1 ∧
    rs.rcDecCount = 4 ∧ os.rcDecCount = 2 ∧
    os.elidedRcOps = 3 ∧
    rs.scalars 2 = 8 ∧ os.scalars 2 = 8 ∧
    rs.scalars 3 = 100 ∧ os.scalars 3 = 100 := by
  decide

/-! ## Section 8: Constructive Negative-Control Counterexamples (CE1–CE6) -/

/-- Clean non-escaping summary baseline (all guards satisfied for Tier-2 stack-local). -/
def cleanNoEscape : EscapeSummary :=
  { e1Return := false, e2HeapStore := false, e3ClosureCapture := false,
    e4NonRoCall := false, e5PortBoundary := false, e6LoopBackedge := false,
    hasRcChildren := false, isCryptoSafe := false, isAliased := false }

/-- Clean E1-only summary baseline (all guards satisfied for Tier-3 `sret`). -/
def cleanE1Only : EscapeSummary :=
  { cleanNoEscape with e1Return := true }

/-- CE1: E2 heap-store escape is rejected by both Tier-2 and Tier-3 promotion gates. -/
theorem ce1_e2_heap_store_rejected :
    canPromote (.stackArray 8) { cleanNoEscape with e2HeapStore := true } = false ∧
    canPromote (.sretStruct 8) { cleanE1Only with e2HeapStore := true } = false := by
  decide

/-- CE2: E1 direct return is rejected for Tier-2 stack-local (must use Tier-3 `sret` for 5..16w). -/
theorem ce2_e1_return_blocks_tier2_allows_tier3 :
    canPromoteStackLocal (.stackStruct 6) cleanE1Only = false ∧
    canPromoteSret (.sretStruct 6) cleanE1Only = true := by
  decide

/-- CE3: RC-bearing children are rejected by the promotion gate; forcing RC elision on a
    child heap object without dropping it leaves `liveObjects = 1 ≠ 0` (exact leak witness!). -/
def leakyElidedChild : BpStmt :=
  .seq (.instr (.allocHeap 1 (.stackStruct 2) [10, 20])) -- child heap object
       (.instr (.elidedRcDec 1))                         -- unsoundly elided drop!

theorem ce3_rc_children_rejected_and_forced_elision_leaks :
    canPromote (.stackStruct 4) { cleanNoEscape with hasRcChildren := true } = false ∧
    (evalOpt OptState.empty leakyElidedChild).liveObjects = 1 := by
  decide

/-- CE4: `@cryptosafe` functions are strictly skipped verbatim by both Tier-2 and Tier-3 gates. -/
theorem ce4_cryptosafe_skipped_verbatim :
    canPromote (.stackArray 4) { cleanNoEscape with isCryptoSafe := true } = false ∧
    canPromote (.sretStruct 8) { cleanE1Only with isCryptoSafe := true } = false := by
  decide

/-- CE5: Double-drop (unbalanced RC decrement) faults in the Reference Perceus machine,
    and missing drop on a non-promoted heap object leaks (`liveObjects = 1 ≠ 0`). -/
def doubleDropProg : BpStmt :=
  .seq (.instr (.allocHeap 0 (.stackArray 2) [1, 2]))
  (.seq (.instr (.rcDec 0))
        (.instr (.rcDec 0)))

def leakedHeapProg : BpStmt :=
  .instr (.allocHeap 0 (.stackArray 2) [1, 2])

theorem ce5_unbalanced_rc_faults_and_missing_drop_leaks :
    (evalRef RefState.empty doubleDropProg).fault = true ∧
    (evalRef RefState.empty leakedHeapProg).liveObjects = 1 := by
  decide

/-- CE6: Out-of-range aggregate sizes (0-len array, 65-len array, 17-field struct,
    4-word `sret`, 17-word `sret`) and aliased aggregates are all rejected fail-closed. -/
theorem ce6_size_bounds_and_aliasing_rejected :
    canPromote (.stackArray 0) cleanNoEscape = false ∧
    canPromote (.stackArray 65) cleanNoEscape = false ∧
    canPromote (.stackStruct 17) cleanNoEscape = false ∧
    canPromote (.sretStruct 4) cleanE1Only = false ∧
    canPromote (.sretStruct 17) cleanE1Only = false ∧
    canPromote (.stackArray 8) { cleanNoEscape with isAliased := true } = false := by
  decide

end ZedVerify.BeyondPerceusStackSroaElisionSound
