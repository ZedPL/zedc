/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zero-Capture & Single-Capture Closure Devirtualization & Heap-Allocation Elimination
  (`zed/selfhost/stage1_driver/ir_opt_closure_devirt.zed`,
   `zed/selfhost/stage1_driver/ir_opt_closure_devirt_helpers.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptZeroCaptureClosureDevirtSound.lean

  Standalone zero-dependency (`Init` only), kernel-checked (`--trust=0 -DwarningAsError=true`)
  formal soundness proof establishing that replacing `s1_closure_new(fn_id, env)` +
  `IR_CALL_INDIRECT` (+ matching Perceus `s1_rc_drop`) with direct `IR_CALL(fn_id, ...)` for
  non-escaping known-target zero-capture and single-capture closures:

    Part 1 — Core IR Values, Capture Environments & Perceus RC Heap Model
      - `Val`, `CaptureEnv` (`.zeroCapture`, `.singleCapture`), `ClosureBox`, `DataBox`, `Heap`
      - Exact allocation counters (`closureAllocs`, `dataAllocs`) and RC drop operations
      - Lookup, update, and address-freshness invariants

    Part 2 — Low-ZIR Closure Instruction Set & Executable Operational Semantics
      - `Instr` modeling `s1_closure_new`, `IR_CALL_INDIRECT`, `IR_CALL`, `s1_rc_drop`,
        data allocation, scalar arithmetic, escape, slot-0/slot-1 clobbers, and pointer-identity
      - Polymorphic callee semantics (`CalleeTable`) plus concrete executable callee programs
      - Total, deterministic block interpreter (`execBlock`)

    Part 3 — Static Preconditions & Closure Devirtualization Pass
      - Exact decidable guard `canDevirtClosure`: non-escaping, SSA-unique closure register,
        unreassigned capture variable, no slot-0/slot-1 clobber, no use-after-drop,
        and fail-closed `@cryptosafe` skip
      - Rewrite transform `devirtBody` and whole-block pass `optClosureDevirtBlock`

    Part 4 — Address-Shifted Heap & Register Simulation (`HeapRel`, `RegRel`, `ValRel`)
      - Proves that eliding a closure allocation at `a0 = h0.nextCloAddr` establishes an exact
        address-relocation simulation preserving all data objects bit-for-bit, all other live
        closures up to `-1` shift above `a0`, and reducing `closureAllocs` by exactly 1

    Part 5 — Main Soundness, Preservation & Exact Allocation-Elimination Theorems
      - `zero_capture_devirt_sound`: zero-capture closure devirtualization soundness
      - `single_capture_devirt_sound`: single-capture closure devirtualization soundness
      - `devirt_block_sound`: general inductive multi-call block soundness & exact `-1` allocation
      - `repeated_loop_devirt_alloc_savings`: exact `k`-iteration closure allocation elimination
      - `cryptosafe_pass_preserves_ir`: fail-closed `@cryptosafe` preservation
      - `master_zero_and_single_capture_devirt_sound`: unified master composition theorem

    Part 6 — Constructive Negative-Control Counterexample Theorems (7 counterexamples)
      - Dropping non-escape (`irEscape` / `irReturn`), slot-0 immutability (`irClobberFn`),
        slot-1 immutability (`irClobberEnv`), capture-var SSA stability, closure-var SSA
        stability, pointer-identity opacity (`irPtrEq`), or Perceus no-use-after-drop
        breaks semantic equivalence

    Part 7 — Kernel-Checked Executable Decidable Witnesses (`decide`)
      - Concrete end-to-end execution witnesses for zero-capture, single-capture, multi-call,
        nested closures, repeated loop savings, `@cryptosafe` skip, and guard rejection

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptZeroCaptureClosureDevirtSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptZeroCaptureClosureDevirtSound.lean
-/

namespace ZedVerify.OptZeroCaptureClosureDevirtSound

/-! ============================================================================
    Part 1: Core IR Values, Capture Environments & Perceus RC Heap Model
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VarId := Nat

/-- Lifted closure / direct function symbol identifier. -/
abbrev FuncId := Nat

/-- Heap object address. -/
abbrev Addr := Nat

/-- Runtime values in the Low-ZIR closure execution model. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vUnit
  | vData (a : Addr)
  | vClosure (a : Addr)
  deriving DecidableEq, Repr

/-- Returns `true` iff `v` is an observable scalar value. -/
def Val.isScalar : Val → Bool
  | .vInt _ => true
  | .vBool _ => true
  | .vUnit => true
  | .vData _ => false
  | .vClosure _ => false

/-- Capture environment stored inside a heap closure object (`s1_closure_new`). -/
inductive CaptureEnv where
  | zeroCapture
  | singleCapture (cap : Val)
  deriving DecidableEq, Repr

/-- Heap-allocated closure object (`s1_closure_new(fn_id, env)`). -/
structure ClosureBox where
  fnId : FuncId
  env  : CaptureEnv
  rc   : Nat
  deriving DecidableEq, Repr

/-- Heap-allocated user data object (non-closure). -/
structure DataBox where
  payload : Int
  rc      : Nat
  deriving DecidableEq, Repr

/-- Association-list lookup by `Nat` key (head-most entry wins). -/
def assocLookup {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else assocLookup rest key

theorem assocLookup_cons_same {α : Type} (k : Nat) (v : α) (rest : List (Nat × α)) :
    assocLookup ((k, v) :: rest) k = some v := by
  simp [assocLookup]

theorem assocLookup_cons_ne {α : Type} {k1 k2 : Nat} (hne : k1 ≠ k2)
    (v : α) (rest : List (Nat × α)) :
    assocLookup ((k1, v) :: rest) k2 = assocLookup rest k2 := by
  have hb : (k1 == k2) = false := beq_false_of_ne hne
  simp [assocLookup, hb]

/-- Runtime heap tracking closure boxes, data objects, and exact allocation counts. -/
structure Heap where
  closures      : List (Addr × ClosureBox)
  nextCloAddr   : Addr
  closureAllocs : Nat
  data          : List (Addr × DataBox)
  nextDataAddr  : Addr
  dataAllocs    : Nat
  deriving DecidableEq, Repr

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { closures := []
    nextCloAddr := 0
    closureAllocs := 0
    data := []
    nextDataAddr := 0
    dataAllocs := 0 }

/-- Looks up a closure object by address. -/
def Heap.lookupClo (h : Heap) (a : Addr) : Option ClosureBox :=
  assocLookup h.closures a

/-- Looks up a data object by address. -/
def Heap.lookupData (h : Heap) (a : Addr) : Option DataBox :=
  assocLookup h.data a

/-- Allocates a new closure object (`s1_closure_new(fn_id, env)`) with `rc = 1`. -/
def Heap.allocClosure (h : Heap) (fnId : FuncId) (env : CaptureEnv) : Addr × Heap :=
  let a := h.nextCloAddr
  let box : ClosureBox := { fnId := fnId, env := env, rc := 1 }
  (a, { h with
    closures := (a, box) :: h.closures
    nextCloAddr := a + 1
    closureAllocs := h.closureAllocs + 1 })

/-- Allocates a new user data object with `rc = 1`. -/
def Heap.allocData (h : Heap) (payload : Int) : Addr × Heap :=
  let a := h.nextDataAddr
  let box : DataBox := { payload := payload, rc := 1 }
  (a, { h with
    data := (a, box) :: h.data
    nextDataAddr := a + 1
    dataAllocs := h.dataAllocs + 1 })

/-- Perceus `s1_rc_drop` on a closure object: decrements `rc` by 1 if present. -/
def Heap.rcDropClo (h : Heap) (a : Addr) : Heap :=
  match h.lookupClo a with
  | none => h
  | some box =>
    { h with closures := (a, { box with rc := box.rc - 1 }) :: h.closures }

/-- Perceus `s1_rc_drop` on a data object: decrements `rc` by 1 if present. -/
def Heap.rcDropData (h : Heap) (a : Addr) : Heap :=
  match h.lookupData a with
  | none => h
  | some box =>
    { h with data := (a, { box with rc := box.rc - 1 }) :: h.data }

/-- Overwrites slot-0 (`fnId`) of a heap closure box (models invalid clobbering). -/
def Heap.clobberCloFn (h : Heap) (a : Addr) (newFnId : FuncId) : Heap :=
  match h.lookupClo a with
  | none => h
  | some box =>
    { h with closures := (a, { box with fnId := newFnId }) :: h.closures }

/-- Overwrites slot-1 (`env`) of a heap closure box (models invalid env clobbering). -/
def Heap.clobberCloEnv (h : Heap) (a : Addr) (newEnv : CaptureEnv) : Heap :=
  match h.lookupClo a with
  | none => h
  | some box =>
    { h with closures := (a, { box with env := newEnv }) :: h.closures }

/-- Well-formedness of heap address bounds (no entries at or above `nextCloAddr`). -/
def Heap.wf (h : Heap) : Prop :=
  ∀ a : Nat, h.nextCloAddr ≤ a → h.lookupClo a = none

theorem Heap.empty_wf : Heap.empty.wf := by
  intro a _
  rfl

theorem Heap.lookupClo_allocClosure_same (h : Heap) (fnId : FuncId) (env : CaptureEnv) :
    (h.allocClosure fnId env).2.lookupClo h.nextCloAddr =
      some { fnId := fnId, env := env, rc := 1 } := by
  simp [Heap.allocClosure, Heap.lookupClo, assocLookup]

theorem Heap.lookupClo_allocClosure_ne (h : Heap) (fnId : FuncId) (env : CaptureEnv)
    {a : Nat} (hne : a ≠ h.nextCloAddr) :
    (h.allocClosure fnId env).2.lookupClo a = h.lookupClo a := by
  have hne' : h.nextCloAddr ≠ a := Ne.symm hne
  simp [Heap.allocClosure, Heap.lookupClo, assocLookup_cons_ne hne']

theorem Heap.wf_allocClosure {h : Heap} (hwf : h.wf) (fnId : FuncId) (env : CaptureEnv) :
    (h.allocClosure fnId env).2.wf := by
  intro a ha
  dsimp [Heap.allocClosure] at ha
  have hne : a ≠ h.nextCloAddr := Nat.ne_of_gt (Nat.lt_of_succ_le ha)
  rw [Heap.lookupClo_allocClosure_ne h fnId env hne]
  exact hwf a (Nat.le_of_succ_le ha)

theorem Heap.wf_allocData {h : Heap} (hwf : h.wf) (payload : Int) :
    (h.allocData payload).2.wf := by
  intro a ha
  exact hwf a ha

theorem Heap.rcDropClo_nextCloAddr (h : Heap) (a : Addr) :
    (h.rcDropClo a).nextCloAddr = h.nextCloAddr := by
  unfold Heap.rcDropClo
  cases h.lookupClo a <;> rfl

theorem Heap.rcDropClo_closureAllocs (h : Heap) (a : Addr) :
    (h.rcDropClo a).closureAllocs = h.closureAllocs := by
  unfold Heap.rcDropClo
  cases h.lookupClo a <;> rfl

theorem Heap.rcDropClo_data (h : Heap) (a : Addr) :
    (h.rcDropClo a).data = h.data := by
  unfold Heap.rcDropClo
  cases h.lookupClo a <;> rfl

theorem Heap.rcDropClo_nextDataAddr (h : Heap) (a : Addr) :
    (h.rcDropClo a).nextDataAddr = h.nextDataAddr := by
  unfold Heap.rcDropClo
  cases h.lookupClo a <;> rfl

theorem Heap.rcDropClo_dataAllocs (h : Heap) (a : Addr) :
    (h.rcDropClo a).dataAllocs = h.dataAllocs := by
  unfold Heap.rcDropClo
  cases h.lookupClo a <;> rfl

theorem Heap.lookupClo_rcDropClo_same (h : Heap) (a : Addr) (box : ClosureBox)
    (hlook : h.lookupClo a = some box) :
    (h.rcDropClo a).lookupClo a = some { box with rc := box.rc - 1 } := by
  unfold Heap.rcDropClo
  rw [hlook]
  simp [Heap.lookupClo, assocLookup]

theorem Heap.lookupClo_rcDropClo_ne (h : Heap) {a1 a2 : Addr} (hne : a1 ≠ a2) :
    (h.rcDropClo a1).lookupClo a2 = h.lookupClo a2 := by
  unfold Heap.rcDropClo
  cases h.lookupClo a1 with
  | none => rfl
  | some box =>
    simp [Heap.lookupClo, assocLookup_cons_ne hne]

theorem Heap.wf_rcDropClo {h : Heap} (hwf : h.wf) (a : Addr) :
    (h.rcDropClo a).wf := by
  intro b hb
  rw [Heap.rcDropClo_nextCloAddr] at hb
  by_cases hab : a = b
  · subst hab
    have hnone : h.lookupClo a = none := hwf a hb
    unfold Heap.rcDropClo
    rw [hnone]
    exact hnone
  · rw [Heap.lookupClo_rcDropClo_ne h hab]
    exact hwf b hb

theorem Heap.clobberCloFn_nextCloAddr (h : Heap) (a : Addr) (fn : FuncId) :
    (h.clobberCloFn a fn).nextCloAddr = h.nextCloAddr := by
  unfold Heap.clobberCloFn
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloFn_closureAllocs (h : Heap) (a : Addr) (fn : FuncId) :
    (h.clobberCloFn a fn).closureAllocs = h.closureAllocs := by
  unfold Heap.clobberCloFn
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloFn_data (h : Heap) (a : Addr) (fn : FuncId) :
    (h.clobberCloFn a fn).data = h.data := by
  unfold Heap.clobberCloFn
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloFn_nextDataAddr (h : Heap) (a : Addr) (fn : FuncId) :
    (h.clobberCloFn a fn).nextDataAddr = h.nextDataAddr := by
  unfold Heap.clobberCloFn
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloFn_dataAllocs (h : Heap) (a : Addr) (fn : FuncId) :
    (h.clobberCloFn a fn).dataAllocs = h.dataAllocs := by
  unfold Heap.clobberCloFn
  cases h.lookupClo a <;> rfl

theorem Heap.lookupClo_clobberCloFn_same (h : Heap) (a : Addr) (fn : FuncId) (box : ClosureBox)
    (hlook : h.lookupClo a = some box) :
    (h.clobberCloFn a fn).lookupClo a = some { box with fnId := fn } := by
  unfold Heap.clobberCloFn
  rw [hlook]
  simp [Heap.lookupClo, assocLookup]

theorem Heap.lookupClo_clobberCloFn_ne (h : Heap) (fn : FuncId) {a1 a2 : Addr} (hne : a1 ≠ a2) :
    (h.clobberCloFn a1 fn).lookupClo a2 = h.lookupClo a2 := by
  unfold Heap.clobberCloFn
  cases h.lookupClo a1 with
  | none => rfl
  | some box => simp [Heap.lookupClo, assocLookup_cons_ne hne]

theorem Heap.wf_clobberCloFn {h : Heap} (hwf : h.wf) (a : Addr) (fn : FuncId) :
    (h.clobberCloFn a fn).wf := by
  intro b hb
  rw [Heap.clobberCloFn_nextCloAddr] at hb
  by_cases hab : a = b
  · subst hab
    have hnone : h.lookupClo a = none := hwf a hb
    unfold Heap.clobberCloFn
    rw [hnone]
    exact hnone
  · rw [Heap.lookupClo_clobberCloFn_ne h fn hab]
    exact hwf b hb

theorem Heap.clobberCloEnv_nextCloAddr (h : Heap) (a : Addr) (e : CaptureEnv) :
    (h.clobberCloEnv a e).nextCloAddr = h.nextCloAddr := by
  unfold Heap.clobberCloEnv
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloEnv_closureAllocs (h : Heap) (a : Addr) (e : CaptureEnv) :
    (h.clobberCloEnv a e).closureAllocs = h.closureAllocs := by
  unfold Heap.clobberCloEnv
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloEnv_data (h : Heap) (a : Addr) (e : CaptureEnv) :
    (h.clobberCloEnv a e).data = h.data := by
  unfold Heap.clobberCloEnv
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloEnv_nextDataAddr (h : Heap) (a : Addr) (e : CaptureEnv) :
    (h.clobberCloEnv a e).nextDataAddr = h.nextDataAddr := by
  unfold Heap.clobberCloEnv
  cases h.lookupClo a <;> rfl

theorem Heap.clobberCloEnv_dataAllocs (h : Heap) (a : Addr) (e : CaptureEnv) :
    (h.clobberCloEnv a e).dataAllocs = h.dataAllocs := by
  unfold Heap.clobberCloEnv
  cases h.lookupClo a <;> rfl

theorem Heap.lookupClo_clobberCloEnv_same (h : Heap) (a : Addr) (e : CaptureEnv) (box : ClosureBox)
    (hlook : h.lookupClo a = some box) :
    (h.clobberCloEnv a e).lookupClo a = some { box with env := e } := by
  unfold Heap.clobberCloEnv
  rw [hlook]
  simp [Heap.lookupClo, assocLookup]

theorem Heap.lookupClo_clobberCloEnv_ne (h : Heap) (e : CaptureEnv) {a1 a2 : Addr} (hne : a1 ≠ a2) :
    (h.clobberCloEnv a1 e).lookupClo a2 = h.lookupClo a2 := by
  unfold Heap.clobberCloEnv
  cases h.lookupClo a1 with
  | none => rfl
  | some box => simp [Heap.lookupClo, assocLookup_cons_ne hne]

theorem Heap.wf_clobberCloEnv {h : Heap} (hwf : h.wf) (a : Addr) (e : CaptureEnv) :
    (h.clobberCloEnv a e).wf := by
  intro b hb
  rw [Heap.clobberCloEnv_nextCloAddr] at hb
  by_cases hab : a = b
  · subst hab
    have hnone : h.lookupClo a = none := hwf a hb
    unfold Heap.clobberCloEnv
    rw [hnone]
    exact hnone
  · rw [Heap.lookupClo_clobberCloEnv_ne h e hab]
    exact hwf b hb

/-! ============================================================================
    Part 2: Low-ZIR Closure Instruction Set & Executable Operational Semantics
    ============================================================================ -/

/-- Register file mapping `VarId` to `Val`. -/
abbrev RegFile := List (VarId × Val)

/-- Reads a virtual register from `RegFile`. -/
def regGet (rf : RegFile) (v : VarId) : Option Val :=
  assocLookup rf v

/-- Writes a virtual register in `RegFile`. -/
def regSet (rf : RegFile) (v : VarId) (val : Val) : RegFile :=
  (v, val) :: rf

theorem regGet_set_same (rf : RegFile) (v : VarId) (val : Val) :
    regGet (regSet rf v val) v = some val :=
  assocLookup_cons_same v val rf

theorem regGet_set_ne (rf : RegFile) {v1 v2 : VarId} (hne : v1 ≠ v2) (val : Val) :
    regGet (regSet rf v1 val) v2 = regGet rf v2 :=
  assocLookup_cons_ne hne val rf

/-- Evaluates a list of argument register IDs. -/
def regGetMany (rf : RegFile) : List VarId → Option (List Val)
  | [] => some []
  | v :: vs =>
    match regGet rf v, regGetMany rf vs with
    | some val, some vals => some (val :: vals)
    | _, _ => none

/-- Low-ZIR instructions relevant to closure creation, indirect/direct calls, and Perceus RC. -/
inductive Instr where
  /-- Load integer constant into `dst`. -/
  | irConst (dst : VarId) (n : Int)
  /-- Integer addition `dst = lhs + rhs`. -/
  | irAdd (dst : VarId) (lhs rhs : VarId)
  /-- Allocate a non-closure data object initialized with integer `src`. -/
  | irAllocData (dst : VarId) (src : VarId)
  /-- Allocate a closure object: `s1_closure_new(fnId, capVar)`.
      `capVar = none` is zero-capture; `capVar = some cv` is single-capture. -/
  | irClosureNew (dst : VarId) (fnId : FuncId) (capVar : Option VarId)
  /-- Indirect call through closure handle: `IR_CALL_INDIRECT(cloVar, args)`. -/
  | irCallIndirect (dst : VarId) (cloVar : VarId) (args : List VarId)
  /-- Direct call to known function symbol: `IR_CALL(fnId, capArg, args)`. -/
  | irCallDirect (dst : VarId) (fnId : FuncId) (capArg : Option VarId) (args : List VarId)
  /-- Perceus reference-count drop: `s1_rc_drop(v)`. -/
  | irRcDrop (v : VarId)
  /-- Escape a value (e.g., store to global / pass to unknown external sink). -/
  | irEscape (v : VarId)
  /-- Invalid slot-0 mutation of closure function pointer (for negative controls). -/
  | irClobberFn (cloVar : VarId) (newFnId : FuncId)
  /-- Invalid slot-1 mutation of closure capture environment (for negative controls). -/
  | irClobberEnv (cloVar : VarId) (newCapVar : VarId)
  /-- Raw pointer identity comparison between two registers (for negative controls). -/
  | irPtrEq (dst : VarId) (lhs rhs : VarId)
  /-- Return a value from the current block. -/
  | irReturn (v : VarId)
  deriving DecidableEq, Repr

/-- Callee semantics table: maps `(fnId, env, args, heap)` to `Option (retVal × heap')`. -/
abbrev CalleeTable := FuncId → CaptureEnv → List Val → Heap → Option (Val × Heap)

/-- Result of executing a Low-ZIR block. -/
inductive ExecResult where
  | ok (ret : Val) (heap : Heap)
  | escaped (val : Val) (heap : Heap)
  | trap (code : Nat)
  deriving DecidableEq, Repr

/-- Extracts the returned integer if execution succeeded with `.vInt`. -/
def ExecResult.okInt? : ExecResult → Option Int
  | .ok (.vInt n) _ => some n
  | _ => none

/-- Extracts the final heap if execution did not trap. -/
def ExecResult.heap? : ExecResult → Option Heap
  | .ok _ h => some h
  | .escaped _ h => some h
  | .trap _ => none

/-- Trap error codes. -/
def TRAP_UNBOUND_VAR     : Nat := 1
def TRAP_TYPE_MISMATCH   : Nat := 2
def TRAP_BAD_CLOSURE     : Nat := 3
def TRAP_USE_AFTER_DROP  : Nat := 4
def TRAP_CALLEE_FAIL     : Nat := 5
def TRAP_NO_RETURN       : Nat := 6

/-- Resolves an optional capture register to a `CaptureEnv`. -/
def resolveCapEnv (rf : RegFile) : Option VarId → Option CaptureEnv
  | none => some .zeroCapture
  | some cv =>
    match regGet rf cv with
    | some val => some (.singleCapture val)
    | none => none

/-- Executes a Low-ZIR instruction sequence against a `CalleeTable`. -/
def execBlock (ct : CalleeTable) (rf : RegFile) (h : Heap) : List Instr → ExecResult
  | [] => .trap TRAP_NO_RETURN
  | instr :: rest =>
    match instr with
    | .irConst dst n =>
      execBlock ct (regSet rf dst (.vInt n)) h rest
    | .irAdd dst lhs rhs =>
      match regGet rf lhs, regGet rf rhs with
      | some (.vInt a), some (.vInt b) =>
        execBlock ct (regSet rf dst (.vInt (a + b))) h rest
      | none, _ => .trap TRAP_UNBOUND_VAR
      | _, none => .trap TRAP_UNBOUND_VAR
      | _, _ => .trap TRAP_TYPE_MISMATCH
    | .irAllocData dst src =>
      match regGet rf src with
      | some (.vInt payload) =>
        let (a, h') := h.allocData payload
        execBlock ct (regSet rf dst (.vData a)) h' rest
      | none => .trap TRAP_UNBOUND_VAR
      | _ => .trap TRAP_TYPE_MISMATCH
    | .irClosureNew dst fnId capVar =>
      match resolveCapEnv rf capVar with
      | some env =>
        let (a, h') := h.allocClosure fnId env
        execBlock ct (regSet rf dst (.vClosure a)) h' rest
      | none => .trap TRAP_UNBOUND_VAR
    | .irCallIndirect dst cloVar args =>
      match regGet rf cloVar, regGetMany rf args with
      | some (.vClosure a), some argVals =>
        match h.lookupClo a with
        | some box =>
          if box.rc > 0 then
            match ct box.fnId box.env argVals h with
            | some (retVal, h') =>
              execBlock ct (regSet rf dst retVal) h' rest
            | none => .trap TRAP_CALLEE_FAIL
          else
            .trap TRAP_USE_AFTER_DROP
        | none => .trap TRAP_BAD_CLOSURE
      | none, _ => .trap TRAP_UNBOUND_VAR
      | _, none => .trap TRAP_UNBOUND_VAR
      | _, _ => .trap TRAP_TYPE_MISMATCH
    | .irCallDirect dst fnId capArg args =>
      match resolveCapEnv rf capArg, regGetMany rf args with
      | some env, some argVals =>
        match ct fnId env argVals h with
        | some (retVal, h') =>
          execBlock ct (regSet rf dst retVal) h' rest
        | none => .trap TRAP_CALLEE_FAIL
      | _, _ => .trap TRAP_UNBOUND_VAR
    | .irRcDrop v =>
      match regGet rf v with
      | some (.vClosure a) => execBlock ct rf (h.rcDropClo a) rest
      | some (.vData a) => execBlock ct rf (h.rcDropData a) rest
      | some _ => execBlock ct rf h rest
      | none => .trap TRAP_UNBOUND_VAR
    | .irEscape v =>
      match regGet rf v with
      | some val => .escaped val h
      | none => .trap TRAP_UNBOUND_VAR
    | .irClobberFn cloVar newFnId =>
      match regGet rf cloVar with
      | some (.vClosure a) => execBlock ct rf (h.clobberCloFn a newFnId) rest
      | none => .trap TRAP_UNBOUND_VAR
      | _ => .trap TRAP_TYPE_MISMATCH
    | .irClobberEnv cloVar newCapVar =>
      match regGet rf cloVar, regGet rf newCapVar with
      | some (.vClosure a), some newVal =>
        execBlock ct rf (h.clobberCloEnv a (.singleCapture newVal)) rest
      | none, _ => .trap TRAP_UNBOUND_VAR
      | _, none => .trap TRAP_UNBOUND_VAR
      | _, _ => .trap TRAP_TYPE_MISMATCH
    | .irPtrEq dst lhs rhs =>
      match regGet rf lhs, regGet rf rhs with
      | some v1, some v2 =>
        execBlock ct (regSet rf dst (.vBool (decide (v1 = v2)))) h rest
      | _, _ => .trap TRAP_UNBOUND_VAR
    | .irReturn v =>
      match regGet rf v with
      | some val => .ok val h
      | none => .trap TRAP_UNBOUND_VAR

/-! ============================================================================
    Part 3: Static Preconditions & Closure Devirtualization Pass
    ============================================================================ -/

/-- Returns `true` iff instruction `ins` defines (writes to) register `v`. -/
def instrDefines (v : VarId) : Instr → Bool
  | .irConst dst _ => dst == v
  | .irAdd dst _ _ => dst == v
  | .irAllocData dst _ => dst == v
  | .irClosureNew dst _ _ => dst == v
  | .irCallIndirect dst _ _ => dst == v
  | .irCallDirect dst _ _ _ => dst == v
  | .irPtrEq dst _ _ => dst == v
  | .irRcDrop _ => false
  | .irEscape _ => false
  | .irClobberFn _ _ => false
  | .irClobberEnv _ _ => false
  | .irReturn _ => false

/-- Returns `true` iff `v` occurs in a list of variable IDs. -/
def varInList (v : VarId) : List VarId → Bool
  | [] => false
  | x :: xs => (x == v) || varInList v xs

/-- Returns `true` iff `v` matches an optional variable ID. -/
def varInOpt (v : VarId) : Option VarId → Bool
  | none => false
  | some x => x == v

/-- Returns `true` iff instruction `ins` uses closure register `c` ONLY in a
    non-escaping, devirtualizable position (either callee of `irCallIndirect` when not
    also passed as an argument, or `irRcDrop c`, or not mentioned at all) and does not
    redefine `c` or clobber its slots. -/
def instrSafeForClosure (c : VarId) : Instr → Bool
  | .irConst dst _ => dst != c
  | .irAdd dst lhs rhs => dst != c && lhs != c && rhs != c
  | .irAllocData dst src => dst != c && src != c
  | .irClosureNew dst _ capVar => dst != c && !varInOpt c capVar
  | .irCallIndirect dst _ args => dst != c && !varInList c args
  | .irCallDirect dst _ capArg args => dst != c && !varInOpt c capArg && !varInList c args
  | .irRcDrop _ => true
  | .irEscape v => v != c
  | .irClobberFn cloVar _ => cloVar != c
  | .irClobberEnv cloVar newCapVar => cloVar != c && newCapVar != c
  | .irPtrEq dst lhs rhs => dst != c && lhs != c && rhs != c
  | .irReturn v => v != c

/-- Returns `true` iff `c` is never redefined, never escapes, never has its slots clobbered,
    and is never used as a value/argument anywhere in `body`. -/
def bodyClosureSafe (c : VarId) : List Instr → Bool
  | [] => true
  | ins :: rest => instrSafeForClosure c ins && bodyClosureSafe c rest

/-- Returns `true` iff optional capture variable `capVar` is never overwritten in `body`
    (ensuring its SSA value at `irClosureNew` equals its value at every devirtualized call site). -/
def bodyCapUnreassigned (capVar : Option VarId) : List Instr → Bool
  | [] => true
  | ins :: rest =>
    match capVar with
    | none => true
    | some cv => !instrDefines cv ins && bodyCapUnreassigned (some cv) rest

/-- Tracks Perceus RC liveness of `c`: returns `true` iff no `irCallIndirect _ c _` occurs
    after an `irRcDrop c` in `body` (prevents hiding a use-after-drop trap). -/
def bodyNoCallAfterDrop (c : VarId) (dropped : Bool) : List Instr → Bool
  | [] => true
  | ins :: rest =>
    match ins with
    | .irRcDrop v =>
      if v == c then bodyNoCallAfterDrop c true rest
      else bodyNoCallAfterDrop c dropped rest
    | .irCallIndirect _ cloVar _ =>
      if cloVar == c && dropped then false
      else bodyNoCallAfterDrop c dropped rest
    | _ => bodyNoCallAfterDrop c dropped rest

/-- Complete decidable precondition guard for devirtualizing `irClosureNew c fnId capVar`
    over the remaining block `body`. -/
def canDevirtClosure (c : VarId) (capVar : Option VarId) (body : List Instr) : Bool :=
  !varInOpt c capVar &&
  bodyClosureSafe c body &&
  bodyCapUnreassigned capVar body &&
  bodyNoCallAfterDrop c false body

/-- Rewrites every `irCallIndirect dst c args` into `irCallDirect dst fnId capVar args`
    and deletes every `irRcDrop c` in `body`. -/
def devirtBody (c : VarId) (fnId : FuncId) (capVar : Option VarId) : List Instr → List Instr
  | [] => []
  | ins :: rest =>
    match ins with
    | .irCallIndirect dst cloVar args =>
      if cloVar == c then
        .irCallDirect dst fnId capVar args :: devirtBody c fnId capVar rest
      else
        ins :: devirtBody c fnId capVar rest
    | .irRcDrop v =>
      if v == c then
        devirtBody c fnId capVar rest
      else
        ins :: devirtBody c fnId capVar rest
    | _ => ins :: devirtBody c fnId capVar rest

/-- `devirtBody` never increases block length (it replaces 1-for-1 or deletes `irRcDrop`). -/
theorem devirtBody_length_le (c : VarId) (fnId : FuncId) (capVar : Option VarId) :
    ∀ body : List Instr, (devirtBody c fnId capVar body).length ≤ body.length
  | [] => Nat.le_refl 0
  | ins :: rest => by
    have ih := devirtBody_length_le c fnId capVar rest
    cases ins with
    | irCallIndirect dst cloVar args =>
      dsimp only [devirtBody]
      split
      · exact Nat.succ_le_succ ih
      · exact Nat.succ_le_succ ih
    | irRcDrop v =>
      dsimp only [devirtBody]
      split
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact Nat.succ_le_succ ih
    | _ =>
      exact Nat.succ_le_succ ih

/-- Whole-block closure devirtualization pass (mirrors `ir_opt_closure_devirt.zed`).
    Skips `@cryptosafe` functions verbatim and fails closed if any precondition fails. -/
def optClosureDevirtBlock (isCryptosafe : Bool) (blk : List Instr) : List Instr :=
  if isCryptosafe then
    blk
  else
    match blk with
    | [] => []
    | ins :: rest =>
      match ins with
      | .irClosureNew c fnId capVar =>
        if canDevirtClosure c capVar rest then
          optClosureDevirtBlock false (devirtBody c fnId capVar rest)
        else
          ins :: optClosureDevirtBlock false rest
      | _ => ins :: optClosureDevirtBlock false rest
termination_by blk.length
decreasing_by
  · exact Nat.lt_succ_of_le (devirtBody_length_le c fnId capVar rest)
  · exact Nat.lt_succ_self rest.length
  · exact Nat.lt_succ_self rest.length

/-- Single-site devirtualization rewrite on a block starting with `irClosureNew c fnId capVar`. -/
def devirtLeadingClosure (isCryptosafe : Bool) (c : VarId) (fnId : FuncId)
    (capVar : Option VarId) (body : List Instr) : List Instr :=
  if !isCryptosafe && canDevirtClosure c capVar body then
    devirtBody c fnId capVar body
  else
    .irClosureNew c fnId capVar :: body

/-! ============================================================================
    Part 4: Address-Shifted Heap & Register Simulation (`HeapRel`, `RegRel`, `ValRel`)
    ============================================================================ -/

/-- Shifts closure heap addresses above the elided allocation address `a0` down by 1,
    mapping `a0` itself to `none`. -/
def shiftAddr (a0 a : Nat) : Option Nat :=
  if a < a0 then some a
  else if a == a0 then none
  else some (a - 1)

theorem shiftAddr_lt {a0 a : Nat} (h : a < a0) : shiftAddr a0 a = some a := by
  simp [shiftAddr, h]

theorem shiftAddr_eq (a0 : Nat) : shiftAddr a0 a0 = none := by
  simp [shiftAddr]

theorem shiftAddr_gt {a0 a : Nat} (h : a0 < a) : shiftAddr a0 a = some (a - 1) := by
  have h1 : ¬ (a < a0) := Nat.not_lt_of_gt h
  have h2 : (a == a0) = false := beq_false_of_ne (Nat.ne_of_gt h)
  simp [shiftAddr, h1, h2]

theorem shiftAddr_ne_self {a0 a b : Nat} (h : shiftAddr a0 a = some b) : a ≠ a0 := by
  intro heq
  subst heq
  rw [shiftAddr_eq] at h
  cases h

theorem shiftAddr_inj {a0 a1 a2 b : Nat}
    (h1 : shiftAddr a0 a1 = some b) (h2 : shiftAddr a0 a2 = some b) : a1 = a2 := by
  unfold shiftAddr at h1 h2
  by_cases hlt1 : a1 < a0
  · simp [hlt1] at h1
    by_cases hlt2 : a2 < a0
    · simp [hlt2] at h2
      omega
    · by_cases heq2 : a2 = a0
      · subst heq2; simp at h2
      · have hbe2 : (a2 == a0) = false := beq_false_of_ne heq2
        simp [hlt2, hbe2] at h2
        omega
  · by_cases heq1 : a1 = a0
    · subst heq1; simp at h1
    · have hbe1 : (a1 == a0) = false := beq_false_of_ne heq1
      simp [hlt1, hbe1] at h1
      by_cases hlt2 : a2 < a0
      · simp [hlt2] at h2
        omega
      · by_cases heq2 : a2 = a0
        · subst heq2; simp at h2
        · have hbe2 : (a2 == a0) = false := beq_false_of_ne heq2
          simp [hlt2, hbe2] at h2
          omega

/-- Value simulation relation under elision of closure address `a0`. -/
def ValRel (a0 : Nat) : Val → Val → Prop
  | .vInt n1, .vInt n2 => n1 = n2
  | .vBool b1, .vBool b2 => b1 = b2
  | .vUnit, .vUnit => True
  | .vData d1, .vData d2 => d1 = d2
  | .vClosure c1, .vClosure c2 => shiftAddr a0 c1 = some c2
  | _, _ => False

theorem ValRel.scalar_eq {a0 : Nat} {v1 v2 : Val}
    (hs : v1.isScalar = true) (hr : ValRel a0 v1 v2) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp [Val.isScalar, ValRel] at hs hr ⊢ <;> exact hr

theorem ValRel.decidable_eq_iff {a0 : Nat} {v1 v2 w1 w2 : Val}
    (hr1 : ValRel a0 v1 v2) (hr2 : ValRel a0 w1 w2) :
    (v1 = w1) ↔ (v2 = w2) := by
  cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> simp [ValRel] at hr1 hr2 ⊢
  · subst hr1; subst hr2; rfl
  · subst hr1; subst hr2; rfl
  · subst hr1; subst hr2; rfl
  · constructor
    · intro h; subst h; rw [hr1] at hr2; cases hr2; rfl
    · intro h; subst h; exact shiftAddr_inj hr1 hr2

/-- Capture-environment simulation relation. -/
def CapEnvRel (a0 : Nat) : CaptureEnv → CaptureEnv → Prop
  | .zeroCapture, .zeroCapture => True
  | .singleCapture v1, .singleCapture v2 => ValRel a0 v1 v2
  | _, _ => False

/-- List-of-values simulation relation. -/
def ValListRel (a0 : Nat) : List Val → List Val → Prop
  | [], [] => True
  | v1 :: vs1, v2 :: vs2 => ValRel a0 v1 v2 ∧ ValListRel a0 vs1 vs2
  | _, _ => False

/-- Closure-box simulation relation. -/
def ClosureBoxRel (a0 : Nat) (b1 b2 : ClosureBox) : Prop :=
  b1.fnId = b2.fnId ∧ CapEnvRel a0 b1.env b2.env ∧ b1.rc = b2.rc

/-- Option lifting of a binary relation. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

/-- Value address bound: any closure address inside `v` is strictly below `bound`. -/
def ValBounded (bound : Nat) : Val → Prop
  | .vClosure a => a < bound
  | _ => True

theorem ValRel.of_bounded {a0 : Nat} {v : Val} (hb : ValBounded a0 v) :
    ValRel a0 v v := by
  cases v with
  | vInt _ => rfl
  | vBool _ => rfl
  | vUnit => trivial
  | vData _ => rfl
  | vClosure a => exact shiftAddr_lt hb

/-- Capture-environment address bound. -/
def CapEnvBounded (bound : Nat) : CaptureEnv → Prop
  | .zeroCapture => True
  | .singleCapture v => ValBounded bound v

theorem CapEnvRel.of_bounded {a0 : Nat} {env : CaptureEnv} (hb : CapEnvBounded a0 env) :
    CapEnvRel a0 env env := by
  cases env with
  | zeroCapture => trivial
  | singleCapture v => exact ValRel.of_bounded hb

/-- Heap simulation relation when closure allocation at `a0` is elided in `h2`.
    Tracks exact `rc` of the elided closure at `a0`, exact `-1` `closureAllocs`,
    identical `data` heap, and exact `-1`-shifted correspondence for all other closures. -/
structure HeapRel (a0 : Nat) (fnId : FuncId) (capEnv1 : CaptureEnv) (rc0 : Nat)
    (h1 h2 : Heap) : Prop where
  data_eq        : h1.data = h2.data
  nextData_eq    : h1.nextDataAddr = h2.nextDataAddr
  dataAllocs_eq  : h1.dataAllocs = h2.dataAllocs
  cloAllocs_succ : h1.closureAllocs = h2.closureAllocs + 1
  nextClo_succ   : h1.nextCloAddr = h2.nextCloAddr + 1
  a0_lt          : a0 < h1.nextCloAddr
  elided_box     : h1.lookupClo a0 = some { fnId := fnId, env := capEnv1, rc := rc0 }
  other_clo      : ∀ a a' : Nat, shiftAddr a0 a = some a' →
    OptRel (ClosureBoxRel a0) (h1.lookupClo a) (h2.lookupClo a')
  wf1            : h1.wf
  wf2            : h2.wf

/-- Register-file simulation: agrees (via `ValRel a0`) on all registers `v ≠ c`,
    while `rf1` binds `c ↦ vClosure a0` and (when `capVar = some cv`) `rf2` binds `cv`
    to a value related to `capEnv1`. -/
structure RegRel (a0 : Nat) (c : VarId) (capVar : Option VarId) (capEnv1 : CaptureEnv)
    (rf1 rf2 : RegFile) : Prop where
  c_bound    : regGet rf1 c = some (.vClosure a0)
  other_regs : ∀ v, v ≠ c → OptRel (ValRel a0) (regGet rf1 v) (regGet rf2 v)
  cap_sync   :
    match capVar, capEnv1 with
    | none, .zeroCapture => True
    | some cv, .singleCapture v1 =>
      ∃ v2, regGet rf2 cv = some v2 ∧ ValRel a0 v1 v2
    | _, _ => False

/-- Callee parametricity / closure-allocation agnosticism:
    any well-behaved callee preserves `HeapRel` and `ValRel` without inspecting the
    unreferenced elided closure box at `a0`. -/
def CalleeRespectsElision (ct : CalleeTable) : Prop :=
  ∀ a0 fnId capEnv1 rc0 h1 h2 calleeFn env1 env2 args1 args2,
    HeapRel a0 fnId capEnv1 rc0 h1 h2 →
    CapEnvRel a0 env1 env2 →
    ValListRel a0 args1 args2 →
    match ct calleeFn env1 args1 h1, ct calleeFn env2 args2 h2 with
    | none, none => True
    | some (r1, h1'), some (r2, h2') =>
      ValRel a0 r1 r2 ∧ HeapRel a0 fnId capEnv1 rc0 h1' h2'
    | _, _ => False

/-- Initial heap relation right after `irClosureNew c fnId capVar` in original vs. elided in opt. -/
theorem HeapRel.of_initial_alloc {h0 : Heap} (hwf : h0.wf)
    (hboxes : ∀ a box, h0.lookupClo a = some box → CapEnvBounded h0.nextCloAddr box.env)
    (fnId : FuncId) (capEnv : CaptureEnv) :
    HeapRel h0.nextCloAddr fnId capEnv 1 (h0.allocClosure fnId capEnv).2 h0 := by
  refine
    { data_eq := rfl
      nextData_eq := rfl
      dataAllocs_eq := rfl
      cloAllocs_succ := rfl
      nextClo_succ := rfl
      a0_lt := Nat.lt_succ_self h0.nextCloAddr
      elided_box := Heap.lookupClo_allocClosure_same h0 fnId capEnv
      other_clo := ?_
      wf1 := Heap.wf_allocClosure hwf fnId capEnv
      wf2 := hwf }
  intro a a' hsh
  have hne : a ≠ h0.nextCloAddr := shiftAddr_ne_self hsh
  rw [Heap.lookupClo_allocClosure_ne h0 fnId capEnv hne]
  by_cases hlt : a < h0.nextCloAddr
  · rw [shiftAddr_lt hlt] at hsh
    cases hsh
    cases hlook : h0.lookupClo a with
    | none => trivial
    | some box =>
      exact ⟨rfl, CapEnvRel.of_bounded (hboxes a box hlook), rfl⟩
  · have hgt : h0.nextCloAddr < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
    rw [shiftAddr_gt hgt] at hsh
    cases hsh
    have h1 : h0.lookupClo a = none := hwf a (Nat.le_of_lt hgt)
    have h2 : h0.lookupClo (a - 1) = none := hwf (a - 1) (Nat.le_sub_one_of_lt hgt)
    rw [h1, h2]
    trivial

/-- Updating a non-`c`, non-`capVar` register preserves `RegRel`. -/
theorem RegRel.set_other {a0 : Nat} {c : VarId} {capVar : Option VarId} {capEnv1 : CaptureEnv}
    {rf1 rf2 : RegFile} (hr : RegRel a0 c capVar capEnv1 rf1 rf2)
    {dst : VarId} (hnc : dst ≠ c) (hncap : varInOpt dst capVar = false)
    {v1 v2 : Val} (hv : ValRel a0 v1 v2) :
    RegRel a0 c capVar capEnv1 (regSet rf1 dst v1) (regSet rf2 dst v2) := by
  refine
    { c_bound := by rw [regGet_set_ne rf1 hnc v1]; exact hr.c_bound
      other_regs := ?_
      cap_sync := ?_ }
  · intro v hvnc
    by_cases hvd : dst = v
    · subst hvd
      rw [regGet_set_same, regGet_set_same]
      exact hv
    · rw [regGet_set_ne rf1 hvd, regGet_set_ne rf2 hvd]
      exact hr.other_regs v hvnc
  · cases capVar with
    | none =>
      cases capEnv1 with
      | zeroCapture => trivial
      | singleCapture _ => exact hr.cap_sync
    | some cv =>
      cases capEnv1 with
      | zeroCapture => exact hr.cap_sync
      | singleCapture cv1 =>
        have hnd : dst ≠ cv := by
          simp [varInOpt] at hncap
          exact fun h => hncap h.symm
        obtain ⟨cv2, hget, hrel⟩ := hr.cap_sync
        refine ⟨cv2, ?_, hrel⟩
        rw [regGet_set_ne rf2 hnd v2]
        exact hget

/-- `regGetMany` preserves `ValListRel` when no argument is `c`. -/
theorem regGetMany_rel {a0 : Nat} {c : VarId} {capVar : Option VarId} {capEnv1 : CaptureEnv}
    {rf1 rf2 : RegFile} (hr : RegRel a0 c capVar capEnv1 rf1 rf2)
    {args : List VarId} (hnc : varInList c args = false) :
    OptRel (ValListRel a0) (regGetMany rf1 args) (regGetMany rf2 args) := by
  induction args with
  | nil => simp [regGetMany, OptRel, ValListRel]
  | cons x xs ih =>
    simp [varInList] at hnc
    obtain ⟨hxne, hxs⟩ := hnc
    have hxrel := hr.other_regs x hxne
    have ihrel := ih hxs
    unfold regGetMany
    cases h1 : regGet rf1 x <;> cases h2 : regGet rf2 x <;>
      simp [h1, h2, OptRel] at hxrel ⊢
    cases hm1 : regGetMany rf1 xs <;> cases hm2 : regGetMany rf2 xs <;>
      simp [hm1, hm2, OptRel] at ihrel ⊢
    exact ⟨hxrel, ihrel⟩

/-- `Heap.allocData` preserves `HeapRel` identically. -/
theorem HeapRel.allocData_pres {a0 : Nat} {fnId : FuncId} {capEnv1 : CaptureEnv} {rc0 : Nat}
    {h1 h2 : Heap} (hh : HeapRel a0 fnId capEnv1 rc0 h1 h2) (payload : Int) :
    (h1.allocData payload).1 = (h2.allocData payload).1 ∧
    HeapRel a0 fnId capEnv1 rc0 (h1.allocData payload).2 (h2.allocData payload).2 := by
  constructor
  · simp [Heap.allocData, hh.nextData_eq]
  · refine
      { data_eq := by simp [Heap.allocData, hh.data_eq, hh.nextData_eq]
        nextData_eq := by simp [Heap.allocData, hh.nextData_eq]
        dataAllocs_eq := by simp [Heap.allocData, hh.dataAllocs_eq]
        cloAllocs_succ := hh.cloAllocs_succ
        nextClo_succ := hh.nextClo_succ
        a0_lt := hh.a0_lt
        elided_box := hh.elided_box
        other_clo := hh.other_clo
        wf1 := Heap.wf_allocData hh.wf1 payload
        wf2 := Heap.wf_allocData hh.wf2 payload }

/-- `Heap.allocClosure` (for a secondary closure in the body) preserves `HeapRel` and
    relates the newly allocated addresses via `shiftAddr a0`. -/
theorem HeapRel.allocClosure_pres {a0 : Nat} {fnId : FuncId} {capEnv1 : CaptureEnv} {rc0 : Nat}
    {h1 h2 : Heap} (hh : HeapRel a0 fnId capEnv1 rc0 h1 h2)
    (fn2 : FuncId) {env1 env2 : CaptureEnv} (henv : CapEnvRel a0 env1 env2) :
    ValRel a0 (.vClosure (h1.allocClosure fn2 env1).1) (.vClosure (h2.allocClosure fn2 env2).1) ∧
    HeapRel a0 fnId capEnv1 rc0 (h1.allocClosure fn2 env1).2 (h2.allocClosure fn2 env2).2 := by
  have ha0_lt : a0 < h1.nextCloAddr := hh.a0_lt
  have hnext : h1.nextCloAddr = h2.nextCloAddr + 1 := hh.nextClo_succ
  have hsub : h1.nextCloAddr - 1 = h2.nextCloAddr := by
    rw [hnext]; exact Nat.add_sub_cancel h2.nextCloAddr 1
  constructor
  · simp only [Heap.allocClosure, ValRel]
    rw [shiftAddr_gt ha0_lt, hsub]
  · refine
      { data_eq := hh.data_eq
        nextData_eq := hh.nextData_eq
        dataAllocs_eq := hh.dataAllocs_eq
        cloAllocs_succ := by simp [Heap.allocClosure, hh.cloAllocs_succ]
        nextClo_succ := by simp [Heap.allocClosure, hh.nextClo_succ]
        a0_lt := Nat.lt_trans ha0_lt (Nat.lt_succ_self h1.nextCloAddr)
        elided_box := by
          rw [Heap.lookupClo_allocClosure_ne h1 fn2 env1 (Nat.ne_of_lt ha0_lt)]
          exact hh.elided_box
        other_clo := ?_
        wf1 := Heap.wf_allocClosure hh.wf1 fn2 env1
        wf2 := Heap.wf_allocClosure hh.wf2 fn2 env2 }
    intro a a' hsh
    by_cases ha1 : a = h1.nextCloAddr
    · subst ha1
      rw [shiftAddr_gt ha0_lt, hsub] at hsh
      cases hsh
      rw [Heap.lookupClo_allocClosure_same, Heap.lookupClo_allocClosure_same]
      exact ⟨rfl, henv, rfl⟩
    · rw [Heap.lookupClo_allocClosure_ne h1 fn2 env1 ha1]
      have ha'ne : a' ≠ h2.nextCloAddr := by
        intro heq
        subst heq
        have hsh1 : shiftAddr a0 h1.nextCloAddr = some h2.nextCloAddr := by
          rw [shiftAddr_gt ha0_lt, hsub]
        exact ha1 (shiftAddr_inj hsh hsh1)
      rw [Heap.lookupClo_allocClosure_ne h2 fn2 env2 ha'ne]
      exact hh.other_clo a a' hsh

/-- Dropping the elided closure `a0` in `h1` while doing nothing in `h2` preserves `HeapRel`
    with updated `rc0 - 1`. -/
theorem HeapRel.rcDrop_elided {a0 : Nat} {fnId : FuncId} {capEnv1 : CaptureEnv} {rc0 : Nat}
    {h1 h2 : Heap} (hh : HeapRel a0 fnId capEnv1 rc0 h1 h2) :
    HeapRel a0 fnId capEnv1 (rc0 - 1) (h1.rcDropClo a0) h2 := by
  refine
    { data_eq := by rw [Heap.rcDropClo_data]; exact hh.data_eq
      nextData_eq := by rw [Heap.rcDropClo_nextDataAddr]; exact hh.nextData_eq
      dataAllocs_eq := by rw [Heap.rcDropClo_dataAllocs]; exact hh.dataAllocs_eq
      cloAllocs_succ := by rw [Heap.rcDropClo_closureAllocs]; exact hh.cloAllocs_succ
      nextClo_succ := by rw [Heap.rcDropClo_nextCloAddr]; exact hh.nextClo_succ
      a0_lt := by rw [Heap.rcDropClo_nextCloAddr]; exact hh.a0_lt
      elided_box := Heap.lookupClo_rcDropClo_same h1 a0 _ hh.elided_box
      other_clo := ?_
      wf1 := Heap.wf_rcDropClo hh.wf1 a0
      wf2 := hh.wf2 }
  intro a a' hsh
  have hne : a ≠ a0 := shiftAddr_ne_self hsh
  rw [Heap.lookupClo_rcDropClo_ne h1 (Ne.symm hne)]
  exact hh.other_clo a a' hsh

/-- Dropping a non-elided closure (`a1 ≠ a0`) in both heaps preserves `HeapRel`. -/
theorem HeapRel.rcDrop_other_clo {a0 : Nat} {fnId : FuncId} {capEnv1 : CaptureEnv} {rc0 : Nat}
    {h1 h2 : Heap} (hh : HeapRel a0 fnId capEnv1 rc0 h1 h2)
    {a1 a2 : Nat} (hshift : shiftAddr a0 a1 = some a2) :
    HeapRel a0 fnId capEnv1 rc0 (h1.rcDropClo a1) (h2.rcDropClo a2) := by
  have ha1ne : a1 ≠ a0 := shiftAddr_ne_self hshift
  have hrel12 := hh.other_clo a1 a2 hshift
  refine
    { data_eq := by rw [Heap.rcDropClo_data, Heap.rcDropClo_data]; exact hh.data_eq
      nextData_eq := by rw [Heap.rcDropClo_nextDataAddr, Heap.rcDropClo_nextDataAddr]; exact hh.nextData_eq
      dataAllocs_eq := by rw [Heap.rcDropClo_dataAllocs, Heap.rcDropClo_dataAllocs]; exact hh.dataAllocs_eq
      cloAllocs_succ := by rw [Heap.rcDropClo_closureAllocs, Heap.rcDropClo_closureAllocs]; exact hh.cloAllocs_succ
      nextClo_succ := by rw [Heap.rcDropClo_nextCloAddr, Heap.rcDropClo_nextCloAddr]; exact hh.nextClo_succ
      a0_lt := by rw [Heap.rcDropClo_nextCloAddr]; exact hh.a0_lt
      elided_box := by rw [Heap.lookupClo_rcDropClo_ne h1 ha1ne]; exact hh.elided_box
      other_clo := ?_
      wf1 := Heap.wf_rcDropClo hh.wf1 a1
      wf2 := Heap.wf_rcDropClo hh.wf2 a2 }
  intro a a' hsh
  by_cases haa1 : a = a1
  · subst haa1
    rw [hshift] at hsh
    cases hsh
    cases hl1 : h1.lookupClo a <;> cases hl2 : h2.lookupClo a2 <;>
      simp [hl1, hl2, OptRel] at hrel12 ⊢
    · unfold Heap.rcDropClo
      rw [hl1, hl2]
      simp [hl1, hl2]
    · rw [Heap.lookupClo_rcDropClo_same h1 a _ hl1,
          Heap.lookupClo_rcDropClo_same h2 a2 _ hl2]
      obtain ⟨hfn, henv, hrc⟩ := hrel12
      exact ⟨hfn, henv, by simp [hrc]⟩
  · have ha'ne : a2 ≠ a' := by
      intro heq; subst heq; exact haa1 (shiftAddr_inj hsh hshift)
    rw [Heap.lookupClo_rcDropClo_ne h1 (Ne.symm haa1),
        Heap.lookupClo_rcDropClo_ne h2 ha'ne]
    exact hh.other_clo a a' hsh

/-- Dropping a data object in both heaps preserves `HeapRel`. -/
theorem HeapRel.rcDrop_data {a0 : Nat} {fnId : FuncId} {capEnv1 : CaptureEnv} {rc0 : Nat}
    {h1 h2 : Heap} (hh : HeapRel a0 fnId capEnv1 rc0 h1 h2) (d : Addr) :
    HeapRel a0 fnId capEnv1 rc0 (h1.rcDropData d) (h2.rcDropData d) := by
  have hdl : h1.lookupData d = h2.lookupData d := by
    simp [Heap.lookupData, hh.data_eq]
  unfold Heap.rcDropData
  rw [hdl]
  cases h2.lookupData d with
  | none => exact hh
  | some box =>
    exact
      { data_eq := by simp [hh.data_eq]
        nextData_eq := hh.nextData_eq
        dataAllocs_eq := hh.dataAllocs_eq
        cloAllocs_succ := hh.cloAllocs_succ
        nextClo_succ := hh.nextClo_succ
        a0_lt := hh.a0_lt
        elided_box := hh.elided_box
        other_clo := hh.other_clo
        wf1 := hh.wf1
        wf2 := hh.wf2 }

/-- Clobbering slot-0 of a non-elided closure in both heaps preserves `HeapRel`. -/
theorem HeapRel.clobberFn_other {a0 : Nat} {fnId : FuncId} {capEnv1 : CaptureEnv} {rc0 : Nat}
    {h1 h2 : Heap} (hh : HeapRel a0 fnId capEnv1 rc0 h1 h2)
    {a1 a2 : Nat} (hshift : shiftAddr a0 a1 = some a2) (newFn : FuncId) :
    HeapRel a0 fnId capEnv1 rc0 (h1.clobberCloFn a1 newFn) (h2.clobberCloFn a2 newFn) := by
  have ha1ne : a1 ≠ a0 := shiftAddr_ne_self hshift
  have hrel12 := hh.other_clo a1 a2 hshift
  refine
    { data_eq := by rw [Heap.clobberCloFn_data, Heap.clobberCloFn_data]; exact hh.data_eq
      nextData_eq := by rw [Heap.clobberCloFn_nextDataAddr, Heap.clobberCloFn_nextDataAddr]; exact hh.nextData_eq
      dataAllocs_eq := by rw [Heap.clobberCloFn_dataAllocs, Heap.clobberCloFn_dataAllocs]; exact hh.dataAllocs_eq
      cloAllocs_succ := by rw [Heap.clobberCloFn_closureAllocs, Heap.clobberCloFn_closureAllocs]; exact hh.cloAllocs_succ
      nextClo_succ := by rw [Heap.clobberCloFn_nextCloAddr, Heap.clobberCloFn_nextCloAddr]; exact hh.nextClo_succ
      a0_lt := by rw [Heap.clobberCloFn_nextCloAddr]; exact hh.a0_lt
      elided_box := by rw [Heap.lookupClo_clobberCloFn_ne h1 newFn ha1ne]; exact hh.elided_box
      other_clo := ?_
      wf1 := Heap.wf_clobberCloFn hh.wf1 a1 newFn
      wf2 := Heap.wf_clobberCloFn hh.wf2 a2 newFn }
  intro a a' hsh
  by_cases haa1 : a = a1
  · subst haa1
    rw [hshift] at hsh
    cases hsh
    cases hl1 : h1.lookupClo a <;> cases hl2 : h2.lookupClo a2 <;>
      simp [hl1, hl2, OptRel] at hrel12 ⊢
    · unfold Heap.clobberCloFn
      rw [hl1, hl2]
      simp [hl1, hl2]
    · rw [Heap.lookupClo_clobberCloFn_same h1 a newFn _ hl1,
          Heap.lookupClo_clobberCloFn_same h2 a2 newFn _ hl2]
      obtain ⟨_, henv, hrc⟩ := hrel12
      exact ⟨rfl, henv, hrc⟩
  · have ha'ne : a2 ≠ a' := by
      intro heq; subst heq; exact haa1 (shiftAddr_inj hsh hshift)
    rw [Heap.lookupClo_clobberCloFn_ne h1 newFn (Ne.symm haa1),
        Heap.lookupClo_clobberCloFn_ne h2 newFn ha'ne]
    exact hh.other_clo a a' hsh

/-- Clobbering slot-1 of a non-elided closure in both heaps preserves `HeapRel`. -/
theorem HeapRel.clobberEnv_other {a0 : Nat} {fnId : FuncId} {capEnv1 : CaptureEnv} {rc0 : Nat}
    {h1 h2 : Heap} (hh : HeapRel a0 fnId capEnv1 rc0 h1 h2)
    {a1 a2 : Nat} (hshift : shiftAddr a0 a1 = some a2)
    {e1 e2 : CaptureEnv} (he : CapEnvRel a0 e1 e2) :
    HeapRel a0 fnId capEnv1 rc0 (h1.clobberCloEnv a1 e1) (h2.clobberCloEnv a2 e2) := by
  have ha1ne : a1 ≠ a0 := shiftAddr_ne_self hshift
  have hrel12 := hh.other_clo a1 a2 hshift
  refine
    { data_eq := by rw [Heap.clobberCloEnv_data, Heap.clobberCloEnv_data]; exact hh.data_eq
      nextData_eq := by rw [Heap.clobberCloEnv_nextDataAddr, Heap.clobberCloEnv_nextDataAddr]; exact hh.nextData_eq
      dataAllocs_eq := by rw [Heap.clobberCloEnv_dataAllocs, Heap.clobberCloEnv_dataAllocs]; exact hh.dataAllocs_eq
      cloAllocs_succ := by rw [Heap.clobberCloEnv_closureAllocs, Heap.clobberCloEnv_closureAllocs]; exact hh.cloAllocs_succ
      nextClo_succ := by rw [Heap.clobberCloEnv_nextCloAddr, Heap.clobberCloEnv_nextCloAddr]; exact hh.nextClo_succ
      a0_lt := by rw [Heap.clobberCloEnv_nextCloAddr]; exact hh.a0_lt
      elided_box := by rw [Heap.lookupClo_clobberCloEnv_ne h1 e1 ha1ne]; exact hh.elided_box
      other_clo := ?_
      wf1 := Heap.wf_clobberCloEnv hh.wf1 a1 e1
      wf2 := Heap.wf_clobberCloEnv hh.wf2 a2 e2 }
  intro a a' hsh
  by_cases haa1 : a = a1
  · subst haa1
    rw [hshift] at hsh
    cases hsh
    cases hl1 : h1.lookupClo a <;> cases hl2 : h2.lookupClo a2 <;>
      simp [hl1, hl2, OptRel] at hrel12 ⊢
    · unfold Heap.clobberCloEnv
      rw [hl1, hl2]
      simp [hl1, hl2]
    · rw [Heap.lookupClo_clobberCloEnv_same h1 a e1 _ hl1,
          Heap.lookupClo_clobberCloEnv_same h2 a2 e2 _ hl2]
      obtain ⟨hfn, _, hrc⟩ := hrel12
      exact ⟨hfn, he, hrc⟩
  · have ha'ne : a2 ≠ a' := by
      intro heq; subst heq; exact haa1 (shiftAddr_inj hsh hshift)
    rw [Heap.lookupClo_clobberCloEnv_ne h1 e1 (Ne.symm haa1),
        Heap.lookupClo_clobberCloEnv_ne h2 e2 ha'ne]
    exact hh.other_clo a a' hsh

/-- Execution result relation: identical trap codes, or related return/escape values
    with `h1.closureAllocs = h2.closureAllocs + 1` and identical `data` heap. -/
def ExecResultRel (a0 : Nat) (fnId : FuncId) (capEnv1 : CaptureEnv) :
    ExecResult → ExecResult → Prop
  | .ok v1 h1, .ok v2 h2 =>
    ValRel a0 v1 v2 ∧ ∃ rc0, HeapRel a0 fnId capEnv1 rc0 h1 h2
  | .escaped v1 h1, .escaped v2 h2 =>
    ValRel a0 v1 v2 ∧ ∃ rc0, HeapRel a0 fnId capEnv1 rc0 h1 h2
  | .trap c1, .trap c2 => c1 = c2
  | _, _ => False

/-! ============================================================================
    Part 5: Main Soundness, Preservation & Exact Allocation-Elimination Theorems
    ============================================================================ -/

/-- Helper extracting per-instruction capture-var non-definition and tail preservation. -/
theorem bodyCapUnreassigned_cons {capVar : Option VarId} {ins : Instr} {rest : List Instr}
    (h : bodyCapUnreassigned capVar (ins :: rest) = true) :
    (∀ dst, instrDefines dst ins = true → varInOpt dst capVar = false) ∧
    bodyCapUnreassigned capVar rest = true := by
  cases capVar with
  | none =>
    exact ⟨fun _ _ => rfl, by cases rest <;> rfl⟩
  | some cv =>
    simp [bodyCapUnreassigned] at h
    obtain ⟨hnd, hrest⟩ := h
    refine ⟨?_, hrest⟩
    intro dst hdef
    simp [varInOpt]
    intro heq
    subst heq
    rw [hdef] at hnd
    cases hnd

/-- Core inductive bisimulation theorem for `devirtBody`:
    for any body satisfying the static guard (`bodyClosureSafe`, `bodyCapUnreassigned`,
    `bodyNoCallAfterDrop`) and any `CalleeRespectsElision` table, executing `body`
    with the heap-allocated closure box at `a0` produces the exact same observable
    result as executing `devirtBody c fnId capVar body` without that closure box,
    while eliminating 1 closure heap allocation. -/
theorem devirtBody_sound
    (ct : CalleeTable) (hct : CalleeRespectsElision ct)
    (a0 : Nat) (c : VarId) (fnId : FuncId) (capVar : Option VarId) (capEnv1 : CaptureEnv)
    (body : List Instr) :
    ∀ (dropped : Bool) (rc0 : Nat) (rf1 rf2 : RegFile) (h1 h2 : Heap),
      (dropped = false → rc0 > 0) →
      bodyClosureSafe c body = true →
      bodyCapUnreassigned capVar body = true →
      bodyNoCallAfterDrop c dropped body = true →
      RegRel a0 c capVar capEnv1 rf1 rf2 →
      HeapRel a0 fnId capEnv1 rc0 h1 h2 →
      ExecResultRel a0 fnId capEnv1
        (execBlock ct rf1 h1 body)
        (execBlock ct rf2 h2 (devirtBody c fnId capVar body)) := by
  induction body with
  | nil =>
    intro dropped rc0 rf1 rf2 h1 h2 _ _ _ _ _ _
    simp [devirtBody, execBlock, ExecResultRel]
  | cons ins rest ih =>
    intro dropped rc0 rf1 rf2 h1 h2 hlive hsafe hcap hnodrop hreg hheap
    simp [bodyClosureSafe] at hsafe
    obtain ⟨hins_safe, hrest_safe⟩ := hsafe
    obtain ⟨hncap_dst, hrest_cap⟩ := bodyCapUnreassigned_cons hcap
    cases ins with
    | irConst dst n =>
      have hdst_nc : dst ≠ c := by
        simp [instrSafeForClosure] at hins_safe; exact hins_safe
      have hdst_ncap : varInOpt dst capVar = false := hncap_dst dst (by simp [instrDefines])
      simp [devirtBody, execBlock]
      exact ih dropped rc0 _ _ h1 h2 hlive hrest_safe hrest_cap hnodrop
        (hreg.set_other hdst_nc hdst_ncap rfl) hheap

    | irAdd dst lhs rhs =>
      simp [instrSafeForClosure] at hins_safe
      obtain ⟨⟨hdst_nc, hlhs_nc⟩, hrhs_nc⟩ := hins_safe
      have hdst_ncap : varInOpt dst capVar = false := hncap_dst dst (by simp [instrDefines])
      have hl := hreg.other_regs lhs hlhs_nc
      have hr := hreg.other_regs rhs hrhs_nc
      simp [devirtBody, execBlock]
      cases hgl1 : regGet rf1 lhs <;> cases hgl2 : regGet rf2 lhs <;>
        simp [hgl1, hgl2, OptRel] at hl ⊢
      · rfl
      · rename_i v1 v2
        cases hgr1 : regGet rf1 rhs <;> cases hgr2 : regGet rf2 rhs <;>
          simp [hgr1, hgr2, OptRel] at hr ⊢
        · cases v1 <;> cases v2 <;> simp [ValRel] at hl ⊢ <;> rfl
        · rename_i w1 w2
          cases v1 <;> cases v2 <;> simp [ValRel] at hl ⊢
          · subst hl
            cases w1 <;> cases w2 <;> simp [ValRel] at hr ⊢
            · subst hr
              exact ih dropped rc0 _ _ h1 h2 hlive hrest_safe hrest_cap hnodrop
                (hreg.set_other hdst_nc hdst_ncap rfl) hheap
            · rfl
            · rfl
            · rfl
            · rfl
          · cases w1 <;> cases w2 <;> simp [ValRel] at hr ⊢ <;> rfl
          · cases w1 <;> cases w2 <;> simp [ValRel] at hr ⊢ <;> rfl
          · cases w1 <;> cases w2 <;> simp [ValRel] at hr ⊢ <;> rfl
          · cases w1 <;> cases w2 <;> simp [ValRel] at hr ⊢ <;> rfl

    | irAllocData dst src =>
      simp [instrSafeForClosure] at hins_safe
      obtain ⟨hdst_nc, hsrc_nc⟩ := hins_safe
      have hdst_ncap : varInOpt dst capVar = false := hncap_dst dst (by simp [instrDefines])
      have hs := hreg.other_regs src hsrc_nc
      simp [devirtBody, execBlock]
      cases hg1 : regGet rf1 src <;> cases hg2 : regGet rf2 src <;>
        simp [hg1, hg2, OptRel] at hs ⊢
      · rfl
      · rename_i v1 v2
        cases v1 <;> cases v2 <;> simp [ValRel] at hs ⊢
        · subst hs
          obtain ⟨haeq, hh'⟩ := hheap.allocData_pres _
          exact ih dropped rc0 _ _ _ _ hlive hrest_safe hrest_cap hnodrop
            (hreg.set_other hdst_nc hdst_ncap haeq) hh'
        · rfl
        · rfl
        · rfl
        · rfl

    | irClosureNew dst fn2 cap2 =>
      simp [instrSafeForClosure] at hins_safe
      obtain ⟨hdst_nc, hcap2_nc⟩ := hins_safe
      have hdst_ncap : varInOpt dst capVar = false := hncap_dst dst (by simp [instrDefines])
      simp [devirtBody, execBlock]
      cases cap2 with
      | none =>
        simp [resolveCapEnv]
        obtain ⟨hval, hh'⟩ := hheap.allocClosure_pres fn2 (env1 := .zeroCapture) (env2 := .zeroCapture) trivial
        exact ih dropped rc0 _ _ _ _ hlive hrest_safe hrest_cap hnodrop
          (hreg.set_other hdst_nc hdst_ncap hval) hh'
      | some cv2 =>
        have hcv2_nc : cv2 ≠ c := by
          simp [varInOpt] at hcap2_nc
          exact hcap2_nc
        have hcv2_rel := hreg.other_regs cv2 hcv2_nc
        simp [resolveCapEnv]
        cases hg1 : regGet rf1 cv2 <;> cases hg2 : regGet rf2 cv2 <;>
          simp [hg1, hg2, OptRel] at hcv2_rel ⊢
        · rfl
        · rename_i v1 v2
          obtain ⟨hval, hh'⟩ := hheap.allocClosure_pres fn2
            (env1 := .singleCapture v1) (env2 := .singleCapture v2) hcv2_rel
          exact ih dropped rc0 _ _ _ _ hlive hrest_safe hrest_cap hnodrop
            (hreg.set_other hdst_nc hdst_ncap hval) hh'

    | irCallIndirect dst cloVar args =>
      simp [instrSafeForClosure] at hins_safe
      obtain ⟨hdst_nc, hargs_nc⟩ := hins_safe
      have hdst_ncap : varInOpt dst capVar = false := hncap_dst dst (by simp [instrDefines])
      have hargs_rel := regGetMany_rel hreg hargs_nc
      by_cases hclo : cloVar = c
      · -- Devirtualized call site: `IR_CALL_INDIRECT dst c args` → `IR_CALL dst fnId capVar args`
        subst hclo
        have hnot_dropped : dropped = false := by
          cases dropped with
          | false => rfl
          | true => simp [bodyNoCallAfterDrop] at hnodrop
        have hrc_pos : rc0 > 0 := hlive hnot_dropped
        have hrest_nodrop : bodyNoCallAfterDrop cloVar false rest = true := by
          simp [bodyNoCallAfterDrop, hnot_dropped] at hnodrop
          exact hnodrop
        have hres2 : ∃ env2, resolveCapEnv rf2 capVar = some env2 ∧ CapEnvRel a0 capEnv1 env2 := by
          cases capVar with
          | none =>
            cases capEnv1 with
            | zeroCapture => exact ⟨.zeroCapture, rfl, trivial⟩
            | singleCapture _ => exact False.elim hreg.cap_sync
          | some cv =>
            cases capEnv1 with
            | zeroCapture => exact False.elim hreg.cap_sync
            | singleCapture v1 =>
              obtain ⟨v2, hget2, hvrel⟩ := hreg.cap_sync
              exact ⟨.singleCapture v2, by simp [resolveCapEnv, hget2], hvrel⟩
        obtain ⟨env2, hresolve2, henvrel⟩ := hres2
        simp [devirtBody, execBlock, hreg.c_bound, hresolve2]
        cases hm1 : regGetMany rf1 args <;> cases hm2 : regGetMany rf2 args <;>
          simp [hm1, hm2, OptRel] at hargs_rel ⊢
        · rfl
        · rename_i av1 av2
          simp [hheap.elided_box, hrc_pos]
          have hcall := hct a0 fnId capEnv1 rc0 h1 h2 fnId capEnv1 env2 av1 av2
            hheap henvrel hargs_rel
          cases hc1 : ct fnId capEnv1 av1 h1 <;> cases hc2 : ct fnId env2 av2 h2 <;>
            simp [hc1, hc2] at hcall ⊢
          · rfl
          · rename_i p1 p2
            obtain ⟨hrv, hh'⟩ := hcall
            exact ih false rc0 _ _ p1.2 p2.2 (fun _ => hrc_pos)
              hrest_safe hrest_cap hrest_nodrop
              (hreg.set_other hdst_nc hdst_ncap hrv) hh'
      · -- Unrelated indirect call site (`cloVar ≠ c`): kept intact
        have hclo_beq : (cloVar == c) = false := beq_false_of_ne hclo
        have hrest_nodrop : bodyNoCallAfterDrop c dropped rest = true := by
          simp [bodyNoCallAfterDrop, hclo_beq] at hnodrop
          exact hnodrop
        have hclo_rel := hreg.other_regs cloVar hclo
        simp [devirtBody, hclo_beq, execBlock]
        cases hg1 : regGet rf1 cloVar <;> cases hg2 : regGet rf2 cloVar <;>
          simp [hg1, hg2, OptRel] at hclo_rel ⊢
        · rfl
        · rename_i v1 v2
          cases hm1 : regGetMany rf1 args <;> cases hm2 : regGetMany rf2 args <;>
            simp [hm1, hm2, OptRel] at hargs_rel ⊢
          · cases v1 <;> cases v2 <;> simp [ValRel] at hclo_rel ⊢ <;> rfl
          · rename_i av1 av2
            cases v1 <;> cases v2 <;> simp [ValRel] at hclo_rel ⊢
            · rfl
            · rfl
            · rfl
            · rfl
            · rename_i a1 a2
              have hbox_rel := hheap.other_clo a1 a2 hclo_rel
              cases hl1 : h1.lookupClo a1 <;> cases hl2 : h2.lookupClo a2 <;>
                simp [hl1, hl2, OptRel] at hbox_rel ⊢
              · rfl
              · rename_i b1 b2
                obtain ⟨hbfn, hbenv, hbrc⟩ := hbox_rel
                rw [hbrc]
                by_cases hpos : b2.rc > 0
                · simp [hpos]
                  rw [hbfn]
                  have hcall := hct a0 fnId capEnv1 rc0 h1 h2 b2.fnId b1.env b2.env av1 av2
                    hheap hbenv hargs_rel
                  cases hc1 : ct b2.fnId b1.env av1 h1 <;> cases hc2 : ct b2.fnId b2.env av2 h2 <;>
                    simp [hc1, hc2] at hcall ⊢
                  · rfl
                  · rename_i p1 p2
                    obtain ⟨hrv, hh'⟩ := hcall
                    exact ih dropped rc0 _ _ p1.2 p2.2 hlive hrest_safe hrest_cap hrest_nodrop
                      (hreg.set_other hdst_nc hdst_ncap hrv) hh'
                · simp [hpos, ExecResultRel]

    | irCallDirect dst fn2 cap2 args =>
      simp [instrSafeForClosure] at hins_safe
      obtain ⟨⟨hdst_nc, hcap2_nc⟩, hargs_nc⟩ := hins_safe
      have hdst_ncap : varInOpt dst capVar = false := hncap_dst dst (by simp [instrDefines])
      have hargs_rel := regGetMany_rel hreg hargs_nc
      have hcap2_rel : OptRel (CapEnvRel a0) (resolveCapEnv rf1 cap2) (resolveCapEnv rf2 cap2) := by
        cases cap2 with
        | none => simp [resolveCapEnv, OptRel, CapEnvRel]
        | some cv2 =>
          have hcv2_nc : cv2 ≠ c := by
            simp [varInOpt] at hcap2_nc; exact hcap2_nc
          have hrel := hreg.other_regs cv2 hcv2_nc
          simp [resolveCapEnv]
          cases hg1 : regGet rf1 cv2 <;> cases hg2 : regGet rf2 cv2 <;>
            simp [hg1, hg2, OptRel] at hrel ⊢
          exact hrel
      simp [devirtBody, execBlock]
      cases hr1 : resolveCapEnv rf1 cap2 <;> cases hr2 : resolveCapEnv rf2 cap2 <;>
        simp [hr1, hr2, OptRel] at hcap2_rel ⊢
      · rfl
      · rename_i e1 e2
        cases hm1 : regGetMany rf1 args <;> cases hm2 : regGetMany rf2 args <;>
          simp [hm1, hm2, OptRel] at hargs_rel ⊢
        · rfl
        · rename_i av1 av2
          have hcall := hct a0 fnId capEnv1 rc0 h1 h2 fn2 e1 e2 av1 av2
            hheap hcap2_rel hargs_rel
          cases hc1 : ct fn2 e1 av1 h1 <;> cases hc2 : ct fn2 e2 av2 h2 <;>
            simp [hc1, hc2] at hcall ⊢
          · rfl
          · rename_i p1 p2
            obtain ⟨hrv, hh'⟩ := hcall
            exact ih dropped rc0 _ _ p1.2 p2.2 hlive hrest_safe hrest_cap hnodrop
              (hreg.set_other hdst_nc hdst_ncap hrv) hh'

    | irRcDrop v =>
      by_cases hvc : v = c
      · -- Elided `s1_rc_drop c`
        subst hvc
        have hrest_nodrop : bodyNoCallAfterDrop v true rest = true := by
          simp [bodyNoCallAfterDrop] at hnodrop
          exact hnodrop
        simp [devirtBody, execBlock, hreg.c_bound]
        exact ih true (rc0 - 1) rf1 rf2 (h1.rcDropClo a0) h2
          (by intro h; cases h) hrest_safe hrest_cap hrest_nodrop hreg hheap.rcDrop_elided
      · -- Unrelated `s1_rc_drop v` (`v ≠ c`)
        have hv_beq : (v == c) = false := beq_false_of_ne hvc
        have hrest_nodrop : bodyNoCallAfterDrop c dropped rest = true := by
          simp [bodyNoCallAfterDrop, hv_beq] at hnodrop
          exact hnodrop
        have hv_rel := hreg.other_regs v hvc
        simp [devirtBody, hv_beq, execBlock]
        cases hg1 : regGet rf1 v <;> cases hg2 : regGet rf2 v <;>
          simp [hg1, hg2, OptRel] at hv_rel ⊢
        · rfl
        · rename_i val1 val2
          cases val1 <;> cases val2 <;> simp [ValRel] at hv_rel ⊢
          · exact ih dropped rc0 rf1 rf2 h1 h2 hlive hrest_safe hrest_cap hrest_nodrop hreg hheap
          · exact ih dropped rc0 rf1 rf2 h1 h2 hlive hrest_safe hrest_cap hrest_nodrop hreg hheap
          · exact ih dropped rc0 rf1 rf2 h1 h2 hlive hrest_safe hrest_cap hrest_nodrop hreg hheap
          · subst hv_rel
            exact ih dropped rc0 rf1 rf2 _ _ hlive hrest_safe hrest_cap hrest_nodrop hreg
              (hheap.rcDrop_data _)
          · exact ih dropped rc0 rf1 rf2 _ _ hlive hrest_safe hrest_cap hrest_nodrop hreg
              (hheap.rcDrop_other_clo hv_rel)

    | irEscape v =>
      have hv_nc : v ≠ c := by
        simp [instrSafeForClosure] at hins_safe; exact hins_safe
      have hv_rel := hreg.other_regs v hv_nc
      simp [devirtBody, execBlock]
      cases hg1 : regGet rf1 v <;> cases hg2 : regGet rf2 v <;>
        simp [hg1, hg2, OptRel] at hv_rel ⊢
      · rfl
      · exact ⟨hv_rel, rc0, hheap⟩

    | irClobberFn cloVar newFn =>
      have hclo_nc : cloVar ≠ c := by
        simp [instrSafeForClosure] at hins_safe; exact hins_safe
      have hclo_rel := hreg.other_regs cloVar hclo_nc
      simp [devirtBody, execBlock]
      cases hg1 : regGet rf1 cloVar <;> cases hg2 : regGet rf2 cloVar <;>
        simp [hg1, hg2, OptRel] at hclo_rel ⊢
      · rfl
      · rename_i v1 v2
        cases v1 <;> cases v2 <;> simp [ValRel] at hclo_rel ⊢
        · rfl
        · rfl
        · rfl
        · rfl
        · exact ih dropped rc0 rf1 rf2 _ _ hlive hrest_safe hrest_cap hnodrop hreg
            (hheap.clobberFn_other hclo_rel newFn)

    | irClobberEnv cloVar newCapVar =>
      simp [instrSafeForClosure] at hins_safe
      obtain ⟨hclo_nc, hncap_nc⟩ := hins_safe
      have hclo_rel := hreg.other_regs cloVar hclo_nc
      have hcap_rel := hreg.other_regs newCapVar hncap_nc
      simp [devirtBody, execBlock]
      cases hg1 : regGet rf1 cloVar <;> cases hg2 : regGet rf2 cloVar <;>
        simp [hg1, hg2, OptRel] at hclo_rel ⊢
      · rfl
      · rename_i v1 v2
        cases hc1 : regGet rf1 newCapVar <;> cases hc2 : regGet rf2 newCapVar <;>
          simp [hc1, hc2, OptRel] at hcap_rel ⊢
        · cases v1 <;> cases v2 <;> simp [ValRel] at hclo_rel ⊢ <;> rfl
        · rename_i w1 w2
          cases v1 <;> cases v2 <;> simp [ValRel] at hclo_rel ⊢
          · rfl
          · rfl
          · rfl
          · rfl
          · exact ih dropped rc0 rf1 rf2 _ _ hlive hrest_safe hrest_cap hnodrop hreg
              (hheap.clobberEnv_other hclo_rel hcap_rel)

    | irPtrEq dst lhs rhs =>
      simp [instrSafeForClosure] at hins_safe
      obtain ⟨⟨hdst_nc, hlhs_nc⟩, hrhs_nc⟩ := hins_safe
      have hdst_ncap : varInOpt dst capVar = false := hncap_dst dst (by simp [instrDefines])
      have hl := hreg.other_regs lhs hlhs_nc
      have hr := hreg.other_regs rhs hrhs_nc
      simp [devirtBody, execBlock]
      cases hgl1 : regGet rf1 lhs <;> cases hgl2 : regGet rf2 lhs <;>
        simp [hgl1, hgl2, OptRel] at hl ⊢
      · rfl
      · rename_i v1 v2
        cases hgr1 : regGet rf1 rhs <;> cases hgr2 : regGet rf2 rhs <;>
          simp [hgr1, hgr2, OptRel] at hr ⊢
        · rfl
        · rename_i w1 w2
          have hdec : decide (v1 = w1) = decide (v2 = w2) := by
            have hiff := ValRel.decidable_eq_iff hl hr
            by_cases h : v1 = w1
            · have h' : v2 = w2 := hiff.mp h
              simp [h, h']
            · have h' : v2 ≠ w2 := fun heq => h (hiff.mpr heq)
              simp [h, h']
          exact ih dropped rc0 _ _ h1 h2 hlive hrest_safe hrest_cap hnodrop
            (hreg.set_other hdst_nc hdst_ncap hdec) hheap

    | irReturn v =>
      have hv_nc : v ≠ c := by
        simp [instrSafeForClosure] at hins_safe; exact hins_safe
      have hv_rel := hreg.other_regs v hv_nc
      simp [devirtBody, execBlock]
      cases hg1 : regGet rf1 v <;> cases hg2 : regGet rf2 v <;>
        simp [hg1, hg2, OptRel] at hv_rel ⊢
      · rfl
      · exact ⟨hv_rel, rc0, hheap⟩

/-- Register-file address bound: all closure addresses in `rf` are strictly below `bound`. -/
def RegBounded (bound : Nat) (rf : RegFile) : Prop :=
  ∀ v val, regGet rf v = some val → ValBounded bound val

/-- Heap closure-box address bound: all captured closure addresses in `h` are `< h.nextCloAddr`. -/
def HeapBoxesBounded (h : Heap) : Prop :=
  ∀ a box, h.lookupClo a = some box → CapEnvBounded h.nextCloAddr box.env

/-- Helper predicate for capture register sync. -/
def CapSyncAt (a0 : Nat) (rf2 : RegFile) (capVar : Option VarId) (capEnv1 : CaptureEnv) : Prop :=
  match capVar, capEnv1 with
  | none, .zeroCapture => True
  | some cv, .singleCapture v1 =>
    ∃ v2, regGet rf2 cv = some v2 ∧ ValRel a0 v1 v2
  | _, _ => False

/-- End-to-end single-site soundness theorem covering BOTH zero-capture (`capVar = none`)
    and single-capture (`capVar = some cv`) closure devirtualization:
    replacing `irClosureNew c fnId capVar :: body` with `devirtBody c fnId capVar body`
    preserves exact execution results (bit-identical scalar return values!) and reduces
    `closureAllocs` by exactly 1. -/
theorem devirt_block_sound
    (ct : CalleeTable) (hct : CalleeRespectsElision ct)
    (rf0 : RegFile) (h0 : Heap)
    (hwf : h0.wf) (hboxes : HeapBoxesBounded h0) (hrb : RegBounded h0.nextCloAddr rf0)
    (c : VarId) (fnId : FuncId) (capVar : Option VarId) (body : List Instr)
    (hguard : canDevirtClosure c capVar body = true)
    (hcap_bound : ∀ cv, capVar = some cv → ∃ v, regGet rf0 cv = some v) :
    ∃ capEnv1,
      resolveCapEnv rf0 capVar = some capEnv1 ∧
      ExecResultRel h0.nextCloAddr fnId capEnv1
        (execBlock ct rf0 h0 (.irClosureNew c fnId capVar :: body))
        (execBlock ct rf0 h0 (devirtBody c fnId capVar body)) := by
  simp [canDevirtClosure] at hguard
  obtain ⟨⟨⟨_, hsafe⟩, hcap_unre⟩, hnodrop⟩ := hguard
  have hres : ∃ capEnv1, resolveCapEnv rf0 capVar = some capEnv1 ∧
      CapSyncAt h0.nextCloAddr rf0 capVar capEnv1 := by
    cases capVar with
    | none => exact ⟨.zeroCapture, rfl, trivial⟩
    | some cv =>
      obtain ⟨v, hv⟩ := hcap_bound cv rfl
      refine ⟨.singleCapture v, by simp [resolveCapEnv, hv], v, hv, ?_⟩
      exact ValRel.of_bounded (hrb cv v hv)
  obtain ⟨capEnv1, hres_eq, hcap_sync⟩ := hres
  refine ⟨capEnv1, hres_eq, ?_⟩
  simp [execBlock, hres_eq]
  have hheap_init : HeapRel h0.nextCloAddr fnId capEnv1 1
      (h0.allocClosure fnId capEnv1).2 h0 :=
    HeapRel.of_initial_alloc hwf hboxes fnId capEnv1
  have hreg_init : RegRel h0.nextCloAddr c capVar capEnv1
      (regSet rf0 c (.vClosure h0.nextCloAddr)) rf0 := by
    refine
      { c_bound := regGet_set_same rf0 c _
        other_regs := ?_
        cap_sync := hcap_sync }
    intro v hne
    rw [regGet_set_ne rf0 (Ne.symm hne)]
    cases hg : regGet rf0 v with
    | none => trivial
    | some val => exact ValRel.of_bounded (hrb v val hg)
  exact devirtBody_sound ct hct h0.nextCloAddr c fnId capVar capEnv1 body
    false 1 _ rf0 _ h0 (fun _ => Nat.zero_lt_one) hsafe hcap_unre hnodrop hreg_init hheap_init

/-- Specialization 1: Zero-capture closure devirtualization soundness.
    When the original block returns a scalar `v1` with heap `h1`, the devirtualized
    block returns the EXACT SAME scalar `v1` with `h1.closureAllocs = h2.closureAllocs + 1`
    and identical `data` heap (`h1.data = h2.data`, `h1.dataAllocs = h2.dataAllocs`). -/
theorem zero_capture_devirt_sound
    (ct : CalleeTable) (hct : CalleeRespectsElision ct)
    (rf0 : RegFile) (h0 : Heap)
    (hwf : h0.wf) (hboxes : HeapBoxesBounded h0) (hrb : RegBounded h0.nextCloAddr rf0)
    (c : VarId) (fnId : FuncId) (body : List Instr)
    (hguard : canDevirtClosure c none body = true)
    {v1 : Val} {h1 : Heap} (hscalar : v1.isScalar = true)
    (horig : execBlock ct rf0 h0 (.irClosureNew c fnId none :: body) = .ok v1 h1) :
    ∃ h2,
      execBlock ct rf0 h0 (devirtBody c fnId none body) = .ok v1 h2 ∧
      h1.closureAllocs = h2.closureAllocs + 1 ∧
      h1.dataAllocs = h2.dataAllocs ∧
      h1.data = h2.data := by
  obtain ⟨capEnv1, _, hrel⟩ :=
    devirt_block_sound ct hct rf0 h0 hwf hboxes hrb c fnId none body hguard
      (by intro cv h; cases h)
  rw [horig] at hrel
  cases hopt : execBlock ct rf0 h0 (devirtBody c fnId none body) with
  | ok v2 h2 =>
    rw [hopt] at hrel
    obtain ⟨hvrel, rc0, hhrel⟩ := hrel
    have hveq : v1 = v2 := ValRel.scalar_eq hscalar hvrel
    subst hveq
    exact ⟨h2, rfl, hhrel.cloAllocs_succ, hhrel.dataAllocs_eq, hhrel.data_eq⟩
  | escaped _ _ => rw [hopt] at hrel; exact False.elim hrel
  | trap _ => rw [hopt] at hrel; exact False.elim hrel

/-- Specialization 2: Single-capture closure devirtualization soundness.
    Replaces `s1_closure_new(fnId, some cv)` + `IR_CALL_INDIRECT` with direct
    `IR_CALL(fnId, some cv, args)`, preserving bit-identical scalar return values
    and eliminating 1 closure heap allocation. -/
theorem single_capture_devirt_sound
    (ct : CalleeTable) (hct : CalleeRespectsElision ct)
    (rf0 : RegFile) (h0 : Heap)
    (hwf : h0.wf) (hboxes : HeapBoxesBounded h0) (hrb : RegBounded h0.nextCloAddr rf0)
    (c : VarId) (fnId : FuncId) (cv : VarId) (body : List Instr)
    (hguard : canDevirtClosure c (some cv) body = true)
    (hcv_bound : ∃ v, regGet rf0 cv = some v)
    {v1 : Val} {h1 : Heap} (hscalar : v1.isScalar = true)
    (horig : execBlock ct rf0 h0 (.irClosureNew c fnId (some cv) :: body) = .ok v1 h1) :
    ∃ h2,
      execBlock ct rf0 h0 (devirtBody c fnId (some cv) body) = .ok v1 h2 ∧
      h1.closureAllocs = h2.closureAllocs + 1 ∧
      h1.dataAllocs = h2.dataAllocs ∧
      h1.data = h2.data := by
  obtain ⟨capEnv1, _, hrel⟩ :=
    devirt_block_sound ct hct rf0 h0 hwf hboxes hrb c fnId (some cv) body hguard
      (by intro cv' h; cases h; exact hcv_bound)
  rw [horig] at hrel
  cases hopt : execBlock ct rf0 h0 (devirtBody c fnId (some cv) body) with
  | ok v2 h2 =>
    rw [hopt] at hrel
    obtain ⟨hvrel, rc0, hhrel⟩ := hrel
    have hveq : v1 = v2 := ValRel.scalar_eq hscalar hvrel
    subst hveq
    exact ⟨h2, rfl, hhrel.cloAllocs_succ, hhrel.dataAllocs_eq, hhrel.data_eq⟩
  | escaped _ _ => rw [hopt] at hrel; exact False.elim hrel
  | trap _ => rw [hopt] at hrel; exact False.elim hrel

/-- Fail-closed `@cryptosafe` preservation: `optClosureDevirtBlock true` never modifies the IR. -/
theorem cryptosafe_pass_preserves_ir (blk : List Instr) :
    optClosureDevirtBlock true blk = blk := by
  unfold optClosureDevirtBlock
  rfl

/-- Exact `k`-iteration closure heap allocation savings model:
    executing a non-allocating-callee devirtualized closure pattern `k` times in a loop
    eliminates exactly `k` heap allocations (reducing `closureAllocs` from `k` to `0`)
    while computing the exact same accumulated integer result. -/
def runLoopOrig (step : Int → Int) (fnId : FuncId) (capVar : Option VarId) :
    Nat → Int → Heap → Int × Heap
  | 0, acc, h => (acc, h)
  | k + 1, acc, h =>
    let env := match capVar with
      | none => CaptureEnv.zeroCapture
      | some _ => CaptureEnv.singleCapture (.vInt acc)
    let (a, h1) := h.allocClosure fnId env
    let acc' := step acc
    let h2 := h1.rcDropClo a
    runLoopOrig step fnId capVar k acc' h2

def runLoopDevirt (step : Int → Int) : Nat → Int → Heap → Int × Heap
  | 0, acc, h => (acc, h)
  | k + 1, acc, h =>
    runLoopDevirt step k (step acc) h

theorem runLoopOrig_allocs (step : Int → Int) (fnId : FuncId)
    (capVar : Option VarId) (k : Nat) :
    ∀ acc h1, (runLoopOrig step fnId capVar k acc h1).2.closureAllocs = h1.closureAllocs + k := by
  induction k with
  | zero =>
    intro acc h1
    simp [runLoopOrig]
  | succ k ih =>
    intro acc h1
    simp only [runLoopOrig]
    let env := match capVar with
      | none => CaptureEnv.zeroCapture
      | some _ => CaptureEnv.singleCapture (.vInt acc)
    rw [ih (step acc) ((h1.allocClosure fnId env).2.rcDropClo (h1.allocClosure fnId env).1)]
    rw [Heap.rcDropClo_closureAllocs]
    simp [Heap.allocClosure]
    omega

theorem repeated_loop_devirt_alloc_savings (step : Int → Int) (fnId : FuncId)
    (capVar : Option VarId) (k : Nat) :
    ∀ acc h1 h2,
      (runLoopOrig step fnId capVar k acc h1).1 = (runLoopDevirt step k acc h2).1 ∧
      (runLoopOrig step fnId capVar k acc h1).2.closureAllocs = h1.closureAllocs + k ∧
      (runLoopDevirt step k acc h2).2.closureAllocs = h2.closureAllocs := by
  induction k with
  | zero =>
    intro acc h1 h2
    simp [runLoopOrig, runLoopDevirt]
  | succ k ih =>
    intro acc h1 h2
    refine ⟨?_, runLoopOrig_allocs step fnId capVar (k + 1) acc h1, ?_⟩
    · simp only [runLoopOrig, runLoopDevirt]
      exact (ih (step acc) _ h2).1
    · simp only [runLoopDevirt]
      exact (ih (step acc) h1 h2).2.2

/-- Master composition theorem unifying zero-capture devirtualization, single-capture
    devirtualization, exact allocation elimination, and `@cryptosafe` preservation. -/
theorem master_zero_and_single_capture_devirt_sound
    (ct : CalleeTable) (hct : CalleeRespectsElision ct)
    (rf0 : RegFile) (h0 : Heap)
    (hwf : h0.wf) (hboxes : HeapBoxesBounded h0) (hrb : RegBounded h0.nextCloAddr rf0)
    (c : VarId) (fnId : FuncId) (capVar : Option VarId) (body : List Instr)
    (hguard : canDevirtClosure c capVar body = true)
    (hcap_bound : ∀ cv, capVar = some cv → ∃ v, regGet rf0 cv = some v)
    {v1 : Val} {h1 : Heap} (hscalar : v1.isScalar = true)
    (horig : execBlock ct rf0 h0 (.irClosureNew c fnId capVar :: body) = .ok v1 h1) :
    (∃ h2,
      execBlock ct rf0 h0 (devirtLeadingClosure false c fnId capVar body) = .ok v1 h2 ∧
      h1.closureAllocs = h2.closureAllocs + 1 ∧
      h1.dataAllocs = h2.dataAllocs ∧
      h1.data = h2.data) ∧
    (optClosureDevirtBlock true (.irClosureNew c fnId capVar :: body) =
      .irClosureNew c fnId capVar :: body) := by
  constructor
  · obtain ⟨capEnv1, _, hrel⟩ :=
      devirt_block_sound ct hct rf0 h0 hwf hboxes hrb c fnId capVar body hguard hcap_bound
    rw [horig] at hrel
    have hlead : devirtLeadingClosure false c fnId capVar body = devirtBody c fnId capVar body := by
      simp [devirtLeadingClosure, hguard]
    rw [hlead]
    cases hopt : execBlock ct rf0 h0 (devirtBody c fnId capVar body) with
    | ok v2 h2 =>
      rw [hopt] at hrel
      obtain ⟨hvrel, rc0, hhrel⟩ := hrel
      have hveq : v1 = v2 := ValRel.scalar_eq hscalar hvrel
      subst hveq
      exact ⟨h2, rfl, hhrel.cloAllocs_succ, hhrel.dataAllocs_eq, hhrel.data_eq⟩
    | escaped _ _ => rw [hopt] at hrel; exact False.elim hrel
    | trap _ => rw [hopt] at hrel; exact False.elim hrel
  · exact cryptosafe_pass_preserves_ir _

/-! ============================================================================
    Part 6: Concrete Callee Table & Constructive Negative-Control Counterexamples
    ============================================================================ -/

/-- Concrete executable callee table for witnesses and negative controls:
    - `fnId = 0`: zero-capture `f0(x) = x + 10`
    - `fnId = 1`: zero-capture `f1(x) = x + 20`
    - `fnId = 2`: single-capture `f2[cap](x) = cap + x`
    - `fnId = 3`: single-capture `f3[cap](x) = cap * 2 + x` -/
def sampleCalleeTable : CalleeTable
  | 0, .zeroCapture, [.vInt x], h => some (.vInt (x + 10), h)
  | 1, .zeroCapture, [.vInt x], h => some (.vInt (x + 20), h)
  | 2, .singleCapture (.vInt cap), [.vInt x], h => some (.vInt (cap + x), h)
  | 3, .singleCapture (.vInt cap), [.vInt x], h => some (.vInt (cap + cap + x), h)
  | _, _, _, _ => none

/-- Proves `sampleCalleeTable` satisfies `CalleeRespectsElision`. -/
theorem sampleCalleeTable_respects_elision : CalleeRespectsElision sampleCalleeTable := by
  intro a0 fnId capEnv1 rc0 h1 h2 calleeFn env1 env2 args1 args2 hheap henv hargs
  cases calleeFn with
  | zero =>
    cases env1 <;> cases env2 <;> simp [CapEnvRel] at henv
    · cases args1 with
      | nil => cases args2 <;> simp [ValListRel, sampleCalleeTable] at hargs ⊢
      | cons x1 xs1 =>
        cases args2 with
        | nil => simp [ValListRel] at hargs
        | cons x2 xs2 =>
          obtain ⟨hx, hxs⟩ := hargs
          cases xs1 <;> cases xs2 <;> simp [ValListRel] at hxs
          · cases x1 <;> cases x2 <;> simp [ValRel, sampleCalleeTable] at hx ⊢
            subst hx; exact ⟨rfl, hheap⟩
          · simp [sampleCalleeTable]
    · simp [sampleCalleeTable]
  | succ n =>
    cases n with
    | zero =>
      cases env1 <;> cases env2 <;> simp [CapEnvRel] at henv
      · cases args1 with
        | nil => cases args2 <;> simp [ValListRel, sampleCalleeTable] at hargs ⊢
        | cons x1 xs1 =>
          cases args2 with
          | nil => simp [ValListRel] at hargs
          | cons x2 xs2 =>
            obtain ⟨hx, hxs⟩ := hargs
            cases xs1 <;> cases xs2 <;> simp [ValListRel] at hxs
            · cases x1 <;> cases x2 <;> simp [ValRel, sampleCalleeTable] at hx ⊢
              subst hx; exact ⟨rfl, hheap⟩
            · simp [sampleCalleeTable]
      · simp [sampleCalleeTable]
    | succ m =>
      cases m with
      | zero =>
        cases env1 with
        | zeroCapture =>
          cases env2 with
          | zeroCapture => simp [sampleCalleeTable]
          | singleCapture _ => simp [CapEnvRel] at henv
        | singleCapture c1 =>
          cases env2 with
          | zeroCapture => simp [CapEnvRel] at henv
          | singleCapture c2 =>
            cases c1 <;> cases c2 <;> simp [CapEnvRel, ValRel] at henv
            · subst henv
              cases args1 with
              | nil => cases args2 <;> simp [ValListRel, sampleCalleeTable] at hargs ⊢
              | cons x1 xs1 =>
                cases args2 with
                | nil => simp [ValListRel] at hargs
                | cons x2 xs2 =>
                  obtain ⟨hx, hxs⟩ := hargs
                  cases xs1 <;> cases xs2 <;> simp [ValListRel] at hxs
                  · cases x1 <;> cases x2 <;> simp [ValRel, sampleCalleeTable] at hx ⊢
                    subst hx; exact ⟨rfl, hheap⟩
                  · simp [sampleCalleeTable]
            · simp [sampleCalleeTable]
            · simp [sampleCalleeTable]
            · simp [sampleCalleeTable]
            · simp [sampleCalleeTable]
      | succ k =>
        cases k with
        | zero =>
          cases env1 with
          | zeroCapture =>
            cases env2 with
            | zeroCapture => simp [sampleCalleeTable]
            | singleCapture _ => simp [CapEnvRel] at henv
          | singleCapture c1 =>
            cases env2 with
            | zeroCapture => simp [CapEnvRel] at henv
            | singleCapture c2 =>
              cases c1 <;> cases c2 <;> simp [CapEnvRel, ValRel] at henv
              · subst henv
                cases args1 with
                | nil => cases args2 <;> simp [ValListRel, sampleCalleeTable] at hargs ⊢
                | cons x1 xs1 =>
                  cases args2 with
                  | nil => simp [ValListRel] at hargs
                  | cons x2 xs2 =>
                    obtain ⟨hx, hxs⟩ := hargs
                    cases xs1 <;> cases xs2 <;> simp [ValListRel] at hxs
                    · cases x1 <;> cases x2 <;> simp [ValRel, sampleCalleeTable] at hx ⊢
                      subst hx; exact ⟨rfl, hheap⟩
                    · simp [sampleCalleeTable]
              · simp [sampleCalleeTable]
              · simp [sampleCalleeTable]
              · simp [sampleCalleeTable]
              · simp [sampleCalleeTable]
        | succ _ => simp [sampleCalleeTable]

/-- Negative Control 1 (Escaping Closure):
    If `c` escapes via `irReturn c`, eliding `irClosureNew c` causes the rewritten block
    to trap (`TRAP_UNBOUND_VAR`) while the original succeeds. -/
theorem neg_ctrl_escaping_closure_breaks_soundness :
    let body : List Instr := [.irReturn 1]
    canDevirtClosure 1 none body = false ∧
    execBlock sampleCalleeTable [] Heap.empty (.irClosureNew 1 0 none :: body) ≠
    execBlock sampleCalleeTable [] Heap.empty (devirtBody 1 0 none body) := by
  decide

/-- Negative Control 2 (Clobbered Slot-0 Function Pointer):
    If slot-0 of closure `c` is mutated from `fn0` (`x + 10`) to `fn1` (`x + 20`),
    naive devirtualization calls `fn0` and returns `15` instead of `25`. -/
theorem neg_ctrl_clobbered_fnptr_breaks_soundness :
    let body : List Instr :=
      [ .irConst 2 5
      , .irClobberFn 1 1
      , .irCallIndirect 3 1 [2]
      , .irRcDrop 1
      , .irReturn 3 ]
    canDevirtClosure 1 none body = false ∧
    (execBlock sampleCalleeTable [] Heap.empty (.irClosureNew 1 0 none :: body)).okInt? = some 25 ∧
    execBlock sampleCalleeTable [] Heap.empty (devirtBody 1 0 none body) = .trap TRAP_UNBOUND_VAR ∧
    (execBlock sampleCalleeTable [] Heap.empty
      [.irConst 2 5, .irCallDirect 3 0 none [2], .irReturn 3]).okInt? = some 15 := by
  decide

/-- Negative Control 3 (Clobbered Slot-1 Capture Environment):
    If slot-1 of single-capture closure `c` is mutated from `10` to `100`,
    naive devirtualization forwards the original `10` and returns `15` instead of `105`. -/
theorem neg_ctrl_clobbered_env_breaks_soundness :
    let rf0 : RegFile := [(0, .vInt 10)]
    let body : List Instr :=
      [ .irConst 2 5
      , .irConst 4 100
      , .irClobberEnv 1 4
      , .irCallIndirect 3 1 [2]
      , .irRcDrop 1
      , .irReturn 3 ]
    canDevirtClosure 1 (some 0) body = false ∧
    (execBlock sampleCalleeTable rf0 Heap.empty (.irClosureNew 1 2 (some 0) :: body)).okInt? = some 105 ∧
    execBlock sampleCalleeTable rf0 Heap.empty (devirtBody 1 2 (some 0) body) = .trap TRAP_UNBOUND_VAR ∧
    (execBlock sampleCalleeTable rf0 Heap.empty
      [.irConst 2 5, .irConst 4 100, .irCallDirect 3 2 (some 0) [2], .irReturn 3]).okInt? = some 15 := by
  decide

/-- Negative Control 4 (Reassigned Capture Variable):
    If capture register `cv = 0` is reassigned to `999` after `irClosureNew 1 2 (some 0)`
    and before `irCallIndirect`, the original closure captured `10` (`10 + 5 = 15`), while
    naive devirtualization reads `999` (`999 + 5 = 1004`). -/
theorem neg_ctrl_reassigned_capture_var_breaks_soundness :
    let rf0 : RegFile := [(0, .vInt 10)]
    let body : List Instr :=
      [ .irConst 0 999
      , .irConst 2 5
      , .irCallIndirect 3 1 [2]
      , .irRcDrop 1
      , .irReturn 3 ]
    canDevirtClosure 1 (some 0) body = false ∧
    (execBlock sampleCalleeTable rf0 Heap.empty (.irClosureNew 1 2 (some 0) :: body)).okInt? = some 15 ∧
    (execBlock sampleCalleeTable rf0 Heap.empty (devirtBody 1 2 (some 0) body)).okInt? = some 1004 := by
  decide

/-- Negative Control 5 (Reassigned Closure Register):
    If closure register `c = 1` is overwritten with a different closure `fn1` before the call,
    naive devirtualization calls `fn0` (`15`) instead of `fn1` (`25`). -/
theorem neg_ctrl_reassigned_closure_var_breaks_soundness :
    let body : List Instr :=
      [ .irClosureNew 1 1 none
      , .irConst 2 5
      , .irCallIndirect 3 1 [2]
      , .irReturn 3 ]
    canDevirtClosure 1 none body = false ∧
    (execBlock sampleCalleeTable [] Heap.empty (.irClosureNew 1 0 none :: body)).okInt? = some 25 ∧
    (execBlock sampleCalleeTable [] Heap.empty (devirtBody 1 0 none body)).okInt? = some 15 := by
  decide

/-- Negative Control 6 (Raw Pointer-Identity Observation):
    If the block inspects `irPtrEq dst c c`, eliding `irClosureNew c` traps on unbound `c`
    whereas the original returns `vBool true`. -/
theorem neg_ctrl_ptr_identity_breaks_soundness :
    let body : List Instr :=
      [ .irPtrEq 2 1 1
      , .irRcDrop 1
      , .irReturn 2 ]
    canDevirtClosure 1 none body = false ∧
    execBlock sampleCalleeTable [] Heap.empty (.irClosureNew 1 0 none :: body) ≠
    execBlock sampleCalleeTable [] Heap.empty (devirtBody 1 0 none body) := by
  decide

/-- Negative Control 7 (Perceus Use-After-Drop):
    If `irRcDrop c` occurs BEFORE `irCallIndirect dst c args`, the original traps with
    `TRAP_USE_AFTER_DROP` while naive devirtualization silently returns `15`. -/
theorem neg_ctrl_use_after_drop_breaks_soundness :
    let body : List Instr :=
      [ .irConst 2 5
      , .irRcDrop 1
      , .irCallIndirect 3 1 [2]
      , .irReturn 3 ]
    canDevirtClosure 1 none body = false ∧
    execBlock sampleCalleeTable [] Heap.empty (.irClosureNew 1 0 none :: body) =
      .trap TRAP_USE_AFTER_DROP ∧
    (execBlock sampleCalleeTable [] Heap.empty (devirtBody 1 0 none body)).okInt? = some 15 := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Decidable Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 1: Zero-capture closure devirtualization with two indirect call sites.
    Preserves exact return value (`(5 + 10) + (7 + 10) = 32`) and reduces `closureAllocs`
    from `1` to `0`. -/
theorem witness_zero_capture_multi_call :
    let body : List Instr :=
      [ .irConst 2 5
      , .irCallIndirect 3 1 [2]
      , .irConst 4 7
      , .irCallIndirect 5 1 [4]
      , .irAdd 6 3 5
      , .irRcDrop 1
      , .irReturn 6 ]
    let origRes := execBlock sampleCalleeTable [] Heap.empty (.irClosureNew 1 0 none :: body)
    let optRes  := execBlock sampleCalleeTable [] Heap.empty (devirtBody 1 0 none body)
    canDevirtClosure 1 none body = true ∧
    origRes.okInt? = some 32 ∧
    optRes.okInt? = some 32 ∧
    (origRes.heap?.map Heap.closureAllocs) = some 1 ∧
    (optRes.heap?.map Heap.closureAllocs) = some 0 := by
  decide

/-- Witness 2: Single-capture closure devirtualization with two indirect call sites
    and an interleaved data allocation. Preserves exact return value
    (`(40 + 3) + (40 + 9) = 92`), exact `dataAllocs = 1`, and reduces `closureAllocs`
    from `1` to `0`. -/
theorem witness_single_capture_multi_call_with_data :
    let rf0 : RegFile := [(0, .vInt 40)]
    let body : List Instr :=
      [ .irConst 2 3
      , .irAllocData 7 2
      , .irCallIndirect 3 1 [2]
      , .irConst 4 9
      , .irCallIndirect 5 1 [4]
      , .irAdd 6 3 5
      , .irRcDrop 7
      , .irRcDrop 1
      , .irReturn 6 ]
    let origRes := execBlock sampleCalleeTable rf0 Heap.empty (.irClosureNew 1 2 (some 0) :: body)
    let optRes  := execBlock sampleCalleeTable rf0 Heap.empty (devirtBody 1 2 (some 0) body)
    canDevirtClosure 1 (some 0) body = true ∧
    origRes.okInt? = some 92 ∧
    optRes.okInt? = some 92 ∧
    (origRes.heap?.map Heap.closureAllocs) = some 1 ∧
    (optRes.heap?.map Heap.closureAllocs) = some 0 ∧
    (origRes.heap?.map Heap.dataAllocs) = some 1 ∧
    (optRes.heap?.map Heap.dataAllocs) = some 1 ∧
    (origRes.heap?.map Heap.data) = (optRes.heap?.map Heap.data) := by
  decide

/-- Witness 3: Nested zero-capture + single-capture closures in the same block:
    applying `devirtBody` to both closures eliminates both heap allocations (`2 → 0`)
    while preserving exact return value (`(5 + 10) + 100 = 115`). -/
theorem witness_nested_zero_and_single_capture :
    let innerBody : List Instr :=
      [ .irConst 3 5
      , .irCallIndirect 4 1 [3]
      , .irCallIndirect 5 2 [4]
      , .irRcDrop 2
      , .irRcDrop 1
      , .irReturn 5 ]
    let origBlk : List Instr :=
      .irConst 0 100 :: .irClosureNew 1 0 none :: .irClosureNew 2 2 (some 0) :: innerBody
    let optStep1 : List Instr := devirtBody 2 2 (some 0) innerBody
    let optBlk : List Instr := .irConst 0 100 :: devirtBody 1 0 none optStep1
    let origRes := execBlock sampleCalleeTable [] Heap.empty origBlk
    let optRes  := execBlock sampleCalleeTable [] Heap.empty optBlk
    canDevirtClosure 2 (some 0) innerBody = true ∧
    canDevirtClosure 1 none optStep1 = true ∧
    origRes.okInt? = some 115 ∧
    optRes.okInt? = some 115 ∧
    (origRes.heap?.map Heap.closureAllocs) = some 2 ∧
    (optRes.heap?.map Heap.closureAllocs) = some 0 := by
  decide

/-- Witness 4: Repeated 8-iteration loop eliminates all 8 closure heap allocations (`8 → 0`)
    while computing identical accumulated value (`80`). -/
theorem witness_loop_8_iters_zero_alloc :
    let orig := runLoopOrig (· + 10) 0 none 8 0 Heap.empty
    let opt  := runLoopDevirt (· + 10) 8 0 Heap.empty
    orig.1 = 80 ∧ opt.1 = 80 ∧ orig.2.closureAllocs = 8 ∧ opt.2.closureAllocs = 0 := by
  decide

/-- Witness 5: `@cryptosafe` block is left completely unmodified by `optClosureDevirtBlock`. -/
theorem witness_cryptosafe_unchanged :
    let blk : List Instr :=
      [ .irClosureNew 1 0 none
      , .irConst 2 5
      , .irCallIndirect 3 1 [2]
      , .irRcDrop 1
      , .irReturn 3 ]
    optClosureDevirtBlock true blk = blk :=
  cryptosafe_pass_preserves_ir _

end ZedVerify.OptZeroCaptureClosureDevirtSound
