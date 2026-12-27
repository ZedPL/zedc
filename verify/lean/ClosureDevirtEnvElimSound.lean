/-
  Wave O27c — Formal Zero-Trust Lean 4.36.0 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ClosureDevirtEnvElimSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_devirt.zed`
        (monomorphic closure & indirect-call devirtualization, uniform select/branch merge,
         closure-box slot-0 provenance tracking, `@cryptosafe` preservation)
    - `zed/selfhost/stage1_driver/ir_opt_inline.zed`
        (non-recursive known-target direct-call inlining, capture-avoiding parameter binding,
         `@cryptosafe` preservation)
    - `zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed`
        (non-escaping closure environment box escape analysis, scalar replacement of
         environment-slot projections, dead closure/env heap-box elimination, and Perceus RC
         cancellation on dead private boxes)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`, zero `unsafe`, zero `partial def`) covering:

    Part 1 — Low-ZIR Closure IR Syntax, Heap Model, Perceus RC Accounting,
             Fuel-Indexed Operational Semantics, Equation Lemmas, and Fuel Monotonicity
    Part 2 — Partial-Bijection Heap Simulation (`HeapSim`) & Value Simulation (`ValSim`)
             Supporting Allocation-Eliminating Transformations
    Part 3 — Closure Provenance Analysis & Monomorphic Devirtualization Soundness
             (Single-Site, Uniform Control-Flow Merge, Let-Chain, `@cryptosafe` Guard)
    Part 4 — Devirtualized Known-Target Inlining Soundness
             (Coincidence Lemma, Direct-Call Inlining, Devirt + Inline Composition)
    Part 5 — Non-Escaping Environment Box Scalarization, Dead Closure Box Elimination,
             Perceus RC Cancellation, and Allocation Footprint Reduction
    Part 6 — End-to-End 3-Stage Pipeline Soundness
             (Devirtualize → Inline → Dead-ClosBox & EnvBox-SROA Elimination)
    Part 7 — Constructive Negative-Control Counterexamples (8 Theorems Proving
             Strict Necessity of Every Side Condition)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`rfl`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ClosureDevirtEnvElimSound.lean
-/

namespace ZedVerify.ClosureDevirtEnvElimSound

/-! ============================================================================
    Part 1: Low-ZIR Closure IR Syntax, Heap Model, Perceus RC Accounting,
            and Fuel-Indexed Operational Semantics
    ============================================================================ -/

/-- Local SSA variable / parameter identifier. -/
abbrev VarId := Nat

/-- Top-level compiled function / closure code-pointer identifier. -/
abbrev FnId := Nat

/-- Runtime values in the Low-ZIR closure calculus. -/
inductive Val where
  | intVal (n : Int)
  | boolVal (b : Bool)
  | unitVal
  | envPtr (addr : Nat)
  | closPtr (addr : Nat)
  deriving DecidableEq, Repr

/-- Predicate identifying scalar (non-pointer) runtime values. -/
def Val.isScalar : Val → Bool
  | .intVal _  => true
  | .boolVal _ => true
  | .unitVal   => true
  | .envPtr _  => false
  | .closPtr _ => false

/-- Heap-allocated objects: flat closure environment boxes and 2-word closure pair boxes. -/
inductive HeapObj where
  | envBox (slots : List Val) (rc : Nat) (isMutable : Bool)
  | closBox (fnId : FnId) (envAddr : Nat) (rc : Nat)
  deriving DecidableEq, Repr

/-- Association-list heap lookup (most recent write shadows earlier entries). -/
def lookupCell : List (Nat × HeapObj) → Nat → Option HeapObj
  | [], _ => none
  | (k, v) :: rest, a => if k == a then some v else lookupCell rest a

/-- Heap state tracking monotonic fresh addresses, cell bindings, and allocation/RC counters. -/
structure Heap where
  nextAddr   : Nat
  cells      : List (Nat × HeapObj)
  allocCount : Nat
  rcOps      : Nat
  deriving DecidableEq, Repr

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { nextAddr := 0, cells := [], allocCount := 0, rcOps := 0 }

/-- Read the current object stored at heap address `a`. -/
def Heap.lookup (h : Heap) (a : Nat) : Option HeapObj :=
  lookupCell h.cells a

/-- Allocate a fresh heap object at `h.nextAddr`, advancing `nextAddr` and `allocCount`. -/
def Heap.alloc (h : Heap) (obj : HeapObj) : Nat × Heap :=
  (h.nextAddr,
   { nextAddr   := h.nextAddr + 1
     cells      := (h.nextAddr, obj) :: h.cells
     allocCount := h.allocCount + 1
     rcOps      := h.rcOps })

/-- Overwrite an existing heap cell at address `a`. -/
def Heap.update (h : Heap) (a : Nat) (obj : HeapObj) : Heap :=
  { h with cells := (a, obj) :: h.cells }

/-- Increment the Perceus RC operation counter and update cell `a`. -/
def Heap.updateRc (h : Heap) (a : Nat) (obj : HeapObj) : Heap :=
  { h with cells := (a, obj) :: h.cells, rcOps := h.rcOps + 1 }

@[simp] theorem alloc_fst (h : Heap) (o : HeapObj) : (h.alloc o).1 = h.nextAddr := rfl
@[simp] theorem alloc_nextAddr (h : Heap) (o : HeapObj) : (h.alloc o).2.nextAddr = h.nextAddr + 1 := rfl
@[simp] theorem alloc_allocCount (h : Heap) (o : HeapObj) : (h.alloc o).2.allocCount = h.allocCount + 1 := rfl
@[simp] theorem alloc_rcOps (h : Heap) (o : HeapObj) : (h.alloc o).2.rcOps = h.rcOps := rfl
@[simp] theorem update_nextAddr (h : Heap) (a : Nat) (o : HeapObj) : (h.update a o).nextAddr = h.nextAddr := rfl
@[simp] theorem update_allocCount (h : Heap) (a : Nat) (o : HeapObj) : (h.update a o).allocCount = h.allocCount := rfl
@[simp] theorem update_rcOps (h : Heap) (a : Nat) (o : HeapObj) : (h.update a o).rcOps = h.rcOps := rfl
@[simp] theorem updateRc_nextAddr (h : Heap) (a : Nat) (o : HeapObj) : (h.updateRc a o).nextAddr = h.nextAddr := rfl
@[simp] theorem updateRc_allocCount (h : Heap) (a : Nat) (o : HeapObj) : (h.updateRc a o).allocCount = h.allocCount := rfl
@[simp] theorem updateRc_rcOps (h : Heap) (a : Nat) (o : HeapObj) : (h.updateRc a o).rcOps = h.rcOps + 1 := rfl

/-- Heap well-formedness: no address at or above `nextAddr` is allocated. -/
def HeapWF (h : Heap) : Prop :=
  ∀ a : Nat, h.nextAddr ≤ a → h.lookup a = none

theorem heapWF_empty : HeapWF Heap.empty := by
  intro a _
  rfl

theorem lookup_alloc_self (h : Heap) (obj : HeapObj) :
    (h.alloc obj).2.lookup (h.alloc obj).1 = some obj := by
  simp [Heap.alloc, Heap.lookup, lookupCell]

theorem lookup_alloc_ne (h : Heap) (obj : HeapObj) (a : Nat) (hne : a ≠ h.nextAddr) :
    (h.alloc obj).2.lookup a = h.lookup a := by
  have hbeq : (h.nextAddr == a) = false := by
    cases hEq : (h.nextAddr == a)
    · rfl
    · exfalso; exact hne (Eq.symm (eq_of_beq hEq))
  simp [Heap.alloc, Heap.lookup, lookupCell, hbeq]

theorem heapWF_alloc (h : Heap) (obj : HeapObj) (hwf : HeapWF h) :
    HeapWF (h.alloc obj).2 := by
  intro a ha
  simp only [alloc_nextAddr] at ha
  have hne : a ≠ h.nextAddr := by omega
  rw [lookup_alloc_ne h obj a hne]
  exact hwf a (by omega)

theorem lookup_update_self (h : Heap) (a : Nat) (obj : HeapObj) :
    (h.update a obj).lookup a = some obj := by
  simp [Heap.update, Heap.lookup, lookupCell]

theorem lookup_update_ne (h : Heap) (a b : Nat) (obj : HeapObj) (hne : b ≠ a) :
    (h.update a obj).lookup b = h.lookup b := by
  have hbeq : (a == b) = false := by
    cases hEq : (a == b)
    · rfl
    · exfalso; exact hne (Eq.symm (eq_of_beq hEq))
  simp [Heap.update, Heap.lookup, lookupCell, hbeq]

theorem heapWF_update (h : Heap) (a : Nat) (obj : HeapObj)
    (hwf : HeapWF h) (hlt : a < h.nextAddr) :
    HeapWF (h.update a obj) := by
  intro b hb
  simp only [update_nextAddr] at hb
  have hne : b ≠ a := by omega
  rw [lookup_update_ne h a b obj hne]
  exact hwf b hb

theorem lookup_updateRc_self (h : Heap) (a : Nat) (obj : HeapObj) :
    (h.updateRc a obj).lookup a = some obj := by
  simp [Heap.updateRc, Heap.lookup, lookupCell]

theorem lookup_updateRc_ne (h : Heap) (a b : Nat) (obj : HeapObj) (hne : b ≠ a) :
    (h.updateRc a obj).lookup b = h.lookup b := by
  have hbeq : (a == b) = false := by
    cases hEq : (a == b)
    · rfl
    · exfalso; exact hne (Eq.symm (eq_of_beq hEq))
  simp [Heap.updateRc, Heap.lookup, lookupCell, hbeq]

theorem heapWF_updateRc (h : Heap) (a : Nat) (obj : HeapObj)
    (hwf : HeapWF h) (hlt : a < h.nextAddr) :
    HeapWF (h.updateRc a obj) := by
  intro b hb
  simp only [updateRc_nextAddr] at hb
  have hne : b ≠ a := by omega
  rw [lookup_updateRc_ne h a b obj hne]
  exact hwf b hb

/-- Binary arithmetic and comparison operators. -/
inductive BinOp where
  | add
  | sub
  | mul
  | eqInt
  | ltInt
  deriving DecidableEq, Repr

/-- Pure binary operator evaluation on runtime values. -/
def evalBinOp (op : BinOp) (v1 v2 : Val) : Option Val :=
  match op, v1, v2 with
  | .add,   .intVal a, .intVal b => some (.intVal (a + b))
  | .sub,   .intVal a, .intVal b => some (.intVal (a - b))
  | .mul,   .intVal a, .intVal b => some (.intVal (a * b))
  | .eqInt, .intVal a, .intVal b => some (.boolVal (a == b))
  | .ltInt, .intVal a, .intVal b => some (.boolVal (a < b))
  | _, _, _ => none

/-- Low-ZIR Closure IR expressions. -/
inductive Expr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litUnit
  | var (x : VarId)
  | binOp (op : BinOp) (lhs rhs : Expr)
  | ite (cond thenBr elseBr : Expr)
  | letBind (x : VarId) (rhs body : Expr)
  | seq (e1 e2 : Expr)
  | allocEnv (caps : List Expr) (isMutable : Bool)
  | loadEnvSlot (envExpr : Expr) (idx : Nat)
  | storeEnvSlot (envExpr : Expr) (idx : Nat) (valExpr : Expr)
  | mkClosure (fnId : FnId) (envExpr : Expr)
  | callIndirect (closExpr : Expr) (argExpr : Expr)
  | callDirect (fnId : FnId) (envExpr : Expr) (argExpr : Expr)
  | rcInc (ptrExpr : Expr)
  | rcDec (ptrExpr : Expr)
  | opaqueCall (tag : Nat) (argExpr : Expr)

/-- Compiled closure target function definition. -/
structure FnDef where
  envParam     : VarId
  argParam     : VarId
  body         : Expr
  isCryptosafe : Bool
  isRecursive  : Bool

/-- Function table mapping `FnId` to compiled closure definitions. -/
abbrev FnTable := FnId → Option FnDef

/-- Local SSA variable environment (association list). -/
abbrev LocalEnv := List (VarId × Val)

/-- Look up a local variable in `LocalEnv`. -/
def lookupEnv : LocalEnv → VarId → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupEnv rest x

/-- Bind a local variable in `LocalEnv`. -/
def bindEnv (ρ : LocalEnv) (x : VarId) (v : Val) : LocalEnv :=
  (x, v) :: ρ

theorem lookupEnv_bind_self (ρ : LocalEnv) (x : VarId) (v : Val) :
    lookupEnv (bindEnv ρ x v) x = some v := by
  simp [bindEnv, lookupEnv]

theorem lookupEnv_bind_ne (ρ : LocalEnv) (x y : VarId) (v : Val) (hne : y ≠ x) :
    lookupEnv (bindEnv ρ x v) y = lookupEnv ρ y := by
  have hbeq : (x == y) = false := by
    cases hEq : (x == y)
    · rfl
    · exfalso; exact hne (Eq.symm (eq_of_beq hEq))
  simp [bindEnv, lookupEnv, hbeq]

/-- Update element `idx` in a list of values, returning `none` if out of bounds. -/
def setSlot : List Val → Nat → Val → Option (List Val)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match setSlot xs n v with
      | some xs' => some (x :: xs')
      | none => none

/-- Evaluation outcome for a single expression. -/
inductive EvalRes where
  | ok (v : Val) (h : Heap)
  | err
  | outOfFuel
  deriving DecidableEq, Repr

/-- Evaluation outcome for a list of expressions (e.g., capture arguments). -/
inductive EvalListRes where
  | ok (vs : List Val) (h : Heap)
  | err
  | outOfFuel
  deriving DecidableEq, Repr

/-- Opaque external call semantics (parameterized for soundness & escape counterexamples). -/
abbrev OpaqueSem := Nat → Val → Heap → EvalRes

/-- Default pure opaque oracle that returns an integer tag-checksum on scalars and errors on pointers. -/
def pureOpaqueSem : OpaqueSem := fun tag v h =>
  match v with
  | .intVal n => .ok (.intVal (n + Int.ofNat tag)) h
  | _ => .err

/-- Evaluate a list of expressions left-to-right using a single-expression evaluator `step`. -/
def evalExprList (step : LocalEnv → Heap → Expr → EvalRes)
    (ρ : LocalEnv) (h : Heap) : List Expr → List Val → EvalListRes
  | [], acc => .ok acc.reverse h
  | e :: es, acc =>
      match step ρ h e with
      | .ok v h' => evalExprList step ρ h' es (v :: acc)
      | .err => .err
      | .outOfFuel => .outOfFuel

/-- Fuel-indexed big-step operational semantics for Low-ZIR Closure IR. -/
def eval (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (ρ : LocalEnv) (h : Heap) (e : Expr) : EvalRes :=
  match fuel with
  | 0 => .outOfFuel
  | fuel' + 1 =>
      match e with
      | .litInt n => .ok (.intVal n) h
      | .litBool b => .ok (.boolVal b) h
      | .litUnit => .ok .unitVal h
      | .var x =>
          match lookupEnv ρ x with
          | some v => .ok v h
          | none => .err
      | .binOp op lhs rhs =>
          match eval fuel' ft opSem ρ h lhs with
          | .ok v1 h1 =>
              match eval fuel' ft opSem ρ h1 rhs with
              | .ok v2 h2 =>
                  match evalBinOp op v1 v2 with
                  | some v => .ok v h2
                  | none => .err
              | .err => .err
              | .outOfFuel => .outOfFuel
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .ite cond thenBr elseBr =>
          match eval fuel' ft opSem ρ h cond with
          | .ok (.boolVal true) h1 => eval fuel' ft opSem ρ h1 thenBr
          | .ok (.boolVal false) h1 => eval fuel' ft opSem ρ h1 elseBr
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .letBind x rhs body =>
          match eval fuel' ft opSem ρ h rhs with
          | .ok v1 h1 => eval fuel' ft opSem (bindEnv ρ x v1) h1 body
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .seq e1 e2 =>
          match eval fuel' ft opSem ρ h e1 with
          | .ok _ h1 => eval fuel' ft opSem ρ h1 e2
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .allocEnv caps isMut =>
          match evalExprList (eval fuel' ft opSem) ρ h caps [] with
          | .ok vs h1 =>
              let (addr, h2) := h1.alloc (.envBox vs 1 isMut)
              .ok (.envPtr addr) h2
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .loadEnvSlot envExpr idx =>
          match eval fuel' ft opSem ρ h envExpr with
          | .ok (.envPtr addr) h1 =>
              match h1.lookup addr with
              | some (.envBox slots rc _) =>
                  if rc > 0 then
                    match slots[idx]? with
                    | some v => .ok v h1
                    | none => .err
                  else .err
              | _ => .err
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .storeEnvSlot envExpr idx valExpr =>
          match eval fuel' ft opSem ρ h envExpr with
          | .ok (.envPtr addr) h1 =>
              match eval fuel' ft opSem ρ h1 valExpr with
              | .ok newVal h2 =>
                  match h2.lookup addr with
                  | some (.envBox slots rc true) =>
                      if rc > 0 then
                        match setSlot slots idx newVal with
                        | some slots' => .ok .unitVal (h2.update addr (.envBox slots' rc true))
                        | none => .err
                      else .err
                  | _ => .err
              | .err => .err
              | .outOfFuel => .outOfFuel
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .mkClosure fnId envExpr =>
          match eval fuel' ft opSem ρ h envExpr with
          | .ok (.envPtr eAddr) h1 =>
              let (cAddr, h2) := h1.alloc (.closBox fnId eAddr 1)
              .ok (.closPtr cAddr) h2
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .callIndirect closExpr argExpr =>
          match eval fuel' ft opSem ρ h closExpr with
          | .ok (.closPtr cAddr) h1 =>
              match h1.lookup cAddr with
              | some (.closBox fnId eAddr rc) =>
                  if rc > 0 then
                    match eval fuel' ft opSem ρ h1 argExpr with
                    | .ok argVal h2 =>
                        match ft fnId with
                        | some fn =>
                            let calleeEnv := bindEnv (bindEnv [] fn.envParam (.envPtr eAddr)) fn.argParam argVal
                            eval fuel' ft opSem calleeEnv h2 fn.body
                        | none => .err
                    | .err => .err
                    | .outOfFuel => .outOfFuel
                  else .err
              | _ => .err
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .callDirect fnId envExpr argExpr =>
          match eval fuel' ft opSem ρ h envExpr with
          | .ok (.envPtr eAddr) h1 =>
              match eval fuel' ft opSem ρ h1 argExpr with
              | .ok argVal h2 =>
                  match ft fnId with
                  | some fn =>
                      let calleeEnv := bindEnv (bindEnv [] fn.envParam (.envPtr eAddr)) fn.argParam argVal
                      eval fuel' ft opSem calleeEnv h2 fn.body
                  | none => .err
              | .err => .err
              | .outOfFuel => .outOfFuel
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .rcInc ptrExpr =>
          match eval fuel' ft opSem ρ h ptrExpr with
          | .ok (.envPtr addr) h1 =>
              match h1.lookup addr with
              | some (.envBox slots rc isMut) =>
                  if rc > 0 then
                    .ok .unitVal (h1.updateRc addr (.envBox slots (rc + 1) isMut))
                  else .err
              | _ => .err
          | .ok (.closPtr addr) h1 =>
              match h1.lookup addr with
              | some (.closBox fnId eAddr rc) =>
                  if rc > 0 then
                    .ok .unitVal (h1.updateRc addr (.closBox fnId eAddr (rc + 1)))
                  else .err
              | _ => .err
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .rcDec ptrExpr =>
          match eval fuel' ft opSem ρ h ptrExpr with
          | .ok (.envPtr addr) h1 =>
              match h1.lookup addr with
              | some (.envBox slots rc isMut) =>
                  if rc > 0 then
                    .ok .unitVal (h1.updateRc addr (.envBox slots (rc - 1) isMut))
                  else .err
              | _ => .err
          | .ok (.closPtr addr) h1 =>
              match h1.lookup addr with
              | some (.closBox fnId eAddr rc) =>
                  if rc > 0 then
                    .ok .unitVal (h1.updateRc addr (.closBox fnId eAddr (rc - 1)))
                  else .err
              | _ => .err
          | .ok _ _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .opaqueCall tag argExpr =>
          match eval fuel' ft opSem ρ h argExpr with
          | .ok argVal h1 => opSem tag argVal h1
          | .err => .err
          | .outOfFuel => .outOfFuel

/-! ### Non-recursive Equation Lemmas for `eval` (fast, zero-blowup rewriting) -/

theorem eval_zero (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap) (e : Expr) :
    eval 0 ft opSem ρ h e = .outOfFuel := rfl

theorem eval_litInt (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap) (n : Int) :
    eval (f + 1) ft opSem ρ h (.litInt n) = .ok (.intVal n) h := rfl

theorem eval_litBool (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap) (b : Bool) :
    eval (f + 1) ft opSem ρ h (.litBool b) = .ok (.boolVal b) h := rfl

theorem eval_litUnit (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap) :
    eval (f + 1) ft opSem ρ h .litUnit = .ok .unitVal h := rfl

theorem eval_var (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap) (x : VarId) :
    eval (f + 1) ft opSem ρ h (.var x) =
      match lookupEnv ρ x with | some v => .ok v h | none => .err := rfl

theorem eval_binOp (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (op : BinOp) (lhs rhs : Expr) :
    eval (f + 1) ft opSem ρ h (.binOp op lhs rhs) =
      match eval f ft opSem ρ h lhs with
      | .ok v1 h1 =>
          match eval f ft opSem ρ h1 rhs with
          | .ok v2 h2 => match evalBinOp op v1 v2 with | some v => .ok v h2 | none => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_ite (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (cond tBr eBr : Expr) :
    eval (f + 1) ft opSem ρ h (.ite cond tBr eBr) =
      match eval f ft opSem ρ h cond with
      | .ok (.boolVal true) h1 => eval f ft opSem ρ h1 tBr
      | .ok (.boolVal false) h1 => eval f ft opSem ρ h1 eBr
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_letBind (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (x : VarId) (rhs body : Expr) :
    eval (f + 1) ft opSem ρ h (.letBind x rhs body) =
      match eval f ft opSem ρ h rhs with
      | .ok v1 h1 => eval f ft opSem (bindEnv ρ x v1) h1 body
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_seq (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (e1 e2 : Expr) :
    eval (f + 1) ft opSem ρ h (.seq e1 e2) =
      match eval f ft opSem ρ h e1 with
      | .ok _ h1 => eval f ft opSem ρ h1 e2
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_allocEnv (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (caps : List Expr) (isMut : Bool) :
    eval (f + 1) ft opSem ρ h (.allocEnv caps isMut) =
      match evalExprList (eval f ft opSem) ρ h caps [] with
      | .ok vs h1 =>
          let (addr, h2) := h1.alloc (.envBox vs 1 isMut)
          .ok (.envPtr addr) h2
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_loadEnvSlot (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (envExpr : Expr) (idx : Nat) :
    eval (f + 1) ft opSem ρ h (.loadEnvSlot envExpr idx) =
      match eval f ft opSem ρ h envExpr with
      | .ok (.envPtr addr) h1 =>
          match h1.lookup addr with
          | some (.envBox slots rc _) =>
              if rc > 0 then match slots[idx]? with | some v => .ok v h1 | none => .err
              else .err
          | _ => .err
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_storeEnvSlot (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (envExpr : Expr) (idx : Nat) (valExpr : Expr) :
    eval (f + 1) ft opSem ρ h (.storeEnvSlot envExpr idx valExpr) =
      match eval f ft opSem ρ h envExpr with
      | .ok (.envPtr addr) h1 =>
          match eval f ft opSem ρ h1 valExpr with
          | .ok newVal h2 =>
              match h2.lookup addr with
              | some (.envBox slots rc true) =>
                  if rc > 0 then
                    match setSlot slots idx newVal with
                    | some slots' => .ok .unitVal (h2.update addr (.envBox slots' rc true))
                    | none => .err
                  else .err
              | _ => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_mkClosure (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (fnId : FnId) (envExpr : Expr) :
    eval (f + 1) ft opSem ρ h (.mkClosure fnId envExpr) =
      match eval f ft opSem ρ h envExpr with
      | .ok (.envPtr eAddr) h1 =>
          let (cAddr, h2) := h1.alloc (.closBox fnId eAddr 1)
          .ok (.closPtr cAddr) h2
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_callIndirect (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (closExpr argExpr : Expr) :
    eval (f + 1) ft opSem ρ h (.callIndirect closExpr argExpr) =
      match eval f ft opSem ρ h closExpr with
      | .ok (.closPtr cAddr) h1 =>
          match h1.lookup cAddr with
          | some (.closBox fnId eAddr rc) =>
              if rc > 0 then
                match eval f ft opSem ρ h1 argExpr with
                | .ok argVal h2 =>
                    match ft fnId with
                    | some fn =>
                        let calleeEnv := bindEnv (bindEnv [] fn.envParam (.envPtr eAddr)) fn.argParam argVal
                        eval f ft opSem calleeEnv h2 fn.body
                    | none => .err
                | .err => .err
                | .outOfFuel => .outOfFuel
              else .err
          | _ => .err
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_callDirect (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (fnId : FnId) (envExpr argExpr : Expr) :
    eval (f + 1) ft opSem ρ h (.callDirect fnId envExpr argExpr) =
      match eval f ft opSem ρ h envExpr with
      | .ok (.envPtr eAddr) h1 =>
          match eval f ft opSem ρ h1 argExpr with
          | .ok argVal h2 =>
              match ft fnId with
              | some fn =>
                  let calleeEnv := bindEnv (bindEnv [] fn.envParam (.envPtr eAddr)) fn.argParam argVal
                  eval f ft opSem calleeEnv h2 fn.body
              | none => .err
          | .err => .err
          | .outOfFuel => .outOfFuel
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_rcInc (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (ptrExpr : Expr) :
    eval (f + 1) ft opSem ρ h (.rcInc ptrExpr) =
      match eval f ft opSem ρ h ptrExpr with
      | .ok (.envPtr addr) h1 =>
          match h1.lookup addr with
          | some (.envBox slots rc isMut) =>
              if rc > 0 then .ok .unitVal (h1.updateRc addr (.envBox slots (rc + 1) isMut)) else .err
          | _ => .err
      | .ok (.closPtr addr) h1 =>
          match h1.lookup addr with
          | some (.closBox fnId eAddr rc) =>
              if rc > 0 then .ok .unitVal (h1.updateRc addr (.closBox fnId eAddr (rc + 1))) else .err
          | _ => .err
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_rcDec (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (ptrExpr : Expr) :
    eval (f + 1) ft opSem ρ h (.rcDec ptrExpr) =
      match eval f ft opSem ρ h ptrExpr with
      | .ok (.envPtr addr) h1 =>
          match h1.lookup addr with
          | some (.envBox slots rc isMut) =>
              if rc > 0 then .ok .unitVal (h1.updateRc addr (.envBox slots (rc - 1) isMut)) else .err
          | _ => .err
      | .ok (.closPtr addr) h1 =>
          match h1.lookup addr with
          | some (.closBox fnId eAddr rc) =>
              if rc > 0 then .ok .unitVal (h1.updateRc addr (.closBox fnId eAddr (rc - 1))) else .err
          | _ => .err
      | .ok _ _ => .err
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

theorem eval_opaqueCall (f : Nat) (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap)
    (tag : Nat) (argExpr : Expr) :
    eval (f + 1) ft opSem ρ h (.opaqueCall tag argExpr) =
      match eval f ft opSem ρ h argExpr with
      | .ok argVal h1 => opSem tag argVal h1
      | .err => .err
      | .outOfFuel => .outOfFuel := rfl

/-- Helper lemma: fuel monotonicity for `evalExprList`. -/
theorem evalExprList_mono
    (step1 step2 : LocalEnv → Heap → Expr → EvalRes)
    (hstep : ∀ ρ h e v h', step1 ρ h e = .ok v h' → step2 ρ h e = .ok v h')
    (ρ : LocalEnv) (h : Heap) (es : List Expr) (acc : List Val) (vs : List Val) (h' : Heap)
    (hok : evalExprList step1 ρ h es acc = .ok vs h') :
    evalExprList step2 ρ h es acc = .ok vs h' := by
  induction es generalizing h acc with
  | nil => simpa [evalExprList] using hok
  | cons e rest ih =>
      simp only [evalExprList] at hok ⊢
      cases he : step1 ρ h e with
      | ok v h1 =>
          rw [he] at hok
          rw [hstep ρ h e v h1 he]
          exact ih h1 (v :: acc) hok
      | err => rw [he] at hok; cases hok
      | outOfFuel => rw [he] at hok; cases hok

/-- Fuel monotonicity: if evaluation succeeds with `fuel`, it succeeds with the exact
    same value and heap for any `fuel' ≥ fuel`. -/
theorem eval_fuel_mono (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (ft : FnTable) (opSem : OpaqueSem) (ρ : LocalEnv) (h : Heap) (e : Expr)
    (v : Val) (h' : Heap)
    (hok : eval fuel ft opSem ρ h e = .ok v h') :
    eval fuel' ft opSem ρ h e = .ok v h' := by
  induction fuel generalizing fuel' ρ h e v h' with
  | zero => rw [eval_zero] at hok; cases hok
  | succ f ih =>
      cases fuel' with
      | zero => omega
      | succ f' =>
          have hle' : f ≤ f' := by omega
          cases e with
          | litInt n => simpa [eval_litInt] using hok
          | litBool b => simpa [eval_litBool] using hok
          | litUnit => simpa [eval_litUnit] using hok
          | var x => simpa [eval_var] using hok
          | binOp op lhs rhs =>
              rw [eval_binOp] at hok ⊢
              cases h1 : eval f ft opSem ρ h lhs with
              | ok v1 hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [ih f' hle' ρ h lhs v1 hh1 h1]; try dsimp only
                  cases h2 : eval f ft opSem ρ hh1 rhs with
                  | ok v2 hh2 =>
                      rw [h2] at hok; try dsimp only at hok
                      rw [ih f' hle' ρ hh1 rhs v2 hh2 h2]; exact hok
                  | err => rw [h2] at hok; cases hok
                  | outOfFuel => rw [h2] at hok; cases hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | ite cond tBr eBr =>
              rw [eval_ite] at hok ⊢
              cases h1 : eval f ft opSem ρ h cond with
              | ok vc hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [ih f' hle' ρ h cond vc hh1 h1]; try dsimp only
                  cases vc with
                  | boolVal b =>
                      try dsimp only at *
                      cases b with
                      | true => exact ih f' hle' ρ hh1 tBr v h' hok
                      | false => exact ih f' hle' ρ hh1 eBr v h' hok
                  | _ => cases hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | letBind x rhs body =>
              rw [eval_letBind] at hok ⊢
              cases h1 : eval f ft opSem ρ h rhs with
              | ok v1 hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [ih f' hle' ρ h rhs v1 hh1 h1]; try dsimp only
                  exact ih f' hle' (bindEnv ρ x v1) hh1 body v h' hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | seq e1 e2 =>
              rw [eval_seq] at hok ⊢
              cases h1 : eval f ft opSem ρ h e1 with
              | ok v1 hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [ih f' hle' ρ h e1 v1 hh1 h1]; try dsimp only
                  exact ih f' hle' ρ hh1 e2 v h' hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | allocEnv caps isMut =>
              rw [eval_allocEnv] at hok ⊢
              cases h1 : evalExprList (eval f ft opSem) ρ h caps [] with
              | ok vs hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [evalExprList_mono (eval f ft opSem) (eval f' ft opSem)
                    (fun ρ0 h0 e0 v0 h0' ho => ih f' hle' ρ0 h0 e0 v0 h0' ho)
                    ρ h caps [] vs hh1 h1]
                  exact hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | loadEnvSlot envExpr idx =>
              rw [eval_loadEnvSlot] at hok ⊢
              cases h1 : eval f ft opSem ρ h envExpr with
              | ok ve hh1 =>
                  rw [h1] at hok; rw [ih f' hle' ρ h envExpr ve hh1 h1]; exact hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | storeEnvSlot envExpr idx valExpr =>
              rw [eval_storeEnvSlot] at hok ⊢
              cases h1 : eval f ft opSem ρ h envExpr with
              | ok ve hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [ih f' hle' ρ h envExpr ve hh1 h1]; try dsimp only
                  cases ve with
                  | envPtr addr =>
                      try dsimp only at *
                      cases h2 : eval f ft opSem ρ hh1 valExpr with
                      | ok vv hh2 =>
                          rw [h2] at hok; try dsimp only at hok
                          rw [ih f' hle' ρ hh1 valExpr vv hh2 h2]; exact hok
                      | err => rw [h2] at hok; cases hok
                      | outOfFuel => rw [h2] at hok; cases hok
                  | _ => cases hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | mkClosure fnId envExpr =>
              rw [eval_mkClosure] at hok ⊢
              cases h1 : eval f ft opSem ρ h envExpr with
              | ok ve hh1 =>
                  rw [h1] at hok; rw [ih f' hle' ρ h envExpr ve hh1 h1]; exact hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | callIndirect closExpr argExpr =>
              rw [eval_callIndirect] at hok ⊢
              cases h1 : eval f ft opSem ρ h closExpr with
              | ok vc hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [ih f' hle' ρ h closExpr vc hh1 h1]; try dsimp only
                  cases vc with
                  | closPtr cAddr =>
                      try dsimp only at *
                      cases hlu : hh1.lookup cAddr with
                      | some obj =>
                          rw [hlu] at hok; try dsimp only at hok
                          cases obj with
                          | closBox fnId eAddr rc =>
                              by_cases hrc : rc > 0
                              · simp only [hrc, ↓reduceIte] at hok ⊢
                                cases h2 : eval f ft opSem ρ hh1 argExpr with
                                | ok va hh2 =>
                                    rw [h2] at hok; try dsimp only at hok
                                    rw [ih f' hle' ρ hh1 argExpr va hh2 h2]; try dsimp only
                                    cases hfn : ft fnId with
                                    | some fn =>
                                        rw [hfn] at hok; try dsimp only at hok
                                        exact ih f' hle' _ hh2 fn.body v h' hok
                                    | none => rw [hfn] at hok; cases hok
                                | err => rw [h2] at hok; cases hok
                                | outOfFuel => rw [h2] at hok; cases hok
                              · simp only [hrc, ↓reduceIte] at hok; cases hok
                          | envBox _ _ _ => cases hok
                      | none => rw [hlu] at hok; cases hok
                  | _ => cases hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | callDirect fnId envExpr argExpr =>
              rw [eval_callDirect] at hok ⊢
              cases h1 : eval f ft opSem ρ h envExpr with
              | ok ve hh1 =>
                  rw [h1] at hok; try dsimp only at hok
                  rw [ih f' hle' ρ h envExpr ve hh1 h1]; try dsimp only
                  cases ve with
                  | envPtr eAddr =>
                      try dsimp only at *
                      cases h2 : eval f ft opSem ρ hh1 argExpr with
                      | ok va hh2 =>
                          rw [h2] at hok; try dsimp only at hok
                          rw [ih f' hle' ρ hh1 argExpr va hh2 h2]; try dsimp only
                          cases hfn : ft fnId with
                          | some fn =>
                              rw [hfn] at hok; try dsimp only at hok
                              exact ih f' hle' _ hh2 fn.body v h' hok
                          | none => rw [hfn] at hok; cases hok
                      | err => rw [h2] at hok; cases hok
                      | outOfFuel => rw [h2] at hok; cases hok
                  | _ => cases hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | rcInc ptrExpr =>
              rw [eval_rcInc] at hok ⊢
              cases h1 : eval f ft opSem ρ h ptrExpr with
              | ok vp hh1 =>
                  rw [h1] at hok; rw [ih f' hle' ρ h ptrExpr vp hh1 h1]; exact hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | rcDec ptrExpr =>
              rw [eval_rcDec] at hok ⊢
              cases h1 : eval f ft opSem ρ h ptrExpr with
              | ok vp hh1 =>
                  rw [h1] at hok; rw [ih f' hle' ρ h ptrExpr vp hh1 h1]; exact hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok
          | opaqueCall tag argExpr =>
              rw [eval_opaqueCall] at hok ⊢
              cases h1 : eval f ft opSem ρ h argExpr with
              | ok va hh1 =>
                  rw [h1] at hok; rw [ih f' hle' ρ h argExpr va hh1 h1]; exact hok
              | err => rw [h1] at hok; cases hok
              | outOfFuel => rw [h1] at hok; cases hok

/-! ============================================================================
    Part 2: Partial-Bijection Heap Simulation (`HeapSim`) & Value Simulation (`ValSim`)
    ============================================================================ -/

/-- Partial address bijection mapping surviving original heap addresses to
    optimized heap addresses. Eliminated private boxes map to `none`. -/
abbrev AddrInj := Nat → Option Nat

/-- Identity injection on all addresses below `bound`. -/
def idInj (bound : Nat) : AddrInj :=
  fun a => if a < bound then some a else none

/-- Extend a partial injection with a fresh correlated pair `(a1, a2)`. -/
def extendInj (R : AddrInj) (a1 a2 : Nat) : AddrInj :=
  fun a => if a == a1 then some a2 else R a

/-- Monotonicity of partial injections: `R'` agrees with `R` on every mapped address. -/
def InjExtends (R R' : AddrInj) : Prop :=
  ∀ a1 a2, R a1 = some a2 → R' a1 = some a2

theorem injExtends_refl (R : AddrInj) : InjExtends R R :=
  fun _ _ h => h

theorem injExtends_trans {R1 R2 R3 : AddrInj}
    (h12 : InjExtends R1 R2) (h23 : InjExtends R2 R3) : InjExtends R1 R3 :=
  fun a1 a2 h => h23 a1 a2 (h12 a1 a2 h)

/-- Value simulation under partial address bijection `R`. -/
def ValSim (R : AddrInj) : Val → Val → Prop
  | .intVal n1,   .intVal n2   => n1 = n2
  | .boolVal b1,  .boolVal b2  => b1 = b2
  | .unitVal,     .unitVal     => True
  | .envPtr a1,   .envPtr a2   => R a1 = some a2
  | .closPtr a1,  .closPtr a2  => R a1 = some a2
  | _,            _            => False

/-- Scalar values related by `ValSim` are identically equal. -/
theorem valSim_scalar_eq {R : AddrInj} {v1 v2 : Val}
    (hsim : ValSim R v1 v2) (hsc : v1.isScalar = true) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp [Val.isScalar, ValSim] at hsc hsim ⊢ <;> exact hsim

/-- Value simulation is monotone under injection extension. -/
theorem valSim_mono {R R' : AddrInj} (hext : InjExtends R R') {v1 v2 : Val}
    (hsim : ValSim R v1 v2) : ValSim R' v1 v2 := by
  cases v1 <;> cases v2 <;> simp [ValSim] at hsim ⊢
  · exact hsim
  · exact hsim
  · exact hext _ _ hsim
  · exact hext _ _ hsim

/-- List-level value simulation. -/
def ValListSim (R : AddrInj) : List Val → List Val → Prop
  | [], [] => True
  | v1 :: vs1, v2 :: vs2 => ValSim R v1 v2 ∧ ValListSim R vs1 vs2
  | _, _ => False

theorem valListSim_mono {R R' : AddrInj} (hext : InjExtends R R') {vs1 vs2 : List Val}
    (hsim : ValListSim R vs1 vs2) : ValListSim R' vs1 vs2 := by
  induction vs1 generalizing vs2 with
  | nil => cases vs2 with | nil => trivial | cons _ _ => exact hsim
  | cons v1 rest1 ih =>
      cases vs2 with
      | nil => exact hsim
      | cons v2 rest2 => exact ⟨valSim_mono hext hsim.1, ih hsim.2⟩

theorem valListSim_getElem? {R : AddrInj} {vs1 vs2 : List Val}
    (hsim : ValListSim R vs1 vs2) (idx : Nat) :
    match vs1[idx]?, vs2[idx]? with
    | some v1, some v2 => ValSim R v1 v2
    | none, none => True
    | _, _ => False := by
  induction vs1 generalizing vs2 idx with
  | nil => cases vs2 with | nil => simp | cons _ _ => cases hsim
  | cons v1 rest1 ih =>
      cases vs2 with
      | nil => cases hsim
      | cons v2 rest2 =>
          cases idx with
          | zero => exact hsim.1
          | succ n => exact ih hsim.2 n

theorem valListSim_setSlot {R : AddrInj} {vs1 vs2 : List Val} {v1 v2 : Val}
    (hsim : ValListSim R vs1 vs2) (hv : ValSim R v1 v2) (idx : Nat) :
    match setSlot vs1 idx v1, setSlot vs2 idx v2 with
    | some ws1, some ws2 => ValListSim R ws1 ws2
    | none, none => True
    | _, _ => False := by
  induction vs1 generalizing vs2 idx with
  | nil => cases vs2 with | nil => simp [setSlot] | cons _ _ => cases hsim
  | cons x1 rest1 ih =>
      cases vs2 with
      | nil => cases hsim
      | cons x2 rest2 =>
          cases idx with
          | zero => simp only [setSlot]; exact ⟨hv, hsim.2⟩
          | succ n =>
              simp only [setSlot]
              have hrec := ih hsim.2 n
              cases hs1 : setSlot rest1 n v1 <;> cases hs2 : setSlot rest2 n v2
              · trivial
              · rw [hs1, hs2] at hrec; cases hrec
              · rw [hs1, hs2] at hrec; cases hrec
              · rw [hs1, hs2] at hrec; exact ⟨hsim.1, hrec⟩

theorem valListSim_reverse {R : AddrInj} {vs1 vs2 : List Val}
    (hsim : ValListSim R vs1 vs2) : ValListSim R vs1.reverse vs2.reverse := by
  have haux : ∀ a1 a2 b1 b2, ValListSim R a1 a2 → ValListSim R b1 b2 →
      ValListSim R (a1.reverseAux b1) (a2.reverseAux b2) := by
    intro a1
    induction a1 with
    | nil => intro a2 b1 b2 ha hb; cases a2 with | nil => exact hb | cons _ _ => cases ha
    | cons x1 xs1 ih =>
        intro a2 b1 b2 ha hb
        cases a2 with
        | nil => cases ha
        | cons x2 xs2 => exact ih xs2 (x1 :: b1) (x2 :: b2) ha.2 ⟨ha.1, hb⟩
  exact haux vs1 vs2 [] [] hsim trivial

/-- Heap object simulation under partial bijection `R`. -/
def ObjSim (R : AddrInj) : HeapObj → HeapObj → Prop
  | .envBox s1 rc1 m1, .envBox s2 rc2 m2 =>
      ValListSim R s1 s2 ∧ rc1 = rc2 ∧ m1 = m2
  | .closBox f1 e1 rc1, .closBox f2 e2 rc2 =>
      f1 = f2 ∧ R e1 = some e2 ∧ rc1 = rc2
  | _, _ => False

theorem objSim_mono {R R' : AddrInj} (hext : InjExtends R R') {o1 o2 : HeapObj}
    (hsim : ObjSim R o1 o2) : ObjSim R' o1 o2 := by
  cases o1 <;> cases o2 <;> simp [ObjSim] at hsim ⊢
  · exact ⟨valListSim_mono hext hsim.1, hsim.2.1, hsim.2.2⟩
  · exact ⟨hsim.1, hext _ _ hsim.2.1, hsim.2.2⟩

/-- Heap simulation under partial bijection `R`. -/
structure HeapSim (R : AddrInj) (h1 h2 : Heap) : Prop where
  wf1    : HeapWF h1
  wf2    : HeapWF h2
  domLt  : ∀ a1 a2, R a1 = some a2 → a1 < h1.nextAddr ∧ a2 < h2.nextAddr
  inj    : ∀ a1 a1' a2, R a1 = some a2 → R a1' = some a2 → a1 = a1'
  cellOk : ∀ a1 a2, R a1 = some a2 →
    match h1.lookup a1, h2.lookup a2 with
    | some o1, some o2 => ObjSim R o1 o2
    | none, none => True
    | _, _ => False

/-- Heap simulation is preserved when only `h1` allocates a fresh private box. -/
theorem heapSim_alloc_left_private {R : AddrInj} {h1 h2 : Heap}
    (hsim : HeapSim R h1 h2) (obj : HeapObj) :
    HeapSim R (h1.alloc obj).2 h2 ∧ R (h1.alloc obj).1 = none := by
  have hnone : R h1.nextAddr = none := by
    cases hR : R h1.nextAddr with
    | none => rfl
    | some a2 => have hlt := (hsim.domLt h1.nextAddr a2 hR).1; omega
  refine ⟨?_, hnone⟩
  refine
    { wf1 := heapWF_alloc h1 obj hsim.wf1
      wf2 := hsim.wf2
      domLt := fun a1 a2 hR => by
        have hb := hsim.domLt a1 a2 hR
        exact ⟨by simp only [alloc_nextAddr]; omega, hb.2⟩
      inj := hsim.inj
      cellOk := fun a1 a2 hR => by
        have hb := hsim.domLt a1 a2 hR
        have hne : a1 ≠ h1.nextAddr := by omega
        rw [lookup_alloc_ne h1 obj a1 hne]
        exact hsim.cellOk a1 a2 hR }

/-- Heap simulation is preserved when both `h1` and `h2` allocate correlated objects. -/
theorem heapSim_alloc_both {R : AddrInj} {h1 h2 : Heap}
    (hsim : HeapSim R h1 h2) {o1 o2 : HeapObj} (ho : ObjSim R o1 o2) :
    let (a1, h1') := h1.alloc o1
    let (a2, h2') := h2.alloc o2
    let R' := extendInj R a1 a2
    InjExtends R R' ∧ R' a1 = some a2 ∧ HeapSim R' h1' h2' := by
  try dsimp only
  have hext : InjExtends R (extendInj R h1.nextAddr h2.nextAddr) := by
    intro b1 b2 hR
    have hb := hsim.domLt b1 b2 hR
    have hbeq : (b1 == h1.nextAddr) = false := by
      cases hEq : (b1 == h1.nextAddr)
      · rfl
      · exfalso; have := eq_of_beq hEq; omega
    simp [extendInj, hbeq, hR]
  have hself : extendInj R h1.nextAddr h2.nextAddr h1.nextAddr = some h2.nextAddr := by
    simp [extendInj]
  refine ⟨hext, hself, ?_⟩
  refine
    { wf1 := heapWF_alloc h1 o1 hsim.wf1
      wf2 := heapWF_alloc h2 o2 hsim.wf2
      domLt := fun b1 b2 hR => by
        by_cases hEq : b1 = h1.nextAddr
        · subst hEq
          simp [extendInj] at hR
          subst hR
          simp only [alloc_nextAddr]; omega
        · simp [extendInj, hEq] at hR
          have hb := hsim.domLt b1 b2 hR
          exact ⟨by simp only [alloc_nextAddr]; omega, by simp only [alloc_nextAddr]; omega⟩
      inj := fun b1 b1' b2 hR1 hR2 => by
        by_cases h1Eq : b1 = h1.nextAddr <;> by_cases h2Eq : b1' = h1.nextAddr
        · rw [h1Eq, h2Eq]
        · subst h1Eq
          simp [extendInj] at hR1
          simp [extendInj, h2Eq] at hR2
          subst hR1
          have hb := (hsim.domLt b1' h2.nextAddr hR2).2; omega
        · subst h2Eq
          simp [extendInj, h1Eq] at hR1
          simp [extendInj] at hR2
          subst hR2
          have hb := (hsim.domLt b1 h2.nextAddr hR1).2; omega
        · simp [extendInj, h1Eq] at hR1
          simp [extendInj, h2Eq] at hR2
          exact hsim.inj b1 b1' b2 hR1 hR2
      cellOk := fun b1 b2 hR => by
        by_cases hEq : b1 = h1.nextAddr
        · subst hEq
          simp [extendInj] at hR
          subst hR
          have h1s := lookup_alloc_self h1 o1; have h2s := lookup_alloc_self h2 o2
          simp only [alloc_fst] at h1s h2s ⊢; rw [h1s, h2s]
          exact objSim_mono hext ho
        · simp [extendInj, hEq] at hR
          have hb := hsim.domLt b1 b2 hR
          have hne2 : b2 ≠ h2.nextAddr := by omega
          rw [lookup_alloc_ne h1 o1 b1 hEq, lookup_alloc_ne h2 o2 b2 hne2]
          have hc := hsim.cellOk b1 b2 hR
          cases hl1 : h1.lookup b1 <;> cases hl2 : h2.lookup b2
          · trivial
          · rw [hl1, hl2] at hc; cases hc
          · rw [hl1, hl2] at hc; cases hc
          · rw [hl1, hl2] at hc; exact objSim_mono hext hc }

/-- Heap simulation is preserved when updating a correlated pair of cells `(a1, a2)`. -/
theorem heapSim_update_both {R : AddrInj} {h1 h2 : Heap}
    (hsim : HeapSim R h1 h2) {a1 a2 : Nat} (hR : R a1 = some a2)
    {o1 o2 : HeapObj} (ho : ObjSim R o1 o2) :
    HeapSim R (h1.update a1 o1) (h2.update a2 o2) := by
  have hb := hsim.domLt a1 a2 hR
  refine
    { wf1 := heapWF_update h1 a1 o1 hsim.wf1 hb.1
      wf2 := heapWF_update h2 a2 o2 hsim.wf2 hb.2
      domLt := hsim.domLt
      inj := hsim.inj
      cellOk := fun b1 b2 hRb => by
        by_cases hEq : b1 = a1
        · subst hEq; rw [hR] at hRb; cases hRb
          rw [lookup_update_self, lookup_update_self]; exact ho
        · have hne2 : b2 ≠ a2 := fun h2Eq => hEq (hsim.inj b1 a1 b2 hRb (h2Eq ▸ hR))
          rw [lookup_update_ne h1 a1 b1 o1 hEq, lookup_update_ne h2 a2 b2 o2 hne2]
          exact hsim.cellOk b1 b2 hRb }

/-- Heap simulation is preserved when RC-updating a correlated pair of cells `(a1, a2)`. -/
theorem heapSim_updateRc_both {R : AddrInj} {h1 h2 : Heap}
    (hsim : HeapSim R h1 h2) {a1 a2 : Nat} (hR : R a1 = some a2)
    {o1 o2 : HeapObj} (ho : ObjSim R o1 o2) :
    HeapSim R (h1.updateRc a1 o1) (h2.updateRc a2 o2) := by
  have hb := hsim.domLt a1 a2 hR
  refine
    { wf1 := heapWF_updateRc h1 a1 o1 hsim.wf1 hb.1
      wf2 := heapWF_updateRc h2 a2 o2 hsim.wf2 hb.2
      domLt := hsim.domLt
      inj := hsim.inj
      cellOk := fun b1 b2 hRb => by
        by_cases hEq : b1 = a1
        · subst hEq; rw [hR] at hRb; cases hRb
          rw [lookup_updateRc_self, lookup_updateRc_self]; exact ho
        · have hne2 : b2 ≠ a2 := fun h2Eq => hEq (hsim.inj b1 a1 b2 hRb (h2Eq ▸ hR))
          rw [lookup_updateRc_ne h1 a1 b1 o1 hEq, lookup_updateRc_ne h2 a2 b2 o2 hne2]
          exact hsim.cellOk b1 b2 hRb }

/-- Heap simulation is preserved when RC-updating a private (unmapped) cell in `h1` only. -/
theorem heapSim_updateRc_left_private {R : AddrInj} {h1 h2 : Heap}
    (hsim : HeapSim R h1 h2) {privAddr : Nat}
    (hpriv : R privAddr = none) (hlt : privAddr < h1.nextAddr) (obj : HeapObj) :
    HeapSim R (h1.updateRc privAddr obj) h2 := by
  refine
    { wf1 := heapWF_updateRc h1 privAddr obj hsim.wf1 hlt
      wf2 := hsim.wf2
      domLt := hsim.domLt
      inj := hsim.inj
      cellOk := fun b1 b2 hRb => by
        have hne : b1 ≠ privAddr := fun hEq => by subst hEq; rw [hpriv] at hRb; cases hRb
        rw [lookup_updateRc_ne h1 privAddr b1 obj hne]
        exact hsim.cellOk b1 b2 hRb }

/-- An opaque external oracle is parametric if it preserves `HeapSim`, `ValSim`,
    monotonicity of `nextAddr`/`allocCount`/`rcOps`, exact allocation-count delta,
    and never inspects or modifies unmapped private cells below `h1.nextAddr`. -/
def OpaqueParametric (opSem : OpaqueSem) : Prop :=
  ∀ tag R h1 h2 v1 v2 v1' h1',
    HeapSim R h1 h2 →
    ValSim R v1 v2 →
    opSem tag v1 h1 = .ok v1' h1' →
    ∃ R' v2' h2',
      InjExtends R R' ∧
      opSem tag v2 h2 = .ok v2' h2' ∧
      ValSim R' v1' v2' ∧
      HeapSim R' h1' h2' ∧
      h1.nextAddr ≤ h1'.nextAddr ∧
      h1'.allocCount - h1.allocCount = h2'.allocCount - h2.allocCount ∧
      h1.allocCount ≤ h1'.allocCount ∧
      h2.allocCount ≤ h2'.allocCount ∧
      h2'.rcOps - h2.rcOps ≤ h1'.rcOps - h1.rcOps ∧
      h1.rcOps ≤ h1'.rcOps ∧
      h2.rcOps ≤ h2'.rcOps ∧
      (∀ pa, pa < h1.nextAddr → R pa = none →
        h1'.lookup pa = h1.lookup pa ∧ R' pa = none)

/-- `pureOpaqueSem` is parametric. -/
theorem pureOpaqueSem_parametric : OpaqueParametric pureOpaqueSem := by
  intro tag R h1 h2 v1 v2 v1' h1' hsim hv hop
  cases v1 <;> simp [pureOpaqueSem] at hop
  cases v2 <;> simp [ValSim] at hv
  subst hv
  rcases hop with ⟨rfl, rfl⟩
  exact ⟨R, .intVal (_ + Int.ofNat tag), h2, injExtends_refl R,
         rfl, rfl, hsim, Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
         by omega, Nat.le_refl _, Nat.le_refl _,
         fun _ _ hnone => ⟨rfl, hnone⟩⟩

/-- Reflexive `HeapSim` on the empty heap under `idInj 0`. -/
theorem heapSim_empty : HeapSim (idInj 0) Heap.empty Heap.empty :=
  { wf1 := heapWF_empty
    wf2 := heapWF_empty
    domLt := fun _ _ hR => by simp [idInj] at hR
    inj := fun _ _ _ hR => by simp [idInj] at hR
    cellOk := fun _ _ hR => by simp [idInj] at hR }

/-! ============================================================================
    Part 3: Closure Provenance Analysis & Monomorphic Devirtualization Soundness
    ============================================================================ -/

/-- Static provenance of a local closure variable (mirrors `ir_opt_devirt.zed`). -/
inductive ClosProv where
  | unknown
  | known (fnId : FnId) (envVar : VarId)
  deriving DecidableEq, Repr

/-- Provenance environment mapping local variables to static closure targets. -/
abbrev ProvEnv := VarId → ClosProv

/-- Empty provenance environment (everything unknown). -/
def emptyProv : ProvEnv := fun _ => .unknown

/-- Bind a variable's closure provenance. -/
def setProv (p : ProvEnv) (x : VarId) (cp : ClosProv) : ProvEnv :=
  fun y => if y == x then cp else p y

/-- Join two closure provenances across control-flow merges (`IR_SELECT` / `IR_BLOCK_PARAM`). -/
def provJoin (p1 p2 : ClosProv) : ClosProv :=
  match p1, p2 with
  | .known f1 e1, .known f2 e2 =>
      if f1 == f2 && e1 == e2 then .known f1 e1 else .unknown
  | _, _ => .unknown

/-- Semantic soundness invariant for a provenance environment `penv`. -/
def ProvSound (ρ : LocalEnv) (h : Heap) (penv : ProvEnv) : Prop :=
  ∀ x fnId envVar,
    penv x = .known fnId envVar →
    ∃ cAddr eAddr rc,
      lookupEnv ρ x = some (.closPtr cAddr) ∧
      lookupEnv ρ envVar = some (.envPtr eAddr) ∧
      h.lookup cAddr = some (.closBox fnId eAddr rc) ∧
      rc > 0

/-- Devirtualize a single indirect call site when the callee variable has known
    monomorphic provenance and the enclosing function is not `@cryptosafe`. -/
def devirtCallSite (isCryptosafe : Bool) (penv : ProvEnv) (e : Expr) : Expr :=
  if isCryptosafe then e
  else
    match e with
    | .callIndirect (.var c) arg =>
        match penv c with
        | .known fnId envVar => .callDirect fnId (.var envVar) arg
        | .unknown => e
    | _ => e

/-- `@cryptosafe` functions are skipped verbatim by devirtualization. -/
theorem devirtCallSite_cryptosafe_noop (penv : ProvEnv) (e : Expr) :
    devirtCallSite true penv e = e := rfl

/-- Main single-site devirtualization soundness theorem:
    rewriting `callIndirect (.var c) arg` to `callDirect fnId (.var envVar) arg`
    under `ProvSound` preserves the EXACT evaluation result (value AND heap). -/
theorem devirt_callIndirect_exact_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (ρ : LocalEnv) (h : Heap) (penv : ProvEnv)
    (c : VarId) (arg : Expr)
    (hprov : ProvSound ρ h penv) :
    eval (fuel + 2) ft opSem ρ h (devirtCallSite false penv (.callIndirect (.var c) arg)) =
    eval (fuel + 2) ft opSem ρ h (.callIndirect (.var c) arg) := by
  simp only [devirtCallSite, Bool.false_eq_true, ↓reduceIte]
  cases hp : penv c with
  | unknown => rfl
  | known fnId envVar =>
      rcases hprov c fnId envVar hp with ⟨cAddr, eAddr, rc, hc, he, hbox, hrc⟩
      rw [eval_callDirect, eval_callIndirect, eval_var, eval_var, hc, he]
      simp only [hbox, hrc, ↓reduceIte]

/-- Devirtualization across a uniform `ite` merge:
    if both branches of an `ite` produce a closure with the same `(fnId, envVar)` provenance,
    joining them via `provJoin` preserves `known fnId envVar` and devirtualization is exact. -/
theorem devirt_uniform_ite_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (ρ : LocalEnv) (h : Heap) (cond : Expr)
    (c envVar : VarId) (fnId : FnId) (arg : Expr)
    (hne : c ≠ envVar) :
    let orig := Expr.letBind c
      (.ite cond (.mkClosure fnId (.var envVar)) (.mkClosure fnId (.var envVar)))
      (.callIndirect (.var c) arg)
    let opt := Expr.letBind c
      (.ite cond (.mkClosure fnId (.var envVar)) (.mkClosure fnId (.var envVar)))
      (.callDirect fnId (.var envVar) arg)
    eval (fuel + 4) ft opSem ρ h opt =
    eval (fuel + 4) ft opSem ρ h orig := by
  try dsimp only
  rw [eval_letBind, eval_letBind, eval_ite]
  cases eval (fuel + 2) ft opSem ρ h cond with
  | err => rfl
  | outOfFuel => rfl
  | ok vc h1 =>
      cases vc with
      | boolVal b =>
          cases b <;> (
            dsimp only
            rw [eval_mkClosure, eval_var]
            cases he : lookupEnv ρ envVar with
            | none => rfl
            | some ve =>
                cases ve with
                | envPtr eAddr =>
                    dsimp only
                    rw [eval_callDirect, eval_callIndirect, eval_var, eval_var,
                        lookupEnv_bind_self, lookupEnv_bind_ne ρ c envVar _ (Ne.symm hne), he]
                    dsimp only
                    rw [lookup_alloc_self]
                    simp only [Nat.zero_lt_one, ↓reduceIte]
                | _ => rfl)
      | _ => rfl

/-- Let-chain closure devirtualization theorem:
    `let c = mkClosure fnId (var envVar) in callIndirect (var c) arg`
    devirtualizes to `let c = mkClosure fnId (var envVar) in callDirect fnId (var envVar) arg`
    with identical value and heap (for `c ≠ envVar`). -/
theorem devirt_mkClosure_let_chain_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (ρ : LocalEnv) (h : Heap)
    (c envVar : VarId) (fnId : FnId) (arg : Expr)
    (hne : c ≠ envVar) :
    eval (fuel + 3) ft opSem ρ h
      (.letBind c (.mkClosure fnId (.var envVar)) (.callDirect fnId (.var envVar) arg)) =
    eval (fuel + 3) ft opSem ρ h
      (.letBind c (.mkClosure fnId (.var envVar)) (.callIndirect (.var c) arg)) := by
  rw [eval_letBind, eval_letBind, eval_mkClosure, eval_var]
  cases he : lookupEnv ρ envVar with
  | none => rfl
  | some ve =>
      cases ve with
      | envPtr eAddr =>
          dsimp only
          rw [eval_callDirect, eval_callIndirect, eval_var, eval_var,
              lookupEnv_bind_self, lookupEnv_bind_ne ρ c envVar _ (Ne.symm hne), he]
          dsimp only
          rw [lookup_alloc_self]
          simp only [Nat.zero_lt_one, ↓reduceIte]
      | _ => rfl

/-! ============================================================================
    Part 4: Devirtualized Known-Target Inlining Soundness (`ir_opt_inline`)
    ============================================================================ -/

/-- Decidable check whether variable `x` occurs free in expression `e`. -/
def varFreeIn (x : VarId) : Expr → Bool
  | .litInt _ => false
  | .litBool _ => false
  | .litUnit => false
  | .var y => x == y
  | .binOp _ lhs rhs => varFreeIn x lhs || varFreeIn x rhs
  | .ite c t e => varFreeIn x c || varFreeIn x t || varFreeIn x e
  | .letBind y rhs body => varFreeIn x rhs || (if x == y then false else varFreeIn x body)
  | .seq e1 e2 => varFreeIn x e1 || varFreeIn x e2
  | .allocEnv caps _ => caps.any (varFreeIn x)
  | .loadEnvSlot envExpr _ => varFreeIn x envExpr
  | .storeEnvSlot envExpr _ valExpr => varFreeIn x envExpr || varFreeIn x valExpr
  | .mkClosure _ envExpr => varFreeIn x envExpr
  | .callIndirect c a => varFreeIn x c || varFreeIn x a
  | .callDirect _ e a => varFreeIn x e || varFreeIn x a
  | .rcInc p => varFreeIn x p
  | .rcDec p => varFreeIn x p
  | .opaqueCall _ a => varFreeIn x a

/-- Coincidence helper for `evalExprList`. -/
theorem evalExprList_coincide
    (step1 step2 : LocalEnv → Heap → Expr → EvalRes)
    (ρ1 ρ2 : LocalEnv) (h : Heap) (es : List Expr) (acc : List Val)
    (heq : ∀ e, e ∈ es → ∀ h0, step1 ρ1 h0 e = step2 ρ2 h0 e) :
    evalExprList step1 ρ1 h es acc = evalExprList step2 ρ2 h es acc := by
  induction es generalizing h acc with
  | nil => rfl
  | cons e rest ih =>
      simp only [evalExprList]
      rw [heq e (List.Mem.head rest) h]
      cases step2 ρ2 h e with
      | ok v h1 => exact ih h1 (v :: acc) (fun e' hm => heq e' (List.Mem.tail e hm))
      | err => rfl
      | outOfFuel => rfl

/-- Coincidence Lemma: if two local environments `ρ1` and `ρ2` agree on every free
    variable of `e`, then `eval` produces the exact same result in both environments. -/
theorem eval_env_coincide (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (ρ1 ρ2 : LocalEnv) (h : Heap) (e : Expr)
    (hagree : ∀ x, varFreeIn x e = true → lookupEnv ρ1 x = lookupEnv ρ2 x) :
    eval fuel ft opSem ρ1 h e = eval fuel ft opSem ρ2 h e := by
  induction fuel generalizing ρ1 ρ2 h e with
  | zero => rfl
  | succ f ih =>
      cases e with
      | litInt _ => rfl
      | litBool _ => rfl
      | litUnit => rfl
      | var x =>
          rw [eval_var, eval_var, hagree x (by simp [varFreeIn])]
      | binOp op lhs rhs =>
          rw [eval_binOp, eval_binOp]
          rw [ih ρ1 ρ2 h lhs (fun x hx => hagree x (by simp [varFreeIn, hx]))]
          cases eval f ft opSem ρ2 h lhs with
          | ok _ h1 => dsimp only; rw [ih ρ1 ρ2 h1 rhs (fun x hx => hagree x (by simp [varFreeIn, hx]))]
          | err => rfl
          | outOfFuel => rfl
      | ite cond tBr eBr =>
          rw [eval_ite, eval_ite]
          rw [ih ρ1 ρ2 h cond (fun x hx => hagree x (by simp [varFreeIn, hx]))]
          cases eval f ft opSem ρ2 h cond with
          | ok vc h1 =>
              cases vc with
              | boolVal b =>
                  try dsimp only at *
                  cases b with
                  | true => exact ih ρ1 ρ2 h1 tBr (fun x hx => hagree x (by simp [varFreeIn, hx]))
                  | false => exact ih ρ1 ρ2 h1 eBr (fun x hx => hagree x (by simp [varFreeIn, hx]))
              | _ => rfl
          | err => rfl
          | outOfFuel => rfl
      | letBind x rhs body =>
          rw [eval_letBind, eval_letBind]
          rw [ih ρ1 ρ2 h rhs (fun y hy => hagree y (by simp [varFreeIn, hy]))]
          cases eval f ft opSem ρ2 h rhs with
          | ok v1 h1 =>
              refine ih (bindEnv ρ1 x v1) (bindEnv ρ2 x v1) h1 body ?_
              intro y hy
              by_cases hEq : y = x
              · subst hEq; simp [lookupEnv_bind_self]
              · rw [lookupEnv_bind_ne ρ1 x y v1 hEq, lookupEnv_bind_ne ρ2 x y v1 hEq]
                have hbeq : (y == x) = false := by
                  cases hB : (y == x)
                  · rfl
                  · exfalso; exact hEq (eq_of_beq hB)
                exact hagree y (by simp [varFreeIn, hbeq, hy])
          | err => rfl
          | outOfFuel => rfl
      | seq e1 e2 =>
          rw [eval_seq, eval_seq]
          rw [ih ρ1 ρ2 h e1 (fun x hx => hagree x (by simp [varFreeIn, hx]))]
          cases eval f ft opSem ρ2 h e1 with
          | ok _ h1 => exact ih ρ1 ρ2 h1 e2 (fun x hx => hagree x (by simp [varFreeIn, hx]))
          | err => rfl
          | outOfFuel => rfl
      | allocEnv caps isMut =>
          rw [eval_allocEnv, eval_allocEnv]
          have hlist : evalExprList (eval f ft opSem) ρ1 h caps [] =
                       evalExprList (eval f ft opSem) ρ2 h caps [] := by
            refine evalExprList_coincide (eval f ft opSem) (eval f ft opSem) ρ1 ρ2 h caps [] ?_
            intro ei hmem h0
            refine ih ρ1 ρ2 h0 ei ?_
            intro x hx
            apply hagree x
            simp only [varFreeIn, List.any_eq_true]
            exact ⟨ei, hmem, hx⟩
          rw [hlist]
      | loadEnvSlot envExpr idx =>
          rw [eval_loadEnvSlot, eval_loadEnvSlot]
          rw [ih ρ1 ρ2 h envExpr (fun x hx => hagree x (by simp [varFreeIn, hx]))]
      | storeEnvSlot envExpr idx valExpr =>
          rw [eval_storeEnvSlot, eval_storeEnvSlot]
          rw [ih ρ1 ρ2 h envExpr (fun x hx => hagree x (by simp [varFreeIn, hx]))]
          cases eval f ft opSem ρ2 h envExpr with
          | ok ve h1 =>
              cases ve with
              | envPtr _ => dsimp only; rw [ih ρ1 ρ2 h1 valExpr (fun x hx => hagree x (by simp [varFreeIn, hx]))]
              | _ => rfl
          | err => rfl
          | outOfFuel => rfl
      | mkClosure fnId envExpr =>
          rw [eval_mkClosure, eval_mkClosure]
          rw [ih ρ1 ρ2 h envExpr (fun x hx => hagree x (by simp [varFreeIn, hx]))]
      | callIndirect c a =>
          rw [eval_callIndirect, eval_callIndirect]
          rw [ih ρ1 ρ2 h c (fun x hx => hagree x (by simp [varFreeIn, hx]))]
          cases eval f ft opSem ρ2 h c with
          | ok vc h1 =>
              cases vc with
              | closPtr cAddr =>
                  try dsimp only at *
                  cases h1.lookup cAddr with
                  | some obj =>
                      cases obj with
                      | closBox _ _ rc =>
                          by_cases hrc : rc > 0
                          · simp only [hrc, ↓reduceIte]
                            rw [ih ρ1 ρ2 h1 a (fun x hx => hagree x (by simp [varFreeIn, hx]))]
                          · simp only [hrc, ↓reduceIte]
                      | envBox _ _ _ => rfl
                  | none => rfl
              | _ => rfl
          | err => rfl
          | outOfFuel => rfl
      | callDirect fnId envExpr argExpr =>
          rw [eval_callDirect, eval_callDirect]
          rw [ih ρ1 ρ2 h envExpr (fun x hx => hagree x (by simp [varFreeIn, hx]))]
          cases eval f ft opSem ρ2 h envExpr with
          | ok ve h1 =>
              cases ve with
              | envPtr _ => dsimp only; rw [ih ρ1 ρ2 h1 argExpr (fun x hx => hagree x (by simp [varFreeIn, hx]))]
              | _ => rfl
          | err => rfl
          | outOfFuel => rfl
      | rcInc p =>
          rw [eval_rcInc, eval_rcInc]
          rw [ih ρ1 ρ2 h p (fun x hx => hagree x (by simp [varFreeIn, hx]))]
      | rcDec p =>
          rw [eval_rcDec, eval_rcDec]
          rw [ih ρ1 ρ2 h p (fun x hx => hagree x (by simp [varFreeIn, hx]))]
      | opaqueCall tag a =>
          rw [eval_opaqueCall, eval_opaqueCall]
          rw [ih ρ1 ρ2 h a (fun x hx => hagree x (by simp [varFreeIn, hx]))]

/-- Predicate asserting a callee function body is closed under its formal parameters. -/
def CalleeClosed (fn : FnDef) : Prop :=
  ∀ x, varFreeIn x fn.body = true → x = fn.envParam ∨ x = fn.argParam

/-- Eligibility gate for inlining a known closure target (`ir_opt_inline.zed`). -/
def InlineEligible (fn : FnDef) : Prop :=
  fn.isCryptosafe = false ∧
  fn.isRecursive = false ∧
  fn.envParam ≠ fn.argParam ∧
  CalleeClosed fn

/-- Inline a devirtualized direct call into the caller using `letBind`. -/
def inlineDirectCall (ft : FnTable) (e : Expr) : Expr :=
  match e with
  | .callDirect fnId envExpr argExpr =>
      match ft fnId with
      | some fn =>
          if fn.isCryptosafe || fn.isRecursive || (fn.envParam == fn.argParam) ||
             varFreeIn fn.envParam argExpr then
            e
          else
            .letBind fn.envParam envExpr (.letBind fn.argParam argExpr fn.body)
      | none => e
  | _ => e

/-- Main direct-call inlining soundness theorem. -/
theorem inline_direct_call_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (ρ : LocalEnv) (h : Heap) (fnId : FnId) (envExpr argExpr : Expr)
    (fn : FnDef) (hft : ft fnId = some fn)
    (helig : InlineEligible fn)
    (hfresh : varFreeIn fn.envParam argExpr = false)
    (v : Val) (h' : Heap)
    (hok : eval (fuel + 1) ft opSem ρ h (.callDirect fnId envExpr argExpr) = .ok v h') :
    eval (fuel + 2) ft opSem ρ h (inlineDirectCall ft (.callDirect fnId envExpr argExpr)) = .ok v h' := by
  rcases helig with ⟨hcrypt, hrec, hne, hclosed⟩
  have hbeq : (fn.envParam == fn.argParam) = false := by
    cases hB : (fn.envParam == fn.argParam)
    · rfl
    · exfalso; exact hne (eq_of_beq hB)
  simp only [inlineDirectCall, hft, hcrypt, hrec, hbeq, hfresh, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [eval_callDirect] at hok
  rw [eval_letBind]
  cases he : eval fuel ft opSem ρ h envExpr with
  | err => rw [he] at hok; cases hok
  | outOfFuel => rw [he] at hok; cases hok
  | ok ve h1 =>
      rw [he] at hok; try dsimp only at hok
      rw [eval_fuel_mono fuel (fuel + 1) (Nat.le_succ fuel) ft opSem ρ h envExpr ve h1 he]
      try dsimp only
      cases ve with
      | envPtr eAddr =>
          try dsimp only at *
          rw [eval_letBind]
          cases ha : eval fuel ft opSem ρ h1 argExpr with
          | err => rw [ha] at hok; cases hok
          | outOfFuel => rw [ha] at hok; cases hok
          | ok va h2 =>
              rw [ha] at hok; try dsimp only at hok
              rw [hft] at hok; try dsimp only at hok
              have ha' : eval fuel ft opSem (bindEnv ρ fn.envParam (.envPtr eAddr)) h1 argExpr =
                         eval fuel ft opSem ρ h1 argExpr := by
                refine eval_env_coincide fuel ft opSem _ _ h1 argExpr ?_
                intro x hx
                have hxne : x ≠ fn.envParam := fun hEq => by subst hEq; rw [hfresh] at hx; cases hx
                exact lookupEnv_bind_ne ρ fn.envParam x (.envPtr eAddr) hxne
              rw [ha', ha]; try dsimp only
              have hbody : eval fuel ft opSem
                  (bindEnv (bindEnv ρ fn.envParam (.envPtr eAddr)) fn.argParam va) h2 fn.body =
                  eval fuel ft opSem
                  (bindEnv (bindEnv [] fn.envParam (.envPtr eAddr)) fn.argParam va) h2 fn.body := by
                refine eval_env_coincide fuel ft opSem _ _ h2 fn.body ?_
                intro x hx
                rcases hclosed x hx with rfl | rfl
                · rw [lookupEnv_bind_ne _ fn.argParam fn.envParam va hne,
                      lookupEnv_bind_ne _ fn.argParam fn.envParam va hne,
                      lookupEnv_bind_self, lookupEnv_bind_self]
                · rw [lookupEnv_bind_self, lookupEnv_bind_self]
              rw [hbody]
              exact hok
      | _ => cases hok

/-- Composition theorem: devirtualizing a known indirect closure call and then
    inlining the resolved target preserves exact value and heap semantics. -/
theorem devirt_then_inline_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (ρ : LocalEnv) (h : Heap) (penv : ProvEnv)
    (c : VarId) (arg : Expr) (fnId : FnId) (envVar : VarId) (fn : FnDef)
    (hprov : ProvSound ρ h penv)
    (hpc : penv c = .known fnId envVar)
    (hft : ft fnId = some fn)
    (helig : InlineEligible fn)
    (hfresh : varFreeIn fn.envParam arg = false)
    (v : Val) (h' : Heap)
    (hok : eval (fuel + 2) ft opSem ρ h (.callIndirect (.var c) arg) = .ok v h') :
    eval (fuel + 3) ft opSem ρ h
      (inlineDirectCall ft (devirtCallSite false penv (.callIndirect (.var c) arg))) = .ok v h' := by
  have hdev := devirt_callIndirect_exact_sound fuel ft opSem ρ h penv c arg hprov
  rw [← hdev] at hok
  simp only [devirtCallSite, Bool.false_eq_true, ↓reduceIte, hpc] at hok ⊢
  exact inline_direct_call_sound (fuel + 1) ft opSem ρ h fnId (.var envVar) arg fn hft helig hfresh v h' hok

/-! ============================================================================
    Part 5: Non-Escaping Environment Box Scalarization, Dead Closure Box
            Elimination, Perceus RC Cancellation, and Footprint Reduction
    ============================================================================ -/

/-- Decidable escape & mutation check for a private environment box variable `envVar`. -/
def nonEscapingEnv (envVar : VarId) (numCaps : Nat) : Expr → Bool
  | .litInt _ => true
  | .litBool _ => true
  | .litUnit => true
  | .var y => !(y == envVar)
  | .binOp _ lhs rhs => nonEscapingEnv envVar numCaps lhs && nonEscapingEnv envVar numCaps rhs
  | .ite c t e =>
      nonEscapingEnv envVar numCaps c &&
      nonEscapingEnv envVar numCaps t &&
      nonEscapingEnv envVar numCaps e
  | .letBind y rhs body =>
      nonEscapingEnv envVar numCaps rhs &&
      (if y == envVar then true else nonEscapingEnv envVar numCaps body)
  | .seq e1 e2 => nonEscapingEnv envVar numCaps e1 && nonEscapingEnv envVar numCaps e2
  | .allocEnv caps _ => caps.all (nonEscapingEnv envVar numCaps)
  | .loadEnvSlot (.var y) idx =>
      if y == envVar then idx < numCaps else true
  | .loadEnvSlot envExpr _ => nonEscapingEnv envVar numCaps envExpr
  | .storeEnvSlot envExpr _ valExpr =>
      nonEscapingEnv envVar numCaps envExpr && nonEscapingEnv envVar numCaps valExpr
  | .mkClosure _ envExpr => nonEscapingEnv envVar numCaps envExpr
  | .callIndirect c a => nonEscapingEnv envVar numCaps c && nonEscapingEnv envVar numCaps a
  | .callDirect _ e a => nonEscapingEnv envVar numCaps e && nonEscapingEnv envVar numCaps a
  | .rcInc (.var _) => true
  | .rcInc p => nonEscapingEnv envVar numCaps p
  | .rcDec (.var _) => true
  | .rcDec p => nonEscapingEnv envVar numCaps p
  | .opaqueCall _ a => nonEscapingEnv envVar numCaps a

/-- Decidable check that no `letBind` in `e` shadows any of the scalar capture variables `capVars`. -/
def noShadowing (capVars : List VarId) : Expr → Bool
  | .litInt _ => true
  | .litBool _ => true
  | .litUnit => true
  | .var _ => true
  | .binOp _ lhs rhs => noShadowing capVars lhs && noShadowing capVars rhs
  | .ite c t e => noShadowing capVars c && noShadowing capVars t && noShadowing capVars e
  | .letBind y rhs body =>
      !(capVars.contains y) && noShadowing capVars rhs && noShadowing capVars body
  | .seq e1 e2 => noShadowing capVars e1 && noShadowing capVars e2
  | .allocEnv caps _ => caps.all (noShadowing capVars)
  | .loadEnvSlot envExpr _ => noShadowing capVars envExpr
  | .storeEnvSlot envExpr _ valExpr =>
      noShadowing capVars envExpr && noShadowing capVars valExpr
  | .mkClosure _ envExpr => noShadowing capVars envExpr
  | .callIndirect c a => noShadowing capVars c && noShadowing capVars a
  | .callDirect _ e a => noShadowing capVars e && noShadowing capVars a
  | .rcInc p => noShadowing capVars p
  | .rcDec p => noShadowing capVars p
  | .opaqueCall _ a => noShadowing capVars a

/-- Scalar replacement of a non-escaping environment box (`ir_opt_escape_sroa.zed`). -/
def scalarizeEnv (envVar : VarId) (capVars : List VarId) : Expr → Expr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litUnit => .litUnit
  | .var y => .var y
  | .binOp op lhs rhs => .binOp op (scalarizeEnv envVar capVars lhs) (scalarizeEnv envVar capVars rhs)
  | .ite c t e =>
      .ite (scalarizeEnv envVar capVars c)
           (scalarizeEnv envVar capVars t)
           (scalarizeEnv envVar capVars e)
  | .letBind y rhs body =>
      .letBind y (scalarizeEnv envVar capVars rhs)
        (if y == envVar then body else scalarizeEnv envVar capVars body)
  | .seq e1 e2 => .seq (scalarizeEnv envVar capVars e1) (scalarizeEnv envVar capVars e2)
  | .allocEnv caps isMut => .allocEnv (caps.map (scalarizeEnv envVar capVars)) isMut
  | .loadEnvSlot (.var y) idx =>
      if y == envVar then
        match capVars[idx]? with
        | some cv => .var cv
        | none => .loadEnvSlot (.var y) idx
      else
        .loadEnvSlot (.var y) idx
  | .loadEnvSlot envExpr idx => .loadEnvSlot (scalarizeEnv envVar capVars envExpr) idx
  | .storeEnvSlot envExpr idx valExpr =>
      .storeEnvSlot (scalarizeEnv envVar capVars envExpr) idx (scalarizeEnv envVar capVars valExpr)
  | .mkClosure fnId envExpr => .mkClosure fnId (scalarizeEnv envVar capVars envExpr)
  | .callIndirect c a =>
      .callIndirect (scalarizeEnv envVar capVars c) (scalarizeEnv envVar capVars a)
  | .callDirect fnId e a =>
      .callDirect fnId (scalarizeEnv envVar capVars e) (scalarizeEnv envVar capVars a)
  | .rcInc (.var y) => if y == envVar then .litUnit else .rcInc (.var y)
  | .rcInc p => .rcInc (scalarizeEnv envVar capVars p)
  | .rcDec (.var y) => if y == envVar then .litUnit else .rcDec (.var y)
  | .rcDec p => .rcDec (scalarizeEnv envVar capVars p)
  | .opaqueCall tag a => .opaqueCall tag (scalarizeEnv envVar capVars a)

/-- Environment correspondence outside `envVar`. -/
def EnvSimExcept (R : AddrInj) (envVar : VarId) (ρ1 ρ2 : LocalEnv) : Prop :=
  ∀ x, x ≠ envVar →
    match lookupEnv ρ1 x, lookupEnv ρ2 x with
    | some v1, some v2 => ValSim R v1 v2
    | none, none => True
    | _, _ => False

theorem envSimExcept_mono {R R' : AddrInj} (hext : InjExtends R R')
    {envVar : VarId} {ρ1 ρ2 : LocalEnv}
    (hsim : EnvSimExcept R envVar ρ1 ρ2) : EnvSimExcept R' envVar ρ1 ρ2 := by
  intro x hne
  have hx := hsim x hne
  cases hl1 : lookupEnv ρ1 x <;> cases hl2 : lookupEnv ρ2 x
  · trivial
  · rw [hl1, hl2] at hx; cases hx
  · rw [hl1, hl2] at hx; cases hx
  · rw [hl1, hl2] at hx; exact valSim_mono hext hx

theorem envSimExcept_bind_ne {R : AddrInj} {envVar y : VarId} {ρ1 ρ2 : LocalEnv}
    (hsim : EnvSimExcept R envVar ρ1 ρ2) (hne : y ≠ envVar)
    {v1 v2 : Val} (hv : ValSim R v1 v2) :
    EnvSimExcept R envVar (bindEnv ρ1 y v1) (bindEnv ρ2 y v2) := by
  intro x hx
  by_cases hEq : x = y
  · subst hEq; simp [lookupEnv_bind_self, hv]
  · rw [lookupEnv_bind_ne ρ1 y x v1 hEq, lookupEnv_bind_ne ρ2 y x v2 hEq]
    exact hsim x hx

/-- Full environment simulation. -/
def EnvSimAll (R : AddrInj) (ρ1 ρ2 : LocalEnv) : Prop :=
  ∀ x, match lookupEnv ρ1 x, lookupEnv ρ2 x with
    | some v1, some v2 => ValSim R v1 v2
    | none, none => True
    | _, _ => False

theorem envSimAll_mono {R R' : AddrInj} (hext : InjExtends R R')
    {ρ1 ρ2 : LocalEnv} (hsim : EnvSimAll R ρ1 ρ2) : EnvSimAll R' ρ1 ρ2 := by
  intro x
  have hx := hsim x
  cases hl1 : lookupEnv ρ1 x <;> cases hl2 : lookupEnv ρ2 x
  · trivial
  · rw [hl1, hl2] at hx; cases hx
  · rw [hl1, hl2] at hx; cases hx
  · rw [hl1, hl2] at hx; exact valSim_mono hext hx

theorem envSimAll_bind {R : AddrInj} {ρ1 ρ2 : LocalEnv}
    (hsim : EnvSimAll R ρ1 ρ2) (x : VarId) {v1 v2 : Val} (hv : ValSim R v1 v2) :
    EnvSimAll R (bindEnv ρ1 x v1) (bindEnv ρ2 x v2) := by
  intro y
  by_cases hEq : y = x
  · subst hEq; simp [lookupEnv_bind_self, hv]
  · rw [lookupEnv_bind_ne ρ1 x y v1 hEq, lookupEnv_bind_ne ρ2 x y v2 hEq]
    exact hsim y

theorem envSimExcept_bind_self_all {R : AddrInj} {envVar : VarId} {ρ1 ρ2 : LocalEnv}
    (hsim : EnvSimExcept R envVar ρ1 ρ2) {v1 v2 : Val} (hv : ValSim R v1 v2) :
    EnvSimAll R (bindEnv ρ1 envVar v1) (bindEnv ρ2 envVar v2) := by
  intro y
  by_cases hEq : y = envVar
  · subst hEq; simp [lookupEnv_bind_self, hv]
  · rw [lookupEnv_bind_ne ρ1 envVar y v1 hEq, lookupEnv_bind_ne ρ2 envVar y v2 hEq]
    exact hsim y hEq

/-- Evaluating any expression under full `EnvSimAll` and `HeapSim` preserves
    `ValSim`, `HeapSim`, allocation-count deltas, RC-op bounds, and private cells. -/
theorem eval_sim_all
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem) (hop : OpaqueParametric opSem)
    (R : AddrInj) (ρ1 ρ2 : LocalEnv) (h1 h2 : Heap) (e : Expr)
    (v1 : Val) (h1' : Heap)
    (hsim : HeapSim R h1 h2)
    (henv : EnvSimAll R ρ1 ρ2)
    (hok : eval fuel ft opSem ρ1 h1 e = .ok v1 h1') :
    ∃ R' v2 h2',
      InjExtends R R' ∧
      eval fuel ft opSem ρ2 h2 e = .ok v2 h2' ∧
      ValSim R' v1 v2 ∧
      HeapSim R' h1' h2' ∧
      h1.nextAddr ≤ h1'.nextAddr ∧
      h1'.allocCount - h1.allocCount = h2'.allocCount - h2.allocCount ∧
      h1.allocCount ≤ h1'.allocCount ∧
      h2.allocCount ≤ h2'.allocCount ∧
      h2'.rcOps - h2.rcOps ≤ h1'.rcOps - h1.rcOps ∧
      h1.rcOps ≤ h1'.rcOps ∧
      h2.rcOps ≤ h2'.rcOps ∧
      (∀ pa, pa < h1.nextAddr → R pa = none → h1'.lookup pa = h1.lookup pa ∧ R' pa = none) := by
  induction fuel generalizing R ρ1 ρ2 h1 h2 e v1 h1' with
  | zero => rw [eval_zero] at hok; cases hok
  | succ f ih =>
      cases e with
      | litInt n =>
          rw [eval_litInt] at hok; cases hok
          exact ⟨R, .intVal n, h2, injExtends_refl R, rfl, rfl, hsim,
                 Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                 by omega, Nat.le_refl _, Nat.le_refl _, fun _ _ h => ⟨rfl, h⟩⟩
      | litBool b =>
          rw [eval_litBool] at hok; cases hok
          exact ⟨R, .boolVal b, h2, injExtends_refl R, rfl, rfl, hsim,
                 Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                 by omega, Nat.le_refl _, Nat.le_refl _, fun _ _ h => ⟨rfl, h⟩⟩
      | litUnit =>
          rw [eval_litUnit] at hok; cases hok
          exact ⟨R, .unitVal, h2, injExtends_refl R, rfl, trivial, hsim,
                 Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                 by omega, Nat.le_refl _, Nat.le_refl _, fun _ _ h => ⟨rfl, h⟩⟩
      | var x =>
          rw [eval_var] at hok ⊢
          have hx := henv x
          cases hl1 : lookupEnv ρ1 x <;> cases hl2 : lookupEnv ρ2 x
          · rw [hl1] at hok; cases hok
          · rw [hl1, hl2] at hx; cases hx
          · rw [hl1, hl2] at hx; cases hx
          · rw [hl1] at hok; rw [hl1, hl2] at hx; cases hok
            exact ⟨R, _, h2, injExtends_refl R, rfl, hx, hsim,
                   Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                   by omega, Nat.le_refl _, Nat.le_refl _, fun _ _ h => ⟨rfl, h⟩⟩
      | binOp op lhs rhs =>
          rw [eval_binOp] at hok ⊢
          cases hl : eval f ft opSem ρ1 h1 lhs with
          | err => rw [hl] at hok; cases hok
          | outOfFuel => rw [hl] at hok; cases hok
          | ok vl1 hm1 =>
              rw [hl] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 lhs vl1 hm1 hsim henv hl with
                ⟨R1, vl2, hm2, hext1, hl2, hvl, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [hl2]; try dsimp only
              cases hr : eval f ft opSem ρ1 hm1 rhs with
              | err => rw [hr] at hok; cases hok
              | outOfFuel => rw [hr] at hok; cases hok
              | ok vr1 hk1 =>
                  rw [hr] at hok; try dsimp only at hok
                  rcases ih R1 ρ1 ρ2 hm1 hm2 rhs vr1 hk1 hsim1 (envSimAll_mono hext1 henv) hr with
                    ⟨R2, vr2, hk2, hext2, hr2, hvr, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
                  rw [hr2]; try dsimp only
                  have hvl' := valSim_mono hext2 hvl
                  cases hop1 : evalBinOp op vl1 vr1 with
                  | none => rw [hop1] at hok; cases hok
                  | some vr =>
                      have hop2 : evalBinOp op vl2 vr2 = some vr ∧ ValSim R2 vr vr := by
                        cases op <;> cases vl1 <;> cases vr1 <;> simp [evalBinOp] at hop1
                        all_goals cases vl2 <;> cases vr2 <;> simp [ValSim] at hvl' hvr
                        all_goals subst hvl'; subst hvr; subst hop1; simp [evalBinOp, ValSim]
                      rw [hop1] at hok; dsimp only at hok; cases hok
                      rw [hop2.1]
                      refine ⟨R2, v1, hk2, injExtends_trans hext1 hext2, rfl, hop2.2, hsim2,
                              by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
                      intro pa hlt hpa
                      have hp1 := hpriv1 pa hlt hpa
                      have hp2 := hpriv2 pa (by omega) hp1.2
                      exact ⟨by rw [hp2.1, hp1.1], hp2.2⟩
      | ite cond tBr eBr =>
          rw [eval_ite] at hok ⊢
          cases hc : eval f ft opSem ρ1 h1 cond with
          | err => rw [hc] at hok; cases hok
          | outOfFuel => rw [hc] at hok; cases hok
          | ok vc1 hm1 =>
              rw [hc] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 cond vc1 hm1 hsim henv hc with
                ⟨R1, vc2, hm2, hext1, hc2, hvc, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [hc2]; try dsimp only
              cases vc1 with
              | boolVal b =>
                  try dsimp only at *
                  cases vc2 <;> simp [ValSim] at hvc
                  subst hvc
                  cases b with
                  | true =>
                      rcases ih R1 ρ1 ρ2 hm1 hm2 tBr v1 h1' hsim1 (envSimAll_mono hext1 henv) hok with
                        ⟨R2, v2, h2', hext2, ht2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
                      refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, ht2, hv, hsim2,
                              by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
                      intro pa hlt hpa
                      have hp1 := hpriv1 pa hlt hpa
                      have hp2 := hpriv2 pa (by omega) hp1.2
                      exact ⟨by rw [hp2.1, hp1.1], hp2.2⟩
                  | false =>
                      rcases ih R1 ρ1 ρ2 hm1 hm2 eBr v1 h1' hsim1 (envSimAll_mono hext1 henv) hok with
                        ⟨R2, v2, h2', hext2, he2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
                      refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, he2, hv, hsim2,
                              by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
                      intro pa hlt hpa
                      have hp1 := hpriv1 pa hlt hpa
                      have hp2 := hpriv2 pa (by omega) hp1.2
                      exact ⟨by rw [hp2.1, hp1.1], hp2.2⟩
              | _ => cases hok
      | letBind x rhs body =>
          rw [eval_letBind] at hok ⊢
          cases hr : eval f ft opSem ρ1 h1 rhs with
          | err => rw [hr] at hok; cases hok
          | outOfFuel => rw [hr] at hok; cases hok
          | ok vr1 hm1 =>
              rw [hr] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 rhs vr1 hm1 hsim henv hr with
                ⟨R1, vr2, hm2, hext1, hr2, hvr, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [hr2]; try dsimp only
              have henv1 := envSimAll_bind (envSimAll_mono hext1 henv) x hvr
              rcases ih R1 (bindEnv ρ1 x vr1) (bindEnv ρ2 x vr2) hm1 hm2 body v1 h1' hsim1 henv1 hok with
                ⟨R2, v2, h2', hext2, hb2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
              refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, hb2, hv, hsim2,
                      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
              intro pa hlt hpa
              have hp1 := hpriv1 pa hlt hpa
              have hp2 := hpriv2 pa (by omega) hp1.2
              exact ⟨by rw [hp2.1, hp1.1], hp2.2⟩
      | seq e1 e2 =>
          rw [eval_seq] at hok ⊢
          cases h1e : eval f ft opSem ρ1 h1 e1 with
          | err => rw [h1e] at hok; cases hok
          | outOfFuel => rw [h1e] at hok; cases hok
          | ok va1 hm1 =>
              rw [h1e] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 e1 va1 hm1 hsim henv h1e with
                ⟨R1, va2, hm2, hext1, h1e2, _, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [h1e2]; try dsimp only
              rcases ih R1 ρ1 ρ2 hm1 hm2 e2 v1 h1' hsim1 (envSimAll_mono hext1 henv) hok with
                ⟨R2, v2, h2', hext2, h2e2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
              refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, h2e2, hv, hsim2,
                      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
              intro pa hlt hpa
              have hp1 := hpriv1 pa hlt hpa
              have hp2 := hpriv2 pa (by omega) hp1.2
              exact ⟨by rw [hp2.1, hp1.1], hp2.2⟩
      | allocEnv caps isMut =>
          rw [eval_allocEnv] at hok ⊢
          have hlistAux : ∀ (es : List Expr) (acc1 acc2 : List Val) (R0 : AddrInj) (ha1 ha2 : Heap)
              (vs1 : List Val) (hb1 : Heap),
              HeapSim R0 ha1 ha2 → EnvSimAll R0 ρ1 ρ2 → ValListSim R0 acc1 acc2 →
              evalExprList (eval f ft opSem) ρ1 ha1 es acc1 = .ok vs1 hb1 →
              ∃ R1 vs2 hb2,
                InjExtends R0 R1 ∧
                evalExprList (eval f ft opSem) ρ2 ha2 es acc2 = .ok vs2 hb2 ∧
                ValListSim R1 vs1 vs2 ∧
                HeapSim R1 hb1 hb2 ∧
                ha1.nextAddr ≤ hb1.nextAddr ∧
                hb1.allocCount - ha1.allocCount = hb2.allocCount - ha2.allocCount ∧
                ha1.allocCount ≤ hb1.allocCount ∧
                ha2.allocCount ≤ hb2.allocCount ∧
                hb2.rcOps - ha2.rcOps ≤ hb1.rcOps - ha1.rcOps ∧
                ha1.rcOps ≤ hb1.rcOps ∧
                ha2.rcOps ≤ hb2.rcOps ∧
                (∀ pa, pa < ha1.nextAddr → R0 pa = none → hb1.lookup pa = ha1.lookup pa ∧ R1 pa = none) := by
            intro es
            induction es with
            | nil =>
                intro acc1 acc2 R0 ha1 ha2 vs1 hb1 hs0 he0 hacc hlo
                simp only [evalExprList, EvalListRes.ok.injEq] at hlo
                rcases hlo with ⟨rfl, rfl⟩
                exact ⟨R0, acc2.reverse, ha2, injExtends_refl R0, rfl,
                       valListSim_reverse hacc, hs0, Nat.le_refl _, by omega,
                       Nat.le_refl _, Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                       fun _ _ h => ⟨rfl, h⟩⟩
            | cons ei rest ihr =>
                intro acc1 acc2 R0 ha1 ha2 vs1 hb1 hs0 he0 hacc hlo
                simp only [evalExprList] at hlo ⊢
                cases hei : eval f ft opSem ρ1 ha1 ei with
                | err => rw [hei] at hlo; cases hlo
                | outOfFuel => rw [hei] at hlo; cases hlo
                | ok vi1 hm1 =>
                    rw [hei] at hlo
                    rcases ih R0 ρ1 ρ2 ha1 ha2 ei vi1 hm1 hs0 he0 hei with
                      ⟨R1, vi2, hm2, hext1, hei2, hvi, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
                    rw [hei2]
                    rcases ihr (vi1 :: acc1) (vi2 :: acc2) R1 hm1 hm2 vs1 hb1 hsim1
                        (envSimAll_mono hext1 he0) ⟨hvi, valListSim_mono hext1 hacc⟩ hlo with
                      ⟨R2, vs2, hb2, hext2, hrest2, hvs, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
                    refine ⟨R2, vs2, hb2, injExtends_trans hext1 hext2, hrest2, hvs, hsim2,
                            by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
                    intro pa hlt hpa
                    have hp1 := hpriv1 pa hlt hpa
                    have hp2 := hpriv2 pa (by omega) hp1.2
                    exact ⟨by rw [hp2.1, hp1.1], hp2.2⟩
          cases hlo : evalExprList (eval f ft opSem) ρ1 h1 caps [] with
          | err => rw [hlo] at hok; cases hok
          | outOfFuel => rw [hlo] at hok; cases hok
          | ok vs1 hm1 =>
              rw [hlo] at hok; try dsimp only at hok; cases hok
              rcases hlistAux caps [] [] R h1 h2 vs1 hm1 hsim henv trivial hlo with
                ⟨R1, vs2, hm2, hext1, hlo2, hvs, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [hlo2]; try dsimp only
              have halloc := heapSim_alloc_both hsim1 (o1 := .envBox vs1 1 isMut) (o2 := .envBox vs2 1 isMut)
                ⟨hvs, rfl, rfl⟩
              rcases halloc with ⟨hext2, hself, hsim2⟩
              refine ⟨extendInj R1 hm1.nextAddr hm2.nextAddr, .envPtr hm2.nextAddr,
                      (hm2.alloc (.envBox vs2 1 isMut)).2,
                      injExtends_trans hext1 hext2, rfl, hself, hsim2,
                      by simp only [alloc_nextAddr]; omega,
                      by simp only [alloc_allocCount]; omega,
                      by simp only [alloc_allocCount]; omega,
                      by simp only [alloc_allocCount]; omega,
                      by simp only [alloc_rcOps]; omega,
                      by simp only [alloc_rcOps]; omega,
                      by simp only [alloc_rcOps]; omega, ?_⟩
              intro pa hlt hpa
              have hp1 := hpriv1 pa hlt hpa
              have hne : pa ≠ hm1.nextAddr := by omega
              have hbeq : (pa == hm1.nextAddr) = false := by
                cases hB : (pa == hm1.nextAddr)
                · rfl
                · exfalso; exact hne (eq_of_beq hB)
              exact ⟨by rw [lookup_alloc_ne hm1 _ pa hne, hp1.1], by simp [extendInj, hbeq, hp1.2]⟩
      | loadEnvSlot envExpr idx =>
          rw [eval_loadEnvSlot] at hok ⊢
          cases he : eval f ft opSem ρ1 h1 envExpr with
          | err => rw [he] at hok; cases hok
          | outOfFuel => rw [he] at hok; cases hok
          | ok ve1 hm1 =>
              rw [he] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv he with
                ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [he2]; try dsimp only
              cases ve1 with
              | envPtr a1 =>
                  try dsimp only at *
                  cases ve2 <;> simp [ValSim] at hve
                  rename_i a2
                  have hcell := hsim1.cellOk a1 a2 hve
                  cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                  · rw [hlu1] at hok; cases hok
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                    rename_i o1 o2
                    cases o1 with
                    | closBox _ _ _ => cases hok
                    | envBox s1 rc1 m1 =>
                    cases o2 <;> simp [ObjSim] at hcell
                    rename_i s2 rc2 m2
                    rcases hcell with ⟨hs, rfl, rfl⟩
                    by_cases hrc : rc1 > 0
                    · simp only [hrc, ↓reduceIte] at hok ⊢
                      have hget := valListSim_getElem? hs idx
                      cases hg1 : s1[idx]? <;> cases hg2 : s2[idx]?
                      · rw [hg1] at hok; cases hok
                      · rw [hg1, hg2] at hget; cases hget
                      · rw [hg1, hg2] at hget; cases hget
                      · rw [hg1] at hok; (try rw [hg2]); rw [hg1, hg2] at hget; cases hok
                        exact ⟨R1, _, hm2, hext1, rfl, hget, hsim1, hn1, had1, hle1a, hle1b,
                               hrc1, hrl1, hrl2, hpriv1⟩
                    · simp only [hrc, ↓reduceIte] at hok; cases hok
              | _ => cases hok
      | storeEnvSlot envExpr idx valExpr =>
          rw [eval_storeEnvSlot] at hok ⊢
          cases he : eval f ft opSem ρ1 h1 envExpr with
          | err => rw [he] at hok; cases hok
          | outOfFuel => rw [he] at hok; cases hok
          | ok ve1 hm1 =>
              rw [he] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv he with
                ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [he2]; try dsimp only
              cases ve1 with
              | envPtr a1 =>
                  try dsimp only at *
                  cases ve2 <;> simp [ValSim] at hve
                  rename_i a2; dsimp only
                  cases hv : eval f ft opSem ρ1 hm1 valExpr with
                  | err => rw [hv] at hok; cases hok
                  | outOfFuel => rw [hv] at hok; cases hok
                  | ok vv1 hk1 =>
                      rw [hv] at hok; try dsimp only at hok
                      rcases ih R1 ρ1 ρ2 hm1 hm2 valExpr vv1 hk1 hsim1 (envSimAll_mono hext1 henv) hv with
                        ⟨R2, vv2, hk2, hext2, hv2, hvv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
                      rw [hv2]; try dsimp only
                      have hRa : R2 a1 = some a2 := hext2 a1 a2 hve
                      have hcell := hsim2.cellOk a1 a2 hRa
                      cases hlu1 : hk1.lookup a1 <;> cases hlu2 : hk2.lookup a2
                      · rw [hlu1] at hok; cases hok
                      · rw [hlu1, hlu2] at hcell; cases hcell
                      · rw [hlu1, hlu2] at hcell; cases hcell
                      · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                        rename_i o1 o2
                        cases o1 with
                        | closBox _ _ _ => cases hok
                        | envBox s1 rc1 m1 =>
                        cases o2 <;> simp [ObjSim] at hcell
                        rename_i s2 rc2 m2
                        rcases hcell with ⟨hs, rfl, rfl⟩
                        cases m1 with
                        | false => cases hok
                        | true =>
                            by_cases hrc : rc1 > 0
                            · simp only [hrc, ↓reduceIte] at hok ⊢
                              have hset := valListSim_setSlot hs hvv idx
                              cases hss1 : setSlot s1 idx vv1 <;> cases hss2 : setSlot s2 idx vv2
                              · rw [hss1] at hok; cases hok
                              · rw [hss1, hss2] at hset; cases hset
                              · rw [hss1, hss2] at hset; cases hset
                              · rw [hss1] at hok; (try rw [hss2]); rw [hss1, hss2] at hset; cases hok
                                rename_i ws1 ws2
                                have hsim3 := heapSim_update_both hsim2 hRa
                                  (o1 := .envBox ws1 rc1 true) (o2 := .envBox ws2 rc1 true) ⟨hset, rfl, rfl⟩
                                refine ⟨R2, .unitVal, hk2.update a2 (.envBox ws2 rc1 true),
                                        injExtends_trans hext1 hext2, rfl, trivial, hsim3,
                                        by simp only [update_nextAddr]; omega,
                                        by simp only [update_allocCount]; omega,
                                        by simp only [update_allocCount]; omega,
                                        by simp only [update_allocCount]; omega,
                                        by simp only [update_rcOps]; omega,
                                        by simp only [update_rcOps]; omega,
                                        by simp only [update_rcOps]; omega, ?_⟩
                                intro pa hlt hpa
                                have hp1 := hpriv1 pa hlt hpa
                                have hp2 := hpriv2 pa (by omega) hp1.2
                                have hne : pa ≠ a1 := fun hEq => by subst hEq; rw [hp2.2] at hRa; cases hRa
                                exact ⟨by rw [lookup_update_ne hk1 a1 pa _ hne, hp2.1, hp1.1], hp2.2⟩
                            · simp only [hrc, ↓reduceIte] at hok; cases hok
              | _ => cases hok
      | mkClosure fnId envExpr =>
          rw [eval_mkClosure] at hok ⊢
          cases he : eval f ft opSem ρ1 h1 envExpr with
          | err => rw [he] at hok; cases hok
          | outOfFuel => rw [he] at hok; cases hok
          | ok ve1 hm1 =>
              rw [he] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv he with
                ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [he2]; try dsimp only
              cases ve1 with
              | envPtr e1 =>
                  try dsimp only at *
                  cases ve2 <;> simp [ValSim] at hve
                  rename_i e2
                  cases hok
                  have halloc := heapSim_alloc_both hsim1
                    (o1 := .closBox fnId e1 1) (o2 := .closBox fnId e2 1) ⟨rfl, hve, rfl⟩
                  rcases halloc with ⟨hext2, hself, hsim2⟩
                  refine ⟨extendInj R1 hm1.nextAddr hm2.nextAddr, .closPtr hm2.nextAddr,
                          (hm2.alloc (.closBox fnId e2 1)).2,
                          injExtends_trans hext1 hext2, rfl, hself, hsim2,
                          by simp only [alloc_nextAddr]; omega,
                          by simp only [alloc_allocCount]; omega,
                          by simp only [alloc_allocCount]; omega,
                          by simp only [alloc_allocCount]; omega,
                          by simp only [alloc_rcOps]; omega,
                          by simp only [alloc_rcOps]; omega,
                          by simp only [alloc_rcOps]; omega, ?_⟩
                  intro pa hlt hpa
                  have hp1 := hpriv1 pa hlt hpa
                  have hne : pa ≠ hm1.nextAddr := by omega
                  have hbeq : (pa == hm1.nextAddr) = false := by
                    cases hB : (pa == hm1.nextAddr)
                    · rfl
                    · exfalso; exact hne (eq_of_beq hB)
                  exact ⟨by rw [lookup_alloc_ne hm1 _ pa hne, hp1.1], by simp [extendInj, hbeq, hp1.2]⟩
              | _ => cases hok
      | callIndirect closExpr argExpr =>
          rw [eval_callIndirect] at hok ⊢
          cases hc : eval f ft opSem ρ1 h1 closExpr with
          | err => rw [hc] at hok; cases hok
          | outOfFuel => rw [hc] at hok; cases hok
          | ok vc1 hm1 =>
              rw [hc] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 closExpr vc1 hm1 hsim henv hc with
                ⟨R1, vc2, hm2, hext1, hc2, hvc, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [hc2]; try dsimp only
              cases vc1 with
              | closPtr c1 =>
                  try dsimp only at *
                  cases vc2 <;> simp [ValSim] at hvc
                  rename_i c2
                  have hcell := hsim1.cellOk c1 c2 hvc
                  cases hlu1 : hm1.lookup c1 <;> cases hlu2 : hm2.lookup c2
                  · rw [hlu1] at hok; cases hok
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                    rename_i o1 o2
                    cases o1 with
                    | envBox _ _ _ => cases hok
                    | closBox fn1 e1 rc1 =>
                    cases o2 <;> simp [ObjSim] at hcell
                    rename_i fn2 e2 rc2
                    rcases hcell with ⟨rfl, heR, rfl⟩
                    by_cases hrc : rc1 > 0
                    · simp only [hrc, ↓reduceIte] at hok ⊢
                      cases ha : eval f ft opSem ρ1 hm1 argExpr with
                      | err => rw [ha] at hok; cases hok
                      | outOfFuel => rw [ha] at hok; cases hok
                      | ok va1 hk1 =>
                          rw [ha] at hok; try dsimp only at hok
                          rcases ih R1 ρ1 ρ2 hm1 hm2 argExpr va1 hk1 hsim1 (envSimAll_mono hext1 henv) ha with
                            ⟨R2, va2, hk2, hext2, ha2, hva, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
                          rw [ha2]; try dsimp only
                          cases hfn : ft fn1 with
                          | none => rw [hfn] at hok; cases hok
                          | some fn =>
                              rw [hfn] at hok; try dsimp only at hok
                              have hcalleeEnv : EnvSimAll R2
                                  (bindEnv (bindEnv [] fn.envParam (.envPtr e1)) fn.argParam va1)
                                  (bindEnv (bindEnv [] fn.envParam (.envPtr e2)) fn.argParam va2) :=
                                envSimAll_bind
                                  (envSimAll_bind (fun _ => trivial) fn.envParam (v1 := .envPtr e1) (v2 := .envPtr e2) (hext2 e1 e2 heR))
                                  fn.argParam hva
                              rcases ih R2 _ _ hk1 hk2 fn.body v1 h1' hsim2 hcalleeEnv hok with
                                ⟨R3, v2, h2', hext3, hb2, hv, hsim3, hn3, had3, hle3a, hle3b, hrc3, hrl5, hrl6, hpriv3⟩
                              refine ⟨R3, v2, h2', injExtends_trans hext1 (injExtends_trans hext2 hext3),
                                      hb2, hv, hsim3,
                                      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
                              intro pa hlt hpa
                              have hp1 := hpriv1 pa hlt hpa
                              have hp2 := hpriv2 pa (by omega) hp1.2
                              have hp3 := hpriv3 pa (by omega) hp2.2
                              exact ⟨by rw [hp3.1, hp2.1, hp1.1], hp3.2⟩
                    · simp only [hrc, ↓reduceIte] at hok; cases hok
              | _ => cases hok
      | callDirect fnId envExpr argExpr =>
          rw [eval_callDirect] at hok ⊢
          cases he : eval f ft opSem ρ1 h1 envExpr with
          | err => rw [he] at hok; cases hok
          | outOfFuel => rw [he] at hok; cases hok
          | ok ve1 hm1 =>
              rw [he] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv he with
                ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [he2]; try dsimp only
              cases ve1 with
              | envPtr e1 =>
                  try dsimp only at *
                  cases ve2 <;> simp [ValSim] at hve
                  rename_i e2; dsimp only
                  cases ha : eval f ft opSem ρ1 hm1 argExpr with
                  | err => rw [ha] at hok; cases hok
                  | outOfFuel => rw [ha] at hok; cases hok
                  | ok va1 hk1 =>
                      rw [ha] at hok; try dsimp only at hok
                      rcases ih R1 ρ1 ρ2 hm1 hm2 argExpr va1 hk1 hsim1 (envSimAll_mono hext1 henv) ha with
                        ⟨R2, va2, hk2, hext2, ha2, hva, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
                      rw [ha2]; try dsimp only
                      cases hfn : ft fnId with
                      | none => rw [hfn] at hok; cases hok
                      | some fn =>
                          rw [hfn] at hok; try dsimp only at hok
                          have hcalleeEnv : EnvSimAll R2
                              (bindEnv (bindEnv [] fn.envParam (.envPtr e1)) fn.argParam va1)
                              (bindEnv (bindEnv [] fn.envParam (.envPtr e2)) fn.argParam va2) :=
                            envSimAll_bind
                              (envSimAll_bind (fun _ => trivial) fn.envParam (v1 := .envPtr e1) (v2 := .envPtr e2) (hext2 e1 e2 hve))
                              fn.argParam hva
                          rcases ih R2 _ _ hk1 hk2 fn.body v1 h1' hsim2 hcalleeEnv hok with
                            ⟨R3, v2, h2', hext3, hb2, hv, hsim3, hn3, had3, hle3a, hle3b, hrc3, hrl5, hrl6, hpriv3⟩
                          refine ⟨R3, v2, h2', injExtends_trans hext1 (injExtends_trans hext2 hext3),
                                  hb2, hv, hsim3,
                                  by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
                          intro pa hlt hpa
                          have hp1 := hpriv1 pa hlt hpa
                          have hp2 := hpriv2 pa (by omega) hp1.2
                          have hp3 := hpriv3 pa (by omega) hp2.2
                          exact ⟨by rw [hp3.1, hp2.1, hp1.1], hp3.2⟩
              | _ => cases hok
      | rcInc ptrExpr =>
          rw [eval_rcInc] at hok ⊢
          cases hp : eval f ft opSem ρ1 h1 ptrExpr with
          | err => rw [hp] at hok; cases hok
          | outOfFuel => rw [hp] at hok; cases hok
          | ok vp1 hm1 =>
              rw [hp] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 ptrExpr vp1 hm1 hsim henv hp with
                ⟨R1, vp2, hm2, hext1, hp2, hvp, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [hp2]; try dsimp only
              cases vp1 with
              | envPtr a1 =>
                  try dsimp only at *
                  cases vp2 <;> simp [ValSim] at hvp
                  rename_i a2
                  have hcell := hsim1.cellOk a1 a2 hvp
                  cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                  · rw [hlu1] at hok; cases hok
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                    rename_i o1 o2
                    cases o1 with
                    | closBox _ _ _ => cases hok
                    | envBox s1 rc1 m1 =>
                    cases o2 <;> simp [ObjSim] at hcell
                    rename_i s2 rc2 m2
                    rcases hcell with ⟨hs, rfl, rfl⟩
                    by_cases hrc : rc1 > 0
                    · simp only [hrc, ↓reduceIte] at hok ⊢
                      cases hok
                      have hsim2 := heapSim_updateRc_both hsim1 hvp
                        (o1 := .envBox s1 (rc1 + 1) m1) (o2 := .envBox s2 (rc1 + 1) m1) ⟨hs, rfl, rfl⟩
                      refine ⟨R1, .unitVal, hm2.updateRc a2 (.envBox s2 (rc1 + 1) m1),
                              hext1, rfl, trivial, hsim2,
                              by simp only [updateRc_nextAddr]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega, ?_⟩
                      intro pa hlt hpa
                      have hp1 := hpriv1 pa hlt hpa
                      have hne : pa ≠ a1 := fun hEq => by subst hEq; rw [hp1.2] at hvp; cases hvp
                      exact ⟨by rw [lookup_updateRc_ne hm1 a1 pa _ hne, hp1.1], hp1.2⟩
                    · simp only [hrc, ↓reduceIte] at hok; cases hok
              | closPtr a1 =>
                  try dsimp only at *
                  cases vp2 <;> simp [ValSim] at hvp
                  rename_i a2
                  have hcell := hsim1.cellOk a1 a2 hvp
                  cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                  · rw [hlu1] at hok; cases hok
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                    rename_i o1 o2
                    cases o1 with
                    | envBox _ _ _ => cases hok
                    | closBox fn1 e1 rc1 =>
                    cases o2 <;> simp [ObjSim] at hcell
                    rename_i fn2 e2 rc2
                    rcases hcell with ⟨rfl, heR, rfl⟩
                    by_cases hrc : rc1 > 0
                    · simp only [hrc, ↓reduceIte] at hok ⊢
                      cases hok
                      have hsim2 := heapSim_updateRc_both hsim1 hvp
                        (o1 := .closBox fn1 e1 (rc1 + 1)) (o2 := .closBox fn1 e2 (rc1 + 1)) ⟨rfl, heR, rfl⟩
                      refine ⟨R1, .unitVal, hm2.updateRc a2 (.closBox fn1 e2 (rc1 + 1)),
                              hext1, rfl, trivial, hsim2,
                              by simp only [updateRc_nextAddr]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega, ?_⟩
                      intro pa hlt hpa
                      have hp1 := hpriv1 pa hlt hpa
                      have hne : pa ≠ a1 := fun hEq => by subst hEq; rw [hp1.2] at hvp; cases hvp
                      exact ⟨by rw [lookup_updateRc_ne hm1 a1 pa _ hne, hp1.1], hp1.2⟩
                    · simp only [hrc, ↓reduceIte] at hok; cases hok
              | _ => cases hok
      | rcDec ptrExpr =>
          rw [eval_rcDec] at hok ⊢
          cases hp : eval f ft opSem ρ1 h1 ptrExpr with
          | err => rw [hp] at hok; cases hok
          | outOfFuel => rw [hp] at hok; cases hok
          | ok vp1 hm1 =>
              rw [hp] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 ptrExpr vp1 hm1 hsim henv hp with
                ⟨R1, vp2, hm2, hext1, hp2, hvp, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [hp2]; try dsimp only
              cases vp1 with
              | envPtr a1 =>
                  try dsimp only at *
                  cases vp2 <;> simp [ValSim] at hvp
                  rename_i a2
                  have hcell := hsim1.cellOk a1 a2 hvp
                  cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                  · rw [hlu1] at hok; cases hok
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                    rename_i o1 o2
                    cases o1 with
                    | closBox _ _ _ => cases hok
                    | envBox s1 rc1 m1 =>
                    cases o2 <;> simp [ObjSim] at hcell
                    rename_i s2 rc2 m2
                    rcases hcell with ⟨hs, rfl, rfl⟩
                    by_cases hrc : rc1 > 0
                    · simp only [hrc, ↓reduceIte] at hok ⊢
                      cases hok
                      have hsim2 := heapSim_updateRc_both hsim1 hvp
                        (o1 := .envBox s1 (rc1 - 1) m1) (o2 := .envBox s2 (rc1 - 1) m1) ⟨hs, rfl, rfl⟩
                      refine ⟨R1, .unitVal, hm2.updateRc a2 (.envBox s2 (rc1 - 1) m1),
                              hext1, rfl, trivial, hsim2,
                              by simp only [updateRc_nextAddr]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega, ?_⟩
                      intro pa hlt hpa
                      have hp1 := hpriv1 pa hlt hpa
                      have hne : pa ≠ a1 := fun hEq => by subst hEq; rw [hp1.2] at hvp; cases hvp
                      exact ⟨by rw [lookup_updateRc_ne hm1 a1 pa _ hne, hp1.1], hp1.2⟩
                    · simp only [hrc, ↓reduceIte] at hok; cases hok
              | closPtr a1 =>
                  try dsimp only at *
                  cases vp2 <;> simp [ValSim] at hvp
                  rename_i a2
                  have hcell := hsim1.cellOk a1 a2 hvp
                  cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                  · rw [hlu1] at hok; cases hok
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                    rename_i o1 o2
                    cases o1 with
                    | envBox _ _ _ => cases hok
                    | closBox fn1 e1 rc1 =>
                    cases o2 <;> simp [ObjSim] at hcell
                    rename_i fn2 e2 rc2
                    rcases hcell with ⟨rfl, heR, rfl⟩
                    by_cases hrc : rc1 > 0
                    · simp only [hrc, ↓reduceIte] at hok ⊢
                      cases hok
                      have hsim2 := heapSim_updateRc_both hsim1 hvp
                        (o1 := .closBox fn1 e1 (rc1 - 1)) (o2 := .closBox fn1 e2 (rc1 - 1)) ⟨rfl, heR, rfl⟩
                      refine ⟨R1, .unitVal, hm2.updateRc a2 (.closBox fn1 e2 (rc1 - 1)),
                              hext1, rfl, trivial, hsim2,
                              by simp only [updateRc_nextAddr]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_allocCount]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega,
                              by simp only [updateRc_rcOps]; omega, ?_⟩
                      intro pa hlt hpa
                      have hp1 := hpriv1 pa hlt hpa
                      have hne : pa ≠ a1 := fun hEq => by subst hEq; rw [hp1.2] at hvp; cases hvp
                      exact ⟨by rw [lookup_updateRc_ne hm1 a1 pa _ hne, hp1.1], hp1.2⟩
                    · simp only [hrc, ↓reduceIte] at hok; cases hok
              | _ => cases hok
      | opaqueCall tag argExpr =>
          rw [eval_opaqueCall] at hok ⊢
          cases ha : eval f ft opSem ρ1 h1 argExpr with
          | err => rw [ha] at hok; cases hok
          | outOfFuel => rw [ha] at hok; cases hok
          | ok va1 hm1 =>
              rw [ha] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 argExpr va1 hm1 hsim henv ha with
                ⟨R1, va2, hm2, hext1, ha2, hva, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpriv1⟩
              rw [ha2]; try dsimp only
              rcases hop tag R1 hm1 hm2 va1 va2 v1 h1' hsim1 hva hok with
                ⟨R2, v2, h2', hext2, hop2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpriv2⟩
              refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, hop2, hv, hsim2,
                      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
              intro pa hlt hpa
              have hp1 := hpriv1 pa hlt hpa
              have hp2 := hpriv2 pa (by omega) hp1.2
              exact ⟨by rw [hp2.1, hp1.1], hp2.2⟩

/-- Invariant linking a private immutable `envBox` at `privAddr` in `h1` to the
    scalar capture variables `capVars` in `ρ2`. -/
structure PrivEnvInv (R : AddrInj) (h1 : Heap) (ρ1 ρ2 : LocalEnv)
    (envVar : VarId) (privAddr : Nat) (capVars : List VarId) : Prop where
  bound     : lookupEnv ρ1 envVar = some (.envPtr privAddr)
  unmapped  : R privAddr = none
  addrLt    : privAddr < h1.nextAddr
  slotsLive : ∃ slots rc,
    h1.lookup privAddr = some (.envBox slots rc false) ∧
    slots.length = capVars.length ∧
    ∀ (i : Nat) (cv : VarId), capVars[i]? = some cv →
      ∃ v1 v2, slots[i]? = some v1 ∧ lookupEnv ρ2 cv = some v2 ∧ ValSim R v1 v2

/-- Helper: `PrivEnvInv` is preserved when binding a non-shadowing variable `y` in `ρ1`/`ρ2`. -/
theorem privEnvInv_bind_ne
    {R : AddrInj} {h1 : Heap} {ρ1 ρ2 : LocalEnv}
    {envVar y : VarId} {privAddr : Nat} {capVars : List VarId}
    (hinv : PrivEnvInv R h1 ρ1 ρ2 envVar privAddr capVars)
    (hne : y ≠ envVar)
    (hnoshad : capVars.contains y = false)
    (v1 v2 : Val) :
    PrivEnvInv R h1 (bindEnv ρ1 y v1) (bindEnv ρ2 y v2) envVar privAddr capVars := by
  rcases hinv.slotsLive with ⟨slots, rc, hlu, hlen, hmatch⟩
  refine
    { bound := by rw [lookupEnv_bind_ne ρ1 y envVar v1 (Ne.symm hne)]; exact hinv.bound
      unmapped := hinv.unmapped
      addrLt := hinv.addrLt
      slotsLive := ⟨slots, rc, hlu, hlen, fun i cv hcv => ?_⟩ }
  rcases hmatch i cv hcv with ⟨w1, w2, hs1, hs2, hvs⟩
  have hcvNe : cv ≠ y := by
    intro hEq; subst hEq
    have hmem : cv ∈ capVars := List.mem_of_getElem? hcv
    have hcont : capVars.contains cv = true := List.elem_eq_true_of_mem hmem
    rw [hnoshad] at hcont; cases hcont
  exact ⟨w1, w2, hs1, by rw [lookupEnv_bind_ne ρ2 y cv v2 hcvNe]; exact hs2, hvs⟩

/-- Main Non-Escaping Environment Box Scalarization Theorem. -/
private theorem scalarizeEnv_loadEnvSlot_nonvar (envVar : VarId) (capVars : List VarId)
    (envExpr : Expr) (idx : Nat) (hnv : ∀ y, envExpr ≠ .var y) :
    scalarizeEnv envVar capVars (.loadEnvSlot envExpr idx) =
    .loadEnvSlot (scalarizeEnv envVar capVars envExpr) idx := by
  cases envExpr with
  | var y => exact absurd rfl (hnv y)
  | _ => simp only [scalarizeEnv]

private theorem nonEscapingEnv_loadEnvSlot_nonvar (envVar : VarId) (numCaps : Nat)
    (envExpr : Expr) (idx : Nat) (hnv : ∀ y, envExpr ≠ .var y) :
    nonEscapingEnv envVar numCaps (.loadEnvSlot envExpr idx) =
    nonEscapingEnv envVar numCaps envExpr := by
  cases envExpr with
  | var y => exact absurd rfl (hnv y)
  | _ => simp only [nonEscapingEnv]

private theorem scalarizeEnv_rcInc_nonvar (envVar : VarId) (capVars : List VarId)
    (ptrExpr : Expr) (hnv : ∀ y, ptrExpr ≠ .var y) :
    scalarizeEnv envVar capVars (.rcInc ptrExpr) =
    .rcInc (scalarizeEnv envVar capVars ptrExpr) := by
  cases ptrExpr with
  | var y => exact absurd rfl (hnv y)
  | _ => simp only [scalarizeEnv]

private theorem nonEscapingEnv_rcInc_nonvar (envVar : VarId) (numCaps : Nat)
    (ptrExpr : Expr) (hnv : ∀ y, ptrExpr ≠ .var y) :
    nonEscapingEnv envVar numCaps (.rcInc ptrExpr) =
    nonEscapingEnv envVar numCaps ptrExpr := by
  cases ptrExpr with
  | var y => exact absurd rfl (hnv y)
  | _ => simp only [nonEscapingEnv]

private theorem scalarizeEnv_rcDec_nonvar (envVar : VarId) (capVars : List VarId)
    (ptrExpr : Expr) (hnv : ∀ y, ptrExpr ≠ .var y) :
    scalarizeEnv envVar capVars (.rcDec ptrExpr) =
    .rcDec (scalarizeEnv envVar capVars ptrExpr) := by
  cases ptrExpr with
  | var y => exact absurd rfl (hnv y)
  | _ => simp only [scalarizeEnv]

private theorem nonEscapingEnv_rcDec_nonvar (envVar : VarId) (numCaps : Nat)
    (ptrExpr : Expr) (hnv : ∀ y, ptrExpr ≠ .var y) :
    nonEscapingEnv envVar numCaps (.rcDec ptrExpr) =
    nonEscapingEnv envVar numCaps ptrExpr := by
  cases ptrExpr with
  | var y => exact absurd rfl (hnv y)
  | _ => simp only [nonEscapingEnv]

theorem scalarize_non_escaping_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem) (hop : OpaqueParametric opSem)
    (envVar : VarId) (privAddr : Nat) (capVars : List VarId)
    (R : AddrInj) (ρ1 ρ2 : LocalEnv) (h1 h2 : Heap) (e : Expr)
    (v1 : Val) (h1' : Heap)
    (hsim : HeapSim R h1 h2)
    (henv : EnvSimExcept R envVar ρ1 ρ2)
    (hpriv : PrivEnvInv R h1 ρ1 ρ2 envVar privAddr capVars)
    (hnoesc : nonEscapingEnv envVar capVars.length e = true)
    (hnoshad : noShadowing capVars e = true)
    (hok : eval fuel ft opSem ρ1 h1 e = .ok v1 h1') :
    ∃ R' v2 h2',
      InjExtends R R' ∧
      eval fuel ft opSem ρ2 h2 (scalarizeEnv envVar capVars e) = .ok v2 h2' ∧
      ValSim R' v1 v2 ∧
      HeapSim R' h1' h2' ∧
      h1.nextAddr ≤ h1'.nextAddr ∧
      h1'.allocCount - h1.allocCount = h2'.allocCount - h2.allocCount ∧
      h1.allocCount ≤ h1'.allocCount ∧
      h2.allocCount ≤ h2'.allocCount ∧
      h2'.rcOps - h2.rcOps ≤ h1'.rcOps - h1.rcOps ∧
      h1.rcOps ≤ h1'.rcOps ∧
      h2.rcOps ≤ h2'.rcOps ∧
      R' privAddr = none ∧
      (∀ slots rc, h1.lookup privAddr = some (.envBox slots rc false) →
        ∃ rc', h1'.lookup privAddr = some (.envBox slots rc' false)) := by
  induction fuel generalizing R ρ1 ρ2 h1 h2 e v1 h1' with
  | zero => rw [eval_zero] at hok; cases hok
  | succ f ih =>
      cases e with
      | litInt n =>
          simp only [scalarizeEnv]
          rw [eval_litInt] at hok ⊢; cases hok
          exact ⟨R, .intVal n, h2, injExtends_refl R, rfl, rfl, hsim,
                 Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                 by omega, Nat.le_refl _, Nat.le_refl _, hpriv.unmapped,
                 fun _ rc h => ⟨rc, h⟩⟩
      | litBool b =>
          simp only [scalarizeEnv]
          rw [eval_litBool] at hok ⊢; cases hok
          exact ⟨R, .boolVal b, h2, injExtends_refl R, rfl, rfl, hsim,
                 Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                 by omega, Nat.le_refl _, Nat.le_refl _, hpriv.unmapped,
                 fun _ rc h => ⟨rc, h⟩⟩
      | litUnit =>
          simp only [scalarizeEnv]
          rw [eval_litUnit] at hok ⊢; cases hok
          exact ⟨R, .unitVal, h2, injExtends_refl R, rfl, trivial, hsim,
                 Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                 by omega, Nat.le_refl _, Nat.le_refl _, hpriv.unmapped,
                 fun _ rc h => ⟨rc, h⟩⟩
      | var y =>
          simp only [nonEscapingEnv, Bool.not_eq_true'] at hnoesc
          have hne : y ≠ envVar := fun hEq => by subst hEq; simp at hnoesc
          simp only [scalarizeEnv]
          rw [eval_var] at hok ⊢
          have hy := henv y hne
          cases hl1 : lookupEnv ρ1 y <;> cases hl2 : lookupEnv ρ2 y
          · rw [hl1] at hok; cases hok
          · rw [hl1, hl2] at hy; cases hy
          · rw [hl1, hl2] at hy; cases hy
          · rw [hl1] at hok; rw [hl1, hl2] at hy; cases hok
            exact ⟨R, _, h2, injExtends_refl R, rfl, hy, hsim,
                   Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                   by omega, Nat.le_refl _, Nat.le_refl _, hpriv.unmapped,
                   fun _ rc h => ⟨rc, h⟩⟩
      | binOp op lhs rhs =>
          simp only [nonEscapingEnv, Bool.and_eq_true] at hnoesc
          simp only [noShadowing, Bool.and_eq_true] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_binOp] at hok ⊢
          cases hl : eval f ft opSem ρ1 h1 lhs with
          | err => rw [hl] at hok; cases hok
          | outOfFuel => rw [hl] at hok; cases hok
          | ok vl1 hm1 =>
              rw [hl] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 lhs vl1 hm1 hsim henv hpriv hnoesc.1 hnoshad.1 hl with
                ⟨R1, vl2, hm2, hext1, hl2, hvl, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [hl2]; try dsimp only
              have hpriv1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                rcases hpriv.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                exact
                  { bound := hpriv.bound
                    unmapped := hunm1
                    addrLt := by have := hpriv.addrLt; omega
                    slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                      let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                      ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
              cases hr : eval f ft opSem ρ1 hm1 rhs with
              | err => rw [hr] at hok; cases hok
              | outOfFuel => rw [hr] at hok; cases hok
              | ok vr1 hk1 =>
                  rw [hr] at hok; try dsimp only at hok
                  rcases ih R1 ρ1 ρ2 hm1 hm2 rhs vr1 hk1 hsim1 (envSimExcept_mono hext1 henv)
                      hpriv1 hnoesc.2 hnoshad.2 hr with
                    ⟨R2, vr2, hk2, hext2, hr2, hvr, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                  rw [hr2]; try dsimp only
                  have hvl' := valSim_mono hext2 hvl
                  cases hop1 : evalBinOp op vl1 vr1 with
                  | none => rw [hop1] at hok; cases hok
                  | some vr =>
                      have hop2 : evalBinOp op vl2 vr2 = some vr ∧ ValSim R2 vr vr := by
                        cases op <;> cases vl1 <;> cases vr1 <;> simp [evalBinOp] at hop1
                        all_goals cases vl2 <;> cases vr2 <;> simp [ValSim] at hvl' hvr
                        all_goals subst hvl'; subst hvr; subst hop1; simp [evalBinOp, ValSim]
                      rw [hop1] at hok; dsimp only at hok; cases hok
                      rw [hop2.1]
                      refine ⟨R2, v1, hk2, injExtends_trans hext1 hext2, rfl, hop2.2, hsim2,
                              by omega, by omega, by omega, by omega, by omega, by omega, by omega, hunm2, ?_⟩
                      intro s rc hlu
                      rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                      exact hsl2 s rc' hlu'
      | ite cond tBr eBr =>
          simp only [nonEscapingEnv, Bool.and_eq_true] at hnoesc
          simp only [noShadowing, Bool.and_eq_true] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_ite] at hok ⊢
          cases hc : eval f ft opSem ρ1 h1 cond with
          | err => rw [hc] at hok; cases hok
          | outOfFuel => rw [hc] at hok; cases hok
          | ok vc1 hm1 =>
              rw [hc] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 cond vc1 hm1 hsim henv hpriv hnoesc.1.1 hnoshad.1.1 hc with
                ⟨R1, vc2, hm2, hext1, hc2, hvc, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [hc2]; try dsimp only
              have hpriv1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                rcases hpriv.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                exact
                  { bound := hpriv.bound
                    unmapped := hunm1
                    addrLt := by have := hpriv.addrLt; omega
                    slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                      let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                      ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
              cases vc1 with
              | boolVal b =>
                  try dsimp only at *
                  cases vc2 <;> simp [ValSim] at hvc
                  subst hvc
                  cases b with
                  | true =>
                      rcases ih R1 ρ1 ρ2 hm1 hm2 tBr v1 h1' hsim1 (envSimExcept_mono hext1 henv)
                          hpriv1 hnoesc.1.2 hnoshad.1.2 hok with
                        ⟨R2, v2, h2', hext2, ht2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                      refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, ht2, hv, hsim2,
                              by omega, by omega, by omega, by omega, by omega, by omega, by omega, hunm2, ?_⟩
                      intro s rc hlu
                      rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                      exact hsl2 s rc' hlu'
                  | false =>
                      rcases ih R1 ρ1 ρ2 hm1 hm2 eBr v1 h1' hsim1 (envSimExcept_mono hext1 henv)
                          hpriv1 hnoesc.2 hnoshad.2 hok with
                        ⟨R2, v2, h2', hext2, he2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                      refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, he2, hv, hsim2,
                              by omega, by omega, by omega, by omega, by omega, by omega, by omega, hunm2, ?_⟩
                      intro s rc hlu
                      rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                      exact hsl2 s rc' hlu'
              | _ => cases hok
      | letBind y rhs body =>
          simp only [nonEscapingEnv, Bool.and_eq_true] at hnoesc
          simp only [noShadowing, Bool.and_eq_true, Bool.not_eq_true'] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_letBind] at hok ⊢
          cases hr : eval f ft opSem ρ1 h1 rhs with
          | err => rw [hr] at hok; cases hok
          | outOfFuel => rw [hr] at hok; cases hok
          | ok vr1 hm1 =>
              rw [hr] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 rhs vr1 hm1 hsim henv hpriv hnoesc.1 hnoshad.1.2 hr with
                ⟨R1, vr2, hm2, hext1, hr2, hvr, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [hr2]; try dsimp only
              by_cases hEq : y = envVar
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte]
                have henvAll := envSimExcept_bind_self_all (envSimExcept_mono hext1 henv) hvr
                rcases eval_sim_all f ft opSem hop R1 (bindEnv ρ1 y vr1) (bindEnv ρ2 y vr2)
                    hm1 hm2 body v1 h1' hsim1 henvAll hok with
                  ⟨R2, v2, h2', hext2, hb2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpr2⟩
                have hp2 := hpr2 privAddr (by have := hpriv.addrLt; omega) hunm1
                refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, hb2, hv, hsim2,
                        by omega, by omega, by omega, by omega, by omega, by omega, by omega, hp2.2, ?_⟩
                intro s rc hlu
                rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                exact ⟨rc', by rw [hp2.1]; exact hlu'⟩
              · have hbeq : (y == envVar) = false := by
                  cases hB : (y == envVar)
                  · rfl
                  · exfalso; exact hEq (eq_of_beq hB)
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hnoesc ⊢
                have hpriv1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                  rcases hpriv.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                  rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                  exact
                    { bound := hpriv.bound
                      unmapped := hunm1
                      addrLt := by have := hpriv.addrLt; omega
                      slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                        let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                        ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
                have hpriv1' := privEnvInv_bind_ne hpriv1 hEq hnoshad.1.1 vr1 vr2
                have henv1 := envSimExcept_bind_ne (envSimExcept_mono hext1 henv) hEq hvr
                rcases ih R1 (bindEnv ρ1 y vr1) (bindEnv ρ2 y vr2) hm1 hm2 body v1 h1'
                    hsim1 henv1 hpriv1' hnoesc.2 hnoshad.2 hok with
                  ⟨R2, v2, h2', hext2, hb2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, hb2, hv, hsim2,
                        by omega, by omega, by omega, by omega, by omega, by omega, by omega, hunm2, ?_⟩
                intro s rc hlu
                rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                exact hsl2 s rc' hlu'
      | seq e1 e2 =>
          simp only [nonEscapingEnv, Bool.and_eq_true] at hnoesc
          simp only [noShadowing, Bool.and_eq_true] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_seq] at hok ⊢
          cases h1e : eval f ft opSem ρ1 h1 e1 with
          | err => rw [h1e] at hok; cases hok
          | outOfFuel => rw [h1e] at hok; cases hok
          | ok va1 hm1 =>
              rw [h1e] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 e1 va1 hm1 hsim henv hpriv hnoesc.1 hnoshad.1 h1e with
                ⟨R1, va2, hm2, hext1, h1e2, _, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [h1e2]; try dsimp only
              have hpriv1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                rcases hpriv.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                exact
                  { bound := hpriv.bound
                    unmapped := hunm1
                    addrLt := by have := hpriv.addrLt; omega
                    slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                      let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                      ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
              rcases ih R1 ρ1 ρ2 hm1 hm2 e2 v1 h1' hsim1 (envSimExcept_mono hext1 henv)
                  hpriv1 hnoesc.2 hnoshad.2 hok with
                ⟨R2, v2, h2', hext2, h2e2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
              refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, h2e2, hv, hsim2,
                      by omega, by omega, by omega, by omega, by omega, by omega, by omega, hunm2, ?_⟩
              intro s rc hlu
              rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
              exact hsl2 s rc' hlu'
      | allocEnv caps isMut =>
          simp only [nonEscapingEnv] at hnoesc
          simp only [noShadowing] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_allocEnv] at hok ⊢
          have hlistAux : ∀ (es : List Expr) (acc1 acc2 : List Val) (R0 : AddrInj) (ha1 ha2 : Heap)
              (vs1 : List Val) (hb1 : Heap),
              HeapSim R0 ha1 ha2 → EnvSimExcept R0 envVar ρ1 ρ2 →
              PrivEnvInv R0 ha1 ρ1 ρ2 envVar privAddr capVars →
              ValListSim R0 acc1 acc2 →
              es.all (nonEscapingEnv envVar capVars.length) = true →
              es.all (noShadowing capVars) = true →
              evalExprList (eval f ft opSem) ρ1 ha1 es acc1 = .ok vs1 hb1 →
              ∃ R1 vs2 hb2,
                InjExtends R0 R1 ∧
                evalExprList (eval f ft opSem) ρ2 ha2 (es.map (scalarizeEnv envVar capVars)) acc2 = .ok vs2 hb2 ∧
                ValListSim R1 vs1 vs2 ∧
                HeapSim R1 hb1 hb2 ∧
                ha1.nextAddr ≤ hb1.nextAddr ∧
                hb1.allocCount - ha1.allocCount = hb2.allocCount - ha2.allocCount ∧
                ha1.allocCount ≤ hb1.allocCount ∧
                ha2.allocCount ≤ hb2.allocCount ∧
                hb2.rcOps - ha2.rcOps ≤ hb1.rcOps - ha1.rcOps ∧
                ha1.rcOps ≤ hb1.rcOps ∧
                ha2.rcOps ≤ hb2.rcOps ∧
                R1 privAddr = none ∧
                (∀ s rc, ha1.lookup privAddr = some (.envBox s rc false) →
                  ∃ rc', hb1.lookup privAddr = some (.envBox s rc' false)) := by
            intro es
            induction es with
            | nil =>
                intro acc1 acc2 R0 ha1 ha2 vs1 hb1 hs0 he0 hpr0 hacc _ _ hlo
                simp only [evalExprList, EvalListRes.ok.injEq] at hlo
                rcases hlo with ⟨rfl, rfl⟩
                exact ⟨R0, acc2.reverse, ha2, injExtends_refl R0, rfl,
                       valListSim_reverse hacc, hs0, Nat.le_refl _, by omega,
                       Nat.le_refl _, Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                       hpr0.unmapped, fun _ rc h => ⟨rc, h⟩⟩
            | cons ei rest ihr =>
                intro acc1 acc2 R0 ha1 ha2 vs1 hb1 hs0 he0 hpr0 hacc hneE hnsE hlo
                simp only [List.all_cons, Bool.and_eq_true] at hneE hnsE
                simp only [List.map_cons, evalExprList] at hlo ⊢
                cases hei : eval f ft opSem ρ1 ha1 ei with
                | err => rw [hei] at hlo; cases hlo
                | outOfFuel => rw [hei] at hlo; cases hlo
                | ok vi1 hm1 =>
                    rw [hei] at hlo
                    rcases ih R0 ρ1 ρ2 ha1 ha2 ei vi1 hm1 hs0 he0 hpr0 hneE.1 hnsE.1 hei with
                      ⟨R1, vi2, hm2, hext1, hei2, hvi, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
                    rw [hei2]
                    have hpr1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                      rcases hpr0.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                      rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                      exact
                        { bound := hpr0.bound
                          unmapped := hunm1
                          addrLt := by have := hpr0.addrLt; omega
                          slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                            let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                            ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
                    rcases ihr (vi1 :: acc1) (vi2 :: acc2) R1 hm1 hm2 vs1 hb1 hsim1
                        (envSimExcept_mono hext1 he0) hpr1
                        ⟨hvi, valListSim_mono hext1 hacc⟩ hneE.2 hnsE.2 hlo with
                      ⟨R2, vs2, hb2, hext2, hrest2, hvs, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                    refine ⟨R2, vs2, hb2, injExtends_trans hext1 hext2, hrest2, hvs, hsim2,
                            by omega, by omega, by omega, by omega, by omega, by omega, by omega, hunm2, ?_⟩
                    intro s rc hlu
                    rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                    exact hsl2 s rc' hlu'
          cases hlo : evalExprList (eval f ft opSem) ρ1 h1 caps [] with
          | err => rw [hlo] at hok; cases hok
          | outOfFuel => rw [hlo] at hok; cases hok
          | ok vs1 hm1 =>
              rw [hlo] at hok; try dsimp only at hok; cases hok
              rcases hlistAux caps [] [] R h1 h2 vs1 hm1 hsim henv hpriv trivial hnoesc hnoshad hlo with
                ⟨R1, vs2, hm2, hext1, hlo2, hvs, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [hlo2]; try dsimp only
              have halloc := heapSim_alloc_both hsim1 (o1 := .envBox vs1 1 isMut) (o2 := .envBox vs2 1 isMut)
                ⟨hvs, rfl, rfl⟩
              rcases halloc with ⟨hext2, hself, hsim2⟩
              have hnePriv : privAddr ≠ hm1.nextAddr := by have := hpriv.addrLt; omega
              have hbeqPriv : (privAddr == hm1.nextAddr) = false := by
                cases hB : (privAddr == hm1.nextAddr)
                · rfl
                · exfalso; exact hnePriv (eq_of_beq hB)
              refine ⟨extendInj R1 hm1.nextAddr hm2.nextAddr, .envPtr hm2.nextAddr,
                      (hm2.alloc (.envBox vs2 1 isMut)).2,
                      injExtends_trans hext1 hext2, rfl, hself, hsim2,
                      by simp only [alloc_nextAddr]; omega,
                      by simp only [alloc_allocCount]; omega,
                      by simp only [alloc_allocCount]; omega,
                      by simp only [alloc_allocCount]; omega,
                      by simp only [alloc_rcOps]; omega,
                      by simp only [alloc_rcOps]; omega,
                      by simp only [alloc_rcOps]; omega,
                      by simp [extendInj, hbeqPriv, hunm1], ?_⟩
              intro s rc hlu
              rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
              exact ⟨rc', by rw [lookup_alloc_ne hm1 _ privAddr hnePriv]; exact hlu'⟩
      | loadEnvSlot envExpr idx =>
          by_cases hIsVar : ∃ y, envExpr = .var y
          · rcases hIsVar with ⟨y, rfl⟩
            by_cases hEq : y = envVar
            · subst hEq
              simp only [nonEscapingEnv, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hnoesc
              rcases hpriv.slotsLive with ⟨slots, rc, hlu, hlen, hmatch⟩
              have hgetCv : ∃ cv, capVars[idx]? = some cv :=
                ⟨capVars[idx], List.getElem?_eq_getElem hnoesc⟩
              rcases hgetCv with ⟨cv, hcv⟩
              rcases hmatch idx cv hcv with ⟨w1, w2, hs1, hs2, hvs⟩
              simp only [scalarizeEnv, beq_self_eq_true, ↓reduceIte, hcv]
              rw [eval_loadEnvSlot] at hok
              rw [eval_var]
              cases f with
              | zero => rw [eval_zero] at hok; cases hok
              | succ f' =>
                  rw [eval_var, hpriv.bound] at hok; try dsimp only at hok
                  rw [hlu] at hok; try dsimp only at hok
                  by_cases hrc : rc > 0
                  · simp only [hrc, ↓reduceIte, hs1, EvalRes.ok.injEq] at hok
                    rcases hok with ⟨rfl, rfl⟩
                    rw [hs2]
                    exact ⟨R, w2, h2, injExtends_refl R, rfl, hvs, hsim,
                           Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                           by omega, Nat.le_refl _, Nat.le_refl _, hpriv.unmapped,
                           fun _ rc' h => ⟨rc', h⟩⟩
                  · simp only [hrc, ↓reduceIte] at hok; cases hok
            · have hbeq : (y == envVar) = false := by
                cases hB : (y == envVar)
                · rfl
                · exfalso; exact hEq (eq_of_beq hB)
              simp only [scalarizeEnv, hbeq, Bool.false_eq_true, ↓reduceIte]
              rw [eval_loadEnvSlot] at hok ⊢
              cases f with
              | zero => rw [eval_zero] at hok; cases hok
              | succ f' =>
                  rw [eval_var] at hok ⊢
                  have hy := henv y hEq
                  cases hl1 : lookupEnv ρ1 y <;> cases hl2 : lookupEnv ρ2 y
                  · rw [hl1] at hok; cases hok
                  · rw [hl1, hl2] at hy; cases hy
                  · rw [hl1, hl2] at hy; cases hy
                  · rw [hl1] at hok; rw [hl1, hl2] at hy; try dsimp only at hok ⊢
                    rename_i vy1 vy2
                    cases vy1 with
                    | envPtr a1 =>
                        try dsimp only at *
                        cases vy2 <;> simp [ValSim] at hy
                        rename_i a2
                        have hcell := hsim.cellOk a1 a2 hy
                        cases hlu1 : h1.lookup a1 <;> cases hlu2 : h2.lookup a2
                        · rw [hlu1] at hok; cases hok
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                          rename_i o1 o2
                          cases o1 with
                          | closBox _ _ _ => cases hok
                          | envBox s1 rc1 m1 =>
                          cases o2 <;> simp [ObjSim] at hcell
                          rename_i s2 rc2 m2
                          rcases hcell with ⟨hs, rfl, rfl⟩
                          by_cases hrc : rc1 > 0
                          · simp only [hrc, ↓reduceIte] at hok ⊢
                            have hget := valListSim_getElem? hs idx
                            cases hg1 : s1[idx]? <;> cases hg2 : s2[idx]?
                            · rw [hg1] at hok; cases hok
                            · rw [hg1, hg2] at hget; cases hget
                            · rw [hg1, hg2] at hget; cases hget
                            · rw [hg1] at hok; (try rw [hg2]); rw [hg1, hg2] at hget; cases hok
                              exact ⟨R, _, h2, injExtends_refl R, rfl, hget, hsim,
                                     Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _,
                                     by omega, Nat.le_refl _, Nat.le_refl _, hpriv.unmapped,
                                     fun _ rc' h => ⟨rc', h⟩⟩
                          · simp only [hrc, ↓reduceIte] at hok; cases hok
                    | _ => cases hok
          · have hnv : ∀ y, envExpr ≠ .var y := fun y h => hIsVar ⟨y, h⟩
            rw [nonEscapingEnv_loadEnvSlot_nonvar envVar capVars.length envExpr idx hnv] at hnoesc
            simp only [noShadowing] at hnoshad
            rw [scalarizeEnv_loadEnvSlot_nonvar envVar capVars envExpr idx hnv]
            rw [eval_loadEnvSlot] at hok ⊢
            cases he : eval f ft opSem ρ1 h1 envExpr with
            | err => rw [he] at hok; cases hok
            | outOfFuel => rw [he] at hok; cases hok
            | ok ve1 hm1 =>
                rw [he] at hok; try dsimp only at hok
                rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv hpriv hnoesc hnoshad he with
                  ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
                rw [he2]; try dsimp only
                cases ve1 with
                | envPtr a1 =>
                    try dsimp only at *
                    cases ve2 <;> simp [ValSim] at hve
                    rename_i a2
                    have hcell := hsim1.cellOk a1 a2 hve
                    cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                    · rw [hlu1] at hok; cases hok
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                      rename_i o1 o2
                      cases o1 with
                      | closBox _ _ _ => cases hok
                      | envBox s1 rc1 m1 =>
                      cases o2 <;> simp [ObjSim] at hcell
                      rename_i s2 rc2 m2
                      rcases hcell with ⟨hs, rfl, rfl⟩
                      by_cases hrc : rc1 > 0
                      · simp only [hrc, ↓reduceIte] at hok ⊢
                        have hget := valListSim_getElem? hs idx
                        cases hg1 : s1[idx]? <;> cases hg2 : s2[idx]?
                        · rw [hg1] at hok; cases hok
                        · rw [hg1, hg2] at hget; cases hget
                        · rw [hg1, hg2] at hget; cases hget
                        · rw [hg1] at hok; (try rw [hg2]); rw [hg1, hg2] at hget; cases hok
                          exact ⟨R1, _, hm2, hext1, rfl, hget, hsim1, hn1, had1, hle1a, hle1b,
                                 hrc1, hrl1, hrl2, hunm1, hsl1⟩
                      · simp only [hrc, ↓reduceIte] at hok; cases hok
                | _ => cases hok
      | storeEnvSlot envExpr idx valExpr =>
          simp only [nonEscapingEnv, Bool.and_eq_true] at hnoesc
          simp only [noShadowing, Bool.and_eq_true] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_storeEnvSlot] at hok ⊢
          cases he : eval f ft opSem ρ1 h1 envExpr with
          | err => rw [he] at hok; cases hok
          | outOfFuel => rw [he] at hok; cases hok
          | ok ve1 hm1 =>
              rw [he] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv hpriv hnoesc.1 hnoshad.1 he with
                ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [he2]; try dsimp only
              have hpriv1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                rcases hpriv.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                exact
                  { bound := hpriv.bound
                    unmapped := hunm1
                    addrLt := by have := hpriv.addrLt; omega
                    slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                      let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                      ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
              cases ve1 with
              | envPtr a1 =>
                  try dsimp only at *
                  cases ve2 <;> simp [ValSim] at hve
                  rename_i a2; dsimp only
                  cases hv : eval f ft opSem ρ1 hm1 valExpr with
                  | err => rw [hv] at hok; cases hok
                  | outOfFuel => rw [hv] at hok; cases hok
                  | ok vv1 hk1 =>
                      rw [hv] at hok; try dsimp only at hok
                      rcases ih R1 ρ1 ρ2 hm1 hm2 valExpr vv1 hk1 hsim1 (envSimExcept_mono hext1 henv)
                          hpriv1 hnoesc.2 hnoshad.2 hv with
                        ⟨R2, vv2, hk2, hext2, hv2, hvv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                      rw [hv2]; try dsimp only
                      have hRa : R2 a1 = some a2 := hext2 a1 a2 hve
                      have hcell := hsim2.cellOk a1 a2 hRa
                      cases hlu1 : hk1.lookup a1 <;> cases hlu2 : hk2.lookup a2
                      · rw [hlu1] at hok; cases hok
                      · rw [hlu1, hlu2] at hcell; cases hcell
                      · rw [hlu1, hlu2] at hcell; cases hcell
                      · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                        rename_i o1 o2
                        cases o1 with
                        | closBox _ _ _ => cases hok
                        | envBox s1 rc1 m1 =>
                        cases o2 <;> simp [ObjSim] at hcell
                        rename_i s2 rc2 m2
                        rcases hcell with ⟨hs, rfl, rfl⟩
                        cases m1 with
                        | false => cases hok
                        | true =>
                            by_cases hrc : rc1 > 0
                            · simp only [hrc, ↓reduceIte] at hok ⊢
                              have hset := valListSim_setSlot hs hvv idx
                              cases hss1 : setSlot s1 idx vv1 <;> cases hss2 : setSlot s2 idx vv2
                              · rw [hss1] at hok; cases hok
                              · rw [hss1, hss2] at hset; cases hset
                              · rw [hss1, hss2] at hset; cases hset
                              · rw [hss1] at hok; (try rw [hss2]); rw [hss1, hss2] at hset; cases hok
                                rename_i ws1 ws2
                                have hsim3 := heapSim_update_both hsim2 hRa
                                  (o1 := .envBox ws1 rc1 true) (o2 := .envBox ws2 rc1 true) ⟨hset, rfl, rfl⟩
                                have hnePriv : privAddr ≠ a1 := fun hEq => by subst hEq; rw [hunm2] at hRa; cases hRa
                                refine ⟨R2, .unitVal, hk2.update a2 (.envBox ws2 rc1 true),
                                        injExtends_trans hext1 hext2, rfl, trivial, hsim3,
                                        by simp only [update_nextAddr]; omega,
                                        by simp only [update_allocCount]; omega,
                                        by simp only [update_allocCount]; omega,
                                        by simp only [update_allocCount]; omega,
                                        by simp only [update_rcOps]; omega,
                                        by simp only [update_rcOps]; omega,
                                        by simp only [update_rcOps]; omega, hunm2, ?_⟩
                                intro s rc hlu
                                rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                                rcases hsl2 s rc' hlu' with ⟨rc'', hlu''⟩
                                exact ⟨rc'', by rw [lookup_update_ne hk1 a1 privAddr _ hnePriv]; exact hlu''⟩
                            · simp only [hrc, ↓reduceIte] at hok; cases hok
              | _ => cases hok
      | mkClosure fnId envExpr =>
          simp only [nonEscapingEnv] at hnoesc
          simp only [noShadowing] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_mkClosure] at hok ⊢
          cases he : eval f ft opSem ρ1 h1 envExpr with
          | err => rw [he] at hok; cases hok
          | outOfFuel => rw [he] at hok; cases hok
          | ok ve1 hm1 =>
              rw [he] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv hpriv hnoesc hnoshad he with
                ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [he2]; try dsimp only
              cases ve1 with
              | envPtr e1 =>
                  try dsimp only at *
                  cases ve2 <;> simp [ValSim] at hve
                  rename_i e2
                  cases hok
                  have halloc := heapSim_alloc_both hsim1
                    (o1 := .closBox fnId e1 1) (o2 := .closBox fnId e2 1) ⟨rfl, hve, rfl⟩
                  rcases halloc with ⟨hext2, hself, hsim2⟩
                  have hnePriv : privAddr ≠ hm1.nextAddr := by have := hpriv.addrLt; omega
                  have hbeqPriv : (privAddr == hm1.nextAddr) = false := by
                    cases hB : (privAddr == hm1.nextAddr)
                    · rfl
                    · exfalso; exact hnePriv (eq_of_beq hB)
                  refine ⟨extendInj R1 hm1.nextAddr hm2.nextAddr, .closPtr hm2.nextAddr,
                          (hm2.alloc (.closBox fnId e2 1)).2,
                          injExtends_trans hext1 hext2, rfl, hself, hsim2,
                          by simp only [alloc_nextAddr]; omega,
                          by simp only [alloc_allocCount]; omega,
                          by simp only [alloc_allocCount]; omega,
                          by simp only [alloc_allocCount]; omega,
                          by simp only [alloc_rcOps]; omega,
                          by simp only [alloc_rcOps]; omega,
                          by simp only [alloc_rcOps]; omega,
                          by simp [extendInj, hbeqPriv, hunm1], ?_⟩
                  intro s rc hlu
                  rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                  exact ⟨rc', by rw [lookup_alloc_ne hm1 _ privAddr hnePriv]; exact hlu'⟩
              | _ => cases hok
      | callIndirect closExpr argExpr =>
          simp only [nonEscapingEnv, Bool.and_eq_true] at hnoesc
          simp only [noShadowing, Bool.and_eq_true] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_callIndirect] at hok ⊢
          cases hc : eval f ft opSem ρ1 h1 closExpr with
          | err => rw [hc] at hok; cases hok
          | outOfFuel => rw [hc] at hok; cases hok
          | ok vc1 hm1 =>
              rw [hc] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 closExpr vc1 hm1 hsim henv hpriv hnoesc.1 hnoshad.1 hc with
                ⟨R1, vc2, hm2, hext1, hc2, hvc, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [hc2]; try dsimp only
              have hpriv1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                rcases hpriv.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                exact
                  { bound := hpriv.bound
                    unmapped := hunm1
                    addrLt := by have := hpriv.addrLt; omega
                    slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                      let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                      ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
              cases vc1 with
              | closPtr c1 =>
                  try dsimp only at *
                  cases vc2 <;> simp [ValSim] at hvc
                  rename_i c2
                  have hcell := hsim1.cellOk c1 c2 hvc
                  cases hlu1 : hm1.lookup c1 <;> cases hlu2 : hm2.lookup c2
                  · rw [hlu1] at hok; cases hok
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · rw [hlu1, hlu2] at hcell; cases hcell
                  · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                    rename_i o1 o2
                    cases o1 with
                    | envBox _ _ _ => cases hok
                    | closBox fn1 e1 rc1 =>
                    cases o2 <;> simp [ObjSim] at hcell
                    rename_i fn2 e2 rc2
                    rcases hcell with ⟨rfl, heR, rfl⟩
                    by_cases hrc : rc1 > 0
                    · simp only [hrc, ↓reduceIte] at hok ⊢
                      cases ha : eval f ft opSem ρ1 hm1 argExpr with
                      | err => rw [ha] at hok; cases hok
                      | outOfFuel => rw [ha] at hok; cases hok
                      | ok va1 hk1 =>
                          rw [ha] at hok; try dsimp only at hok
                          rcases ih R1 ρ1 ρ2 hm1 hm2 argExpr va1 hk1 hsim1 (envSimExcept_mono hext1 henv)
                              hpriv1 hnoesc.2 hnoshad.2 ha with
                            ⟨R2, va2, hk2, hext2, ha2, hva, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                          rw [ha2]; try dsimp only
                          cases hfn : ft fn1 with
                          | none => rw [hfn] at hok; cases hok
                          | some fn =>
                              rw [hfn] at hok; try dsimp only at hok
                              have hcalleeEnv : EnvSimAll R2
                                  (bindEnv (bindEnv [] fn.envParam (.envPtr e1)) fn.argParam va1)
                                  (bindEnv (bindEnv [] fn.envParam (.envPtr e2)) fn.argParam va2) :=
                                envSimAll_bind
                                  (envSimAll_bind (fun _ => trivial) fn.envParam (v1 := .envPtr e1) (v2 := .envPtr e2) (hext2 e1 e2 heR))
                                  fn.argParam hva
                              rcases eval_sim_all f ft opSem hop R2 _ _ hk1 hk2 fn.body v1 h1'
                                  hsim2 hcalleeEnv hok with
                                ⟨R3, v2, h2', hext3, hb2, hv, hsim3, hn3, had3, hle3a, hle3b, hrc3, hrl5, hrl6, hpr3⟩
                              have hp3 := hpr3 privAddr (by have := hpriv.addrLt; omega) hunm2
                              refine ⟨R3, v2, h2', injExtends_trans hext1 (injExtends_trans hext2 hext3),
                                      hb2, hv, hsim3,
                                      by omega, by omega, by omega, by omega, by omega, by omega, by omega, hp3.2, ?_⟩
                              intro s rc hlu
                              rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                              rcases hsl2 s rc' hlu' with ⟨rc'', hlu''⟩
                              exact ⟨rc'', by rw [hp3.1]; exact hlu''⟩
                    · simp only [hrc, ↓reduceIte] at hok; cases hok
              | _ => cases hok
      | callDirect fnId envExpr argExpr =>
          simp only [nonEscapingEnv, Bool.and_eq_true] at hnoesc
          simp only [noShadowing, Bool.and_eq_true] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_callDirect] at hok ⊢
          cases he : eval f ft opSem ρ1 h1 envExpr with
          | err => rw [he] at hok; cases hok
          | outOfFuel => rw [he] at hok; cases hok
          | ok ve1 hm1 =>
              rw [he] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 envExpr ve1 hm1 hsim henv hpriv hnoesc.1 hnoshad.1 he with
                ⟨R1, ve2, hm2, hext1, he2, hve, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [he2]; try dsimp only
              have hpriv1 : PrivEnvInv R1 hm1 ρ1 ρ2 envVar privAddr capVars := by
                rcases hpriv.slotsLive with ⟨s0, rc0, hlu0, hlen0, hm0⟩
                rcases hsl1 s0 rc0 hlu0 with ⟨rc0', hlu0'⟩
                exact
                  { bound := hpriv.bound
                    unmapped := hunm1
                    addrLt := by have := hpriv.addrLt; omega
                    slotsLive := ⟨s0, rc0', hlu0', hlen0, fun i cv hcv =>
                      let ⟨w1, w2, a, b, c⟩ := hm0 i cv hcv
                      ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
              cases ve1 with
              | envPtr e1 =>
                  try dsimp only at *
                  cases ve2 <;> simp [ValSim] at hve
                  rename_i e2; dsimp only
                  cases ha : eval f ft opSem ρ1 hm1 argExpr with
                  | err => rw [ha] at hok; cases hok
                  | outOfFuel => rw [ha] at hok; cases hok
                  | ok va1 hk1 =>
                      rw [ha] at hok; try dsimp only at hok
                      rcases ih R1 ρ1 ρ2 hm1 hm2 argExpr va1 hk1 hsim1 (envSimExcept_mono hext1 henv)
                          hpriv1 hnoesc.2 hnoshad.2 ha with
                        ⟨R2, va2, hk2, hext2, ha2, hva, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hunm2, hsl2⟩
                      rw [ha2]; try dsimp only
                      cases hfn : ft fnId with
                      | none => rw [hfn] at hok; cases hok
                      | some fn =>
                          rw [hfn] at hok; try dsimp only at hok
                          have hcalleeEnv : EnvSimAll R2
                              (bindEnv (bindEnv [] fn.envParam (.envPtr e1)) fn.argParam va1)
                              (bindEnv (bindEnv [] fn.envParam (.envPtr e2)) fn.argParam va2) :=
                            envSimAll_bind
                              (envSimAll_bind (fun _ => trivial) fn.envParam (v1 := .envPtr e1) (v2 := .envPtr e2) (hext2 e1 e2 hve))
                              fn.argParam hva
                          rcases eval_sim_all f ft opSem hop R2 _ _ hk1 hk2 fn.body v1 h1'
                              hsim2 hcalleeEnv hok with
                            ⟨R3, v2, h2', hext3, hb2, hv, hsim3, hn3, had3, hle3a, hle3b, hrc3, hrl5, hrl6, hpr3⟩
                          have hp3 := hpr3 privAddr (by have := hpriv.addrLt; omega) hunm2
                          refine ⟨R3, v2, h2', injExtends_trans hext1 (injExtends_trans hext2 hext3),
                                  hb2, hv, hsim3,
                                  by omega, by omega, by omega, by omega, by omega, by omega, by omega, hp3.2, ?_⟩
                          intro s rc hlu
                          rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                          rcases hsl2 s rc' hlu' with ⟨rc'', hlu''⟩
                          exact ⟨rc'', by rw [hp3.1]; exact hlu''⟩
              | _ => cases hok
      | rcInc ptrExpr =>
          by_cases hIsVar : ∃ y, ptrExpr = .var y
          · rcases hIsVar with ⟨y, rfl⟩
            by_cases hEq : y = envVar
            · subst hEq
              simp only [scalarizeEnv, beq_self_eq_true, ↓reduceIte]
              rw [eval_rcInc] at hok
              rw [eval_litUnit]
              cases f with
              | zero => rw [eval_zero] at hok; cases hok
              | succ f' =>
                  rw [eval_var, hpriv.bound] at hok; try dsimp only at hok
                  rcases hpriv.slotsLive with ⟨slots, rc, hlu, _, _⟩
                  rw [hlu] at hok; try dsimp only at hok
                  by_cases hrc : rc > 0
                  · simp only [hrc, ↓reduceIte, EvalRes.ok.injEq] at hok
                    rcases hok with ⟨rfl, rfl⟩
                    have hsim' := heapSim_updateRc_left_private hsim hpriv.unmapped hpriv.addrLt
                      (.envBox slots (rc + 1) false)
                    refine ⟨R, .unitVal, h2, injExtends_refl R, rfl, trivial, hsim',
                            by simp only [updateRc_nextAddr]; omega,
                            by simp only [updateRc_allocCount]; omega,
                            by simp only [updateRc_allocCount]; omega,
                            Nat.le_refl _,
                            by simp only [updateRc_rcOps]; omega,
                            by simp only [updateRc_rcOps]; omega,
                            Nat.le_refl _, hpriv.unmapped, ?_⟩
                    intro s0 rc0 hlu0
                    rw [hlu] at hlu0; cases hlu0
                    exact ⟨rc + 1, lookup_updateRc_self h1 privAddr _⟩
                  · simp only [hrc, ↓reduceIte] at hok; cases hok
            · have hbeq : (y == envVar) = false := by
                cases hB : (y == envVar)
                · rfl
                · exfalso; exact hEq (eq_of_beq hB)
              simp only [scalarizeEnv, hbeq, Bool.false_eq_true, ↓reduceIte]
              rw [eval_rcInc] at hok ⊢
              cases f with
              | zero => rw [eval_zero] at hok; cases hok
              | succ f' =>
                  rw [eval_var] at hok ⊢
                  have hy := henv y hEq
                  cases hl1 : lookupEnv ρ1 y <;> cases hl2 : lookupEnv ρ2 y
                  · rw [hl1] at hok; cases hok
                  · rw [hl1, hl2] at hy; cases hy
                  · rw [hl1, hl2] at hy; cases hy
                  · rw [hl1] at hok; rw [hl1, hl2] at hy; try dsimp only at hok ⊢
                    rename_i vp1 vp2
                    cases vp1 with
                    | envPtr a1 =>
                        try dsimp only at *
                        cases vp2 <;> simp [ValSim] at hy
                        rename_i a2
                        have hcell := hsim.cellOk a1 a2 hy
                        cases hlu1 : h1.lookup a1 <;> cases hlu2 : h2.lookup a2
                        · rw [hlu1] at hok; cases hok
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                          rename_i o1 o2
                          cases o1 with
                          | closBox _ _ _ => cases hok
                          | envBox s1 rc1 m1 =>
                          cases o2 <;> simp [ObjSim] at hcell
                          rename_i s2 rc2 m2
                          rcases hcell with ⟨hs, rfl, rfl⟩
                          by_cases hrc : rc1 > 0
                          · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                            have hsim2 := heapSim_updateRc_both hsim hy
                              (o1 := .envBox s1 (rc1 + 1) m1) (o2 := .envBox s2 (rc1 + 1) m1) ⟨hs, rfl, rfl⟩
                            have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hpriv.unmapped] at hy; cases hy
                            exact ⟨R, .unitVal, h2.updateRc a2 (.envBox s2 (rc1 + 1) m1),
                                   injExtends_refl R, rfl, trivial, hsim2,
                                   by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                   by simp only [updateRc_rcOps]; omega, hpriv.unmapped,
                                   fun s rc h => ⟨rc, by rw [lookup_updateRc_ne h1 a1 privAddr _ hnePriv]; exact h⟩⟩
                          · simp only [hrc, ↓reduceIte] at hok; cases hok
                    | closPtr a1 =>
                        try dsimp only at *
                        cases vp2 <;> simp [ValSim] at hy
                        rename_i a2
                        have hcell := hsim.cellOk a1 a2 hy
                        cases hlu1 : h1.lookup a1 <;> cases hlu2 : h2.lookup a2
                        · rw [hlu1] at hok; cases hok
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                          rename_i o1 o2
                          cases o1 with
                          | envBox _ _ _ => cases hok
                          | closBox fn1 e1 rc1 =>
                          cases o2 <;> simp [ObjSim] at hcell
                          rename_i fn2 e2 rc2
                          rcases hcell with ⟨rfl, heR, rfl⟩
                          by_cases hrc : rc1 > 0
                          · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                            have hsim2 := heapSim_updateRc_both hsim hy
                              (o1 := .closBox fn1 e1 (rc1 + 1)) (o2 := .closBox fn1 e2 (rc1 + 1)) ⟨rfl, heR, rfl⟩
                            have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hpriv.unmapped] at hy; cases hy
                            exact ⟨R, .unitVal, h2.updateRc a2 (.closBox fn1 e2 (rc1 + 1)),
                                   injExtends_refl R, rfl, trivial, hsim2,
                                   by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                   by simp only [updateRc_rcOps]; omega, hpriv.unmapped,
                                   fun s rc h => ⟨rc, by rw [lookup_updateRc_ne h1 a1 privAddr _ hnePriv]; exact h⟩⟩
                          · simp only [hrc, ↓reduceIte] at hok; cases hok
                    | _ => cases hok
          · have hnv : ∀ y, ptrExpr ≠ .var y := fun y h => hIsVar ⟨y, h⟩
            rw [nonEscapingEnv_rcInc_nonvar envVar capVars.length ptrExpr hnv] at hnoesc
            simp only [noShadowing] at hnoshad
            rw [scalarizeEnv_rcInc_nonvar envVar capVars ptrExpr hnv]
            rw [eval_rcInc] at hok ⊢
            cases hp : eval f ft opSem ρ1 h1 ptrExpr with
            | err => rw [hp] at hok; cases hok
            | outOfFuel => rw [hp] at hok; cases hok
            | ok vp1 hm1 =>
                rw [hp] at hok; try dsimp only at hok
                rcases ih R ρ1 ρ2 h1 h2 ptrExpr vp1 hm1 hsim henv hpriv hnoesc hnoshad hp with
                  ⟨R1, vp2, hm2, hext1, hp2, hvp, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
                rw [hp2]; try dsimp only
                cases vp1 with
                | envPtr a1 =>
                    try dsimp only at *
                    cases vp2 <;> simp [ValSim] at hvp
                    rename_i a2
                    have hcell := hsim1.cellOk a1 a2 hvp
                    cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                    · rw [hlu1] at hok; cases hok
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                      rename_i o1 o2
                      cases o1 with
                      | closBox _ _ _ => cases hok
                      | envBox s1 rc1 m1 =>
                      cases o2 <;> simp [ObjSim] at hcell
                      rename_i s2 rc2 m2
                      rcases hcell with ⟨hs, rfl, rfl⟩
                      by_cases hrc : rc1 > 0
                      · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                        have hsim2 := heapSim_updateRc_both hsim1 hvp
                          (o1 := .envBox s1 (rc1 + 1) m1) (o2 := .envBox s2 (rc1 + 1) m1) ⟨hs, rfl, rfl⟩
                        have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hunm1] at hvp; cases hvp
                        refine ⟨R1, .unitVal, hm2.updateRc a2 (.envBox s2 (rc1 + 1) m1),
                                hext1, rfl, trivial, hsim2,
                                by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                by simp only [updateRc_rcOps]; omega, hunm1, ?_⟩
                        intro s rc hlu
                        rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                        exact ⟨rc', by rw [lookup_updateRc_ne hm1 a1 privAddr _ hnePriv]; exact hlu'⟩
                      · simp only [hrc, ↓reduceIte] at hok; cases hok
                | closPtr a1 =>
                    try dsimp only at *
                    cases vp2 <;> simp [ValSim] at hvp
                    rename_i a2
                    have hcell := hsim1.cellOk a1 a2 hvp
                    cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                    · rw [hlu1] at hok; cases hok
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                      rename_i o1 o2
                      cases o1 with
                      | envBox _ _ _ => cases hok
                      | closBox fn1 e1 rc1 =>
                      cases o2 <;> simp [ObjSim] at hcell
                      rename_i fn2 e2 rc2
                      rcases hcell with ⟨rfl, heR, rfl⟩
                      by_cases hrc : rc1 > 0
                      · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                        have hsim2 := heapSim_updateRc_both hsim1 hvp
                          (o1 := .closBox fn1 e1 (rc1 + 1)) (o2 := .closBox fn1 e2 (rc1 + 1)) ⟨rfl, heR, rfl⟩
                        have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hunm1] at hvp; cases hvp
                        refine ⟨R1, .unitVal, hm2.updateRc a2 (.closBox fn1 e2 (rc1 + 1)),
                                hext1, rfl, trivial, hsim2,
                                by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                by simp only [updateRc_rcOps]; omega, hunm1, ?_⟩
                        intro s rc hlu
                        rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                        exact ⟨rc', by rw [lookup_updateRc_ne hm1 a1 privAddr _ hnePriv]; exact hlu'⟩
                      · simp only [hrc, ↓reduceIte] at hok; cases hok
                | _ => cases hok
      | rcDec ptrExpr =>
          by_cases hIsVar : ∃ y, ptrExpr = .var y
          · rcases hIsVar with ⟨y, rfl⟩
            by_cases hEq : y = envVar
            · subst hEq
              simp only [scalarizeEnv, beq_self_eq_true, ↓reduceIte]
              rw [eval_rcDec] at hok
              rw [eval_litUnit]
              cases f with
              | zero => rw [eval_zero] at hok; cases hok
              | succ f' =>
                  rw [eval_var, hpriv.bound] at hok; try dsimp only at hok
                  rcases hpriv.slotsLive with ⟨slots, rc, hlu, _, _⟩
                  rw [hlu] at hok; try dsimp only at hok
                  by_cases hrc : rc > 0
                  · simp only [hrc, ↓reduceIte, EvalRes.ok.injEq] at hok
                    rcases hok with ⟨rfl, rfl⟩
                    have hsim' := heapSim_updateRc_left_private hsim hpriv.unmapped hpriv.addrLt
                      (.envBox slots (rc - 1) false)
                    refine ⟨R, .unitVal, h2, injExtends_refl R, rfl, trivial, hsim',
                            by simp only [updateRc_nextAddr]; omega,
                            by simp only [updateRc_allocCount]; omega,
                            by simp only [updateRc_allocCount]; omega,
                            Nat.le_refl _,
                            by simp only [updateRc_rcOps]; omega,
                            by simp only [updateRc_rcOps]; omega,
                            Nat.le_refl _, hpriv.unmapped, ?_⟩
                    intro s0 rc0 hlu0
                    rw [hlu] at hlu0; cases hlu0
                    exact ⟨rc - 1, lookup_updateRc_self h1 privAddr _⟩
                  · simp only [hrc, ↓reduceIte] at hok; cases hok
            · have hbeq : (y == envVar) = false := by
                cases hB : (y == envVar)
                · rfl
                · exfalso; exact hEq (eq_of_beq hB)
              simp only [scalarizeEnv, hbeq, Bool.false_eq_true, ↓reduceIte]
              rw [eval_rcDec] at hok ⊢
              cases f with
              | zero => rw [eval_zero] at hok; cases hok
              | succ f' =>
                  rw [eval_var] at hok ⊢
                  have hy := henv y hEq
                  cases hl1 : lookupEnv ρ1 y <;> cases hl2 : lookupEnv ρ2 y
                  · rw [hl1] at hok; cases hok
                  · rw [hl1, hl2] at hy; cases hy
                  · rw [hl1, hl2] at hy; cases hy
                  · rw [hl1] at hok; rw [hl1, hl2] at hy; try dsimp only at hok ⊢
                    rename_i vp1 vp2
                    cases vp1 with
                    | envPtr a1 =>
                        try dsimp only at *
                        cases vp2 <;> simp [ValSim] at hy
                        rename_i a2
                        have hcell := hsim.cellOk a1 a2 hy
                        cases hlu1 : h1.lookup a1 <;> cases hlu2 : h2.lookup a2
                        · rw [hlu1] at hok; cases hok
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                          rename_i o1 o2
                          cases o1 with
                          | closBox _ _ _ => cases hok
                          | envBox s1 rc1 m1 =>
                          cases o2 <;> simp [ObjSim] at hcell
                          rename_i s2 rc2 m2
                          rcases hcell with ⟨hs, rfl, rfl⟩
                          by_cases hrc : rc1 > 0
                          · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                            have hsim2 := heapSim_updateRc_both hsim hy
                              (o1 := .envBox s1 (rc1 - 1) m1) (o2 := .envBox s2 (rc1 - 1) m1) ⟨hs, rfl, rfl⟩
                            have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hpriv.unmapped] at hy; cases hy
                            exact ⟨R, .unitVal, h2.updateRc a2 (.envBox s2 (rc1 - 1) m1),
                                   injExtends_refl R, rfl, trivial, hsim2,
                                   by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                   by simp only [updateRc_rcOps]; omega, hpriv.unmapped,
                                   fun s rc h => ⟨rc, by rw [lookup_updateRc_ne h1 a1 privAddr _ hnePriv]; exact h⟩⟩
                          · simp only [hrc, ↓reduceIte] at hok; cases hok
                    | closPtr a1 =>
                        try dsimp only at *
                        cases vp2 <;> simp [ValSim] at hy
                        rename_i a2
                        have hcell := hsim.cellOk a1 a2 hy
                        cases hlu1 : h1.lookup a1 <;> cases hlu2 : h2.lookup a2
                        · rw [hlu1] at hok; cases hok
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · rw [hlu1, hlu2] at hcell; cases hcell
                        · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                          rename_i o1 o2
                          cases o1 with
                          | envBox _ _ _ => cases hok
                          | closBox fn1 e1 rc1 =>
                          cases o2 <;> simp [ObjSim] at hcell
                          rename_i fn2 e2 rc2
                          rcases hcell with ⟨rfl, heR, rfl⟩
                          by_cases hrc : rc1 > 0
                          · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                            have hsim2 := heapSim_updateRc_both hsim hy
                              (o1 := .closBox fn1 e1 (rc1 - 1)) (o2 := .closBox fn1 e2 (rc1 - 1)) ⟨rfl, heR, rfl⟩
                            have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hpriv.unmapped] at hy; cases hy
                            exact ⟨R, .unitVal, h2.updateRc a2 (.closBox fn1 e2 (rc1 - 1)),
                                   injExtends_refl R, rfl, trivial, hsim2,
                                   by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                   by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                   by simp only [updateRc_rcOps]; omega, hpriv.unmapped,
                                   fun s rc h => ⟨rc, by rw [lookup_updateRc_ne h1 a1 privAddr _ hnePriv]; exact h⟩⟩
                          · simp only [hrc, ↓reduceIte] at hok; cases hok
                    | _ => cases hok
          · have hnv : ∀ y, ptrExpr ≠ .var y := fun y h => hIsVar ⟨y, h⟩
            rw [nonEscapingEnv_rcDec_nonvar envVar capVars.length ptrExpr hnv] at hnoesc
            simp only [noShadowing] at hnoshad
            rw [scalarizeEnv_rcDec_nonvar envVar capVars ptrExpr hnv]
            rw [eval_rcDec] at hok ⊢
            cases hp : eval f ft opSem ρ1 h1 ptrExpr with
            | err => rw [hp] at hok; cases hok
            | outOfFuel => rw [hp] at hok; cases hok
            | ok vp1 hm1 =>
                rw [hp] at hok; try dsimp only at hok
                rcases ih R ρ1 ρ2 h1 h2 ptrExpr vp1 hm1 hsim henv hpriv hnoesc hnoshad hp with
                  ⟨R1, vp2, hm2, hext1, hp2, hvp, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
                rw [hp2]; try dsimp only
                cases vp1 with
                | envPtr a1 =>
                    try dsimp only at *
                    cases vp2 <;> simp [ValSim] at hvp
                    rename_i a2
                    have hcell := hsim1.cellOk a1 a2 hvp
                    cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                    · rw [hlu1] at hok; cases hok
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                      rename_i o1 o2
                      cases o1 with
                      | closBox _ _ _ => cases hok
                      | envBox s1 rc1 m1 =>
                      cases o2 <;> simp [ObjSim] at hcell
                      rename_i s2 rc2 m2
                      rcases hcell with ⟨hs, rfl, rfl⟩
                      by_cases hrc : rc1 > 0
                      · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                        have hsim2 := heapSim_updateRc_both hsim1 hvp
                          (o1 := .envBox s1 (rc1 - 1) m1) (o2 := .envBox s2 (rc1 - 1) m1) ⟨hs, rfl, rfl⟩
                        have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hunm1] at hvp; cases hvp
                        refine ⟨R1, .unitVal, hm2.updateRc a2 (.envBox s2 (rc1 - 1) m1),
                                hext1, rfl, trivial, hsim2,
                                by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                by simp only [updateRc_rcOps]; omega, hunm1, ?_⟩
                        intro s rc hlu
                        rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                        exact ⟨rc', by rw [lookup_updateRc_ne hm1 a1 privAddr _ hnePriv]; exact hlu'⟩
                      · simp only [hrc, ↓reduceIte] at hok; cases hok
                | closPtr a1 =>
                    try dsimp only at *
                    cases vp2 <;> simp [ValSim] at hvp
                    rename_i a2
                    have hcell := hsim1.cellOk a1 a2 hvp
                    cases hlu1 : hm1.lookup a1 <;> cases hlu2 : hm2.lookup a2
                    · rw [hlu1] at hok; cases hok
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · rw [hlu1, hlu2] at hcell; cases hcell
                    · (try dsimp only at hok ⊢); rw [hlu1] at hok; (try rw [hlu2]); rw [hlu1, hlu2] at hcell; (try dsimp only at hok ⊢)
                      rename_i o1 o2
                      cases o1 with
                      | envBox _ _ _ => cases hok
                      | closBox fn1 e1 rc1 =>
                      cases o2 <;> simp [ObjSim] at hcell
                      rename_i fn2 e2 rc2
                      rcases hcell with ⟨rfl, heR, rfl⟩
                      by_cases hrc : rc1 > 0
                      · simp only [hrc, ↓reduceIte] at hok ⊢; cases hok
                        have hsim2 := heapSim_updateRc_both hsim1 hvp
                          (o1 := .closBox fn1 e1 (rc1 - 1)) (o2 := .closBox fn1 e2 (rc1 - 1)) ⟨rfl, heR, rfl⟩
                        have hnePriv : privAddr ≠ a1 := fun hEq2 => by subst hEq2; rw [hunm1] at hvp; cases hvp
                        refine ⟨R1, .unitVal, hm2.updateRc a2 (.closBox fn1 e2 (rc1 - 1)),
                                hext1, rfl, trivial, hsim2,
                                by simp only [updateRc_nextAddr]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_allocCount]; omega, by simp only [updateRc_allocCount]; omega,
                                by simp only [updateRc_rcOps]; omega, by simp only [updateRc_rcOps]; omega,
                                by simp only [updateRc_rcOps]; omega, hunm1, ?_⟩
                        intro s rc hlu
                        rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
                        exact ⟨rc', by rw [lookup_updateRc_ne hm1 a1 privAddr _ hnePriv]; exact hlu'⟩
                      · simp only [hrc, ↓reduceIte] at hok; cases hok
                | _ => cases hok
      | opaqueCall tag argExpr =>
          simp only [nonEscapingEnv] at hnoesc
          simp only [noShadowing] at hnoshad
          simp only [scalarizeEnv]
          rw [eval_opaqueCall] at hok ⊢
          cases ha : eval f ft opSem ρ1 h1 argExpr with
          | err => rw [ha] at hok; cases hok
          | outOfFuel => rw [ha] at hok; cases hok
          | ok va1 hm1 =>
              rw [ha] at hok; try dsimp only at hok
              rcases ih R ρ1 ρ2 h1 h2 argExpr va1 hm1 hsim henv hpriv hnoesc hnoshad ha with
                ⟨R1, va2, hm2, hext1, ha2, hva, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hunm1, hsl1⟩
              rw [ha2]; try dsimp only
              rcases hop tag R1 hm1 hm2 va1 va2 v1 h1' hsim1 hva hok with
                ⟨R2, v2, h2', hext2, hop2, hv, hsim2, hn2, had2, hle2a, hle2b, hrc2, hrl3, hrl4, hpr2⟩
              have hp2 := hpr2 privAddr (by have := hpriv.addrLt; omega) hunm1
              refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, hop2, hv, hsim2,
                      by omega, by omega, by omega, by omega, by omega, by omega, by omega, hp2.2, ?_⟩
              intro s rc hlu
              rcases hsl1 s rc hlu with ⟨rc', hlu'⟩
              exact ⟨rc', by rw [hp2.1]; exact hlu'⟩

/-- Helper lemma: evaluating `capVars.map Expr.var` reads values from `ρ1` without
    modifying the heap, and relates them via `ValSim` to `ρ2`. -/
theorem evalExprList_vars
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem)
    (R : AddrInj) (ρ1 ρ2 : LocalEnv) (h : Heap)
    (capVars : List VarId) (acc : List Val) (vs : List Val) (h' : Heap)
    (henv : EnvSimAll R ρ1 ρ2)
    (hok : evalExprList (eval (fuel + 1) ft opSem) ρ1 h (capVars.map Expr.var) acc = .ok vs h') :
    h' = h ∧
    vs.length = acc.length + capVars.length ∧
    ∀ (i : Nat) (cv : VarId), capVars[i]? = some cv →
      ∃ v1 v2, vs[acc.length + i]? = some v1 ∧ lookupEnv ρ2 cv = some v2 ∧ ValSim R v1 v2 := by
  induction capVars generalizing acc with
  | nil =>
      simp only [List.map, evalExprList, EvalListRes.ok.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp, fun _ _ hcv => by simp at hcv⟩
  | cons cv rest ih =>
      simp only [List.map_cons, evalExprList] at hok
      rw [eval_var] at hok
      have hcv := henv cv
      cases hl1 : lookupEnv ρ1 cv <;> cases hl2 : lookupEnv ρ2 cv
      · rw [hl1] at hok; cases hok
      · rw [hl1, hl2] at hcv; cases hcv
      · rw [hl1, hl2] at hcv; cases hcv
      · rw [hl1] at hok; rw [hl1, hl2] at hcv; try dsimp only at hok
        rename_i v1 v2
        rcases ih (v1 :: acc) hok with ⟨hh, hlen, hmatch⟩
        refine ⟨hh, by simp [List.length_cons] at hlen ⊢; omega, ?_⟩
        intro i cv' hget
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have haux : ∀ (ys : List VarId) (pref : List Val) (ws' : List Val) (hh' : Heap),
                evalExprList (eval (fuel + 1) ft opSem) ρ1 h (ys.map Expr.var) (pref ++ v1 :: acc) = .ok ws' hh' →
                ws'[acc.length]? = some v1 := by
              intro ys
              induction ys with
              | nil =>
                  intro pref ws' hh' hev'
                  simp only [List.map, evalExprList, EvalListRes.ok.injEq] at hev'
                  rcases hev' with ⟨rfl, rfl⟩
                  simp only [List.reverse_append, List.reverse_cons, List.append_assoc]
                  rw [List.getElem?_append_right (by simp)]
                  simp
              | cons u us ihu =>
                  intro pref ws' hh' hev'
                  simp only [List.map_cons, evalExprList] at hev'
                  rw [eval_var] at hev'
                  cases hul : lookupEnv ρ1 u with
                  | none => rw [hul] at hev'; cases hev'
                  | some vu =>
                      rw [hul] at hev'; dsimp only at hev'
                      exact ihu (vu :: pref) ws' hh' hev'
            exact ⟨v1, v2, by simpa using haux rest [] vs h' hok, hl2, hcv⟩
        | succ n =>
            simp only [List.getElem?_cons_succ] at hget
            have hm := hmatch n cv' hget
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 n] using hm

/-- Eliminating a non-escaping immutable `allocEnv (capVars.map Expr.var) false` binding:
    replaces `let envVar = allocEnv (capVars.map .var) false in body` with
    `scalarizeEnv envVar capVars body`, eliminating 1 heap allocation! -/
theorem alloc_env_elim_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem) (hop : OpaqueParametric opSem)
    (R : AddrInj) (ρ1 ρ2 : LocalEnv) (h1 h2 : Heap)
    (envVar : VarId) (capVars : List VarId) (body : Expr)
    (v1 : Val) (h1' : Heap)
    (hsim : HeapSim R h1 h2)
    (henv : EnvSimAll R ρ1 ρ2)
    (hnoesc : nonEscapingEnv envVar capVars.length body = true)
    (hnoshad : noShadowing capVars body = true)
    (hok : eval (fuel + 3) ft opSem ρ1 h1
      (.letBind envVar (.allocEnv (capVars.map Expr.var) false) body) = .ok v1 h1') :
    ∃ R' v2 h2',
      InjExtends R R' ∧
      eval (fuel + 2) ft opSem ρ2 h2 (scalarizeEnv envVar capVars body) = .ok v2 h2' ∧
      ValSim R' v1 v2 ∧
      HeapSim R' h1' h2' ∧
      h1'.allocCount - h1.allocCount = (h2'.allocCount - h2.allocCount) + 1 ∧
      h2'.rcOps - h2.rcOps ≤ h1'.rcOps - h1.rcOps := by
  rw [eval_letBind, eval_allocEnv] at hok
  cases hlist : evalExprList (eval (fuel + 1) ft opSem) ρ1 h1 (capVars.map Expr.var) [] with
  | err => rw [hlist] at hok; cases hok
  | outOfFuel => rw [hlist] at hok; cases hok
  | ok vs hm1 =>
      rw [hlist] at hok; try dsimp only at hok
      rcases evalExprList_vars fuel ft opSem R ρ1 ρ2 h1 capVars [] vs hm1 henv hlist with
        ⟨hh, hlen, hmatch⟩
      subst hm1
      simp only [List.length_nil, Nat.zero_add] at hlen hmatch
      rcases heapSim_alloc_left_private hsim (.envBox vs 1 false) with ⟨hsim1, hunm⟩
      have henvEx : EnvSimExcept R envVar (bindEnv ρ1 envVar (.envPtr h1.nextAddr)) ρ2 := by
        intro x hne
        rw [lookupEnv_bind_ne ρ1 envVar x _ hne]
        exact henv x
      have hpriv : PrivEnvInv R (h1.alloc (.envBox vs 1 false)).2
          (bindEnv ρ1 envVar (.envPtr h1.nextAddr)) ρ2 envVar h1.nextAddr capVars :=
        { bound := lookupEnv_bind_self ρ1 envVar _
          unmapped := hunm
          addrLt := by simp only [alloc_nextAddr]; omega
          slotsLive := ⟨vs, 1, lookup_alloc_self h1 _, hlen, hmatch⟩ }
      rcases scalarize_non_escaping_sound (fuel + 2) ft opSem hop envVar h1.nextAddr capVars
          R (bindEnv ρ1 envVar (.envPtr h1.nextAddr)) ρ2
          (h1.alloc (.envBox vs 1 false)).2 h2 body v1 h1'
          hsim1 henvEx hpriv hnoesc hnoshad hok with
        ⟨R', v2, h2', hext, hev2, hv, hsim', _, had, hle1, _, hrc, _, _, _, _⟩
      exact ⟨R', v2, h2', hext, hev2, hv, hsim',
             by simp only [alloc_allocCount] at had hle1; omega,
             by simp only [alloc_rcOps] at hrc; exact hrc⟩

/-- Eliminating a dead `let closVar = mkClosure fnId (var envVar) in body` binding
    once `closVar` no longer occurs free in `body`: eliminates 1 `closBox` allocation! -/
theorem dead_clos_box_elim_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem) (hop : OpaqueParametric opSem)
    (R : AddrInj) (ρ1 ρ2 : LocalEnv) (h1 h2 : Heap)
    (closVar envVar : VarId) (fnId : FnId) (body : Expr)
    (v1 : Val) (h1' : Heap)
    (hsim : HeapSim R h1 h2)
    (henv : EnvSimAll R ρ1 ρ2)
    (hdead : varFreeIn closVar body = false)
    (hok : eval (fuel + 3) ft opSem ρ1 h1
      (.letBind closVar (.mkClosure fnId (.var envVar)) body) = .ok v1 h1') :
    ∃ R' v2 h2',
      InjExtends R R' ∧
      eval (fuel + 2) ft opSem ρ2 h2 body = .ok v2 h2' ∧
      ValSim R' v1 v2 ∧
      HeapSim R' h1' h2' ∧
      h1'.allocCount - h1.allocCount = (h2'.allocCount - h2.allocCount) + 1 ∧
      h2'.rcOps - h2.rcOps ≤ h1'.rcOps - h1.rcOps := by
  rw [eval_letBind, eval_mkClosure, eval_var] at hok
  cases he : lookupEnv ρ1 envVar with
  | none => rw [he] at hok; cases hok
  | some ve =>
      rw [he] at hok; try dsimp only at hok
      cases ve with
      | envPtr eAddr =>
          try dsimp only at *
          try dsimp only at hok
          have hbodyCoinc :
              eval (fuel + 2) ft opSem (bindEnv ρ1 closVar (.closPtr h1.nextAddr))
                (h1.alloc (.closBox fnId eAddr 1)).2 body =
              eval (fuel + 2) ft opSem ρ1 (h1.alloc (.closBox fnId eAddr 1)).2 body := by
            refine eval_env_coincide (fuel + 2) ft opSem _ _ _ body ?_
            intro x hx
            have hne : x ≠ closVar := fun hEq => by subst hEq; rw [hdead] at hx; cases hx
            exact lookupEnv_bind_ne ρ1 closVar x _ hne
          simp only [alloc_fst] at hok
          rw [hbodyCoinc] at hok
          rcases heapSim_alloc_left_private hsim (.closBox fnId eAddr 1) with ⟨hsim1, _⟩
          rcases eval_sim_all (fuel + 2) ft opSem hop R ρ1 ρ2
              (h1.alloc (.closBox fnId eAddr 1)).2 h2 body v1 h1' hsim1 henv hok with
            ⟨R', v2, h2', hext, hev2, hv, hsim', _, had, hle1, _, hrc, _, _, _⟩
          exact ⟨R', v2, h2', hext, hev2, hv, hsim',
                 by simp only [alloc_allocCount] at had hle1; omega,
                 by simp only [alloc_rcOps] at hrc; exact hrc⟩
      | _ => cases hok

/-! ============================================================================
    Part 6: End-to-End 3-Stage Pipeline Soundness
            (Devirtualize → Inline → Dead-ClosBox & EnvBox-SROA Elimination)
    ============================================================================ -/

/-- Original unoptimized closure creation + indirect invocation program:
    ```
    let envVar  = allocEnv (capVars.map .var) false in
    let closVar = mkClosure fnId (.var envVar) in
    callIndirect (.var closVar) arg
    ``` -/
def origClosureCall (envVar closVar : VarId) (capVars : List VarId)
    (fnId : FnId) (arg : Expr) : Expr :=
  .letBind envVar (.allocEnv (capVars.map Expr.var) false)
    (.letBind closVar (.mkClosure fnId (.var envVar))
      (.callIndirect (.var closVar) arg))

/-- Fully optimized scalarized program after the 3-stage pipeline:
    1. Devirtualize `callIndirect (.var closVar) arg` → `callDirect fnId (.var envVar) arg`
    2. Inline `fnId` → `let fn.argParam = arg in fn.body[fn.envParam ↦ envVar]`
    3. Eliminate dead `closVar` (`mkClosure` box) and scalarize non-escaping `envVar` (`allocEnv` box)! -/
def optScalarizedCall (capVars : List VarId) (fn : FnDef) (arg : Expr) : Expr :=
  .letBind fn.argParam arg (scalarizeEnv fn.envParam capVars fn.body)

/-- End-to-End 3-Stage Pipeline Soundness Theorem:
    Starting from `origClosureCall` in well-formed heaps `HeapSim R h1 h2`,
    under the compiler's decidable side conditions, the fully devirtualized, inlined,
    and scalarized expression:
    1. Evaluates to a `ValSim`-equivalent result (and **identically equal** `Val` for any scalar!),
    2. Preserves `HeapSim` on all surviving heap objects,
    3. Eliminates **both** heap boxes (`allocCount` reduced by exactly `2`), and
    4. Never increases Perceus RC traffic (`h2'.rcOps - h2.rcOps ≤ h1'.rcOps - h1.rcOps`). -/
theorem closure_devirt_inline_env_elim_end_to_end_sound
    (fuel : Nat) (ft : FnTable) (opSem : OpaqueSem) (hop : OpaqueParametric opSem)
    (R : AddrInj) (ρ1 ρ2 : LocalEnv) (h1 h2 : Heap)
    (envVar closVar : VarId) (capVars : List VarId) (fnId : FnId) (fn : FnDef) (arg : Expr)
    (v1 : Val) (h1' : Heap)
    (hsim : HeapSim R h1 h2)
    (henv : EnvSimAll R ρ1 ρ2)
    (hft : ft fnId = some fn)
    (helig : InlineEligible fn)
    (hfreshArgEnv : varFreeIn envVar arg = false)
    (hfreshArgClos : varFreeIn closVar arg = false)
    (hnoescBody : nonEscapingEnv fn.envParam capVars.length fn.body = true)
    (hnoshadBody : noShadowing capVars fn.body = true)
    (hnoshadArgParam : capVars.contains fn.argParam = false)
    (hok : eval (fuel + 4) ft opSem ρ1 h1
      (origClosureCall envVar closVar capVars fnId arg) = .ok v1 h1') :
    ∃ R' v2 h2',
      InjExtends R R' ∧
      eval (fuel + 2) ft opSem ρ2 h2 (optScalarizedCall capVars fn arg) = .ok v2 h2' ∧
      ValSim R' v1 v2 ∧
      (v1.isScalar = true → v1 = v2) ∧
      HeapSim R' h1' h2' ∧
      h1'.allocCount - h1.allocCount = (h2'.allocCount - h2.allocCount) + 2 ∧
      h2'.rcOps - h2.rcOps ≤ h1'.rcOps - h1.rcOps := by
  rcases helig with ⟨_, _, hneParams, hclosed⟩
  unfold origClosureCall at hok
  rw [eval_letBind, eval_allocEnv] at hok
  cases hlist : evalExprList (eval (fuel + 2) ft opSem) ρ1 h1 (capVars.map Expr.var) [] with
  | err => rw [hlist] at hok; cases hok
  | outOfFuel => rw [hlist] at hok; cases hok
  | ok vs hm1 =>
      rw [hlist] at hok; try dsimp only at hok
      rcases evalExprList_vars (fuel + 1) ft opSem R ρ1 ρ2 h1 capVars [] vs hm1 henv hlist with
        ⟨hh, hlen, hmatch⟩
      subst hm1
      simp only [List.length_nil, Nat.zero_add] at hlen hmatch
      -- Private envBox allocation at `eAddr = h1.nextAddr`
      rcases heapSim_alloc_left_private hsim (.envBox vs 1 false) with ⟨hsimEnv, hunmEnv⟩
      -- Private closBox allocation at `cAddr = hEnv.nextAddr`
      rw [eval_letBind, eval_mkClosure, eval_var, lookupEnv_bind_self] at hok
      try dsimp only at hok
      rcases heapSim_alloc_left_private hsimEnv (.closBox fnId h1.nextAddr 1) with ⟨hsimClos, _⟩
      -- Indirect call through private closBox
      rw [eval_callIndirect, eval_var, lookupEnv_bind_self] at hok
      try dsimp only at hok
      rw [lookup_alloc_self] at hok
      simp only [Nat.zero_lt_one, ↓reduceIte, alloc_fst] at hok
      -- Evaluate `arg` in `ρClos, hClos`, then show coincidence with `ρ1`
      let hEnv := (h1.alloc (.envBox vs 1 false)).2
      let hClos := (hEnv.alloc (.closBox fnId h1.nextAddr 1)).2
      let ρClos := bindEnv (bindEnv ρ1 envVar (.envPtr h1.nextAddr)) closVar (.closPtr hEnv.nextAddr)
      cases harg : eval (fuel + 1) ft opSem ρClos hClos arg with
      | err => rw [harg] at hok; cases hok
      | outOfFuel => rw [harg] at hok; cases hok
      | ok va1 hAfterArg1 =>
          rw [harg] at hok; try dsimp only at hok
          rw [hft] at hok; try dsimp only at hok
          have hargCoinc : eval (fuel + 1) ft opSem ρ1 hClos arg = .ok va1 hAfterArg1 := by
            rw [← harg]
            refine eval_env_coincide (fuel + 1) ft opSem _ _ hClos arg ?_
            intro x hx
            have hneC : x ≠ closVar := fun hEq => by subst hEq; rw [hfreshArgClos] at hx; cases hx
            have hneE : x ≠ envVar := fun hEq => by subst hEq; rw [hfreshArgEnv] at hx; cases hx
            rw [lookupEnv_bind_ne _ closVar x _ hneC, lookupEnv_bind_ne _ envVar x _ hneE]
          rcases eval_sim_all (fuel + 1) ft opSem hop R ρ1 ρ2 hClos h2 arg va1 hAfterArg1
              hsimClos henv hargCoinc with
            ⟨R1, va2, hAfterArg2, hext1, harg2, hva, hsim1, hn1, had1, hle1a, hle1b, hrc1, hrl1, hrl2, hpr1⟩
          have hpEnv := hpr1 h1.nextAddr (by dsimp [hClos, hEnv, Heap.alloc]; omega) hunmEnv
          have hluEnvClos : hClos.lookup h1.nextAddr = some (.envBox vs 1 false) := by
            have hneCEAddr : h1.nextAddr ≠ hEnv.nextAddr := by dsimp [hEnv, Heap.alloc]; omega
            rw [lookup_alloc_ne hEnv _ h1.nextAddr hneCEAddr]
            have h1s := lookup_alloc_self h1 (.envBox vs 1 false); simp only [alloc_fst] at h1s; exact h1s
          have hluEnvAfter : hAfterArg1.lookup h1.nextAddr = some (.envBox vs 1 false) := by
            rw [hpEnv.1, hluEnvClos]
          -- Now scalarize `fn.body` with `fn.envParam` bound to `h1.nextAddr`
          let ρBody1 := bindEnv (bindEnv [] fn.envParam (.envPtr h1.nextAddr)) fn.argParam va1
          let ρBody2 := bindEnv ρ2 fn.argParam va2
          -- Coincidence: `ρBody1` and `bindEnv (bindEnv ρ1 fn.envParam (.envPtr h1.nextAddr)) fn.argParam va1`
          -- agree on all free vars of `fn.body` (since `fn.body` is closed under `{fn.envParam, fn.argParam}`)!
          have hbodyCoinc :
              eval (fuel + 1) ft opSem ρBody1 hAfterArg1 fn.body =
              eval (fuel + 1) ft opSem
                (bindEnv (bindEnv ρ1 fn.envParam (.envPtr h1.nextAddr)) fn.argParam va1)
                hAfterArg1 fn.body := by
            refine eval_env_coincide (fuel + 1) ft opSem _ _ hAfterArg1 fn.body ?_
            intro x hx
            rcases hclosed x hx with rfl | rfl
            · rw [lookupEnv_bind_ne _ fn.argParam fn.envParam va1 hneParams,
                  lookupEnv_bind_ne _ fn.argParam fn.envParam va1 hneParams,
                  lookupEnv_bind_self, lookupEnv_bind_self]
            · rw [lookupEnv_bind_self, lookupEnv_bind_self]
          rw [hbodyCoinc] at hok
          have henvEx : EnvSimExcept R1 fn.envParam
              (bindEnv (bindEnv ρ1 fn.envParam (.envPtr h1.nextAddr)) fn.argParam va1)
              ρBody2 := by
            intro x hne
            by_cases hEq : x = fn.argParam
            · subst hEq; simp [ρBody2, lookupEnv_bind_self, hva]
            · rw [lookupEnv_bind_ne _ fn.argParam x va1 hEq,
                  lookupEnv_bind_ne _ fn.envParam x _ hne,
                  lookupEnv_bind_ne ρ2 fn.argParam x va2 hEq]
              exact envSimAll_mono hext1 henv x
          have hprivBase : PrivEnvInv R1 hAfterArg1
              (bindEnv ρ1 fn.envParam (.envPtr h1.nextAddr)) ρ2
              fn.envParam h1.nextAddr capVars :=
            { bound := lookupEnv_bind_self ρ1 fn.envParam _
              unmapped := hpEnv.2
              addrLt := by dsimp [hClos, hEnv, Heap.alloc] at hn1; omega
              slotsLive := ⟨vs, 1, hluEnvAfter, hlen, fun i cv hcv =>
                let ⟨w1, w2, a, b, c⟩ := hmatch i cv hcv
                ⟨w1, w2, a, b, valSim_mono hext1 c⟩⟩ }
          have hprivBody := privEnvInv_bind_ne hprivBase (Ne.symm hneParams) hnoshadArgParam va1 va2
          rcases scalarize_non_escaping_sound (fuel + 1) ft opSem hop
              fn.envParam h1.nextAddr capVars
              R1 (bindEnv (bindEnv ρ1 fn.envParam (.envPtr h1.nextAddr)) fn.argParam va1)
              ρBody2 hAfterArg1 hAfterArg2 fn.body v1 h1'
              hsim1 henvEx hprivBody hnoescBody hnoshadBody hok with
            ⟨R2, v2, h2', hext2, hbody2, hv, hsim2, _, had2, hle2a, hle2b, hrc2, hrl3, hrl4, _, _⟩
          refine ⟨R2, v2, h2', injExtends_trans hext1 hext2, ?_, hv,
                  fun hsc => valSim_scalar_eq hv hsc, hsim2, ?_, ?_⟩
          · unfold optScalarizedCall
            rw [eval_letBind, harg2]; exact hbody2
          · dsimp [hClos, hEnv, Heap.alloc] at had1 hle1a
            omega
          · dsimp [hClos, hEnv, Heap.alloc] at hrc1 hrl1
            omega

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples
            (8 Theorems Proving Strict Necessity of Every Side Condition)
    ============================================================================ -/

/-- Counterexample 1 (Polymorphic Branch Merge):
    Devirtualizing a closure merged across an `ite` with two distinct `FnId`s
    (`fnId = 0` returning `x + 1` vs `fnId = 1` returning `x + 100`) to `fnId = 0`
    is UNSOUND when the false branch is taken (`11 ≠ 110`). -/
theorem neg_devirt_polymorphic_branch_unsound :
    let fn0 : FnDef := { envParam := 0, argParam := 1, body := .binOp .add (.var 1) (.litInt 1),
                         isCryptosafe := false, isRecursive := false }
    let fn1 : FnDef := { envParam := 0, argParam := 1, body := .binOp .add (.var 1) (.litInt 100),
                         isCryptosafe := false, isRecursive := false }
    let ft : FnTable := fun fid => if fid == 0 then some fn0 else if fid == 1 then some fn1 else none
    let orig : Expr :=
      .letBind 2 (.allocEnv [] false)
        (.letBind 3 (.ite (.litBool false) (.mkClosure 0 (.var 2)) (.mkClosure 1 (.var 2)))
          (.callIndirect (.var 3) (.litInt 10)))
    let bogusDevirt : Expr :=
      .letBind 2 (.allocEnv [] false)
        (.letBind 3 (.ite (.litBool false) (.mkClosure 0 (.var 2)) (.mkClosure 1 (.var 2)))
          (.callDirect 0 (.var 2) (.litInt 10)))
    provJoin (.known 0 2) (.known 1 2) = .unknown ∧
    eval 10 ft pureOpaqueSem [] Heap.empty orig ≠
    eval 10 ft pureOpaqueSem [] Heap.empty bogusDevirt := by
  constructor
  · rfl
  · decide

/-- Counterexample 2 (Clobbered / Rebound Closure Target):
    Devirtualizing `callIndirect (.var 3) 10` to `fn0` after an intervening
    rebinding of closure variable `3` to `fn1` produces the wrong result (`110 ≠ 11`). -/
theorem neg_devirt_clobbered_target_unsound :
    let fn0 : FnDef := { envParam := 0, argParam := 1, body := .binOp .add (.var 1) (.litInt 1),
                         isCryptosafe := false, isRecursive := false }
    let fn1 : FnDef := { envParam := 0, argParam := 1, body := .binOp .add (.var 1) (.litInt 100),
                         isCryptosafe := false, isRecursive := false }
    let ft : FnTable := fun fid => if fid == 0 then some fn0 else if fid == 1 then some fn1 else none
    let orig : Expr :=
      .letBind 2 (.allocEnv [] false)
        (.letBind 3 (.mkClosure 0 (.var 2))
          (.letBind 3 (.mkClosure 1 (.var 2))
            (.callIndirect (.var 3) (.litInt 10))))
    let bogusDevirt : Expr :=
      .letBind 2 (.allocEnv [] false)
        (.letBind 3 (.mkClosure 0 (.var 2))
          (.letBind 3 (.mkClosure 1 (.var 2))
            (.callDirect 0 (.var 2) (.litInt 10))))
    eval 10 ft pureOpaqueSem [] Heap.empty orig ≠
    eval 10 ft pureOpaqueSem [] Heap.empty bogusDevirt := by
  decide

/-- Counterexample 3 (Inlining Variable Capture Without Alpha-Hygiene):
    If `argExpr` references `fn.envParam` (`varFreeIn fn.envParam argExpr = true`),
    naively inlining `callDirect` as `let fn.envParam = envExpr in let fn.argParam = argExpr in fn.body`
    captures `fn.envParam` inside `argExpr`, turning a valid integer evaluation (`ok 42`)
    into a runtime type error (`err`)! -/
theorem neg_inline_variable_capture_unsound :
    let fn : FnDef := { envParam := 0, argParam := 1, body := .binOp .add (.var 1) (.litInt 1),
                        isCryptosafe := false, isRecursive := false }
    let ft : FnTable := fun fid => if fid == 0 then some fn else none
    let ρ : LocalEnv := [(0, .intVal 41), (2, .envPtr 0)]
    let h0 : Heap := (Heap.empty.alloc (.envBox [] 1 false)).2
    let orig : Expr := .callDirect 0 (.var 2) (.var 0)
    let bogusInline : Expr := .letBind 0 (.var 2) (.letBind 1 (.var 0) fn.body)
    varFreeIn fn.envParam (.var 0) = true ∧
    eval 10 ft pureOpaqueSem ρ h0 orig = .ok (.intVal 42) h0 ∧
    eval 10 ft pureOpaqueSem ρ h0 bogusInline = .err := by
  refine ⟨by simp [varFreeIn], rfl, rfl⟩

/-- Counterexample 4 (`@cryptosafe` Guard Necessity):
    Both `devirtCallSite true` and `inlineDirectCall` on a `@cryptosafe` callee
    must fail-close and leave the IR untouched (never devirtualizing or inlining
    constant-time cryptographic routines). -/
theorem neg_cryptosafe_guard_blocks_devirt_and_inline :
    let secretFn : FnDef := { envParam := 0, argParam := 1, body := .var 1,
                              isCryptosafe := true, isRecursive := false }
    let ft : FnTable := fun fid => if fid == 0 then some secretFn else none
    let penv : ProvEnv := setProv emptyProv 3 (.known 0 2)
    devirtCallSite true penv (.callIndirect (.var 3) (.litInt 7)) =
      .callIndirect (.var 3) (.litInt 7) ∧
    inlineDirectCall ft (.callDirect 0 (.var 2) (.litInt 7)) =
      .callDirect 0 (.var 2) (.litInt 7) := by
  constructor <;> rfl

/-- Counterexample 5 (Escaping Environment Box Returned to Caller):
    If `envVar` escapes as the return value of `body`, `nonEscapingEnv` rejects it;
    eliminating `allocEnv` would leave `envVar` unbound and turn a valid pointer return
    into a runtime error (`err`). -/
theorem neg_env_elim_escaping_return_unsound :
    let body : Expr := .var 0
    let orig : Expr := .letBind 0 (.allocEnv [.litInt 9] false) body
    let bogusElim : Expr := scalarizeEnv 0 [10] body
    nonEscapingEnv 0 1 body = false ∧
    (∃ a h', eval 10 (fun _ => none) pureOpaqueSem [(10, .intVal 9)] Heap.empty orig = .ok (.envPtr a) h') ∧
    eval 10 (fun _ => none) pureOpaqueSem [(10, .intVal 9)] Heap.empty bogusElim = .err := by
  refine ⟨by simp [nonEscapingEnv], ⟨0, (Heap.empty.alloc (.envBox [.intVal 9] 1 false)).2, rfl⟩, by simp [scalarizeEnv]; rfl⟩

/-- Counterexample 6 (Mutated Environment Box Slot):
    If `envVar` is allocated as mutable and mutated via `storeEnvSlot` before `loadEnvSlot`,
    `nonEscapingEnv` rejects it; scalarizing `loadEnvSlot` reads the stale initial capture (`10`)
    instead of the updated slot value (`99`). -/
theorem neg_env_elim_mutated_slot_unsound :
    let body : Expr := .seq (.storeEnvSlot (.var 0) 0 (.litInt 99)) (.loadEnvSlot (.var 0) 0)
    let orig : Expr := .letBind 0 (.allocEnv [.var 10] true) body
    let bogusElim : Expr := scalarizeEnv 0 [10] body
    let ρ : LocalEnv := [(10, .intVal 10)]
    nonEscapingEnv 0 1 body = false ∧
    (∃ h1, eval 10 (fun _ => none) pureOpaqueSem ρ Heap.empty orig = .ok (.intVal 99) h1) ∧
    eval 10 (fun _ => none) pureOpaqueSem ρ Heap.empty bogusElim = .err := by
  refine ⟨by simp [nonEscapingEnv], ?_, by simp [scalarizeEnv]; rfl⟩
  exact ⟨((Heap.empty.alloc (.envBox [.intVal 10] 1 true)).2.update 0 (.envBox [.intVal 99] 1 true)), rfl⟩

/-- Counterexample 7 (Opaque Call Observing Escaped Environment Box):
    If `envVar` is passed to an `opaqueCall` whose runtime inspects the environment box,
    `nonEscapingEnv` rejects it; eliminating the box causes the opaque call to fail. -/
theorem neg_env_elim_opaque_call_escape_unsound :
    let inspectEnvSem : OpaqueSem := fun _ v h =>
      match v with
      | .envPtr a =>
          match h.lookup a with
          | some (.envBox (.intVal n :: _) _ _) => .ok (.intVal (n * 2)) h
          | _ => .err
      | _ => .err
    let body : Expr := .opaqueCall 0 (.var 0)
    let orig : Expr := .letBind 0 (.allocEnv [.var 10] false) body
    let bogusElim : Expr := scalarizeEnv 0 [10] body
    let ρ : LocalEnv := [(10, .intVal 21)]
    nonEscapingEnv 0 1 body = false ∧
    (∃ h1, eval 10 (fun _ => none) inspectEnvSem ρ Heap.empty orig = .ok (.intVal 42) h1) ∧
    eval 10 (fun _ => none) inspectEnvSem ρ Heap.empty bogusElim = .err := by
  refine ⟨by simp [nonEscapingEnv], ⟨(Heap.empty.alloc (.envBox [.intVal 21] 1 false)).2, rfl⟩, by simp [scalarizeEnv]; rfl⟩

/-- Counterexample 8 (Capture Variable Shadowing Without Renaming):
    If `body` shadows a scalar capture variable (`let cap0 = 999 in loadEnvSlot envVar 0`),
    `noShadowing` rejects scalarization; ignoring `noShadowing` reads the shadowed local (`999`)
    instead of the original captured value (`5`). -/
theorem neg_env_elim_shadowed_capture_unsound :
    let body : Expr := .letBind 10 (.litInt 999) (.loadEnvSlot (.var 0) 0)
    let orig : Expr := .letBind 0 (.allocEnv [.var 10] false) body
    let bogusElim : Expr := scalarizeEnv 0 [10] body
    let ρ : LocalEnv := [(10, .intVal 5)]
    noShadowing [10] body = false ∧
    (∃ h1, eval 10 (fun _ => none) pureOpaqueSem ρ Heap.empty orig = .ok (.intVal 5) h1) ∧
    eval 10 (fun _ => none) pureOpaqueSem ρ Heap.empty bogusElim = .ok (.intVal 999) Heap.empty := by
  refine ⟨by simp [noShadowing], ⟨(Heap.empty.alloc (.envBox [.intVal 5] 1 false)).2, rfl⟩, by simp [scalarizeEnv]; rfl⟩

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`rfl`) &
            Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Witness 1 (End-to-End 2-Capture Affine Closure `fun x => a * x + b`):
    Original closure program allocates 2 heap boxes (`envBox` + `closBox`) and
    evaluates to `3 * 7 + 5 = 26`; fully devirtualized, inlined, and scalarized
    program evaluates to `26` with **0 heap allocations** and **0 RC ops**. -/
theorem witness_1_affine_closure_zero_alloc :
    let affineFn : FnDef :=
      { envParam := 0
        argParam := 1
        body := .binOp .add
                  (.binOp .mul (.loadEnvSlot (.var 0) 0) (.var 1))
                  (.loadEnvSlot (.var 0) 1)
        isCryptosafe := false
        isRecursive := false }
    let ft : FnTable := fun fid => if fid == 0 then some affineFn else none
    let ρ : LocalEnv := [(10, .intVal 3), (11, .intVal 5)]
    let orig := origClosureCall 2 3 [10, 11] 0 (.litInt 7)
    let opt  := optScalarizedCall [10, 11] affineFn (.litInt 7)
    match eval 12 ft pureOpaqueSem ρ Heap.empty orig,
          eval 12 ft pureOpaqueSem ρ Heap.empty opt with
    | .ok v1 h1, .ok v2 h2 =>
        v1 = .intVal 26 ∧ v2 = .intVal 26 ∧
        h1.allocCount = 2 ∧ h2.allocCount = 0 ∧
        h1.rcOps = 0 ∧ h2.rcOps = 0
    | _, _ => False := by
  simp only [origClosureCall, optScalarizedCall, scalarizeEnv]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 2 (Perceus RC Traffic Cancellation on Non-Escaping Environment Box):
    A closure body that performs `rcInc env; let r = loadEnvSlot env 0 + arg; rcDec env; r`
    incurs 2 heap allocations and 2 Perceus RC ops in the unoptimized program,
    and **0 heap allocations** and **0 Perceus RC ops** after devirt + inline + env-elim! -/
theorem witness_2_perceus_rc_cancellation_zero_ops :
    let rcFn : FnDef :=
      { envParam := 0
        argParam := 1
        body := .seq (.rcInc (.var 0))
                  (.letBind 4 (.binOp .add (.loadEnvSlot (.var 0) 0) (.var 1))
                    (.seq (.rcDec (.var 0)) (.var 4)))
        isCryptosafe := false
        isRecursive := false }
    let ft : FnTable := fun fid => if fid == 0 then some rcFn else none
    let ρ : LocalEnv := [(10, .intVal 100)]
    let orig := origClosureCall 2 3 [10] 0 (.litInt 23)
    let opt  := optScalarizedCall [10] rcFn (.litInt 23)
    match eval 14 ft pureOpaqueSem ρ Heap.empty orig,
          eval 14 ft pureOpaqueSem ρ Heap.empty opt with
    | .ok v1 h1, .ok v2 h2 =>
        v1 = .intVal 123 ∧ v2 = .intVal 123 ∧
        h1.allocCount = 2 ∧ h2.allocCount = 0 ∧
        h1.rcOps = 2 ∧ h2.rcOps = 0
    | _, _ => False := by
  simp only [origClosureCall, optScalarizedCall, scalarizeEnv]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 3 (Uniform `ite` Merge Devirtualization + Inlining + Scalarization):
    Both branches of a conditional produce the same closure target `(fnId = 0, envVar = 2)`.
    `provJoin` succeeds with `.known 0 2`, and the optimized scalarized expression matches
    on both `true` and `false` branch conditions with 0 allocations! -/
theorem witness_3_uniform_ite_devirt_scalarize :
    let addFn : FnDef :=
      { envParam := 0
        argParam := 1
        body := .binOp .add (.loadEnvSlot (.var 0) 0) (.var 1)
        isCryptosafe := false
        isRecursive := false }
    let ft : FnTable := fun fid => if fid == 0 then some addFn else none
    let ρ : LocalEnv := [(10, .intVal 40)]
    let mkOrig (b : Bool) : Expr :=
      .letBind 2 (.allocEnv [.var 10] false)
        (.letBind 3 (.ite (.litBool b) (.mkClosure 0 (.var 2)) (.mkClosure 0 (.var 2)))
          (.callIndirect (.var 3) (.litInt 2)))
    let opt := optScalarizedCall [10] addFn (.litInt 2)
    provJoin (.known 0 2) (.known 0 2) = .known 0 2 ∧
    (match eval 12 ft pureOpaqueSem ρ Heap.empty (mkOrig true),
           eval 12 ft pureOpaqueSem ρ Heap.empty (mkOrig false),
           eval 12 ft pureOpaqueSem ρ Heap.empty opt with
     | .ok vT hT, .ok vF hF, .ok vO hO =>
         vT = .intVal 42 ∧ vF = .intVal 42 ∧ vO = .intVal 42 ∧
         hT.allocCount = 2 ∧ hF.allocCount = 2 ∧ hO.allocCount = 0
     | _, _, _ => False) := by
  simp only [optScalarizedCall, scalarizeEnv]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.ClosureDevirtEnvElimSound

/-! ### Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.ClosureDevirtEnvElimSound.devirt_callIndirect_exact_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.devirt_callIndirect_exact_sound

/--
info: 'ZedVerify.ClosureDevirtEnvElimSound.devirt_uniform_ite_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.devirt_uniform_ite_sound

/--
info: 'ZedVerify.ClosureDevirtEnvElimSound.inline_direct_call_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.inline_direct_call_sound

/--
info: 'ZedVerify.ClosureDevirtEnvElimSound.devirt_then_inline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.devirt_then_inline_sound

/--
info: 'ZedVerify.ClosureDevirtEnvElimSound.scalarize_non_escaping_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.scalarize_non_escaping_sound

/-- info: 'ZedVerify.ClosureDevirtEnvElimSound.alloc_env_elim_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.alloc_env_elim_sound

/--
info: 'ZedVerify.ClosureDevirtEnvElimSound.dead_clos_box_elim_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.dead_clos_box_elim_sound

/--
info: 'ZedVerify.ClosureDevirtEnvElimSound.closure_devirt_inline_env_elim_end_to_end_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDevirtEnvElimSound.closure_devirt_inline_env_elim_end_to_end_sound
