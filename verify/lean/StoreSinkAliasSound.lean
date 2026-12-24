/-
  Zero-Trust Lean 4 Proofs: Loop-Invariant Array/Field Store Sinking & Scalar Accumulator Promotion
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StoreSinkAliasSound.lean

  Standalone, pure-`Init` (zero Mathlib imports), zero-trust machine-checked formalization
  modeling loop-invariant array-element and struct-field store sinking with scalar accumulator
  register promotion (cf. `zed/selfhost/stage1_driver/ir_opt_store_sink.zed`):

    Part 1 — Structured Heap, Array/Field Addressing & Static Alias Analysis Soundness
      - `updateHeap_same`, `updateHeap_other`, `updateHeap_overwrite`, `updateHeap_self`
      - `updateReg_same`, `updateReg_other`, `updateReg_overwrite`
      - `aliasCheck_sound_noAlias`   (static `.noAlias` implies runtime disjointness)
      - `aliasCheck_sound_mustAlias` (static `.mustAlias` implies runtime address equality)

    Part 2 — Loop Body IR & Operational Semantics
      - Pure scalar expressions (`Expr`), memory accesses (`AccessExpr`: struct fields,
        indexed array elements, constant locations), statements (`Stmt`), basic-block
        bodies (`Body`), counted loops (`evalCountedLoop`), and fuel-bounded conditional
        loops (`evalLoop`).

    Part 3 — Store-Sinking & Scalar Accumulator Promotion Pass + Side Conditions
      - `LoopInvariantAccess`: target address does not depend on registers written by the loop.
      - `FreshAccReg`: promoted scalar accumulator register is disjoint from loop/cond/target regs.
      - `NoAliasingInterveningMem`: every load or store in the loop body is either an exact
        `.mustAlias` access to the promoted target (rewritten to `accReg`) or statically
        `.noAlias` with the promoted target.
      - Transformation: preheader load hoist (`hoistLoad`), body rewrite (`promoteBody`),
        and exit store sink (`sinkStore`).

    Part 4 — Simulation Invariant & End-to-End Soundness Theorems
      - `preheader_establishes_sim`
      - `promoteStmt_preserves_sim`
      - `promoteBody_preserves_sim`
      - `promoteLoop_preserves_sim`
      - `exit_sink_closes_sim`
      - `store_sink_accumulator_promotion_sound` (arbitrary conditional loops)
      - `store_sink_counted_loop_sound`          (arbitrary counted loops, including 0-trip)
      - `store_sink_struct_field_sound`          (distinct struct fields on same `ObjId`)
      - `store_sink_array_elem_sound`            (loop-invariant `arr[k]` vs distinct array/index)

    Part 5 — Fail-Closed Negative-Control Counterexample Witnesses (`¬ ...`)
      - `neg_aliasing_load_unsound`        (intervening aliasing load reads stale heap value)
      - `neg_aliasing_store_unsound`       (intervening aliasing store clobbered by sunk store)
      - `neg_non_invariant_target_unsound` (loop-variant array index breaks hoisting/sinking)
      - `neg_non_fresh_acc_reg_unsound`    (colliding accumulator register corrupts live state)
      - `neg_zero_trip_rodata_trap`        (unconditional exit sink traps on 0-trip read-only slot)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StoreSinkAliasSound.lean
-/

namespace ZedVerify.StoreSinkAliasSound

/-! ============================================================================
    Part 1: Structured Heap, Array/Field Addressing & Static Alias Analysis
    ============================================================================ -/

/-- Allocation/object identifier distinguishing independent arrays, structs, or stack slots. -/
abbrev ObjId := Nat

/-- Signed offset representing either a struct field byte offset or a scaled array element offset. -/
abbrev FieldOff := Int

/-- Virtual scalar register identifier. -/
abbrev Reg := Nat

/-- Scalar machine value (models 64-bit integer or bit-cast scalar slot value). -/
abbrev Val := Int

/-- Exact memory location: `(obj, off)` identifying either `struct.field` or `arr[idx]`. -/
structure Loc where
  obj : ObjId
  off : FieldOff
  deriving DecidableEq, Repr

/-- Register file mapping virtual registers to scalar values. -/
abbrev RegFile := Reg → Val

/-- Structured heap mapping each `(obj, off)` memory location to a scalar value. -/
abbrev Heap := Loc → Val

/-- Machine execution state: register file plus structured heap. -/
structure State where
  regs : RegFile
  heap : Heap

/-- Functional update on a register file. -/
def updateReg (rf : RegFile) (r : Reg) (v : Val) : RegFile :=
  fun r' => if r' = r then v else rf r'

/-- Functional update on a structured heap. -/
def updateHeap (h : Heap) (l : Loc) (v : Val) : Heap :=
  fun l' => if l' = l then v else h l'

theorem updateReg_same (rf : RegFile) (r : Reg) (v : Val) :
    updateReg rf r v r = v := by
  simp [updateReg]

theorem updateReg_other (rf : RegFile) (r r' : Reg) (v : Val) (hne : r' ≠ r) :
    updateReg rf r v r' = rf r' := by
  simp [updateReg, hne]

theorem updateReg_overwrite (rf : RegFile) (r : Reg) (v1 v2 : Val) :
    updateReg (updateReg rf r v1) r v2 = updateReg rf r v2 := by
  funext r'
  by_cases h : r' = r <;> simp [updateReg, h]

theorem updateHeap_same (h : Heap) (l : Loc) (v : Val) :
    updateHeap h l v l = v := by
  simp [updateHeap]

theorem updateHeap_other (h : Heap) (l l' : Loc) (v : Val) (hne : l' ≠ l) :
    updateHeap h l v l' = h l' := by
  simp [updateHeap, hne]

theorem updateHeap_overwrite (h : Heap) (l : Loc) (v1 v2 : Val) :
    updateHeap (updateHeap h l v1) l v2 = updateHeap h l v2 := by
  funext l'
  by_cases heq : l' = l <;> simp [updateHeap, heq]

theorem updateHeap_self (h : Heap) (l : Loc) :
    updateHeap h l (h l) = h := by
  funext l'
  by_cases heq : l' = l <;> simp [updateHeap, heq]

/-- Memory access expression:
    - `.field obj off` models a struct/record field access `obj.field` at fixed offset `off`,
      or a constant-index array element `arr[k]` at offset `k * stride`.
    - `.arrElem obj baseOff idxReg stride` models a dynamically indexed array element
      `arr[baseOff + regs(idxReg) * stride]`. -/
inductive AccessExpr where
  | field   (obj : ObjId) (off : FieldOff)
  | arrElem (obj : ObjId) (baseOff : FieldOff) (idxReg : Reg) (stride : Int)
  deriving DecidableEq, Repr

/-- Evaluate a memory access expression under register file `rf` to a concrete `Loc`. -/
def evalAccess (rf : RegFile) : AccessExpr → Loc
  | .field obj off                 => ⟨obj, off⟩
  | .arrElem obj baseOff idxReg st => ⟨obj, baseOff + rf idxReg * st⟩

/-- Registers read by a memory access expression. -/
def accessUsesReg (r : Reg) : AccessExpr → Prop
  | .field _ _           => False
  | .arrElem _ _ idxReg _ => r = idxReg

/-- Static alias analysis result between two memory access expressions. -/
inductive AliasResult where
  | noAlias
  | mayAlias
  | mustAlias
  deriving DecidableEq, Repr

/-- Fail-closed static alias analyzer for struct fields and array elements:
    - Distinct `ObjId`s are always `.noAlias`.
    - Same `ObjId`, both fixed `.field` accesses: `.mustAlias` iff offsets match, else `.noAlias`.
    - Same `ObjId`, both `.arrElem` with identical `(baseOff, idxReg, stride)`: `.mustAlias`
      (when evaluated under the same register file; for cross-state invariance we require
      `idxReg` to be loop-invariant).
    - Same `ObjId`, `.arrElem` with `stride > 0` and `baseOff` vs `.field` where `baseOff`
      and `off` differ modulo `stride`: `.noAlias` (disjoint strided lanes / AoS fields).
    - Otherwise conservatively `.mayAlias`. -/
def aliasCheck : AccessExpr → AccessExpr → AliasResult
  | .field o1 f1, .field o2 f2 =>
      if o1 ≠ o2 then .noAlias
      else if f1 = f2 then .mustAlias
      else .noAlias
  | .field o1 f1, .arrElem o2 b2 _ st2 =>
      if o1 ≠ o2 then .noAlias
      else if st2 > 0 ∧ f1 % st2 ≠ b2 % st2 then .noAlias
      else .mayAlias
  | .arrElem o1 b1 _ st1, .field o2 f2 =>
      if o1 ≠ o2 then .noAlias
      else if st1 > 0 ∧ b1 % st1 ≠ f2 % st1 then .noAlias
      else .mayAlias
  | .arrElem o1 b1 r1 st1, .arrElem o2 b2 r2 st2 =>
      if o1 ≠ o2 then .noAlias
      else if b1 = b2 ∧ r1 = r2 ∧ st1 = st2 then .mustAlias
      else if st1 = st2 ∧ st1 > 0 ∧ b1 % st1 ≠ b2 % st1 then .noAlias
      else .mayAlias

/-- Helper: adding a multiple of `st` preserves remainder modulo `st`. -/
private theorem add_mul_emod_self (b k st : Int) :
    (b + k * st) % st = b % st := by
  exact Int.add_mul_emod_self_right b k st

/-- Soundness of `.noAlias`: whenever `aliasCheck e1 e2 = .noAlias`, `e1` and `e2`
    can NEVER evaluate to the same memory location under ANY pair of register files. -/
theorem aliasCheck_sound_noAlias (e1 e2 : AccessExpr)
    (hNo : aliasCheck e1 e2 = .noAlias) :
    ∀ rf1 rf2 : RegFile, evalAccess rf1 e1 ≠ evalAccess rf2 e2 := by
  intro rf1 rf2 hEq
  cases e1 with
  | field o1 f1 =>
    cases e2 with
    | field o2 f2 =>
      simp only [evalAccess, Loc.mk.injEq] at hEq
      rcases hEq with ⟨hO, hF⟩
      simp only [aliasCheck, hO, hF, ne_eq, not_true_eq_false, ↓reduceIte] at hNo
      cases hNo
    | arrElem o2 b2 r2 st2 =>
      simp only [evalAccess, Loc.mk.injEq] at hEq
      rcases hEq with ⟨hO, hF⟩
      simp only [aliasCheck, hO, ne_eq, not_true_eq_false, ↓reduceIte] at hNo
      split at hNo
      · rename_i hCond
        have hMod : f1 % st2 = b2 % st2 := by
          rw [hF, add_mul_emod_self]
        exact hCond.2 hMod
      · cases hNo
  | arrElem o1 b1 r1 st1 =>
    cases e2 with
    | field o2 f2 =>
      simp only [evalAccess, Loc.mk.injEq] at hEq
      rcases hEq with ⟨hO, hF⟩
      simp only [aliasCheck, hO, ne_eq, not_true_eq_false, ↓reduceIte] at hNo
      split at hNo
      · rename_i hCond
        have hMod : b1 % st1 = f2 % st1 := by
          rw [← hF, add_mul_emod_self]
        exact hCond.2 hMod
      · cases hNo
    | arrElem o2 b2 r2 st2 =>
      simp only [evalAccess, Loc.mk.injEq] at hEq
      rcases hEq with ⟨hO, hF⟩
      simp only [aliasCheck, hO, ne_eq, not_true_eq_false, ↓reduceIte] at hNo
      split at hNo
      · cases hNo
      · split at hNo
        · rename_i hCond
          rcases hCond with ⟨hSt, _, hModNe⟩
          subst hSt
          have hMod : b1 % st1 = b2 % st1 := by
            have h1 := add_mul_emod_self b1 (rf1 r1) st1
            have h2 := add_mul_emod_self b2 (rf2 r2) st1
            rw [← h1, hF, h2]
          exact hModNe hMod
        · cases hNo

/-- Soundness of `.mustAlias` under agreeing register files (on the registers read by `e1`). -/
theorem aliasCheck_sound_mustAlias (e1 e2 : AccessExpr)
    (hMust : aliasCheck e1 e2 = .mustAlias) :
    ∀ rf1 rf2 : RegFile,
      (∀ r, accessUsesReg r e1 → rf1 r = rf2 r) →
      evalAccess rf1 e1 = evalAccess rf2 e2 := by
  intro rf1 rf2 hAgree
  cases e1 with
  | field o1 f1 =>
    cases e2 with
    | field o2 f2 =>
      simp only [aliasCheck] at hMust
      split at hMust
      · cases hMust
      · split at hMust
        · rename_i hO hF
          have hOEq : o1 = o2 := Classical.byContradiction hO
          simp [evalAccess, hOEq, hF]
        · cases hMust
    | arrElem o2 b2 r2 st2 =>
      simp only [aliasCheck] at hMust
      split at hMust
      · cases hMust
      · split at hMust <;> cases hMust
  | arrElem o1 b1 r1 st1 =>
    cases e2 with
    | field o2 f2 =>
      simp only [aliasCheck] at hMust
      split at hMust
      · cases hMust
      · split at hMust <;> cases hMust
    | arrElem o2 b2 r2 st2 =>
      simp only [aliasCheck] at hMust
      split at hMust
      · cases hMust
      · split at hMust
        · rename_i hO hEqs
          have hOEq : o1 = o2 := Classical.byContradiction hO
          rcases hEqs with ⟨hB, hR, hSt⟩
          have hReg : rf1 r1 = rf2 r1 := hAgree r1 rfl
          subst hOEq; subst hB; subst hR; subst hSt
          simp [evalAccess, hReg]
        · split at hMust <;> cases hMust

/-- `evalAccess` depends only on the registers satisfying `accessUsesReg`. -/
theorem evalAccess_congr (e : AccessExpr) (rf1 rf2 : RegFile)
    (hAgree : ∀ r, accessUsesReg r e → rf1 r = rf2 r) :
    evalAccess rf1 e = evalAccess rf2 e := by
  cases e with
  | field _ _ => rfl
  | arrElem o b r st =>
    have hr : rf1 r = rf2 r := hAgree r rfl
    simp [evalAccess, hr]

/-! ============================================================================
    Part 2: Loop Body IR & Operational Semantics
    ============================================================================ -/

/-- Pure scalar expressions over the register file. -/
inductive Expr where
  | lit (v : Val)
  | var (r : Reg)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | mul (e1 e2 : Expr)
  deriving DecidableEq, Repr

/-- Evaluate a pure scalar expression against a register file. -/
def evalExpr (rf : RegFile) : Expr → Val
  | .lit v     => v
  | .var r     => rf r
  | .add e1 e2 => evalExpr rf e1 + evalExpr rf e2
  | .sub e1 e2 => evalExpr rf e1 - evalExpr rf e2
  | .mul e1 e2 => evalExpr rf e1 * evalExpr rf e2

/-- Predicate stating whether register `r` is read by expression `e`. -/
def exprUsesReg (r : Reg) : Expr → Prop
  | .lit _     => False
  | .var r'    => r = r'
  | .add e1 e2 => exprUsesReg r e1 ∨ exprUsesReg r e2
  | .sub e1 e2 => exprUsesReg r e1 ∨ exprUsesReg r e2
  | .mul e1 e2 => exprUsesReg r e1 ∨ exprUsesReg r e2

theorem evalExpr_congr (e : Expr) (rf1 rf2 : RegFile)
    (hAgree : ∀ r, exprUsesReg r e → rf1 r = rf2 r) :
    evalExpr rf1 e = evalExpr rf2 e := by
  induction e with
  | lit v => rfl
  | var r => exact hAgree r rfl
  | add e1 e2 ih1 ih2 =>
    simp only [evalExpr]
    rw [ih1 (fun r hr => hAgree r (Or.inl hr)), ih2 (fun r hr => hAgree r (Or.inr hr))]
  | sub e1 e2 ih1 ih2 =>
    simp only [evalExpr]
    rw [ih1 (fun r hr => hAgree r (Or.inl hr)), ih2 (fun r hr => hAgree r (Or.inr hr))]
  | mul e1 e2 ih1 ih2 =>
    simp only [evalExpr]
    rw [ih1 (fun r hr => hAgree r (Or.inl hr)), ih2 (fun r hr => hAgree r (Or.inr hr))]

/-- Loop-body IR statements: pure register assignment, array/field load, array/field store. -/
inductive Stmt where
  | assign (dst : Reg) (rhs : Expr)
  | load   (dst : Reg) (acc : AccessExpr)
  | store  (acc : AccessExpr) (rhs : Expr)
  deriving DecidableEq, Repr

/-- A straight-line loop body is a list of statements. -/
abbrev Body := List Stmt

/-- Single-statement operational semantics. -/
def evalStmt (s : State) : Stmt → State
  | .assign dst rhs =>
      { s with regs := updateReg s.regs dst (evalExpr s.regs rhs) }
  | .load dst acc =>
      { s with regs := updateReg s.regs dst (s.heap (evalAccess s.regs acc)) }
  | .store acc rhs =>
      { s with heap := updateHeap s.heap (evalAccess s.regs acc) (evalExpr s.regs rhs) }

/-- Sequential loop-body operational semantics. -/
def evalBody : Body → State → State
  | [], s      => s
  | st :: b, s => evalBody b (evalStmt s st)

/-- Fuel-bounded conditional loop operational semantics:
    repeatedly tests `cond s.regs` and executes `body` while `cond` holds. -/
def evalLoop (cond : RegFile → Bool) (body : Body) : Nat → State → State
  | 0, s        => s
  | fuel + 1, s =>
      if cond s.regs then
        evalLoop cond body fuel (evalBody body s)
      else
        s

/-- Exact `n`-iteration counted loop operational semantics. -/
def evalCountedLoop (body : Body) : Nat → State → State
  | 0, s     => s
  | n + 1, s => evalCountedLoop body n (evalBody body s)

/-! ============================================================================
    Part 3: Store-Sinking & Scalar Accumulator Promotion Transformation
    ============================================================================ -/

/-- Register `r` is written by statement `st`. -/
def stmtWritesReg (r : Reg) : Stmt → Prop
  | .assign dst _ => r = dst
  | .load dst _   => r = dst
  | .store _ _    => False

/-- Register `r` is read by statement `st`. -/
def stmtReadsReg (r : Reg) : Stmt → Prop
  | .assign _ rhs => exprUsesReg r rhs
  | .load _ acc   => accessUsesReg r acc
  | .store acc rhs => accessUsesReg r acc ∨ exprUsesReg r rhs

/-- Register `r` is touched (read or written) by statement `st`. -/
def stmtMentionsReg (r : Reg) (st : Stmt) : Prop :=
  stmtWritesReg r st ∨ stmtReadsReg r st

/-- Side condition 1: `tgt` is loop-invariant with respect to `body` —
    no statement in `body` writes any register read by `tgt`. -/
def LoopInvariantAccess (tgt : AccessExpr) (body : Body) : Prop :=
  ∀ st ∈ body, ∀ r, accessUsesReg r tgt → ¬ stmtWritesReg r st

/-- Side condition 2: `accReg` is fresh — not read or written by `body`, `tgt`, or `cond`. -/
def CondIndependentOf (cond : RegFile → Bool) (r : Reg) : Prop :=
  ∀ rf1 rf2 : RegFile, (∀ r', r' ≠ r → rf1 r' = rf2 r') → cond rf1 = cond rf2

def FreshAccReg (accReg : Reg) (cond : RegFile → Bool) (tgt : AccessExpr) (body : Body) : Prop :=
  CondIndependentOf cond accReg ∧
  ¬ accessUsesReg accReg tgt ∧
  (∀ st ∈ body, ¬ stmtMentionsReg accReg st)

/-- Side condition 3 (Alias-Freedom): every load or store in `body` is either
    statically `.mustAlias` with `tgt` (so the pass promotes it to `accReg`) or
    statically `.noAlias` with `tgt` (so it cannot observe or overwrite `tgt`).
    In particular, NO `.mayAlias` load or store intervenes inside the loop body! -/
def StmtAliasSafe (tgt : AccessExpr) : Stmt → Prop
  | .assign _ _  => True
  | .load _ acc  => aliasCheck acc tgt = .mustAlias ∨ aliasCheck acc tgt = .noAlias
  | .store acc _ => aliasCheck acc tgt = .mustAlias ∨ aliasCheck acc tgt = .noAlias

def NoAliasingInterveningMem (tgt : AccessExpr) (body : Body) : Prop :=
  ∀ st ∈ body, StmtAliasSafe tgt st

/-- Rewrite a single loop-body statement for scalar accumulator promotion:
    - Any `.mustAlias` load of `tgt` becomes a register copy from `accReg`.
    - Any `.mustAlias` store to `tgt` becomes a register update of `accReg`.
    - All other statements (scalar ops and `.noAlias` loads/stores) are unchanged. -/
def promoteStmt (tgt : AccessExpr) (accReg : Reg) : Stmt → Stmt
  | .assign dst rhs => .assign dst rhs
  | .load dst acc =>
      if aliasCheck acc tgt = .mustAlias then
        .assign dst (.var accReg)
      else
        .load dst acc
  | .store acc rhs =>
      if aliasCheck acc tgt = .mustAlias then
        .assign accReg rhs
      else
        .store acc rhs

/-- Rewrite an entire loop body for scalar accumulator promotion. -/
def promoteBody (tgt : AccessExpr) (accReg : Reg) (body : Body) : Body :=
  body.map (promoteStmt tgt accReg)

/-- Preheader hoisted load: initialize `accReg` from `tgt` before entering the loop. -/
def hoistLoad (tgt : AccessExpr) (accReg : Reg) (s : State) : State :=
  { s with regs := updateReg s.regs accReg (s.heap (evalAccess s.regs tgt)) }

/-- Exit sunk store: flush final `accReg` value back to `tgt` after loop exit. -/
def sinkStore (tgt : AccessExpr) (accReg : Reg) (s : State) : State :=
  { s with heap := updateHeap s.heap (evalAccess s.regs tgt) (s.regs accReg) }

/-- Full transformed conditional loop:
    `hoistLoad` in preheader → `evalLoop` with `promoteBody` → `sinkStore` at exit. -/
def runPromotedLoop (tgt : AccessExpr) (accReg : Reg)
    (cond : RegFile → Bool) (body : Body) (fuel : Nat) (s : State) : State :=
  let sPre  := hoistLoad tgt accReg s
  let sExit := evalLoop cond (promoteBody tgt accReg body) fuel sPre
  sinkStore tgt accReg sExit

/-- Full transformed counted loop:
    `hoistLoad` in preheader → `evalCountedLoop` with `promoteBody` → `sinkStore` at exit. -/
def runPromotedCountedLoop (tgt : AccessExpr) (accReg : Reg)
    (body : Body) (n : Nat) (s : State) : State :=
  let sPre  := hoistLoad tgt accReg s
  let sExit := evalCountedLoop (promoteBody tgt accReg body) n sPre
  sinkStore tgt accReg sExit

/-! ============================================================================
    Part 4: Simulation Invariant & End-to-End Soundness Proofs
    ============================================================================ -/

/-- Core simulation relation between the original state `orig` and the promoted state `prom`
    while inside the loop (before the exit store is sunk):
    1. All registers other than `accReg` agree identically.
    2. All heap locations other than `tgtLoc` agree identically.
    3. The promoted register `accReg` holds the exact up-to-date value of `orig.heap tgtLoc`.
    4. The target address evaluates to `tgtLoc` in `orig` (and hence also in `prom`). -/
structure SimState (tgt : AccessExpr) (tgtLoc : Loc) (accReg : Reg)
    (orig prom : State) : Prop where
  regsAgree : ∀ r, r ≠ accReg → prom.regs r = orig.regs r
  heapAgree : ∀ l, l ≠ tgtLoc → prom.heap l = orig.heap l
  accEq     : prom.regs accReg = orig.heap tgtLoc
  tgtEq     : evalAccess orig.regs tgt = tgtLoc

/-- Helper: in `SimState`, if `tgt` does not use `accReg`, `evalAccess prom.regs tgt = tgtLoc`. -/
theorem SimState.prom_tgtEq {tgt : AccessExpr} {tgtLoc : Loc} {accReg : Reg}
    {orig prom : State} (hSim : SimState tgt tgtLoc accReg orig prom)
    (hNotUse : ¬ accessUsesReg accReg tgt) :
    evalAccess prom.regs tgt = tgtLoc := by
  rw [← hSim.tgtEq]
  apply evalAccess_congr
  intro r hr
  have hne : r ≠ accReg := fun h => hNotUse (h ▸ hr)
  exact hSim.regsAgree r hne

/-- Preheader load hoist establishes `SimState` from any initial state `s0`. -/
theorem preheader_establishes_sim (tgt : AccessExpr) (accReg : Reg) (s0 : State) :
    SimState tgt (evalAccess s0.regs tgt) accReg s0 (hoistLoad tgt accReg s0) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro r hne
    exact updateReg_other s0.regs accReg r _ hne
  · intro l _
    rfl
  · exact updateReg_same s0.regs accReg _

/-- Helper: if `st` does not write any register used by `tgt`, then `evalStmt` preserves
    the evaluated address of `tgt`. -/
private theorem evalStmt_preserves_tgt (tgt : AccessExpr) (st : Stmt) (s : State)
    (hInv : ∀ r, accessUsesReg r tgt → ¬ stmtWritesReg r st) :
    evalAccess (evalStmt s st).regs tgt = evalAccess s.regs tgt := by
  cases st with
  | assign dst rhs =>
    apply evalAccess_congr
    intro r hr
    have hne : r ≠ dst := hInv r hr
    exact updateReg_other s.regs dst r _ hne
  | load dst acc =>
    apply evalAccess_congr
    intro r hr
    have hne : r ≠ dst := hInv r hr
    exact updateReg_other s.regs dst r _ hne
  | store acc rhs =>
    rfl

/-- Helper: if `aliasCheck acc tgt = .mustAlias` and `acc` doesn't use `accReg`,
    then `evalAccess orig.regs acc = evalAccess orig.regs tgt`. -/
private theorem mustAlias_eval_eq (acc tgt : AccessExpr) (rf : RegFile)
    (hMust : aliasCheck acc tgt = .mustAlias) :
    evalAccess rf acc = evalAccess rf tgt :=
  aliasCheck_sound_mustAlias acc tgt hMust rf rf (fun _ _ => rfl)

/-- Single-statement simulation preservation theorem:
    executing `promoteStmt tgt accReg st` on `prom` preserves `SimState` with
    executing `st` on `orig`. -/
theorem promoteStmt_preserves_sim (tgt : AccessExpr) (tgtLoc : Loc) (accReg : Reg)
    (st : Stmt) (orig prom : State)
    (hSim : SimState tgt tgtLoc accReg orig prom)
    (hInv : ∀ r, accessUsesReg r tgt → ¬ stmtWritesReg r st)
    (hFresh : ¬ stmtMentionsReg accReg st)
    (hSafe : StmtAliasSafe tgt st) :
    SimState tgt tgtLoc accReg (evalStmt orig st) (evalStmt prom (promoteStmt tgt accReg st)) := by
  have hTgtNext : evalAccess (evalStmt orig st).regs tgt = tgtLoc := by
    rw [evalStmt_preserves_tgt tgt st orig hInv, hSim.tgtEq]
  cases st with
  | assign dst rhs =>
    have hDstNe : dst ≠ accReg := fun h => hFresh (Or.inl h.symm)
    have hRhsNotUse : ¬ exprUsesReg accReg rhs := fun h => hFresh (Or.inr h)
    have hRhsEq : evalExpr prom.regs rhs = evalExpr orig.regs rhs := by
      apply evalExpr_congr
      intro r hr
      exact hSim.regsAgree r (fun h => hRhsNotUse (h ▸ hr))
    simp only [promoteStmt, evalStmt]
    refine ⟨?_, hSim.heapAgree, ?_, hTgtNext⟩
    · intro r hr
      by_cases hEq : r = dst
      · subst hEq
        simp [updateReg, hRhsEq]
      · simp [updateReg, hEq, hSim.regsAgree r hr]
    · dsimp only
      rw [updateReg_other prom.regs dst accReg _ hDstNe.symm]
      exact hSim.accEq
  | load dst acc =>
    have hDstNe : dst ≠ accReg := fun h => hFresh (Or.inl h.symm)
    have hAccNotUse : ¬ accessUsesReg accReg acc := fun h => hFresh (Or.inr h)
    simp only [promoteStmt]
    by_cases hMust : aliasCheck acc tgt = .mustAlias
    · -- Case 1: `.mustAlias` load of `tgt` is promoted to register read from `accReg`.
      simp only [hMust, ↓reduceIte, evalStmt, evalExpr]
      have hLocEq : evalAccess orig.regs acc = tgtLoc := by
        rw [mustAlias_eval_eq acc tgt orig.regs hMust, hSim.tgtEq]
      refine ⟨?_, hSim.heapAgree, ?_, hTgtNext⟩
      · intro r hr
        by_cases hEq : r = dst
        · subst hEq
          simp [updateReg, hLocEq, hSim.accEq]
        · simp [updateReg, hEq, hSim.regsAgree r hr]
      · dsimp only
        rw [updateReg_other prom.regs dst accReg _ hDstNe.symm]
        exact hSim.accEq
    · -- Case 2: `.noAlias` load reads from a heap location disjoint from `tgtLoc`.
      simp only [hMust, ↓reduceIte, evalStmt]
      have hNo : aliasCheck acc tgt = .noAlias := by
        cases hSafe with
        | inl h => exact absurd h hMust
        | inr h => exact h
      have hAccEq : evalAccess prom.regs acc = evalAccess orig.regs acc := by
        apply evalAccess_congr
        intro r hr
        exact hSim.regsAgree r (fun h => hAccNotUse (h ▸ hr))
      have hLocNe : evalAccess orig.regs acc ≠ tgtLoc := by
        rw [← hSim.tgtEq]
        exact aliasCheck_sound_noAlias acc tgt hNo orig.regs orig.regs
      have hValEq : prom.heap (evalAccess prom.regs acc) = orig.heap (evalAccess orig.regs acc) := by
        rw [hAccEq]
        exact hSim.heapAgree _ hLocNe
      refine ⟨?_, hSim.heapAgree, ?_, hTgtNext⟩
      · intro r hr
        by_cases hEq : r = dst
        · subst hEq
          simp [updateReg, hValEq]
        · simp [updateReg, hEq, hSim.regsAgree r hr]
      · dsimp only
        rw [updateReg_other prom.regs dst accReg _ hDstNe.symm]
        exact hSim.accEq
  | store acc rhs =>
    have hAccNotUse : ¬ accessUsesReg accReg acc := fun h => hFresh (Or.inr (Or.inl h))
    have hRhsNotUse : ¬ exprUsesReg accReg rhs := fun h => hFresh (Or.inr (Or.inr h))
    have hRhsEq : evalExpr prom.regs rhs = evalExpr orig.regs rhs := by
      apply evalExpr_congr
      intro r hr
      exact hSim.regsAgree r (fun h => hRhsNotUse (h ▸ hr))
    simp only [promoteStmt]
    by_cases hMust : aliasCheck acc tgt = .mustAlias
    · -- Case 1: `.mustAlias` store to `tgt` is promoted to register write to `accReg`.
      simp only [hMust, ↓reduceIte, evalStmt]
      have hLocEq : evalAccess orig.regs acc = tgtLoc := by
        rw [mustAlias_eval_eq acc tgt orig.regs hMust, hSim.tgtEq]
      refine ⟨?_, ?_, ?_, hTgtNext⟩
      · intro r hr
        dsimp only
        rw [updateReg_other prom.regs accReg r _ hr]
        exact hSim.regsAgree r hr
      · intro l hl
        dsimp only
        rw [hLocEq, updateHeap_other orig.heap tgtLoc l _ hl]
        exact hSim.heapAgree l hl
      · dsimp only
        rw [updateReg_same, hLocEq, updateHeap_same, hRhsEq]
    · -- Case 2: `.noAlias` store writes to a heap location disjoint from `tgtLoc`.
      simp only [hMust, ↓reduceIte, evalStmt]
      have hNo : aliasCheck acc tgt = .noAlias := by
        cases hSafe with
        | inl h => exact absurd h hMust
        | inr h => exact h
      have hAccEq : evalAccess prom.regs acc = evalAccess orig.regs acc := by
        apply evalAccess_congr
        intro r hr
        exact hSim.regsAgree r (fun h => hAccNotUse (h ▸ hr))
      have hLocNe : evalAccess orig.regs acc ≠ tgtLoc := by
        rw [← hSim.tgtEq]
        exact aliasCheck_sound_noAlias acc tgt hNo orig.regs orig.regs
      refine ⟨hSim.regsAgree, ?_, ?_, hTgtNext⟩
      · intro l hl
        rw [hAccEq, hRhsEq]
        by_cases hEq : l = evalAccess orig.regs acc
        · subst hEq
          simp [updateHeap]
        · simp [updateHeap, hEq, hSim.heapAgree l hl]
      · dsimp only
        rw [updateHeap_other orig.heap (evalAccess orig.regs acc) tgtLoc _ hLocNe.symm]
        exact hSim.accEq

/-- Full loop-body simulation preservation by induction on `body : Body`. -/
theorem promoteBody_preserves_sim (tgt : AccessExpr) (tgtLoc : Loc) (accReg : Reg)
    (body : Body) (orig prom : State)
    (hSim : SimState tgt tgtLoc accReg orig prom)
    (hInv : LoopInvariantAccess tgt body)
    (hFresh : ∀ st ∈ body, ¬ stmtMentionsReg accReg st)
    (hSafe : NoAliasingInterveningMem tgt body) :
    SimState tgt tgtLoc accReg (evalBody body orig) (evalBody (promoteBody tgt accReg body) prom) := by
  induction body generalizing orig prom with
  | nil => exact hSim
  | cons st rest ih =>
    simp only [promoteBody, List.map_cons, evalBody]
    have hSim1 : SimState tgt tgtLoc accReg (evalStmt orig st)
        (evalStmt prom (promoteStmt tgt accReg st)) :=
      promoteStmt_preserves_sim tgt tgtLoc accReg st orig prom hSim
        (hInv st (List.Mem.head rest))
        (hFresh st (List.Mem.head rest))
        (hSafe st (List.Mem.head rest))
    exact ih (evalStmt orig st) (evalStmt prom (promoteStmt tgt accReg st)) hSim1
      (fun s hs => hInv s (List.Mem.tail st hs))
      (fun s hs => hFresh s (List.Mem.tail st hs))
      (fun s hs => hSafe s (List.Mem.tail st hs))

/-- Full conditional loop simulation preservation by induction on `fuel : Nat`. -/
theorem promoteLoop_preserves_sim (tgt : AccessExpr) (tgtLoc : Loc) (accReg : Reg)
    (cond : RegFile → Bool) (body : Body) (fuel : Nat) (orig prom : State)
    (hSim : SimState tgt tgtLoc accReg orig prom)
    (hInv : LoopInvariantAccess tgt body)
    (hFresh : FreshAccReg accReg cond tgt body)
    (hSafe : NoAliasingInterveningMem tgt body) :
    SimState tgt tgtLoc accReg
      (evalLoop cond body fuel orig)
      (evalLoop cond (promoteBody tgt accReg body) fuel prom) := by
  induction fuel generalizing orig prom with
  | zero => exact hSim
  | succ k ih =>
    simp only [evalLoop]
    have hCondEq : cond prom.regs = cond orig.regs :=
      hFresh.1 prom.regs orig.regs hSim.regsAgree
    rw [hCondEq]
    cases cond orig.regs with
    | false => exact hSim
    | true =>
      have hSimBody := promoteBody_preserves_sim tgt tgtLoc accReg body orig prom
        hSim hInv hFresh.2.2 hSafe
      exact ih (evalBody body orig) (evalBody (promoteBody tgt accReg body) prom) hSimBody

/-- Full counted loop simulation preservation by induction on `n : Nat`. -/
theorem promoteCountedLoop_preserves_sim (tgt : AccessExpr) (tgtLoc : Loc) (accReg : Reg)
    (body : Body) (n : Nat) (orig prom : State)
    (hSim : SimState tgt tgtLoc accReg orig prom)
    (hInv : LoopInvariantAccess tgt body)
    (hFreshBody : ∀ st ∈ body, ¬ stmtMentionsReg accReg st)
    (hSafe : NoAliasingInterveningMem tgt body) :
    SimState tgt tgtLoc accReg
      (evalCountedLoop body n orig)
      (evalCountedLoop (promoteBody tgt accReg body) n prom) := by
  induction n generalizing orig prom with
  | zero => exact hSim
  | succ k ih =>
    simp only [evalCountedLoop]
    have hSimBody := promoteBody_preserves_sim tgt tgtLoc accReg body orig prom
      hSim hInv hFreshBody hSafe
    exact ih (evalBody body orig) (evalBody (promoteBody tgt accReg body) prom) hSimBody

/-- Exit store sink closes `SimState` into exact heap equality and observable register equality. -/
theorem exit_sink_closes_sim (tgt : AccessExpr) (tgtLoc : Loc) (accReg : Reg)
    (orig prom : State)
    (hSim : SimState tgt tgtLoc accReg orig prom)
    (hNotUse : ¬ accessUsesReg accReg tgt) :
    (sinkStore tgt accReg prom).heap = orig.heap ∧
    (∀ r, r ≠ accReg → (sinkStore tgt accReg prom).regs r = orig.regs r) := by
  have hPromTgt : evalAccess prom.regs tgt = tgtLoc := hSim.prom_tgtEq hNotUse
  constructor
  · funext l
    simp only [sinkStore, hPromTgt]
    by_cases hEq : l = tgtLoc
    · subst hEq
      rw [updateHeap_same, hSim.accEq]
    · rw [updateHeap_other prom.heap tgtLoc l _ hEq]
      exact hSim.heapAgree l hEq
  · intro r hr
    exact hSim.regsAgree r hr

/-- **Main Theorem 1 (End-to-End Conditional Loop Store-Sinking & Accumulator Promotion Soundness)**:
    For any loop-invariant array/field target `tgt`, fresh scalar accumulator register `accReg`,
    loop condition `cond`, loop body `body`, fuel bound `fuel`, and initial state `s0`,
    if no aliasing load or store intervenes inside `body`, then hoisting the initial load to the
    preheader, promoting all `tgt` loads/stores in `body` to `accReg`, and sinking the single
    final store to the loop exit produces the EXACT same final heap and identical values for all
    non-`accReg` registers as the original unoptimized loop. -/
theorem store_sink_accumulator_promotion_sound
    (tgt : AccessExpr) (accReg : Reg) (cond : RegFile → Bool) (body : Body)
    (fuel : Nat) (s0 : State)
    (hInv : LoopInvariantAccess tgt body)
    (hFresh : FreshAccReg accReg cond tgt body)
    (hSafe : NoAliasingInterveningMem tgt body) :
    (runPromotedLoop tgt accReg cond body fuel s0).heap =
      (evalLoop cond body fuel s0).heap ∧
    (∀ r, r ≠ accReg →
      (runPromotedLoop tgt accReg cond body fuel s0).regs r =
      (evalLoop cond body fuel s0).regs r) := by
  unfold runPromotedLoop
  have hPre := preheader_establishes_sim tgt accReg s0
  have hLoop := promoteLoop_preserves_sim tgt (evalAccess s0.regs tgt) accReg
    cond body fuel s0 (hoistLoad tgt accReg s0) hPre hInv hFresh hSafe
  exact exit_sink_closes_sim tgt (evalAccess s0.regs tgt) accReg
    (evalLoop cond body fuel s0)
    (evalLoop cond (promoteBody tgt accReg body) fuel (hoistLoad tgt accReg s0))
    hLoop hFresh.2.1

/-- **Main Theorem 2 (End-to-End Counted Loop Store-Sinking Soundness, including `n = 0`)**:
    For any trip count `n : Nat` (including zero-trip loops), store sinking & scalar accumulator
    promotion preserves exact final heap and observable registers. -/
theorem store_sink_counted_loop_sound
    (tgt : AccessExpr) (accReg : Reg) (body : Body) (n : Nat) (s0 : State)
    (hInv : LoopInvariantAccess tgt body)
    (hNotUse : ¬ accessUsesReg accReg tgt)
    (hFreshBody : ∀ st ∈ body, ¬ stmtMentionsReg accReg st)
    (hSafe : NoAliasingInterveningMem tgt body) :
    (runPromotedCountedLoop tgt accReg body n s0).heap =
      (evalCountedLoop body n s0).heap ∧
    (∀ r, r ≠ accReg →
      (runPromotedCountedLoop tgt accReg body n s0).regs r =
      (evalCountedLoop body n s0).regs r) := by
  unfold runPromotedCountedLoop
  have hPre := preheader_establishes_sim tgt accReg s0
  have hLoop := promoteCountedLoop_preserves_sim tgt (evalAccess s0.regs tgt) accReg
    body n s0 (hoistLoad tgt accReg s0) hPre hInv hFreshBody hSafe
  exact exit_sink_closes_sim tgt (evalAccess s0.regs tgt) accReg
    (evalCountedLoop body n s0)
    (evalCountedLoop (promoteBody tgt accReg body) n (hoistLoad tgt accReg s0))
    hLoop hNotUse

/-- **Corollary 1 (Struct-Field Accumulator Promotion with Distinct-Field Accesses)**:
    Promoting `rec.fAcc` while the loop reads a distinct field `rec.fStep` on the SAME object
    (`fStep ≠ fAcc`) and updates `rec.fAcc := rec.fAcc + rec.fStep` is sound for all trip counts. -/
theorem store_sink_struct_field_sound
    (recObj : ObjId) (fAcc fStep : FieldOff) (hNe : fStep ≠ fAcc)
    (rTmp rAcc : Reg) (hRegNe : rTmp ≠ rAcc) (n : Nat) (s0 : State) :
    let tgt : AccessExpr := .field recObj fAcc
    let body : Body :=
      [ .load rTmp (.field recObj fStep)
      , .load rTmp (.field recObj fAcc)
      , .store (.field recObj fAcc) (.add (.var rTmp) (.lit 1))
      ]
    (runPromotedCountedLoop tgt rAcc body n s0).heap =
      (evalCountedLoop body n s0).heap := by
  intro tgt body
  have hRes := store_sink_counted_loop_sound tgt rAcc body n s0
    (by
      intro st _ r hr
      cases hr)
    (by intro hr; cases hr)
    (by
      intro st hMem hMent
      simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · rcases hMent with hW | hR
        · exact hRegNe hW.symm
        · exact hR
      · rcases hMent with hW | hR
        · exact hRegNe hW.symm
        · exact hR
      · rcases hMent with hW | hR
        · exact hW
        · rcases hR with hA | hE
          · exact hA
          · rcases hE with hV | hL
            · exact hRegNe hV.symm
            · exact hL)
    (by
      intro st hMem
      simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · right; simp [tgt, aliasCheck, hNe]
      · left;  simp [tgt, aliasCheck]
      · left;  simp [tgt, aliasCheck])
  exact hRes.1

/-- **Corollary 2 (Array-Element Accumulator Promotion across Distinct Arrays)**:
    Summing elements of input array `srcArr[rIdx]` into a loop-invariant element
    `dstArr[rK]` of a distinct array (`srcObj ≠ dstObj`) while incrementing `rIdx`
    is sound for all trip counts `n : Nat`. -/
theorem store_sink_array_elem_sound
    (dstObj srcObj : ObjId) (hObjNe : srcObj ≠ dstObj)
    (rIdx rK rVal rCur rAcc : Reg)
    (hKIdx : rK ≠ rIdx) (hKVal : rK ≠ rVal) (hKCur : rK ≠ rCur)
    (hAccIdx : rAcc ≠ rIdx) (hAccK : rAcc ≠ rK)
    (hAccVal : rAcc ≠ rVal) (hAccCur : rAcc ≠ rCur)
    (n : Nat) (s0 : State) :
    let tgt : AccessExpr := .arrElem dstObj 0 rK 8
    let body : Body :=
      [ .load rVal (.arrElem srcObj 0 rIdx 8)
      , .load rCur (.arrElem dstObj 0 rK 8)
      , .store (.arrElem dstObj 0 rK 8) (.add (.var rCur) (.var rVal))
      , .assign rIdx (.add (.var rIdx) (.lit 1))
      ]
    (runPromotedCountedLoop tgt rAcc body n s0).heap =
      (evalCountedLoop body n s0).heap := by
  intro tgt body
  have hRes := store_sink_counted_loop_sound tgt rAcc body n s0
    (by
      intro st hMem r hr
      simp only [tgt, accessUsesReg] at hr
      subst hr
      simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · exact hKVal
      · exact hKCur
      · intro h; exact h
      · exact hKIdx)
    (by simp [tgt, accessUsesReg, hAccK])
    (by
      intro st hMem hMent
      simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · rcases hMent with hW | hR
        · exact hAccVal hW
        · exact hAccIdx hR
      · rcases hMent with hW | hR
        · exact hAccCur hW
        · exact hAccK hR
      · rcases hMent with hW | hR
        · exact hW
        · rcases hR with hA | hE
          · exact hAccK hA
          · rcases hE with h1 | h2
            · exact hAccCur h1
            · exact hAccVal h2
      · rcases hMent with hW | hR
        · exact hAccIdx hW
        · rcases hR with h1 | h2
          · exact hAccIdx h1
          · exact h2)
    (by
      intro st hMem
      simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · right; simp [tgt, aliasCheck, hObjNe]
      · left;  simp [tgt, aliasCheck]
      · left;  simp [tgt, aliasCheck]
      · trivial)
  exact hRes.1

/-! ============================================================================
    Part 5: Fail-Closed Negative-Control Counterexample Witnesses (`¬ ...`)
    ============================================================================ -/

/-- **Negative Control 1 (Intervening Aliasing Load Breaks Store Sinking)**:
    When the loop body writes to `tgt = (obj 0, off 0)` and then executes a dynamically
    indexed load `arr[rIdx]` on the SAME `obj 0` (where `rIdx = 0` at runtime, so it
    aliases `tgt`, while statically `aliasCheck` returns `.mayAlias`), promoting the
    store to `accReg` leaves the stale value `0` in heap `(obj 0, off 0)` during the loop.
    The aliasing load therefore reads `0` instead of `1` and copies the wrong value into
    output slot `(obj 1, off 0)`.
    We prove explicitly that the promoted loop's final heap DIFFERS from the original! -/
theorem neg_aliasing_load_unsound :
    let tgt : AccessExpr := .field 0 0
    let aliasLoadAcc : AccessExpr := .arrElem 0 0 1 8  -- r1 = 0 => aliases (obj 0, off 0)!
    let outLoc : Loc := ⟨1, 0⟩
    let accReg : Reg := 10
    let body : Body :=
      [ .store tgt (.lit 1)                -- writes 1 to (obj 0, off 0)
      , .load 2 aliasLoadAcc               -- aliasing load from (obj 0, 0 + r1*8)
      , .store (.field 1 0) (.var 2)       -- observes loaded value in (obj 1, off 0)
      ]
    let s0 : State :=
      { regs := fun _ => 0                 -- r1 = 0, so aliasLoadAcc aliases tgt
      , heap := fun _ => 0 }               -- initial heap all 0
    (evalCountedLoop body 1 s0).heap outLoc = 1 ∧
    (runPromotedCountedLoop tgt accReg body 1 s0).heap outLoc = 0 ∧
    (runPromotedCountedLoop tgt accReg body 1 s0).heap ≠
      (evalCountedLoop body 1 s0).heap := by
  intro tgt aliasLoadAcc outLoc accReg body s0
  have hOrig : (evalCountedLoop body 1 s0).heap outLoc = 1 := by
    simp [evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateReg, updateHeap, body, tgt, aliasLoadAcc, outLoc, s0]
  have hProm : (runPromotedCountedLoop tgt accReg body 1 s0).heap outLoc = 0 := by
    simp [runPromotedCountedLoop, hoistLoad, sinkStore, promoteBody, promoteStmt,
          aliasCheck, evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateReg, updateHeap, body, tgt, aliasLoadAcc, outLoc, accReg, s0]
  refine ⟨hOrig, hProm, ?_⟩
  intro hEq
  have hAt := congrFun hEq outLoc
  rw [hProm, hOrig] at hAt
  cases hAt

/-- **Negative Control 2 (Intervening Aliasing Store Breaks Store Sinking)**:
    When the loop body executes an aliasing store `arr[rIdx] := 99` (where `rIdx = 0`,
    aliasing `tgt = (obj 0, off 0)`) AFTER a promoted store `tgt := 1`, the original loop
    ends with `(obj 0, off 0) = 99`. Under store sinking, the exit flush overwrites `99`
    with the stale `accReg = 1`, silently losing the aliasing store! -/
theorem neg_aliasing_store_unsound :
    let tgt : AccessExpr := .field 0 0
    let aliasStoreAcc : AccessExpr := .arrElem 0 0 1 8 -- r1 = 0 => aliases (obj 0, off 0)!
    let tgtLoc : Loc := ⟨0, 0⟩
    let accReg : Reg := 10
    let body : Body :=
      [ .store tgt (.lit 1)                -- promoted to accReg := 1
      , .store aliasStoreAcc (.lit 99)     -- aliasing store writes 99 directly to heap
      ]
    let s0 : State :=
      { regs := fun _ => 0
      , heap := fun _ => 0 }
    (evalCountedLoop body 1 s0).heap tgtLoc = 99 ∧
    (runPromotedCountedLoop tgt accReg body 1 s0).heap tgtLoc = 1 ∧
    (runPromotedCountedLoop tgt accReg body 1 s0).heap ≠
      (evalCountedLoop body 1 s0).heap := by
  intro tgt aliasStoreAcc tgtLoc accReg body s0
  have hOrig : (evalCountedLoop body 1 s0).heap tgtLoc = 99 := by
    simp [evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateHeap, body, tgt, aliasStoreAcc, tgtLoc, s0]
  have hProm : (runPromotedCountedLoop tgt accReg body 1 s0).heap tgtLoc = 1 := by
    simp [runPromotedCountedLoop, hoistLoad, sinkStore, promoteBody, promoteStmt,
          aliasCheck, evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateReg, updateHeap, body, tgt, aliasStoreAcc, tgtLoc, accReg, s0]
  refine ⟨hOrig, hProm, ?_⟩
  intro hEq
  have hAt := congrFun hEq tgtLoc
  rw [hProm, hOrig] at hAt
  cases hAt

/-- **Negative Control 3 (Loop-Variant Target Address Breaks Store Sinking)**:
    When `tgt = arr[rIdx]` and the loop body increments `rIdx := rIdx + 1`, the original
    2-iteration loop writes `7` to BOTH `arr[0]` and `arr[1]`. Store sinking drops the
    intermediate write to `arr[0]` and only flushes `7` at exit (to `arr[2]`), leaving
    `arr[0] = 0`! -/
theorem neg_non_invariant_target_unsound :
    let tgt : AccessExpr := .arrElem 0 0 1 8
    let loc0 : Loc := ⟨0, 0⟩
    let accReg : Reg := 10
    let body : Body :=
      [ .store tgt (.lit 7)
      , .assign 1 (.add (.var 1) (.lit 1))
      ]
    let s0 : State :=
      { regs := fun _ => 0
      , heap := fun _ => 0 }
    (evalCountedLoop body 2 s0).heap loc0 = 7 ∧
    (runPromotedCountedLoop tgt accReg body 2 s0).heap loc0 = 0 ∧
    (runPromotedCountedLoop tgt accReg body 2 s0).heap ≠
      (evalCountedLoop body 2 s0).heap := by
  intro tgt loc0 accReg body s0
  have hOrig : (evalCountedLoop body 2 s0).heap loc0 = 7 := by
    simp [evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateReg, updateHeap, body, tgt, loc0, s0]
  have hProm : (runPromotedCountedLoop tgt accReg body 2 s0).heap loc0 = 0 := by
    simp [runPromotedCountedLoop, hoistLoad, sinkStore, promoteBody, promoteStmt,
          aliasCheck, evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateReg, updateHeap, body, tgt, loc0, accReg, s0]
  refine ⟨hOrig, hProm, ?_⟩
  intro hEq
  have hAt := congrFun hEq loc0
  rw [hProm, hOrig] at hAt
  cases hAt

/-- **Negative Control 4 (Non-Fresh Accumulator Register Corrupts Live Register State)**:
    When `accReg = 1` collides with a register `r1` read by the loop body (`tgt := r1`),
    hoisting `tgt` (initially `0`) into `r1` clobbers `r1`'s initial value `42`, so the
    promoted loop stores `0` instead of `42`! -/
theorem neg_non_fresh_acc_reg_unsound :
    let tgt : AccessExpr := .field 0 0
    let tgtLoc : Loc := ⟨0, 0⟩
    let accReg : Reg := 1  -- COLLIDES with live register r1!
    let body : Body :=
      [ .store tgt (.var 1) ]
    let s0 : State :=
      { regs := fun r => if r = 1 then 42 else 0
      , heap := fun _ => 0 }
    (evalCountedLoop body 1 s0).heap tgtLoc = 42 ∧
    (runPromotedCountedLoop tgt accReg body 1 s0).heap tgtLoc = 0 ∧
    (runPromotedCountedLoop tgt accReg body 1 s0).heap ≠
      (evalCountedLoop body 1 s0).heap := by
  intro tgt tgtLoc accReg body s0
  have hOrig : (evalCountedLoop body 1 s0).heap tgtLoc = 42 := by
    simp [evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateHeap, body, tgt, tgtLoc, s0]
  have hProm : (runPromotedCountedLoop tgt accReg body 1 s0).heap tgtLoc = 0 := by
    simp [runPromotedCountedLoop, hoistLoad, sinkStore, promoteBody, promoteStmt,
          aliasCheck, evalCountedLoop, evalBody, evalStmt, evalExpr, evalAccess,
          updateReg, updateHeap, body, tgt, tgtLoc, accReg, s0]
  refine ⟨hOrig, hProm, ?_⟩
  intro hEq
  have hAt := congrFun hEq tgtLoc
  rw [hProm, hOrig] at hAt
  cases hAt

/-- Checked memory outcome distinguishing successful execution from a `.rodata` write fault. -/
inductive CheckedOutcome where
  | ok (s : State)
  | trapRodata

/-- Checked exit store sink that traps if `tgt` resides in read-only memory (`isRodata`). -/
def sinkStoreChecked (isRodata : Loc → Bool) (tgt : AccessExpr) (accReg : Reg)
    (s : State) : CheckedOutcome :=
  let loc := evalAccess s.regs tgt
  if isRodata loc then
    .trapRodata
  else
    .ok { s with heap := updateHeap s.heap loc (s.regs accReg) }

/-- **Negative Control 5 (Zero-Trip Loop Unconditional Sink into `.rodata` Traps)**:
    On a zero-trip loop (`n = 0`), the original loop executes zero stores and succeeds
    even if `tgt` points to read-only memory (`.rodata`). Unconditionally sinking a
    store to the exit block introduces a spurious `.trapRodata` fault!
    (This justifies `ir_opt_store_sink.zed`'s fail-closed exclusion of `#rodata_*` bases.) -/
theorem neg_zero_trip_rodata_trap :
    let tgt : AccessExpr := .field 0 0
    let isRodata : Loc → Bool := fun l => l == ⟨0, 0⟩
    let accReg : Reg := 10
    let s0 : State := { regs := fun _ => 0, heap := fun _ => 5 }
    let origZeroTrip : CheckedOutcome := .ok s0
    let promZeroTrip : CheckedOutcome := sinkStoreChecked isRodata tgt accReg (hoistLoad tgt accReg s0)
    promZeroTrip = .trapRodata ∧ promZeroTrip ≠ origZeroTrip := by
  intro tgt isRodata accReg s0 origZeroTrip promZeroTrip
  have hTrap : promZeroTrip = .trapRodata := by
    simp [promZeroTrip, sinkStoreChecked, evalAccess, isRodata, tgt]
  refine ⟨hTrap, ?_⟩
  rw [hTrap]
  intro hEq
  simp [origZeroTrip] at hEq

end ZedVerify.StoreSinkAliasSound
