/-
  Zero-Trust Lean 4 Formal Soundness Proof:
  Perceus Escape Analysis & Stack-Frame `sret` Elision for Non-Escaping
  Small Structs and Fixed Arrays (`verify/lean/W102_PerceusSretStackElision.lean`)
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W102_PerceusSretStackElision.lean
-/
namespace ZedVerify.W102PerceusSretStackElision

/-! ## Part 1: Aggregate Kinds, `sret` Size Bounds & Frame IR -/
abbrev RegId := Nat
abbrev SlotId := Nat
abbrev FieldIdx := Nat
abbrev Val := Int
def SRET_MAX_FIELDS : Nat := 16
def SRET_FIELD_BYTES : Nat := 8
def SRET_MAX_BYTES : Nat := SRET_MAX_FIELDS * SRET_FIELD_BYTES
/-- Frame-local aggregate kinds eligible for Perceus stack-frame `sret` elision. -/
inductive AggKind where
  | smallStruct (numFields : Nat)
  | smallArray (len : Nat)
  deriving DecidableEq, Repr
def AggKind.fieldCount : AggKind → Nat | .smallStruct n => n | .smallArray n => n
def AggKind.byteSize (k : AggKind) : Nat := k.fieldCount * SRET_FIELD_BYTES
/-- `sret` eligibility: non-empty aggregate fitting within the 128-byte stack-frame limit. -/
def AggKind.fitsSret (k : AggKind) : Prop :=
  0 < k.fieldCount ∧ k.fieldCount ≤ SRET_MAX_FIELDS ∧ k.byteSize ≤ SRET_MAX_BYTES
def AggKind.fitsSretBool (k : AggKind) : Bool :=
  decide (0 < k.fieldCount) && decide (k.fieldCount ≤ SRET_MAX_FIELDS)
theorem AggKind.fitsSret_iff_bool (k : AggKind) : k.fitsSret ↔ k.fitsSretBool = true := by
  unfold AggKind.fitsSret AggKind.fitsSretBool AggKind.byteSize
  unfold SRET_MAX_BYTES SRET_MAX_FIELDS SRET_FIELD_BYTES
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
theorem sret_size_bound_sound (k : AggKind) (h : k.fitsSret) :
    SRET_FIELD_BYTES ≤ k.byteSize ∧ k.byteSize ≤ SRET_MAX_BYTES := by
  unfold AggKind.fitsSret AggKind.byteSize SRET_MAX_BYTES SRET_MAX_FIELDS SRET_FIELD_BYTES at *; omega
/-- Frame IR supporting Perceus heap-RC ops, stack-frame `sret` ops, scalar ops,
    escape edges, and observable outputs. -/
inductive Instr where
  | const (dst : RegId) (v : Val)
  | add (dst a b : RegId)
  | alloc (dst : RegId) (kind : AggKind) (init : List Val)
  | loadField (dst src : RegId) (idx : FieldIdx)
  | storeField (obj : RegId) (idx : FieldIdx) (valReg : RegId)
  | dup (obj : RegId)
  | drop (obj : RegId)
  | escapeStore (obj : RegId)
  | sretWrite (obj : RegId)
  | emit (r : RegId)
  | sretAlloc (dst : RegId) (kind : AggKind) (init : List Val)
  | sretLoad (dst : RegId) (idx : FieldIdx)
  | sretStore (idx : FieldIdx) (valReg : RegId)
  | sretCommit
  | nop
  deriving DecidableEq, Repr

/-! ## Part 2: Operational Semantics (Heap-RC + Stack-Frame `sret`) -/
inductive HeapObj where
  | live (rc : Nat) (fields : List Val)
  | freed
  deriving DecidableEq, Repr
structure MachineState where
  regs : RegId → Val
  ptrs : RegId → Option SlotId
  heap : SlotId → Option HeapObj
  nextSlot : SlotId
  stackSlot : Option (List Val)
  escaped : List SlotId
  trace : List Val
  sretOut : Option (List Val)
  rcOps : Nat
  heapAllocs : Nat
  heapFrees : Nat
def emptyState : MachineState :=
  { regs := fun _ => 0, ptrs := fun _ => none, heap := fun _ => none,
    nextSlot := 0, stackSlot := none, escaped := [], trace := [],
    sretOut := none, rcOps := 0, heapAllocs := 0, heapFrees := 0 }
def updateFn [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β := fun x => if x = k then v else f x
@[simp] theorem updateFn_same [DecidableEq α] (f : α → β) (k : α) (v : β) : updateFn f k v k = v := by simp [updateFn]
@[simp] theorem updateFn_ne [DecidableEq α] (f : α → β) (k x : α) (v : β) (h : x ≠ k) : updateFn f k v x = f x := by simp [updateFn, h]
def readField (fields : List Val) (idx : FieldIdx) : Val :=
  match fields[idx]? with | some v => v | none => 0
def step (st : MachineState) : Instr → MachineState
  | .const dst v => { st with regs := updateFn st.regs dst v }
  | .add dst a b => { st with regs := updateFn st.regs dst (st.regs a + st.regs b) }
  | .alloc dst _ init =>
      let sid := st.nextSlot
      { st with ptrs := updateFn st.ptrs dst (some sid), heap := updateFn st.heap sid (some (.live 1 init)),
                nextSlot := sid + 1, rcOps := st.rcOps + 1, heapAllocs := st.heapAllocs + 1 }
  | .loadField dst src idx =>
      match st.ptrs src with
      | some sid => match st.heap sid with
        | some (.live _ fields) => { st with regs := updateFn st.regs dst (readField fields idx) }
        | _ => st
      | none => st
  | .storeField obj idx valReg =>
      match st.ptrs obj with
      | some sid => match st.heap sid with
        | some (.live rc fields) =>
            { st with heap := updateFn st.heap sid (some (.live rc (fields.set idx (st.regs valReg)))) }
        | _ => st
      | none => st
  | .dup obj =>
      match st.ptrs obj with
      | some sid => match st.heap sid with
        | some (.live rc fields) =>
            { st with heap := updateFn st.heap sid (some (.live (rc + 1) fields)), rcOps := st.rcOps + 1 }
        | _ => st
      | none => st
  | .drop obj =>
      match st.ptrs obj with
      | some sid => match st.heap sid with
        | some (.live rc fields) =>
            if rc ≤ 1 then
              { st with heap := updateFn st.heap sid (some .freed), rcOps := st.rcOps + 1, heapFrees := st.heapFrees + 1 }
            else
              { st with heap := updateFn st.heap sid (some (.live (rc - 1) fields)), rcOps := st.rcOps + 1 }
        | _ => st
      | none => st
  | .escapeStore obj =>
      match st.ptrs obj with | some sid => { st with escaped := st.escaped ++ [sid] } | none => st
  | .sretWrite obj =>
      match st.ptrs obj with
      | some sid => match st.heap sid with | some (.live _ fields) => { st with sretOut := some fields } | _ => st
      | none => st
  | .emit r => { st with trace := st.trace ++ [st.regs r] }
  | .sretAlloc _ _ init => { st with stackSlot := some init }
  | .sretLoad dst idx =>
      match st.stackSlot with | some fields => { st with regs := updateFn st.regs dst (readField fields idx) } | none => st
  | .sretStore idx valReg =>
      match st.stackSlot with | some fields => { st with stackSlot := some (fields.set idx (st.regs valReg)) } | none => st
  | .sretCommit => match st.stackSlot with | some fields => { st with sretOut := some fields } | none => st
  | .nop => st
def exec (prog : List Instr) (st : MachineState) : MachineState := prog.foldl step st
theorem exec_nil (st : MachineState) : exec [] st = st := rfl
theorem exec_cons (i : Instr) (is : List Instr) (st : MachineState) : exec (i :: is) st = exec is (step st i) := rfl
theorem exec_append (p1 p2 : List Instr) (st : MachineState) : exec (p1 ++ p2) st = exec p2 (exec p1 st) := by
  induction p1 generalizing st with | nil => rfl | cons i is ih => exact ih (step st i)

/-! ## Part 3: Perceus Escape Analysis (`non_escaping`) & `sret` Elision Pass -/
/-- Static escape-analysis predicate for a body instruction with respect to target `x`. -/
def instrNonEscaping (x : RegId) : Instr → Prop
  | .const _ _ | .add _ _ _ | .loadField _ _ _ | .storeField _ _ _ | .sretWrite _ | .emit _ | .nop => True
  | .alloc dst _ _ => dst ≠ x
  | .dup obj | .drop obj | .escapeStore obj => obj ≠ x
  | .sretAlloc _ _ _ | .sretLoad _ _ | .sretStore _ _ | .sretCommit => False
def bodyNonEscaping (x : RegId) (body : List Instr) : Prop := ∀ i, i ∈ body → instrNonEscaping x i
/-- Stronger predicate for a purely frame-local body (no background heap RC ops on `y ≠ x`). -/
def instrNoBgHeapRc (x : RegId) : Instr → Prop
  | .const _ _ | .add _ _ _ | .emit _ | .nop => True
  | .loadField _ src _ => src = x
  | .storeField obj _ _ | .sretWrite obj => obj = x
  | .alloc _ _ _ | .dup _ | .drop _ | .escapeStore _
  | .sretAlloc _ _ _ | .sretLoad _ _ | .sretStore _ _ | .sretCommit => False
def bodyNoBgHeapRc (x : RegId) (body : List Instr) : Prop := ∀ i, i ∈ body → instrNoBgHeapRc x i
theorem bodyNoBgHeapRc_implies_nonEscaping {x : RegId} {body : List Instr}
    (h : bodyNoBgHeapRc x body) : bodyNonEscaping x body := by
  intro i hi; have h0 := h i hi; cases i <;> simp_all [instrNoBgHeapRc, instrNonEscaping]
/-- Perceus stack-frame `sret` elision rewrite for a single instruction targeting `x`. -/
def elideInstr (x : RegId) : Instr → Instr
  | .alloc dst kind init => if dst = x then .sretAlloc dst kind init else .alloc dst kind init
  | .loadField dst src idx => if src = x then .sretLoad dst idx else .loadField dst src idx
  | .storeField obj idx valReg => if obj = x then .sretStore idx valReg else .storeField obj idx valReg
  | .sretWrite obj => if obj = x then .sretCommit else .sretWrite obj
  | .drop obj => if obj = x then .nop else .drop obj
  | i => i
def elideProgram (x : RegId) (prog : List Instr) : List Instr := prog.map (elideInstr x)

/-! ## Part 4: Slot-Bijection Simulation Relation & Lockstep Proof -/
/-- Order-preserving injection mapping stack-elided heap slots into heap-RC slots,
    skipping the single elided heap slot `slot`. -/
def shift (slot j : Nat) : Nat := if j < slot then j else j + 1
theorem shift_ne_slot (slot j : Nat) : shift slot j ≠ slot := by
  unfold shift; split <;> omega
theorem shift_injective (slot a b : Nat) (h : shift slot a = shift slot b) : a = b := by
  unfold shift at h; split at h <;> split at h <;> omega
theorem shift_of_ge (slot j : Nat) (h : slot ≤ j) : shift slot j = j + 1 := by
  have hnot : ¬ j < slot := by omega
  simp [shift, hnot]
theorem shift_of_lt (slot j : Nat) (h : j < slot) : shift slot j = j := by simp [shift, h]
structure ValidInitState (st : MachineState) : Prop where
  ptrsLt : ∀ r sid, st.ptrs r = some sid → sid < st.nextSlot
  escapedLt : ∀ sid, sid ∈ st.escaped → sid < st.nextSlot
  heapFresh : ∀ j, st.nextSlot ≤ j → st.heap j = none
  stackEmpty : st.stackSlot = none
theorem emptyState_valid : ValidInitState emptyState where
  ptrsLt := by intro _ _ h; cases h
  escapedLt := by intro _ h; cases h
  heapFresh := by intro _ _; rfl
  stackEmpty := rfl
/-- Lockstep simulation relation between Heap-RC state `hSt` and Stack-Frame `sret` state `sSt`. -/
structure SimRel (x : RegId) (slot : SlotId) (hSt sSt : MachineState) : Prop where
  regsEq : hSt.regs = sSt.regs
  traceEq : hSt.trace = sSt.trace
  sretOutEq : hSt.sretOut = sSt.sretOut
  slotLeNext : slot ≤ sSt.nextSlot
  nextSlotEq : hSt.nextSlot = sSt.nextSlot + 1
  xPtrHeap : hSt.ptrs x = some slot
  ptrsMap : ∀ r, r ≠ x → hSt.ptrs r = (sSt.ptrs r).map (shift slot)
  sPtrsLt : ∀ r sid, sSt.ptrs r = some sid → sid < sSt.nextSlot
  targetLive : ∃ fields, hSt.heap slot = some (.live 1 fields) ∧ sSt.stackSlot = some fields
  heapMap : ∀ j, sSt.heap j = hSt.heap (shift slot j)
  escapedMap : hSt.escaped = sSt.escaped.map (shift slot)
  rcOpsRel : hSt.rcOps = sSt.rcOps + 1
  heapAllocsRel : hSt.heapAllocs = sSt.heapAllocs + 1
  heapFreesRel : hSt.heapFrees = sSt.heapFrees
private theorem sim_update_bg_heap {x : RegId} {slot sid : Nat} {hSt sSt : MachineState}
    {obj : Option HeapObj} (hsim : SimRel x slot hSt sSt) {dRc dFree : Nat} :
    SimRel x slot
      { hSt with heap := updateFn hSt.heap (shift slot sid) obj, rcOps := hSt.rcOps + dRc, heapFrees := hSt.heapFrees + dFree }
      { sSt with heap := updateFn sSt.heap sid obj, rcOps := sSt.rcOps + dRc, heapFrees := sSt.heapFrees + dFree } := by
  obtain ⟨fields, hHeapSlot, hStackSlot⟩ := hsim.targetLive
  refine
    { hsim with
      targetLive := ⟨fields, by dsimp only; rw [updateFn_ne _ _ _ _ (Ne.symm (shift_ne_slot slot sid))]; exact hHeapSlot, hStackSlot⟩
      heapMap := fun j => by
        dsimp only; by_cases hjs : j = sid
        · subst hjs; simp
        · have hshne : shift slot j ≠ shift slot sid := fun heq => hjs (shift_injective slot j sid heq)
          rw [updateFn_ne _ _ _ _ hjs, updateFn_ne _ _ _ _ hshne]; exact hsim.heapMap j
      rcOpsRel := by dsimp only; have := hsim.rcOpsRel; omega
      heapFreesRel := by dsimp only; have := hsim.heapFreesRel; omega }
/-- Step 0: Allocating `x` on the heap vs. in the stack-frame `sret` slot establishes `SimRel`. -/
theorem alloc_establishes_sim (x : RegId) (kind : AggKind) (init : List Val)
    (st0 : MachineState) (hvalid : ValidInitState st0) :
    SimRel x st0.nextSlot (step st0 (.alloc x kind init)) (step st0 (.sretAlloc x kind init)) := by
  simp only [step]
  refine
    { regsEq := rfl, traceEq := rfl, sretOutEq := rfl, slotLeNext := Nat.le_refl _, nextSlotEq := rfl,
      xPtrHeap := by simp, sPtrsLt := hvalid.ptrsLt, targetLive := ⟨init, by simp, rfl⟩,
      rcOpsRel := rfl, heapAllocsRel := rfl, heapFreesRel := rfl,
      ptrsMap := fun r hne => by
        dsimp only; rw [updateFn_ne _ _ _ _ hne]
        cases hpr : st0.ptrs r with
        | none => rfl
        | some sid => simp [shift_of_lt _ _ (hvalid.ptrsLt r sid hpr)]
      heapMap := fun j => by
        dsimp only; rw [updateFn_ne _ _ _ _ (shift_ne_slot st0.nextSlot j)]
        by_cases hlt : j < st0.nextSlot
        · rw [shift_of_lt _ _ hlt]
        · have hge : st0.nextSlot ≤ j := Nat.le_of_not_lt hlt
          rw [shift_of_ge _ _ hge, hvalid.heapFresh j hge, hvalid.heapFresh (j + 1) (Nat.le_succ_of_le hge)]
      escapedMap := by
        have hmap : ∀ es : List SlotId, (∀ sid, sid ∈ es → sid < st0.nextSlot) → es = es.map (shift st0.nextSlot) := by
          intro es hes; induction es with
          | nil => rfl
          | cons a as ih => simp [shift_of_lt _ _ (hes a (by simp)), ← ih (fun s hs => hes s (by simp [hs]))]
        exact hmap st0.escaped hvalid.escapedLt }
/-- Single-step lockstep simulation for every `non_escaping` body instruction. -/
theorem step_sim_preservation (x : RegId) (slot : SlotId) (hSt sSt : MachineState)
    (i : Instr) (hsim : SimRel x slot hSt sSt) (hne : instrNonEscaping x i) :
    SimRel x slot (step hSt i) (step sSt (elideInstr x i)) := by
  obtain ⟨fields, hHeapSlot, hStackSlot⟩ := hsim.targetLive
  cases i with
  | const _ _ | add _ _ _ => simp only [elideInstr, step]; exact { hsim with regsEq := by rw [hsim.regsEq] }
  | alloc dst kind init =>
      have hdx : dst ≠ x := hne
      have hshiftNew : shift slot sSt.nextSlot = hSt.nextSlot := by rw [shift_of_ge _ _ hsim.slotLeNext, hsim.nextSlotEq]
      simp only [elideInstr, hdx, ↓reduceIte, step]
      refine
        { hsim with
          slotLeNext := Nat.le_succ_of_le hsim.slotLeNext, nextSlotEq := congrArg (· + 1) hsim.nextSlotEq,
          xPtrHeap := by dsimp only; rw [updateFn_ne _ _ _ _ (Ne.symm hdx)]; exact hsim.xPtrHeap,
          ptrsMap := fun r hrx => by
            dsimp only; by_cases hrd : r = dst
            · subst hrd; simp [hshiftNew]
            · rw [updateFn_ne _ _ _ _ hrd, updateFn_ne _ _ _ _ hrd]; exact hsim.ptrsMap r hrx
          sPtrsLt := fun r sid hpr => by
            dsimp only at hpr ⊢; by_cases hrd : r = dst
            · subst hrd; simp at hpr; subst hpr; exact Nat.lt_succ_self _
            · rw [updateFn_ne _ _ _ _ hrd] at hpr; exact Nat.lt_succ_of_lt (hsim.sPtrsLt r sid hpr)
          targetLive := ⟨fields, by
            dsimp only
            have hns : slot ≠ hSt.nextSlot := Nat.ne_of_lt (by rw [hsim.nextSlotEq]; exact Nat.lt_succ_of_le hsim.slotLeNext)
            rw [updateFn_ne _ _ _ _ hns]; exact hHeapSlot, hStackSlot⟩
          heapMap := fun j => by
            dsimp only; by_cases hjn : j = sSt.nextSlot
            · subst hjn; simp [hshiftNew]
            · have hshne : shift slot j ≠ hSt.nextSlot := fun heq => hjn (shift_injective slot j sSt.nextSlot (heq.trans hshiftNew.symm))
              rw [updateFn_ne _ _ _ _ hjn, updateFn_ne _ _ _ _ hshne]; exact hsim.heapMap j
          rcOpsRel := congrArg (· + 1) hsim.rcOpsRel, heapAllocsRel := congrArg (· + 1) hsim.heapAllocsRel }
  | loadField dst src idx =>
      by_cases hsx : src = x
      · subst hsx; simp only [elideInstr, ↓reduceIte, step, hsim.xPtrHeap, hHeapSlot, hStackSlot]
        exact { hsim with regsEq := by rw [hsim.regsEq], targetLive := ⟨fields, hHeapSlot, rfl⟩ }
      · simp only [elideInstr, hsx, ↓reduceIte, step, hsim.ptrsMap src hsx]
        cases sSt.ptrs src with
        | none => exact hsim
        | some sid =>
            simp only [Option.map_some, ← hsim.heapMap sid]
            cases sSt.heap sid with
            | none => exact hsim
            | some o => cases o with | freed => exact hsim | live _ _ => exact { hsim with regsEq := by rw [hsim.regsEq] }
  | storeField obj idx valReg =>
      by_cases hox : obj = x
      · subst hox
        have hreg : hSt.regs valReg = sSt.regs valReg := congrFun hsim.regsEq valReg
        simp only [elideInstr, ↓reduceIte, step, hsim.xPtrHeap, hHeapSlot, hStackSlot, hreg]
        exact { hsim with targetLive := ⟨fields.set idx (sSt.regs valReg), by simp, rfl⟩,
                          heapMap := fun j => by dsimp only; rw [updateFn_ne _ _ _ _ (shift_ne_slot slot j)]; exact hsim.heapMap j }
      · simp only [elideInstr, hox, ↓reduceIte, step, hsim.ptrsMap obj hox]
        cases sSt.ptrs obj with
        | none => exact hsim
        | some sid =>
            simp only [Option.map_some, ← hsim.heapMap sid]
            cases sSt.heap sid with
            | none => exact hsim
            | some o => cases o with
              | freed => exact hsim
              | live _ _ =>
                  have hreg : hSt.regs valReg = sSt.regs valReg := congrFun hsim.regsEq valReg
                  simp only [hreg]; exact sim_update_bg_heap hsim (dRc := 0) (dFree := 0)
  | dup obj =>
      simp only [elideInstr, step, hsim.ptrsMap obj hne]
      cases sSt.ptrs obj with
      | none => exact hsim
      | some sid =>
          simp only [Option.map_some, ← hsim.heapMap sid]
          cases sSt.heap sid with
          | none => exact hsim
          | some o => cases o with | freed => exact hsim | live _ _ => exact sim_update_bg_heap hsim (dRc := 1) (dFree := 0)
  | drop obj =>
      have hox : obj ≠ x := hne
      simp only [elideInstr, hox, ↓reduceIte, step, hsim.ptrsMap obj hox]
      cases sSt.ptrs obj with
      | none => exact hsim
      | some sid =>
          simp only [Option.map_some, ← hsim.heapMap sid]
          cases sSt.heap sid with
          | none => exact hsim
          | some o => cases o with
            | freed => exact hsim
            | live rc _ =>
                by_cases hrc : rc ≤ 1
                · simp only [hrc, ↓reduceIte]; exact sim_update_bg_heap hsim (dRc := 1) (dFree := 1)
                · simp only [hrc, ↓reduceIte]; exact sim_update_bg_heap hsim (dRc := 1) (dFree := 0)
  | escapeStore obj =>
      simp only [elideInstr, step, hsim.ptrsMap obj hne]
      cases sSt.ptrs obj with | none => exact hsim | some _ => exact { hsim with escapedMap := by simp [hsim.escapedMap] }
  | sretWrite obj =>
      by_cases hox : obj = x
      · subst hox; simp only [elideInstr, ↓reduceIte, step, hsim.xPtrHeap, hHeapSlot, hStackSlot]
        exact { hsim with sretOutEq := rfl, targetLive := ⟨fields, hHeapSlot, rfl⟩ }
      · simp only [elideInstr, hox, ↓reduceIte, step, hsim.ptrsMap obj hox]
        cases sSt.ptrs obj with
        | none => exact hsim
        | some sid =>
            simp only [Option.map_some, ← hsim.heapMap sid]
            cases sSt.heap sid with
            | none => exact hsim
            | some o => cases o with | freed => exact hsim | live _ _ => exact { hsim with sretOutEq := rfl }
  | emit _ => simp only [elideInstr, step]; exact { hsim with traceEq := by rw [hsim.traceEq, hsim.regsEq] }
  | sretAlloc _ _ _ | sretLoad _ _ | sretStore _ _ | sretCommit => exact False.elim hne
  | nop => exact hsim
/-- Multi-step induction over any `non_escaping` body. -/
theorem exec_body_sim_preservation (x : RegId) (slot : SlotId) (body : List Instr)
    (hSt sSt : MachineState) (hsim : SimRel x slot hSt sSt) (hbody : bodyNonEscaping x body) :
    SimRel x slot (exec body hSt) (exec (elideProgram x body) sSt) := by
  induction body generalizing hSt sSt with
  | nil => exact hsim
  | cons i is ih =>
      exact ih (step hSt i) (step sSt (elideInstr x i))
        (step_sim_preservation x slot hSt sSt i hsim (hbody i (by simp))) (fun j hj => hbody j (by simp [hj]))

/-! ## Part 5: Main Soundness Theorems & Zero-RC-Ops Proof -/
/-- Main Theorem 1: Converting a `non_escaping` heap-RC `alloc x ... ++ body ++ [drop x]`
    into stack-frame `sret` preserves full observational semantics (`regs`, `trace`, `sretOut`),
    frees `x` with zero leak on the heap-RC side, eliminates 1 heap allocation, and reduces
    Perceus RC operations by exactly 2. -/
theorem perceus_sret_stack_elision_sound
    (x : RegId) (kind : AggKind) (init : List Val) (body : List Instr)
    (st0 : MachineState) (hvalid : ValidInitState st0)
    (_hfits : kind.fitsSret) (hbody : bodyNonEscaping x body) :
    let srcProg := Instr.alloc x kind init :: body ++ [Instr.drop x]
    let hFinal := exec srcProg st0
    let sFinal := exec (elideProgram x srcProg) st0
    hFinal.regs = sFinal.regs ∧ hFinal.trace = sFinal.trace ∧
    hFinal.sretOut = sFinal.sretOut ∧ hFinal.escaped = sFinal.escaped.map (shift st0.nextSlot) ∧
    hFinal.heap st0.nextSlot = some .freed ∧ sFinal.rcOps + 2 = hFinal.rcOps ∧
    sFinal.heapAllocs + 1 = hFinal.heapAllocs ∧ sFinal.heapFrees + 1 = hFinal.heapFrees := by
  have hsim0 := alloc_establishes_sim x kind init st0 hvalid
  have hsim1 := exec_body_sim_preservation x st0.nextSlot body _ _ hsim0 hbody
  have hprog : elideProgram x (Instr.alloc x kind init :: body ++ [Instr.drop x]) =
      Instr.sretAlloc x kind init :: (elideProgram x body ++ [Instr.nop]) := by simp [elideProgram, elideInstr]
  dsimp only
  rw [hprog, exec_cons, exec_append, exec_cons, exec_nil, exec_cons, exec_append, exec_cons, exec_nil]
  generalize exec body (step st0 (.alloc x kind init)) = hMid at hsim1 ⊢
  generalize exec (elideProgram x body) (step st0 (.sretAlloc x kind init)) = sMid at hsim1 ⊢
  obtain ⟨fields, hHeapSlot, _⟩ := hsim1.targetLive
  simp only [step, hsim1.xPtrHeap, hHeapSlot, Nat.le_refl, ↓reduceIte, updateFn_same]
  refine ⟨hsim1.regsEq, hsim1.traceEq, hsim1.sretOutEq, hsim1.escapedMap, trivial, ?_, ?_, ?_⟩
  · have := hsim1.rcOpsRel; omega
  · have := hsim1.heapAllocsRel; omega
  · have := hsim1.heapFreesRel; omega
theorem step_elided_zero_rc (x : RegId) (st : MachineState) (i : Instr) (h : instrNoBgHeapRc x i) :
    (step st (elideInstr x i)).rcOps = st.rcOps ∧ (step st (elideInstr x i)).heapAllocs = st.heapAllocs := by
  cases i with
  | const _ _ | add _ _ _ | emit _ | nop => simp [elideInstr, step]
  | loadField _ src _ => have hsx : src = x := h; subst hsx; cases hss : st.stackSlot <;> simp [elideInstr, step, hss]
  | storeField obj _ _ | sretWrite obj =>
      have hox : obj = x := h; subst hox; cases hss : st.stackSlot <;> simp [elideInstr, step, hss]
  | alloc _ _ _ | dup _ | drop _ | escapeStore _
  | sretAlloc _ _ _ | sretLoad _ _ | sretStore _ _ | sretCommit => exact False.elim h
theorem exec_elided_body_zero_rc (x : RegId) (body : List Instr) (st : MachineState) (hbody : bodyNoBgHeapRc x body) :
    (exec (elideProgram x body) st).rcOps = st.rcOps ∧ (exec (elideProgram x body) st).heapAllocs = st.heapAllocs := by
  induction body generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons i is ih =>
      have hi := step_elided_zero_rc x st i (hbody i (by simp))
      have his := ih (step st (elideInstr x i)) (fun j hj => hbody j (by simp [hj]))
      exact ⟨his.1.trans hi.1, his.2.trans hi.2⟩
/-- Main Theorem 2: For any frame-local `non_escaping` small struct/array whose body uses only
    scalar ops and the target aggregate, stack-frame `sret` elision preserves full observational
    semantics while reducing Perceus RC operations from 2 to **0** and heap allocations to **0**. -/
theorem perceus_sret_zero_rc_ops
    (x : RegId) (kind : AggKind) (init : List Val) (body : List Instr)
    (hfits : kind.fitsSret) (hbody : bodyNoBgHeapRc x body) :
    let srcProg := Instr.alloc x kind init :: body ++ [Instr.drop x]
    let hFinal := exec srcProg emptyState
    let sFinal := exec (elideProgram x srcProg) emptyState
    hFinal.regs = sFinal.regs ∧ hFinal.trace = sFinal.trace ∧ hFinal.sretOut = sFinal.sretOut ∧
    sFinal.rcOps = 0 ∧ sFinal.heapAllocs = 0 ∧ hFinal.rcOps = 2 ∧ hFinal.heapAllocs = 1 := by
  have hmain := perceus_sret_stack_elision_sound x kind init body emptyState
    emptyState_valid hfits (bodyNoBgHeapRc_implies_nonEscaping hbody)
  have hprog : elideProgram x (Instr.alloc x kind init :: body ++ [Instr.drop x]) =
      Instr.sretAlloc x kind init :: (elideProgram x body ++ [Instr.nop]) := by simp [elideProgram, elideInstr]
  have hzero := exec_elided_body_zero_rc x body (step emptyState (.sretAlloc x kind init)) hbody
  have hsRc : (exec (elideProgram x (Instr.alloc x kind init :: body ++ [Instr.drop x])) emptyState).rcOps = 0 := by
    rw [hprog, exec_cons, exec_append, exec_cons, exec_nil]; simpa [step, emptyState] using hzero.1
  have hsAlloc : (exec (elideProgram x (Instr.alloc x kind init :: body ++ [Instr.drop x])) emptyState).heapAllocs = 0 := by
    rw [hprog, exec_cons, exec_append, exec_cons, exec_nil]; simpa [step, emptyState] using hzero.2
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hsRc, hsAlloc, ?_, ?_⟩
  · have := hmain.2.2.2.2.2.1; omega
  · have := hmain.2.2.2.2.2.2.1; omega

/-! ## Part 6: Fail-Closed Negative Counterexample & Concrete Kernel Witnesses -/
/-- Negative witness: violating `non_escaping` (`escapeStore 0`) causes naive `sret` elision
    to diverge in observable escaped heap slots (`[0]` vs `[]`), proving `non_escaping` is necessary. -/
theorem escaping_elision_unsound_witness :
    let badProg : List Instr := [.alloc 0 (.smallStruct 2) [10, 20], .escapeStore 0, .drop 0]
    (exec badProg emptyState).escaped ≠ (exec (elideProgram 0 badProg) emptyState).escaped := by decide
/-- Concrete witness 1: 3-field small struct (`24` bytes ≤ `128` bytes), mutated in-place,
    emitted, and returned via caller `sret` with 0 RC ops and 0 heap allocations. -/
theorem example_small_struct_sret_elision :
    let prog : List Instr :=
      [ .alloc 0 (.smallStruct 3) [10, 20, 30], .loadField 1 0 0, .loadField 2 0 1,
        .add 3 1 2, .storeField 0 2 3, .loadField 4 0 2, .emit 4, .sretWrite 0, .drop 0 ]
    let hFinal := exec prog emptyState
    let sFinal := exec (elideProgram 0 prog) emptyState
    hFinal.trace = [30] ∧ sFinal.trace = [30] ∧ hFinal.sretOut = some [10, 20, 30] ∧
    sFinal.sretOut = some [10, 20, 30] ∧ hFinal.rcOps = 2 ∧ sFinal.rcOps = 0 ∧ sFinal.heapAllocs = 0 := by decide
/-- Concrete witness 2: 4-element small fixed array (`32` bytes ≤ `128` bytes),
    updated and returned via `sret` with 0 RC ops and 0 heap allocations. -/
theorem example_small_array_sret_elision :
    let prog : List Instr :=
      [ .alloc 0 (.smallArray 4) [1, 2, 3, 4], .const 1 99, .storeField 0 1 1,
        .loadField 2 0 1, .emit 2, .sretWrite 0, .drop 0 ]
    let hFinal := exec prog emptyState
    let sFinal := exec (elideProgram 0 prog) emptyState
    hFinal.trace = [99] ∧ sFinal.trace = [99] ∧ hFinal.sretOut = some [1, 99, 3, 4] ∧
    sFinal.sretOut = some [1, 99, 3, 4] ∧ hFinal.rcOps = 2 ∧ sFinal.rcOps = 0 ∧ sFinal.heapAllocs = 0 := by decide

end ZedVerify.W102PerceusSretStackElision
