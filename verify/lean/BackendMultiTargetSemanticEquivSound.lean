/-
  BackendMultiTargetSemanticEquivSound.lean
  Cross-Target 4-Way Semantic Equivalence (x86-64, ARM64, RISC-V 64, WASM32).
  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Unified Low-ZIR abstract machine: virtual registers, Perceus reference-counted heap
       (`alloc`, `rc .inc`, `rc .dec`, bounds-checked `load`/`store`), arithmetic (`add`, `sub`,
       `mul`), checked signed division (`sdiv`), comparisons (`cmpLt`), control flow (`jmp`,
       `brNz`, `halt`), observable I/O trace, and deterministic traps (`divByZero`, `oobAccess`,
       `useAfterFree`, `doubleFree`, `invalidAddr`).
    2. Perceus heap RC accounting: `liveCount`, `totalRc`, delta laws for `alloc`/`rcInc`/
       `rcDec`/`store`, and zero-leak equivalence (`totalRc = 0 ↔ liveCount = 0`).
    3. Four architecturally distinct target abstract machines and lowering passes:
       - x86-64: 2-address destructive scratch (`R11`) ALU + condition flags (`CMP`/`SETL`).
       - ARM64 (AArch64): 3-address load/store RISC + `NZCV` flags (`SUBS`/`CSET`) + `CBZ` guard.
       - RISC-V 64 (RV64I): flagless 3-address RISC (`SLT`/`BNE`) with hardwired-zero `x0`
         (ZIR register `r` lowered to `r + 1`) + `BEQZ` div guard.
       - WASM32: stack-based VM (`stack` + `locals`) with empty-stack boundary invariant.
    4. Generic lockstep simulation theorem + per-target step simulations yielding 4-way
       observational equivalence, identical trap semantics, fuel monotonicity, and 0-leak
       heap termination preservation across all 4 targets.
    5. Concrete end-to-end Perceus lifecycle proof and negative-control counterexamples.
-/

namespace BackendMultiTargetSemanticEquivSound

/-! ## 1. Common Semantic Domain, Perceus Heap, and Trap Semantics -/

inductive TrapKind where
  | divByZero | oobAccess | useAfterFree | doubleFree | invalidAddr
  deriving DecidableEq, Repr
inductive BinOp where
  | add | sub | mul
  deriving DecidableEq, Repr
def BinOp.eval : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
inductive RcOp where
  | inc | dec
  deriving DecidableEq, Repr
structure HeapBlock where
  id : Nat
  elems : List Int
  rc : Nat
  deriving DecidableEq, Repr
structure Heap where
  nextId : Nat
  blocks : List HeapBlock
  deriving DecidableEq, Repr

namespace Heap
def empty : Heap := ⟨0, []⟩
def liveCountBlocks : List HeapBlock → Nat
  | [] => 0
  | b :: rest => (if b.rc > 0 then 1 else 0) + liveCountBlocks rest
def totalRcBlocks : List HeapBlock → Nat
  | [] => 0
  | b :: rest => b.rc + totalRcBlocks rest
def liveCount (h : Heap) : Nat := liveCountBlocks h.blocks
def totalRc (h : Heap) : Nat := totalRcBlocks h.blocks
def alloc (h : Heap) (len : Nat) (initVal : Int) : Nat × Heap :=
  (h.nextId, ⟨h.nextId + 1, ⟨h.nextId, List.replicate len initVal, 1⟩ :: h.blocks⟩)
def rcBlocks (op : RcOp) (ptr : Nat) : List HeapBlock → Except TrapKind (List HeapBlock)
  | [] => .error .invalidAddr
  | b :: rest =>
    if b.id == ptr then
      match op with
      | .inc => if b.rc == 0 then .error .useAfterFree else .ok ({ b with rc := b.rc + 1 } :: rest)
      | .dec => if b.rc == 0 then .error .doubleFree else .ok ({ b with rc := b.rc - 1 } :: rest)
    else (rcBlocks op ptr rest).map (b :: ·)
def applyRc (h : Heap) (op : RcOp) (ptr : Nat) : Except TrapKind Heap :=
  (rcBlocks op ptr h.blocks).map fun bs => { h with blocks := bs }
def loadBlocks (ptr : Nat) (idx : Int) : List HeapBlock → Except TrapKind Int
  | [] => .error .invalidAddr
  | b :: rest =>
    if b.id == ptr then
      if b.rc == 0 then .error .useAfterFree
      else if idx < 0 then .error .oobAccess
      else match b.elems[idx.toNat]? with | some v => .ok v | none => .error .oobAccess
    else loadBlocks ptr idx rest
def load (h : Heap) (ptr : Nat) (idx : Int) : Except TrapKind Int := loadBlocks ptr idx h.blocks
def storeBlocks (ptr : Nat) (idx : Int) (v : Int) : List HeapBlock → Except TrapKind (List HeapBlock)
  | [] => .error .invalidAddr
  | b :: rest =>
    if b.id == ptr then
      if b.rc == 0 then .error .useAfterFree
      else if idx < 0 then .error .oobAccess
      else if idx.toNat < b.elems.length then .ok ({ b with elems := b.elems.set idx.toNat v } :: rest)
      else .error .oobAccess
    else (storeBlocks ptr idx v rest).map (b :: ·)
def store (h : Heap) (ptr : Nat) (idx : Int) (v : Int) : Except TrapKind Heap :=
  (storeBlocks ptr idx v h.blocks).map fun bs => { h with blocks := bs }
private theorem except_map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with | error _ => simp [Except.map] at h | ok a => simp [Except.map] at h; exact ⟨a, rfl, h⟩
theorem liveCountBlocks_le_totalRcBlocks (bs : List HeapBlock) :
    liveCountBlocks bs ≤ totalRcBlocks bs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b rest ih =>
    simp only [liveCountBlocks, totalRcBlocks]
    by_cases h : b.rc > 0 <;> simp only [h, ↓reduceIte] <;> omega
theorem liveCount_le_totalRc (h : Heap) : h.liveCount ≤ h.totalRc :=
  liveCountBlocks_le_totalRcBlocks h.blocks
theorem totalRcBlocks_zero_iff_liveCountBlocks_zero (bs : List HeapBlock) :
    totalRcBlocks bs = 0 ↔ liveCountBlocks bs = 0 := by
  induction bs with
  | nil => simp [totalRcBlocks, liveCountBlocks]
  | cons b rest ih =>
    simp only [totalRcBlocks, liveCountBlocks]
    by_cases h : b.rc > 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; have h0 : b.rc = 0 := by omega
      simp [h0, ih]
theorem totalRc_zero_iff_liveCount_zero (h : Heap) : h.totalRc = 0 ↔ h.liveCount = 0 :=
  totalRcBlocks_zero_iff_liveCountBlocks_zero h.blocks
theorem alloc_totalRc (h : Heap) (len : Nat) (initVal : Int) :
    (h.alloc len initVal).2.totalRc = h.totalRc + 1 := by
  simp [alloc, totalRc, totalRcBlocks, Nat.add_comm]
theorem alloc_liveCount (h : Heap) (len : Nat) (initVal : Int) :
    (h.alloc len initVal).2.liveCount = h.liveCount + 1 := by
  simp [alloc, liveCount, liveCountBlocks, Nat.add_comm]
private theorem rcIncBlocks_props (ptr : Nat) (bs bs' : List HeapBlock)
    (h : rcBlocks .inc ptr bs = .ok bs') :
    totalRcBlocks bs' = totalRcBlocks bs + 1 ∧ liveCountBlocks bs' = liveCountBlocks bs := by
  induction bs generalizing bs' with
  | nil => simp [rcBlocks] at h
  | cons b rest ih =>
    simp only [rcBlocks] at h
    split at h
    · split at h
      · cases h
      · rename_i hne; injection h with hEq; subst hEq
        have hpos : b.rc > 0 := by cases hb : b.rc with | zero => simp [hb] at hne | succ k => exact Nat.succ_pos k
        exact ⟨by simp [totalRcBlocks]; omega, by simp [liveCountBlocks, hpos]⟩
    · rcases except_map_ok h with ⟨rest', hRec, rfl⟩
      rcases ih rest' hRec with ⟨h1, h2⟩
      exact ⟨by simp [totalRcBlocks, h1]; omega, by simp [liveCountBlocks, h2]⟩
theorem rcInc_totalRc (h h' : Heap) (ptr : Nat) (hok : h.applyRc .inc ptr = .ok h') :
    h'.totalRc = h.totalRc + 1 := by
  rcases except_map_ok hok with ⟨bs', hRec, rfl⟩; exact (rcIncBlocks_props ptr h.blocks bs' hRec).1
theorem rcInc_liveCount (h h' : Heap) (ptr : Nat) (hok : h.applyRc .inc ptr = .ok h') :
    h'.liveCount = h.liveCount := by
  rcases except_map_ok hok with ⟨bs', hRec, rfl⟩; exact (rcIncBlocks_props ptr h.blocks bs' hRec).2
private theorem rcDecBlocks_totalRc (ptr : Nat) (bs bs' : List HeapBlock)
    (h : rcBlocks .dec ptr bs = .ok bs') : totalRcBlocks bs' + 1 = totalRcBlocks bs := by
  induction bs generalizing bs' with
  | nil => simp [rcBlocks] at h
  | cons b rest ih =>
    simp only [rcBlocks] at h
    split at h
    · split at h
      · cases h
      · rename_i hne; injection h with hEq; subst hEq
        have hpos : b.rc ≥ 1 := by cases hb : b.rc with | zero => simp [hb] at hne | succ k => omega
        simp [totalRcBlocks]; omega
    · rcases except_map_ok h with ⟨rest', hRec, rfl⟩
      have hSub := ih rest' hRec; simp [totalRcBlocks]; omega
theorem rcDec_totalRc (h h' : Heap) (ptr : Nat) (hok : h.applyRc .dec ptr = .ok h') :
    h'.totalRc + 1 = h.totalRc := by
  rcases except_map_ok hok with ⟨bs', hRec, rfl⟩; exact rcDecBlocks_totalRc ptr h.blocks bs' hRec
private theorem storeBlocks_props (ptr : Nat) (idx : Int) (v : Int)
    (bs bs' : List HeapBlock) (h : storeBlocks ptr idx v bs = .ok bs') :
    totalRcBlocks bs' = totalRcBlocks bs ∧ liveCountBlocks bs' = liveCountBlocks bs := by
  induction bs generalizing bs' with
  | nil => simp [storeBlocks] at h
  | cons b rest ih =>
    simp only [storeBlocks] at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · injection h with hEq; subst hEq; simp [totalRcBlocks, liveCountBlocks]
          · cases h
    · rcases except_map_ok h with ⟨rest', hRec, rfl⟩
      rcases ih rest' hRec with ⟨h1, h2⟩; simp [totalRcBlocks, liveCountBlocks, h1, h2]
theorem store_preserves_totalRc (h h' : Heap) (ptr : Nat) (idx : Int) (v : Int)
    (hok : h.store ptr idx v = .ok h') : h'.totalRc = h.totalRc := by
  rcases except_map_ok hok with ⟨bs', hRec, rfl⟩; exact (storeBlocks_props ptr idx v h.blocks bs' hRec).1
theorem store_preserves_liveCount (h h' : Heap) (ptr : Nat) (idx : Int) (v : Int)
    (hok : h.store ptr idx v = .ok h') : h'.liveCount = h.liveCount := by
  rcases except_map_ok hok with ⟨bs', hRec, rfl⟩; exact (storeBlocks_props ptr idx v h.blocks bs' hRec).2

end Heap

/-! ## 2. Unified Low-ZIR ISA and Generic Execution Framework -/

inductive RunOutcome where
  | halted (retVal : Int) (trace : List Int) (liveAllocs : Nat)
  | trapped (kind : TrapKind) (trace : List Int)
  | outOfFuel (trace : List Int)
  deriving DecidableEq, Repr
inductive StepOutcome (σ : Type) where
  | cont (s : σ)
  | halted (retVal : Int) (trace : List Int) (liveAllocs : Nat)
  | trapped (kind : TrapKind) (trace : List Int)
  deriving DecidableEq, Repr
def regSet (rf : Nat → Int) (r : Nat) (v : Int) : Nat → Int :=
  fun k => if k == r then v else rf k
def intToPtr (v : Int) : Except TrapKind Nat :=
  if v < 0 then .error .invalidAddr else .ok v.toNat
def liftTrap {α σ : Type} (tr : List Int) (x : Except TrapKind α) (k : α → σ) : StepOutcome σ :=
  match x with | .ok a => .cont (k a) | .error e => .trapped e tr
inductive ZirInstr where
  | const (dst : Nat) (imm : Int) | mov (dst src : Nat)
  | binop (op : BinOp) (dst lhs rhs : Nat) | sdiv (dst lhs rhs : Nat)
  | cmpLt (dst lhs rhs : Nat) | alloc (dst len : Nat) (initVal : Int)
  | rc (op : RcOp) (ptrReg : Nat) | load (dst ptrReg idxReg : Nat)
  | store (ptrReg idxReg valReg : Nat) | emit (src : Nat)
  | jmp (target : Nat) | brNz (cond target : Nat) | halt (retReg : Nat)
  deriving DecidableEq, Repr
abbrev ZirProg := List ZirInstr
structure CoreState where
  pc : Nat
  heap : Heap
  trace : List Int
structure ZirState extends CoreState where
  regs : Nat → Int
def ZirState.init : ZirState :=
  { regs := fun _ => 0, pc := 0, heap := Heap.empty, trace := [] }
def stepZirInstr (instr : ZirInstr) (s : ZirState) : StepOutcome ZirState :=
  match instr with
  | .const dst imm => .cont { s with regs := regSet s.regs dst imm, pc := s.pc + 1 }
  | .mov dst src => .cont { s with regs := regSet s.regs dst (s.regs src), pc := s.pc + 1 }
  | .binop op dst lhs rhs =>
    .cont { s with regs := regSet s.regs dst (op.eval (s.regs lhs) (s.regs rhs)), pc := s.pc + 1 }
  | .sdiv dst lhs rhs =>
    if s.regs rhs == 0 then .trapped .divByZero s.trace
    else .cont { s with regs := regSet s.regs dst (s.regs lhs / s.regs rhs), pc := s.pc + 1 }
  | .cmpLt dst lhs rhs =>
    .cont { s with regs := regSet s.regs dst (if s.regs lhs < s.regs rhs then 1 else 0), pc := s.pc + 1 }
  | .alloc dst len initVal =>
    let (ptr, h') := s.heap.alloc len initVal
    .cont { s with regs := regSet s.regs dst (Int.ofNat ptr), heap := h', pc := s.pc + 1 }
  | .rc op ptrReg =>
    liftTrap s.trace ((intToPtr (s.regs ptrReg)).bind (s.heap.applyRc op)) fun h' => { s with heap := h', pc := s.pc + 1 }
  | .load dst ptrReg idxReg =>
    liftTrap s.trace ((intToPtr (s.regs ptrReg)).bind (fun p => s.heap.load p (s.regs idxReg))) fun v =>
      { s with regs := regSet s.regs dst v, pc := s.pc + 1 }
  | .store ptrReg idxReg valReg =>
    liftTrap s.trace ((intToPtr (s.regs ptrReg)).bind (fun p => s.heap.store p (s.regs idxReg) (s.regs valReg))) fun h' =>
      { s with heap := h', pc := s.pc + 1 }
  | .emit src => .cont { s with trace := s.trace ++ [s.regs src], pc := s.pc + 1 }
  | .jmp target => .cont { s with pc := target }
  | .brNz cond target => .cont { s with pc := if s.regs cond ≠ 0 then target else s.pc + 1 }
  | .halt retReg => .halted (s.regs retReg) s.trace s.heap.liveCount
def runZirFrom (prog : ZirProg) : Nat → ZirState → RunOutcome
  | 0, s => .outOfFuel s.trace
  | fuel + 1, s =>
    match prog[s.pc]? with
    | none => .trapped .invalidAddr s.trace
    | some instr =>
      match stepZirInstr instr s with
      | .cont s' => runZirFrom prog fuel s'
      | .halted v tr live => .halted v tr live
      | .trapped k tr => .trapped k tr
def runZir (prog : ZirProg) (fuel : Nat) : RunOutcome := runZirFrom prog fuel ZirState.init
theorem zir_step_trace_prefix (instr : ZirInstr) (s s' : ZirState)
    (h : stepZirInstr instr s = .cont s') : ∃ ext, s'.trace = s.trace ++ ext := by
  cases instr with
  | emit src => simp [stepZirInstr] at h; cases h; exact ⟨[s.regs src], rfl⟩
  | sdiv _ _ _ => simp [stepZirInstr] at h; split at h <;> cases h; exact ⟨[], by simp⟩
  | rc _ _ | load _ _ _ | store _ _ _ =>
    simp [stepZirInstr, liftTrap] at h; split at h <;> cases h; exact ⟨[], by simp⟩
  | halt _ => simp [stepZirInstr] at h
  | _ => simp [stepZirInstr] at h; cases h; exact ⟨[], by simp⟩
def execOps {Op σ : Type} (stepOp : Op → σ → StepOutcome σ) : List Op → σ → StepOutcome σ
  | [], s => .cont s
  | op :: ops, s =>
    match stepOp op s with
    | .cont s' => execOps stepOp ops s'
    | .halted v tr live => .halted v tr live
    | .trapped k tr => .trapped k tr
def runMachineFrom {Op σ : Type} (stepOp : Op → σ → StepOutcome σ)
    (getPc : σ → Nat) (getTrace : σ → List Int) (prog : List (List Op)) : Nat → σ → RunOutcome
  | 0, s => .outOfFuel (getTrace s)
  | fuel + 1, s =>
    match prog[getPc s]? with
    | none => .trapped .invalidAddr (getTrace s)
    | some ops =>
      match execOps stepOp ops s with
      | .cont s' => runMachineFrom stepOp getPc getTrace prog fuel s'
      | .halted v tr live => .halted v tr live
      | .trapped k tr => .trapped k tr

/-! ## 3. Four Distinct Target Abstract Machines (x86-64, ARM64, RISC-V 64, WASM32) -/

/-! ### 3.1 x86-64: 2-Address Destructive Scratch (`R11`) ALU + Condition Flags -/

inductive X86Op where
  | movImm (dst : Nat) (imm : Int) | movReg (dst src : Nat)
  | movToScratch (src : Nat) | binopScratch (op : BinOp) (rhs : Nat)
  | idivScratch (rhs : Nat) | movFromScratch (dst : Nat)
  | cmpRegs (lhs rhs : Nat) | setlReg (dst : Nat)
  | callAlloc (dst len : Nat) (initVal : Int) | callRc (op : RcOp) (ptrReg : Nat)
  | movLoad (dst ptrReg idxReg : Nat) | movStore (ptrReg idxReg valReg : Nat)
  | syscallEmit (src : Nat) | jmpAbs (target : Nat) | testJnz (cond target : Nat) | retReg (retReg : Nat)
  deriving DecidableEq, Repr
structure X86State extends CoreState where
  gpr : Nat → Int
  scratch : Int
  flagLt : Bool
def X86State.init : X86State :=
  { gpr := fun _ => 0, scratch := 0, flagLt := false, pc := 0, heap := Heap.empty, trace := [] }
def lowerX86Instr : ZirInstr → List X86Op
  | .const dst imm => [.movImm dst imm] | .mov dst src => [.movReg dst src]
  | .binop op dst lhs rhs => [.movToScratch lhs, .binopScratch op rhs, .movFromScratch dst]
  | .sdiv dst lhs rhs => [.movToScratch lhs, .idivScratch rhs, .movFromScratch dst]
  | .cmpLt dst lhs rhs => [.cmpRegs lhs rhs, .setlReg dst]
  | .alloc dst len initVal => [.callAlloc dst len initVal] | .rc op ptrReg => [.callRc op ptrReg]
  | .load dst ptrReg idxReg => [.movLoad dst ptrReg idxReg]
  | .store ptrReg idxReg valReg => [.movStore ptrReg idxReg valReg]
  | .emit src => [.syscallEmit src] | .jmp target => [.jmpAbs target]
  | .brNz cond target => [.testJnz cond target] | .halt retReg => [.retReg retReg]
def stepX86Op (op : X86Op) (s : X86State) : StepOutcome X86State :=
  match op with
  | .movImm dst imm => .cont { s with gpr := regSet s.gpr dst imm, pc := s.pc + 1 }
  | .movReg dst src => .cont { s with gpr := regSet s.gpr dst (s.gpr src), pc := s.pc + 1 }
  | .movToScratch src => .cont { s with scratch := s.gpr src }
  | .binopScratch bop rhs => .cont { s with scratch := bop.eval s.scratch (s.gpr rhs) }
  | .idivScratch rhs => if s.gpr rhs == 0 then .trapped .divByZero s.trace else .cont { s with scratch := s.scratch / s.gpr rhs }
  | .movFromScratch dst => .cont { s with gpr := regSet s.gpr dst s.scratch, pc := s.pc + 1 }
  | .cmpRegs lhs rhs => .cont { s with flagLt := decide (s.gpr lhs < s.gpr rhs) }
  | .setlReg dst => .cont { s with gpr := regSet s.gpr dst (if s.flagLt then 1 else 0), pc := s.pc + 1 }
  | .callAlloc dst len initVal =>
    let (ptr, h') := s.heap.alloc len initVal
    .cont { s with gpr := regSet s.gpr dst (Int.ofNat ptr), heap := h', pc := s.pc + 1 }
  | .callRc rop ptrReg => liftTrap s.trace ((intToPtr (s.gpr ptrReg)).bind (s.heap.applyRc rop)) fun h' => { s with heap := h', pc := s.pc + 1 }
  | .movLoad dst ptrReg idxReg =>
    liftTrap s.trace ((intToPtr (s.gpr ptrReg)).bind (fun p => s.heap.load p (s.gpr idxReg))) fun v =>
      { s with gpr := regSet s.gpr dst v, pc := s.pc + 1 }
  | .movStore ptrReg idxReg valReg =>
    liftTrap s.trace ((intToPtr (s.gpr ptrReg)).bind (fun p => s.heap.store p (s.gpr idxReg) (s.gpr valReg))) fun h' =>
      { s with heap := h', pc := s.pc + 1 }
  | .syscallEmit src => .cont { s with trace := s.trace ++ [s.gpr src], pc := s.pc + 1 }
  | .jmpAbs target => .cont { s with pc := target }
  | .testJnz cond target => .cont { s with pc := if s.gpr cond ≠ 0 then target else s.pc + 1 }
  | .retReg retReg => .halted (s.gpr retReg) s.trace s.heap.liveCount
def runX86 (prog : ZirProg) (fuel : Nat) : RunOutcome :=
  runMachineFrom stepX86Op (·.pc) (·.trace) (prog.map lowerX86Instr) fuel X86State.init
def X86Rel (z : ZirState) (x : X86State) : Prop :=
  (∀ r, x.gpr r = z.regs r) ∧ x.pc = z.pc ∧ x.heap = z.heap ∧ x.trace = z.trace

/-! ### 3.2 ARM64 (AArch64): 3-Address Load/Store RISC + `NZCV` + `CBZ` Div Guard -/

inductive Arm64Op where
  | movz (dst : Nat) (imm : Int) | mov (dst src : Nat) | binop3 (op : BinOp) (dst lhs rhs : Nat)
  | cbzTrapDivZero (rhs : Nat) | sdiv3 (dst lhs rhs : Nat) | subsCmp (lhs rhs : Nat) | csetLt (dst : Nat)
  | blAlloc (dst len : Nat) (initVal : Int) | blRc (op : RcOp) (ptrReg : Nat)
  | ldrChecked (dst ptrReg idxReg : Nat) | strChecked (ptrReg idxReg valReg : Nat)
  | svcEmit (src : Nat) | bAbs (target : Nat) | cbnz (cond target : Nat) | retReg (retReg : Nat)
  deriving DecidableEq, Repr
structure Arm64State extends CoreState where
  xregs : Nat → Int
  nzcvLt : Bool
def Arm64State.init : Arm64State :=
  { xregs := fun _ => 0, nzcvLt := false, pc := 0, heap := Heap.empty, trace := [] }
def lowerArm64Instr : ZirInstr → List Arm64Op
  | .const dst imm => [.movz dst imm] | .mov dst src => [.mov dst src]
  | .binop op dst lhs rhs => [.binop3 op dst lhs rhs]
  | .sdiv dst lhs rhs => [.cbzTrapDivZero rhs, .sdiv3 dst lhs rhs]
  | .cmpLt dst lhs rhs => [.subsCmp lhs rhs, .csetLt dst]
  | .alloc dst len initVal => [.blAlloc dst len initVal] | .rc op ptrReg => [.blRc op ptrReg]
  | .load dst ptrReg idxReg => [.ldrChecked dst ptrReg idxReg]
  | .store ptrReg idxReg valReg => [.strChecked ptrReg idxReg valReg]
  | .emit src => [.svcEmit src] | .jmp target => [.bAbs target]
  | .brNz cond target => [.cbnz cond target] | .halt retReg => [.retReg retReg]
def stepArm64Op (op : Arm64Op) (s : Arm64State) : StepOutcome Arm64State :=
  match op with
  | .movz dst imm => .cont { s with xregs := regSet s.xregs dst imm, pc := s.pc + 1 }
  | .mov dst src => .cont { s with xregs := regSet s.xregs dst (s.xregs src), pc := s.pc + 1 }
  | .binop3 bop dst lhs rhs => .cont { s with xregs := regSet s.xregs dst (bop.eval (s.xregs lhs) (s.xregs rhs)), pc := s.pc + 1 }
  | .cbzTrapDivZero rhs => if s.xregs rhs == 0 then .trapped .divByZero s.trace else .cont s
  | .sdiv3 dst lhs rhs => .cont { s with xregs := regSet s.xregs dst (s.xregs lhs / s.xregs rhs), pc := s.pc + 1 }
  | .subsCmp lhs rhs => .cont { s with nzcvLt := decide (s.xregs lhs < s.xregs rhs) }
  | .csetLt dst => .cont { s with xregs := regSet s.xregs dst (if s.nzcvLt then 1 else 0), pc := s.pc + 1 }
  | .blAlloc dst len initVal =>
    let (ptr, h') := s.heap.alloc len initVal
    .cont { s with xregs := regSet s.xregs dst (Int.ofNat ptr), heap := h', pc := s.pc + 1 }
  | .blRc rop ptrReg => liftTrap s.trace ((intToPtr (s.xregs ptrReg)).bind (s.heap.applyRc rop)) fun h' => { s with heap := h', pc := s.pc + 1 }
  | .ldrChecked dst ptrReg idxReg =>
    liftTrap s.trace ((intToPtr (s.xregs ptrReg)).bind (fun p => s.heap.load p (s.xregs idxReg))) fun v =>
      { s with xregs := regSet s.xregs dst v, pc := s.pc + 1 }
  | .strChecked ptrReg idxReg valReg =>
    liftTrap s.trace ((intToPtr (s.xregs ptrReg)).bind (fun p => s.heap.store p (s.xregs idxReg) (s.xregs valReg))) fun h' =>
      { s with heap := h', pc := s.pc + 1 }
  | .svcEmit src => .cont { s with trace := s.trace ++ [s.xregs src], pc := s.pc + 1 }
  | .bAbs target => .cont { s with pc := target }
  | .cbnz cond target => .cont { s with pc := if s.xregs cond ≠ 0 then target else s.pc + 1 }
  | .retReg retReg => .halted (s.xregs retReg) s.trace s.heap.liveCount
def runArm64 (prog : ZirProg) (fuel : Nat) : RunOutcome :=
  runMachineFrom stepArm64Op (·.pc) (·.trace) (prog.map lowerArm64Instr) fuel Arm64State.init
def Arm64Rel (z : ZirState) (a : Arm64State) : Prop :=
  (∀ r, a.xregs r = z.regs r) ∧ a.pc = z.pc ∧ a.heap = z.heap ∧ a.trace = z.trace

/-! ### 3.3 RISC-V 64 (RV64I): Flagless RISC + Hardwired `x0 = 0` + `BEQZ` Div Guard -/

def riscvRegSet (rf : Nat → Int) (r : Nat) (v : Int) : Nat → Int :=
  fun k => if r == 0 then rf k else if k == r then v else rf k
inductive RiscvOp where
  | li (dst : Nat) (imm : Int) | mv (dst src : Nat) | binop3 (op : BinOp) (dst lhs rhs : Nat)
  | beqzTrapDivZero (rhs : Nat) | div3 (dst lhs rhs : Nat) | slt3 (dst lhs rhs : Nat)
  | jalAlloc (dst len : Nat) (initVal : Int) | jalRc (op : RcOp) (ptrReg : Nat)
  | ldChecked (dst ptrReg idxReg : Nat) | sdChecked (ptrReg idxReg valReg : Nat)
  | ecallEmit (src : Nat) | jalAbs (target : Nat) | bneZero (cond target : Nat) | retReg (retReg : Nat)
  deriving DecidableEq, Repr
structure RiscvState extends CoreState where
  xregs : Nat → Int
def RiscvState.init : RiscvState :=
  { xregs := fun _ => 0, pc := 0, heap := Heap.empty, trace := [] }
def lowerRiscvInstr : ZirInstr → List RiscvOp
  | .const dst imm => [.li (dst + 1) imm] | .mov dst src => [.mv (dst + 1) (src + 1)]
  | .binop op dst lhs rhs => [.binop3 op (dst + 1) (lhs + 1) (rhs + 1)]
  | .sdiv dst lhs rhs => [.beqzTrapDivZero (rhs + 1), .div3 (dst + 1) (lhs + 1) (rhs + 1)]
  | .cmpLt dst lhs rhs => [.slt3 (dst + 1) (lhs + 1) (rhs + 1)]
  | .alloc dst len initVal => [.jalAlloc (dst + 1) len initVal] | .rc op ptrReg => [.jalRc op (ptrReg + 1)]
  | .load dst ptrReg idxReg => [.ldChecked (dst + 1) (ptrReg + 1) (idxReg + 1)]
  | .store ptrReg idxReg valReg => [.sdChecked (ptrReg + 1) (idxReg + 1) (valReg + 1)]
  | .emit src => [.ecallEmit (src + 1)] | .jmp target => [.jalAbs target]
  | .brNz cond target => [.bneZero (cond + 1) target] | .halt retReg => [.retReg (retReg + 1)]
def stepRiscvOp (op : RiscvOp) (s : RiscvState) : StepOutcome RiscvState :=
  match op with
  | .li dst imm => .cont { s with xregs := riscvRegSet s.xregs dst imm, pc := s.pc + 1 }
  | .mv dst src => .cont { s with xregs := riscvRegSet s.xregs dst (s.xregs src), pc := s.pc + 1 }
  | .binop3 bop dst lhs rhs => .cont { s with xregs := riscvRegSet s.xregs dst (bop.eval (s.xregs lhs) (s.xregs rhs)), pc := s.pc + 1 }
  | .beqzTrapDivZero rhs => if s.xregs rhs == 0 then .trapped .divByZero s.trace else .cont s
  | .div3 dst lhs rhs => .cont { s with xregs := riscvRegSet s.xregs dst (s.xregs lhs / s.xregs rhs), pc := s.pc + 1 }
  | .slt3 dst lhs rhs => .cont { s with xregs := riscvRegSet s.xregs dst (if s.xregs lhs < s.xregs rhs then 1 else 0), pc := s.pc + 1 }
  | .jalAlloc dst len initVal =>
    let (ptr, h') := s.heap.alloc len initVal
    .cont { s with xregs := riscvRegSet s.xregs dst (Int.ofNat ptr), heap := h', pc := s.pc + 1 }
  | .jalRc rop ptrReg => liftTrap s.trace ((intToPtr (s.xregs ptrReg)).bind (s.heap.applyRc rop)) fun h' => { s with heap := h', pc := s.pc + 1 }
  | .ldChecked dst ptrReg idxReg =>
    liftTrap s.trace ((intToPtr (s.xregs ptrReg)).bind (fun p => s.heap.load p (s.xregs idxReg))) fun v =>
      { s with xregs := riscvRegSet s.xregs dst v, pc := s.pc + 1 }
  | .sdChecked ptrReg idxReg valReg =>
    liftTrap s.trace ((intToPtr (s.xregs ptrReg)).bind (fun p => s.heap.store p (s.xregs idxReg) (s.xregs valReg))) fun h' =>
      { s with heap := h', pc := s.pc + 1 }
  | .ecallEmit src => .cont { s with trace := s.trace ++ [s.xregs src], pc := s.pc + 1 }
  | .jalAbs target => .cont { s with pc := target }
  | .bneZero cond target => .cont { s with pc := if s.xregs cond ≠ s.xregs 0 then target else s.pc + 1 }
  | .retReg retReg => .halted (s.xregs retReg) s.trace s.heap.liveCount
def runRiscv (prog : ZirProg) (fuel : Nat) : RunOutcome :=
  runMachineFrom stepRiscvOp (·.pc) (·.trace) (prog.map lowerRiscvInstr) fuel RiscvState.init
def RiscvRel (z : ZirState) (rv : RiscvState) : Prop :=
  rv.xregs 0 = 0 ∧ (∀ r, rv.xregs (r + 1) = z.regs r) ∧ rv.pc = z.pc ∧ rv.heap = z.heap ∧ rv.trace = z.trace
theorem riscvRegSet_zero (rf : Nat → Int) (r : Nat) (v : Int) (h0 : rf 0 = 0) :
    riscvRegSet rf r v 0 = 0 := by unfold riscvRegSet; cases r <;> simp [h0]
theorem riscv_x0_invariant_op (op : RiscvOp) (s s' : RiscvState)
    (h0 : s.xregs 0 = 0) (hstep : stepRiscvOp op s = .cont s') : s'.xregs 0 = 0 := by
  cases op <;> simp [stepRiscvOp, liftTrap] at hstep
  all_goals
    try (cases hstep; exact riscvRegSet_zero _ _ _ h0)
    try (cases hstep; exact h0)
    try (split at hstep <;> cases hstep; first | exact riscvRegSet_zero _ _ _ h0 | exact h0)
theorem riscv_x0_invariant_ops (ops : List RiscvOp) (s s' : RiscvState)
    (h0 : s.xregs 0 = 0) (hstep : execOps stepRiscvOp ops s = .cont s') : s'.xregs 0 = 0 := by
  induction ops generalizing s with
  | nil => simp [execOps] at hstep; subst hstep; exact h0
  | cons op rest ih =>
    simp only [execOps] at hstep
    cases hop : stepRiscvOp op s with
    | cont s1 => simp [hop] at hstep; exact ih s1 (riscv_x0_invariant_op op s s1 h0 hop) hstep
    | halted _ _ _ => simp [hop] at hstep
    | trapped _ _ => simp [hop] at hstep

/-! ### 3.4 WASM32: Stack-Based VM (`stack` + `locals`) -/

inductive WasmOp where
  | i64Const (imm : Int) | localGet (idx : Nat) | localSet (idx : Nat)
  | i64Binop (op : BinOp) | i64DivS | i64LtS | callAlloc (len : Nat) (initVal : Int)
  | callRc (op : RcOp) | i64LoadChecked | i64StoreChecked | hostEmit
  | brAbs (target : Nat) | brIf (target : Nat) | returnTop
  deriving DecidableEq, Repr
structure WasmState extends CoreState where
  locals : Nat → Int
  stack : List Int
def WasmState.init : WasmState :=
  { locals := fun _ => 0, stack := [], pc := 0, heap := Heap.empty, trace := [] }
def lowerWasmInstr : ZirInstr → List WasmOp
  | .const dst imm => [.i64Const imm, .localSet dst] | .mov dst src => [.localGet src, .localSet dst]
  | .binop op dst lhs rhs => [.localGet lhs, .localGet rhs, .i64Binop op, .localSet dst]
  | .sdiv dst lhs rhs => [.localGet lhs, .localGet rhs, .i64DivS, .localSet dst]
  | .cmpLt dst lhs rhs => [.localGet lhs, .localGet rhs, .i64LtS, .localSet dst]
  | .alloc dst len initVal => [.callAlloc len initVal, .localSet dst]
  | .rc op ptrReg => [.localGet ptrReg, .callRc op]
  | .load dst ptrReg idxReg => [.localGet ptrReg, .localGet idxReg, .i64LoadChecked, .localSet dst]
  | .store ptrReg idxReg valReg => [.localGet ptrReg, .localGet idxReg, .localGet valReg, .i64StoreChecked]
  | .emit src => [.localGet src, .hostEmit] | .jmp target => [.brAbs target]
  | .brNz cond target => [.localGet cond, .brIf target] | .halt retReg => [.localGet retReg, .returnTop]
def stepWasmOp (op : WasmOp) (s : WasmState) : StepOutcome WasmState :=
  match op with
  | .i64Const imm => .cont { s with stack := imm :: s.stack }
  | .localGet idx => .cont { s with stack := s.locals idx :: s.stack }
  | .localSet idx => match s.stack with
    | v :: rest => .cont { s with locals := regSet s.locals idx v, stack := rest, pc := s.pc + 1 }
    | [] => .trapped .invalidAddr s.trace
  | .i64Binop bop => match s.stack with
    | rhs :: lhs :: rest => .cont { s with stack := bop.eval lhs rhs :: rest }
    | _ => .trapped .invalidAddr s.trace
  | .i64DivS => match s.stack with
    | rhs :: lhs :: rest => if rhs == 0 then .trapped .divByZero s.trace else .cont { s with stack := (lhs / rhs) :: rest }
    | _ => .trapped .invalidAddr s.trace
  | .i64LtS => match s.stack with
    | rhs :: lhs :: rest => .cont { s with stack := (if lhs < rhs then 1 else 0) :: rest }
    | _ => .trapped .invalidAddr s.trace
  | .callAlloc len initVal =>
    let (ptr, h') := s.heap.alloc len initVal
    .cont { s with stack := Int.ofNat ptr :: s.stack, heap := h' }
  | .callRc rop => match s.stack with
    | pv :: rest => liftTrap s.trace ((intToPtr pv).bind (s.heap.applyRc rop)) fun h' => { s with stack := rest, heap := h', pc := s.pc + 1 }
    | [] => .trapped .invalidAddr s.trace
  | .i64LoadChecked => match s.stack with
    | idx :: pv :: rest => liftTrap s.trace ((intToPtr pv).bind (fun p => s.heap.load p idx)) fun v => { s with stack := v :: rest }
    | _ => .trapped .invalidAddr s.trace
  | .i64StoreChecked => match s.stack with
    | v :: idx :: pv :: rest => liftTrap s.trace ((intToPtr pv).bind (fun p => s.heap.store p idx v)) fun h' => { s with stack := rest, heap := h', pc := s.pc + 1 }
    | _ => .trapped .invalidAddr s.trace
  | .hostEmit => match s.stack with
    | v :: rest => .cont { s with stack := rest, trace := s.trace ++ [v], pc := s.pc + 1 }
    | [] => .trapped .invalidAddr s.trace
  | .brAbs target => .cont { s with pc := target }
  | .brIf target => match s.stack with
    | c :: rest => .cont { s with stack := rest, pc := if c ≠ 0 then target else s.pc + 1 }
    | [] => .trapped .invalidAddr s.trace
  | .returnTop => match s.stack with
    | v :: _ => .halted v s.trace s.heap.liveCount
    | [] => .trapped .invalidAddr s.trace
def runWasm (prog : ZirProg) (fuel : Nat) : RunOutcome :=
  runMachineFrom stepWasmOp (·.pc) (·.trace) (prog.map lowerWasmInstr) fuel WasmState.init
def WasmRel (z : ZirState) (w : WasmState) : Prop :=
  w.stack = [] ∧ (∀ r, w.locals r = z.regs r) ∧ w.pc = z.pc ∧ w.heap = z.heap ∧ w.trace = z.trace

/-! ## 4. Lockstep Single-Step & Generic Multi-Step Simulation Proofs -/

def OutcomeRel {σ : Type} (R : ZirState → σ → Prop) : StepOutcome ZirState → StepOutcome σ → Prop
  | .cont z, .cont t => R z t
  | .halted v1 tr1 l1, .halted v2 tr2 l2 => v1 = v2 ∧ tr1 = tr2 ∧ l1 = l2
  | .trapped k1 tr1, .trapped k2 tr2 => k1 = k2 ∧ tr1 = tr2
  | _, _ => False
private theorem regSet_congr {f g : Nat → Int} (h : ∀ r, f r = g r) (dst : Nat) (v : Int) :
    ∀ r, regSet f dst v r = regSet g dst v r := fun r => by simp [regSet, h r]
private theorem riscvRegSet_shift_congr {f g : Nat → Int}
    (h : ∀ r, f (r + 1) = g r) (dst : Nat) (v : Int) :
    ∀ r, riscvRegSet f (dst + 1) v (r + 1) = regSet g dst v r := by
  intro r; unfold riscvRegSet regSet
  have hne : (dst + 1 == 0) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero dst)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  by_cases heq : r = dst
  · subst heq; simp
  · have h1 : (r + 1 == dst + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h2 : (r == dst) = false := beq_eq_false_iff_ne.mpr heq
    simp [h1, h2, h r]
theorem x86_step_sim (instr : ZirInstr) (z : ZirState) (x : X86State) (hrel : X86Rel z x) :
    OutcomeRel X86Rel (stepZirInstr instr z) (execOps stepX86Op (lowerX86Instr instr) x) := by
  rcases hrel with ⟨hreg, hpc, hheap, htrace⟩
  cases instr with
  | sdiv dst lhs rhs =>
    simp only [stepZirInstr, lowerX86Instr, execOps, stepX86Op, hreg lhs, hreg rhs]
    by_cases hz : (z.regs rhs == 0) = true <;> simp [hz, OutcomeRel, X86Rel, regSet_congr hreg, hpc, hheap, htrace]
  | cmpLt dst lhs rhs =>
    simp only [stepZirInstr, lowerX86Instr, execOps, stepX86Op, hreg lhs, hreg rhs]
    by_cases hlt : z.regs lhs < z.regs rhs <;> simp [hlt, OutcomeRel, X86Rel, regSet_congr hreg, hpc, hheap, htrace]
  | rc op ptrReg =>
    simp only [stepZirInstr, lowerX86Instr, execOps, stepX86Op, liftTrap, hreg ptrReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (z.heap.applyRc op) <;> simp [OutcomeRel, X86Rel, hreg, hpc, htrace]
  | load dst ptrReg idxReg =>
    simp only [stepZirInstr, lowerX86Instr, execOps, stepX86Op, liftTrap, hreg ptrReg, hreg idxReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.load p (z.regs idxReg)) <;>
      simp [OutcomeRel, X86Rel, regSet_congr hreg, hpc, htrace]
  | store ptrReg idxReg valReg =>
    simp only [stepZirInstr, lowerX86Instr, execOps, stepX86Op, liftTrap, hreg ptrReg, hreg idxReg, hreg valReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.store p (z.regs idxReg) (z.regs valReg)) <;>
      simp [OutcomeRel, X86Rel, hreg, hpc, htrace]
  | _ => simp [stepZirInstr, lowerX86Instr, execOps, stepX86Op, OutcomeRel, X86Rel, hreg, regSet_congr hreg, hpc, hheap, htrace]
theorem arm64_step_sim (instr : ZirInstr) (z : ZirState) (a : Arm64State) (hrel : Arm64Rel z a) :
    OutcomeRel Arm64Rel (stepZirInstr instr z) (execOps stepArm64Op (lowerArm64Instr instr) a) := by
  rcases hrel with ⟨hreg, hpc, hheap, htrace⟩
  cases instr with
  | sdiv dst lhs rhs =>
    simp only [stepZirInstr, lowerArm64Instr, execOps, stepArm64Op, hreg rhs]
    by_cases hz : (z.regs rhs == 0) = true <;>
      simp [hz, OutcomeRel, Arm64Rel, hreg lhs, hreg rhs, regSet_congr hreg, hpc, hheap, htrace]
  | cmpLt dst lhs rhs =>
    simp only [stepZirInstr, lowerArm64Instr, execOps, stepArm64Op, hreg lhs, hreg rhs]
    by_cases hlt : z.regs lhs < z.regs rhs <;> simp [hlt, OutcomeRel, Arm64Rel, regSet_congr hreg, hpc, hheap, htrace]
  | rc op ptrReg =>
    simp only [stepZirInstr, lowerArm64Instr, execOps, stepArm64Op, liftTrap, hreg ptrReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (z.heap.applyRc op) <;> simp [OutcomeRel, Arm64Rel, hreg, hpc, htrace]
  | load dst ptrReg idxReg =>
    simp only [stepZirInstr, lowerArm64Instr, execOps, stepArm64Op, liftTrap, hreg ptrReg, hreg idxReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.load p (z.regs idxReg)) <;>
      simp [OutcomeRel, Arm64Rel, regSet_congr hreg, hpc, htrace]
  | store ptrReg idxReg valReg =>
    simp only [stepZirInstr, lowerArm64Instr, execOps, stepArm64Op, liftTrap, hreg ptrReg, hreg idxReg, hreg valReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.store p (z.regs idxReg) (z.regs valReg)) <;>
      simp [OutcomeRel, Arm64Rel, hreg, hpc, htrace]
  | _ => simp [stepZirInstr, lowerArm64Instr, execOps, stepArm64Op, OutcomeRel, Arm64Rel, hreg, regSet_congr hreg, hpc, hheap, htrace]
theorem riscv_step_sim (instr : ZirInstr) (z : ZirState) (rv : RiscvState) (hrel : RiscvRel z rv) :
    OutcomeRel RiscvRel (stepZirInstr instr z) (execOps stepRiscvOp (lowerRiscvInstr instr) rv) := by
  rcases hrel with ⟨hx0, hreg, hpc, hheap, htrace⟩
  cases instr with
  | sdiv dst lhs rhs =>
    simp only [stepZirInstr, lowerRiscvInstr, execOps, stepRiscvOp, hreg rhs]
    by_cases hz : (z.regs rhs == 0) = true <;>
      simp [hz, OutcomeRel, RiscvRel, hreg lhs, hreg rhs, riscvRegSet_zero _ _ _ hx0, riscvRegSet_shift_congr hreg, hpc, hheap, htrace]
  | rc op ptrReg =>
    simp only [stepZirInstr, lowerRiscvInstr, execOps, stepRiscvOp, liftTrap, hreg ptrReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (z.heap.applyRc op) <;> simp [OutcomeRel, RiscvRel, hx0, hreg, hpc, htrace]
  | load dst ptrReg idxReg =>
    simp only [stepZirInstr, lowerRiscvInstr, execOps, stepRiscvOp, liftTrap, hreg ptrReg, hreg idxReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.load p (z.regs idxReg)) <;>
      simp [OutcomeRel, RiscvRel, riscvRegSet_zero _ _ _ hx0, riscvRegSet_shift_congr hreg, hpc, htrace]
  | store ptrReg idxReg valReg =>
    simp only [stepZirInstr, lowerRiscvInstr, execOps, stepRiscvOp, liftTrap, hreg ptrReg, hreg idxReg, hreg valReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.store p (z.regs idxReg) (z.regs valReg)) <;>
      simp [OutcomeRel, RiscvRel, hx0, hreg, hpc, htrace]
  | _ => simp [stepZirInstr, lowerRiscvInstr, execOps, stepRiscvOp, OutcomeRel, RiscvRel, hx0, hreg, riscvRegSet_zero _ _ _ hx0, riscvRegSet_shift_congr hreg, hpc, hheap, htrace]
theorem wasm_step_sim (instr : ZirInstr) (z : ZirState) (w : WasmState) (hrel : WasmRel z w) :
    OutcomeRel WasmRel (stepZirInstr instr z) (execOps stepWasmOp (lowerWasmInstr instr) w) := by
  rcases hrel with ⟨hstack, hreg, hpc, hheap, htrace⟩
  cases instr with
  | sdiv dst lhs rhs =>
    simp only [stepZirInstr, lowerWasmInstr, execOps, stepWasmOp, hstack, hreg lhs, hreg rhs]
    by_cases hz : (z.regs rhs == 0) = true <;> simp [hz, OutcomeRel, WasmRel, regSet_congr hreg, hpc, hheap, htrace]
  | rc op ptrReg =>
    simp only [stepZirInstr, lowerWasmInstr, execOps, stepWasmOp, liftTrap, hstack, hreg ptrReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (z.heap.applyRc op) <;> simp [OutcomeRel, WasmRel, hreg, hpc, htrace]
  | load dst ptrReg idxReg =>
    simp only [stepZirInstr, lowerWasmInstr, execOps, stepWasmOp, liftTrap, hstack, hreg ptrReg, hreg idxReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.load p (z.regs idxReg)) <;>
      simp [OutcomeRel, WasmRel, regSet_congr hreg, hpc, hheap, htrace]
  | store ptrReg idxReg valReg =>
    simp only [stepZirInstr, lowerWasmInstr, execOps, stepWasmOp, liftTrap, hstack, hreg ptrReg, hreg idxReg, hreg valReg, hheap]
    cases (intToPtr (z.regs ptrReg)).bind (fun p => z.heap.store p (z.regs idxReg) (z.regs valReg)) <;>
      simp [OutcomeRel, WasmRel, hreg, hpc, htrace]
  | _ => simp [stepZirInstr, lowerWasmInstr, execOps, stepWasmOp, OutcomeRel, WasmRel, hstack, hreg, regSet_congr hreg, hpc, hheap, htrace]
theorem wasm_stack_discipline (instr : ZirInstr) (z z' : ZirState) (w w' : WasmState)
    (hrel : WasmRel z w) (hz : stepZirInstr instr z = .cont z')
    (hw : execOps stepWasmOp (lowerWasmInstr instr) w = .cont w') : w'.stack = [] := by
  have hsim := wasm_step_sim instr z w hrel; rw [hz, hw] at hsim; exact hsim.1
theorem runMachineFrom_equiv_of_sim {Op σ : Type}
    (lower : ZirInstr → List Op) (stepOp : Op → σ → StepOutcome σ)
    (getPc : σ → Nat) (getTrace : σ → List Int) (R : ZirState → σ → Prop)
    (hPc : ∀ z t, R z t → getPc t = z.pc) (hTr : ∀ z t, R z t → getTrace t = z.trace)
    (hStep : ∀ instr z t, R z t →
      OutcomeRel R (stepZirInstr instr z) (execOps stepOp (lower instr) t))
    (prog : ZirProg) (fuel : Nat) (z : ZirState) (t : σ) (hrel : R z t) :
    runMachineFrom stepOp getPc getTrace (prog.map lower) fuel t = runZirFrom prog fuel z := by
  induction fuel generalizing z t with
  | zero => simp [runMachineFrom, runZirFrom, hTr z t hrel]
  | succ n ih =>
    simp only [runMachineFrom, runZirFrom, hPc z t hrel, List.getElem?_map]
    cases hget : prog[z.pc]? with
    | none => simp [hTr z t hrel]
    | some instr =>
      simp only [Option.map_some]
      have hsim := hStep instr z t hrel
      cases hz : stepZirInstr instr z <;> cases ht : execOps stepOp (lower instr) t <;>
        simp only [hz, ht, OutcomeRel] at hsim
      all_goals try exact False.elim hsim
      · exact ih _ _ hsim
      · rcases hsim with ⟨rfl, rfl, rfl⟩; rfl
      · rcases hsim with ⟨rfl, rfl⟩; rfl
theorem x86_run_equiv (prog : ZirProg) (fuel : Nat) : runX86 prog fuel = runZir prog fuel :=
  runMachineFrom_equiv_of_sim lowerX86Instr stepX86Op (·.pc) (·.trace) X86Rel
    (fun _ _ h => h.2.1) (fun _ _ h => h.2.2.2) x86_step_sim
    prog fuel ZirState.init X86State.init ⟨fun _ => rfl, rfl, rfl, rfl⟩
theorem arm64_run_equiv (prog : ZirProg) (fuel : Nat) : runArm64 prog fuel = runZir prog fuel :=
  runMachineFrom_equiv_of_sim lowerArm64Instr stepArm64Op (·.pc) (·.trace) Arm64Rel
    (fun _ _ h => h.2.1) (fun _ _ h => h.2.2.2) arm64_step_sim
    prog fuel ZirState.init Arm64State.init ⟨fun _ => rfl, rfl, rfl, rfl⟩
theorem riscv_run_equiv (prog : ZirProg) (fuel : Nat) : runRiscv prog fuel = runZir prog fuel :=
  runMachineFrom_equiv_of_sim lowerRiscvInstr stepRiscvOp (·.pc) (·.trace) RiscvRel
    (fun _ _ h => h.2.2.1) (fun _ _ h => h.2.2.2.2) riscv_step_sim
    prog fuel ZirState.init RiscvState.init ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩
theorem wasm_run_equiv (prog : ZirProg) (fuel : Nat) : runWasm prog fuel = runZir prog fuel :=
  runMachineFrom_equiv_of_sim lowerWasmInstr stepWasmOp (·.pc) (·.trace) WasmRel
    (fun _ _ h => h.2.2.1) (fun _ _ h => h.2.2.2.2) wasm_step_sim
    prog fuel ZirState.init WasmState.init ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-! ## 5. 4-Way Cross-Target Observational Equivalence, Traps & 0-Leak Termination -/

inductive TargetArch where
  | x86_64 | arm64 | riscv64 | wasm32
  deriving DecidableEq, Repr
def runTarget (t : TargetArch) (prog : ZirProg) (fuel : Nat) : RunOutcome :=
  match t with
  | .x86_64 => runX86 prog fuel | .arm64 => runArm64 prog fuel
  | .riscv64 => runRiscv prog fuel | .wasm32 => runWasm prog fuel
theorem target_run_equiv_zir (t : TargetArch) (prog : ZirProg) (fuel : Nat) :
    runTarget t prog fuel = runZir prog fuel := by
  cases t with
  | x86_64 => exact x86_run_equiv prog fuel | arm64 => exact arm64_run_equiv prog fuel
  | riscv64 => exact riscv_run_equiv prog fuel | wasm32 => exact wasm_run_equiv prog fuel

/-- Main Theorem: 4-Way Cross-Target Observational Equivalence (x86-64, ARM64, RISC-V 64, WASM32). -/
theorem four_way_observational_equiv (t1 t2 : TargetArch) (prog : ZirProg) (fuel : Nat) :
    runTarget t1 prog fuel = runTarget t2 prog fuel := by
  rw [target_run_equiv_zir t1, target_run_equiv_zir t2]
theorem four_way_halted_equiv (t1 t2 : TargetArch) (prog : ZirProg) (fuel : Nat)
    (v : Int) (tr : List Int) (live : Nat) (h : runTarget t1 prog fuel = .halted v tr live) :
    runTarget t2 prog fuel = .halted v tr live := by
  rw [four_way_observational_equiv t2 t1]; exact h
theorem four_way_trap_equiv (t1 t2 : TargetArch) (prog : ZirProg) (fuel : Nat)
    (k : TrapKind) (tr : List Int) (h : runTarget t1 prog fuel = .trapped k tr) :
    runTarget t2 prog fuel = .trapped k tr := by
  rw [four_way_observational_equiv t2 t1]; exact h
theorem zir_fuel_mono (prog : ZirProg) (fuel1 fuel2 : Nat) (s : ZirState) (res : RunOutcome)
    (hne : ∀ tr, res ≠ .outOfFuel tr) (hle : fuel1 ≤ fuel2)
    (h : runZirFrom prog fuel1 s = res) : runZirFrom prog fuel2 s = res := by
  induction fuel1 generalizing fuel2 s with
  | zero => simp [runZirFrom] at h; exact absurd h.symm (hne s.trace)
  | succ n ih =>
    cases fuel2 with
    | zero => omega
    | succ m =>
      simp only [runZirFrom] at h ⊢
      cases hget : prog[s.pc]? with
      | none => simp only [hget] at h ⊢; exact h
      | some instr =>
        simp only [hget] at h ⊢
        cases hstep : stepZirInstr instr s with
        | cont s' => simp only [hstep] at h ⊢; exact ih m s' (by omega) h
        | halted _ _ _ => simp only [hstep] at h ⊢; exact h
        | trapped _ _ => simp only [hstep] at h ⊢; exact h
theorem four_way_fuel_mono_halted (t : TargetArch) (prog : ZirProg) (fuel1 fuel2 : Nat)
    (v : Int) (tr : List Int) (live : Nat) (hle : fuel1 ≤ fuel2)
    (h : runTarget t prog fuel1 = .halted v tr live) :
    runTarget t prog fuel2 = .halted v tr live := by
  rw [target_run_equiv_zir] at h ⊢
  exact zir_fuel_mono prog fuel1 fuel2 ZirState.init (.halted v tr live) (fun _ h => by cases h) hle h
theorem four_way_fuel_mono_trapped (t : TargetArch) (prog : ZirProg) (fuel1 fuel2 : Nat)
    (k : TrapKind) (tr : List Int) (hle : fuel1 ≤ fuel2)
    (h : runTarget t prog fuel1 = .trapped k tr) :
    runTarget t prog fuel2 = .trapped k tr := by
  rw [target_run_equiv_zir] at h ⊢
  exact zir_fuel_mono prog fuel1 fuel2 ZirState.init (.trapped k tr) (fun _ h => by cases h) hle h
def ZeroLeakTerminates (t : TargetArch) (prog : ZirProg) (fuel : Nat)
    (retVal : Int) (trace : List Int) : Prop :=
  runTarget t prog fuel = .halted retVal trace 0
theorem four_way_zero_leak_preservation (t1 t2 : TargetArch) (prog : ZirProg) (fuel : Nat)
    (retVal : Int) (trace : List Int) (h : ZeroLeakTerminates t1 prog fuel retVal trace) :
    ZeroLeakTerminates t2 prog fuel retVal trace :=
  four_way_halted_equiv t1 t2 prog fuel retVal trace 0 h
theorem zir_zero_totalRc_implies_four_way_zero_leak (t : TargetArch) (prog : ZirProg)
    (fuel : Nat) (s : ZirState) (retReg : Nat)
    (hstep : prog[s.pc]? = some (.halt retReg)) (hrc : s.heap.totalRc = 0)
    (hreach : runZir prog (fuel + 1) = runZirFrom prog 1 s) :
    ZeroLeakTerminates t prog (fuel + 1) (s.regs retReg) s.trace := by
  unfold ZeroLeakTerminates; rw [target_run_equiv_zir, hreach]
  have hlive : s.heap.liveCount = 0 := (Heap.totalRc_zero_iff_liveCount_zero s.heap).mp hrc
  simp [runZirFrom, hstep, stepZirInstr, hlive]

/-! ## 6. Concrete End-to-End Proofs, Trap Parity & Negative Controls -/

def balancedPerceusProg : ZirProg :=
  [ .const 1 1, .const 2 42, .alloc 0 2 0, .rc .inc 0,
    .store 0 1 2, .load 3 0 1, .emit 3, .rc .dec 0, .rc .dec 0, .halt 3 ]
theorem balanced_alloc_drop_zero_leak (t : TargetArch) :
    ZeroLeakTerminates t balancedPerceusProg 16 42 [42] := by
  unfold ZeroLeakTerminates; rw [target_run_equiv_zir]; decide
def divByZeroProg : ZirProg := [ .const 0 10, .emit 0, .const 1 0, .sdiv 2 0 1, .halt 2 ]
theorem div_by_zero_trap_four_way (t : TargetArch) :
    runTarget t divByZeroProg 10 = .trapped .divByZero [10] := by
  rw [target_run_equiv_zir]; decide
def oobAccessProg : ZirProg := [ .alloc 0 2 7, .const 1 5, .load 2 0 1, .halt 2 ]
theorem oob_access_trap_four_way (t : TargetArch) :
    runTarget t oobAccessProg 10 = .trapped .oobAccess [] := by
  rw [target_run_equiv_zir]; decide
def useAfterFreeProg : ZirProg := [ .alloc 0 1 9, .rc .dec 0, .const 1 0, .load 2 0 1, .halt 2 ]
theorem uaf_trap_four_way (t : TargetArch) :
    runTarget t useAfterFreeProg 10 = .trapped .useAfterFree [] := by
  rw [target_run_equiv_zir]; decide
def doubleFreeProg : ZirProg := [ .alloc 0 1 9, .rc .dec 0, .rc .dec 0, .halt 0 ]
theorem double_free_trap_four_way (t : TargetArch) :
    runTarget t doubleFreeProg 10 = .trapped .doubleFree [] := by
  rw [target_run_equiv_zir]; decide
def leakyProg : ZirProg := [ .alloc 0 2 5, .const 1 99, .halt 1 ]
theorem neg_ctrl_missing_rcDec_leaks (t : TargetArch) :
    runTarget t leakyProg 10 = .halted 99 [] 1 ∧ ¬ ZeroLeakTerminates t leakyProg 10 99 [] := by
  constructor
  · rw [target_run_equiv_zir]; decide
  · unfold ZeroLeakTerminates; rw [target_run_equiv_zir]; decide
def buggyUnshiftedRiscvProg : List (List RiscvOp) := [ [.li 0 77], [.retReg 0] ]
def const77Prog : ZirProg := [ .const 0 77, .halt 0 ]
theorem neg_ctrl_riscv_x0_unshifted_breaks_equiv :
    runMachineFrom stepRiscvOp (·.pc) (·.trace)
      buggyUnshiftedRiscvProg 4 RiscvState.init ≠ runX86 const77Prog 4 := by
  rw [x86_run_equiv]; decide

end BackendMultiTargetSemanticEquivSound
