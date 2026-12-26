/-
  Wave 82 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w82_lean_08_cold_split_cfg`)
  Repository: ZedPL/zedc
  Module: verify/lean/ColdPathOutOfLineSplitCfgSound.lean

  Hot/Cold Basic-Block Splitting CFG & Perceus Reference-Count Balance Soundness:
  Formally proves that partitioning a CFG into contiguous hot and cold out-of-line
  regions while remapping all block IDs, updating all branch/jump/switch targets and
  SSA phi predecessors, and orienting conditional branch polarity preserves:
    1. Bijective contiguous hot/cold region partitioning (`[0 .. hotCount-1]` hot with
       entry pinned at `0`, `[hotCount .. totalCount-1]` cold) and block/instruction
       conservation.
    2. Exact CFG edge isomorphism and inductive reachability equivalence
       (`Reachable orig src dst ↔ Reachable split (remap src) (remap dst)`), including
       hot and cold exit-block reachability.
    3. Exact lockstep bisimulation and multi-step trace, outcome, register, and heap
       equivalence (`runCfg split k regs heap` matches `runCfg orig k regs heap` on
       outcome, final registers, final heap, and exact observable + RC event trace).
    4. Exact Perceus reference-count conservation (`heap' oid = heap oid + traceRcDelta`)
       and zero-leak Perceus RC balance (`PerceusBalancedCfg`, `ZeroLeakExit`,
       `ZeroLeakTrap`) on every hot exit edge and every cold exit edge.

  Zero-trust guarantees:
  - Pure Lean 4.36 `Init` only (zero Mathlib imports).
  - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `implemented_by`,
    ZERO `partial`, ZERO `native_decide`.
  - Audited via `#print axioms` at the bottom of the file.

  Verify:
    `lean --trust=0 -DwarningAsError=true verify/lean/ColdPathOutOfLineSplitCfgSound.lean`
-/

namespace ZedVerify.ColdPathOutOfLineSplitCfgSound

/-! ## Section 1: Core IR, Perceus RC Heap, Events, Phis, Terminators, and CFG -/

abbrev BlockId := Nat
abbrev Reg := Nat
abbrev ObjId := Nat

inductive Region where
  | hot
  | cold
  deriving DecidableEq, Repr

inductive Val where
  | scalar (n : Int)
  | ptr (oid : ObjId)
  deriving DecidableEq, Repr

def Val.asInt : Val → Int
  | .scalar n => n
  | .ptr oid => Int.ofNat oid

abbrev RegFile := Reg → Val
abbrev Heap := ObjId → Nat

def updateReg (regs : RegFile) (r : Reg) (v : Val) : RegFile :=
  fun x => if x == r then v else regs x

def updateHeap (heap : Heap) (oid : ObjId) (rc : Nat) : Heap :=
  fun x => if x == oid then rc else heap x

inductive Event where
  | obs (tag : Nat) (val : Int)
  | rcAlloc (oid : ObjId)
  | rcDup (oid : ObjId)
  | rcDrop (oid : ObjId) (freed : Bool)
  deriving DecidableEq, Repr

inductive Cond where
  | isZero (r : Reg)
  | isNonZero (r : Reg)
  | eqReg (a b : Reg)
  | neqReg (a b : Reg)
  | ltReg (a b : Reg)
  | geReg (a b : Reg)
  deriving DecidableEq, Repr

def negCond : Cond → Cond
  | .isZero r => .isNonZero r
  | .isNonZero r => .isZero r
  | .eqReg a b => .neqReg a b
  | .neqReg a b => .eqReg a b
  | .ltReg a b => .geReg a b
  | .geReg a b => .ltReg a b

def evalCond (regs : RegFile) : Cond → Bool
  | .isZero r => (regs r).asInt == 0
  | .isNonZero r => (regs r).asInt != 0
  | .eqReg a b => (regs a).asInt == (regs b).asInt
  | .neqReg a b => (regs a).asInt != (regs b).asInt
  | .ltReg a b => decide ((regs a).asInt < (regs b).asInt)
  | .geReg a b => decide ((regs a).asInt ≥ (regs b).asInt)

theorem evalCond_negCond (regs : RegFile) (c : Cond) :
    evalCond regs (negCond c) = !(evalCond regs c) := by
  cases c with
  | isZero r =>
    simp [negCond, evalCond, bne]
  | isNonZero r =>
    simp [negCond, evalCond, bne]
  | eqReg a b =>
    simp [negCond, evalCond, bne]
  | neqReg a b =>
    simp [negCond, evalCond, bne]
  | ltReg a b =>
    simp only [negCond, evalCond]
    by_cases h : (regs a).asInt < (regs b).asInt
    · have hge : ¬ ((regs a).asInt ≥ (regs b).asInt) := by omega
      simp [h, hge]
    · have hge : (regs a).asInt ≥ (regs b).asInt := by omega
      simp [h, hge]
  | geReg a b =>
    simp only [negCond, evalCond]
    by_cases h : (regs a).asInt ≥ (regs b).asInt
    · have hlt : ¬ ((regs a).asInt < (regs b).asInt) := by omega
      simp [h, hlt]
    · have hlt : (regs a).asInt < (regs b).asInt := by omega
      simp [h, hlt]

inductive Instr where
  | constInt (dst : Reg) (v : Int)
  | mov (dst src : Reg)
  | add (dst lhs rhs : Reg)
  | sub (dst lhs rhs : Reg)
  | mul (dst lhs rhs : Reg)
  | emit (tag : Nat) (r : Reg)
  | rcAlloc (dst : Reg) (oid : ObjId)
  | rcDup (r : Reg)
  | rcDrop (r : Reg)
  | rcBorrowRead (dst src : Reg)
  deriving DecidableEq, Repr

structure PhiNode where
  dst : Reg
  incoming : List (BlockId × Reg)
  deriving DecidableEq, Repr

inductive Term where
  | jmp (target : BlockId)
  | br (cond : Cond) (thenTarget elseTarget : BlockId)
  | switch (scrut : Reg) (cases : List (Int × BlockId)) (defaultTarget : BlockId)
  | ret (r : Reg)
  | trap (code : Nat) (r : Reg)
  deriving DecidableEq, Repr

def Term.isExit : Term → Bool
  | .ret _ => true
  | .trap _ _ => true
  | _ => false

structure BasicBlock where
  id : BlockId
  phis : List PhiNode
  body : List Instr
  term : Term
  deriving DecidableEq, Repr

structure Cfg where
  entry : BlockId
  blocks : List BasicBlock
  deriving DecidableEq, Repr

/-! ## Section 2: Operational Semantics (Phis, Perceus RC Body, Step, Multi-Step) -/

def lookupBlock : List BasicBlock → BlockId → Option BasicBlock
  | [], _ => none
  | blk :: rest, bid => if blk.id == bid then some blk else lookupBlock rest bid

def lookupPhiIncoming (prev : BlockId) : List (BlockId × Reg) → Option Reg
  | [] => none
  | (p, r) :: rest => if p == prev then some r else lookupPhiIncoming prev rest

def evalPhisAux (prev : BlockId) (origRegs : RegFile) : List PhiNode → RegFile → Option RegFile
  | [], cur => some cur
  | phi :: rest, cur =>
    match lookupPhiIncoming prev phi.incoming with
    | some srcReg => evalPhisAux prev origRegs rest (updateReg cur phi.dst (origRegs srcReg))
    | none => none

def evalPhis (prevOpt : Option BlockId) (phis : List PhiNode) (regs : RegFile) : Option RegFile :=
  match prevOpt, phis with
  | none, [] => some regs
  | none, _ :: _ => none
  | some prev, ps => evalPhisAux prev regs ps regs

inductive ExecResult where
  | ok (regs : RegFile) (heap : Heap) (trace : List Event)
  | rcFault (trace : List Event)

def execInstr (regs : RegFile) (heap : Heap) (tr : List Event) : Instr → ExecResult
  | .constInt dst v =>
    .ok (updateReg regs dst (.scalar v)) heap tr
  | .mov dst src =>
    .ok (updateReg regs dst (regs src)) heap tr
  | .add dst lhs rhs =>
    .ok (updateReg regs dst (.scalar ((regs lhs).asInt + (regs rhs).asInt))) heap tr
  | .sub dst lhs rhs =>
    .ok (updateReg regs dst (.scalar ((regs lhs).asInt - (regs rhs).asInt))) heap tr
  | .mul dst lhs rhs =>
    .ok (updateReg regs dst (.scalar ((regs lhs).asInt * (regs rhs).asInt))) heap tr
  | .emit tag r =>
    .ok regs heap (tr ++ [.obs tag (regs r).asInt])
  | .rcAlloc dst oid =>
    if heap oid == 0 then
      .ok (updateReg regs dst (.ptr oid)) (updateHeap heap oid 1) (tr ++ [.rcAlloc oid])
    else
      .rcFault tr
  | .rcDup r =>
    match regs r with
    | .ptr oid =>
      if heap oid > 0 then
        .ok regs (updateHeap heap oid (heap oid + 1)) (tr ++ [.rcDup oid])
      else
        .rcFault tr
    | .scalar _ => .rcFault tr
  | .rcDrop r =>
    match regs r with
    | .ptr oid =>
      if heap oid > 0 then
        let newRc := heap oid - 1
        .ok regs (updateHeap heap oid newRc) (tr ++ [.rcDrop oid (newRc == 0)])
      else
        .rcFault tr
    | .scalar _ => .rcFault tr
  | .rcBorrowRead dst src =>
    match regs src with
    | .ptr oid =>
      if heap oid > 0 then
        .ok (updateReg regs dst (.scalar (Int.ofNat oid))) heap tr
      else
        .rcFault tr
    | .scalar _ => .rcFault tr

def execBody (regs : RegFile) (heap : Heap) (tr : List Event) : List Instr → ExecResult
  | [] => .ok regs heap tr
  | ins :: rest =>
    match execInstr regs heap tr ins with
    | .ok regs' heap' tr' => execBody regs' heap' tr' rest
    | .rcFault tr' => .rcFault tr'

def lookupSwitchCase (v : Int) : List (Int × BlockId) → Option BlockId
  | [] => none
  | (k, tgt) :: rest => if k == v then some tgt else lookupSwitchCase v rest

inductive Outcome where
  | returned (val : Val)
  | trapped (code : Nat) (val : Val)
  | rcFault
  | cfgFault
  | fuelOut
  deriving DecidableEq, Repr

structure RunState where
  pc : BlockId
  prevPc : Option BlockId
  regs : RegFile
  heap : Heap
  trace : List Event

structure FinalResult where
  outcome : Outcome
  exitBlock : BlockId
  regs : RegFile
  heap : Heap
  trace : List Event

inductive StepResult where
  | cont (next : RunState)
  | done (res : FinalResult)

def stepCfg (cfg : Cfg) (st : RunState) : StepResult :=
  match lookupBlock cfg.blocks st.pc with
  | none =>
    .done { outcome := .cfgFault, exitBlock := st.pc, regs := st.regs, heap := st.heap, trace := st.trace }
  | some blk =>
    match evalPhis st.prevPc blk.phis st.regs with
    | none =>
      .done { outcome := .cfgFault, exitBlock := st.pc, regs := st.regs, heap := st.heap, trace := st.trace }
    | some regsAfterPhi =>
      match execBody regsAfterPhi st.heap st.trace blk.body with
      | .rcFault tr' =>
        .done { outcome := .rcFault, exitBlock := st.pc, regs := regsAfterPhi, heap := st.heap, trace := tr' }
      | .ok regs' heap' tr' =>
        match blk.term with
        | .jmp tgt =>
          .cont { pc := tgt, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' }
        | .br cond tTgt eTgt =>
          let nextPc := if evalCond regs' cond then tTgt else eTgt
          .cont { pc := nextPc, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' }
        | .switch scrut cases defTgt =>
          let nextPc := match lookupSwitchCase (regs' scrut).asInt cases with
            | some tgt => tgt
            | none => defTgt
          .cont { pc := nextPc, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' }
        | .ret r =>
          .done { outcome := .returned (regs' r), exitBlock := st.pc, regs := regs', heap := heap', trace := tr' }
        | .trap code r =>
          .done { outcome := .trapped code (regs' r), exitBlock := st.pc, regs := regs', heap := heap', trace := tr' }

def runCfgFrom (cfg : Cfg) : Nat → RunState → FinalResult
  | 0, st =>
    { outcome := .fuelOut, exitBlock := st.pc, regs := st.regs, heap := st.heap, trace := st.trace }
  | fuel + 1, st =>
    match stepCfg cfg st with
    | .done res => res
    | .cont st' => runCfgFrom cfg fuel st'

def runCfg (cfg : Cfg) (fuel : Nat) (regs : RegFile) (heap : Heap) : FinalResult :=
  runCfgFrom cfg fuel { pc := cfg.entry, prevPc := none, regs := regs, heap := heap, trace := [] }

/-! ## Section 3: CFG Edges, Exit Classification, and Inductive Reachability -/

def termTargets : Term → List BlockId
  | .jmp t => [t]
  | .br _ t e => [t, e]
  | .switch _ cases d => cases.map Prod.snd ++ [d]
  | .ret _ => []
  | .trap _ _ => []

def CfgEdge (cfg : Cfg) (src dst : BlockId) : Prop :=
  ∃ blk, lookupBlock cfg.blocks src = some blk ∧ dst ∈ termTargets blk.term

inductive Reachable (cfg : Cfg) : BlockId → BlockId → Prop where
  | refl (b : BlockId) : Reachable cfg b b
  | step {a b c : BlockId} : CfgEdge cfg a b → Reachable cfg b c → Reachable cfg a c

theorem Reachable.trans {cfg : Cfg} {a b c : BlockId}
    (hab : Reachable cfg a b) (hbc : Reachable cfg b c) : Reachable cfg a c := by
  induction hab with
  | refl _ => exact hbc
  | step h _ ih => exact .step h (ih hbc)

def IsExitBlock (cfg : Cfg) (b : BlockId) : Prop :=
  ∃ blk, lookupBlock cfg.blocks b = some blk ∧ blk.term.isExit = true

def HasUniqueBlockIds (blocks : List BasicBlock) : Prop :=
  (blocks.map BasicBlock.id).Nodup

def hasUniqueBlockIdsBool : List BasicBlock → Bool
  | [] => true
  | blk :: rest => !(rest.any (fun b => b.id == blk.id)) && hasUniqueBlockIdsBool rest

theorem hasUniqueBlockIdsBool_sound :
    ∀ blocks, hasUniqueBlockIdsBool blocks = true → HasUniqueBlockIds blocks
  | [], _ => List.nodup_nil
  | blk :: rest, h => by
    simp only [hasUniqueBlockIdsBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hnot, hrest⟩
    have ih := hasUniqueBlockIdsBool_sound rest hrest
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hbid⟩
    have hany : rest.any (fun b => b.id == blk.id) = true := by
      rw [List.any_eq_true]
      exact ⟨b, hb, beq_iff_eq.mpr hbid⟩
    rw [hany] at hnot
    cases hnot

/-! ## Section 4: Hot/Cold Out-of-Line Partitioning & Bijective Target Remapping -/

def effectiveCold (entry : BlockId) (isCold : BlockId → Bool) (b : BlockId) : Bool :=
  if b == entry then false else isCold b

def blockRegion (entry : BlockId) (isCold : BlockId → Bool) (b : BlockId) : Region :=
  if effectiveCold entry isCold b then .cold else .hot

def hotPartitionBlocks (cfg : Cfg) (isCold : BlockId → Bool) : List BasicBlock :=
  cfg.blocks.filter (fun b => b.id == cfg.entry) ++
  cfg.blocks.filter (fun b => b.id != cfg.entry && !(isCold b.id))

def coldPartitionBlocks (cfg : Cfg) (isCold : BlockId → Bool) : List BasicBlock :=
  cfg.blocks.filter (fun b => b.id != cfg.entry && isCold b.id)

def orderedPartitionBlocks (cfg : Cfg) (isCold : BlockId → Bool) : List BasicBlock :=
  hotPartitionBlocks cfg isCold ++ coldPartitionBlocks cfg isCold

def layoutOrder (cfg : Cfg) (isCold : BlockId → Bool) : List BlockId :=
  (orderedPartitionBlocks cfg isCold).map BasicBlock.id

def hotRegionSize (cfg : Cfg) (isCold : BlockId → Bool) : Nat :=
  (hotPartitionBlocks cfg isCold).length

def splitRegion (hotCount : Nat) (b' : BlockId) : Region :=
  if b' < hotCount then .hot else .cold

def findIdx? : List BlockId → BlockId → Option Nat
  | [], _ => none
  | a :: as, x =>
    if a == x then some 0
    else (findIdx? as x).map (· + 1)

/-- Globally injective block-ID remapping induced by `layoutIds`:
    maps every `x ∈ layoutIds` to its contiguous index `i < layoutIds.length`,
    and every `x ∉ layoutIds` injectively above `layoutIds.length`. -/
def remapId (layoutIds : List BlockId) (x : BlockId) : BlockId :=
  match findIdx? layoutIds x with
  | some i => i
  | none => layoutIds.length + x

def remapPhi (f : BlockId → BlockId) (phi : PhiNode) : PhiNode :=
  { phi with incoming := phi.incoming.map (fun (p, r) => (f p, r)) }

def orientAndRemapTerm (effCold : BlockId → Bool) (f : BlockId → BlockId) : Term → Term
  | .jmp t => .jmp (f t)
  | .br c t e =>
    if effCold t && !(effCold e) then
      .br (negCond c) (f e) (f t)
    else
      .br c (f t) (f e)
  | .switch s cases d =>
    .switch s (cases.map (fun (k, t) => (k, f t))) (f d)
  | .ret r => .ret r
  | .trap code r => .trap code r

def remapBlock (effCold : BlockId → Bool) (f : BlockId → BlockId) (blk : BasicBlock) : BasicBlock :=
  { id := f blk.id
    phis := blk.phis.map (remapPhi f)
    body := blk.body
    term := orientAndRemapTerm effCold f blk.term }

def splitHotColdCfg (cfg : Cfg) (isCold : BlockId → Bool) : Cfg :=
  let ordered := orderedPartitionBlocks cfg isCold
  let layoutIds := ordered.map BasicBlock.id
  let f := remapId layoutIds
  let effCold := effectiveCold cfg.entry isCold
  { entry := f cfg.entry
    blocks := ordered.map (remapBlock effCold f) }

/-! ## Section 5: Bijection, Contiguous Region Separation, and Lookup Lemmas -/

theorem findIdx?_eq_some_iff_mem :
    ∀ (xs : List BlockId) (x : BlockId), (∃ i, findIdx? xs x = some i) ↔ x ∈ xs
  | [], x => by simp [findIdx?]
  | a :: as, x => by
    simp only [findIdx?, List.mem_cons]
    by_cases h : a = x
    · subst h
      simp
    · have hne : (a == x) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨i, hi⟩
        cases hrec : findIdx? as x with
        | none => rw [hrec] at hi; cases hi
        | some j =>
          right
          exact (findIdx?_eq_some_iff_mem as x).mp ⟨j, hrec⟩
      · rintro (rfl | hmem)
        · exact absurd rfl h
        · obtain ⟨j, hj⟩ := (findIdx?_eq_some_iff_mem as x).mpr hmem
          exact ⟨j + 1, by simp [hj]⟩

theorem findIdx?_none_iff_not_mem (xs : List BlockId) (x : BlockId) :
    findIdx? xs x = none ↔ x ∉ xs := by
  constructor
  · intro hnone hmem
    obtain ⟨i, hi⟩ := (findIdx?_eq_some_iff_mem xs x).mpr hmem
    rw [hnone] at hi
    cases hi
  · intro hnotmem
    cases h : findIdx? xs x with
    | none => rfl
    | some i =>
      exact absurd ((findIdx?_eq_some_iff_mem xs x).mp ⟨i, h⟩) hnotmem

theorem findIdx?_lt_length :
    ∀ (xs : List BlockId) (x : BlockId) (i : Nat), findIdx? xs x = some i → i < xs.length
  | [], _, _, h => by simp [findIdx?] at h
  | a :: as, x, i, h => by
    simp only [findIdx?] at h
    by_cases hax : (a == x) = true
    · simp only [hax, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact Nat.zero_lt_succ _
    · simp only [hax, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : findIdx? as x with
      | none => rw [hrec] at h; cases h
      | some j =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact Nat.succ_lt_succ (findIdx?_lt_length as x j hrec)

theorem findIdx?_getElem :
    ∀ (xs : List BlockId) (x : BlockId) (i : Nat) (h : findIdx? xs x = some i),
      xs[i]'(findIdx?_lt_length xs x i h) = x
  | [], _, _, h => by simp [findIdx?] at h
  | a :: as, x, i, h => by
    simp only [findIdx?] at h
    by_cases hax : (a == x) = true
    · have haeq : a = x := beq_iff_eq.mp hax
      simp only [hax, ↓reduceIte, Option.some.injEq] at h
      subst h
      simpa using haeq
    · simp only [hax, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : findIdx? as x with
      | none => rw [hrec] at h; cases h
      | some j =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact findIdx?_getElem as x j hrec

theorem findIdx?_injective_val (xs : List BlockId) {x y : BlockId} {i : Nat}
    (hx : findIdx? xs x = some i) (hy : findIdx? xs y = some i) : x = y := by
  have h1 := findIdx?_getElem xs x i hx
  have h2 := findIdx?_getElem xs y i hy
  rw [← h1, ← h2]

theorem remapId_injective (layoutIds : List BlockId) :
    ∀ x y, remapId layoutIds x = remapId layoutIds y → x = y := by
  intro x y h
  simp only [remapId] at h
  cases hx : findIdx? layoutIds x with
  | some ix =>
    cases hy : findIdx? layoutIds y with
    | some iy =>
      simp only [hx, hy] at h
      subst h
      exact findIdx?_injective_val layoutIds hx hy
    | none =>
      simp only [hx, hy] at h
      have hlt := findIdx?_lt_length layoutIds x ix hx
      exact absurd h (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
  | none =>
    cases hy : findIdx? layoutIds y with
    | some iy =>
      simp only [hx, hy] at h
      have hlt := findIdx?_lt_length layoutIds y iy hy
      exact absurd h.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
    | none =>
      simp only [hx, hy] at h
      exact Nat.add_left_cancel h

theorem remapId_eq_iff (layoutIds : List BlockId) (x y : BlockId) :
    (remapId layoutIds x == remapId layoutIds y) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : remapId layoutIds x ≠ remapId layoutIds y :=
      fun heq => h (remapId_injective layoutIds x y heq)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

theorem findIdx?_append_left :
    ∀ (xs ys : List BlockId) (x : BlockId) (i : Nat),
      findIdx? xs x = some i → findIdx? (xs ++ ys) x = some i
  | [], _, _, _, h => by simp [findIdx?] at h
  | a :: as, ys, x, i, h => by
    simp only [findIdx?] at h
    simp only [List.cons_append, findIdx?]
    by_cases hax : (a == x) = true
    · simp only [hax, ↓reduceIte] at h ⊢
      exact h
    · simp only [hax, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hrec : findIdx? as x with
      | none => rw [hrec] at h; cases h
      | some j =>
        rw [hrec] at h
        rw [findIdx?_append_left as ys x j hrec]
        exact h

theorem findIdx?_append_right :
    ∀ (xs ys : List BlockId) (x : BlockId) (j : Nat),
      x ∉ xs → findIdx? ys x = some j → findIdx? (xs ++ ys) x = some (xs.length + j)
  | [], ys, x, j, _, hy => by simpa using hy
  | a :: as, ys, x, j, hnot, hy => by
    have hne : a ≠ x := fun heq => hnot (by subst heq; exact List.mem_cons_self)
    have hnot' : x ∉ as := fun hmem => hnot (List.mem_cons_of_mem a hmem)
    simp only [List.cons_append, findIdx?, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    rw [findIdx?_append_right as ys x j hnot' hy]
    simp [Nat.succ_add]

theorem lookupBlock_mem {blocks : List BasicBlock} {bid : BlockId} {blk : BasicBlock}
    (h : lookupBlock blocks bid = some blk) : blk ∈ blocks ∧ blk.id = bid := by
  induction blocks with
  | nil => simp [lookupBlock] at h
  | cons b rest ih =>
    simp only [lookupBlock] at h
    by_cases hEq : (b.id == bid) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, beq_iff_eq.mp hEq⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hmem, hid⟩ := ih h
      exact ⟨List.mem_cons_of_mem b hmem, hid⟩

theorem lookupBlock_of_mem_nodup {blocks : List BasicBlock}
    (hnodup : HasUniqueBlockIds blocks) {blk : BasicBlock} (hmem : blk ∈ blocks) :
    lookupBlock blocks blk.id = some blk := by
  induction blocks with
  | nil => cases hmem
  | cons b rest ih =>
    simp only [HasUniqueBlockIds, List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hrest⟩
    simp only [lookupBlock]
    cases hmem with
    | head => simp
    | tail _ htail =>
      have hne : b.id ≠ blk.id := by
        intro heq
        apply hnotmem
        rw [heq]
        exact List.mem_map_of_mem htail
      simp [beq_false_of_ne hne, ih hrest htail]

theorem lookupBlock_none_iff {blocks : List BasicBlock} {bid : BlockId} :
    lookupBlock blocks bid = none ↔ ∀ blk ∈ blocks, blk.id ≠ bid := by
  induction blocks with
  | nil => simp [lookupBlock]
  | cons b rest ih =>
    simp only [lookupBlock, List.mem_cons, forall_eq_or_imp]
    by_cases hEq : b.id = bid
    · subst hEq
      simp
    · simp [beq_false_of_ne hEq, hEq, ih]

/-! ### Partition Preservation Lemmas -/

theorem mem_orderedPartitionBlocks_iff (cfg : Cfg) (isCold : BlockId → Bool) (blk : BasicBlock) :
    blk ∈ orderedPartitionBlocks cfg isCold ↔ blk ∈ cfg.blocks := by
  simp only [orderedPartitionBlocks, hotPartitionBlocks, coldPartitionBlocks,
    List.mem_append, List.mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases he : blk.id == cfg.entry
    · left; left; exact ⟨h, he⟩
    · have hne : (blk.id != cfg.entry) = true := by
        simp [bne, he]
      cases hc : isCold blk.id
      · left; right; exact ⟨h, by simp [hne]⟩
      · right; exact ⟨h, by simp [hne]⟩

theorem nodup_filter_map_id {blocks : List BasicBlock} (p : BasicBlock → Bool)
    (hnodup : HasUniqueBlockIds blocks) : HasUniqueBlockIds (blocks.filter p) := by
  induction blocks with
  | nil => exact List.nodup_nil
  | cons b rest ih =>
    simp only [HasUniqueBlockIds, List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hrest⟩
    simp only [List.filter]
    cases hp : p b
    · exact ih hrest
    · simp only [HasUniqueBlockIds, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hxid⟩
      rw [List.mem_filter] at hx
      exact hnot (List.mem_map.mpr ⟨x, hx.1, hxid⟩)

theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a, a ∈ xs → a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hx.2 (fun z hz => hdisj z (List.mem_cons_of_mem a hz))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj a List.mem_cons_self h2

theorem orderedPartitionBlocks_nodup (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) :
    HasUniqueBlockIds (orderedPartitionBlocks cfg isCold) := by
  unfold HasUniqueBlockIds orderedPartitionBlocks hotPartitionBlocks coldPartitionBlocks
  rw [List.map_append, List.map_append]
  have h1 := nodup_filter_map_id (fun b => b.id == cfg.entry) hnodup
  have h2 := nodup_filter_map_id (fun b => b.id != cfg.entry && !(isCold b.id)) hnodup
  have h3 := nodup_filter_map_id (fun b => b.id != cfg.entry && isCold b.id) hnodup
  have h12 : ((cfg.blocks.filter (fun b => b.id == cfg.entry)).map BasicBlock.id ++
      (cfg.blocks.filter (fun b => b.id != cfg.entry && !(isCold b.id))).map BasicBlock.id).Nodup := by
    apply nodup_append_of_disjoint h1 h2
    intro a ha1 ha2
    rw [List.mem_map] at ha1 ha2
    rcases ha1 with ⟨x, hx, rfl⟩
    rcases ha2 with ⟨y, hy, hyx⟩
    rw [List.mem_filter] at hx hy
    have hxEq : x.id = cfg.entry := beq_iff_eq.mp hx.2
    simp only [Bool.and_eq_true, bne_iff_ne] at hy
    exact hy.2.1 (hyx.trans hxEq)
  apply nodup_append_of_disjoint h12 h3
  intro a ha12 ha3
  rw [List.mem_append] at ha12
  rw [List.mem_map] at ha3
  rcases ha3 with ⟨z, hz, rfl⟩
  rw [List.mem_filter] at hz
  simp only [Bool.and_eq_true, bne_iff_ne] at hz
  rcases ha12 with ha1 | ha2
  · rw [List.mem_map] at ha1
    rcases ha1 with ⟨x, hx, hxz⟩
    rw [List.mem_filter] at hx
    have hxEq : x.id = cfg.entry := beq_iff_eq.mp hx.2
    exact hz.2.1 (hxz.symm.trans hxEq)
  · rw [List.mem_map] at ha2
    rcases ha2 with ⟨y, hy, hyz⟩
    rw [List.mem_filter] at hy
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
    rw [hyz] at hy
    rw [hz.2.2] at hy
    cases hy.2.2

theorem lookupBlock_orderedPartition (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (bid : BlockId) :
    lookupBlock (orderedPartitionBlocks cfg isCold) bid = lookupBlock cfg.blocks bid := by
  cases h : lookupBlock cfg.blocks bid with
  | some blk =>
    obtain ⟨hmem, hid⟩ := lookupBlock_mem h
    subst hid
    exact lookupBlock_of_mem_nodup (orderedPartitionBlocks_nodup cfg isCold hnodup)
      ((mem_orderedPartitionBlocks_iff cfg isCold blk).mpr hmem)
  | none =>
    rw [lookupBlock_none_iff] at h ⊢
    intro blk hmem
    exact h blk ((mem_orderedPartitionBlocks_iff cfg isCold blk).mp hmem)

theorem lookupBlock_map_remap (blocks : List BasicBlock) (effCold : BlockId → Bool)
    (f : BlockId → BlockId) (hinj : ∀ x y, f x = f y → x = y) (bid : BlockId) :
    lookupBlock (blocks.map (remapBlock effCold f)) (f bid) =
    (lookupBlock blocks bid).map (remapBlock effCold f) := by
  induction blocks with
  | nil => simp [lookupBlock]
  | cons b rest ih =>
    simp only [List.map_cons, lookupBlock]
    by_cases hEq : b.id = bid
    · subst hEq
      simp [remapBlock]
    · have hne : f b.id ≠ f bid := fun heq => hEq (hinj b.id bid heq)
      simp [remapBlock, beq_false_of_ne hEq, beq_false_of_ne hne, ih]

theorem lookupBlock_split (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (bid : BlockId) :
    let layoutIds := layoutOrder cfg isCold
    let f := remapId layoutIds
    let effCold := effectiveCold cfg.entry isCold
    lookupBlock (splitHotColdCfg cfg isCold).blocks (f bid) =
    (lookupBlock cfg.blocks bid).map (remapBlock effCold f) := by
  simp only [splitHotColdCfg, layoutOrder]
  rw [lookupBlock_map_remap _ _ _ (remapId_injective _)]
  rw [lookupBlock_orderedPartition cfg isCold hnodup bid]

theorem lookupBlock_split_none_of_not_image (cfg : Cfg) (isCold : BlockId → Bool) (b' : BlockId)
    (hnot : ∀ b, b ∈ cfg.blocks.map BasicBlock.id → remapId (layoutOrder cfg isCold) b ≠ b') :
    lookupBlock (splitHotColdCfg cfg isCold).blocks b' = none := by
  rw [lookupBlock_none_iff]
  intro blk' hmem
  simp only [splitHotColdCfg, List.mem_map] at hmem
  rcases hmem with ⟨blk, hblk, rfl⟩
  have horig : blk ∈ cfg.blocks := (mem_orderedPartitionBlocks_iff cfg isCold blk).mp hblk
  exact hnot blk.id (List.mem_map_of_mem horig)

/-! ### Structural Theorems: Entry Pinning, Contiguous Hot/Cold Separation, and Conservation -/

/-- Entry block is pinned to block ID `0` (first block in the hot region) whenever present. -/
theorem splitHotCold_entry_pinned_zero (cfg : Cfg) (isCold : BlockId → Bool)
    (hentry : ∃ blk, blk ∈ cfg.blocks ∧ blk.id = cfg.entry) :
    (splitHotColdCfg cfg isCold).entry = 0 := by
  rcases hentry with ⟨blk, hmem, hid⟩
  have hfilt : blk ∈ cfg.blocks.filter (fun b => b.id == cfg.entry) :=
    List.mem_filter.mpr ⟨hmem, beq_iff_eq.mpr hid⟩
  cases hlist : cfg.blocks.filter (fun b => b.id == cfg.entry) with
  | nil => rw [hlist] at hfilt; cases hfilt
  | cons hd tl =>
    have hhd_mem : hd ∈ cfg.blocks.filter (fun b => b.id == cfg.entry) := by
      rw [hlist]; exact List.mem_cons_self
    have hhd_id : hd.id = cfg.entry := beq_iff_eq.mp (List.mem_filter.mp hhd_mem).2
    simp only [splitHotColdCfg, orderedPartitionBlocks, hotPartitionBlocks, hlist,
      List.cons_append, List.map_cons, remapId, findIdx?, hhd_id, beq_self_eq_true, ↓reduceIte]

/-- Every hot block maps strictly inside `[0, hotCount)`, and every cold block maps
    inside `[hotCount, totalCount)`. Zero mixing between hot and cold regions! -/
theorem splitHotCold_contiguous_regions (cfg : Cfg) (isCold : BlockId → Bool)
    (blk : BasicBlock) (hmem : blk ∈ cfg.blocks) :
    (effectiveCold cfg.entry isCold blk.id = false →
      remapId (layoutOrder cfg isCold) blk.id < hotRegionSize cfg isCold) ∧
    (effectiveCold cfg.entry isCold blk.id = true →
      hotRegionSize cfg isCold ≤ remapId (layoutOrder cfg isCold) blk.id ∧
      remapId (layoutOrder cfg isCold) blk.id < (orderedPartitionBlocks cfg isCold).length) := by
  have hhot_ids_len :
      ((hotPartitionBlocks cfg isCold).map BasicBlock.id).length = hotRegionSize cfg isCold :=
    List.length_map _
  have hlayout_eq : layoutOrder cfg isCold =
      (hotPartitionBlocks cfg isCold).map BasicBlock.id ++
      (coldPartitionBlocks cfg isCold).map BasicBlock.id := by
    simp [layoutOrder, orderedPartitionBlocks, List.map_append]
  constructor
  · intro hhot
    have hmem_hot : blk ∈ hotPartitionBlocks cfg isCold := by
      simp only [hotPartitionBlocks, List.mem_append, List.mem_filter]
      by_cases he : blk.id == cfg.entry
      · left; exact ⟨hmem, he⟩
      · right
        simp only [effectiveCold, he, Bool.false_eq_true, ↓reduceIte] at hhot
        exact ⟨hmem, by simp [bne, he, hhot]⟩
    have hid_hot : blk.id ∈ (hotPartitionBlocks cfg isCold).map BasicBlock.id :=
      List.mem_map_of_mem hmem_hot
    obtain ⟨i, hi⟩ := (findIdx?_eq_some_iff_mem _ _).mpr hid_hot
    have hlt : i < hotRegionSize cfg isCold := by
      rw [← hhot_ids_len]
      exact findIdx?_lt_length _ _ _ hi
    have hfind : findIdx? (layoutOrder cfg isCold) blk.id = some i := by
      rw [hlayout_eq]
      exact findIdx?_append_left _ _ _ _ hi
    simp only [remapId, hfind]
    exact hlt
  · intro hcold
    have hne_entry : (blk.id == cfg.entry) = false := by
      cases he : (blk.id == cfg.entry)
      · rfl
      · simp [effectiveCold, he] at hcold
    have hisCold : isCold blk.id = true := by
      simpa [effectiveCold, hne_entry] using hcold
    have hmem_cold : blk ∈ coldPartitionBlocks cfg isCold := by
      simp only [coldPartitionBlocks, List.mem_filter]
      exact ⟨hmem, by simp [bne, hne_entry, hisCold]⟩
    have hid_cold : blk.id ∈ (coldPartitionBlocks cfg isCold).map BasicBlock.id :=
      List.mem_map_of_mem hmem_cold
    have hnot_hot : blk.id ∉ (hotPartitionBlocks cfg isCold).map BasicBlock.id := by
      intro hmem_hot_id
      rw [List.mem_map] at hmem_hot_id
      rcases hmem_hot_id with ⟨b, hb, hbid⟩
      simp only [hotPartitionBlocks, List.mem_append, List.mem_filter] at hb
      rcases hb with ⟨_, hbe⟩ | ⟨_, hcond⟩
      · rw [hbid] at hbe
        rw [hne_entry] at hbe
        cases hbe
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rw [hbid, hisCold] at hcond
        cases hcond.2
    obtain ⟨j, hj⟩ := (findIdx?_eq_some_iff_mem _ _).mpr hid_cold
    have hj_lt : j < (coldPartitionBlocks cfg isCold).length := by
      have := findIdx?_lt_length _ _ _ hj
      rwa [List.length_map] at this
    have hfind : findIdx? (layoutOrder cfg isCold) blk.id = some (hotRegionSize cfg isCold + j) := by
      rw [hlayout_eq, ← hhot_ids_len]
      exact findIdx?_append_right _ _ _ _ hnot_hot hj
    simp only [remapId, hfind]
    have htot_eq : (orderedPartitionBlocks cfg isCold).length =
        hotRegionSize cfg isCold + (coldPartitionBlocks cfg isCold).length := by
      simp [hotRegionSize, orderedPartitionBlocks, List.length_append]
    exact ⟨Nat.le_add_right _ _, by rw [htot_eq]; exact Nat.add_lt_add_left hj_lt _⟩

/-- Region classification is preserved identically under hot/cold splitting. -/
theorem splitHotCold_region_preserved (cfg : Cfg) (isCold : BlockId → Bool)
    (blk : BasicBlock) (hmem : blk ∈ cfg.blocks) :
    splitRegion (hotRegionSize cfg isCold) (remapId (layoutOrder cfg isCold) blk.id) =
    blockRegion cfg.entry isCold blk.id := by
  have ⟨hhot, hcold⟩ := splitHotCold_contiguous_regions cfg isCold blk hmem
  unfold splitRegion blockRegion
  cases heff : effectiveCold cfg.entry isCold blk.id
  · have hlt := hhot heff
    simp [hlt]
  · have ⟨hge, _⟩ := hcold heff
    have hnotlt : ¬ (remapId (layoutOrder cfg isCold) blk.id < hotRegionSize cfg isCold) :=
      Nat.not_lt.mpr hge
    simp [hnotlt]

/-- Block count conservation: hot/cold partitioning neither drops nor duplicates blocks. -/
theorem splitHotCold_block_count_conserved (cfg : Cfg) (isCold : BlockId → Bool) :
    (splitHotColdCfg cfg isCold).blocks.length = cfg.blocks.length := by
  simp only [splitHotColdCfg, List.length_map, orderedPartitionBlocks, hotPartitionBlocks,
    coldPartitionBlocks, List.length_append]
  induction cfg.blocks with
  | nil => simp
  | cons b rest ih =>
    simp only [List.filter_cons]
    cases he : (b.id == cfg.entry)
    · have hne : (b.id != cfg.entry) = true := by simp [bne, he]
      cases hc : isCold b.id <;> simp [hne] <;> omega
    · have hne : (b.id != cfg.entry) = false := by simp [bne, he]
      simp [hne]
      omega

/-- Instruction count conservation: total instructions across all blocks are preserved exactly. -/
def totalInstrCount (blocks : List BasicBlock) : Nat :=
  blocks.foldl (fun acc b => acc + b.body.length) 0

theorem totalInstrCount_append (xs ys : List BasicBlock) :
    totalInstrCount (xs ++ ys) = totalInstrCount xs + totalInstrCount ys := by
  unfold totalInstrCount
  have aux : ∀ (l : List BasicBlock) (init : Nat),
      l.foldl (fun acc b => acc + b.body.length) init =
      init + l.foldl (fun acc b => acc + b.body.length) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + a.body.length), ih a.body.length]
      omega
  rw [List.foldl_append, aux ys]

theorem totalInstrCount_map_remap (blocks : List BasicBlock) (effCold : BlockId → Bool)
    (f : BlockId → BlockId) :
    totalInstrCount (blocks.map (remapBlock effCold f)) = totalInstrCount blocks := by
  unfold totalInstrCount
  have aux : ∀ (l : List BasicBlock) (init : Nat),
      (l.map (remapBlock effCold f)).foldl (fun acc b => acc + b.body.length) init =
      l.foldl (fun acc b => acc + b.body.length) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, remapBlock]
      exact ih _
  exact aux blocks 0

theorem splitHotCold_instr_count_conserved (cfg : Cfg) (isCold : BlockId → Bool) :
    totalInstrCount (splitHotColdCfg cfg isCold).blocks = totalInstrCount cfg.blocks := by
  simp only [splitHotColdCfg]
  rw [totalInstrCount_map_remap]
  simp only [orderedPartitionBlocks, hotPartitionBlocks, coldPartitionBlocks,
    totalInstrCount_append]
  induction cfg.blocks with
  | nil => simp [totalInstrCount]
  | cons b rest ih =>
    have hcons : ∀ (l : List BasicBlock) (x : BasicBlock),
        totalInstrCount (x :: l) = x.body.length + totalInstrCount l := by
      intro l x
      have := totalInstrCount_append [x] l
      simpa [totalInstrCount] using this
    simp only [List.filter_cons]
    cases he : (b.id == cfg.entry)
    · have hne : (b.id != cfg.entry) = true := by simp [bne, he]
      cases hc : isCold b.id <;> simp [hne, hcons] <;> omega
    · have hne : (b.id != cfg.entry) = false := by simp [bne, he]
      simp [hne, hcons]
      omega

/-! ## Section 6: Exact CFG Edge Isomorphism and Reachability Preservation -/

theorem mem_termTargets_orientAndRemap (effCold : BlockId → Bool) (f : BlockId → BlockId)
    (term : Term) (dst' : BlockId) :
    dst' ∈ termTargets (orientAndRemapTerm effCold f term) ↔
    ∃ dst, dst ∈ termTargets term ∧ f dst = dst' := by
  cases term with
  | jmp t =>
    simp only [orientAndRemapTerm, termTargets, List.mem_singleton]
    constructor
    · intro h; exact ⟨t, rfl, h.symm⟩
    · rintro ⟨d, rfl, h⟩; exact h.symm
  | br c t e =>
    simp only [orientAndRemapTerm]
    by_cases hflip : (effCold t && !(effCold e)) = true
    · simp only [hflip, ↓reduceIte, termTargets, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨e, Or.inr rfl, rfl⟩
        · exact ⟨t, Or.inl rfl, rfl⟩
      · rintro ⟨d, rfl | rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
    · simp only [hflip, Bool.false_eq_true, ↓reduceIte, termTargets, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨t, Or.inl rfl, rfl⟩
        · exact ⟨e, Or.inr rfl, rfl⟩
      · rintro ⟨d, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
  | switch s cases d =>
    simp only [orientAndRemapTerm, termTargets, List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · rintro (⟨⟨k, t'⟩, ⟨⟨k0, t0⟩, hmem, hpair⟩, rfl⟩ | rfl)
      · simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨_, rfl⟩
        exact ⟨t0, Or.inl ⟨(k0, t0), hmem, rfl⟩, rfl⟩
      · exact ⟨d, Or.inr rfl, rfl⟩
    · rintro ⟨dst, (⟨⟨k0, t0⟩, hmem, rfl⟩ | rfl), rfl⟩
      · left
        exact ⟨(k0, f t0), ⟨(k0, t0), hmem, rfl⟩, rfl⟩
      · right; rfl
  | ret r =>
    simp [orientAndRemapTerm, termTargets]
  | trap code r =>
    simp [orientAndRemapTerm, termTargets]

theorem splitHotCold_edge_iff (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (src dst : BlockId) :
    let f := remapId (layoutOrder cfg isCold)
    CfgEdge cfg src dst ↔ CfgEdge (splitHotColdCfg cfg isCold) (f src) (f dst) := by
  intro f
  constructor
  · rintro ⟨blk, hlook, hmem⟩
    refine ⟨remapBlock (effectiveCold cfg.entry isCold) f blk, ?_, ?_⟩
    · rw [lookupBlock_split cfg isCold hnodup src, hlook]
      rfl
    · exact (mem_termTargets_orientAndRemap _ f blk.term (f dst)).mpr
        ⟨dst, hmem, rfl⟩
  · rintro ⟨blk', hlook', hmem'⟩
    rw [lookupBlock_split cfg isCold hnodup src] at hlook'
    cases hlook : lookupBlock cfg.blocks src with
    | none => rw [hlook] at hlook'; cases hlook'
    | some blk =>
      rw [hlook] at hlook'
      simp only [Option.map_some, Option.some.injEq] at hlook'
      subst hlook'
      obtain ⟨d, hdmem, hfd⟩ :=
        (mem_termTargets_orientAndRemap _ f blk.term (f dst)).mp hmem'
      have hdeq : d = dst := remapId_injective _ d dst hfd
      subst hdeq
      exact ⟨blk, hlook, hdmem⟩

theorem splitHotCold_edge_from_image (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (src : BlockId) (dst' : BlockId) :
    let f := remapId (layoutOrder cfg isCold)
    CfgEdge (splitHotColdCfg cfg isCold) (f src) dst' →
    ∃ dst, dst' = f dst ∧ CfgEdge cfg src dst := by
  intro f ⟨blk', hlook', hmem'⟩
  rw [lookupBlock_split cfg isCold hnodup src] at hlook'
  cases hlook : lookupBlock cfg.blocks src with
  | none => rw [hlook] at hlook'; cases hlook'
  | some blk =>
    rw [hlook] at hlook'
    simp only [Option.map_some, Option.some.injEq] at hlook'
    subst hlook'
    obtain ⟨dst, hdstmem, hfdst⟩ :=
      (mem_termTargets_orientAndRemap _ f blk.term dst').mp hmem'
    exact ⟨dst, hfdst.symm, blk, hlook, hdstmem⟩

/-- Exact reachability equivalence between the original CFG and the hot/cold split CFG. -/
theorem splitHotCold_reachable_iff (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (src dst : BlockId) :
    let f := remapId (layoutOrder cfg isCold)
    Reachable cfg src dst ↔ Reachable (splitHotColdCfg cfg isCold) (f src) (f dst) := by
  intro f
  constructor
  · intro hreach
    induction hreach with
    | refl b => exact .refl (f b)
    | step hedge _ ih =>
      exact .step ((splitHotCold_edge_iff cfg isCold hnodup _ _).mp hedge) ih
  · intro hreach
    have aux : ∀ u v, Reachable (splitHotColdCfg cfg isCold) u v →
        ∀ s, u = f s → ∃ t, v = f t ∧ Reachable cfg s t := by
      intro u v hr
      induction hr with
      | refl b =>
        intro s hs
        exact ⟨s, hs, .refl s⟩
      | step hedge _ ih =>
        intro s hs
        subst hs
        obtain ⟨mid, hmid_eq, horig_edge⟩ :=
          splitHotCold_edge_from_image cfg isCold hnodup s _ hedge
        obtain ⟨t, ht_eq, hreach_mid_t⟩ := ih mid hmid_eq
        exact ⟨t, ht_eq, .step horig_edge hreach_mid_t⟩
    obtain ⟨t, hft, hreach_st⟩ := aux (f src) (f dst) hreach src rfl
    have hteq : dst = t := remapId_injective _ dst t hft
    subst hteq
    exact hreach_st

/-- Entry reachability is preserved identically for every block (hot or cold). -/
theorem splitHotCold_entry_reachable_iff (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (dst : BlockId) :
    let f := remapId (layoutOrder cfg isCold)
    Reachable cfg cfg.entry dst ↔
    Reachable (splitHotColdCfg cfg isCold) (splitHotColdCfg cfg isCold).entry (f dst) := by
  exact splitHotCold_reachable_iff cfg isCold hnodup cfg.entry dst

/-- Exit-block classification (`ret` or `trap`) is preserved identically under splitting. -/
theorem splitHotCold_isExitBlock_iff (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (b : BlockId) :
    let f := remapId (layoutOrder cfg isCold)
    IsExitBlock cfg b ↔ IsExitBlock (splitHotColdCfg cfg isCold) (f b) := by
  intro f
  have htermExit : ∀ (effCold : BlockId → Bool) (t : Term),
      (orientAndRemapTerm effCold f t).isExit = t.isExit := by
    intro effCold t
    cases t with
    | jmp _ => rfl
    | br c t1 t2 =>
      simp only [orientAndRemapTerm]
      split <;> rfl
    | switch _ _ _ => rfl
    | ret _ => rfl
    | trap _ _ => rfl
  constructor
  · rintro ⟨blk, hlook, hexit⟩
    refine ⟨remapBlock (effectiveCold cfg.entry isCold) f blk, ?_, ?_⟩
    · rw [lookupBlock_split cfg isCold hnodup b, hlook]; rfl
    · simp only [remapBlock]
      rw [htermExit]
      exact hexit
  · rintro ⟨blk', hlook', hexit'⟩
    rw [lookupBlock_split cfg isCold hnodup b] at hlook'
    cases hlook : lookupBlock cfg.blocks b with
    | none => rw [hlook] at hlook'; cases hlook'
    | some blk =>
      rw [hlook] at hlook'
      simp only [Option.map_some, Option.some.injEq] at hlook'
      subst hlook'
      simp only [remapBlock] at hexit'
      rw [htermExit] at hexit'
      exact ⟨blk, hlook, hexit'⟩

/-! ## Section 7: Lockstep Bisimulation & Exact Multi-Step Trace Equivalence -/

theorem lookupPhiIncoming_remap (f : BlockId → BlockId) (hinj : ∀ x y, f x = f y → x = y)
    (prev : BlockId) (incoming : List (BlockId × Reg)) :
    lookupPhiIncoming (f prev) (incoming.map (fun (p, r) => (f p, r))) =
    lookupPhiIncoming prev incoming := by
  induction incoming with
  | nil => rfl
  | cons pr rest ih =>
    rcases pr with ⟨p, r⟩
    simp only [List.map_cons, lookupPhiIncoming]
    by_cases hEq : p = prev
    · subst hEq; simp
    · have hne : f p ≠ f prev := fun heq => hEq (hinj p prev heq)
      simp [beq_false_of_ne hEq, beq_false_of_ne hne, ih]

theorem evalPhisAux_remap (f : BlockId → BlockId) (hinj : ∀ x y, f x = f y → x = y)
    (prev : BlockId) (origRegs : RegFile) (phis : List PhiNode) (cur : RegFile) :
    evalPhisAux (f prev) origRegs (phis.map (remapPhi f)) cur =
    evalPhisAux prev origRegs phis cur := by
  induction phis generalizing cur with
  | nil => rfl
  | cons phi rest ih =>
    simp only [List.map_cons, evalPhisAux, remapPhi]
    rw [lookupPhiIncoming_remap f hinj prev phi.incoming]
    cases lookupPhiIncoming prev phi.incoming with
    | none => rfl
    | some srcReg => exact ih _

theorem evalPhis_remap (f : BlockId → BlockId) (hinj : ∀ x y, f x = f y → x = y)
    (prevOpt : Option BlockId) (phis : List PhiNode) (regs : RegFile) :
    evalPhis (prevOpt.map f) (phis.map (remapPhi f)) regs =
    evalPhis prevOpt phis regs := by
  cases prevOpt with
  | none =>
    cases phis <;> rfl
  | some prev =>
    simp only [Option.map_some, evalPhis]
    exact evalPhisAux_remap f hinj prev regs phis regs

theorem lookupSwitchCase_remap (f : BlockId → BlockId) (v : Int) (cases : List (Int × BlockId)) :
    lookupSwitchCase v (cases.map (fun (k, t) => (k, f t))) =
    (lookupSwitchCase v cases).map f := by
  induction cases with
  | nil => rfl
  | cons kt rest ih =>
    rcases kt with ⟨k, t⟩
    simp only [List.map_cons, lookupSwitchCase]
    by_cases hEq : (k == v) = true
    · simp [hEq]
    · simp [hEq, ih]

def mapRunState (f : BlockId → BlockId) (st : RunState) : RunState :=
  { st with pc := f st.pc, prevPc := st.prevPc.map f }

def mapFinalResult (f : BlockId → BlockId) (res : FinalResult) : FinalResult :=
  { res with exitBlock := f res.exitBlock }

def mapStepResult (f : BlockId → BlockId) : StepResult → StepResult
  | .cont st => .cont (mapRunState f st)
  | .done res => .done (mapFinalResult f res)

/-- Single-step lockstep bisimulation between `cfg` and `splitHotColdCfg cfg isCold`. -/
theorem stepCfg_bisimulation (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (st : RunState) :
    let f := remapId (layoutOrder cfg isCold)
    stepCfg (splitHotColdCfg cfg isCold) (mapRunState f st) =
    mapStepResult f (stepCfg cfg st) := by
  intro f
  have hinj := remapId_injective (layoutOrder cfg isCold)
  simp only [stepCfg, mapRunState]
  rw [lookupBlock_split cfg isCold hnodup st.pc]
  cases hlook : lookupBlock cfg.blocks st.pc with
  | none =>
    simp [mapStepResult, mapFinalResult]
  | some blk =>
    simp only [Option.map_some, remapBlock]
    rw [evalPhis_remap f hinj st.prevPc blk.phis st.regs]
    cases hphi : evalPhis st.prevPc blk.phis st.regs with
    | none =>
      simp [mapStepResult, mapFinalResult]
    | some regsAfterPhi =>
      cases hbody : execBody regsAfterPhi st.heap st.trace blk.body with
      | rcFault tr' =>
        simp [hbody, mapStepResult, mapFinalResult]
      | ok regs' heap' tr' =>
        simp only [hbody]
        cases hterm : blk.term with
        | jmp tgt =>
          simp [orientAndRemapTerm, mapStepResult, mapRunState, f]
        | br cond tTgt eTgt =>
          simp only [orientAndRemapTerm]
          by_cases hflip : (effectiveCold cfg.entry isCold tTgt &&
              !(effectiveCold cfg.entry isCold eTgt)) = true
          · simp only [hflip, ↓reduceIte, evalCond_negCond]
            cases evalCond regs' cond <;> simp [mapStepResult, mapRunState, f]
          · simp only [hflip, Bool.false_eq_true, ↓reduceIte]
            cases evalCond regs' cond <;> simp [mapStepResult, mapRunState, f]
        | switch scrut cases defTgt =>
          simp only [orientAndRemapTerm, lookupSwitchCase_remap]
          cases lookupSwitchCase (regs' scrut).asInt cases <;>
            simp [mapStepResult, mapRunState, f]
        | ret r =>
          simp [orientAndRemapTerm, mapStepResult, mapFinalResult]
        | trap code r =>
          simp [orientAndRemapTerm, mapStepResult, mapFinalResult]

/-- Multi-step lockstep simulation for arbitrary fuel `k`. -/
theorem runCfgFrom_bisimulation (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) (fuel : Nat) (st : RunState) :
    let f := remapId (layoutOrder cfg isCold)
    runCfgFrom (splitHotColdCfg cfg isCold) fuel (mapRunState f st) =
    mapFinalResult f (runCfgFrom cfg fuel st) := by
  intro f
  induction fuel generalizing st with
  | zero =>
    simp [runCfgFrom, mapRunState, mapFinalResult]
  | succ k ih =>
    simp only [runCfgFrom]
    rw [stepCfg_bisimulation cfg isCold hnodup st]
    cases hstep : stepCfg cfg st with
    | done res =>
      rfl
    | cont st' =>
      simp only [mapStepResult]
      exact ih st'

/-- Exact multi-step trace, outcome, register, and heap equivalence! -/
theorem splitHotCold_trace_equivalence (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks)
    (fuel : Nat) (regs : RegFile) (heap : Heap) :
    let split := splitHotColdCfg cfg isCold
    let f := remapId (layoutOrder cfg isCold)
    let resOrig := runCfg cfg fuel regs heap
    let resSplit := runCfg split fuel regs heap
    resSplit.outcome = resOrig.outcome ∧
    resSplit.exitBlock = f resOrig.exitBlock ∧
    resSplit.regs = resOrig.regs ∧
    resSplit.heap = resOrig.heap ∧
    resSplit.trace = resOrig.trace := by
  intro split f resOrig resSplit
  have hrun : resSplit = mapFinalResult f resOrig := by
    have hinit : ({ pc := split.entry, prevPc := none, regs := regs, heap := heap, trace := [] } : RunState) =
        mapRunState f { pc := cfg.entry, prevPc := none, regs := regs, heap := heap, trace := [] } := by
      rfl
    simp only [resSplit, resOrig, runCfg, hinit]
    exact runCfgFrom_bisimulation cfg isCold hnodup fuel _
  rw [hrun]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 8: Perceus Reference-Count Conservation & Hot/Cold Exit-Edge Balance -/

def eventRcDelta (oid : ObjId) : Event → Int
  | .obs _ _ => 0
  | .rcAlloc o => if o == oid then 1 else 0
  | .rcDup o => if o == oid then 1 else 0
  | .rcDrop o _ => if o == oid then -1 else 0

def traceRcDelta (oid : ObjId) (tr : List Event) : Int :=
  tr.foldl (fun acc e => acc + eventRcDelta oid e) 0

theorem traceRcDelta_append_single (oid : ObjId) (tr : List Event) (e : Event) :
    traceRcDelta oid (tr ++ [e]) = traceRcDelta oid tr + eventRcDelta oid e := by
  simp [traceRcDelta, List.foldl_append]

/-- Single-instruction Perceus RC conservation law: every `alloc` adds `+1`, every `dup`
    adds `+1`, every `drop` adds `-1`, and all other instructions preserve every object's RC. -/
theorem execInstr_rc_conservation (regs : RegFile) (heap : Heap) (tr : List Event) (ins : Instr)
    (regs' : RegFile) (heap' : Heap) (tr' : List Event)
    (h : execInstr regs heap tr ins = .ok regs' heap' tr') :
    ∀ oid, (heap' oid : Int) - traceRcDelta oid tr' = (heap oid : Int) - traceRcDelta oid tr := by
  intro oid
  cases ins with
  | constInt dst v =>
    simp only [execInstr, ExecResult.ok.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | mov dst src =>
    simp only [execInstr, ExecResult.ok.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | add dst lhs rhs =>
    simp only [execInstr, ExecResult.ok.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | sub dst lhs rhs =>
    simp only [execInstr, ExecResult.ok.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | mul dst lhs rhs =>
    simp only [execInstr, ExecResult.ok.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | emit tag r =>
    simp only [execInstr, ExecResult.ok.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    rw [traceRcDelta_append_single]
    simp [eventRcDelta]
  | rcAlloc dst o =>
    simp only [execInstr] at h
    by_cases h0 : (heap o == 0) = true
    · simp only [h0, ↓reduceIte, ExecResult.ok.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩
      rw [traceRcDelta_append_single]
      have hho : heap o = 0 := beq_iff_eq.mp h0
      simp only [updateHeap, eventRcDelta]
      by_cases heq : oid = o
      · subst heq; simp [hho]; omega
      · have hne1 : (oid == o) = false := beq_false_of_ne heq
        have hne2 : (o == oid) = false := beq_false_of_ne (Ne.symm heq)
        simp [hne1, hne2]
    · simp [h0] at h
  | rcDup r =>
    simp only [execInstr] at h
    cases hreg : regs r with
    | scalar _ => rw [hreg] at h; cases h
    | ptr o =>
      rw [hreg] at h
      by_cases hpos : heap o > 0
      · simp only [hpos, ↓reduceIte, ExecResult.ok.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        rw [traceRcDelta_append_single]
        simp only [updateHeap, eventRcDelta]
        by_cases heq : oid = o
        · subst heq; simp; omega
        · have hne1 : (oid == o) = false := beq_false_of_ne heq
          have hne2 : (o == oid) = false := beq_false_of_ne (Ne.symm heq)
          simp [hne1, hne2]
      · simp [hpos] at h
  | rcDrop r =>
    simp only [execInstr] at h
    cases hreg : regs r with
    | scalar _ => rw [hreg] at h; cases h
    | ptr o =>
      rw [hreg] at h
      by_cases hpos : heap o > 0
      · simp only [hpos, ↓reduceIte, ExecResult.ok.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        rw [traceRcDelta_append_single]
        simp only [updateHeap, eventRcDelta]
        by_cases heq : oid = o
        · subst heq; simp; omega
        · have hne1 : (oid == o) = false := beq_false_of_ne heq
          have hne2 : (o == oid) = false := beq_false_of_ne (Ne.symm heq)
          simp [hne1, hne2]
      · simp [hpos] at h
  | rcBorrowRead dst src =>
    simp only [execInstr] at h
    cases hreg : regs src with
    | scalar _ => rw [hreg] at h; cases h
    | ptr o =>
      rw [hreg] at h
      by_cases hpos : heap o > 0
      · simp only [hpos, ↓reduceIte, ExecResult.ok.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩; rfl
      · simp [hpos] at h

theorem execBody_rc_conservation (regs : RegFile) (heap : Heap) (tr : List Event)
    (body : List Instr) (regs' : RegFile) (heap' : Heap) (tr' : List Event)
    (h : execBody regs heap tr body = .ok regs' heap' tr') :
    ∀ oid, (heap' oid : Int) - traceRcDelta oid tr' = (heap oid : Int) - traceRcDelta oid tr := by
  induction body generalizing regs heap tr with
  | nil =>
    simp only [execBody, ExecResult.ok.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    intro _; rfl
  | cons ins rest ih =>
    simp only [execBody] at h
    cases hins : execInstr regs heap tr ins with
    | rcFault trF => rw [hins] at h; cases h
    | ok regs1 heap1 tr1 =>
      rw [hins] at h
      intro oid
      have h1 := execInstr_rc_conservation regs heap tr ins regs1 heap1 tr1 hins oid
      have h2 := ih regs1 heap1 tr1 h oid
      omega

/-- Single-step Perceus RC conservation (holds whenever the step does not hit `rcFault`). -/
theorem stepCfg_rc_conservation (cfg : Cfg) (st : RunState) :
    match stepCfg cfg st with
    | .cont st' =>
      ∀ oid, (st'.heap oid : Int) - traceRcDelta oid st'.trace =
             (st.heap oid : Int) - traceRcDelta oid st.trace
    | .done res =>
      res.outcome ≠ .rcFault →
      ∀ oid, (res.heap oid : Int) - traceRcDelta oid res.trace =
             (st.heap oid : Int) - traceRcDelta oid st.trace := by
  simp only [stepCfg]
  cases hlook : lookupBlock cfg.blocks st.pc with
  | none =>
    simp
  | some blk =>
    simp only
    cases hphi : evalPhis st.prevPc blk.phis st.regs with
    | none =>
      simp
    | some regsAfterPhi =>
      simp only
      cases hbody : execBody regsAfterPhi st.heap st.trace blk.body with
      | rcFault tr' =>
        simp
      | ok regs' heap' tr' =>
        simp only
        have hcons := execBody_rc_conservation regsAfterPhi st.heap st.trace blk.body regs' heap' tr' hbody
        cases blk.term with
        | jmp tgt => exact hcons
        | br cond tTgt eTgt => exact hcons
        | switch scrut cases defTgt => exact hcons
        | ret r => intro _; exact hcons
        | trap code r => intro _; exact hcons

/-- Multi-step Perceus RC conservation along any fault-free execution trace. -/
theorem runCfgFrom_rc_conservation (cfg : Cfg) (fuel : Nat) (st : RunState) :
    (runCfgFrom cfg fuel st).outcome ≠ .rcFault →
    ∀ oid, ((runCfgFrom cfg fuel st).heap oid : Int) - traceRcDelta oid (runCfgFrom cfg fuel st).trace =
           (st.heap oid : Int) - traceRcDelta oid st.trace := by
  induction fuel generalizing st with
  | zero =>
    intro _ _
    rfl
  | succ k ih =>
    have hstep := stepCfg_rc_conservation cfg st
    simp only [runCfgFrom]
    cases hs : stepCfg cfg st with
    | done res =>
      rw [hs] at hstep
      exact hstep
    | cont st' =>
      simp only
      rw [hs] at hstep
      intro hne oid
      have hrec := ih st' hne oid
      have h1 := hstep oid
      omega

theorem runCfg_rc_conservation (cfg : Cfg) (fuel : Nat) (regs : RegFile) (heap : Heap) :
    let res := runCfg cfg fuel regs heap
    res.outcome ≠ .rcFault →
    ∀ oid, (res.heap oid : Int) = (heap oid : Int) + traceRcDelta oid res.trace := by
  intro res hne oid
  have h := runCfgFrom_rc_conservation cfg fuel
    { pc := cfg.entry, prevPc := none, regs := regs, heap := heap, trace := [] } hne oid
  have hzero : traceRcDelta oid [] = 0 := rfl
  rw [hzero] at h
  change (res.heap oid : Int) - traceRcDelta oid res.trace = (heap oid : Int) - 0 at h
  omega

/-! ### Static-to-Dynamic Perceus Zero-Leak Exit Balance -/

/-- On a `ret` exit edge (hot or cold), a scalar return leaves all heap objects at `rc = 0`,
    and a pointer return leaves the returned object uniquely owned (`rc = 1`) and all other
    objects at `rc = 0`. -/
def ZeroLeakExit (heap : Heap) (retVal : Val) : Prop :=
  match retVal with
  | .scalar _ => ∀ oid, heap oid = 0
  | .ptr retOid => heap retOid = 1 ∧ ∀ oid, oid ≠ retOid → heap oid = 0

/-- On a `trap` exit edge (hot or cold), ALL heap objects must be dropped (`rc = 0`). -/
def ZeroLeakTrap (heap : Heap) : Prop :=
  ∀ oid, heap oid = 0

/-- A CFG is statically Perceus RC-balanced under block invariant `inv : BlockId → Heap → Prop`
    if for every block `blk`, whenever `inv blk.id heap` holds:
    1. Executing `blk.body` never causes a Perceus `rcFault`.
    2. Every outgoing CFG edge `blk → tgt` (hot→hot, hot→cold, cold→hot, cold→cold)
       establishes `inv tgt heap'`.
    3. Every `ret` exit edge satisfies `ZeroLeakExit heap' (regs' r)`.
    4. Every `trap` exit edge satisfies `ZeroLeakTrap heap'`. -/
def PerceusBalancedCfg (cfg : Cfg) (inv : BlockId → Heap → Prop) : Prop :=
  ∀ blk ∈ cfg.blocks, ∀ regs heap tr, inv blk.id heap →
    ∃ regs' heap' tr',
      execBody regs heap tr blk.body = .ok regs' heap' tr' ∧
      (∀ tgt ∈ termTargets blk.term, inv tgt heap') ∧
      (∀ r, blk.term = .ret r → ZeroLeakExit heap' (regs' r)) ∧
      (∀ code r, blk.term = .trap code r → ZeroLeakTrap heap')

/-- Helper: `PerceusBalancedCfg` guarantees fault-free execution and zero leaks on EVERY
    terminating exit edge (whether hot or cold, `ret` or `trap`). -/
theorem perceusBalanced_runCfgFrom_sound (cfg : Cfg) (inv : BlockId → Heap → Prop)
    (hbal : PerceusBalancedCfg cfg inv) (fuel : Nat) (st : RunState)
    (hinv : inv st.pc st.heap) :
    let res := runCfgFrom cfg fuel st
    res.outcome ≠ .rcFault ∧
    (∀ v, res.outcome = .returned v → ZeroLeakExit res.heap v) ∧
    (∀ code v, res.outcome = .trapped code v → ZeroLeakTrap res.heap) := by
  induction fuel generalizing st with
  | zero =>
    simp [runCfgFrom]
  | succ k ih =>
    simp only [runCfgFrom, stepCfg]
    cases hlook : lookupBlock cfg.blocks st.pc with
    | none =>
      simp
    | some blk =>
      simp only
      obtain ⟨hmem, hid⟩ := lookupBlock_mem hlook
      cases hphi : evalPhis st.prevPc blk.phis st.regs with
      | none =>
        simp
      | some regsAfterPhi =>
        simp only
        have hinvBlk : inv blk.id st.heap := hid ▸ hinv
        obtain ⟨regs', heap', tr', hbody, hedges, hret, htrap⟩ :=
          hbal blk hmem regsAfterPhi st.heap st.trace hinvBlk
        rw [hbody]
        simp only
        cases hterm : blk.term with
        | jmp tgt =>
          have hinvNext : inv tgt heap' := hedges tgt (by simp [hterm, termTargets])
          exact ih { pc := tgt, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' } hinvNext
        | br cond tTgt eTgt =>
          by_cases hcond : evalCond regs' cond = true
          · simp only [hcond, ↓reduceIte]
            have hinvNext : inv tTgt heap' := hedges tTgt (by simp [hterm, termTargets])
            exact ih { pc := tTgt, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' } hinvNext
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have hinvNext : inv eTgt heap' := hedges eTgt (by simp [hterm, termTargets])
            exact ih { pc := eTgt, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' } hinvNext
        | switch scrut cases defTgt =>
          simp only
          cases hsw : lookupSwitchCase (regs' scrut).asInt cases with
          | some tgt =>
            simp only
            have hmemCases : tgt ∈ cases.map Prod.snd := by
              clear hbal hinv hinvBlk hbody hedges hret htrap hlook hphi hterm ih
              induction cases with
              | nil => simp [lookupSwitchCase] at hsw
              | cons kv rest ihc =>
                rcases kv with ⟨kvk, kvt⟩
                simp only [lookupSwitchCase] at hsw
                by_cases heqk : (kvk == (regs' scrut).asInt) = true
                · simp only [heqk, ↓reduceIte, Option.some.injEq] at hsw
                  subst hsw
                  exact List.mem_cons_self
                · simp only [heqk, Bool.false_eq_true, ↓reduceIte] at hsw
                  exact List.mem_cons_of_mem _ (ihc hsw)
            have hinvNext : inv tgt heap' :=
              hedges tgt (by simp [hterm, termTargets, hmemCases])
            exact ih { pc := tgt, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' } hinvNext
          | none =>
            simp only
            have hinvNext : inv defTgt heap' :=
              hedges defTgt (by simp [hterm, termTargets])
            exact ih { pc := defTgt, prevPc := some st.pc, regs := regs', heap := heap', trace := tr' } hinvNext
        | ret r =>
          refine ⟨by simp, ?_, by simp⟩
          intro v hv
          simp only [Outcome.returned.injEq] at hv
          subst hv
          exact hret r hterm
        | trap code r =>
          refine ⟨by simp, by simp, ?_⟩
          intro c v hcv
          exact htrap code r hterm

/-- Transported Perceus block invariant on the hot/cold split CFG. -/
def splitInv (cfg : Cfg) (isCold : BlockId → Bool) (inv : BlockId → Heap → Prop)
    (b' : BlockId) (h : Heap) : Prop :=
  ∃ b, remapId (layoutOrder cfg isCold) b = b' ∧ inv b h

/-- Hot/cold out-of-line CFG splitting preserves static Perceus RC balance across every
    internal edge (hot→hot, hot→cold, cold→hot, cold→cold) and every hot/cold exit edge! -/
theorem splitHotCold_preserves_perceusBalanced (cfg : Cfg) (isCold : BlockId → Bool)
    (inv : BlockId → Heap → Prop) (hbal : PerceusBalancedCfg cfg inv) :
    PerceusBalancedCfg (splitHotColdCfg cfg isCold) (splitInv cfg isCold inv) := by
  intro blk' hmem' regs heap tr hinv'
  let f := remapId (layoutOrder cfg isCold)
  let effCold := effectiveCold cfg.entry isCold
  simp only [splitHotColdCfg, List.mem_map] at hmem'
  rcases hmem' with ⟨blk, hblkOrd, rfl⟩
  have hblkOrig : blk ∈ cfg.blocks := (mem_orderedPartitionBlocks_iff cfg isCold blk).mp hblkOrd
  rcases hinv' with ⟨b0, hfb0, hinv0⟩
  have hb0eq : b0 = blk.id := remapId_injective _ b0 blk.id hfb0
  subst hb0eq
  obtain ⟨regs', heap', tr', hbody, hedges, hret, htrap⟩ :=
    hbal blk hblkOrig regs heap tr hinv0
  refine ⟨regs', heap', tr', hbody, ?_, ?_, ?_⟩
  · intro tgt' htgt'
    obtain ⟨tgt, htgtMem, hftgt⟩ :=
      (mem_termTargets_orientAndRemap effCold f blk.term tgt').mp htgt'
    exact ⟨tgt, hftgt, hedges tgt htgtMem⟩
  · intro r hterm'
    cases horigTerm : blk.term with
    | jmp _ => simp [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
    | br c t e =>
      simp only [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
      split at hterm' <;> cases hterm'
    | switch _ _ _ => simp [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
    | ret r0 =>
      simp only [remapBlock, orientAndRemapTerm, horigTerm, Term.ret.injEq] at hterm'
      subst hterm'
      exact hret r0 horigTerm
    | trap _ _ => simp [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
  · intro code r hterm'
    cases horigTerm : blk.term with
    | jmp _ => simp [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
    | br c t e =>
      simp only [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
      split at hterm' <;> cases hterm'
    | switch _ _ _ => simp [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
    | ret _ => simp [remapBlock, orientAndRemapTerm, horigTerm] at hterm'
    | trap c0 r0 =>
      simp only [remapBlock, orientAndRemapTerm, horigTerm, Term.trap.injEq] at hterm'
      rcases hterm' with ⟨rfl, rfl⟩
      exact htrap c0 r0 horigTerm

/-- Dynamic Perceus RC conservation & zero-leak exit guarantee on EVERY hot exit edge and
    EVERY cold exit edge of the split CFG. -/
theorem splitHotCold_hot_and_cold_exit_rc_sound (cfg : Cfg) (isCold : BlockId → Bool)
    (inv : BlockId → Heap → Prop)
    (hbal : PerceusBalancedCfg cfg inv)
    (fuel : Nat) (regs : RegFile) (heap : Heap)
    (hinit : inv cfg.entry heap) :
    let split := splitHotColdCfg cfg isCold
    let hotCnt := hotRegionSize cfg isCold
    let res := runCfg split fuel regs heap
    res.outcome ≠ .rcFault ∧
    (∀ oid, (res.heap oid : Int) = (heap oid : Int) + traceRcDelta oid res.trace) ∧
    (splitRegion hotCnt res.exitBlock = .hot →
      (∀ v, res.outcome = .returned v → ZeroLeakExit res.heap v) ∧
      (∀ code v, res.outcome = .trapped code v → ZeroLeakTrap res.heap)) ∧
    (splitRegion hotCnt res.exitBlock = .cold →
      (∀ v, res.outcome = .returned v → ZeroLeakExit res.heap v) ∧
      (∀ code v, res.outcome = .trapped code v → ZeroLeakTrap res.heap)) := by
  intro split hotCnt res
  have hbalSplit := splitHotCold_preserves_perceusBalanced cfg isCold inv hbal
  have hinitSplit : splitInv cfg isCold inv split.entry heap := ⟨cfg.entry, rfl, hinit⟩
  have ⟨hnofault, hret, htrap⟩ :=
    perceusBalanced_runCfgFrom_sound split (splitInv cfg isCold inv) hbalSplit fuel
      { pc := split.entry, prevPc := none, regs := regs, heap := heap, trace := [] } hinitSplit
  have hcons := runCfg_rc_conservation split fuel regs heap hnofault
  exact ⟨hnofault, hcons, fun _ => ⟨hret, htrap⟩, fun _ => ⟨hret, htrap⟩⟩

/-! ## Section 9: Master Soundness Theorem -/

/-- **Master Theorem (`coldPathOutOfLineSplitCfg_master_soundness`)**:
    For any well-formed CFG with unique block IDs and any hot/cold classification `isCold`,
    partitioning the CFG into contiguous out-of-line hot (`[0 .. hotCount-1]`) and cold
    (`[hotCount .. totalCount-1]`) regions while updating all branch/jump/switch targets,
    remapping SSA phi predecessors, and orienting conditional branches guarantees:
    1. Entry block is pinned at `0` (when present in `cfg.blocks`).
    2. Strict contiguous hot/cold region separation and region-classification preservation.
    3. Exact block-count and instruction-count conservation.
    4. Exact CFG edge isomorphism, reachability equivalence (`Reachable orig s t ↔ Reachable split (f s) (f t)`),
       and exit-block preservation.
    5. Exact multi-step trace, outcome, register, and heap equivalence for all fuel, registers, and heaps.
    6. Exact Perceus reference-count conservation and zero-leak balance on EVERY hot exit edge
       and EVERY cold exit edge whenever the source CFG is Perceus RC-balanced. -/
theorem coldPathOutOfLineSplitCfg_master_soundness
    (cfg : Cfg) (isCold : BlockId → Bool)
    (hnodup : HasUniqueBlockIds cfg.blocks) :
    let split := splitHotColdCfg cfg isCold
    let f := remapId (layoutOrder cfg isCold)
    let hotCnt := hotRegionSize cfg isCold
    -- (1) Entry pinning
    ((∃ blk, blk ∈ cfg.blocks ∧ blk.id = cfg.entry) → split.entry = 0) ∧
    -- (2) Contiguous hot/cold region separation & region preservation
    (∀ blk ∈ cfg.blocks,
      splitRegion hotCnt (f blk.id) = blockRegion cfg.entry isCold blk.id) ∧
    -- (3) Block & instruction conservation
    (split.blocks.length = cfg.blocks.length ∧
      totalInstrCount split.blocks = totalInstrCount cfg.blocks) ∧
    -- (4) Exact reachability & exit-block preservation
    (∀ src dst, Reachable cfg src dst ↔ Reachable split (f src) (f dst)) ∧
    (∀ b, IsExitBlock cfg b ↔ IsExitBlock split (f b)) ∧
    -- (5) Exact multi-step trace, outcome, register, and heap equivalence
    (∀ fuel regs heap,
      let rOrig := runCfg cfg fuel regs heap
      let rSplit := runCfg split fuel regs heap
      rSplit.outcome = rOrig.outcome ∧
      rSplit.exitBlock = f rOrig.exitBlock ∧
      rSplit.regs = rOrig.regs ∧
      rSplit.heap = rOrig.heap ∧
      rSplit.trace = rOrig.trace) ∧
    -- (6) Perceus RC conservation & zero-leak balance on every hot and cold exit edge
    (∀ (inv : BlockId → Heap → Prop),
      PerceusBalancedCfg cfg inv →
      PerceusBalancedCfg split (splitInv cfg isCold inv) ∧
      ∀ fuel regs heap, inv cfg.entry heap →
        let res := runCfg split fuel regs heap
        res.outcome ≠ .rcFault ∧
        (∀ oid, (res.heap oid : Int) = (heap oid : Int) + traceRcDelta oid res.trace) ∧
        (splitRegion hotCnt res.exitBlock = .hot →
          (∀ v, res.outcome = .returned v → ZeroLeakExit res.heap v) ∧
          (∀ code v, res.outcome = .trapped code v → ZeroLeakTrap res.heap)) ∧
        (splitRegion hotCnt res.exitBlock = .cold →
          (∀ v, res.outcome = .returned v → ZeroLeakExit res.heap v) ∧
          (∀ code v, res.outcome = .trapped code v → ZeroLeakTrap res.heap))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact splitHotCold_entry_pinned_zero cfg isCold
  · intro blk hmem
    exact splitHotCold_region_preserved cfg isCold blk hmem
  · exact ⟨splitHotCold_block_count_conserved cfg isCold,
           splitHotCold_instr_count_conserved cfg isCold⟩
  · intro src dst
    exact splitHotCold_reachable_iff cfg isCold hnodup src dst
  · intro b
    exact splitHotCold_isExitBlock_iff cfg isCold hnodup b
  · intro fuel regs heap
    exact splitHotCold_trace_equivalence cfg isCold hnodup fuel regs heap
  · intro inv hbal
    refine ⟨splitHotCold_preserves_perceusBalanced cfg isCold inv hbal, ?_⟩
    intro fuel regs heap hinit
    exact splitHotCold_hot_and_cold_exit_rc_sound cfg isCold inv hbal fuel regs heap hinit

/-! ## Section 10: Concrete Positive Witnesses & Negative Controls -/

def sampleIsCold : BlockId → Bool
  | 1 => true
  | 4 => true
  | _ => false

def sampleCfg : Cfg :=
  { entry := 0
    blocks :=
      [ { id := 0
          phis := []
          body := [.rcAlloc 1 10, .constInt 3 5]
          term := .br (.isZero 0) 1 2 }
      , { id := 1
          phis := []
          body := [.rcDrop 1, .emit 99 0]
          term := .trap 404 0 }
      , { id := 2
          phis := []
          body := [.rcDup 1, .rcBorrowRead 2 1, .rcDrop 1]
          term := .br (.ltReg 0 3) 4 3 }
      , { id := 3
          phis := [{ dst := 4, incoming := [(2, 2), (4, 2)] }]
          body := [.rcDrop 1, .emit 1 4]
          term := .ret 4 }
      , { id := 4
          phis := []
          body := [.constInt 2 777, .emit 2 2]
          term := .jmp 3 } ] }

def emptyHeap : Heap := fun _ => 0
def hotFastRegs : RegFile := fun r => if r == 0 then .scalar 10 else .scalar 0
def coldRejoinRegs : RegFile := fun r => if r == 0 then .scalar 2 else .scalar 0
def coldTrapRegs : RegFile := fun r => if r == 0 then .scalar 0 else .scalar 0

/-- Positive witness: `splitHotColdCfg` separates `[0, 2, 3]` (hot) from `[1, 4]` (cold),
    flips conditional branch polarity in blocks 0 and 2 so hot targets are primary,
    remaps phi predecessors in block 3, preserves exact outcomes/traces/heaps across all
    3 execution paths (hot fast exit, cold rejoin→hot exit, cold trap exit), and achieves
    zero heap leaks (`heap 10 = 0`) on every exit! -/
theorem witness_positive_hot_cold_split_and_perceus_balance :
    let split := splitHotColdCfg sampleCfg sampleIsCold
    let rHotOrig := runCfg sampleCfg 20 hotFastRegs emptyHeap
    let rHotSplit := runCfg split 20 hotFastRegs emptyHeap
    let rRejoinOrig := runCfg sampleCfg 20 coldRejoinRegs emptyHeap
    let rRejoinSplit := runCfg split 20 coldRejoinRegs emptyHeap
    let rTrapOrig := runCfg sampleCfg 20 coldTrapRegs emptyHeap
    let rTrapSplit := runCfg split 20 coldTrapRegs emptyHeap
    hasUniqueBlockIdsBool sampleCfg.blocks = true ∧
    layoutOrder sampleCfg sampleIsCold = [0, 2, 3, 1, 4] ∧
    hotRegionSize sampleCfg sampleIsCold = 3 ∧
    split.entry = 0 ∧
    (lookupBlock split.blocks 0).map BasicBlock.term = some (.br (.isNonZero 0) 1 3) ∧
    (lookupBlock split.blocks 1).map BasicBlock.term = some (.br (.geReg 0 3) 2 4) ∧
    rHotSplit.outcome = rHotOrig.outcome ∧
    rHotSplit.outcome = .returned (.scalar 10) ∧
    rHotSplit.trace = rHotOrig.trace ∧
    rHotSplit.heap 10 = 0 ∧
    splitRegion 3 rHotSplit.exitBlock = .hot ∧
    rRejoinSplit.outcome = rRejoinOrig.outcome ∧
    rRejoinSplit.outcome = .returned (.scalar 777) ∧
    rRejoinSplit.trace = rRejoinOrig.trace ∧
    rRejoinSplit.heap 10 = 0 ∧
    rTrapSplit.outcome = rTrapOrig.outcome ∧
    rTrapSplit.outcome = .trapped 404 (.scalar 0) ∧
    rTrapSplit.trace = rTrapOrig.trace ∧
    rTrapSplit.heap 10 = 0 ∧
    splitRegion 3 rTrapSplit.exitBlock = .cold := by
  decide

/-- **Negative Control 1**: Reordering blocks into hot/cold regions WITHOUT remapping
    branch targets breaks trace equivalence (the hot fast path jumps to the wrong block!). -/
def buggyNoTargetRemapCfg : Cfg :=
  let ordered := orderedPartitionBlocks sampleCfg sampleIsCold
  let f := remapId (ordered.map BasicBlock.id)
  { entry := f sampleCfg.entry
    blocks := ordered.map (fun blk => { blk with id := f blk.id }) }

theorem negControl1_unremapped_targets_break_equivalence :
    (runCfg buggyNoTargetRemapCfg 20 hotFastRegs emptyHeap).outcome ≠
    (runCfg sampleCfg 20 hotFastRegs emptyHeap).outcome := by
  decide

/-- **Negative Control 2**: Remapping branch targets WITHOUT remapping SSA phi predecessors
    causes a `cfgFault` when entering the join block after hot/cold splitting. -/
def buggyNoPhiRemapCfg : Cfg :=
  let ordered := orderedPartitionBlocks sampleCfg sampleIsCold
  let f := remapId (ordered.map BasicBlock.id)
  let effCold := effectiveCold sampleCfg.entry sampleIsCold
  { entry := f sampleCfg.entry
    blocks := ordered.map (fun blk =>
      { id := f blk.id
        phis := blk.phis
        body := blk.body
        term := orientAndRemapTerm effCold f blk.term }) }

theorem negControl2_unremapped_phi_predecessors_fault :
    (runCfg buggyNoPhiRemapCfg 20 hotFastRegs emptyHeap).outcome = .cfgFault ∧
    (runCfg sampleCfg 20 hotFastRegs emptyHeap).outcome = .returned (.scalar 10) := by
  decide

/-- **Negative Control 3**: Omitting `rcDrop 1` on the cold trap exit edge causes a
    Perceus reference-count leak (`heap 10 = 1 ≠ 0`), violating `ZeroLeakTrap`. -/
def leakyColdExitCfg : Cfg :=
  { entry := 0
    blocks :=
      [ { id := 0, phis := [], body := [.rcAlloc 1 10], term := .br (.isZero 0) 1 2 }
      , { id := 1, phis := [], body := [.emit 99 0], term := .trap 404 0 }
      , { id := 2, phis := [], body := [.rcDrop 1], term := .ret 0 } ] }

theorem negControl3_missing_cold_drop_leaks_rc :
    let res := runCfg (splitHotColdCfg leakyColdExitCfg sampleIsCold) 10 coldTrapRegs emptyHeap
    res.outcome = .trapped 404 (.scalar 0) ∧
    res.heap 10 = 1 ∧
    ¬ ZeroLeakTrap res.heap := by
  refine ⟨by decide, by decide, ?_⟩
  intro hzero
  have h1 : (runCfg (splitHotColdCfg leakyColdExitCfg sampleIsCold) 10 coldTrapRegs emptyHeap).heap 10 = 1 := by
    decide
  have h0 := hzero 10
  omega

/-- **Negative Control 4**: Inserting a duplicate `rcDrop 1` on a cold exit edge causes a
    Perceus `rcFault` (double-free / use-after-free). -/
def doubleDropColdExitCfg : Cfg :=
  { entry := 0
    blocks :=
      [ { id := 0, phis := [], body := [.rcAlloc 1 10], term := .br (.isZero 0) 1 2 }
      , { id := 1, phis := [], body := [.rcDrop 1, .rcDrop 1], term := .trap 404 0 }
      , { id := 2, phis := [], body := [.rcDrop 1], term := .ret 0 } ] }

theorem negControl4_extra_cold_drop_causes_rc_fault :
    (runCfg (splitHotColdCfg doubleDropColdExitCfg sampleIsCold) 10 coldTrapRegs emptyHeap).outcome = .rcFault := by
  decide

end ZedVerify.ColdPathOutOfLineSplitCfgSound

/-! ## Section 11: Zero-Trust Axiom Audit -/

#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.coldPathOutOfLineSplitCfg_master_soundness
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.splitHotCold_reachable_iff
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.splitHotCold_trace_equivalence
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.splitHotCold_hot_and_cold_exit_rc_sound
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.witness_positive_hot_cold_split_and_perceus_balance
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.negControl1_unremapped_targets_break_equivalence
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.negControl2_unremapped_phi_predecessors_fault
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.negControl3_missing_cold_drop_leaks_rc
#print axioms ZedVerify.ColdPathOutOfLineSplitCfgSound.negControl4_extra_cold_drop_causes_rc_fault
