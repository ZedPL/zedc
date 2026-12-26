/-
  Wave 68b — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptPgoHotColdBlockSplittingSound.lean
  PGO Hot/Cold Basic-Block Splitting & Cold Error-Stub Outlining Soundness:
  Proves CFG semantic equivalence and branch-layout preservation under:
    1. PGO hot/cold contiguous basic-block layout partitioning (`splitHotColdLayout`)
    2. Profile-guided conditional branch polarity orientation (`orientBranches`)
    3. Cold error-block outlining into out-of-line cold stubs (`outlineColdErrorStubs`)
    4. End-to-end composed pass (`pgoHotColdPass`): exact multi-step CFG semantic equivalence,
       hot-before-cold layout invariant, hot-first branch polarity, exact CFG successor-target
       preservation, exact instruction conservation & I-cache shrinkage, plus witness & negative controls.
  Verify: `lean --trust=0 -DwarningAsError=true verify/lean/OptPgoHotColdBlockSplittingSound.lean`
-/

namespace ZedVerify.OptPgoHotColdBlockSplittingSound

/-! ## Section 1: CFG IR, Cold Stubs, PGO Profile, and Operational Semantics -/
abbrev BlockId := Nat
abbrev Reg := Nat
abbrev Val := Nat
abbrev ErrCode := Nat
abbrev Profile := BlockId → Nat
def isHot (prof : Profile) (thr : Nat) (bid : BlockId) : Bool := decide (thr ≤ prof bid)
inductive Instr where
  | setConst (dst : Reg) (v : Val) | mov (dst src : Reg)
  | add (dst lhs rhs : Reg) | sub (dst lhs rhs : Reg) | mul (dst lhs rhs : Reg) | logEvent (r : Reg)
  deriving DecidableEq, Repr
inductive Cond where
  | isZero (r : Reg) | isNonZero (r : Reg) | eqReg (a b : Reg) | neqReg (a b : Reg)
  | ltReg (a b : Reg) | geReg (a b : Reg)
  deriving DecidableEq, Repr
def negCond : Cond → Cond
  | .isZero r => .isNonZero r | .isNonZero r => .isZero r
  | .eqReg a b => .neqReg a b | .neqReg a b => .eqReg a b
  | .ltReg a b => .geReg a b  | .geReg a b => .ltReg a b
def evalCond (regs : Reg → Val) : Cond → Bool
  | .isZero r => regs r == 0 | .isNonZero r => regs r != 0
  | .eqReg a b => regs a == regs b | .neqReg a b => regs a != regs b
  | .ltReg a b => decide (regs a < regs b) | .geReg a b => decide (regs a ≥ regs b)
inductive Term where
  | jmp (target : BlockId) | br (cond : Cond) (thenTarget elseTarget : BlockId)
  | ret (r : Reg) | trap (code : ErrCode) (payload : Reg) | callColdStub (stubId : BlockId)
  deriving DecidableEq, Repr
structure BasicBlock where
  id : BlockId
  body : List Instr
  term : Term
  deriving DecidableEq, Repr
structure ColdStub where
  stubId : BlockId
  body : List Instr
  code : ErrCode
  payload : Reg
  deriving DecidableEq, Repr
structure CfgProg where
  entry : BlockId
  blocks : List BasicBlock
  coldStubs : List ColdStub
  deriving DecidableEq, Repr
structure MachineState where
  regs : Reg → Val
  trace : List Val
inductive Outcome where
  | returned (val : Val) (trace : List Val) | trapped (code : ErrCode) (payload : Val) (trace : List Val)
  | invalidTarget (bid : BlockId) (trace : List Val) | missingStub (sid : BlockId) (trace : List Val)
  | outOfFuel (pc : BlockId) (trace : List Val)
  deriving DecidableEq, Repr
def updateReg (regs : Reg → Val) (r : Reg) (v : Val) : Reg → Val := fun k => if k == r then v else regs k
def execInstr (st : MachineState) : Instr → MachineState
  | .setConst dst v  => { st with regs := updateReg st.regs dst v }
  | .mov dst src     => { st with regs := updateReg st.regs dst (st.regs src) }
  | .add dst lhs rhs => { st with regs := updateReg st.regs dst (st.regs lhs + st.regs rhs) }
  | .sub dst lhs rhs => { st with regs := updateReg st.regs dst (st.regs lhs - st.regs rhs) }
  | .mul dst lhs rhs => { st with regs := updateReg st.regs dst (st.regs lhs * st.regs rhs) }
  | .logEvent r      => { st with trace := st.trace ++ [st.regs r] }
def execBody (body : List Instr) (st : MachineState) : MachineState := body.foldl execInstr st
def lookupBlock : List BasicBlock → BlockId → Option BasicBlock
  | [], _ => none | b :: rest, bid => if b.id == bid then some b else lookupBlock rest bid
def lookupStub : List ColdStub → BlockId → Option ColdStub
  | [], _ => none | s :: rest, sid => if s.stubId == sid then some s else lookupStub rest sid
def runFrom (prog : CfgProg) : Nat → BlockId → MachineState → Outcome
  | 0, pc, st => .outOfFuel pc st.trace
  | fuel + 1, pc, st =>
      match lookupBlock prog.blocks pc with
      | none => .invalidTarget pc st.trace
      | some blk =>
          let st' := execBody blk.body st
          match blk.term with
          | .jmp tgt => runFrom prog fuel tgt st'
          | .br c t e => if evalCond st'.regs c then runFrom prog fuel t st' else runFrom prog fuel e st'
          | .ret r => .returned (st'.regs r) st'.trace
          | .trap code payload => .trapped code (st'.regs payload) st'.trace
          | .callColdStub sid =>
              match lookupStub prog.coldStubs sid with
              | none => .missingStub sid st'.trace
              | some stub => let st'' := execBody stub.body st'; .trapped stub.code (st''.regs stub.payload) st''.trace
def runCfg (prog : CfgProg) (fuel : Nat) (initRegs : Reg → Val) : Outcome :=
  runFrom prog fuel prog.entry { regs := initRegs, trace := [] }

/-! ## Section 2: Well-Formedness Predicates and PGO Transformations -/
def hasBlockId : List BasicBlock → BlockId → Bool
  | [], _ => false | b :: rest, bid => (b.id == bid) || hasBlockId rest bid
def hasUniqueBlockIds : List BasicBlock → Bool
  | [] => true | b :: rest => !hasBlockId rest b.id && hasUniqueBlockIds rest
def hasStubId : List ColdStub → BlockId → Bool
  | [], _ => false | s :: rest, sid => (s.stubId == sid) || hasStubId rest sid
def WellFormedCfg (prog : CfgProg) : Prop :=
  hasUniqueBlockIds prog.blocks = true ∧
  (∀ b ∈ prog.blocks, hasStubId prog.coldStubs b.id = false) ∧
  (∀ b ∈ prog.blocks, ∀ sid, b.term = .callColdStub sid → hasStubId prog.coldStubs sid = true)
def splitHotColdLayout (prog : CfgProg) (prof : Profile) (thr : Nat) : CfgProg :=
  { prog with blocks := prog.blocks.filter (fun b => isHot prof thr b.id) ++
                        prog.blocks.filter (fun b => !isHot prof thr b.id) }
def orientTerm (prof : Profile) (thr : Nat) : Term → Term
  | .br c t e => if !isHot prof thr t && isHot prof thr e then .br (negCond c) e t else .br c t e
  | other => other
def orientBlock (prof : Profile) (thr : Nat) (b : BasicBlock) : BasicBlock := { b with term := orientTerm prof thr b.term }
def orientBranches (prog : CfgProg) (prof : Profile) (thr : Nat) : CfgProg :=
  { prog with blocks := prog.blocks.map (orientBlock prof thr) }
def isOutlineCandidate (entry : BlockId) (prof : Profile) (thr : Nat) (b : BasicBlock) : Bool :=
  (b.id != entry) && !isHot prof thr b.id && match b.term with | .trap _ _ => true | _ => false
def rewriteBlockForOutline (entry : BlockId) (prof : Profile) (thr : Nat) (b : BasicBlock) : BasicBlock :=
  if isOutlineCandidate entry prof thr b then { id := b.id, body := [], term := .callColdStub b.id } else b
def extractColdStubs (entry : BlockId) (prof : Profile) (thr : Nat) : List BasicBlock → List ColdStub
  | [] => []
  | b :: rest =>
      if isOutlineCandidate entry prof thr b then
        match b.term with
        | .trap code payload => { stubId := b.id, body := b.body, code := code, payload := payload } :: extractColdStubs entry prof thr rest
        | _ => extractColdStubs entry prof thr rest
      else extractColdStubs entry prof thr rest
def outlineColdErrorStubs (prog : CfgProg) (prof : Profile) (thr : Nat) : CfgProg :=
  { prog with blocks := prog.blocks.map (rewriteBlockForOutline prog.entry prof thr)
              coldStubs := prog.coldStubs ++ extractColdStubs prog.entry prof thr prog.blocks }
def pgoHotColdPass (prog : CfgProg) (prof : Profile) (thr : Nat) : CfgProg :=
  outlineColdErrorStubs (orientBranches (splitHotColdLayout prog prof thr) prof thr) prof thr

/-! ## Section 3: Lookup, Uniqueness, and Condition-Negation Lemmas -/
theorem evalCond_negCond (regs : Reg → Val) (c : Cond) : evalCond regs (negCond c) = !(evalCond regs c) := by
  cases c with
  | isZero _ | isNonZero _ | eqReg _ _ | neqReg _ _ => simp [negCond, evalCond, bne]
  | ltReg a b =>
      simp only [negCond, evalCond, ge_iff_le]; by_cases h : regs a < regs b
      · simp [h, Nat.not_le_of_gt h]
      · simp [h, Nat.le_of_not_lt h]
  | geReg a b =>
      simp only [negCond, evalCond, ge_iff_le]; by_cases h : regs b ≤ regs a
      · simp [h, Nat.not_lt_of_ge h]
      · simp [h, Nat.lt_of_not_ge h]
theorem negCond_involutive (c : Cond) : negCond (negCond c) = c := by cases c <;> rfl
theorem lookupBlock_append (xs ys : List BasicBlock) (bid : BlockId) :
    lookupBlock (xs ++ ys) bid = match lookupBlock xs bid with | some b => some b | none => lookupBlock ys bid := by
  induction xs with | nil => rfl | cons b _ ih => simp only [List.cons_append, lookupBlock]; by_cases h : (b.id == bid) = true <;> simp [h, ih]
theorem lookupBlock_filter_of_pred (bs : List BasicBlock) (p : BasicBlock → Bool) (bid : BlockId)
    (huniq : hasUniqueBlockIds bs = true) (hpred : ∀ b ∈ bs, b.id = bid → p b = true) :
    lookupBlock (bs.filter p) bid = lookupBlock bs bid := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [hasUniqueBlockIds, Bool.and_eq_true, Bool.not_eq_true'] at huniq
      have hpr : ∀ x ∈ rest, x.id = bid → p x = true := fun x hx => hpred x (List.mem_cons_of_mem b hx)
      by_cases hEq : b.id = bid
      · simp [List.filter, hpred b (List.mem_cons_self ..) hEq, lookupBlock, hEq]
      · cases hp : p b <;> simp [List.filter, hp, lookupBlock, beq_false_of_ne hEq, ih huniq.2 hpr]
theorem lookupBlock_filter_none (bs : List BasicBlock) (p : BasicBlock → Bool) (bid : BlockId)
    (hpred : ∀ b ∈ bs, b.id = bid → p b = false) : lookupBlock (bs.filter p) bid = none := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      have hpr : ∀ x ∈ rest, x.id = bid → p x = false := fun x hx => hpred x (List.mem_cons_of_mem b hx)
      by_cases hEq : b.id = bid
      · simp [List.filter, hpred b (List.mem_cons_self ..) hEq, ih hpr]
      · cases hp : p b <;> simp [List.filter, hp, lookupBlock, beq_false_of_ne hEq, ih hpr]
theorem lookupBlock_splitHotCold (bs : List BasicBlock) (prof : Profile) (thr : Nat) (bid : BlockId)
    (huniq : hasUniqueBlockIds bs = true) :
    lookupBlock (bs.filter (fun b => isHot prof thr b.id) ++ bs.filter (fun b => !isHot prof thr b.id)) bid = lookupBlock bs bid := by
  rw [lookupBlock_append]; cases hHot : isHot prof thr bid
  · rw [lookupBlock_filter_none bs _ bid (fun b _ hEq => by simp [hEq, hHot])]
    exact lookupBlock_filter_of_pred bs _ bid huniq (fun b _ hEq => by simp [hEq, hHot])
  · rw [lookupBlock_filter_of_pred bs _ bid huniq (fun b _ hEq => by simp [hEq, hHot])]
    cases lookupBlock bs bid with | some _ => rfl | none => exact lookupBlock_filter_none bs _ bid (fun b _ hEq => by simp [hEq, hHot])
theorem lookupBlock_map_id (bs : List BasicBlock) (f : BasicBlock → BasicBlock)
    (hid : ∀ b, (f b).id = b.id) (bid : BlockId) : lookupBlock (bs.map f) bid = (lookupBlock bs bid).map f := by
  induction bs with | nil => rfl | cons b _ ih => simp only [List.map, lookupBlock, hid b]; by_cases h : (b.id == bid) = true <;> simp [h, ih]
theorem lookupStub_append (xs ys : List ColdStub) (sid : BlockId) :
    lookupStub (xs ++ ys) sid = match lookupStub xs sid with | some s => some s | none => lookupStub ys sid := by
  induction xs with | nil => rfl | cons s _ ih => simp only [List.cons_append, lookupStub]; by_cases h : (s.stubId == sid) = true <;> simp [h, ih]
theorem lookupStub_none_of_false (stubs : List ColdStub) (sid : BlockId) (h : hasStubId stubs sid = false) :
    lookupStub stubs sid = none := by
  induction stubs with | nil => rfl | cons _ _ ih => simp only [hasStubId, Bool.or_eq_false_iff] at h; simp [lookupStub, h.1, ih h.2]
theorem lookupStub_some_of_true (stubs : List ColdStub) (sid : BlockId) (h : hasStubId stubs sid = true) :
    ∃ s, lookupStub stubs sid = some s := by
  induction stubs with
  | nil => simp [hasStubId] at h
  | cons s _ ih =>
      simp only [hasStubId, Bool.or_eq_true] at h; by_cases hEq : (s.stubId == sid) = true
      · exact ⟨s, by simp [lookupStub, hEq]⟩
      · rcases h with hT | hR
        · exact absurd hT hEq
        · rcases ih hR with ⟨s', hs'⟩; exact ⟨s', by simp [lookupStub, hEq, hs']⟩
theorem lookupBlock_mem (bs : List BasicBlock) (bid : BlockId) (b : BasicBlock) (h : lookupBlock bs bid = some b) :
    b ∈ bs ∧ b.id = bid := by
  induction bs with
  | nil => simp [lookupBlock] at h
  | cons x _ ih =>
      simp only [lookupBlock] at h; by_cases hEq : (x.id == bid) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨List.mem_cons_self .., beq_iff_eq.mp hEq⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h; rcases ih h with ⟨hM, hI⟩; exact ⟨List.mem_cons_of_mem x hM, hI⟩
theorem lookupStub_extract_of_lookupBlock (entry : BlockId) (prof : Profile) (thr : Nat)
    (bs : List BasicBlock) (bid : BlockId) (b : BasicBlock) (code : ErrCode) (payload : Reg)
    (hLk : lookupBlock bs bid = some b) (hCand : isOutlineCandidate entry prof thr b = true) (hTrap : b.term = .trap code payload) :
    lookupStub (extractColdStubs entry prof thr bs) bid = some { stubId := b.id, body := b.body, code := code, payload := payload } := by
  induction bs with
  | nil => simp [lookupBlock] at hLk
  | cons x _ ih =>
      simp only [lookupBlock] at hLk; by_cases hEq : (x.id == bid) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hLk; subst hLk; simp [extractColdStubs, hCand, hTrap, lookupStub, hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hLk; simp only [extractColdStubs]; split
        · split
          · simp [lookupStub, hEq, ih hLk]
          · exact ih hLk
        · exact ih hLk

/-! ## Section 4: CFG Semantic Equivalence Proofs -/
theorem splitHotColdLayout_runFrom_equiv (prog : CfgProg) (prof : Profile) (thr : Nat)
    (huniq : hasUniqueBlockIds prog.blocks = true) :
    ∀ fuel pc st, runFrom (splitHotColdLayout prog prof thr) fuel pc st = runFrom prog fuel pc st := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ _ ih =>
      intro pc st; simp only [runFrom]
      rw [show lookupBlock (splitHotColdLayout prog prof thr).blocks pc = lookupBlock prog.blocks pc from
        lookupBlock_splitHotCold prog.blocks prof thr pc huniq]
      cases lookupBlock prog.blocks pc with
      | none => rfl
      | some blk =>
          dsimp only; cases blk.term with
          | jmp tgt => exact ih tgt (execBody blk.body st)
          | br c _ _ => dsimp only; cases evalCond (execBody blk.body st).regs c <;> simp [ih]
          | ret _ | trap _ _ | callColdStub _ => rfl
theorem orientBranches_runFrom_equiv (prog : CfgProg) (prof : Profile) (thr : Nat) :
    ∀ fuel pc st, runFrom (orientBranches prog prof thr) fuel pc st = runFrom prog fuel pc st := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ _ ih =>
      intro pc st; simp only [runFrom]
      rw [show lookupBlock (orientBranches prog prof thr).blocks pc = (lookupBlock prog.blocks pc).map (orientBlock prof thr) from
        lookupBlock_map_id prog.blocks (orientBlock prof thr) (fun _ => rfl) pc]
      cases lookupBlock prog.blocks pc with
      | none => rfl
      | some blk =>
          simp only [Option.map_some, orientBlock]; cases blk.term with
          | jmp tgt => exact ih tgt (execBody blk.body st)
          | br c t e =>
              simp only [orientTerm]; cases hFlip : (!isHot prof thr t && isHot prof thr e) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, evalCond_negCond] <;>
                cases evalCond (execBody blk.body st).regs c <;> simp [ih]
          | ret _ | trap _ _ | callColdStub _ => rfl
theorem outlineColdErrorStubs_runFrom_equiv (prog : CfgProg) (prof : Profile) (thr : Nat)
    (hdisj : ∀ b ∈ prog.blocks, hasStubId prog.coldStubs b.id = false)
    (hnoDang : ∀ b ∈ prog.blocks, ∀ sid, b.term = .callColdStub sid → hasStubId prog.coldStubs sid = true) :
    ∀ fuel pc st, runFrom (outlineColdErrorStubs prog prof thr) fuel pc st = runFrom prog fuel pc st := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ _ ih =>
      intro pc st; simp only [runFrom]
      have hId : ∀ b, (rewriteBlockForOutline prog.entry prof thr b).id = b.id := by intro b; unfold rewriteBlockForOutline; split <;> rfl
      rw [show lookupBlock (outlineColdErrorStubs prog prof thr).blocks pc =
            (lookupBlock prog.blocks pc).map (rewriteBlockForOutline prog.entry prof thr) from
          lookupBlock_map_id prog.blocks (rewriteBlockForOutline prog.entry prof thr) hId pc]
      cases hLk : lookupBlock prog.blocks pc with
      | none => rfl
      | some blk =>
          simp only [Option.map_some, rewriteBlockForOutline]; rcases lookupBlock_mem prog.blocks pc blk hLk with ⟨hMem, hBid⟩
          by_cases hCand : isOutlineCandidate prog.entry prof thr blk = true
          · simp only [hCand, ↓reduceIte, execBody, List.foldl_nil, outlineColdErrorStubs]
            have hTrap : ∃ code payload, blk.term = .trap code payload := by
              unfold isOutlineCandidate at hCand; cases hT : blk.term <;> simp [hT] at hCand; exact ⟨_, _, rfl⟩
            rcases hTrap with ⟨code, payload, hT⟩
            rw [lookupStub_append, lookupStub_none_of_false prog.coldStubs blk.id (hdisj blk hMem), hBid,
                lookupStub_extract_of_lookupBlock prog.entry prof thr prog.blocks pc blk code payload hLk hCand hT, hT]
          · simp only [hCand, Bool.false_eq_true, ↓reduceIte]; cases hTerm : blk.term with
            | jmp tgt => exact ih tgt (execBody blk.body st)
            | br c _ _ => dsimp only; cases evalCond (execBody blk.body st).regs c <;> simp [ih]
            | ret _ | trap _ _ => rfl
            | callColdStub sid =>
                rcases lookupStub_some_of_true prog.coldStubs sid (hnoDang blk hMem sid hTerm) with ⟨s, hs⟩
                simp only [outlineColdErrorStubs, lookupStub_append, hs]

/-- End-to-End Composed CFG Semantic Equivalence Theorem. -/
theorem pgoHotColdPass_sem_equiv (prog : CfgProg) (prof : Profile) (thr : Nat)
    (hwf : WellFormedCfg prog) (fuel : Nat) (initRegs : Reg → Val) :
    runCfg (pgoHotColdPass prog prof thr) fuel initRegs = runCfg prog fuel initRegs := by
  rcases hwf with ⟨huniq, hdisj, hnoDang⟩; unfold runCfg pgoHotColdPass
  let s1 := splitHotColdLayout prog prof thr; let s2 := orientBranches s1 prof thr
  have h1 := splitHotColdLayout_runFrom_equiv prog prof thr huniq fuel prog.entry { regs := initRegs, trace := [] }
  have h2 := orientBranches_runFrom_equiv s1 prof thr fuel prog.entry { regs := initRegs, trace := [] }
  have hdisj2 : ∀ b ∈ s2.blocks, hasStubId s2.coldStubs b.id = false := by
    intro b hb; simp only [s2, s1, orientBranches, splitHotColdLayout, List.mem_map, List.mem_append, List.mem_filter] at hb
    rcases hb with ⟨orig, (⟨hM, _⟩ | ⟨hM, _⟩), rfl⟩ <;> exact hdisj orig hM
  have hnoDang2 : ∀ b ∈ s2.blocks, ∀ sid, b.term = .callColdStub sid → hasStubId s2.coldStubs sid = true := by
    intro b hb sid hTerm; simp only [s2, s1, orientBranches, splitHotColdLayout, List.mem_map, List.mem_append, List.mem_filter] at hb
    rcases hb with ⟨orig, (⟨hM, _⟩ | ⟨hM, _⟩), rfl⟩ <;>
    · simp only [orientBlock] at hTerm; cases hOT : orig.term <;> simp [orientTerm, hOT] at hTerm
      · split at hTerm <;> cases hTerm
      · exact hnoDang orig hM sid (by rw [hOT, hTerm])
  exact (outlineColdErrorStubs_runFrom_equiv s2 prof thr hdisj2 hnoDang2 fuel prog.entry _).trans (h2.trans h1)

/-! ## Section 5: Branch-Layout Preservation, Hot/Cold Partitioning & I-Cache Footprint -/
def HotBeforeCold (bs : List BasicBlock) (prof : Profile) (thr : Nat) : Prop :=
  ∀ i j (hi : i < bs.length) (hj : j < bs.length), i < j → isHot prof thr (bs[i]).id = false → isHot prof thr (bs[j]).id = false
def BranchHotFirst (bs : List BasicBlock) (prof : Profile) (thr : Nat) : Prop :=
  ∀ b ∈ bs, ∀ c t e, b.term = .br c t e → isHot prof thr e = true → isHot prof thr t = true
def branchTargets : Term → List BlockId | .jmp tgt => [tgt] | .br _ t e => [t, e] | _ => []
def inlineInstrCount : List BasicBlock → Nat | [] => 0 | b :: rest => b.body.length + inlineInstrCount rest
def stubInstrCount : List ColdStub → Nat | [] => 0 | s :: rest => s.body.length + stubInstrCount rest
theorem hotBeforeCold_append_filter (bs : List BasicBlock) (prof : Profile) (thr : Nat) :
    HotBeforeCold (bs.filter (fun b => isHot prof thr b.id) ++ bs.filter (fun b => !isHot prof thr b.id)) prof thr := by
  intro i j hi hj hij hColdI
  by_cases hlt : i < (bs.filter (fun b => isHot prof thr b.id)).length
  · have hMemHot : (bs.filter (fun b => isHot prof thr b.id) ++ bs.filter (fun b => !isHot prof thr b.id))[i] ∈
        bs.filter (fun b => isHot prof thr b.id) := by rw [List.getElem_append_left hlt]; exact List.getElem_mem hlt
    have hHotI : isHot prof thr _ = true := (List.mem_filter.mp hMemHot).2; rw [hHotI] at hColdI; cases hColdI
  · have hjGe : (bs.filter (fun b => isHot prof thr b.id)).length ≤ j := by omega
    have hMemCold : (bs.filter (fun b => isHot prof thr b.id) ++ bs.filter (fun b => !isHot prof thr b.id))[j] ∈
        bs.filter (fun b => !isHot prof thr b.id) := by
      rw [List.getElem_append_right hjGe]; exact List.getElem_mem (by rw [List.length_append] at hj; omega)
    simpa [Bool.not_eq_true'] using (List.mem_filter.mp hMemCold).2
theorem hotBeforeCold_map_id (bs : List BasicBlock) (f : BasicBlock → BasicBlock)
    (hid : ∀ b, (f b).id = b.id) (prof : Profile) (thr : Nat) (h : HotBeforeCold bs prof thr) :
    HotBeforeCold (bs.map f) prof thr := by
  intro i j hi hj hij hColdI; rw [List.length_map] at hi hj; simp only [List.getElem_map, hid] at hColdI ⊢; exact h i j hi hj hij hColdI

/-- Theorem: `pgoHotColdPass` guarantees a contiguous hot-before-cold basic-block layout. -/
theorem pgoHotColdPass_hot_before_cold (prog : CfgProg) (prof : Profile) (thr : Nat) :
    HotBeforeCold (pgoHotColdPass prog prof thr).blocks prof thr := by
  unfold pgoHotColdPass outlineColdErrorStubs orientBranches splitHotColdLayout; dsimp only
  apply hotBeforeCold_map_id _ (rewriteBlockForOutline prog.entry prof thr) (by intro b; unfold rewriteBlockForOutline; split <;> rfl)
  apply hotBeforeCold_map_id _ (orientBlock prof thr) (fun _ => rfl)
  exact hotBeforeCold_append_filter prog.blocks prof thr

/-- Theorem: `pgoHotColdPass` guarantees hot-first polarity on every conditional branch. -/
theorem pgoHotColdPass_branch_hot_first (prog : CfgProg) (prof : Profile) (thr : Nat) :
    BranchHotFirst (pgoHotColdPass prog prof thr).blocks prof thr := by
  intro b hb c t e hTerm hHotE
  simp only [pgoHotColdPass, outlineColdErrorStubs, orientBranches, List.mem_map] at hb
  rcases hb with ⟨b2, ⟨b1, _, rfl⟩, rfl⟩; unfold rewriteBlockForOutline at hTerm; split at hTerm
  · cases hTerm
  · simp only [orientBlock] at hTerm; cases hOrig : b1.term <;> simp [orientTerm, hOrig] at hTerm
    split at hTerm
    · rename_i hCond; simp only [Term.br.injEq] at hTerm; rcases hTerm with ⟨_, rfl, rfl⟩; exact hCond.2
    · rename_i hCond; simp only [Term.br.injEq] at hTerm; rcases hTerm with ⟨_, rfl, rfl⟩
      cases hHotT : isHot prof thr _
      · exact absurd ⟨hHotT, hHotE⟩ hCond
      · rfl

/-- Theorem: `pgoHotColdPass` preserves entry ID and exact CFG successor targets per block. -/
theorem pgoHotColdPass_layout_targets_preserved (prog : CfgProg) (prof : Profile) (thr : Nat)
    (huniq : hasUniqueBlockIds prog.blocks = true) (bid : BlockId) (b : BasicBlock)
    (hLk : lookupBlock prog.blocks bid = some b) :
    (pgoHotColdPass prog prof thr).entry = prog.entry ∧
    ∃ b', lookupBlock (pgoHotColdPass prog prof thr).blocks bid = some b' ∧
      ∀ x, x ∈ branchTargets b'.term ↔ x ∈ branchTargets b.term := by
  refine ⟨rfl, ?_⟩; simp only [pgoHotColdPass, outlineColdErrorStubs, orientBranches, splitHotColdLayout]
  have hIdOut : ∀ u, (rewriteBlockForOutline prog.entry prof thr u).id = u.id := by intro u; unfold rewriteBlockForOutline; split <;> rfl
  rw [lookupBlock_map_id _ (rewriteBlockForOutline prog.entry prof thr) hIdOut bid,
      lookupBlock_map_id _ (orientBlock prof thr) (fun _ => rfl) bid,
      lookupBlock_splitHotCold prog.blocks prof thr bid huniq, hLk]
  refine ⟨_, rfl, ?_⟩; intro x; unfold rewriteBlockForOutline; split
  · rename_i hCand; unfold isOutlineCandidate at hCand; simp only [orientBlock] at hCand
    cases hT : b.term <;> simp [orientTerm, hT] at hCand
    · split at hCand <;> simp at hCand; rename_i hEq; split at hEq <;> cases hEq
    · simp [branchTargets]
  · cases hT : b.term with
    | jmp _ | ret _ | trap _ _ | callColdStub _ => simp [orientBlock, orientTerm, hT]
    | br _ _ _ => simp only [orientBlock, orientTerm, hT]; split <;> simp [branchTargets, or_comm]
theorem inlineInstrCount_append (xs ys : List BasicBlock) :
    inlineInstrCount (xs ++ ys) = inlineInstrCount xs + inlineInstrCount ys := by
  induction xs with | nil => simp [inlineInstrCount] | cons _ _ ih => simp [inlineInstrCount, ih, Nat.add_assoc]
theorem inlineInstrCount_filter_split (bs : List BasicBlock) (p : BasicBlock → Bool) :
    inlineInstrCount (bs.filter p) + inlineInstrCount (bs.filter (fun b => !p b)) = inlineInstrCount bs := by
  induction bs with | nil => rfl | cons b _ ih => cases hp : p b <;> simp [List.filter, hp, inlineInstrCount] <;> omega
theorem inlineInstrCount_map_body (bs : List BasicBlock) (f : BasicBlock → BasicBlock)
    (hbody : ∀ b, (f b).body = b.body) : inlineInstrCount (bs.map f) = inlineInstrCount bs := by
  induction bs with | nil => rfl | cons b _ ih => simp [inlineInstrCount, hbody b, ih]
theorem inlineInstrCount_outline_conservation (entry : BlockId) (prof : Profile) (thr : Nat) (bs : List BasicBlock) :
    inlineInstrCount (bs.map (rewriteBlockForOutline entry prof thr)) +
      stubInstrCount (extractColdStubs entry prof thr bs) = inlineInstrCount bs := by
  induction bs with
  | nil => rfl
  | cons b _ ih =>
      simp only [List.map, inlineInstrCount, rewriteBlockForOutline, extractColdStubs]
      by_cases hCand : isOutlineCandidate entry prof thr b = true
      · simp only [hCand, ↓reduceIte, List.length_nil, Nat.zero_add]
        have hTrap : ∃ code payload, b.term = .trap code payload := by
          unfold isOutlineCandidate at hCand; cases hT : b.term <;> simp [hT] at hCand; exact ⟨_, _, rfl⟩
        rcases hTrap with ⟨code, payload, hT⟩; simp only [hT, stubInstrCount]; omega
      · simp only [hCand, Bool.false_eq_true, ↓reduceIte]; omega

/-- Theorem: Exact instruction conservation and inline I-cache footprint shrinkage under `pgoHotColdPass`. -/
theorem pgoHotColdPass_icache_conservation (prog : CfgProg) (prof : Profile) (thr : Nat) :
    inlineInstrCount (pgoHotColdPass prog prof thr).blocks +
      stubInstrCount (extractColdStubs prog.entry prof thr (orientBranches (splitHotColdLayout prog prof thr) prof thr).blocks) =
      inlineInstrCount prog.blocks := by
  dsimp only [pgoHotColdPass, outlineColdErrorStubs, orientBranches, splitHotColdLayout]
  rw [inlineInstrCount_outline_conservation, inlineInstrCount_map_body _ (orientBlock prof thr) (fun _ => rfl),
      inlineInstrCount_append, inlineInstrCount_filter_split]
theorem pgoHotColdPass_icache_shrink (prog : CfgProg) (prof : Profile) (thr : Nat) :
    inlineInstrCount (pgoHotColdPass prog prof thr).blocks ≤ inlineInstrCount prog.blocks := by
  have := pgoHotColdPass_icache_conservation prog prof thr; omega

/-! ## Section 6: Executable Positive Witness & Fail-Closed Negative Controls -/
def sampleProf : Profile | 0 => 1000 | 1 => 2 | 2 => 995 | 3 => 995 | 4 => 3 | _ => 0
def sampleProg : CfgProg :=
  { entry := 0, coldStubs := []
    blocks :=
      [ { id := 0, body := [.logEvent 0], term := .br (.isZero 0) 1 2 }
      , { id := 1, body := [.setConst 1 900, .add 2 0 1, .logEvent 2], term := .trap 42 2 }
      , { id := 2, body := [.setConst 1 10, .mul 2 0 1], term := .br (.ltReg 2 1) 4 3 }
      , { id := 3, body := [.logEvent 2], term := .ret 2 }
      , { id := 4, body := [.setConst 2 99, .logEvent 2], term := .ret 2 } ] }
def initHotRegs : Reg → Val | 0 => 7 | _ => 0
def initColdErrRegs : Reg → Val | 0 => 0 | _ => 0
theorem witness_positive_pgo_split_and_outline :
    let opt := pgoHotColdPass sampleProg sampleProf 100
    hasUniqueBlockIds sampleProg.blocks = true ∧ opt.blocks.map BasicBlock.id = [0, 2, 3, 1, 4] ∧
    (lookupBlock opt.blocks 0).map BasicBlock.term = some (.br (.isNonZero 0) 2 1) ∧
    opt.coldStubs.length = 1 ∧ inlineInstrCount sampleProg.blocks = 9 ∧ inlineInstrCount opt.blocks = 6 ∧
    runCfg opt 10 initHotRegs = runCfg sampleProg 10 initHotRegs ∧ runCfg opt 10 initHotRegs = .returned 70 [7, 70] ∧
    runCfg opt 10 initColdErrRegs = runCfg sampleProg 10 initColdErrRegs ∧
    runCfg opt 10 initColdErrRegs = .trapped 42 900 [0, 900] := by decide
def progNegDupIds : CfgProg :=
  { entry := 0, coldStubs := []
    blocks := [ { id := 0, body := [], term := .jmp 1 }, { id := 1, body := [.setConst 0 11], term := .ret 0 },
                { id := 1, body := [.setConst 0 99], term := .ret 0 } ] }
theorem negControl1_duplicate_ids_rejected : hasUniqueBlockIds progNegDupIds.blocks = false := by decide
def progNegHotTrap : CfgProg :=
  { entry := 0, coldStubs := []
    blocks := [ { id := 0, body := [], term := .jmp 2 }, { id := 2, body := [.setConst 0 77], term := .trap 9 0 } ] }
theorem negControl2_hot_trap_not_outlined :
    let opt := pgoHotColdPass progNegHotTrap sampleProf 100
    opt.coldStubs = [] ∧ inlineInstrCount opt.blocks = inlineInstrCount progNegHotTrap.blocks ∧
    runCfg opt 10 initHotRegs = .trapped 9 77 [] := by decide
theorem negControl3_cold_ret_not_outlined :
    let opt := pgoHotColdPass sampleProg sampleProf 100
    (lookupBlock opt.blocks 4).map BasicBlock.term = some (.ret 2) ∧ hasStubId opt.coldStubs 4 = false := by decide

end ZedVerify.OptPgoHotColdBlockSplittingSound
