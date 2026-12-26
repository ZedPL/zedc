/-
  Wave 59 — Stage 1 S65 `@cryptosafe` Return-VReg Preservation Across `IR_WIPE`
  Epilogues and `ir_validate` Use-After-Wipe Rejection Soundness
  (`verify/lean/Stage1S65CryptosafeRetWipeSound.lean`).

  Formalizes CLAUDE_AUDIT S65 across `zed/selfhost/stage1_driver/ir_build.zed`
  and `zed/backend/x64_full/ir_validate.zed` (plus `arm64_full/ir_cfg_cs.zed`):
  1. Concrete Low-ZIR instruction/block/dominator-tree AST (`IrOp`, `DomNode`),
     register-file + wipe-state operational semantics (`evalOps`) and raw
     hardware zero-overwrite semantics (`evalOpsRaw`).
  2. `@cryptosafe` epilogue emission (`emitRetCheckedS65`, `emitRetWordCheckedS65`,
     and copy-before-wipe `emitRetCopyWipeS65`) excluding returned vregs from
     the `IR_WIPE` kill list while still zeroizing every non-returned secret
     vreg in `wipeVRegs`.
  3. Fail-closed `ir_validate` use-after-wipe verification both intra-block
     (`irValidateUseAfterWipe`) and across dominator trees (`irValidateDomTree`),
     with soundness (validated IR never traps on use-after-wipe and matches raw
     hardware semantics) and straight-line completeness.
  4. Unconditional rejection of pre-S65 buggy epilogues (`emitRetCheckedBuggy`,
     `emitRetWordCheckedBuggy`) whenever a returned vreg appears in `wipeVRegs`,
     paired with executable `decide` counterexamples and positive witnesses.
-/

namespace ZedVerify.Stage1S65CryptosafeRetWipeSound

/-! ## 1. Core Low-ZIR Types, Instructions, and Operand Classification -/

abbrev VReg := Nat
abbrev BlockId := Nat
abbrev Val := Int

/-- Constructive boolean equality on `VReg` (`Nat`) with zero classical axioms. -/
def vregEq : VReg → VReg → Bool
  | 0,     0     => true
  | 0,     _ + 1 => false
  | _ + 1, 0     => false
  | a + 1, b + 1 => vregEq a b

/-- Constructive membership test `v ∈ l` on `List VReg`. -/
def vregIn (v : VReg) : List VReg → Bool
  | []      => false
  | x :: xs => if vregEq v x then true else vregIn v xs

/-- Constructive list filter excluding any vreg in `excl`. -/
def filterNotIn (excl : List VReg) : List VReg → List VReg
  | []      => []
  | w :: ws => if vregIn w excl then filterNotIn excl ws else w :: filterNotIn excl ws

/-- Secrecy lattice tag matching `SEC_TAG` in `ir_validate.zed` / `ir_cfg_cs.zed`. -/
inductive SecTag where
  | pub
  | secret
  deriving DecidableEq, Repr

/-- Per-vreg wipe status matching `WIPE_ST` (`#live <-> 0`, `#wiped <-> 1`). -/
inductive WipeSt where
  | live
  | wiped
  deriving DecidableEq, Repr

/-- Concrete Low-ZIR instruction set covering `@cryptosafe` ops, `IR_WIPE`,
    `IR_RET`, and `IR_RET_WORD`. -/
inductive IrOp where
  | param (dst : VReg) (sec : SecTag)
  | constI64 (dst : VReg) (imm : Int)
  | mov (dst src : VReg)
  | add (dst a0 a1 : VReg)
  | sub (dst a0 a1 : VReg)
  | select (dst cond a0 a1 : VReg)
  | call (dst : VReg) (args : List VReg)
  | wipe (target : VReg)
  | ret (v : VReg)
  | retWord (lo hi : VReg)
  deriving DecidableEq, Repr

/-- Operand vregs read (consumed) by an instruction. `IR_WIPE` zeroes its target
    rather than consuming it as a live data operand. -/
def IrOp.readUses : IrOp → List VReg
  | .param _ _        => []
  | .constI64 _ _     => []
  | .mov _ src        => [src]
  | .add _ a0 a1      => [a0, a1]
  | .sub _ a0 a1      => [a0, a1]
  | .select _ c a0 a1 => [c, a0, a1]
  | .call _ args      => args
  | .wipe _           => []
  | .ret v            => [v]
  | .retWord lo hi    => [lo, hi]

/-- Destination vreg defined by an instruction, if any. -/
def IrOp.defVReg : IrOp → Option VReg
  | .param dst _       => some dst
  | .constI64 dst _    => some dst
  | .mov dst _         => some dst
  | .add dst _ _       => some dst
  | .sub dst _ _       => some dst
  | .select dst _ _ _  => some dst
  | .call dst _        => some dst
  | .wipe _            => none
  | .ret _             => none
  | .retWord _ _       => none

/-- Returns `true` iff the instruction is a block-closing return terminator. -/
def IrOp.isRet : IrOp → Bool
  | .ret _       => true
  | .retWord _ _ => true
  | _            => false

/-- Dominator-tree node representing a CFG basic block and its immediately
    dominated child blocks (mirroring `ir_cfg_cs.zed` dominator-tree DFS). -/
inductive DomNode where
  | node (bid : BlockId) (ops : List IrOp) (children : List DomNode)
  deriving Repr

/-! ## 2. Operational Semantics: Checked Abstract Machine & Raw Hardware Model -/

abbrev RegFile := VReg → Val
abbrev WipeMap := VReg → WipeSt

/-- Concrete machine state tracking register values and wipe status. -/
structure ExecState where
  regs  : RegFile
  wiped : WipeMap

/-- Update a register file at a single vreg (constructive, zero classical axioms). -/
def RegFile.write (rf : RegFile) (r : VReg) (v : Val) : RegFile :=
  fun x => match vregEq x r with | true => v | false => rf x

/-- Update a wipe map at a single vreg (constructive, zero classical axioms). -/
def WipeMap.mark (wm : WipeMap) (r : VReg) (st : WipeSt) : WipeMap :=
  fun x => match vregEq x r with | true => st | false => wm x

/-- Return payload for `IR_RET` (single word) or `IR_RET_WORD` (tag/payload pair). -/
inductive RetVal where
  | single (v : Val)
  | word (lo hi : Val)
  deriving DecidableEq, Repr

/-- Checked execution outcome detecting any use-after-wipe trap. -/
inductive ExecOutcome where
  | halted (rv : RetVal) (finalState : ExecState)
  | useAfterWipe (badVReg : VReg)
  | fellThrough (finalState : ExecState)

/-- Finds the first vreg in `uses` that is currently marked `.wiped`. -/
def firstWipedUse (wm : WipeMap) : List VReg → Option VReg
  | []      => none
  | u :: us =>
      match wm u with
      | .wiped => some u
      | .live  => firstWipedUse wm us

/-- Evaluates a single non-returning instruction on `regs`. -/
def evalPureOp (op : IrOp) (rf : RegFile) : RegFile :=
  match op with
  | .param _ _        => rf
  | .constI64 dst imm => rf.write dst imm
  | .mov dst src      => rf.write dst (rf src)
  | .add dst a0 a1    => rf.write dst (rf a0 + rf a1)
  | .sub dst a0 a1    => rf.write dst (rf a0 - rf a1)
  | .select dst c a b =>
      rf.write dst (match rf c with | .ofNat 0 => rf b | _ => rf a)
  | .call dst args    => rf.write dst (args.foldl (fun acc r => acc + rf r) 0)
  | .wipe target      => rf.write target 0
  | .ret _            => rf
  | .retWord _ _      => rf

/-- Updates the wipe map after executing a non-returning instruction. -/
def stepWipeMap (op : IrOp) (wm : WipeMap) : WipeMap :=
  match op with
  | .wipe target => wm.mark target .wiped
  | _            => wm

/-- Checked big-step operational semantics for a sequence of Low-ZIR ops.
    Any read of a wiped vreg immediately traps with `.useAfterWipe`. -/
def evalOps : List IrOp → ExecState → ExecOutcome
  | [], st => .fellThrough st
  | op :: rest, st =>
      match firstWipedUse st.wiped op.readUses with
      | some bad => .useAfterWipe bad
      | none =>
          match op with
          | .ret v        => .halted (.single (st.regs v)) st
          | .retWord l h  => .halted (.word (st.regs l) (st.regs h)) st
          | _             =>
              let st' : ExecState := {
                regs  := evalPureOp op st.regs
                wiped := stepWipeMap op st.wiped
              }
              evalOps rest st'

/-- Raw hardware-like operational semantics: `IR_WIPE` literally overwrites the
    target register with `0`, and subsequent reads observe `0` without trapping. -/
def evalOpsRaw : List IrOp → RegFile → Option (RetVal × RegFile)
  | [], _ => none
  | op :: rest, rf =>
      match op with
      | .ret v       => some (.single (rf v), rf)
      | .retWord l h => some (.word (rf l) (rf h), rf)
      | _            => evalOpsRaw rest (evalPureOp op rf)

/-! ## 3. Epilogue Emission: Pre-S65 Buggy vs. S65 Fixed Builders -/

/-- Pre-S65 `irb_emit_wipes`: emits `IR_WIPE(w)` for every `w ∈ wipeVRegs`
    without excluding returned vregs. -/
def emitWipesRaw (cryptosafe : Bool) (wipeVRegs : List VReg) : List IrOp :=
  if cryptosafe then wipeVRegs.map IrOp.wipe else []

/-- S65 fixed `irb_emit_wipes_excluding`: emits `IR_WIPE(w)` only for
    `w ∈ wipeVRegs` that are NOT in `exclude`. -/
def emitWipesExcluding (cryptosafe : Bool) (exclude : List VReg) (wipeVRegs : List VReg) :
    List IrOp :=
  if cryptosafe then
    (filterNotIn exclude wipeVRegs).map IrOp.wipe
  else
    []

/-- Pre-S65 buggy `irb_emit_ret_checked`: wipes every vreg in `wipeVRegs`,
    then returns `retVReg`. -/
def emitRetCheckedBuggy (cryptosafe : Bool) (retVReg : VReg) (wipeVRegs : List VReg) :
    List IrOp :=
  emitWipesRaw cryptosafe wipeVRegs ++ [.ret retVReg]

/-- Pre-S65 buggy `irb_emit_ret_word_checked`: wipes every vreg in `wipeVRegs`,
    then returns `(lo, hi)`. -/
def emitRetWordCheckedBuggy (cryptosafe : Bool) (lo hi : VReg) (wipeVRegs : List VReg) :
    List IrOp :=
  emitWipesRaw cryptosafe wipeVRegs ++ [.retWord lo hi]

/-- S65 fixed `irb_emit_ret_checked`: excludes `retVReg` from `IR_WIPE` epilogue. -/
def emitRetCheckedS65 (cryptosafe : Bool) (retVReg : VReg) (wipeVRegs : List VReg) :
    List IrOp :=
  emitWipesExcluding cryptosafe [retVReg] wipeVRegs ++ [.ret retVReg]

/-- S65 fixed `irb_emit_ret_word_checked`: excludes both `lo` and `hi` from
    `IR_WIPE` epilogue. -/
def emitRetWordCheckedS65 (cryptosafe : Bool) (lo hi : VReg) (wipeVRegs : List VReg) :
    List IrOp :=
  emitWipesExcluding cryptosafe [lo, hi] wipeVRegs ++ [.retWord lo hi]

/-- Alternative S65 copy-before-wipe epilogue: copies `retVReg` into a fresh
    vreg `freshDst ∉ wipeVRegs`, wipes ALL `wipeVRegs`, and returns `freshDst`. -/
def emitRetCopyWipeS65 (cryptosafe : Bool) (freshDst retVReg : VReg) (wipeVRegs : List VReg) :
    List IrOp :=
  if cryptosafe then
    [.mov freshDst retVReg] ++ emitWipesRaw true wipeVRegs ++ [.ret freshDst]
  else
    [.ret retVReg]

/-! ## 4. `ir_validate` Use-After-Wipe Static Verifier (Intra-Block & Dominator Tree) -/

/-- Fail-closed validation result matching `ir_validate` / `ir_cfg_cs`. -/
inductive ValidateErr where
  | ok
  | useAfterWipe (opIdx : Nat) (vreg : VReg)
  deriving DecidableEq, Repr

/-- Finds the first vreg in `uses` present in the statically-wiped list. -/
def findWipedInList (wiped : List VReg) : List VReg → Option VReg
  | []      => none
  | u :: us => match vregIn u wiped with | true => some u | false => findWipedInList wiped us

/-- Intra-block use-after-wipe scan advancing `(wiped, idx)` through `ops`. -/
def validateOpsLoop : List IrOp → List VReg → Nat → (ValidateErr × List VReg)
  | [], wiped, _ => (.ok, wiped)
  | op :: rest, wiped, idx =>
      match findWipedInList wiped op.readUses with
      | some bad => (.useAfterWipe idx bad, wiped)
      | none =>
          let wiped' :=
            match op with
            | .wipe t => t :: wiped
            | _       => wiped
          match op with
          | .ret _       => (.ok, wiped')
          | .retWord _ _ => (.ok, wiped')
          | _            => validateOpsLoop rest wiped' (idx + 1)

/-- Top-level intra-block `ir_validate` use-after-wipe check. -/
def irValidateUseAfterWipe (ops : List IrOp) : ValidateErr :=
  (validateOpsLoop ops [] 0).1

/- Mutual structural dominator-tree DFS validator (mirroring `ir_cfg_cs.zed`
   with undoable wiped state via functional recursion). -/
mutual
  /-- Validates a dominator-tree node and all immediately dominated children. -/
  def validateDomNode (wipedIn : List VReg) : DomNode → ValidateErr
    | .node _ ops children =>
        match validateOpsLoop ops wipedIn 0 with
        | (.useAfterWipe idx bad, _) => .useAfterWipe idx bad
        | (.ok, wipedOut)            => validateDomChildren wipedOut children

  /-- Validates a list of dominated child subtrees under `wipedIn`. -/
  def validateDomChildren (wipedIn : List VReg) : List DomNode → ValidateErr
    | []      => .ok
    | c :: cs =>
        match validateDomNode wipedIn c with
        | .ok => validateDomChildren wipedIn cs
        | err => err
end

/-- Top-level dominator-tree use-after-wipe check starting from an empty wipe set. -/
def irValidateDomTree (root : DomNode) : ValidateErr :=
  validateDomNode [] root

/-- Relation: `ops` is the concatenation of instructions along some root-to-node
    dominator path inside `tree` (where non-terminal prefix blocks have no early `ret`). -/
inductive DomPathOps : DomNode → List IrOp → Prop where
  | here (bid : BlockId) (ops : List IrOp) (children : List DomNode) :
      DomPathOps (.node bid ops children) ops
  | step (bid : BlockId) (ops childOps : List IrOp) (c : DomNode) (children : List DomNode) :
      c ∈ children →
      (∀ op ∈ ops, op.isRet = false) →
      DomPathOps c childOps →
      DomPathOps (.node bid ops children) (ops ++ childOps)

/-! ## 5. Fundamental Constructive Helper Lemmas (Zero `Classical.choice`) -/

theorem vregEq_refl (a : VReg) : vregEq a a = true := by
  induction a with
  | zero => rfl
  | succ n ih => exact ih

theorem vregEq_true_eq {a b : VReg} (h : vregEq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ _ => cases h
  | succ m ih =>
      cases b with
      | zero => cases h
      | succ n => exact congrArg Nat.succ (ih h)

theorem vregEq_false_of_ne {a b : VReg} (hne : a ≠ b) : vregEq a b = false := by
  cases h : vregEq a b with
  | false => rfl
  | true  => exact False.elim (hne (vregEq_true_eq h))

theorem vregIn_true_iff (v : VReg) (l : List VReg) : vregIn v l = true ↔ v ∈ l := by
  induction l with
  | nil =>
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons x xs ih =>
      constructor
      · intro h
        unfold vregIn at h
        cases heq : vregEq v x with
        | true =>
            have hvx : v = x := vregEq_true_eq heq
            subst hvx
            exact List.mem_cons_self
        | false =>
            rw [heq] at h
            exact List.mem_cons_of_mem x (ih.mp h)
      · intro h
        unfold vregIn
        cases h with
        | head =>
            rw [vregEq_refl]
            rfl
        | tail _ htl =>
            cases heq : vregEq v x with
            | true  => rfl
            | false => exact ih.mpr htl

theorem vregIn_false_iff (v : VReg) (l : List VReg) : vregIn v l = false ↔ v ∉ l := by
  constructor
  · intro hf hm
    have ht := (vregIn_true_iff v l).mpr hm
    rw [hf] at ht
    cases ht
  · intro hnot
    cases h : vregIn v l with
    | false => rfl
    | true  => exact False.elim (hnot ((vregIn_true_iff v l).mp h))

theorem RegFile.write_eq (rf : RegFile) (r : VReg) (v : Val) :
    (rf.write r v) r = v := by
  unfold RegFile.write
  rw [vregEq_refl]

theorem RegFile.write_ne (rf : RegFile) {r x : VReg} (v : Val) (hne : x ≠ r) :
    (rf.write r v) x = rf x := by
  unfold RegFile.write
  rw [vregEq_false_of_ne hne]

theorem WipeMap.mark_eq (wm : WipeMap) (r : VReg) (st : WipeSt) :
    (wm.mark r st) r = st := by
  unfold WipeMap.mark
  rw [vregEq_refl]

theorem WipeMap.mark_ne (wm : WipeMap) {r x : VReg} (st : WipeSt) (hne : x ≠ r) :
    (wm.mark r st) x = wm x := by
  unfold WipeMap.mark
  rw [vregEq_false_of_ne hne]

/-- Executing a sequence of pure `IR_WIPE` instructions always reaches
    an explicit closed-form final state. -/
def applyWipes (ws : List VReg) (st : ExecState) : ExecState :=
  match ws with
  | []      => st
  | w :: tl =>
      applyWipes tl {
        regs  := st.regs.write w 0
        wiped := st.wiped.mark w .wiped
      }

theorem evalOps_map_wipe_append (ws : List VReg) (tail : List IrOp) (st : ExecState) :
    evalOps (ws.map IrOp.wipe ++ tail) st = evalOps tail (applyWipes ws st) := by
  induction ws generalizing st with
  | nil => rfl
  | cons w tl ih =>
      exact ih { regs := st.regs.write w 0, wiped := st.wiped.mark w .wiped }

theorem applyWipes_regs_indep (ws : List VReg) (rf : RegFile) (wm1 wm2 : WipeMap) :
    (applyWipes ws { regs := rf, wiped := wm1 }).regs =
      (applyWipes ws { regs := rf, wiped := wm2 }).regs := by
  induction ws generalizing rf wm1 wm2 with
  | nil => rfl
  | cons u us ih =>
      exact ih (rf.write u 0) (wm1.mark u .wiped) (wm2.mark u .wiped)

theorem evalOpsRaw_map_wipe_append (ws : List VReg) (tail : List IrOp) (rf : RegFile) :
    evalOpsRaw (ws.map IrOp.wipe ++ tail) rf =
      evalOpsRaw tail (applyWipes ws { regs := rf, wiped := fun _ => .live }).regs := by
  induction ws generalizing rf with
  | nil => rfl
  | cons w tl ih =>
      change evalOpsRaw (tl.map IrOp.wipe ++ tail) (rf.write w 0) = _
      rw [ih (rf.write w 0)]
      exact congrArg (evalOpsRaw tail)
        (applyWipes_regs_indep tl (rf.write w 0) (fun _ => .live)
          (WipeMap.mark (fun _ => .live) w .wiped))

theorem applyWipes_preserves_not_mem (ws : List VReg) (st : ExecState) {r : VReg}
    (hnot : r ∉ ws) :
    (applyWipes ws st).regs r = st.regs r ∧ (applyWipes ws st).wiped r = st.wiped r := by
  induction ws generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons w tl ih =>
      have hne : r ≠ w := fun heq => hnot (heq ▸ List.mem_cons_self)
      have hnotTl : r ∉ tl := fun hmem => hnot (List.mem_cons_of_mem w hmem)
      have ⟨hreg, hwip⟩ :=
        ih { regs := st.regs.write w 0, wiped := st.wiped.mark w .wiped } hnotTl
      exact ⟨Eq.trans hreg (RegFile.write_ne st.regs 0 hne),
             Eq.trans hwip (WipeMap.mark_ne st.wiped .wiped hne)⟩

theorem applyWipes_zeroizes_mem (ws : List VReg) (st : ExecState) {w : VReg}
    (hmem : w ∈ ws) :
    (applyWipes ws st).regs w = 0 ∧ (applyWipes ws st).wiped w = .wiped := by
  induction ws generalizing st with
  | nil => cases hmem
  | cons u tl ih =>
      cases hmem with
      | head =>
          cases hin : vregIn w tl with
          | true =>
              exact ih { regs := st.regs.write w 0, wiped := st.wiped.mark w .wiped }
                ((vregIn_true_iff w tl).mp hin)
          | false =>
              have hnotTl : w ∉ tl := (vregIn_false_iff w tl).mp hin
              have ⟨hreg, hwip⟩ := applyWipes_preserves_not_mem tl
                { regs := st.regs.write w 0, wiped := st.wiped.mark w .wiped } hnotTl
              exact ⟨Eq.trans hreg (RegFile.write_eq st.regs w 0),
                     Eq.trans hwip (WipeMap.mark_eq st.wiped w .wiped)⟩
      | tail _ htl =>
          exact ih { regs := st.regs.write u 0, wiped := st.wiped.mark u .wiped } htl

/-! ## 6. `@cryptosafe` Return-VReg Preservation & Secret Zeroization Theorems -/

/-- Helper: `filterNotIn excl ws` never contains any `r ∈ excl`. -/
theorem not_mem_filterNotIn {excl ws : List VReg} {r : VReg} (hr : r ∈ excl) :
    r ∉ filterNotIn excl ws := by
  induction ws with
  | nil => intro hm; cases hm
  | cons w tl ih =>
      intro hm
      unfold filterNotIn at hm
      cases h : vregIn w excl with
      | true =>
          rw [h] at hm
          exact ih hm
      | false =>
          rw [h] at hm
          cases hm with
          | head =>
              have ht := (vregIn_true_iff r excl).mpr hr
              rw [h] at ht
              cases ht
          | tail _ htl => exact ih htl

/-- Helper: any `w ∈ ws` with `w ∉ excl` survives `filterNotIn excl ws`. -/
theorem mem_filterNotIn {excl ws : List VReg} {w : VReg}
    (hw : w ∈ ws) (hnot : w ∉ excl) :
    w ∈ filterNotIn excl ws := by
  induction ws with
  | nil => cases hw
  | cons u tl ih =>
      unfold filterNotIn
      cases hw with
      | head =>
          have hf : vregIn w excl = false := (vregIn_false_iff w excl).mpr hnot
          rw [hf]
          exact List.mem_cons_self
      | tail _ htl =>
          cases h : vregIn u excl with
          | true  => exact ih htl
          | false => exact List.mem_cons_of_mem u (ih htl)

/-- Theorem 1 (S65 `IR_RET` Return-VReg Preservation & Zeroization):
    Executing `emitRetCheckedS65 cs retVReg ws` from a state where `retVReg` is live
    ALWAYS halts with the exact original value `st.regs retVReg` (never trapping on
    use-after-wipe), AND when `cs = true`, zeroes every non-returned secret `w ∈ ws`. -/
theorem s65_ret_epilogue_sound (cs : Bool) (retVReg : VReg) (ws : List VReg) (st : ExecState)
    (hlive : st.wiped retVReg = .live) :
    ∃ stFinal,
      evalOps (emitRetCheckedS65 cs retVReg ws) st = .halted (.single (st.regs retVReg)) stFinal ∧
      evalOpsRaw (emitRetCheckedS65 cs retVReg ws) st.regs =
        some (.single (st.regs retVReg), stFinal.regs) ∧
      (cs = true → ∀ w ∈ ws, w ≠ retVReg →
        stFinal.regs w = 0 ∧ stFinal.wiped w = .wiped) := by
  cases cs with
  | false =>
      refine ⟨st, ?_, rfl, fun h => by cases h⟩
      have hf : firstWipedUse st.wiped [retVReg] = none := by
        unfold firstWipedUse; rw [hlive]; rfl
      change evalOps [IrOp.ret retVReg] st = _
      unfold evalOps IrOp.readUses; rw [hf]
  | true =>
      let kept := filterNotIn [retVReg] ws
      let stFinal := applyWipes kept st
      have hnot : retVReg ∉ kept := not_mem_filterNotIn List.mem_cons_self
      have ⟨hreg, hwip⟩ := applyWipes_preserves_not_mem kept st hnot
      have hrawEq : (applyWipes kept { regs := st.regs, wiped := fun _ => .live }).regs =
          stFinal.regs :=
        applyWipes_regs_indep kept st.regs (fun _ => .live) st.wiped
      refine ⟨stFinal, ?_, ?_, ?_⟩
      · change evalOps (kept.map IrOp.wipe ++ [.ret retVReg]) st = _
        rw [evalOps_map_wipe_append kept [.ret retVReg] st]
        have hf : firstWipedUse stFinal.wiped [retVReg] = none := by
          unfold firstWipedUse; rw [hwip, hlive]; rfl
        unfold evalOps IrOp.readUses; rw [hf]; dsimp only; rw [hreg]
      · change evalOpsRaw (kept.map IrOp.wipe ++ [IrOp.ret retVReg]) st.regs = _
        rw [evalOpsRaw_map_wipe_append kept [IrOp.ret retVReg] st.regs, hrawEq]
        change some (RetVal.single (stFinal.regs retVReg), stFinal.regs) = _
        rw [hreg]
      · intro _ w hw hne
        have hnotExcl : w ∉ [retVReg] := by
          intro hm
          cases hm with
          | head => exact hne rfl
          | tail _ ht => cases ht
        exact applyWipes_zeroizes_mem kept st (mem_filterNotIn hw hnotExcl)

/-- Theorem 2 (S65 `IR_RET_WORD` Return-VReg Pair Preservation & Zeroization):
    Executing `emitRetWordCheckedS65 cs lo hi ws` from a state where `lo` and `hi`
    are live ALWAYS halts with the exact pair `(st.regs lo, st.regs hi)`, AND when
    `cs = true`, zeroes every secret `w ∈ ws` distinct from both `lo` and `hi`. -/
theorem s65_ret_word_epilogue_sound (cs : Bool) (lo hi : VReg) (ws : List VReg) (st : ExecState)
    (hlo : st.wiped lo = .live) (hhi : st.wiped hi = .live) :
    ∃ stFinal,
      evalOps (emitRetWordCheckedS65 cs lo hi ws) st =
        .halted (.word (st.regs lo) (st.regs hi)) stFinal ∧
      evalOpsRaw (emitRetWordCheckedS65 cs lo hi ws) st.regs =
        some (.word (st.regs lo) (st.regs hi), stFinal.regs) ∧
      (cs = true → ∀ w ∈ ws, w ≠ lo → w ≠ hi →
        stFinal.regs w = 0 ∧ stFinal.wiped w = .wiped) := by
  cases cs with
  | false =>
      refine ⟨st, ?_, rfl, fun h => by cases h⟩
      change (match firstWipedUse st.wiped [lo, hi] with
              | some bad => ExecOutcome.useAfterWipe bad
              | none     => ExecOutcome.halted (.word (st.regs lo) (st.regs hi)) st) = _
      have hf : firstWipedUse st.wiped [lo, hi] = none := by
        unfold firstWipedUse
        rw [hlo]
        unfold firstWipedUse
        rw [hhi]
        rfl
      rw [hf]
  | true =>
      let kept := filterNotIn [lo, hi] ws
      let stFinal := applyWipes kept st
      have hnotLo : lo ∉ kept := not_mem_filterNotIn List.mem_cons_self
      have hnotHi : hi ∉ kept :=
        not_mem_filterNotIn (List.mem_cons_of_mem lo List.mem_cons_self)
      have ⟨hregLo, hwipLo⟩ := applyWipes_preserves_not_mem kept st hnotLo
      have ⟨hregHi, hwipHi⟩ := applyWipes_preserves_not_mem kept st hnotHi
      have hrawEq : (applyWipes kept { regs := st.regs, wiped := fun _ => .live }).regs =
          stFinal.regs :=
        applyWipes_regs_indep kept st.regs (fun _ => .live) st.wiped
      refine ⟨stFinal, ?_, ?_, ?_⟩
      · change evalOps (kept.map IrOp.wipe ++ [.retWord lo hi]) st = _
        rw [evalOps_map_wipe_append kept [.retWord lo hi] st]
        change (match firstWipedUse stFinal.wiped [lo, hi] with
                | some bad => ExecOutcome.useAfterWipe bad
                | none     => ExecOutcome.halted (.word (stFinal.regs lo) (stFinal.regs hi)) stFinal) = _
        have hf : firstWipedUse stFinal.wiped [lo, hi] = none := by
          unfold firstWipedUse
          rw [hwipLo, hlo]
          unfold firstWipedUse
          rw [hwipHi, hhi]
          rfl
        rw [hf, hregLo, hregHi]
      · change evalOpsRaw (kept.map IrOp.wipe ++ [IrOp.retWord lo hi]) st.regs = _
        rw [evalOpsRaw_map_wipe_append kept [IrOp.retWord lo hi] st.regs, hrawEq]
        change some (RetVal.word (stFinal.regs lo) (stFinal.regs hi), stFinal.regs) = _
        rw [hregLo, hregHi]
      · intro _ w hw hneLo hneHi
        have hnotExcl : w ∉ [lo, hi] := by
          intro hm
          cases hm with
          | head => exact hneLo rfl
          | tail _ ht =>
              cases ht with
              | head => exact hneHi rfl
              | tail _ ht2 => cases ht2
        exact applyWipes_zeroizes_mem kept st (mem_filterNotIn hw hnotExcl)

/-- Theorem 3 (Copy-Before-Wipe Epilogue Soundness):
    Copying `retVReg` into a fresh live `freshDst ∉ ws` before wiping ALL `ws`
    preserves `st.regs retVReg` AND zeroizes EVERY `w ∈ ws` (including `retVReg`
    itself if `retVReg ∈ ws`). -/
theorem s65_copy_before_wipe_sound (freshDst retVReg : VReg) (ws : List VReg) (st : ExecState)
    (hliveRet : st.wiped retVReg = .live) (hliveFresh : st.wiped freshDst = .live)
    (hfresh : freshDst ∉ ws) :
    ∃ stFinal,
      evalOps (emitRetCopyWipeS65 true freshDst retVReg ws) st =
        .halted (.single (st.regs retVReg)) stFinal ∧
      ∀ w ∈ ws, stFinal.regs w = 0 ∧ stFinal.wiped w = .wiped := by
  let st1 : ExecState := { regs := st.regs.write freshDst (st.regs retVReg), wiped := st.wiped }
  let stFinal := applyWipes ws st1
  have ⟨hregF, hwipF⟩ := applyWipes_preserves_not_mem ws st1 hfresh
  refine ⟨stFinal, ?_, ?_⟩
  · change evalOps (IrOp.mov freshDst retVReg :: (ws.map IrOp.wipe ++ [IrOp.ret freshDst])) st = _
    have hf1 : firstWipedUse st.wiped [retVReg] = none := by
      unfold firstWipedUse; rw [hliveRet]; rfl
    have hstep :
        evalOps (IrOp.mov freshDst retVReg :: (ws.map IrOp.wipe ++ [IrOp.ret freshDst])) st =
          evalOps (ws.map IrOp.wipe ++ [IrOp.ret freshDst]) st1 := by
      dsimp only [evalOps, IrOp.readUses]; rw [hf1]; rfl
    rw [hstep, evalOps_map_wipe_append ws [IrOp.ret freshDst] st1]
    have hregEq : stFinal.regs freshDst = st.regs retVReg :=
      Eq.trans hregF (RegFile.write_eq st.regs freshDst (st.regs retVReg))
    have hwipEq : stFinal.wiped freshDst = .live := Eq.trans hwipF hliveFresh
    have hf2 : firstWipedUse stFinal.wiped [freshDst] = none := by
      unfold firstWipedUse; rw [hwipEq]; rfl
    unfold evalOps IrOp.readUses; rw [hf2]; dsimp only; rw [hregEq]
  · intro w hw
    exact applyWipes_zeroizes_mem ws st1 hw

/-! ## 7. `ir_validate` Use-After-Wipe Soundness, Completeness, & Epilogue Acceptance -/

/-- State agreement: every dynamically wiped vreg is tracked in `wipedList`. -/
def WipeSound (st : ExecState) (wipedList : List VReg) : Prop :=
  ∀ v : VReg, st.wiped v = .wiped → v ∈ wipedList

/-- Exact state agreement for straight-line completeness. -/
def WipeExact (st : ExecState) (wipedList : List VReg) : Prop :=
  ∀ v : VReg, st.wiped v = .wiped ↔ v ∈ wipedList

theorem firstWipedUse_none_of_findWipedInList_none {wm : WipeMap} {wipedList : List VReg}
    {uses : List VReg}
    (hsound : ∀ v, wm v = .wiped → v ∈ wipedList)
    (hfind : findWipedInList wipedList uses = none) :
    firstWipedUse wm uses = none := by
  induction uses with
  | nil => rfl
  | cons u us ih =>
      unfold findWipedInList at hfind
      cases hcont : vregIn u wipedList with
      | true =>
          rw [hcont] at hfind
          cases hfind
      | false =>
          rw [hcont] at hfind
          unfold firstWipedUse
          cases hwm : wm u with
          | live => exact ih hfind
          | wiped =>
              have hmem : u ∈ wipedList := hsound u hwm
              have htrue : vregIn u wipedList = true := (vregIn_true_iff u wipedList).mpr hmem
              rw [htrue] at hcont
              cases hcont

theorem findWipedInList_some_of_firstWipedUse_some {wm : WipeMap} {wipedList : List VReg}
    {uses : List VReg} {bad : VReg}
    (hexact : ∀ v, wm v = .wiped ↔ v ∈ wipedList)
    (hfirst : firstWipedUse wm uses = some bad) :
    findWipedInList wipedList uses = some bad := by
  induction uses with
  | nil => cases hfirst
  | cons u us ih =>
      unfold firstWipedUse at hfirst
      cases hwm : wm u with
      | wiped =>
          rw [hwm] at hfirst
          cases hfirst
          have htrue : vregIn bad wipedList = true :=
            (vregIn_true_iff bad wipedList).mpr ((hexact bad).mp hwm)
          unfold findWipedInList
          rw [htrue]
      | live =>
          rw [hwm] at hfirst
          have hnot : u ∉ wipedList := by
            intro hm
            have hw := (hexact u).mpr hm
            rw [hwm] at hw
            cases hw
          have hfalse : vregIn u wipedList = false := (vregIn_false_iff u wipedList).mpr hnot
          unfold findWipedInList
          rw [hfalse]
          exact ih hfirst

/-- Theorem 4 (`ir_validate` Use-After-Wipe Soundness & Raw Hardware Equivalence):
    If `validateOpsLoop ops wipedIn idx` returns `.ok`, then from any state `st`
    satisfying `WipeSound st wipedIn`:
    (a) `evalOps ops st` NEVER returns `.useAfterWipe _`;
    (b) whenever `evalOps ops st = .halted rv st'`, raw hardware execution
        `evalOpsRaw ops st.regs` returns the exact same `some (rv, st'.regs)`. -/
theorem validateOpsLoop_sound (ops : List IrOp) (wipedIn : List VReg) (idx : Nat)
    (st : ExecState) (hsound : WipeSound st wipedIn)
    (hok : (validateOpsLoop ops wipedIn idx).1 = .ok) :
    (∀ bad, evalOps ops st ≠ .useAfterWipe bad) ∧
    (∀ rv st', evalOps ops st = .halted rv st' →
      evalOpsRaw ops st.regs = some (rv, st'.regs)) := by
  induction ops generalizing wipedIn idx st with
  | nil =>
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons op rest ih =>
      unfold validateOpsLoop at hok
      cases hfind : findWipedInList wipedIn op.readUses with
      | some bad =>
          rw [hfind] at hok
          cases hok
      | none =>
          rw [hfind] at hok
          have hfirst : firstWipedUse st.wiped op.readUses = none :=
            firstWipedUse_none_of_findWipedInList_none hsound hfind
          cases op with
          | ret v =>
              refine ⟨?_, ?_⟩
              · intro bad h
                unfold evalOps at h
                rw [hfirst] at h
                cases h
              · intro rv st' h
                unfold evalOps at h
                rw [hfirst] at h
                cases h
                rfl
          | retWord lo hi =>
              refine ⟨?_, ?_⟩
              · intro bad h
                unfold evalOps at h
                rw [hfirst] at h
                cases h
              · intro rv st' h
                unfold evalOps at h
                rw [hfirst] at h
                cases h
                rfl
          | wipe t =>
              let st' : ExecState := {
                regs  := evalPureOp (.wipe t) st.regs
                wiped := stepWipeMap (.wipe t) st.wiped
              }
              have hsound' : WipeSound st' (t :: wipedIn) := by
                intro v hv
                change (match vregEq v t with | true => WipeSt.wiped | false => st.wiped v) =
                  .wiped at hv
                cases heq : vregEq v t with
                | true =>
                    have hvt : v = t := vregEq_true_eq heq
                    subst hvt
                    exact List.mem_cons_self
                | false =>
                    rw [heq] at hv
                    exact List.mem_cons_of_mem t (hsound v hv)
              have ⟨hnoTrap, hraw⟩ := ih (t :: wipedIn) (idx + 1) st' hsound' hok
              refine ⟨?_, ?_⟩
              · intro bad h
                unfold evalOps at h
                rw [hfirst] at h
                exact hnoTrap bad h
              · intro rv stEnd h
                unfold evalOps at h
                rw [hfirst] at h
                exact hraw rv stEnd h
          | param dst sec =>
              let st' : ExecState := { regs := evalPureOp (.param dst sec) st.regs, wiped := st.wiped }
              have ⟨hnoTrap, hraw⟩ := ih wipedIn (idx + 1) st' hsound hok
              refine ⟨fun bad h => ?_, fun rv stEnd h => ?_⟩
              · unfold evalOps at h; rw [hfirst] at h; exact hnoTrap bad h
              · unfold evalOps at h; rw [hfirst] at h; exact hraw rv stEnd h
          | constI64 dst imm =>
              let st' : ExecState := { regs := evalPureOp (.constI64 dst imm) st.regs, wiped := st.wiped }
              have ⟨hnoTrap, hraw⟩ := ih wipedIn (idx + 1) st' hsound hok
              refine ⟨fun bad h => ?_, fun rv stEnd h => ?_⟩
              · unfold evalOps at h; rw [hfirst] at h; exact hnoTrap bad h
              · unfold evalOps at h; rw [hfirst] at h; exact hraw rv stEnd h
          | mov dst src =>
              let st' : ExecState := { regs := evalPureOp (.mov dst src) st.regs, wiped := st.wiped }
              have ⟨hnoTrap, hraw⟩ := ih wipedIn (idx + 1) st' hsound hok
              refine ⟨fun bad h => ?_, fun rv stEnd h => ?_⟩
              · unfold evalOps at h; rw [hfirst] at h; exact hnoTrap bad h
              · unfold evalOps at h; rw [hfirst] at h; exact hraw rv stEnd h
          | add dst a0 a1 =>
              let st' : ExecState := { regs := evalPureOp (.add dst a0 a1) st.regs, wiped := st.wiped }
              have ⟨hnoTrap, hraw⟩ := ih wipedIn (idx + 1) st' hsound hok
              refine ⟨fun bad h => ?_, fun rv stEnd h => ?_⟩
              · unfold evalOps at h; rw [hfirst] at h; exact hnoTrap bad h
              · unfold evalOps at h; rw [hfirst] at h; exact hraw rv stEnd h
          | sub dst a0 a1 =>
              let st' : ExecState := { regs := evalPureOp (.sub dst a0 a1) st.regs, wiped := st.wiped }
              have ⟨hnoTrap, hraw⟩ := ih wipedIn (idx + 1) st' hsound hok
              refine ⟨fun bad h => ?_, fun rv stEnd h => ?_⟩
              · unfold evalOps at h; rw [hfirst] at h; exact hnoTrap bad h
              · unfold evalOps at h; rw [hfirst] at h; exact hraw rv stEnd h
          | select dst c a0 a1 =>
              let st' : ExecState := { regs := evalPureOp (.select dst c a0 a1) st.regs, wiped := st.wiped }
              have ⟨hnoTrap, hraw⟩ := ih wipedIn (idx + 1) st' hsound hok
              refine ⟨fun bad h => ?_, fun rv stEnd h => ?_⟩
              · unfold evalOps at h; rw [hfirst] at h; exact hnoTrap bad h
              · unfold evalOps at h; rw [hfirst] at h; exact hraw rv stEnd h
          | call dst args =>
              let st' : ExecState := { regs := evalPureOp (.call dst args) st.regs, wiped := st.wiped }
              have ⟨hnoTrap, hraw⟩ := ih wipedIn (idx + 1) st' hsound hok
              refine ⟨fun bad h => ?_, fun rv stEnd h => ?_⟩
              · unfold evalOps at h; rw [hfirst] at h; exact hnoTrap bad h
              · unfold evalOps at h; rw [hfirst] at h; exact hraw rv stEnd h

/-- Corollary: `irValidateUseAfterWipe ops = .ok` guarantees zero use-after-wipe
    from any initially all-live register file. -/
theorem irValidateUseAfterWipe_sound (ops : List IrOp) (rf : RegFile)
    (hok : irValidateUseAfterWipe ops = .ok) :
    let st0 : ExecState := { regs := rf, wiped := fun _ => .live }
    (∀ bad, evalOps ops st0 ≠ .useAfterWipe bad) ∧
    (∀ rv st', evalOps ops st0 = .halted rv st' →
      evalOpsRaw ops rf = some (rv, st'.regs)) :=
  validateOpsLoop_sound ops [] 0 { regs := rf, wiped := fun _ => .live }
    (fun _ h => by cases h) hok

/-- Theorem 5 (`ir_validate` Straight-Line Completeness):
    If straight-line execution from an exact wipe state traps on `.useAfterWipe bad`,
    then `validateOpsLoop` is guaranteed to reject with `.useAfterWipe _ bad`. -/
theorem validateOpsLoop_complete (ops : List IrOp) (wipedIn : List VReg) (idx : Nat)
    (st : ExecState) (bad : VReg) (hexact : WipeExact st wipedIn)
    (htrap : evalOps ops st = .useAfterWipe bad) :
    ∃ errIdx, (validateOpsLoop ops wipedIn idx).1 = .useAfterWipe errIdx bad := by
  induction ops generalizing wipedIn idx st with
  | nil => cases htrap
  | cons op rest ih =>
      unfold evalOps at htrap
      cases hfirst : firstWipedUse st.wiped op.readUses with
      | some b =>
          rw [hfirst] at htrap
          cases htrap
          have hfind := findWipedInList_some_of_firstWipedUse_some hexact hfirst
          refine ⟨idx, ?_⟩
          unfold validateOpsLoop
          rw [hfind]
      | none =>
          rw [hfirst] at htrap
          have hfind : findWipedInList wipedIn op.readUses = none := by
            cases hf : findWipedInList wipedIn op.readUses with
            | none => rfl
            | some u =>
                have hex : ∀ l, findWipedInList wipedIn l = some u →
                    ∃ v, firstWipedUse st.wiped l = some v := by
                  intro l
                  induction l with
                  | nil => intro h; cases h
                  | cons x xs ihx =>
                      intro h
                      unfold findWipedInList at h
                      cases hc : vregIn x wipedIn with
                      | true =>
                          have hmem := (vregIn_true_iff x wipedIn).mp hc
                          have hw := (hexact x).mpr hmem
                          refine ⟨x, ?_⟩
                          unfold firstWipedUse
                          rw [hw]
                      | false =>
                          rw [hc] at h
                          cases hwx : st.wiped x with
                          | wiped =>
                              refine ⟨x, ?_⟩
                              unfold firstWipedUse
                              rw [hwx]
                          | live =>
                              rcases ihx h with ⟨v, hv⟩
                              refine ⟨v, ?_⟩
                              unfold firstWipedUse
                              rw [hwx]
                              exact hv
                rcases hex op.readUses hf with ⟨v, hv⟩
                rw [hv] at hfirst
                cases hfirst
          cases op with
          | ret _ => cases htrap
          | retWord _ _ => cases htrap
          | wipe t =>
              let st' : ExecState := {
                regs  := evalPureOp (.wipe t) st.regs
                wiped := stepWipeMap (.wipe t) st.wiped
              }
              have hexact' : WipeExact st' (t :: wipedIn) := by
                intro v
                change (match vregEq v t with | true => WipeSt.wiped | false => st.wiped v) =
                  .wiped ↔ v ∈ t :: wipedIn
                cases heq : vregEq v t with
                | true =>
                    have hvt : v = t := vregEq_true_eq heq
                    subst hvt
                    exact ⟨(fun _ => List.mem_cons_self), (fun _ => rfl)⟩
                | false =>
                    have hne : v ≠ t := fun h => by
                      subst h
                      have hr := vregEq_refl v
                      rw [hr] at heq
                      cases heq
                    constructor
                    · intro hw; exact List.mem_cons_of_mem t ((hexact v).mp hw)
                    · intro hm
                      cases hm with
                      | head => exact False.elim (hne rfl)
                      | tail _ htl => exact (hexact v).mpr htl
              have ⟨errIdx, herr⟩ := ih (t :: wipedIn) (idx + 1) st' hexact' htrap
              refine ⟨errIdx, ?_⟩
              unfold validateOpsLoop
              rw [hfind]
              exact herr
          | param dst sec =>
              let st' : ExecState := { regs := evalPureOp (.param dst sec) st.regs, wiped := st.wiped }
              have ⟨errIdx, herr⟩ := ih wipedIn (idx + 1) st' hexact htrap
              refine ⟨errIdx, ?_⟩; unfold validateOpsLoop; rw [hfind]; exact herr
          | constI64 dst imm =>
              let st' : ExecState := { regs := evalPureOp (.constI64 dst imm) st.regs, wiped := st.wiped }
              have ⟨errIdx, herr⟩ := ih wipedIn (idx + 1) st' hexact htrap
              refine ⟨errIdx, ?_⟩; unfold validateOpsLoop; rw [hfind]; exact herr
          | mov dst src =>
              let st' : ExecState := { regs := evalPureOp (.mov dst src) st.regs, wiped := st.wiped }
              have ⟨errIdx, herr⟩ := ih wipedIn (idx + 1) st' hexact htrap
              refine ⟨errIdx, ?_⟩; unfold validateOpsLoop; rw [hfind]; exact herr
          | add dst a0 a1 =>
              let st' : ExecState := { regs := evalPureOp (.add dst a0 a1) st.regs, wiped := st.wiped }
              have ⟨errIdx, herr⟩ := ih wipedIn (idx + 1) st' hexact htrap
              refine ⟨errIdx, ?_⟩; unfold validateOpsLoop; rw [hfind]; exact herr
          | sub dst a0 a1 =>
              let st' : ExecState := { regs := evalPureOp (.sub dst a0 a1) st.regs, wiped := st.wiped }
              have ⟨errIdx, herr⟩ := ih wipedIn (idx + 1) st' hexact htrap
              refine ⟨errIdx, ?_⟩; unfold validateOpsLoop; rw [hfind]; exact herr
          | select dst c a0 a1 =>
              let st' : ExecState := { regs := evalPureOp (.select dst c a0 a1) st.regs, wiped := st.wiped }
              have ⟨errIdx, herr⟩ := ih wipedIn (idx + 1) st' hexact htrap
              refine ⟨errIdx, ?_⟩; unfold validateOpsLoop; rw [hfind]; exact herr
          | call dst args =>
              let st' : ExecState := { regs := evalPureOp (.call dst args) st.regs, wiped := st.wiped }
              have ⟨errIdx, herr⟩ := ih wipedIn (idx + 1) st' hexact htrap
              refine ⟨errIdx, ?_⟩; unfold validateOpsLoop; rw [hfind]; exact herr

/-! ## 8. Epilogue Validation: S65 Accepted vs. Pre-S65 Buggy Rejected -/

theorem validateOpsLoop_map_wipe_append (ws : List VReg) (tail : List IrOp)
    (wipedIn : List VReg) (idx : Nat) :
    validateOpsLoop (ws.map IrOp.wipe ++ tail) wipedIn idx =
      validateOpsLoop tail (ws.reverse ++ wipedIn) (idx + ws.length) := by
  induction ws generalizing wipedIn idx with
  | nil => rfl
  | cons w tl ih =>
      change validateOpsLoop (tl.map IrOp.wipe ++ tail) (w :: wipedIn) (idx + 1) = _
      rw [ih (w :: wipedIn) (idx + 1)]
      have hrev : tl.reverse ++ w :: wipedIn = (w :: tl).reverse ++ wipedIn := by
        rw [List.reverse_cons, List.append_assoc]
        rfl
      have hidx : idx + 1 + tl.length = idx + (w :: tl).length := by
        rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 tl.length]
      rw [hrev, hidx]

/-- Theorem 6 (S65 `IR_RET` Epilogue Passes `ir_validate`):
    When `retVReg` is not already wiped, `emitRetCheckedS65 cs retVReg ws` always
    passes `validateOpsLoop`. -/
theorem s65_ret_epilogue_validates (cs : Bool) (retVReg : VReg) (ws wipedIn : List VReg)
    (idx : Nat) (hnotWiped : retVReg ∉ wipedIn) :
    (validateOpsLoop (emitRetCheckedS65 cs retVReg ws) wipedIn idx).1 = .ok := by
  cases cs with
  | false =>
      have hf : vregIn retVReg wipedIn = false := (vregIn_false_iff retVReg wipedIn).mpr hnotWiped
      change (match (match vregIn retVReg wipedIn with | true => some retVReg | false => none) with
              | some bad => (ValidateErr.useAfterWipe idx bad, wipedIn)
              | none     => (ValidateErr.ok, wipedIn)).1 = .ok
      rw [hf]
  | true =>
      let kept := filterNotIn [retVReg] ws
      have hnotKept : retVReg ∉ kept := not_mem_filterNotIn List.mem_cons_self
      have hnotAll : retVReg ∉ kept.reverse ++ wipedIn := by
        intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact hnotKept (List.mem_reverse.mp h1)
        | inr h2 => exact hnotWiped h2
      have hf : vregIn retVReg (kept.reverse ++ wipedIn) = false :=
        (vregIn_false_iff retVReg (kept.reverse ++ wipedIn)).mpr hnotAll
      change (validateOpsLoop (kept.map IrOp.wipe ++ [.ret retVReg]) wipedIn idx).1 = .ok
      rw [validateOpsLoop_map_wipe_append kept [.ret retVReg] wipedIn idx]
      change (match (match vregIn retVReg (kept.reverse ++ wipedIn) with
                     | true => some retVReg | false => none) with
              | some bad => (ValidateErr.useAfterWipe (idx + kept.length) bad, kept.reverse ++ wipedIn)
              | none     => (ValidateErr.ok, kept.reverse ++ wipedIn)).1 = .ok
      rw [hf]

/-- Theorem 7 (S65 `IR_RET_WORD` Epilogue Passes `ir_validate`):
    When `lo` and `hi` are not already wiped, `emitRetWordCheckedS65 cs lo hi ws`
    always passes `validateOpsLoop`. -/
theorem s65_ret_word_epilogue_validates (cs : Bool) (lo hi : VReg) (ws wipedIn : List VReg)
    (idx : Nat) (hnotLo : lo ∉ wipedIn) (hnotHi : hi ∉ wipedIn) :
    (validateOpsLoop (emitRetWordCheckedS65 cs lo hi ws) wipedIn idx).1 = .ok := by
  cases cs with
  | false =>
      have hloF : vregIn lo wipedIn = false := (vregIn_false_iff lo wipedIn).mpr hnotLo
      have hhiF : vregIn hi wipedIn = false := (vregIn_false_iff hi wipedIn).mpr hnotHi
      have hf : findWipedInList wipedIn [lo, hi] = none := by
        unfold findWipedInList; rw [hloF]; unfold findWipedInList; rw [hhiF]; rfl
      change (match findWipedInList wipedIn [lo, hi] with
              | some bad => (ValidateErr.useAfterWipe idx bad, wipedIn)
              | none     => (ValidateErr.ok, wipedIn)).1 = .ok
      rw [hf]
  | true =>
      let kept := filterNotIn [lo, hi] ws
      have hnotLoK : lo ∉ kept := not_mem_filterNotIn List.mem_cons_self
      have hnotHiK : hi ∉ kept :=
        not_mem_filterNotIn (List.mem_cons_of_mem lo List.mem_cons_self)
      have hnotLoAll : lo ∉ kept.reverse ++ wipedIn := by
        intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact hnotLoK (List.mem_reverse.mp h1)
        | inr h2 => exact hnotLo h2
      have hnotHiAll : hi ∉ kept.reverse ++ wipedIn := by
        intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact hnotHiK (List.mem_reverse.mp h1)
        | inr h2 => exact hnotHi h2
      have hloF : vregIn lo (kept.reverse ++ wipedIn) = false :=
        (vregIn_false_iff lo _).mpr hnotLoAll
      have hhiF : vregIn hi (kept.reverse ++ wipedIn) = false :=
        (vregIn_false_iff hi _).mpr hnotHiAll
      have hf : findWipedInList (kept.reverse ++ wipedIn) [lo, hi] = none := by
        unfold findWipedInList; rw [hloF]; unfold findWipedInList; rw [hhiF]; rfl
      change (validateOpsLoop (kept.map IrOp.wipe ++ [.retWord lo hi]) wipedIn idx).1 = .ok
      rw [validateOpsLoop_map_wipe_append kept [.retWord lo hi] wipedIn idx]
      change (match findWipedInList (kept.reverse ++ wipedIn) [lo, hi] with
              | some bad => (ValidateErr.useAfterWipe (idx + kept.length) bad, kept.reverse ++ wipedIn)
              | none     => (ValidateErr.ok, kept.reverse ++ wipedIn)).1 = .ok
      rw [hf]

/-- Theorem 8 (Pre-S65 Buggy `IR_RET` Epilogue Unconditionally Rejected by `ir_validate`):
    Whenever `cryptosafe = true` and `retVReg ∈ ws`, `irValidateUseAfterWipe`
    unconditionally rejects `emitRetCheckedBuggy true retVReg ws`. -/
theorem ir_validate_rejects_buggy_ret_epilogue (retVReg : VReg) (ws : List VReg)
    (hmem : retVReg ∈ ws) :
    irValidateUseAfterWipe (emitRetCheckedBuggy true retVReg ws) =
      .useAfterWipe ws.length retVReg := by
  change (validateOpsLoop (ws.map IrOp.wipe ++ [.ret retVReg]) [] 0).1 = _
  rw [validateOpsLoop_map_wipe_append ws [.ret retVReg] [] 0]
  have hmemRev : retVReg ∈ ws.reverse ++ [] := by
    rw [List.append_nil]
    exact List.mem_reverse.mpr hmem
  have ht : vregIn retVReg (ws.reverse ++ []) = true := (vregIn_true_iff _ _).mpr hmemRev
  have hzero : 0 + ws.length = ws.length := Nat.zero_add ws.length
  rw [hzero]
  change (match (match vregIn retVReg (ws.reverse ++ []) with
                 | true => some retVReg | false => none) with
          | some bad => (ValidateErr.useAfterWipe ws.length bad, ws.reverse ++ [])
          | none     => (ValidateErr.ok, ws.reverse ++ [])).1 = _
  rw [ht]

/-- Theorem 9 (Pre-S65 Buggy `IR_RET_WORD` Epilogue Unconditionally Rejected by `ir_validate`):
    Whenever `cryptosafe = true` and `lo ∈ ws ∨ hi ∈ ws`, `irValidateUseAfterWipe`
    unconditionally rejects `emitRetWordCheckedBuggy true lo hi ws`. -/
theorem ir_validate_rejects_buggy_ret_word_epilogue (lo hi : VReg) (ws : List VReg)
    (hmem : lo ∈ ws ∨ hi ∈ ws) :
    irValidateUseAfterWipe (emitRetWordCheckedBuggy true lo hi ws) ≠ .ok := by
  change (validateOpsLoop (ws.map IrOp.wipe ++ [.retWord lo hi]) [] 0).1 ≠ .ok
  rw [validateOpsLoop_map_wipe_append ws [.retWord lo hi] [] 0]
  rw [List.append_nil, Nat.zero_add]
  change (match findWipedInList ws.reverse [lo, hi] with
          | some bad => (ValidateErr.useAfterWipe ws.length bad, ws.reverse)
          | none     => (ValidateErr.ok, ws.reverse)).1 ≠ .ok
  cases hlo : vregIn lo ws.reverse with
  | true =>
      have hf : findWipedInList ws.reverse [lo, hi] = some lo := by
        unfold findWipedInList; rw [hlo]
      rw [hf]
      intro h; cases h
  | false =>
      have hhiMem : hi ∈ ws := by
        cases hmem with
        | inl hloM =>
            have ht := (vregIn_true_iff lo ws.reverse).mpr (List.mem_reverse.mpr hloM)
            rw [hlo] at ht
            cases ht
        | inr hhiM => exact hhiM
      have hhiT : vregIn hi ws.reverse = true :=
        (vregIn_true_iff hi ws.reverse).mpr (List.mem_reverse.mpr hhiMem)
      have hf : findWipedInList ws.reverse [lo, hi] = some hi := by
        unfold findWipedInList; rw [hlo]; unfold findWipedInList; rw [hhiT]
      rw [hf]
      intro h; cases h

/-! ## 9. Multi-Block Dominator-Tree Use-After-Wipe Soundness -/

theorem validateOpsLoop_append_of_no_ret (ops1 ops2 : List IrOp) (wipedIn : List VReg)
    (idx : Nat) (hnoRet : ∀ op ∈ ops1, op.isRet = false)
    (hok1 : (validateOpsLoop ops1 wipedIn idx).1 = .ok) :
    (validateOpsLoop (ops1 ++ ops2) wipedIn idx).1 =
      (validateOpsLoop ops2 (validateOpsLoop ops1 wipedIn idx).2 (idx + ops1.length)).1 := by
  induction ops1 generalizing wipedIn idx with
  | nil => rfl
  | cons op rest ih =>
      unfold validateOpsLoop at hok1
      change (validateOpsLoop (op :: (rest ++ ops2)) wipedIn idx).1 = _
      cases hfind : findWipedInList wipedIn op.readUses with
      | some bad =>
          rw [hfind] at hok1
          cases hok1
      | none =>
          rw [hfind] at hok1
          have hnr : op.isRet = false := hnoRet op List.mem_cons_self
          have hnrRest : ∀ o ∈ rest, o.isRet = false :=
            fun o ho => hnoRet o (List.mem_cons_of_mem op ho)
          have hidx : idx + 1 + rest.length = idx + (op :: rest).length := by
            rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
          let wipedNext := match op with | .wipe t => t :: wipedIn | _ => wipedIn
          have hstep : ∀ xs, validateOpsLoop (op :: xs) wipedIn idx =
              validateOpsLoop xs wipedNext (idx + 1) := by
            intro xs
            cases op with
            | ret _ => cases hnr
            | retWord _ _ => cases hnr
            | wipe _ => dsimp only [validateOpsLoop]; rw [hfind]
            | param _ _ => dsimp only [validateOpsLoop]; rw [hfind]
            | constI64 _ _ => dsimp only [validateOpsLoop]; rw [hfind]
            | mov _ _ => dsimp only [validateOpsLoop]; rw [hfind]
            | add _ _ _ => dsimp only [validateOpsLoop]; rw [hfind]
            | sub _ _ _ => dsimp only [validateOpsLoop]; rw [hfind]
            | select _ _ _ _ => dsimp only [validateOpsLoop]; rw [hfind]
            | call _ _ => dsimp only [validateOpsLoop]; rw [hfind]
          rw [hstep (rest ++ ops2), hstep rest]
          have hok1' : (validateOpsLoop rest wipedNext (idx + 1)).1 = .ok := by
            cases op with
            | ret _ => cases hnr
            | retWord _ _ => cases hnr
            | wipe _ => exact hok1
            | param _ _ => exact hok1
            | constI64 _ _ => exact hok1
            | mov _ _ => exact hok1
            | add _ _ _ => exact hok1
            | sub _ _ _ => exact hok1
            | select _ _ _ _ => exact hok1
            | call _ _ => exact hok1
          rw [ih wipedNext (idx + 1) hnrRest hok1', hidx]

theorem validateOpsLoop_ok_index_indep (ops : List IrOp) (wipedIn : List VReg) (i1 i2 : Nat) :
    ((validateOpsLoop ops wipedIn i1).1 = .ok ↔ (validateOpsLoop ops wipedIn i2).1 = .ok) ∧
    (validateOpsLoop ops wipedIn i1).2 = (validateOpsLoop ops wipedIn i2).2 := by
  induction ops generalizing wipedIn i1 i2 with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons op rest ih =>
      unfold validateOpsLoop
      cases findWipedInList wipedIn op.readUses with
      | some _ =>
          exact ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, rfl⟩
      | none =>
          cases op with
          | ret _ => exact ⟨Iff.rfl, rfl⟩
          | retWord _ _ => exact ⟨Iff.rfl, rfl⟩
          | wipe t => exact ih (t :: wipedIn) (i1 + 1) (i2 + 1)
          | param _ _ => exact ih wipedIn (i1 + 1) (i2 + 1)
          | constI64 _ _ => exact ih wipedIn (i1 + 1) (i2 + 1)
          | mov _ _ => exact ih wipedIn (i1 + 1) (i2 + 1)
          | add _ _ _ => exact ih wipedIn (i1 + 1) (i2 + 1)
          | sub _ _ _ => exact ih wipedIn (i1 + 1) (i2 + 1)
          | select _ _ _ _ => exact ih wipedIn (i1 + 1) (i2 + 1)
          | call _ _ => exact ih wipedIn (i1 + 1) (i2 + 1)

theorem validateDomChildren_mem_ok {wipedIn : List VReg} {cs : List DomNode} {c : DomNode}
    (hok : validateDomChildren wipedIn cs = .ok) (hmem : c ∈ cs) :
    validateDomNode wipedIn c = .ok := by
  induction cs with
  | nil => cases hmem
  | cons hd tl ih =>
      unfold validateDomChildren at hok
      cases hhd : validateDomNode wipedIn hd with
      | useAfterWipe _ _ =>
          rw [hhd] at hok
          cases hok
      | ok =>
          rw [hhd] at hok
          cases hmem with
          | head => exact hhd
          | tail _ htl => exact ih hok htl

/-- Theorem 10 (Dominator-Tree Use-After-Wipe Soundness):
    If `validateDomNode wipedIn tree = .ok`, then EVERY dominator path `ops`
    in `tree` passes `validateOpsLoop ops wipedIn 0 = .ok`, and therefore never
    traps on `useAfterWipe` during execution. -/
theorem validateDomNode_path_sound {tree : DomNode} {pathOps : List IrOp}
    (hpath : DomPathOps tree pathOps) :
    ∀ wipedIn, validateDomNode wipedIn tree = .ok →
      (validateOpsLoop pathOps wipedIn 0).1 = .ok := by
  induction hpath with
  | here bid ops children =>
      intro wipedIn hok
      unfold validateDomNode at hok
      cases hloop : validateOpsLoop ops wipedIn 0 with
      | mk err wipedOut =>
          rw [hloop] at hok
          cases err with
          | ok => rfl
          | useAfterWipe _ _ => cases hok
  | step bid ops childOps c children hmem hnoRet _ ih =>
      intro wipedIn hok
      unfold validateDomNode at hok
      cases hloop : validateOpsLoop ops wipedIn 0 with
      | mk err wipedOut =>
          rw [hloop] at hok
          cases err with
          | useAfterWipe _ _ => cases hok
          | ok =>
              have hcOk : validateDomNode wipedOut c = .ok :=
                validateDomChildren_mem_ok hok hmem
              have hchildOk : (validateOpsLoop childOps wipedOut 0).1 = .ok :=
                ih wipedOut hcOk
              have hok1 : (validateOpsLoop ops wipedIn 0).1 = .ok :=
                congrArg Prod.fst hloop
              rw [validateOpsLoop_append_of_no_ret ops childOps wipedIn 0 hnoRet hok1]
              have hwOut : (validateOpsLoop ops wipedIn 0).2 = wipedOut :=
                congrArg Prod.snd hloop
              rw [hwOut]
              exact (validateOpsLoop_ok_index_indep childOps wipedOut 0 (0 + ops.length)).1.mp
                hchildOk

/-- Corollary: `irValidateDomTree root = .ok` implies zero use-after-wipe traps
    along EVERY dominator path in the CFG. -/
theorem irValidateDomTree_exec_sound (root : DomNode) (pathOps : List IrOp) (rf : RegFile)
    (hok : irValidateDomTree root = .ok) (hpath : DomPathOps root pathOps) :
    ∀ bad, evalOps pathOps { regs := rf, wiped := fun _ => .live } ≠ .useAfterWipe bad :=
  (irValidateUseAfterWipe_sound pathOps rf
    (validateDomNode_path_sound hpath [] hok)).1

/-! ## 10. Master S65 Soundness Theorem -/

/-- Master CLAUDE_AUDIT S65 Soundness Theorem bundling:
    (1) S65 `IR_RET` return-vreg preservation + non-returned secret zeroization,
    (2) S65 `IR_RET_WORD` return-pair preservation + non-returned secret zeroization,
    (3) S65 epilogue acceptance by `ir_validate`,
    (4) Unconditional `ir_validate` rejection of pre-S65 buggy `IR_RET` & `IR_RET_WORD`,
    (5) Intra-block & dominator-tree `ir_validate` use-after-wipe soundness. -/
theorem s65_cryptosafe_ret_wipe_and_validate_sound :
    (∀ (cs : Bool) (retVReg : VReg) (ws : List VReg) (st : ExecState),
      st.wiped retVReg = .live →
      ∃ stFinal,
        evalOps (emitRetCheckedS65 cs retVReg ws) st =
          .halted (.single (st.regs retVReg)) stFinal ∧
        (cs = true → ∀ w ∈ ws, w ≠ retVReg →
          stFinal.regs w = 0 ∧ stFinal.wiped w = .wiped)) ∧
    (∀ (cs : Bool) (lo hi : VReg) (ws : List VReg) (st : ExecState),
      st.wiped lo = .live → st.wiped hi = .live →
      ∃ stFinal,
        evalOps (emitRetWordCheckedS65 cs lo hi ws) st =
          .halted (.word (st.regs lo) (st.regs hi)) stFinal ∧
        (cs = true → ∀ w ∈ ws, w ≠ lo → w ≠ hi →
          stFinal.regs w = 0 ∧ stFinal.wiped w = .wiped)) ∧
    (∀ (cs : Bool) (retVReg : VReg) (ws : List VReg),
      irValidateUseAfterWipe (emitRetCheckedS65 cs retVReg ws) = .ok) ∧
    (∀ (retVReg : VReg) (ws : List VReg),
      retVReg ∈ ws →
      irValidateUseAfterWipe (emitRetCheckedBuggy true retVReg ws) =
        .useAfterWipe ws.length retVReg) ∧
    (∀ (root : DomNode) (pathOps : List IrOp) (rf : RegFile),
      irValidateDomTree root = .ok →
      DomPathOps root pathOps →
      ∀ bad, evalOps pathOps { regs := rf, wiped := fun _ => .live } ≠ .useAfterWipe bad) :=
  ⟨fun cs retVReg ws st hlive =>
      let ⟨stF, hev, _, hzero⟩ := s65_ret_epilogue_sound cs retVReg ws st hlive
      ⟨stF, hev, hzero⟩,
   fun cs lo hi ws st hlo hhi =>
      let ⟨stF, hev, _, hzero⟩ := s65_ret_word_epilogue_sound cs lo hi ws st hlo hhi
      ⟨stF, hev, hzero⟩,
   fun cs retVReg ws =>
      s65_ret_epilogue_validates cs retVReg ws [] 0 (fun h => by cases h),
   fun retVReg ws hmem =>
      ir_validate_rejects_buggy_ret_epilogue retVReg ws hmem,
   fun root pathOps rf hok hpath =>
      irValidateDomTree_exec_sound root pathOps rf hok hpath⟩

/-! ## 11. Concrete Executable Counterexamples & Positive Witnesses (`decide`) -/

/-- Helper to extract the return payload from raw hardware evaluation. -/
def rawRetVal (ops : List IrOp) (rf : RegFile) : Option RetVal :=
  (evalOpsRaw ops rf).map Prod.fst

/-- Helper to extract the checked outcome tag (return payload or use-after-wipe vreg). -/
inductive CheckedTag where
  | ret (rv : RetVal)
  | uaw (v : VReg)
  | fell
  deriving DecidableEq, Repr

def runCheckedTag (ops : List IrOp) (rf : RegFile) : CheckedTag :=
  match evalOps ops { regs := rf, wiped := fun _ => .live } with
  | .halted rv _       => .ret rv
  | .useAfterWipe bad  => .uaw bad
  | .fellThrough _     => .fell

/-- Sample initial register file: `v0 = 42`, `v1 = 99`, `v2 = 777`. -/
def sampleRf : RegFile
  | 0 => 42
  | 1 => 99
  | 2 => 777
  | _ => 0

/-- Counterexample 1 (Pre-S65 Buggy `@cryptosafe` Identity Return Clobbering):
    `emitRetCheckedBuggy true 0 [0, 1]` zeroes `v0` BEFORE `IR_RET(v0)`, so raw
    hardware silently returns `0` instead of `42`, checked semantics traps on
    `v0`, and `ir_validate` rejects at op index `2` on `v0`. -/
theorem refutation_buggy_ret_clobbers_to_zero :
    rawRetVal (emitRetCheckedBuggy true 0 [0, 1]) sampleRf = some (.single 0) ∧
    rawRetVal (emitRetCheckedBuggy true 0 [0, 1]) sampleRf ≠ some (.single 42) ∧
    runCheckedTag (emitRetCheckedBuggy true 0 [0, 1]) sampleRf = .uaw 0 ∧
    irValidateUseAfterWipe (emitRetCheckedBuggy true 0 [0, 1]) = .useAfterWipe 2 0 := by
  decide

/-- Positive Witness 1 (S65 Fixed `@cryptosafe` `IR_RET` Epilogue):
    `emitRetCheckedS65 true 0 [0, 1]` passes `ir_validate`, returns `42` in both
    checked and raw semantics, and zeroes non-returned secret `v1` to `0`. -/
theorem witness_s65_ret_preserves_and_zeroizes :
    irValidateUseAfterWipe (emitRetCheckedS65 true 0 [0, 1]) = .ok ∧
    runCheckedTag (emitRetCheckedS65 true 0 [0, 1]) sampleRf = .ret (.single 42) ∧
    rawRetVal (emitRetCheckedS65 true 0 [0, 1]) sampleRf = some (.single 42) ∧
    ((evalOpsRaw (emitRetCheckedS65 true 0 [0, 1]) sampleRf).map (fun p => p.2 1)) = some 0 := by
  decide

/-- Counterexample 2 (Pre-S65 Buggy `@cryptosafe` `IR_RET_WORD(0, 1)` Clobbering):
    Buggy epilogue clobbers both halves to `(0, 0)` and is rejected by `ir_validate`. -/
theorem refutation_buggy_ret_word_clobbers_pair :
    rawRetVal (emitRetWordCheckedBuggy true 0 1 [0, 1, 2]) sampleRf = some (.word 0 0) ∧
    runCheckedTag (emitRetWordCheckedBuggy true 0 1 [0, 1, 2]) sampleRf = .uaw 0 ∧
    irValidateUseAfterWipe (emitRetWordCheckedBuggy true 0 1 [0, 1, 2]) = .useAfterWipe 3 0 := by
  decide

/-- Positive Witness 2 (S65 Fixed `@cryptosafe` `IR_RET_WORD(0, 1)` Epilogue):
    Preserves `(42, 99)` while zeroizing non-returned secret `v2` (`777 -> 0`). -/
theorem witness_s65_ret_word_preserves_pair_and_zeroizes :
    irValidateUseAfterWipe (emitRetWordCheckedS65 true 0 1 [0, 1, 2]) = .ok ∧
    runCheckedTag (emitRetWordCheckedS65 true 0 1 [0, 1, 2]) sampleRf = .ret (.word 42 99) ∧
    rawRetVal (emitRetWordCheckedS65 true 0 1 [0, 1, 2]) sampleRf = some (.word 42 99) ∧
    ((evalOpsRaw (emitRetWordCheckedS65 true 0 1 [0, 1, 2]) sampleRf).map (fun p => p.2 2)) =
      some 0 := by
  decide

/-- Counterexample 3 (Use-After-Wipe Across Arithmetic, `select`, and `call` Args):
    `ir_validate` catches use-after-wipe in `add`, `select`, and `call` arguments. -/
theorem refutation_use_after_wipe_in_ops :
    irValidateUseAfterWipe [.param 0 .secret, .wipe 0, .add 1 0 0, .ret 1] =
      .useAfterWipe 2 0 ∧
    irValidateUseAfterWipe [.param 0 .secret, .constI64 1 1, .wipe 0, .select 2 1 0 1, .ret 2] =
      .useAfterWipe 3 0 ∧
    irValidateUseAfterWipe [.param 0 .secret, .wipe 0, .call 1 [0], .ret 1] =
      .useAfterWipe 2 0 := by
  decide

/-- Counterexample 4 (Cross-Block Dominator-Tree Use-After-Wipe Rejected):
    Entry block wipes `v0`; dominated child block reads `v0` in `IR_RET(v0)` -> rejected.
    Sibling branch returning `v1` without reading `v0` -> accepted when bad child removed. -/
theorem refutation_dom_tree_cross_block_use_after_wipe :
    let badTree : DomNode :=
      .node 0 [.param 0 .secret, .param 1 .secret, .wipe 0]
        [.node 1 [.ret 0] []]
    let goodTree : DomNode :=
      .node 0 [.param 0 .secret, .param 1 .secret, .wipe 0]
        [.node 1 [.ret 1] []]
    irValidateDomTree badTree = .useAfterWipe 0 0 ∧
    irValidateDomTree goodTree = .ok := by
  decide

/-- Positive Witness 3 (Copy-Before-Wipe Epilogue):
    Copies `v0` (`42`) into fresh `v3`, wipes both `v0` and `v1`, returns `42`,
    and passes `ir_validate` with zero residual secrets in `v0` and `v1`. -/
theorem witness_copy_before_wipe_zeroizes_all_params :
    let ops := emitRetCopyWipeS65 true 3 0 [0, 1]
    irValidateUseAfterWipe ops = .ok ∧
    runCheckedTag ops sampleRf = .ret (.single 42) ∧
    ((evalOpsRaw ops sampleRf).map (fun p => (p.2 0, p.2 1))) = some (0, 0) := by
  decide

end ZedVerify.Stage1S65CryptosafeRetWipeSound
