/-
  Wave 86 (`w86_lean_28_ptx_pred_warp`) — Zero-Trust Lean 4.36 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CudaPtxWarpDivergenceReconvergeSound.lean

  CUDA PTX Predicated Branch Warp Reconvergence & `shfl.sync.bfly` Active-Mask Ballot Soundness:
    1. **32-Lane Warp & Active-Mask Bitmask Algebra**:
       - `Lane := Fin 32`, `WarpMask := BitVec 32`, `fullMask := BitVec.allOnes 32`,
         `emptyMask := 0#32`, `laneActive m l := m.getLsbD l.val`, and constructive `maskOfPred`.
       - Submask partial order (`maskSubset`), disjointness (`maskDisjoint`), and exact
         predicate partition (`predSplit_partition`: `mT = m &&& pMask`, `mF = m &&& ~~~pMask`,
         `mT &&& mF = 0`, `mT ||| mF = m`).
    2. **CUDA PTX Predicated Branch & IPDOM Reconvergence Semantics**:
       - Structured PTX SIMT IR (`PtxStmt`) modeling `nop`, per-lane `assign`, `setp`,
         hardware predication `@%p` / `@!%p` (`predExec`), divergent `@%p bra` with
         reconvergence stack (`branch`), `seq`, `vote.sync.ballot.b32` (`voteBallot`),
         `shfl.sync.bfly.b32` (`shflBfly`), and `bar.warp.sync` (`barWarpSync`).
       - Explicit Volta+ (SM_70+) Independent Thread Scheduling `.sync` convergence
         preconditions: `ConvergedMaskOk active memberMask` (`memberMask = active`) and
         butterfly partner closure `BflyClosureOk memberMask xorMask`.
    3. **Reconvergence Stack Preservation, Inactive-Lane Framing & If-Conversion Soundness**:
       - `execStmt_inactive_unchanged`: inactive lanes are strictly preserved by every `PtxStmt`.
       - `execStmt_restores_active_mask` & `execStmt_restores_reconv_stack`: structured IPDOM
         reconvergence restores the exact pre-branch `active` mask and reconvergence stack.
       - `predExec_eq_branch_nop`: hardware predication `@%p stmt` is observationally identical
         to divergent `branch p stmt nop` with IPDOM reconvergence.
       - `branch_reconverge_sound`: `then`-lanes execute only `sThen`, `else`-lanes execute
         only `sElse`, inactive lanes are untouched, and `active` reconverges to `mT ||| mF`.
    4. **`vote.sync.ballot.b32` Active-Mask Ballot Soundness**:
       - `ballot_bit_iff`, `ballot_subset_active`, `ballot_subset_memberMask`.
       - `ballot_true_eq_active` (`activemask.b32` equivalence).
       - `ballot_partition_complement` and `execVoteBallot_uniform_across_active`.
    5. **`shfl.sync.bfly.b32` XOR Butterfly & 5-Stage Warp Reduction Soundness**:
       - `laneXor` involution (`laneXor_involutive`) and bijection (`laneXor_bijective`).
       - `bflyClosure_fullMask` and `subwarp_bfly_closure` for aligned power-of-two sub-warps.
       - Exact 5-stage (`16, 8, 4, 2, 1`) warp butterfly reduction (`bflyReduce5Down_sound`)
         proved exact on ALL 32 lanes for ANY `CommAssocMonoid α`, plus end-to-end
         post-reconvergence fault-free warp butterfly reduction
         (`post_branch_reconverge_bfly5_sound`).
    6. **Master Soundness Theorem & Constructive Negative Controls (CE1–CE5)**:
       - `cuda_ptx_warp_divergence_reconverge_master_sound` unifying all five pillars.
       - CE1–CE5 refuting diverged `fullMask` shuffle, unclosed partial-mask butterfly,
         stale ballot `memberMask`, skipped reconvergence, and wrong-polarity if-conversion.

  Pure Lean 4.36 core (`Init` only), zero external imports, constructive.
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CudaPtxWarpDivergenceReconvergeSound.lean
-/

namespace ZedVerify.CudaPtxWarpDivergenceReconvergeSound

/-! ## Section 1: 32-Lane Warp & Active-Mask Bitmask Algebra -/

/-- Number of lanes in a CUDA PTX warp. -/
abbrev WARP_SIZE : Nat := 32

/-- A warp lane index in `0..31`. -/
abbrev Lane := Fin WARP_SIZE

/-- A 32-bit CUDA PTX warp active/member mask. -/
abbrev WarpMask := BitVec WARP_SIZE

/-- Full 32-lane warp mask `0xFFFFFFFF`. -/
def fullMask : WarpMask := BitVec.allOnes WARP_SIZE

/-- Empty 0-lane warp mask `0x00000000`. -/
def emptyMask : WarpMask := 0#WARP_SIZE

/-- Bijectivity predicate (standalone, zero Mathlib). -/
def IsBijective {α β : Type _} (f : α → β) : Prop :=
  (∀ a1 a2 : α, f a1 = f a2 → a1 = a2) ∧ (∀ b : β, ∃ a : α, f a = b)

/-- Whether lane `l` is active (bit `l` set) in mask `m`. -/
def laneActive (m : WarpMask) (l : Lane) : Bool :=
  m.getLsbD l.val

/-- Helper to pack a per-lane predicate into a `Nat` bitmask over bits `[0, n)`. -/
def predToNatAux (p : Lane → Bool) : (n : Nat) → n ≤ WARP_SIZE → Nat
  | 0, _ => 0
  | k + 1, hk =>
      predToNatAux p k (Nat.le_of_lt hk) ||| (if p ⟨k, hk⟩ then 1 <<< k else 0)

/-- Construct a 32-bit warp mask from a per-lane boolean predicate. -/
def maskOfPred (p : Lane → Bool) : WarpMask :=
  BitVec.ofNat WARP_SIZE (predToNatAux p WARP_SIZE (Nat.le_refl _))

/-- Submask relation: every lane active in `m1` is also active in `m2`. -/
def maskSubset (m1 m2 : WarpMask) : Prop :=
  ∀ l : Lane, laneActive m1 l = true → laneActive m2 l = true

/-- Two warp masks have no active lane in common. -/
def maskDisjoint (m1 m2 : WarpMask) : Prop :=
  (m1 &&& m2) = emptyMask

/-- `mT` and `mF` form an exact disjoint partition of active mask `m`. -/
def maskPartition (m mT mF : WarpMask) : Prop :=
  maskDisjoint mT mF ∧ (mT ||| mF) = m

theorem warpMask_ext {m1 m2 : WarpMask}
    (h : ∀ l : Lane, laneActive m1 l = laneActive m2 l) : m1 = m2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

theorem predToNatAux_testBit (p : Lane → Bool) (n : Nat) (hn : n ≤ WARP_SIZE) (i : Nat) :
    (predToNatAux p n hn).testBit i =
      if hi : i < n then p ⟨i, Nat.lt_of_lt_of_le hi hn⟩ else false := by
  induction n with
  | zero =>
      simp [predToNatAux]
  | succ k ih =>
      simp only [predToNatAux, Nat.testBit_or]
      rw [ih (Nat.le_of_lt hn)]
      by_cases hik : i < k
      · have hik1 : i < k + 1 := Nat.lt_succ_of_lt hik
        have hNotGe : ¬ (k ≤ i) := Nat.not_le_of_lt hik
        simp [hik, hik1]
        cases p ⟨k, hn⟩
        · simp
        · simp [Nat.testBit_shiftLeft, hNotGe]
      · by_cases heq : i = k
        · subst heq
          have hlt : i < i + 1 := Nat.lt_succ_self i
          have hnotlt : ¬ (i < i) := Nat.lt_irrefl i
          simp only [hnotlt, ↓reduceDIte, hlt, Bool.false_or]
          cases hp : p ⟨i, hn⟩
          · simp
          · simp [Nat.testBit_shiftLeft]
        · have hgt : k < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hik) (fun h => heq h.symm)
          have hnotlt1 : ¬ (i < k + 1) := Nat.not_lt_of_ge hgt
          have hne0 : i - k ≠ 0 := Nat.sub_ne_zero_of_lt hgt
          have hbit : (1 : Nat).testBit (i - k) = false := by
            cases hsub : i - k with
            | zero => exact (hne0 hsub).elim
            | succ m => simp [Nat.testBit_succ]
          simp only [hik, hnotlt1, ↓reduceDIte, Bool.false_or]
          cases p ⟨k, hn⟩
          · simp
          · simp [Nat.testBit_shiftLeft, hbit]

theorem laneActive_maskOfPred (p : Lane → Bool) (l : Lane) :
    laneActive (maskOfPred p) l = p l := by
  simp only [laneActive, maskOfPred, BitVec.getLsbD_ofNat, l.isLt, decide_true, Bool.true_and]
  rw [predToNatAux_testBit]
  simp [l.isLt]

theorem laneActive_fullMask (l : Lane) :
    laneActive fullMask l = true := by
  simp [laneActive, fullMask, l.isLt]

theorem laneActive_emptyMask (l : Lane) :
    laneActive emptyMask l = false := by
  simp [laneActive, emptyMask]

theorem laneActive_and (m1 m2 : WarpMask) (l : Lane) :
    laneActive (m1 &&& m2) l = (laneActive m1 l && laneActive m2 l) := by
  simp [laneActive]

theorem laneActive_or (m1 m2 : WarpMask) (l : Lane) :
    laneActive (m1 ||| m2) l = (laneActive m1 l || laneActive m2 l) := by
  simp [laneActive]

theorem laneActive_not (m : WarpMask) (l : Lane) :
    laneActive (~~~m) l = !(laneActive m l) := by
  simp [laneActive, l.isLt]

theorem maskSubset_refl (m : WarpMask) : maskSubset m m :=
  fun _ h => h

theorem maskSubset_trans {m1 m2 m3 : WarpMask}
    (h12 : maskSubset m1 m2) (h23 : maskSubset m2 m3) : maskSubset m1 m3 :=
  fun l hl => h23 l (h12 l hl)

theorem maskSubset_antisymm {m1 m2 : WarpMask}
    (h12 : maskSubset m1 m2) (h21 : maskSubset m2 m1) : m1 = m2 := by
  apply warpMask_ext
  intro l
  cases h1 : laneActive m1 l <;> cases h2 : laneActive m2 l
  · rfl
  · exact Bool.noConfusion (h1.symm.trans (h21 l h2))
  · exact Bool.noConfusion (h2.symm.trans (h12 l h1))
  · rfl

theorem maskSubset_and_left (m1 m2 : WarpMask) : maskSubset (m1 &&& m2) m1 := by
  intro l hl
  rw [laneActive_and] at hl
  exact (Bool.and_eq_true _ _ |>.mp hl).1

theorem maskSubset_and_right (m1 m2 : WarpMask) : maskSubset (m1 &&& m2) m2 := by
  intro l hl
  rw [laneActive_and] at hl
  exact (Bool.and_eq_true _ _ |>.mp hl).2

theorem maskSubset_fullMask (m : WarpMask) : maskSubset m fullMask := by
  intro l _
  exact laneActive_fullMask l

/-- Splitting an active mask `m` by any per-lane predicate `p` produces an exact
    disjoint partition `(m &&& maskOfPred p, m &&& ~~~(maskOfPred p))`. -/
theorem predSplit_partition (m : WarpMask) (p : Lane → Bool) :
    maskPartition m (m &&& maskOfPred p) (m &&& ~~~(maskOfPred p)) := by
  constructor
  · apply warpMask_ext
    intro l
    rw [laneActive_and, laneActive_and, laneActive_and, laneActive_not, laneActive_emptyMask]
    cases laneActive m l <;> cases laneActive (maskOfPred p) l <;> rfl
  · apply warpMask_ext
    intro l
    rw [laneActive_or, laneActive_and, laneActive_and, laneActive_not]
    cases laneActive m l <;> cases laneActive (maskOfPred p) l <;> rfl

/-- Complement mask equality: `maskOfPred (fun l => !p l) = ~~~(maskOfPred p)`. -/
theorem maskOfPred_not (p : Lane → Bool) :
    maskOfPred (fun l => !(p l)) = ~~~(maskOfPred p) := by
  apply warpMask_ext
  intro l
  rw [laneActive_maskOfPred, laneActive_not, laneActive_maskOfPred]

/-! ## Section 2: Lane XOR Bijection & Butterfly Partner Closure -/

/-- Bitwise XOR of two `< 32` naturals stays `< 32`. -/
theorem nat_xor_lt_32 {a b : Nat} (ha : a < 32) (hb : b < 32) : (a ^^^ b) < 32 :=
  Nat.xor_lt_two_pow (n := 5) ha hb

/-- Warp butterfly XOR partner of lane `l` with offset `delta`. -/
def laneXor (l : Lane) (delta : Fin WARP_SIZE) : Lane :=
  ⟨l.val ^^^ delta.val, nat_xor_lt_32 l.isLt delta.isLt⟩

theorem laneXor_val (l : Lane) (delta : Fin WARP_SIZE) :
    (laneXor l delta).val = l.val ^^^ delta.val := rfl

theorem laneXor_involutive (l : Lane) (delta : Fin WARP_SIZE) :
    laneXor (laneXor l delta) delta = l := by
  apply Fin.ext
  simp [laneXor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem laneXor_zero (l : Lane) : laneXor l ⟨0, by decide⟩ = l := by
  apply Fin.ext
  simp [laneXor, Nat.xor_zero]

theorem laneXor_comm (l1 l2 : Lane) :
    (laneXor l1 l2).val = (laneXor l2 l1).val := by
  simp [laneXor, Nat.xor_comm]

theorem laneXor_bijective (delta : Fin WARP_SIZE) :
    IsBijective (fun l : Lane => laneXor l delta) := by
  constructor
  · intro l1 l2 h
    have h' := congrArg (fun x => laneXor x delta) h
    simpa [laneXor_involutive] using h'
  · intro l
    exact ⟨laneXor l delta, laneXor_involutive l delta⟩

/-- Volta+ ITS `.sync` active-mask convergence precondition:
    `memberMask` must exactly match the currently converged `active` mask. -/
def ConvergedMaskOk (active memberMask : WarpMask) : Prop :=
  memberMask = active

/-- Decidable check for `ConvergedMaskOk`. -/
def checkConvergedMask (active memberMask : WarpMask) : Bool :=
  memberMask == active

theorem checkConvergedMask_eq_true_iff (active memberMask : WarpMask) :
    checkConvergedMask active memberMask = true ↔ ConvergedMaskOk active memberMask := by
  simp [checkConvergedMask, ConvergedMaskOk]

/-- Butterfly partner closure: every lane in `memberMask` has its XOR partner
    `laneXor l xorMask` also in `memberMask`. -/
def BflyClosureOk (memberMask : WarpMask) (xorMask : Fin WARP_SIZE) : Prop :=
  ∀ l : Lane, laneActive memberMask l = true → laneActive memberMask (laneXor l xorMask) = true

/-- Decidable check for `BflyClosureOk` across all 32 warp lanes. -/
def checkBflyClosure (memberMask : WarpMask) (xorMask : Fin WARP_SIZE) : Bool :=
  (List.finRange WARP_SIZE).all fun l =>
    !(laneActive memberMask l) || laneActive memberMask (laneXor l xorMask)

theorem checkBflyClosure_eq_true_iff (memberMask : WarpMask) (xorMask : Fin WARP_SIZE) :
    checkBflyClosure memberMask xorMask = true ↔ BflyClosureOk memberMask xorMask := by
  simp only [checkBflyClosure, BflyClosureOk, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h l hl
    have := h l
    simp [hl] at this
    exact this
  · intro h l
    cases hl : laneActive memberMask l
    · simp
    · simp [h l hl]

/-- Full 32-lane warp mask is closed under butterfly XOR for every `xorMask : Fin 32`. -/
theorem bflyClosure_fullMask (xorMask : Fin WARP_SIZE) :
    BflyClosureOk fullMask xorMask := by
  intro l _
  exact laneActive_fullMask (laneXor l xorMask)

/-- Naturally aligned sub-warp mask of width `2^k` (`k ≤ 5`) selecting block `blk`. -/
def alignedSubwarpMask (k : Nat) (blk : Nat) : WarpMask :=
  maskOfPred fun l => decide (l.val / (2 ^ k) = blk)

/-- Helper: XORing by `delta < 2^k` preserves the quotient `l / 2^k` (high bits above bit `k`). -/
theorem nat_xor_div_two_pow {x d k : Nat} (hd : d < 2 ^ k) :
    (x ^^^ d) / (2 ^ k) = x / (2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
  have hd_bit : d.testBit (i + k) = false := by
    apply Nat.testBit_lt_two_pow
    have hle : 2 ^ k ≤ 2 ^ (i + k) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left k i)
    exact Nat.lt_of_lt_of_le hd hle
  rw [hd_bit, Bool.xor_false]

/-- Any naturally aligned sub-warp of width `2^k` is closed under butterfly XOR
    for every `xorMask < 2^k`. -/
theorem subwarp_bfly_closure (k blk : Nat) (xorMask : Fin WARP_SIZE)
    (hdelta : xorMask.val < 2 ^ k) :
    BflyClosureOk (alignedSubwarpMask k blk) xorMask := by
  intro l hl
  rw [alignedSubwarpMask, laneActive_maskOfPred] at hl ⊢
  simp only [decide_eq_true_eq] at hl ⊢
  rw [laneXor_val, nat_xor_div_two_pow hdelta]
  exact hl

/-! ## Section 3: CUDA PTX Predicated Branch & Reconvergence Stack Semantics -/

/-- Virtual register identifier. -/
abbrev Reg := Nat

/-- Predicate register identifier (`%p0`, `%p1`, ...). -/
abbrev PredReg := Nat

/-- Per-lane architectural state (scalar registers and predicate registers). -/
structure LaneState where
  regs  : Reg → Int
  preds : PredReg → Bool

/-- Update one register in a lane's state. -/
def LaneState.setReg (ls : LaneState) (r : Reg) (v : Int) : LaneState :=
  { ls with regs := fun r' => if r' = r then v else ls.regs r' }

/-- Update one predicate register in a lane's state. -/
def LaneState.setPred (ls : LaneState) (p : PredReg) (b : Bool) : LaneState :=
  { ls with preds := fun p' => if p' = p then b else ls.preds p' }

/-- Reconvergence stack frame pushed on divergent branch entry (IPDOM model). -/
structure ReconvFrame where
  savedActive : WarpMask
  elseMask    : WarpMask
  deriving DecidableEq, Repr

/-- Full 32-lane SIMT warp execution state. -/
structure WarpState where
  lanes       : Lane → LaneState
  active      : WarpMask
  reconvStack : List ReconvFrame
  faulted     : Bool

/-- Structured CUDA PTX SIMT IR with predication, divergent branches, ballot, and butterfly. -/
inductive PtxStmt where
  | nop
  | assign (dst : Reg) (expr : LaneState → Int)
  | setp (pred : PredReg) (cond : LaneState → Bool)
  | predExec (pred : PredReg) (neg : Bool) (body : PtxStmt)
  | branch (pred : PredReg) (thenBranch : PtxStmt) (elseBranch : PtxStmt)
  | seq (s1 s2 : PtxStmt)
  | voteBallot (dst : Reg) (memberMask : WarpMask) (pred : PredReg)
  | shflBfly (dst : Reg) (src : Reg) (xorMask : Fin WARP_SIZE) (memberMask : WarpMask)
  | barWarpSync (memberMask : WarpMask)

/-- Evaluate `vote.sync.ballot.b32` bitmask: active participating lanes with predicate `true`. -/
def ballotEval (active memberMask : WarpMask) (predOf : Lane → Bool) : WarpMask :=
  (active &&& memberMask) &&& maskOfPred predOf

/-- Execute a `PtxStmt` under SIMT active-mask & IPDOM reconvergence semantics. -/
def execStmt (st : WarpState) : PtxStmt → WarpState
  | .nop => st
  | .assign dst expr =>
      { st with
        lanes := fun l =>
          if laneActive st.active l then
            (st.lanes l).setReg dst (expr (st.lanes l))
          else
            st.lanes l }
  | .setp pred cond =>
      { st with
        lanes := fun l =>
          if laneActive st.active l then
            (st.lanes l).setPred pred (cond (st.lanes l))
          else
            st.lanes l }
  | .predExec pred neg body =>
      let pMask := maskOfPred fun l =>
        let b := (st.lanes l).preds pred
        if neg then !b else b
      let gated := st.active &&& pMask
      let st1 := execStmt { st with active := gated } body
      { st1 with active := st.active, reconvStack := st.reconvStack }
  | .branch pred thenBranch elseBranch =>
      let pMask := maskOfPred fun l => (st.lanes l).preds pred
      let mT := st.active &&& pMask
      let mF := st.active &&& ~~~pMask
      let frame : ReconvFrame := { savedActive := st.active, elseMask := mF }
      let stAfterThen := execStmt
        { st with active := mT, reconvStack := frame :: st.reconvStack }
        thenBranch
      let stAfterElse := execStmt
        { stAfterThen with active := frame.elseMask }
        elseBranch
      { stAfterElse with
        active := frame.savedActive
        reconvStack := st.reconvStack }
  | .seq s1 s2 =>
      let st1 := execStmt st s1
      execStmt st1 s2
  | .voteBallot dst memberMask pred =>
      let ok := checkConvergedMask st.active memberMask
      if !ok then
        { st with faulted := true }
      else
        let ballot := ballotEval st.active memberMask (fun l => (st.lanes l).preds pred)
        let ballotVal : Int := Int.ofNat ballot.toNat
        { st with
          lanes := fun l =>
            if laneActive st.active l then
              (st.lanes l).setReg dst ballotVal
            else
              st.lanes l }
  | .shflBfly dst src xorMask memberMask =>
      let ok := checkConvergedMask st.active memberMask && checkBflyClosure memberMask xorMask
      if !ok then
        { st with faulted := true }
      else
        { st with
          lanes := fun l =>
            if laneActive st.active l then
              let partner := laneXor l xorMask
              (st.lanes l).setReg dst ((st.lanes partner).regs src)
            else
              st.lanes l }
  | .barWarpSync memberMask =>
      let ok := checkConvergedMask st.active memberMask
      if !ok then
        { st with faulted := true }
      else
        st

/-! ## Section 4: Reconvergence Stack Invariants, Framing & If-Conversion Soundness -/

/-- **Active-Mask Restoration**: Every structured `PtxStmt` restores `st.active` upon exit. -/
theorem execStmt_restores_active_mask (st : WarpState) (s : PtxStmt) :
    (execStmt st s).active = st.active := by
  induction s generalizing st with
  | nop => rfl
  | assign _ _ => rfl
  | setp _ _ => rfl
  | predExec _ _ _ => rfl
  | branch _ _ _ => rfl
  | seq s1 s2 ih1 ih2 =>
      simp only [execStmt]
      rw [ih2, ih1]
  | voteBallot _ memberMask _ =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask <;> rfl
  | shflBfly _ _ xorMask memberMask =>
      simp only [execStmt]
      cases (checkConvergedMask st.active memberMask && checkBflyClosure memberMask xorMask) <;> rfl
  | barWarpSync memberMask =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask <;> rfl

/-- **Reconvergence Stack Balance**: Every structured `PtxStmt` restores `st.reconvStack`. -/
theorem execStmt_restores_reconv_stack (st : WarpState) (s : PtxStmt) :
    (execStmt st s).reconvStack = st.reconvStack := by
  induction s generalizing st with
  | nop => rfl
  | assign _ _ => rfl
  | setp _ _ => rfl
  | predExec _ _ _ => rfl
  | branch _ _ _ => rfl
  | seq s1 s2 ih1 ih2 =>
      simp only [execStmt]
      rw [ih2, ih1]
  | voteBallot _ memberMask _ =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask <;> rfl
  | shflBfly _ _ xorMask memberMask =>
      simp only [execStmt]
      cases (checkConvergedMask st.active memberMask && checkBflyClosure memberMask xorMask) <;> rfl
  | barWarpSync memberMask =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask <;> rfl

/-- **Inactive-Lane Frame Theorem**: Any lane `l` inactive in `st.active` has its complete
    architectural state (`regs` and `preds`) preserved across any `PtxStmt`. -/
theorem execStmt_inactive_unchanged (st : WarpState) (s : PtxStmt) (l : Lane)
    (hInact : laneActive st.active l = false) :
    (execStmt st s).lanes l = st.lanes l := by
  induction s generalizing st with
  | nop => rfl
  | assign _ _ =>
      simp [execStmt, hInact]
  | setp _ _ =>
      simp [execStmt, hInact]
  | predExec pred neg body ih =>
      simp only [execStmt]
      have hSub : laneActive (st.active &&& maskOfPred fun l =>
          let b := (st.lanes l).preds pred
          if neg then !b else b) l = false := by
        rw [laneActive_and, hInact]
        rfl
      exact ih _ hSub
  | branch pred thenBranch elseBranch ihThen ihElse =>
      simp only [execStmt]
      have hT : laneActive (st.active &&& maskOfPred fun l => (st.lanes l).preds pred) l = false := by
        rw [laneActive_and, hInact]
        rfl
      have hF : laneActive (st.active &&& ~~~(maskOfPred fun l => (st.lanes l).preds pred)) l = false := by
        rw [laneActive_and, hInact]
        rfl
      have h1 := ihThen { st with
        active := st.active &&& maskOfPred fun l => (st.lanes l).preds pred
        reconvStack := { savedActive := st.active
                         elseMask := st.active &&& ~~~(maskOfPred fun l => (st.lanes l).preds pred) } :: st.reconvStack } hT
      have h2 := ihElse { execStmt { st with
        active := st.active &&& maskOfPred fun l => (st.lanes l).preds pred
        reconvStack := { savedActive := st.active
                         elseMask := st.active &&& ~~~(maskOfPred fun l => (st.lanes l).preds pred) } :: st.reconvStack } thenBranch
        with active := st.active &&& ~~~(maskOfPred fun l => (st.lanes l).preds pred) } hF
      exact Eq.trans h2 h1
  | seq s1 s2 ih1 ih2 =>
      simp only [execStmt]
      have hAct1 : laneActive (execStmt st s1).active l = false := by
        rw [execStmt_restores_active_mask]
        exact hInact
      rw [ih2 (execStmt st s1) hAct1, ih1 st hInact]
  | voteBallot _ memberMask _ =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask
      · rfl
      · simp [hInact]
  | shflBfly _ _ xorMask memberMask =>
      simp only [execStmt]
      cases (checkConvergedMask st.active memberMask && checkBflyClosure memberMask xorMask)
      · rfl
      · simp [hInact]
  | barWarpSync memberMask =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask <;> rfl

/-- Executing a statement is independent of the contents of `reconvStack` (the stack only
    records frames for restoration and never alters lane transitions or fault flags). -/
theorem execStmt_reconvStack_irrel (st : WarpState) (stk1 stk2 : List ReconvFrame) (s : PtxStmt) :
    (execStmt { st with reconvStack := stk1 } s).lanes =
      (execStmt { st with reconvStack := stk2 } s).lanes ∧
    (execStmt { st with reconvStack := stk1 } s).faulted =
      (execStmt { st with reconvStack := stk2 } s).faulted := by
  induction s generalizing st stk1 stk2 with
  | nop => exact ⟨rfl, rfl⟩
  | assign _ _ => exact ⟨rfl, rfl⟩
  | setp _ _ => exact ⟨rfl, rfl⟩
  | predExec pred neg body ih =>
      simp only [execStmt]
      exact ih { st with active := st.active &&& maskOfPred fun l =>
        let b := (st.lanes l).preds pred
        if neg then !b else b } stk1 stk2
  | branch pred thenBranch elseBranch ihThen ihElse =>
      simp only [execStmt]
      let pMask := maskOfPred fun l => (st.lanes l).preds pred
      let mT := st.active &&& pMask
      let mF := st.active &&& ~~~pMask
      let f1 : ReconvFrame := { savedActive := st.active, elseMask := mF }
      have hThen := ihThen { st with active := mT } (f1 :: stk1) (f1 :: stk2)
      let stT1 := execStmt { st with active := mT, reconvStack := f1 :: stk1 } thenBranch
      let stT2 := execStmt { st with active := mT, reconvStack := f1 :: stk2 } thenBranch
      have hLanes : stT1.lanes = stT2.lanes := hThen.1
      have hFault : stT1.faulted = stT2.faulted := hThen.2
      have hElse := ihElse { stT2 with active := mF } stT1.reconvStack stT2.reconvStack
      have hEq1 : { stT1 with active := mF } = { stT2 with active := mF, reconvStack := stT1.reconvStack } := by
        cases hT1 : stT1
        cases hT2 : stT2
        simp only [hT1, hT2] at hLanes hFault
        simp [hLanes, hFault]
      change (execStmt { stT1 with active := mF } elseBranch).lanes =
             (execStmt { stT2 with active := mF } elseBranch).lanes ∧
             (execStmt { stT1 with active := mF } elseBranch).faulted =
             (execStmt { stT2 with active := mF } elseBranch).faulted
      rw [hEq1]
      exact hElse
  | seq s1 s2 ih1 ih2 =>
      simp only [execStmt]
      have h1 := ih1 st stk1 stk2
      let st1a := execStmt { st with reconvStack := stk1 } s1
      let st1b := execStmt { st with reconvStack := stk2 } s1
      have hActA : st1a.active = st.active := execStmt_restores_active_mask _ s1
      have hActB : st1b.active = st.active := execStmt_restores_active_mask _ s1
      have h1L : st1a.lanes = st1b.lanes := h1.1
      have h1F : st1a.faulted = st1b.faulted := h1.2
      have hEq : st1a = { st1b with reconvStack := st1a.reconvStack } := by
        cases hA : st1a
        cases hB : st1b
        simp only [hA, hB] at h1L h1F hActA hActB
        simp [h1L, h1F, hActA.trans hActB.symm]
      change (execStmt st1a s2).lanes = (execStmt st1b s2).lanes ∧
             (execStmt st1a s2).faulted = (execStmt st1b s2).faulted
      rw [hEq]
      exact ih2 st1b st1a.reconvStack st1b.reconvStack
  | voteBallot _ memberMask _ =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask <;> exact ⟨rfl, rfl⟩
  | shflBfly _ _ xorMask memberMask =>
      simp only [execStmt]
      cases (checkConvergedMask st.active memberMask && checkBflyClosure memberMask xorMask) <;>
        exact ⟨rfl, rfl⟩
  | barWarpSync memberMask =>
      simp only [execStmt]
      cases checkConvergedMask st.active memberMask <;> exact ⟨rfl, rfl⟩

/-- **Hardware Predication vs. Divergent Branch Equivalence (If-Conversion Soundness)**:
    Executing a PTX predicated statement `@%p body` (`predExec p false body`) produces the
    exact same `WarpState` (all 32 lanes, active mask, reconvergence stack, and fault flag)
    as executing the divergent branch `branch p body nop` with IPDOM reconvergence. -/
theorem predExec_eq_branch_nop (st : WarpState) (pred : PredReg) (body : PtxStmt) :
    execStmt st (.predExec pred false body) = execStmt st (.branch pred body .nop) := by
  simp only [execStmt, Bool.false_eq_true, ↓reduceIte]
  let pMask := maskOfPred fun l => (st.lanes l).preds pred
  let mT := st.active &&& pMask
  let mF := st.active &&& ~~~pMask
  let frame : ReconvFrame := { savedActive := st.active, elseMask := mF }
  have hIrrel := execStmt_reconvStack_irrel { st with active := mT } st.reconvStack (frame :: st.reconvStack) body
  cases h1 : execStmt { st with active := mT } body
  cases h2 : execStmt { st with active := mT, reconvStack := frame :: st.reconvStack } body
  simp only [h1, h2] at hIrrel
  simp [hIrrel.1, hIrrel.2]

/-- **Negated Hardware Predication Equivalence**:
    Executing `@!%p body` (`predExec p true body`) is identical to `branch p nop body`. -/
theorem predExec_neg_eq_branch_nop (st : WarpState) (pred : PredReg) (body : PtxStmt) :
    execStmt st (.predExec pred true body) = execStmt st (.branch pred .nop body) := by
  simp only [execStmt, ↓reduceIte]
  have hMask :
      (maskOfPred fun l => !(st.lanes l).preds pred) =
      ~~~(maskOfPred fun l => (st.lanes l).preds pred) :=
    maskOfPred_not (fun l => (st.lanes l).preds pred)
  rw [hMask]
  let mF := st.active &&& ~~~(maskOfPred fun l => (st.lanes l).preds pred)
  let frame : ReconvFrame := { savedActive := st.active, elseMask := mF }
  have hIrrel := execStmt_reconvStack_irrel { st with active := mF } st.reconvStack (frame :: st.reconvStack) body
  cases h1 : execStmt { st with active := mF } body
  cases h2 : execStmt { st with active := mF, reconvStack := frame :: st.reconvStack } body
  simp only [h1, h2] at hIrrel
  simp [hIrrel.1, hIrrel.2]

/-- **Divergent Branch Partition & Reconvergence Soundness**:
    For `branch pred sThen sElse`:
    1. `mT` and `mF` form an exact disjoint partition of `st.active`.
    2. Every lane in `mT` ends in the exact state produced by `sThen` (unaffected by `sElse`).
    3. Every lane outside `st.active` is completely unchanged.
    4. At the join point, `active` is restored to `st.active = mT ||| mF` and `reconvStack`
       is restored to `st.reconvStack`. -/
theorem branch_reconverge_sound (st : WarpState) (pred : PredReg) (sThen sElse : PtxStmt) :
    let pMask := maskOfPred fun l => (st.lanes l).preds pred
    let mT := st.active &&& pMask
    let mF := st.active &&& ~~~pMask
    let stOut := execStmt st (.branch pred sThen sElse)
    let stThen := execStmt { st with active := mT } sThen
    maskPartition st.active mT mF ∧
    stOut.active = st.active ∧
    stOut.reconvStack = st.reconvStack ∧
    (∀ l : Lane, laneActive mT l = true → stOut.lanes l = stThen.lanes l) ∧
    (∀ l : Lane, laneActive st.active l = false → stOut.lanes l = st.lanes l) := by
  intro pMask mT mF stOut stThen
  refine ⟨predSplit_partition st.active (fun l => (st.lanes l).preds pred),
          execStmt_restores_active_mask st _,
          execStmt_restores_reconv_stack st _, ?_, ?_⟩
  · intro l hlT
    have hNotF : laneActive mF l = false := by
      have hDisj := (predSplit_partition st.active (fun l => (st.lanes l).preds pred)).1
      have hZero : laneActive (mT &&& mF) l = false := by
        rw [hDisj, laneActive_emptyMask]
      rw [laneActive_and, hlT] at hZero
      simpa using hZero
    simp only [stOut, execStmt]
    let frame : ReconvFrame := { savedActive := st.active, elseMask := mF }
    let stAfterThen := execStmt { st with active := mT, reconvStack := frame :: st.reconvStack } sThen
    have hElseInact := execStmt_inactive_unchanged { stAfterThen with active := mF } sElse l hNotF
    have hIrrel := (execStmt_reconvStack_irrel { st with active := mT }
      (frame :: st.reconvStack) st.reconvStack sThen).1
    have hLaneEq : stAfterThen.lanes l = stThen.lanes l := congrFun hIrrel l
    exact hElseInact.trans hLaneEq
  · intro l hInact
    exact execStmt_inactive_unchanged st (.branch pred sThen sElse) l hInact

/-! ## Section 5: `vote.sync.ballot.b32` Active-Mask Ballot Soundness -/

/-- Bit `l` of `ballotEval` is `true` iff `l` is active, in `memberMask`, and satisfies `predOf`. -/
theorem ballot_bit_iff (active memberMask : WarpMask) (predOf : Lane → Bool) (l : Lane) :
    laneActive (ballotEval active memberMask predOf) l = true ↔
      laneActive active l = true ∧ laneActive memberMask l = true ∧ predOf l = true := by
  simp [ballotEval, laneActive_and, laneActive_maskOfPred, Bool.and_eq_true, and_assoc]

/-- `ballotEval` is always a submask of `active` (inactive lanes never set ballot bits). -/
theorem ballot_subset_active (active memberMask : WarpMask) (predOf : Lane → Bool) :
    maskSubset (ballotEval active memberMask predOf) active := by
  intro l hl
  exact ((ballot_bit_iff active memberMask predOf l).mp hl).1

/-- `ballotEval` is always a submask of `memberMask`. -/
theorem ballot_subset_memberMask (active memberMask : WarpMask) (predOf : Lane → Bool) :
    maskSubset (ballotEval active memberMask predOf) memberMask := by
  intro l hl
  exact ((ballot_bit_iff active memberMask predOf l).mp hl).2.1

/-- **`activemask.b32` Identity**: `vote.sync.ballot.b32` with constant-true predicate and
    `memberMask = active` equals `active`. -/
theorem ballot_true_eq_active (active : WarpMask) :
    ballotEval active active (fun _ => true) = active := by
  apply warpMask_ext
  intro l
  simp [ballotEval, laneActive_and, laneActive_maskOfPred]

/-- **Ballot Complement Partition**: `ballot(active, active, p)` and `ballot(active, active, !p)`
    form an exact disjoint partition of `active`. -/
theorem ballot_partition_complement (active : WarpMask) (p : Lane → Bool) :
    maskPartition active (ballotEval active active p) (ballotEval active active (fun l => !(p l))) := by
  have hT : ballotEval active active p = active &&& maskOfPred p := by
    apply warpMask_ext
    intro l
    simp [ballotEval, laneActive_and, laneActive_maskOfPred]
  have hF : ballotEval active active (fun l => !(p l)) = active &&& ~~~(maskOfPred p) := by
    apply warpMask_ext
    intro l
    simp [ballotEval, laneActive_and, laneActive_not, laneActive_maskOfPred]
  rw [hT, hF]
  exact predSplit_partition active p

/-- **Ballot Uniformity Across Active Lanes**: When `ConvergedMaskOk st.active memberMask` holds,
    `vote.sync.ballot.b32` does not fault, writes the exact same ballot integer to every active
    lane's `dst` register, and leaves inactive lanes untouched. -/
theorem execVoteBallot_uniform_across_active (st : WarpState) (dst : Reg)
    (memberMask : WarpMask) (pred : PredReg)
    (hNoFault : st.faulted = false)
    (hConv : ConvergedMaskOk st.active memberMask) :
    let stOut := execStmt st (.voteBallot dst memberMask pred)
    let expected := Int.ofNat (ballotEval st.active memberMask (fun l => (st.lanes l).preds pred)).toNat
    stOut.faulted = false ∧
    (∀ l : Lane, laneActive st.active l = true → (stOut.lanes l).regs dst = expected) ∧
    (∀ l1 l2 : Lane, laneActive st.active l1 = true → laneActive st.active l2 = true →
      (stOut.lanes l1).regs dst = (stOut.lanes l2).regs dst) ∧
    (∀ l : Lane, laneActive st.active l = false → stOut.lanes l = st.lanes l) := by
  have hChk : checkConvergedMask st.active memberMask = true :=
    (checkConvergedMask_eq_true_iff _ _).mpr hConv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [execStmt, hChk, hNoFault]
  · intro l hl
    simp [execStmt, hChk, hl, LaneState.setReg]
  · intro l1 l2 hl1 hl2
    simp [execStmt, hChk, hl1, hl2, LaneState.setReg]
  · intro l hl
    exact execStmt_inactive_unchanged st (.voteBallot dst memberMask pred) l hl

/-! ## Section 6: `shfl.sync.bfly.b32` Soundness & 5-Stage Warp Butterfly Reduction -/

/-- A commutative associative monoid `(α, op, zero)` for warp-wide butterfly reductions. -/
structure CommAssocMonoid (α : Type u) where
  op       : α → α → α
  zero     : α
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)
  op_comm  : ∀ a b : α, op a b = op b a
  zero_op  : ∀ a : α, op zero a = a

/-- Left-associated fold over `[base, base + n)` using binary operation `op`. -/
def foldRange {α : Type u} (op : α → α → α) (zero : α) : Nat → Nat → (Nat → α) → α
  | _, 0, _ => zero
  | base, n + 1, f => op (foldRange op zero base n f) (f (base + n))

theorem foldRange_split {α : Type u} (M : CommAssocMonoid α)
    (base m n : Nat) (f : Nat → α) :
    foldRange M.op M.zero base (m + n) f =
      M.op (foldRange M.op M.zero base m f) (foldRange M.op M.zero (base + m) n f) := by
  induction n with
  | zero =>
      simp only [Nat.add_zero, foldRange]
      rw [M.op_comm, M.zero_op]
  | succ k ih =>
      rw [← Nat.add_assoc, foldRange, ih, foldRange, M.op_assoc, Nat.add_assoc]

theorem foldRange_congr {α : Type u} (op : α → α → α) (zero : α)
    (base n : Nat) (f g : Nat → α)
    (h : ∀ i, i < n → f (base + i) = g (base + i)) :
    foldRange op zero base n f = foldRange op zero base n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [foldRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Single-stage butterfly XOR combine on `Fin 32` lane values:
    `val'[l] = op (val[l]) (val[l ^^^ 2^s])`. -/
def bflyStage {α : Type u} (op : α → α → α) (s : Nat) (hs : 2 ^ s < WARP_SIZE)
    (vals : Lane → α) : Lane → α :=
  fun l => op (vals l) (vals (laneXor l ⟨2 ^ s, hs⟩))

/-- Full 5-stage CUDA PTX `shfl.sync.bfly` warp reduction across strides `1, 2, 4, 8, 16`. -/
def bflyReduce5Up {α : Type u} (op : α → α → α) (vals : Lane → α) : Lane → α :=
  let v1 := bflyStage op 0 (by decide) vals
  let v2 := bflyStage op 1 (by decide) v1
  let v3 := bflyStage op 2 (by decide) v2
  let v4 := bflyStage op 3 (by decide) v3
  bflyStage op 4 (by decide) v4

/-- Standard CUDA PTX top-down 5-stage butterfly reduction across strides `16, 8, 4, 2, 1`. -/
def bflyReduce5Down {α : Type u} (op : α → α → α) (vals : Lane → α) : Lane → α :=
  let v1 := bflyStage op 4 (by decide) vals
  let v2 := bflyStage op 3 (by decide) v1
  let v3 := bflyStage op 2 (by decide) v2
  let v4 := bflyStage op 1 (by decide) v3
  bflyStage op 0 (by decide) v4

/-- Aligned block base for lane `l` at butterfly stage `k`: `(l / 2^k) * 2^k`. -/
def blockBase (l : Nat) (k : Nat) : Nat :=
  (l / 2 ^ k) * 2 ^ k

/-- Helper: `bflyStage` commutes with another `bflyStage` for any `CommAssocMonoid`. -/
theorem bflyStage_comm {α : Type u} (M : CommAssocMonoid α)
    (s1 s2 : Nat) (hs1 : 2 ^ s1 < WARP_SIZE) (hs2 : 2 ^ s2 < WARP_SIZE)
    (vals : Lane → α) :
    bflyStage M.op s1 hs1 (bflyStage M.op s2 hs2 vals) =
      bflyStage M.op s2 hs2 (bflyStage M.op s1 hs1 vals) := by
  funext l
  simp only [bflyStage]
  have hXorComm : laneXor (laneXor l ⟨2 ^ s1, hs1⟩) ⟨2 ^ s2, hs2⟩ =
      laneXor (laneXor l ⟨2 ^ s2, hs2⟩) ⟨2 ^ s1, hs1⟩ := by
    apply Fin.ext
    simp only [laneXor]
    rw [Nat.xor_assoc, Nat.xor_comm (2 ^ s1) (2 ^ s2), ← Nat.xor_assoc]
  rw [hXorComm]
  rw [M.op_assoc, ← M.op_assoc (vals (laneXor l ⟨2 ^ s2, hs2⟩)),
      M.op_comm (vals (laneXor l ⟨2 ^ s2, hs2⟩)) (vals (laneXor l ⟨2 ^ s1, hs1⟩)),
      M.op_assoc, ← M.op_assoc]

/-- The top-down (`16, 8, 4, 2, 1`) and bottom-up (`1, 2, 4, 8, 16`) 5-stage butterfly
    reductions produce the exact same result on every lane for any `CommAssocMonoid`. -/
theorem bflyReduce5Down_eq_bflyReduce5Up {α : Type u} (M : CommAssocMonoid α) (vals : Lane → α) :
    bflyReduce5Down M.op vals = bflyReduce5Up M.op vals := by
  simp only [bflyReduce5Down, bflyReduce5Up]
  rw [bflyStage_comm M 0 1, bflyStage_comm M 0 2, bflyStage_comm M 0 3, bflyStage_comm M 0 4]
  rw [bflyStage_comm M 1 2, bflyStage_comm M 1 3, bflyStage_comm M 1 4]
  rw [bflyStage_comm M 2 3, bflyStage_comm M 2 4]
  rw [bflyStage_comm M 3 4]

/-- Key bit-arithmetic lemma for butterfly block doubling:
    In block `[B, B + 2^(k+1))` where `B = blockBase l (k+1)`, one of `blockBase l k` and
    `blockBase (l ^^^ 2^k) k` is `B` and the other is `B + 2^k`. -/
theorem blockBase_xor_pair_fin5 :
    ∀ (l : Lane) (k : Fin 5),
      let d : Fin WARP_SIZE := ⟨2 ^ k.val, by
        have : 2 ^ k.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ k.isLt)
        exact Nat.lt_of_le_of_lt this (by decide)⟩
      let B := blockBase l.val (k.val + 1)
      (blockBase l.val k.val = B ∧ blockBase (laneXor l d).val k.val = B + 2 ^ k.val) ∨
      (blockBase l.val k.val = B + 2 ^ k.val ∧ blockBase (laneXor l d).val k.val = B) := by
  decide

theorem blockBase_xor_pair (l : Lane) (k : Nat) (hk : k < 5) (hs : 2 ^ k < WARP_SIZE) :
    let d : Fin WARP_SIZE := ⟨2 ^ k, hs⟩
    let B := blockBase l.val (k + 1)
    (blockBase l.val k = B ∧ blockBase (laneXor l d).val k = B + 2 ^ k) ∨
    (blockBase l.val k = B + 2 ^ k ∧ blockBase (laneXor l d).val k = B) := by
  exact blockBase_xor_pair_fin5 l ⟨k, hk⟩

/-- Lift a `Lane → α` function to `Nat → α` with default `zero` for out-of-range indices. -/
def liftLaneFn {α : Type u} (zero : α) (vals : Lane → α) (i : Nat) : α :=
  if h : i < WARP_SIZE then vals ⟨i, h⟩ else zero

/-- Helper: after stage `k`, if every lane holds the fold of its aligned `2^k`-block,
    then applying `bflyStage op k` makes every lane hold the fold of its aligned `2^(k+1)`-block. -/
theorem bflyStage_doubles_block {α : Type u} (M : CommAssocMonoid α)
    (k : Nat) (hk : k < 5)
    (hs : 2 ^ k < WARP_SIZE)
    (vals cur : Lane → α)
    (hInv : ∀ l : Lane, cur l = foldRange M.op M.zero (blockBase l.val k) (2 ^ k) (liftLaneFn M.zero vals)) :
    ∀ l : Lane,
      bflyStage M.op k hs cur l =
        foldRange M.op M.zero (blockBase l.val (k + 1)) (2 ^ (k + 1)) (liftLaneFn M.zero vals) := by
  intro l
  simp only [bflyStage]
  rw [hInv l, hInv (laneXor l ⟨2 ^ k, hs⟩)]
  have hPair := blockBase_xor_pair l k hk hs
  have hPow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_two]
  rw [hPow, foldRange_split M (blockBase l.val (k + 1)) (2 ^ k) (2 ^ k)]
  rcases hPair with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · rw [hL, hR]
  · rw [hL, hR, M.op_comm]

/-- **5-Stage Warp Butterfly Reduction Exactness (Bottom-Up `1, 2, 4, 8, 16`)**:
    For ANY `CommAssocMonoid α` and ANY 32-lane input `vals : Lane → α`,
    after 5 butterfly stages EVERY lane `l : Fin 32` holds the exact full-warp reduction
    `foldRange M.op M.zero 0 32 (liftLaneFn M.zero vals)`. -/
theorem bflyReduce5Up_sound {α : Type u} (M : CommAssocMonoid α) (vals : Lane → α) (l : Lane) :
    bflyReduce5Up M.op vals l = foldRange M.op M.zero 0 WARP_SIZE (liftLaneFn M.zero vals) := by
  have h0 : ∀ x : Lane,
      vals x = foldRange M.op M.zero (blockBase x.val 0) (2 ^ 0) (liftLaneFn M.zero vals) := by
    intro x
    simp [blockBase, foldRange, M.zero_op, liftLaneFn, x.isLt]
  have h1 := bflyStage_doubles_block M 0 (by decide) (by decide) vals vals h0
  have h2 := bflyStage_doubles_block M 1 (by decide) (by decide) vals _ h1
  have h3 := bflyStage_doubles_block M 2 (by decide) (by decide) vals _ h2
  have h4 := bflyStage_doubles_block M 3 (by decide) (by decide) vals _ h3
  have h5 := bflyStage_doubles_block M 4 (by decide) (by decide) vals _ h4
  have hBase5 : blockBase l.val 5 = 0 := by
    have : l.val / 32 = 0 := Nat.div_eq_of_lt l.isLt
    simp [blockBase, this]
  simpa [bflyReduce5Up, hBase5] using h5 l

/-- **5-Stage Warp Butterfly Reduction Exactness (Top-Down `16, 8, 4, 2, 1`)**:
    Standard CUDA PTX descending-offset butterfly (`16 → 8 → 4 → 2 → 1`) produces the exact
    full-warp reduction on EVERY lane `l : Fin 32` for ANY `CommAssocMonoid α`. -/
theorem bflyReduce5Down_sound {α : Type u} (M : CommAssocMonoid α) (vals : Lane → α) (l : Lane) :
    bflyReduce5Down M.op vals l = foldRange M.op M.zero 0 WARP_SIZE (liftLaneFn M.zero vals) := by
  rw [bflyReduce5Down_eq_bflyReduce5Up M vals]
  exact bflyReduce5Up_sound M vals l

/-- Exact `Int` addition commutative associative monoid. -/
def intAddMonoid : CommAssocMonoid Int where
  op := Int.add
  zero := 0
  op_assoc := Int.add_assoc
  op_comm := Int.add_comm
  zero_op := Int.zero_add

/-- Concrete PTX instruction sequence for one butterfly-add reduction stage:
    `shfl.sync.bfly.b32 tmp, acc, delta, 0xFFFFFFFF; add.s32 acc, acc, tmp`. -/
def ptxBflyAddStage (acc tmp : Reg) (delta : Fin WARP_SIZE) (memberMask : WarpMask) : PtxStmt :=
  .seq
    (.shflBfly tmp acc delta memberMask)
    (.assign acc (fun ls => ls.regs acc + ls.regs tmp))

theorem execStmt_seq (st : WarpState) (s1 s2 : PtxStmt) :
    execStmt st (.seq s1 s2) = execStmt (execStmt st s1) s2 := rfl

/-- Concrete 5-stage CUDA PTX full-warp butterfly-add reduction program (`16, 8, 4, 2, 1`). -/
def ptxWarpBflyAdd5 (acc tmp : Reg) : PtxStmt :=
  .seq (ptxBflyAddStage acc tmp ⟨2 ^ 4, by decide⟩ fullMask)
  (.seq (ptxBflyAddStage acc tmp ⟨2 ^ 3, by decide⟩ fullMask)
  (.seq (ptxBflyAddStage acc tmp ⟨2 ^ 2, by decide⟩ fullMask)
  (.seq (ptxBflyAddStage acc tmp ⟨2 ^ 1, by decide⟩ fullMask)
        (ptxBflyAddStage acc tmp ⟨2 ^ 0, by decide⟩ fullMask))))

/-- One PTX `ptxBflyAddStage` on a full, non-faulted warp executes without faulting and
    computes `bflyStage Int.add s` on register `acc` (when `tmp ≠ acc`). -/
theorem exec_ptxBflyAddStage_full (st : WarpState) (acc tmp : Reg) (hNe : tmp ≠ acc)
    (s : Nat) (hs : 2 ^ s < WARP_SIZE)
    (hAct : st.active = fullMask) (hFault : st.faulted = false) :
    let stOut := execStmt st (ptxBflyAddStage acc tmp ⟨2 ^ s, hs⟩ fullMask)
    stOut.active = fullMask ∧
    stOut.faulted = false ∧
    (∀ l : Lane, (stOut.lanes l).regs acc =
      bflyStage Int.add s hs (fun x => (st.lanes x).regs acc) l) := by
  have hConvFull : checkConvergedMask fullMask fullMask = true := by decide
  have hClos : checkBflyClosure fullMask ⟨2 ^ s, hs⟩ = true :=
    (checkBflyClosure_eq_true_iff _ _).mpr (bflyClosure_fullMask _)
  refine ⟨?_, ?_, ?_⟩
  · rw [execStmt_restores_active_mask, hAct]
  · simp [ptxBflyAddStage, execStmt, hAct, hConvFull, hClos, hFault]
  · intro l
    have hAccNe : acc ≠ tmp := fun h => hNe h.symm
    simp [ptxBflyAddStage, execStmt, hAct, hConvFull, hClos, laneActive_fullMask,
          LaneState.setReg, hAccNe, bflyStage]

/-- **End-to-End Post-Reconvergence 5-Stage PTX Butterfly Reduction Soundness**:
    Starting from a full warp (`st.active = fullMask`, `st.faulted = false`), executing ANY
    fault-free divergent `branch pred sThen sElse` followed by `ptxWarpBflyAdd5 acc tmp`
    (with `tmp ≠ acc`) reconverges to `fullMask`, executes all 5 `shfl.sync.bfly` stages
    without faulting, and stores the exact 32-lane sum of the post-branch `acc` values
    into `acc` on EVERY lane `l : Fin 32`. -/
theorem post_branch_reconverge_bfly5_sound
    (st : WarpState) (pred : PredReg) (sThen sElse : PtxStmt) (acc tmp : Reg)
    (hNe : tmp ≠ acc)
    (hAct : st.active = fullMask)
    (hBranchOk : (execStmt st (.branch pred sThen sElse)).faulted = false) :
    let stBranch := execStmt st (.branch pred sThen sElse)
    let stFinal := execStmt st (.seq (.branch pred sThen sElse) (ptxWarpBflyAdd5 acc tmp))
    stFinal.active = fullMask ∧
    stFinal.faulted = false ∧
    ∀ l : Lane,
      (stFinal.lanes l).regs acc =
        foldRange Int.add 0 0 WARP_SIZE (liftLaneFn 0 (fun x => (stBranch.lanes x).regs acc)) := by
  intro stBranch stFinal
  have hActB : stBranch.active = fullMask := by
    rw [execStmt_restores_active_mask, hAct]
  have hS1 := exec_ptxBflyAddStage_full stBranch acc tmp hNe 4 (by decide) hActB hBranchOk
  let st1 := execStmt stBranch (ptxBflyAddStage acc tmp ⟨2 ^ 4, by decide⟩ fullMask)
  have hS2 := exec_ptxBflyAddStage_full st1 acc tmp hNe 3 (by decide) hS1.1 hS1.2.1
  let st2 := execStmt st1 (ptxBflyAddStage acc tmp ⟨2 ^ 3, by decide⟩ fullMask)
  have hS3 := exec_ptxBflyAddStage_full st2 acc tmp hNe 2 (by decide) hS2.1 hS2.2.1
  let st3 := execStmt st2 (ptxBflyAddStage acc tmp ⟨2 ^ 2, by decide⟩ fullMask)
  have hS4 := exec_ptxBflyAddStage_full st3 acc tmp hNe 1 (by decide) hS3.1 hS3.2.1
  let st4 := execStmt st3 (ptxBflyAddStage acc tmp ⟨2 ^ 1, by decide⟩ fullMask)
  have hS5 := exec_ptxBflyAddStage_full st4 acc tmp hNe 0 (by decide) hS4.1 hS4.2.1
  have hFinalEq : stFinal = execStmt st4 (ptxBflyAddStage acc tmp ⟨2 ^ 0, by decide⟩ fullMask) := by
    simp only [stFinal, st4, st3, st2, st1, stBranch, ptxWarpBflyAdd5, execStmt_seq]
  rw [hFinalEq]
  refine ⟨hS5.1, hS5.2.1, ?_⟩
  intro l
  have hFun1 : (fun x => (st1.lanes x).regs acc) = bflyStage Int.add 4 (by decide) (fun x => (stBranch.lanes x).regs acc) :=
    funext hS1.2.2
  have hFun2 : (fun x => (st2.lanes x).regs acc) = bflyStage Int.add 3 (by decide) (fun x => (st1.lanes x).regs acc) :=
    funext hS2.2.2
  have hFun3 : (fun x => (st3.lanes x).regs acc) = bflyStage Int.add 2 (by decide) (fun x => (st2.lanes x).regs acc) :=
    funext hS3.2.2
  have hFun4 : (fun x => (st4.lanes x).regs acc) = bflyStage Int.add 1 (by decide) (fun x => (st3.lanes x).regs acc) :=
    funext hS4.2.2
  have hVal5 : ((execStmt st4 (ptxBflyAddStage acc tmp ⟨2 ^ 0, by decide⟩ fullMask)).lanes l).regs acc =
      bflyReduce5Down Int.add (fun x => (stBranch.lanes x).regs acc) l := by
    rw [hS5.2.2 l, hFun4, hFun3, hFun2, hFun1]
    rfl
  rw [hVal5]
  exact bflyReduce5Down_sound intAddMonoid (fun x => (stBranch.lanes x).regs acc) l

/-! ## Section 7: Master Soundness Theorem -/

/-- **Master Soundness Theorem**:
    Unifies all pillars of CUDA PTX predicated branch warp reconvergence and
    `shfl.sync.bfly` active-mask ballot soundness:
    1. Exact predicate mask partitioning & structured active-mask / stack restoration.
    2. Hardware predication `@%p` vs. divergent branch IPDOM reconvergence equivalence.
    3. `vote.sync.ballot.b32` submask containment, `activemask.b32` identity, and
       warp-uniformity across all active lanes.
    4. `shfl.sync.bfly.b32` XOR bijection, full-warp & aligned sub-warp partner closure,
       and exact 5-stage post-reconvergence warp butterfly reduction. -/
theorem cuda_ptx_warp_divergence_reconverge_master_sound :
    (∀ (m : WarpMask) (p : Lane → Bool),
      maskPartition m (m &&& maskOfPred p) (m &&& ~~~(maskOfPred p))) ∧
    (∀ (st : WarpState) (s : PtxStmt),
      (execStmt st s).active = st.active ∧ (execStmt st s).reconvStack = st.reconvStack) ∧
    (∀ (st : WarpState) (pred : PredReg) (body : PtxStmt),
      execStmt st (.predExec pred false body) = execStmt st (.branch pred body .nop)) ∧
    (∀ (active : WarpMask) (p : Lane → Bool),
      ballotEval active active (fun _ => true) = active ∧
      maskPartition active (ballotEval active active p) (ballotEval active active (fun l => !(p l)))) ∧
    (∀ (delta : Fin WARP_SIZE),
      IsBijective (fun l : Lane => laneXor l delta) ∧ BflyClosureOk fullMask delta) ∧
    (∀ (st : WarpState) (pred : PredReg) (sThen sElse : PtxStmt) (acc tmp : Reg),
      tmp ≠ acc → st.active = fullMask →
      (execStmt st (.branch pred sThen sElse)).faulted = false →
      let stBranch := execStmt st (.branch pred sThen sElse)
      let stFinal := execStmt st (.seq (.branch pred sThen sElse) (ptxWarpBflyAdd5 acc tmp))
      stFinal.active = fullMask ∧ stFinal.faulted = false ∧
      ∀ l : Lane, (stFinal.lanes l).regs acc =
        foldRange Int.add 0 0 WARP_SIZE (liftLaneFn 0 (fun x => (stBranch.lanes x).regs acc))) := by
  refine ⟨predSplit_partition,
          fun st s => ⟨execStmt_restores_active_mask st s, execStmt_restores_reconv_stack st s⟩,
          predExec_eq_branch_nop,
          fun active p => ⟨ballot_true_eq_active active, ballot_partition_complement active p⟩,
          fun delta => ⟨laneXor_bijective delta, bflyClosure_fullMask delta⟩,
          fun st pred sThen sElse acc tmp hNe hAct hOk =>
            post_branch_reconverge_bfly5_sound st pred sThen sElse acc tmp hNe hAct hOk⟩

/-! ## Section 8: Constructive Negative-Control Counterexamples & Refutations (CE1–CE5) -/

/-- Helper warp mask with even lanes active (`0x55555555`). -/
def evenMask : WarpMask :=
  maskOfPred fun l => decide (l.val % 2 = 0)

def sampleWarp (act : WarpMask) : WarpState where
  lanes := fun l =>
    { regs := fun r => if r = 0 then Int.ofNat l.val else 0
      preds := fun p => if p = 0 then decide (l.val % 2 = 0) else false }
  active := act
  reconvStack := []
  faulted := false

/-- **CE1 (Diverged `fullMask` Shuffle Faults Under Volta+ ITS)**:
    Invoking `shfl.sync.bfly` with `memberMask = fullMask` while the warp is diverged
    (`active = evenMask`) violates `ConvergedMaskOk` and sets `faulted = true`. -/
theorem ce1_diverged_fullmask_shfl_faults :
    let st := sampleWarp evenMask
    ¬ ConvergedMaskOk st.active fullMask ∧
    (execStmt st (.shflBfly 1 0 ⟨1, by decide⟩ fullMask)).faulted = true := by
  constructor
  · intro hEq
    have hBit := congrArg (fun m => laneActive m ⟨1, by decide⟩) hEq
    simp [sampleWarp, evenMask, laneActive_maskOfPred, laneActive_fullMask] at hBit
  · decide

/-- **CE2 (Unclosed Partial-Mask Butterfly Reads Inactive Partner)**:
    Even if `memberMask = active = evenMask` (satisfying `ConvergedMaskOk`), invoking
    `shfl.sync.bfly` with `xorMask = 1` violates `BflyClosureOk` because lane `0` is active
    while its XOR partner `0 ^^^ 1 = 1` is inactive — causing `execStmt` to fault. -/
theorem ce2_unclosed_partial_mask_bfly_reads_inactive :
    let st := sampleWarp evenMask
    ConvergedMaskOk st.active evenMask ∧
    ¬ BflyClosureOk evenMask ⟨1, by decide⟩ ∧
    (execStmt st (.shflBfly 1 0 ⟨1, by decide⟩ evenMask)).faulted = true := by
  refine ⟨rfl, ?_, by decide⟩
  intro hClos
  have h0 : laneActive evenMask ⟨0, by decide⟩ = true := by decide
  have h1 := hClos ⟨0, by decide⟩ h0
  have hFalse : laneActive evenMask (laneXor ⟨0, by decide⟩ ⟨1, by decide⟩) = false := by decide
  exact Bool.noConfusion (h1.symm.trans hFalse)

/-- **CE3 (Stale Ballot `memberMask` Faults & Drops Active Lanes)**:
    Passing a mismatched `memberMask = fullMask` to `vote.sync.ballot.b32` on a diverged
    warp (`active = evenMask`) faults, and passing a narrow mask (`maskOfPred (l == 0)`)
    drops active true-predicate lane `2` compared to the true active ballot. -/
theorem ce3_stale_ballot_mask_mismatch :
    let st := sampleWarp evenMask
    let narrowMask : WarpMask := maskOfPred fun l => decide (l.val = 0)
    (execStmt st (.voteBallot 1 fullMask 0)).faulted = true ∧
    ballotEval evenMask narrowMask (fun l => (st.lanes l).preds 0) ≠
      ballotEval evenMask evenMask (fun l => (st.lanes l).preds 0) := by
  constructor
  · decide
  · intro hEq
    have h2 := congrArg (fun m => laneActive m ⟨2, by decide⟩) hEq
    revert h2
    decide

/-- **CE4 (Skipped Reconvergence Corrupts Post-Branch Reduction)**:
    If reconvergence is skipped after a divergent branch where `then` sets `reg 0 = 1`
    on even lanes and `else` sets `reg 0 = 1` on odd lanes, the true post-reconvergence
    32-lane sum is `32`, whereas summing only the diverged `evenMask` lanes yields `16 ≠ 32`. -/
theorem ce4_skipped_reconvergence_corrupts_post_branch_sum :
    let fullVals : Lane → Int := fun _ => 1
    let divergedVals : Lane → Int := fun l => if laneActive evenMask l then 1 else 0
    let fullSum := foldRange Int.add 0 0 WARP_SIZE (liftLaneFn 0 fullVals)
    let divergedSum := foldRange Int.add 0 0 WARP_SIZE (liftLaneFn 0 divergedVals)
    fullSum = 32 ∧ divergedSum = 16 ∧ fullSum ≠ divergedSum := by
  decide

/-- **CE5 (Wrong Predicate Polarity Breaks If-Conversion Equivalence)**:
    Lowering `branch 0 (assign 1 (fun _ => 7)) nop` to negated hardware predication
    `@!%p0` (`predExec 0 true ...`) instead of `@%p0` (`predExec 0 false ...`) yields
    `reg 1 = 0` on lane `0` instead of `7`, refuting polarity-buggy if-conversion. -/
theorem ce5_wrong_pred_polarity_breaks_if_conversion :
    let st := sampleWarp fullMask
    let body := PtxStmt.assign 1 (fun _ => 7)
    let stBranch := execStmt st (.branch 0 body .nop)
    let stWrongPred := execStmt st (.predExec 0 true body)
    (stBranch.lanes ⟨0, by decide⟩).regs 1 = 7 ∧
    (stWrongPred.lanes ⟨0, by decide⟩).regs 1 = 0 ∧
    (stBranch.lanes ⟨0, by decide⟩).regs 1 ≠ (stWrongPred.lanes ⟨0, by decide⟩).regs 1 := by
  decide

end ZedVerify.CudaPtxWarpDivergenceReconvergeSound

#print axioms ZedVerify.CudaPtxWarpDivergenceReconvergeSound.cuda_ptx_warp_divergence_reconverge_master_sound
