/-
  Wave 63 — FTLC A7 Live-Interval Move Coalescing & A9 Bitfield Shift-Mask Folding Soundness
  (`verify/lean/FtlcA7A9LiveIntervalCoalesceAndBitfieldSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized, zero-trust Lean 4.36 formal soundness proof covering
  two core FTLC optimization and lowering passes in the Zed self-hosted compiler:

    Part I — FTLC A7 Live-Interval Move Coalescing Soundness:
      1. SSA / Low-ZIR program model (`LowZirProg`, `IrInstr`, `IrOp`) with
         64-bit word registers (`Word := BitVec 64`), explicit `mov` copies,
         arithmetic/bitwise/bitfield ops, observable `call` (with arbitrary
         caller-saved register clobbering) and `ret` trace events, plus
         `@cryptosafe` and `#secret` taint tracking.
      2. Inter-instruction live-interval geometry (`LiveInterval := [startPt, endPt)`),
         exact overlap characterization (`intervalsOverlap_iff_exists_common`),
         adjacent copy non-interference (`[s, k+1)` vs `[k+1, e)`), merged
         interval union properties (`mergeIntervals`), and call-crossing predicates.
      3. Sound liveness invariants (`SoundLiveness`), including operand liveness
         before use, live-through continuity across non-defining steps, and
         Wimmer–Franz dead-def interference (`(iv dst).contains (k + 1) = true`),
         paired with physical register allocation validity (`ValidAlloc`) covering
         pairwise non-interference, call-clobber safety (live-across-call values
         placed in callee-saved registers), and reserved-register exclusion
         (`rsp`, `rbp`, `x18`).
      4. Lock-step simulation between virtual-register SSA/Low-ZIR execution
         (`execProg`) and physical-register execution (`execPhysProg`), proving
         exact observable trace equality and live-register state agreement at
         every program point.
      5. Fail-closed FTLC A7 move coalescing gate (`canCoalesceMove`), single-move
         coalescing (`rebindVReg`), iterative worklist coalescing (`coalescePass`),
         and coalesced self-move erasure (`elimCoalescedMoves`), proving:
           - Preservation of `ValidAlloc` across single and iterated coalescing,
           - Exact SSA/Low-ZIR execution trace preservation before and after
             self-move elimination (`mov r, r ↦ nop`),
           - Exact move-count accounting (`totalMoves = coalescedMoves + emittedMoves`)
             and monotonic reduction of emitted `mov` instructions,
           - Strict `@cryptosafe` and `#secret` fail-closed preservation.
      6. Multi-block CFG phi-edge / loop-backedge coalescing extension (`ParallelCopy`),
         proving non-interfering phi-copy coalescing preserves simultaneous
         parallel-copy semantics.

    Part II — FTLC A9 Bitfield Shift-Mask Folding Soundness (64-Bit Words):
      7. Bit-exact `BitVec 64` specifications of canonical bitfield operations:
         `lowMask`, `ubfx64`, `sbfx64`, `ubfiz64`, `bfi64`, and `bfxil64`, with
         exact `getLsbD` bit-level characterizations for all bit positions `i < 64`.
      8. Bit-exact soundness theorems for every FTLC A9 shift-mask and bitfield fold:
           - `(x >>> s) &&& lowMask w = ubfx64 x s (min w (64 - s))`
           - `(x &&& m) >>> s = ubfx64 x s w` (when `m >>> s = lowMask w`)
           - `(x <<< kl) >>> kr = ubfx64 x (kr - kl) (64 - kr)` (`kl ≤ kr < 64`)
           - `(x <<< kl) >>> kr = ubfiz64 x (kl - kr) (64 - kl)` (`kr ≤ kl < 64`)
           - `(x <<< kl).sshiftRight kr = sbfx64 x (kr - kl) (64 - kr)` (`kl ≤ kr < 64`)
           - `x &&& lowMask w = ubfx64 x 0 w` (low-mask zero-extension)
           - `(x &&& lowMask w) <<< lsb = ubfiz64 x lsb w`
           - `(x <<< lsb) &&& (lowMask w <<< lsb) = ubfiz64 x lsb w`
           - Field-extract/insert algebraic laws: round-trip `ubfx(bfi(dst, src))`,
             disjoint extract-after-insert preservation, overwrite absorption,
             disjoint insert commutativity, zero-base `bfi = ubfiz`, identity
             re-insertion `bfi(x, ubfx(x)) = x`, nested `ubfx(ubfx)` collapse,
             and shift-shift composition (`shl+shl`, `ushr+ushr`, `sshr+sshr`).
      9. Verified mask-width recognizer (`lowMaskWidth?`), bottom-up expression
         folder (`foldBfExpr`), and Low-ZIR basic-block peephole pass (`foldA9Prog`),
         with exact semantic preservation and `@cryptosafe` / `#secret` fail-closed
         identity guarantees.
     10. End-to-end combined FTLC A9 + A7 pipeline composition theorem: running A9
         bitfield folding followed by A7 live-interval move coalescing and
         self-move elimination preserves exact SSA/Low-ZIR execution traces.
     11. Twelve concrete, mechanized counterexample refutations (proved purely in
         Lean 4 `Init` without `native_decide`) showing why every guard in A7
         and A9 is necessary.

  Aligned with the Zed compiler architecture in:
    - `zed/backend/abi/regalloc_coalesce.zed`
    - `zed/backend/x64_full/copy_coalesce.zed`
    - `zed/backend/arm64_full/arm64_opt_bitfield.zed` &
      `zed/backend/arm64_full/arm64_opt_bitfield_helpers.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.FtlcA7A9LiveIntervalCoalesceAndBitfieldSound

/-! ## 1. Core Identifiers, 64-Bit Machine Words & Bit-Level Foundations -/

/-- 64-bit architectural machine word. -/
abbrev Word := BitVec 64

/-- SSA / Low-ZIR virtual register identifier. -/
abbrev VReg := Nat

/-- Architectural physical register identifier. -/
abbrev PReg := Nat

/-- Inter-instruction linearized program point (`0` = entry, `k` = before instr `k`,
    `k + 1` = after instr `k`). -/
abbrev ProgPt := Nat

/-- Contiguous low-bit mask of width `w`: bits `[0, min(w, 64))` are `1`,
    all higher bits are `0`. -/
def lowMask (w : Nat) : Word :=
  BitVec.ofNat 64 (2 ^ w - 1)

/-- Unsigned bitfield extract: shifts `x` right by `lsb` and masks to `width` low bits. -/
def ubfx64 (x : Word) (lsb width : Nat) : Word :=
  (x >>> lsb) &&& lowMask width

/-- Signed bitfield extract: extracts `[lsb, lsb + width)` and sign-extends bit
    `lsb + width - 1` across all upper bits. Well-defined for `1 ≤ width` and
    `lsb + width ≤ 64`. -/
def sbfx64 (x : Word) (lsb width : Nat) : Word :=
  (x <<< (64 - (lsb + width))).sshiftRight (64 - width)

/-- Unsigned bitfield insert-in-zero: masks `x` to `width` low bits and shifts
    left into `[lsb, lsb + width)`. -/
def ubfiz64 (x : Word) (lsb width : Nat) : Word :=
  (x &&& lowMask width) <<< lsb

/-- Bitfield insert (`BFI`): replaces bits `[lsb, lsb + width)` of `dst` with
    the low `width` bits of `src`, preserving all other bits of `dst`. -/
def bfi64 (dst src : Word) (lsb width : Nat) : Word :=
  (dst &&& ~~~(lowMask width <<< lsb)) ||| ((src &&& lowMask width) <<< lsb)

/-- Bitfield extract-and-insert-low (`BFXIL`): replaces the low `width` bits of
    `dst` with bits `[lsb, lsb + width)` of `src`. -/
def bfxil64 (dst src : Word) (lsb width : Nat) : Word :=
  (dst &&& ~~~(lowMask width)) ||| ubfx64 src lsb width

/-- Exact bit-level characterization of `lowMask w`. -/
theorem lowMask_getLsbD (w i : Nat) (hi : i < 64) :
    (lowMask w).getLsbD i = decide (i < w) := by
  simp only [lowMask, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi,
             decide_true, Bool.true_and]

theorem lowMask_zero : lowMask 0 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lowMask_getLsbD 0 i hi, BitVec.getLsbD_zero]
  simp

theorem lowMask_64 : lowMask 64 = BitVec.allOnes 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lowMask_getLsbD 64 i hi, BitVec.getLsbD_allOnes]

theorem lowMask_ge_64 (w : Nat) (hw : 64 ≤ w) : lowMask w = BitVec.allOnes 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hiw : i < w := Nat.lt_of_lt_of_le hi hw
  rw [lowMask_getLsbD w i hi, BitVec.getLsbD_allOnes]
  simp [hi, hiw]

theorem lowMask_eq_shl_sub_one (w : Nat) (hw : w < 64) :
    lowMask w = (1#64 <<< w) - 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hw
  have h1 : (1#64 <<< w).toNat = 2 ^ w := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  simp only [lowMask, BitVec.toNat_ofNat, BitVec.toNat_sub, h1, BitVec.toNat_ofNat]
  have hsub : 2 ^ w - 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hsub]
  have h1mod : 1 % 2 ^ 64 = 1 := by decide
  rw [h1mod]
  have hmod : (2 ^ 64 - 1 + 2 ^ w) % 2 ^ 64 = 2 ^ w - 1 := by
    have hsplit : 2 ^ 64 - 1 + 2 ^ w = 2 ^ 64 + (2 ^ w - 1) := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
  exact hmod.symm

/-- `BitVec.getLsbD` returns `false` for indices `≥ 64`. -/
theorem word_getLsbD_ge (x : Word) (i : Nat) (hi : 64 ≤ i) :
    x.getLsbD i = false :=
  BitVec.getLsbD_of_ge x i hi

/-- `BitVec.msb` on a 64-bit word is bit 63. -/
theorem word_msb_eq_getLsbD_63 (x : Word) : x.msb = x.getLsbD 63 := by
  simp [BitVec.msb_eq_getLsbD_last]

/-- Exact bit-level characterization of `ubfx64`. -/
theorem ubfx64_getLsbD (x : Word) (lsb width i : Nat) (hi : i < 64) :
    (ubfx64 x lsb width).getLsbD i = (x.getLsbD (lsb + i) && decide (i < width)) := by
  simp only [ubfx64, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, lowMask_getLsbD width i hi]

/-- Exact bit-level characterization of `ubfiz64`. -/
theorem ubfiz64_getLsbD (x : Word) (lsb width i : Nat) (hi : i < 64) :
    (ubfiz64 x lsb width).getLsbD i =
      (!decide (i < lsb) && (x.getLsbD (i - lsb) && decide (i - lsb < width))) := by
  have hi_sub : i - lsb < 64 := by omega
  simp only [ubfiz64, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
             lowMask_getLsbD width (i - lsb) hi_sub, hi, decide_true, Bool.true_and]

/-- Exact bit-level characterization of `sbfx64` for valid field bounds
    (`1 ≤ width`, `lsb + width ≤ 64`). -/
theorem sbfx64_getLsbD (x : Word) (lsb width i : Nat)
    (hw : 1 ≤ width) (hbound : lsb + width ≤ 64) (hi : i < 64) :
    (sbfx64 x lsb width).getLsbD i =
      if i < width then x.getLsbD (lsb + i) else x.getLsbD (lsb + width - 1) := by
  have hnotge : ¬ (64 ≤ i) := by omega
  simp only [sbfx64, BitVec.getLsbD_sshiftRight, hnotge,
             decide_false, Bool.not_false, Bool.true_and, word_msb_eq_getLsbD_63]
  by_cases hiw : i < width
  · have hlt : 64 - width + i < 64 := by omega
    have hnotlt : ¬ (64 - width + i < 64 - (lsb + width)) := by omega
    have hidx : 64 - width + i - (64 - (lsb + width)) = lsb + i := by omega
    simp only [hiw, ite_true, hlt, BitVec.getLsbD_shiftLeft, decide_true, Bool.true_and,
               hnotlt, decide_false, Bool.not_false, hidx]
  · have hge : ¬ (64 - width + i < 64) := by omega
    have h63lt : 63 < 64 := by omega
    have hnotlt63 : ¬ (63 < 64 - (lsb + width)) := by omega
    have hidx63 : 63 - (64 - (lsb + width)) = lsb + width - 1 := by omega
    simp only [hiw, ite_false, hge, BitVec.getLsbD_shiftLeft, h63lt, decide_true, Bool.true_and,
               hnotlt63, decide_false, Bool.not_false, hidx63]

/-- Exact bit-level characterization of `bfi64`. -/
theorem bfi64_getLsbD (dst src : Word) (lsb width i : Nat) (hi : i < 64) :
    (bfi64 dst src lsb width).getLsbD i =
      if lsb ≤ i ∧ i < lsb + width then src.getLsbD (i - lsb) else dst.getLsbD i := by
  have hi_sub : i - lsb < 64 := by omega
  simp only [bfi64, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_shiftLeft, lowMask_getLsbD width (i - lsb) hi_sub, hi,
             decide_true, Bool.true_and]
  by_cases h1 : lsb ≤ i
  · have hnotlt : ¬ (i < lsb) := by omega
    by_cases h2 : i < lsb + width
    · have hsub : i - lsb < width := by omega
      simp [h1, h2, hnotlt, hsub]
    · have hnsub : ¬ (i - lsb < width) := by omega
      simp [h1, h2, hnotlt, hnsub]
  · have hlt : i < lsb := by omega
    simp [h1, hlt]

/-- Exact bit-level characterization of `bfxil64`. -/
theorem bfxil64_getLsbD (dst src : Word) (lsb width i : Nat) (hi : i < 64) :
    (bfxil64 dst src lsb width).getLsbD i =
      if i < width then src.getLsbD (lsb + i) else dst.getLsbD i := by
  simp only [bfxil64, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             lowMask_getLsbD width i hi, ubfx64_getLsbD src lsb width i hi,
             hi, decide_true, Bool.true_and]
  by_cases hiw : i < width
  · simp [hiw]
  · simp [hiw]

/-! ## 2. Part I (FTLC A7): Low-ZIR / SSA Program Model & Exact Semantics -/

/-- Low-ZIR instruction opcodes covering register moves, ALU/bitwise ops,
    64-bit bitfield primitives, observable calls, returns, and no-ops. -/
inductive IrOp where
  | const (val : Word)
  | mov (src : VReg)
  | add (a b : VReg)
  | sub (a b : VReg)
  | mul (a b : VReg)
  | and (a b : VReg)
  | or (a b : VReg)
  | xor (a b : VReg)
  | shl (a : VReg) (s : Nat)
  | ushr (a : VReg) (s : Nat)
  | sshr (a : VReg) (s : Nat)
  | ubfx (a : VReg) (lsb width : Nat)
  | sbfx (a : VReg) (lsb width : Nat)
  | ubfiz (a : VReg) (lsb width : Nat)
  | bfi (dstVal srcVal : VReg) (lsb width : Nat)
  | call (callee : Nat) (arg : VReg)
  | ret (src : VReg)
  | nop
  deriving DecidableEq, Repr

/-- A single Low-ZIR instruction with destination virtual register and `#secret` taint bit. -/
structure IrInstr where
  dst : VReg
  op : IrOp
  secret : Bool := false
  deriving DecidableEq, Repr

/-- Returns the list of virtual registers read (used) by an `IrOp`. -/
def opUses : IrOp → List VReg
  | .const _ => []
  | .mov s => [s]
  | .add a b => [a, b]
  | .sub a b => [a, b]
  | .mul a b => [a, b]
  | .and a b => [a, b]
  | .or a b => [a, b]
  | .xor a b => [a, b]
  | .shl a _ => [a]
  | .ushr a _ => [a]
  | .sshr a _ => [a]
  | .ubfx a _ _ => [a]
  | .sbfx a _ _ => [a]
  | .ubfiz a _ _ => [a]
  | .bfi d s _ _ => [d, s]
  | .call _ arg => [arg]
  | .ret s => [s]
  | .nop => []

/-- Whether an `IrOp` writes a result into `ins.dst`. -/
def opWritesDst : IrOp → Bool
  | .ret _ => false
  | .nop => false
  | _ => true

/-- Whether an `IrOp` is a function call (which clobbers caller-saved registers). -/
def opIsCall : IrOp → Bool
  | .call _ _ => true
  | _ => false

/-- Observable execution trace events for Low-ZIR and physical-register execution. -/
inductive TraceEvent where
  | callEv (callee : Nat) (arg res : Word)
  | retEv (val : Word)
  deriving DecidableEq, Repr

abbrev Trace := List TraceEvent
abbrev VRegState := VReg → Word
abbrev PRegState := PReg → Word

/-- A Low-ZIR function body with `@cryptosafe` flag and deterministic external callee oracle. -/
structure LowZirProg where
  instrs : List IrInstr
  cryptosafe : Bool := false
  calleeModel : Nat → Word → Word := fun _ x => x

/-- Architectural register model configuration (matching `ArchRegModel` in
    `zed/backend/abi/regalloc_coalesce.zed`). -/
structure RegModelCfg where
  /-- True iff physical register `p` is caller-saved (clobbered across calls). -/
  callerSaved : PReg → Bool
  /-- True iff physical register `p` is reserved (e.g., `rsp`, `rbp`, `x18`). -/
  isReserved : PReg → Bool
  /-- Arbitrary clobber value written to caller-saved `p` by `callee`. -/
  clobberVal : Nat → PReg → Word

/-- Pure value evaluation of a single `IrOp` given a register-read function `rd`. -/
def evalOpVal (calleeModel : Nat → Word → Word) (rd : VReg → Word) : IrOp → Word
  | .const val => val
  | .mov s => rd s
  | .add a b => rd a + rd b
  | .sub a b => rd a - rd b
  | .mul a b => rd a * rd b
  | .and a b => rd a &&& rd b
  | .or a b => rd a ||| rd b
  | .xor a b => rd a ^^^ rd b
  | .shl a s => rd a <<< s
  | .ushr a s => rd a >>> s
  | .sshr a s => (rd a).sshiftRight s
  | .ubfx a l w => ubfx64 (rd a) l w
  | .sbfx a l w => sbfx64 (rd a) l w
  | .ubfiz a l w => ubfiz64 (rd a) l w
  | .bfi d s l w => bfi64 (rd d) (rd s) l w
  | .call callee arg => calleeModel callee (rd arg)
  | .ret s => rd s
  | .nop => 0#64

/-- Trace event emitted by an `IrOp` under register-read function `rd`. -/
def evalOpTrace (calleeModel : Nat → Word → Word) (rd : VReg → Word) : IrOp → Trace
  | .call callee arg => [.callEv callee (rd arg) (calleeModel callee (rd arg))]
  | .ret s => [.retEv (rd s)]
  | _ => []

/-- If two register readers agree on all `opUses op`, they produce the exact same
    computed value and observable trace event. -/
theorem evalOpVal_eq_of_uses_eq (cm : Nat → Word → Word) (rd1 rd2 : VReg → Word) (op : IrOp)
    (h : ∀ u, u ∈ opUses op → rd1 u = rd2 u) :
    evalOpVal cm rd1 op = evalOpVal cm rd2 op := by
  cases op <;> simp [opUses, evalOpVal] at h ⊢
  all_goals
    try (rw [h])
    try (rw [h.1, h.2])

theorem evalOpTrace_eq_of_uses_eq (cm : Nat → Word → Word) (rd1 rd2 : VReg → Word) (op : IrOp)
    (h : ∀ u, u ∈ opUses op → rd1 u = rd2 u) :
    evalOpTrace cm rd1 op = evalOpTrace cm rd2 op := by
  cases op <;> simp [opUses, evalOpTrace] at h ⊢
  all_goals simp [h]

/-- Virtual-register single-instruction step. -/
def stepVReg (cm : Nat → Word → Word) (vs : VRegState) (ins : IrInstr) :
    VRegState × Trace :=
  let v := evalOpVal cm vs ins.op
  let tr := evalOpTrace cm vs ins.op
  let vs' := if opWritesDst ins.op then (fun r => if r = ins.dst then v else vs r) else vs
  (vs', tr)

/-- Virtual-register multi-instruction execution. -/
def execVRegList (cm : Nat → Word → Word) (vs : VRegState) :
    List IrInstr → VRegState × Trace
  | [] => (vs, [])
  | ins :: rest =>
    let (vs1, tr1) := stepVReg cm vs ins
    let (vs2, tr2) := execVRegList cm vs1 rest
    (vs2, tr1 ++ tr2)

/-- Full Low-ZIR virtual-register execution. -/
def execProg (prog : LowZirProg) (vs0 : VRegState) : VRegState × Trace :=
  execVRegList prog.calleeModel vs0 prog.instrs

/-- Physical-register single-instruction step under register allocation `alloc`
    and call-clobber model `cfg`. -/
def stepPhys (cm : Nat → Word → Word) (cfg : RegModelCfg) (alloc : VReg → PReg)
    (ps : PRegState) (ins : IrInstr) : PRegState × Trace :=
  let rd : VReg → Word := fun v => ps (alloc v)
  let v := evalOpVal cm rd ins.op
  let tr := evalOpTrace cm rd ins.op
  let ps' : PRegState :=
    match ins.op with
    | .call callee _ =>
      fun p =>
        if p = alloc ins.dst then v
        else if cfg.callerSaved p then cfg.clobberVal callee p
        else ps p
    | .ret _ => ps
    | .nop => ps
    | _ =>
      fun p => if p = alloc ins.dst then v else ps p
  (ps', tr)

/-- Physical-register multi-instruction execution. -/
def execPhysList (cm : Nat → Word → Word) (cfg : RegModelCfg) (alloc : VReg → PReg)
    (ps : PRegState) : List IrInstr → PRegState × Trace
  | [] => (ps, [])
  | ins :: rest =>
    let (ps1, tr1) := stepPhys cm cfg alloc ps ins
    let (ps2, tr2) := execPhysList cm cfg alloc ps1 rest
    (ps2, tr1 ++ tr2)

/-- Full physical-register execution of a `LowZirProg`. -/
def execPhysProg (prog : LowZirProg) (cfg : RegModelCfg) (alloc : VReg → PReg)
    (ps0 : PRegState) : PRegState × Trace :=
  execPhysList prog.calleeModel cfg alloc ps0 prog.instrs

/-! ## 3. Live Intervals, Sound Liveness, Interference & Simulation -/

/-- Half-open live interval `[startPt, endPt)` over inter-instruction program points. -/
structure LiveInterval where
  startPt : Nat
  endPt : Nat
  deriving DecidableEq, Repr

/-- Membership test for an inter-instruction program point `pt` in `[startPt, endPt)`. -/
def LiveInterval.contains (iv : LiveInterval) (pt : Nat) : Bool :=
  decide (iv.startPt ≤ pt) && decide (pt < iv.endPt)

/-- Boolean overlap test for two half-open intervals `[s1, e1)` and `[s2, e2)`. -/
def intervalsOverlap (a b : LiveInterval) : Bool :=
  decide (a.startPt < a.endPt) &&
  decide (b.startPt < b.endPt) &&
  decide (a.startPt < b.endPt) &&
  decide (b.startPt < a.endPt)

/-- Hull union of two intervals when coalescing non-overlapping intervals. -/
def mergeIntervals (a b : LiveInterval) : LiveInterval :=
  { startPt := min a.startPt b.startPt
    endPt := max a.endPt b.endPt }

theorem LiveInterval.contains_iff (iv : LiveInterval) (pt : Nat) :
    iv.contains pt = true ↔ iv.startPt ≤ pt ∧ pt < iv.endPt := by
  simp [LiveInterval.contains, Bool.and_eq_true]

/-- Exact characterization: two half-open intervals overlap iff they share a
    common program point `pt`. -/
theorem intervalsOverlap_iff_exists_common (a b : LiveInterval) :
    intervalsOverlap a b = true ↔ ∃ pt, a.contains pt = true ∧ b.contains pt = true := by
  constructor
  · intro h
    simp only [intervalsOverlap, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨ha, hb⟩, hab⟩, hba⟩
    refine ⟨max a.startPt b.startPt, ?_, ?_⟩
    · rw [LiveInterval.contains_iff]; omega
    · rw [LiveInterval.contains_iff]; omega
  · rintro ⟨pt, ha, hb⟩
    rw [LiveInterval.contains_iff] at ha hb
    simp only [intervalsOverlap, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem intervalsOverlap_symm (a b : LiveInterval) :
    intervalsOverlap a b = intervalsOverlap b a := by
  cases h : intervalsOverlap a b
  · cases h2 : intervalsOverlap b a
    · rfl
    · rw [intervalsOverlap_iff_exists_common] at h2
      rcases h2 with ⟨pt, hb, ha⟩
      have hab : intervalsOverlap a b = true :=
        (intervalsOverlap_iff_exists_common a b).2 ⟨pt, ha, hb⟩
      rw [h] at hab
      contradiction
  · symm
    rw [intervalsOverlap_iff_exists_common] at h ⊢
    rcases h with ⟨pt, ha, hb⟩
    exact ⟨pt, hb, ha⟩

/-- Adjacent intervals (`a.endPt ≤ b.startPt`) never overlap. -/
theorem adjacent_intervals_non_overlapping (a b : LiveInterval) (hadj : a.endPt ≤ b.startPt) :
    intervalsOverlap a b = false := by
  cases h : intervalsOverlap a b
  · rfl
  · rw [intervalsOverlap_iff_exists_common] at h
    rcases h with ⟨pt, ha, hb⟩
    rw [LiveInterval.contains_iff] at ha hb
    omega

theorem mergeIntervals_contains_left (a b : LiveInterval) (pt : Nat)
    (ha : a.contains pt = true) : (mergeIntervals a b).contains pt = true := by
  rw [LiveInterval.contains_iff] at ha ⊢
  simp only [mergeIntervals]
  omega

theorem mergeIntervals_contains_right (a b : LiveInterval) (pt : Nat)
    (hb : b.contains pt = true) : (mergeIntervals a b).contains pt = true := by
  rw [LiveInterval.contains_iff] at hb ⊢
  simp only [mergeIntervals]
  omega

theorem disjoint_from_merge_left (a b c : LiveInterval)
    (h : intervalsOverlap (mergeIntervals a b) c = false) :
    intervalsOverlap a c = false := by
  cases ht : intervalsOverlap a c
  · rfl
  · rw [intervalsOverlap_iff_exists_common] at ht
    rcases ht with ⟨pt, ha, hc⟩
    have hm : intervalsOverlap (mergeIntervals a b) c = true :=
      (intervalsOverlap_iff_exists_common _ _).2 ⟨pt, mergeIntervals_contains_left a b pt ha, hc⟩
    rw [h] at hm
    contradiction

theorem disjoint_from_merge_right (a b c : LiveInterval)
    (h : intervalsOverlap (mergeIntervals a b) c = false) :
    intervalsOverlap b c = false := by
  cases ht : intervalsOverlap b c
  · rfl
  · rw [intervalsOverlap_iff_exists_common] at ht
    rcases ht with ⟨pt, hb, hc⟩
    have hm : intervalsOverlap (mergeIntervals a b) c = true :=
      (intervalsOverlap_iff_exists_common _ _).2 ⟨pt, mergeIntervals_contains_right a b pt hb, hc⟩
    rw [h] at hm
    contradiction

/-- A live interval `iv` strictly crosses a call at instruction index `callIdx`
    iff it is live both immediately before (`callIdx`) and immediately after
    (`callIdx + 1`) the call. -/
def intervalCrossesCall (iv : LiveInterval) (callIdx : Nat) : Bool :=
  iv.contains callIdx && iv.contains (callIdx + 1)

theorem intervalCrossesCall_iff (iv : LiveInterval) (callIdx : Nat) :
    intervalCrossesCall iv callIdx = true ↔
      iv.contains callIdx = true ∧ iv.contains (callIdx + 1) = true := by
  simp [intervalCrossesCall, Bool.and_eq_true]

/-- Sound liveness specification for an instruction list starting at program point `base`. -/
structure SoundLivenessFrom (iv : VReg → LiveInterval) (base : Nat)
    (instrs : List IrInstr) : Prop where
  use_live :
    ∀ (j : Nat) (ins : IrInstr),
      instrs[j]? = some ins →
      ∀ u, u ∈ opUses ins.op → (iv u).contains (base + j) = true
  def_live :
    ∀ (j : Nat) (ins : IrInstr),
      instrs[j]? = some ins →
      opWritesDst ins.op = true →
      (iv ins.dst).contains (base + j + 1) = true
  live_through :
    ∀ (j : Nat) (ins : IrInstr),
      instrs[j]? = some ins →
      ∀ v, (iv v).contains (base + j + 1) = true →
      (opWritesDst ins.op = true → v ≠ ins.dst) →
      (iv v).contains (base + j) = true

abbrev SoundLiveness (iv : VReg → LiveInterval) (prog : LowZirProg) : Prop :=
  SoundLivenessFrom iv 0 prog.instrs

theorem SoundLivenessFrom.tail {iv : VReg → LiveInterval} {base : Nat}
    {ins : IrInstr} {rest : List IrInstr}
    (h : SoundLivenessFrom iv base (ins :: rest)) :
    SoundLivenessFrom iv (base + 1) rest where
  use_live := by
    intro j ins' hj u hu
    have hj' : (ins :: rest)[j + 1]? = some ins' := hj
    have h1 := h.use_live (j + 1) ins' hj' u hu
    have heq : base + (j + 1) = base + 1 + j := by omega
    rwa [← heq]
  def_live := by
    intro j ins' hj hw
    have hj' : (ins :: rest)[j + 1]? = some ins' := hj
    have h1 := h.def_live (j + 1) ins' hj' hw
    have heq : base + (j + 1) + 1 = base + 1 + j + 1 := by omega
    rwa [← heq]
  live_through := by
    intro j ins' hj v hv hne
    have hj' : (ins :: rest)[j + 1]? = some ins' := hj
    have heq1 : base + (j + 1) + 1 = base + 1 + j + 1 := by omega
    have heq2 : base + (j + 1) = base + 1 + j := by omega
    rw [← heq1] at hv
    rw [← heq2]
    exact h.live_through (j + 1) ins' hj' v hv hne

/-- Validity of a register allocation `alloc : VReg → PReg`. -/
structure ValidAllocFrom (iv : VReg → LiveInterval) (cfg : RegModelCfg)
    (base : Nat) (instrs : List IrInstr) (alloc : VReg → PReg) : Prop where
  no_interfere :
    ∀ u v, u ≠ v → intervalsOverlap (iv u) (iv v) = true → alloc u ≠ alloc v
  call_safe :
    ∀ (j : Nat) (ins : IrInstr),
      instrs[j]? = some ins →
      opIsCall ins.op = true →
      ∀ v, intervalCrossesCall (iv v) (base + j) = true →
      v ≠ ins.dst →
      cfg.callerSaved (alloc v) = false
  no_reserved :
    ∀ v, (iv v).startPt < (iv v).endPt → cfg.isReserved (alloc v) = false

abbrev ValidAlloc (iv : VReg → LiveInterval) (cfg : RegModelCfg)
    (prog : LowZirProg) (alloc : VReg → PReg) : Prop :=
  ValidAllocFrom iv cfg 0 prog.instrs alloc

theorem ValidAllocFrom.tail {iv : VReg → LiveInterval} {cfg : RegModelCfg}
    {base : Nat} {ins : IrInstr} {rest : List IrInstr} {alloc : VReg → PReg}
    (h : ValidAllocFrom iv cfg base (ins :: rest) alloc) :
    ValidAllocFrom iv cfg (base + 1) rest alloc where
  no_interfere := h.no_interfere
  call_safe := by
    intro j ins' hj hcall v hcross hne
    have hj' : (ins :: rest)[j + 1]? = some ins' := hj
    have heq : base + (j + 1) = base + 1 + j := by omega
    rw [← heq] at hcross
    exact h.call_safe (j + 1) ins' hj' hcall v hcross hne
  no_reserved := h.no_reserved

/-- State agreement invariant at inter-instruction program point `pt`. -/
def StateAgreeAt (iv : VReg → LiveInterval) (alloc : VReg → PReg)
    (vs : VRegState) (ps : PRegState) (pt : Nat) : Prop :=
  ∀ v, (iv v).contains pt = true → ps (alloc v) = vs v

/-- Single-step lock-step simulation theorem. -/
theorem step_simulation (cm : Nat → Word → Word) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (alloc : VReg → PReg)
    (base : Nat) (ins : IrInstr) (rest : List IrInstr)
    (hlive : SoundLivenessFrom iv base (ins :: rest))
    (halloc : ValidAllocFrom iv cfg base (ins :: rest) alloc)
    (vs : VRegState) (ps : PRegState)
    (hagree : StateAgreeAt iv alloc vs ps base) :
    let (vs1, trV) := stepVReg cm vs ins
    let (ps1, trP) := stepPhys cm cfg alloc ps ins
    trP = trV ∧ StateAgreeAt iv alloc vs1 ps1 (base + 1) := by
  have huses : ∀ u, u ∈ opUses ins.op → ps (alloc u) = vs u := by
    intro u hu
    have hlu : (iv u).contains base = true := by
      simpa using hlive.use_live 0 ins rfl u hu
    exact hagree u hlu
  have hval : evalOpVal cm (fun v => ps (alloc v)) ins.op = evalOpVal cm vs ins.op :=
    evalOpVal_eq_of_uses_eq cm _ _ ins.op huses
  have htr : evalOpTrace cm (fun v => ps (alloc v)) ins.op = evalOpTrace cm vs ins.op :=
    evalOpTrace_eq_of_uses_eq cm _ _ ins.op huses
  simp only [stepVReg, stepPhys]
  refine ⟨htr, ?_⟩
  intro v hv
  cases hop : ins.op with
  | call callee arg =>
    have hval' : evalOpVal cm (fun v => ps (alloc v)) (IrOp.call callee arg) =
        evalOpVal cm vs (IrOp.call callee arg) := by simpa [hop] using hval
    simp only [opWritesDst]
    by_cases hveq : v = ins.dst
    · subst hveq
      simp [hval']
    · have hlive_before : (iv v).contains base = true := by
        have hlt := hlive.live_through 0 ins rfl v (by simpa using hv) (fun _ => hveq)
        simpa using hlt
      have hdst_live : (iv ins.dst).contains (base + 1) = true := by
        have hdl := hlive.def_live 0 ins rfl (by simp [hop, opWritesDst])
        simpa using hdl
      have hov : intervalsOverlap (iv v) (iv ins.dst) = true :=
        (intervalsOverlap_iff_exists_common _ _).2 ⟨base + 1, hv, hdst_live⟩
      have hneq_p : alloc v ≠ alloc ins.dst :=
        halloc.no_interfere v ins.dst hveq hov
      have hcross : intervalCrossesCall (iv v) base = true := by
        rw [intervalCrossesCall_iff]
        exact ⟨hlive_before, hv⟩
      have hnot_cs : cfg.callerSaved (alloc v) = false :=
        halloc.call_safe 0 ins rfl (by simp [hop, opIsCall]) v (by simpa using hcross) hveq
      simp [hveq, hneq_p, hnot_cs, hagree v hlive_before]
  | ret src =>
    simp only [opWritesDst, Bool.false_eq_true]
    have hlive_before : (iv v).contains base = true := by
      have hlt := hlive.live_through 0 ins rfl v (by simpa using hv) (by simp [hop, opWritesDst])
      simpa using hlt
    exact hagree v hlive_before
  | nop =>
    simp only [opWritesDst, Bool.false_eq_true]
    have hlive_before : (iv v).contains base = true := by
      have hlt := hlive.live_through 0 ins rfl v (by simpa using hv) (by simp [hop, opWritesDst])
      simpa using hlt
    exact hagree v hlive_before
  | const _ | mov _ | add _ _ | sub _ _ | mul _ _ | and _ _ | or _ _ | xor _ _
  | shl _ _ | ushr _ _ | sshr _ _ | ubfx _ _ _ | sbfx _ _ _ | ubfiz _ _ _ | bfi _ _ _ _ =>
    have hval' : evalOpVal cm (fun v => ps (alloc v)) ins.op = evalOpVal cm vs ins.op := hval
    rw [hop] at hval'
    simp only [opWritesDst]
    by_cases hveq : v = ins.dst
    · subst hveq
      simp [hval']
    · have hlive_before : (iv v).contains base = true := by
        have hlt := hlive.live_through 0 ins rfl v (by simpa using hv) (fun _ => hveq)
        simpa using hlt
      have hdst_live : (iv ins.dst).contains (base + 1) = true := by
        have hdl := hlive.def_live 0 ins rfl (by simp [hop, opWritesDst])
        simpa using hdl
      have hov : intervalsOverlap (iv v) (iv ins.dst) = true :=
        (intervalsOverlap_iff_exists_common _ _).2 ⟨base + 1, hv, hdst_live⟩
      have hneq_p : alloc v ≠ alloc ins.dst :=
        halloc.no_interfere v ins.dst hveq hov
      simp [hveq, hneq_p, hagree v hlive_before]

/-- Multi-step inductive simulation theorem across an entire instruction list. -/
theorem exec_list_simulation (cm : Nat → Word → Word) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (alloc : VReg → PReg) :
    ∀ (base : Nat) (instrs : List IrInstr) (vs : VRegState) (ps : PRegState),
      SoundLivenessFrom iv base instrs →
      ValidAllocFrom iv cfg base instrs alloc →
      StateAgreeAt iv alloc vs ps base →
      let (vsF, trV) := execVRegList cm vs instrs
      let (psF, trP) := execPhysList cm cfg alloc ps instrs
      trP = trV ∧ StateAgreeAt iv alloc vsF psF (base + instrs.length)
  | base, [], vs, ps, _, _, hagree => by
    simp [execVRegList, execPhysList, hagree]
  | base, ins :: rest, vs, ps, hlive, halloc, hagree => by
    have hstep := step_simulation cm iv cfg alloc base ins rest hlive halloc vs ps hagree
    rcases hstep with ⟨htr1, hagree1⟩
    have hrest := exec_list_simulation cm iv cfg alloc (base + 1) rest
      (stepVReg cm vs ins).1 (stepPhys cm cfg alloc ps ins).1
      hlive.tail halloc.tail hagree1
    rcases hrest with ⟨htr2, hagree2⟩
    simp only [execVRegList, execPhysList]
    refine ⟨by rw [htr2]; simp only [stepPhys, stepVReg, htr1], ?_⟩
    have hlen : base + 1 + rest.length = base + (ins :: rest).length := by
      simp; omega
    rwa [← hlen]

/-- Full-program register-allocation soundness theorem. -/
theorem validAlloc_preserves_trace (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (alloc : VReg → PReg) (vs0 : VRegState) (ps0 : PRegState)
    (hlive : SoundLiveness iv prog)
    (halloc : ValidAlloc iv cfg prog alloc)
    (hinit : StateAgreeAt iv alloc vs0 ps0 0) :
    (execPhysProg prog cfg alloc ps0).2 = (execProg prog vs0).2 :=
  (exec_list_simulation prog.calleeModel iv cfg alloc 0 prog.instrs vs0 ps0
    hlive halloc hinit).1

/-! ## 4. FTLC A7 Live-Interval Move Coalescing Pass & Self-Move Elimination -/

/-- Rebinds virtual register `dst` to share `src`'s physical register (`alloc src`). -/
def rebindVReg (alloc : VReg → PReg) (dst src : VReg) : VReg → PReg :=
  fun v => if v = dst then alloc src else alloc v

/-- Checks whether `iv` crosses any call site in `instrs` (indexed from `base`). -/
def crossesAnyCallAux (iv : LiveInterval) (base : Nat) : List IrInstr → Bool
  | [] => false
  | ins :: rest =>
    (opIsCall ins.op && intervalCrossesCall iv base) ||
    crossesAnyCallAux iv (base + 1) rest

theorem crossesAnyCallAux_false_iff (iv : LiveInterval) :
    ∀ (base : Nat) (instrs : List IrInstr),
      crossesAnyCallAux iv base instrs = false ↔
        ∀ (j : Nat) (ins : IrInstr),
          instrs[j]? = some ins →
          opIsCall ins.op = true →
          intervalCrossesCall iv (base + j) = false
  | base, [] => by simp [crossesAnyCallAux]
  | base, ins :: rest => by
    simp only [crossesAnyCallAux, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    rw [crossesAnyCallAux_false_iff iv (base + 1) rest]
    constructor
    · rintro ⟨h0, hrest⟩ j ins' hj hcall
      cases j with
      | zero =>
        simp at hj; subst hj
        cases h0 with
        | inl hfalse => rw [hcall] at hfalse; contradiction
        | inr hnc => simpa using hnc
      | succ j' =>
        have h1 := hrest j' ins' hj hcall
        have heq : base + 1 + j' = base + (j' + 1) := by omega
        rwa [← heq]
    · intro hall
      refine ⟨?_, ?_⟩
      · cases hc : opIsCall ins.op
        · exact Or.inl rfl
        · exact Or.inr (by simpa using hall 0 ins rfl hc)
      · intro j' ins' hj' hcall
        have h1 := hall (j' + 1) ins' hj' hcall
        have heq : base + 1 + j' = base + (j' + 1) := by omega
        rwa [heq]

/-- Checks whether `v` is `#secret`-tainted in any instruction of `instrs`. -/
def vregIsSecret (instrs : List IrInstr) (v : VReg) : Bool :=
  instrs.any (fun ins => ins.secret && (ins.dst == v || (opUses ins.op).contains v))

/-- Decidable check whether rebinding `dst ↦ alloc src` conflicts with any
    tracked virtual register `w ∈ vregs` whose live interval overlaps `iv dst`. -/
def hasNeighborConflict (iv : VReg → LiveInterval) (alloc : VReg → PReg)
    (vregs : List VReg) (dst src : VReg) : Bool :=
  vregs.any (fun w =>
    decide (w ≠ dst) &&
    intervalsOverlap (iv w) (iv dst) &&
    decide (alloc w = alloc src))

theorem hasNeighborConflict_false_iff (iv : VReg → LiveInterval) (alloc : VReg → PReg)
    (vregs : List VReg) (dst src : VReg) :
    hasNeighborConflict iv alloc vregs dst src = false ↔
      ∀ w, w ∈ vregs → w ≠ dst → intervalsOverlap (iv w) (iv dst) = true →
        alloc w ≠ alloc src := by
  simp only [hasNeighborConflict, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
             not_and]
  constructor
  · intro h w hw hne hov
    exact h w hw ⟨hne, hov⟩
  · intro h w hw ⟨hne, hov⟩
    exact h w hw hne hov

/-- Soundness predicate stating that `vregs` covers all live virtual registers. -/
def CoversLiveVRegs (iv : VReg → LiveInterval) (vregs : List VReg) : Prop :=
  ∀ v, (iv v).startPt < (iv v).endPt → v ∈ vregs

/-- Fail-closed FTLC A7 move coalescing eligibility gate. -/
def canCoalesceMove (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (alloc : VReg → PReg) (vregs : List VReg)
    (dst src : VReg) : Bool :=
  !prog.cryptosafe &&
  !vregIsSecret prog.instrs dst &&
  !vregIsSecret prog.instrs src &&
  decide (dst ≠ src) &&
  decide (alloc dst ≠ alloc src) &&
  !intervalsOverlap (iv dst) (iv src) &&
  !cfg.isReserved (alloc src) &&
  !(cfg.callerSaved (alloc src) && crossesAnyCallAux (iv dst) 0 prog.instrs) &&
  !hasNeighborConflict iv alloc vregs dst src

/-- Single-move FTLC A7 coalescing step. -/
def coalesceMoveOnce (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg)
    (alloc : VReg → PReg) (dst src : VReg) : VReg → PReg :=
  if canCoalesceMove prog iv cfg alloc vregs dst src then
    rebindVReg alloc dst src
  else
    alloc

theorem nonEmpty_of_overlap_left {a b : LiveInterval} (h : intervalsOverlap a b = true) :
    a.startPt < a.endPt := by
  simp only [intervalsOverlap, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem nonEmpty_of_overlap_right {a b : LiveInterval} (h : intervalsOverlap a b = true) :
    b.startPt < b.endPt := by
  simp only [intervalsOverlap, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- Core FTLC A7 soundness theorem: a single gated move coalescing step preserves
    `ValidAlloc`. -/
theorem coalesceMoveOnce_preserves_validAlloc
    (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg) (alloc : VReg → PReg)
    (dst src : VReg)
    (hcov : CoversLiveVRegs iv vregs)
    (hvalid : ValidAlloc iv cfg prog alloc) :
    ValidAlloc iv cfg prog (coalesceMoveOnce prog iv cfg vregs alloc dst src) := by
  unfold coalesceMoveOnce
  split
  · rename_i hcan
    simp only [canCoalesceMove, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcan
    rcases hcan with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hnotres⟩, hnotcall⟩, hnotconf⟩
    have hconf := (hasNeighborConflict_false_iff iv alloc vregs dst src).1 hnotconf
    have hcall_safe_dst :
        cfg.callerSaved (alloc src) = true →
        crossesAnyCallAux (iv dst) 0 prog.instrs = false := by
      intro hcs
      cases hx : crossesAnyCallAux (iv dst) 0 prog.instrs
      · rfl
      · simp [hcs, hx] at hnotcall
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv hov
      unfold rebindVReg
      by_cases hu : u = dst
      · have hv : v ≠ dst := by intro h; exact huv (hu.trans h.symm)
        simp only [hu, ite_true, hv, ite_false]
        have hv_ne : (iv v).startPt < (iv v).endPt := nonEmpty_of_overlap_right hov
        have hv_mem : v ∈ vregs := hcov v hv_ne
        have hov' : intervalsOverlap (iv v) (iv dst) = true := by
          rw [intervalsOverlap_symm, ← hu]; exact hov
        exact (hconf v hv_mem hv hov').symm
      · by_cases hv : v = dst
        · subst hv
          simp only [hu, ite_false, ite_true]
          have hu_ne : (iv u).startPt < (iv u).endPt := nonEmpty_of_overlap_left hov
          have hu_mem : u ∈ vregs := hcov u hu_ne
          exact hconf u hu_mem hu hov
        · simp only [hu, hv, ite_false]
          exact hvalid.no_interfere u v huv hov
    · intro j ins hj hcall v hcross hne
      unfold rebindVReg
      by_cases hv : v = dst
      · simp only [hv, ite_true]
        cases hcs : cfg.callerSaved (alloc src)
        · rfl
        · have hnc := hcall_safe_dst hcs
          have hall := (crossesAnyCallAux_false_iff (iv dst) 0 prog.instrs).1 hnc
          have hfalse := hall j ins hj hcall
          rw [hv, hfalse] at hcross
          contradiction
      · simp only [hv, ite_false]
        exact hvalid.call_safe j ins hj hcall v hcross hne
    · intro v hne
      unfold rebindVReg
      by_cases hv : v = dst
      · subst hv; simpa using hnotres
      · simp only [hv, ite_false]; exact hvalid.no_reserved v hne
  · exact hvalid

theorem coalesceMoveOnce_coalesces_pair
    (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg) (alloc : VReg → PReg)
    (dst src : VReg)
    (hcan : canCoalesceMove prog iv cfg alloc vregs dst src = true) :
    let alloc' := coalesceMoveOnce prog iv cfg vregs alloc dst src
    alloc' dst = alloc' src := by
  simp only [coalesceMoveOnce, hcan, ite_true, rebindVReg]
  simp only [canCoalesceMove, Bool.and_eq_true, decide_eq_true_eq] at hcan
  have hne : dst ≠ src := hcan.1.1.1.1.1.2
  have hne' : src ≠ dst := hne.symm
  simp [hne']

theorem coalesceMoveOnce_cryptosafe_noop
    (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg) (alloc : VReg → PReg)
    (dst src : VReg) (hcs : prog.cryptosafe = true) :
    coalesceMoveOnce prog iv cfg vregs alloc dst src = alloc := by
  simp [coalesceMoveOnce, canCoalesceMove, hcs]

/-- Iterated FTLC A7 move coalescing pass over a list of candidate `(dst, src)` hints. -/
def coalescePass (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg)
    (alloc : VReg → PReg) : List (VReg × VReg) → (VReg → PReg)
  | [] => alloc
  | (dst, src) :: rest =>
    let alloc1 := coalesceMoveOnce prog iv cfg vregs alloc dst src
    coalescePass prog iv cfg vregs alloc1 rest

theorem coalescePass_preserves_validAlloc
    (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg)
    (hcov : CoversLiveVRegs iv vregs) :
    ∀ (moves : List (VReg × VReg)) (alloc : VReg → PReg),
      ValidAlloc iv cfg prog alloc →
      ValidAlloc iv cfg prog (coalescePass prog iv cfg vregs alloc moves)
  | [], _, hvalid => hvalid
  | (dst, src) :: rest, alloc, hvalid =>
    coalescePass_preserves_validAlloc prog iv cfg vregs hcov rest
      (coalesceMoveOnce prog iv cfg vregs alloc dst src)
      (coalesceMoveOnce_preserves_validAlloc prog iv cfg vregs alloc dst src hcov hvalid)

theorem coalescePass_cryptosafe_noop
    (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg) (hcs : prog.cryptosafe = true) :
    ∀ (moves : List (VReg × VReg)) (alloc : VReg → PReg),
      coalescePass prog iv cfg vregs alloc moves = alloc
  | [], _ => rfl
  | (dst, src) :: rest, alloc => by
    simp only [coalescePass, coalesceMoveOnce_cryptosafe_noop prog iv cfg vregs alloc dst src hcs]
    exact coalescePass_cryptosafe_noop prog iv cfg vregs hcs rest alloc

/-- Exact move-count accounting (matching `RaCoalesceResult`). -/
def countCoalescedMoves (alloc : VReg → PReg) (moves : List (VReg × VReg)) : Nat :=
  (moves.filter (fun m => decide (alloc m.1 = alloc m.2))).length

def countEmittedMoves (alloc : VReg → PReg) (moves : List (VReg × VReg)) : Nat :=
  (moves.filter (fun m => decide (alloc m.1 ≠ alloc m.2))).length

theorem move_count_partition (alloc : VReg → PReg) :
    ∀ (moves : List (VReg × VReg)),
      countCoalescedMoves alloc moves + countEmittedMoves alloc moves = moves.length
  | [] => rfl
  | (d, s) :: rest => by
    have ih := move_count_partition alloc rest
    unfold countCoalescedMoves countEmittedMoves at ih ⊢
    by_cases h : alloc d = alloc s
    · have h1 : decide (alloc d = alloc s) = true := decide_eq_true h
      have h2 : decide (alloc d ≠ alloc s) = false := decide_eq_false (fun hn => hn h)
      simp only [List.filter_cons, h1, h2, ite_true, Bool.false_eq_true, ite_false,
                 List.length_cons]
      omega
    · have h1 : decide (alloc d = alloc s) = false := decide_eq_false h
      have h2 : decide (alloc d ≠ alloc s) = true := decide_eq_true h
      simp only [List.filter_cons, h1, h2, ite_true, Bool.false_eq_true, ite_false,
                 List.length_cons]
      omega

/-- Self-move erasure: replaces any coalesced `mov dst, src` (`alloc dst = alloc src`) with `.nop`. -/
def elimSelfMoveInstr (alloc : VReg → PReg) (ins : IrInstr) : IrInstr :=
  match ins.op with
  | .mov src => if alloc ins.dst = alloc src then { ins with op := .nop } else ins
  | _ => ins

def elimCoalescedMovesList (alloc : VReg → PReg) (instrs : List IrInstr) : List IrInstr :=
  instrs.map (elimSelfMoveInstr alloc)

def elimCoalescedMoves (prog : LowZirProg) (alloc : VReg → PReg) : LowZirProg :=
  { prog with instrs := elimCoalescedMovesList alloc prog.instrs }

theorem stepPhys_elimSelfMoveInstr (cm : Nat → Word → Word) (cfg : RegModelCfg)
    (alloc : VReg → PReg) (ps : PRegState) (ins : IrInstr) :
    stepPhys cm cfg alloc ps (elimSelfMoveInstr alloc ins) =
      stepPhys cm cfg alloc ps ins := by
  unfold elimSelfMoveInstr
  cases hop : ins.op with
  | mov src =>
    by_cases heq : alloc ins.dst = alloc src
    · simp only [heq, ite_true, stepPhys, evalOpVal, evalOpTrace, hop]
      congr 1
      funext p
      by_cases hp : p = alloc src
      · subst hp; simp
      · simp [hp]
    · simp [heq]
  | const _ | add _ _ | sub _ _ | mul _ _ | and _ _ | or _ _ | xor _ _
  | shl _ _ | ushr _ _ | sshr _ _ | ubfx _ _ _ | sbfx _ _ _ | ubfiz _ _ _
  | bfi _ _ _ _ | call _ _ | ret _ | nop =>
    rfl

theorem execPhysList_elimCoalescedMoves (cm : Nat → Word → Word) (cfg : RegModelCfg)
    (alloc : VReg → PReg) :
    ∀ (instrs : List IrInstr) (ps : PRegState),
      execPhysList cm cfg alloc ps (elimCoalescedMovesList alloc instrs) =
        execPhysList cm cfg alloc ps instrs
  | [], _ => rfl
  | ins :: rest, ps => by
    have ih := execPhysList_elimCoalescedMoves cm cfg alloc rest (stepPhys cm cfg alloc ps ins).1
    simp only [elimCoalescedMovesList, List.map_cons, execPhysList,
               stepPhys_elimSelfMoveInstr] at ih ⊢
    rw [ih]

/-- Main FTLC A7 End-to-End Soundness Theorem. -/
theorem ftlc_a7_coalesce_and_elim_preserves_trace
    (prog : LowZirProg) (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg)
    (alloc0 : VReg → PReg) (moves : List (VReg × VReg))
    (vs0 : VRegState) (ps0 : PRegState)
    (hcov : CoversLiveVRegs iv vregs)
    (hlive : SoundLiveness iv prog)
    (hvalid0 : ValidAlloc iv cfg prog alloc0)
    (hinit : StateAgreeAt iv (coalescePass prog iv cfg vregs alloc0 moves) vs0 ps0 0) :
    let alloc' := coalescePass prog iv cfg vregs alloc0 moves
    (execPhysProg (elimCoalescedMoves prog alloc') cfg alloc' ps0).2 =
      (execProg prog vs0).2 := by
  intro alloc'
  have hvalid' : ValidAlloc iv cfg prog alloc' :=
    coalescePass_preserves_validAlloc prog iv cfg vregs hcov moves alloc0 hvalid0
  have helim : execPhysProg (elimCoalescedMoves prog alloc') cfg alloc' ps0 =
      execPhysProg prog cfg alloc' ps0 :=
    execPhysList_elimCoalescedMoves prog.calleeModel cfg alloc' prog.instrs ps0
  rw [helim]
  exact validAlloc_preserves_trace prog iv cfg alloc' vs0 ps0 hlive hvalid' hinit

/-! ## 4b. Multi-Block CFG Parallel-Copy / Phi-Edge Coalescing Soundness -/

abbrev ParallelCopy := List (VReg × VReg)

def execParCopyVReg (vs : VRegState) (pc : ParallelCopy) : VRegState :=
  fun v =>
    match pc.find? (fun p => p.1 == v) with
    | some (_, src) => vs src
    | none => vs v

def execParCopyPhys (alloc : VReg → PReg) (ps : PRegState) (pc : ParallelCopy) : PRegState :=
  fun p =>
    match pc.find? (fun pair => alloc pair.1 == p) with
    | some (_, src) => ps (alloc src)
    | none => ps p

def elimCoalescedParCopy (alloc : VReg → PReg) (pc : ParallelCopy) : ParallelCopy :=
  pc.filter (fun pair => decide (alloc pair.1 ≠ alloc pair.2))

def ParCopyDisjointDsts (alloc : VReg → PReg) (pc : ParallelCopy) : Prop :=
  ∀ (i j : Nat) (p1 p2 : VReg × VReg),
    pc[i]? = some p1 → pc[j]? = some p2 → i ≠ j → alloc p1.1 ≠ alloc p2.1

theorem execParCopyPhys_elimCoalesced_aux (alloc : VReg → PReg) (ps : PRegState) :
    ∀ (pc : ParallelCopy),
      ParCopyDisjointDsts alloc pc →
      ∀ p, execParCopyPhys alloc ps (elimCoalescedParCopy alloc pc) p =
           execParCopyPhys alloc ps pc p
  | [], _, _ => rfl
  | (d, s) :: rest, hdisj, p => by
    have hdisj_rest : ParCopyDisjointDsts alloc rest := by
      intro i j p1 p2 hi hj hij
      exact hdisj (i + 1) (j + 1) p1 p2 hi hj (by omega)
    have hnot_in_rest : ∀ pair, pair ∈ rest → alloc pair.1 ≠ alloc d := by
      intro pair hmem
      rcases List.getElem?_of_mem hmem with ⟨k, hk⟩
      exact (hdisj 0 (k + 1) (d, s) pair rfl hk (by omega)).symm
    have hfind_filt_none_d :
        (elimCoalescedParCopy alloc rest).find? (fun pair => alloc pair.1 == alloc d) = none := by
      rw [List.find?_eq_none]
      intro pair hmem
      have hmem' : pair ∈ rest := (List.mem_filter.1 hmem).1
      simp [hnot_in_rest pair hmem']
    unfold execParCopyPhys elimCoalescedParCopy
    by_cases hcoal : alloc d = alloc s
    · simp only [List.filter_cons, hcoal, ne_eq, not_true_eq_false, decide_false,
                 Bool.false_eq_true, ite_false]
      by_cases hp : alloc d = p
      · subst hp
        simp only [List.find?_cons, beq_self_eq_true]
        have hf : (rest.filter (fun pair => decide (alloc pair.1 ≠ alloc pair.2))).find?
            (fun pair => alloc pair.1 == alloc d) = none := hfind_filt_none_d
        rw [hf, hcoal]
      · have hbeq : (alloc d == p) = false := beq_false_of_ne hp
        simp only [List.find?_cons, hbeq]
        exact execParCopyPhys_elimCoalesced_aux alloc ps rest hdisj_rest p
    · simp only [List.filter_cons, hcoal, ne_eq, not_false_eq_true, decide_true, ite_true]
      by_cases hp : alloc d = p
      · subst hp
        simp only [List.find?_cons, beq_self_eq_true]
      · have hbeq : (alloc d == p) = false := beq_false_of_ne hp
        simp only [List.find?_cons, hbeq]
        exact execParCopyPhys_elimCoalesced_aux alloc ps rest hdisj_rest p

theorem phi_parcopy_coalesce_sound (alloc : VReg → PReg) (ps : PRegState) (pc : ParallelCopy)
    (hdisj : ParCopyDisjointDsts alloc pc) :
    execParCopyPhys alloc ps (elimCoalescedParCopy alloc pc) =
      execParCopyPhys alloc ps pc := by
  funext p
  exact execParCopyPhys_elimCoalesced_aux alloc ps pc hdisj p

/-! ## 5. Part II (FTLC A9): Bit-Exact 64-Bit Bitfield Shift-Mask Folding Theorems -/

/-- FTLC A9 Fold 1 (`lsr + and → ubfx`). -/
theorem fold_shr_and_to_ubfx (x : Word) (lsb w : Nat) :
    (x >>> lsb) &&& lowMask w = ubfx64 x lsb (min w (64 - lsb)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, lowMask_getLsbD w i hi,
             ubfx64_getLsbD x lsb (min w (64 - lsb)) i hi]
  by_cases hlt : lsb + i < 64
  · have hiff : (i < w) ↔ (i < min w (64 - lsb)) := by omega
    simp [hiff]
  · have hge : 64 ≤ lsb + i := by omega
    rw [word_getLsbD_ge x (lsb + i) hge]
    simp

/-- FTLC A9 Fold 2 (`and + lsr → ubfx`). -/
theorem fold_and_shr_to_ubfx (x m : Word) (lsb w : Nat)
    (hmask : m >>> lsb = lowMask w) :
    (x &&& m) >>> lsb = ubfx64 x lsb w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : m.getLsbD (lsb + i) = decide (i < w) := by
    have h1 := congrArg (fun v => v.getLsbD i) hmask
    simp only [BitVec.getLsbD_ushiftRight, lowMask_getLsbD w i hi] at h1
    exact h1
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, ubfx64_getLsbD x lsb w i hi, hm]

/-- FTLC A9 Fold 2b (`(x &&& (lowMask w <<< lsb)) >>> lsb = ubfx64 x lsb (min w (64 - lsb))`). -/
theorem fold_shifted_mask_and_shr_to_ubfx (x : Word) (lsb w : Nat) :
    (x &&& (lowMask w <<< lsb)) >>> lsb = ubfx64 x lsb (min w (64 - lsb)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             ubfx64_getLsbD x lsb (min w (64 - lsb)) i hi]
  by_cases hlt : lsb + i < 64
  · have hsub : lsb + i - lsb = i := by omega
    have hnotlt : ¬ (lsb + i < lsb) := by omega
    have hiff : (i < w) ↔ (i < min w (64 - lsb)) := by omega
    simp only [hlt, decide_true, hnotlt, decide_false, Bool.not_false, Bool.true_and,
               hsub, lowMask_getLsbD w i hi, hiff]
  · have hge : 64 ≤ lsb + i := by omega
    rw [word_getLsbD_ge x (lsb + i) hge]
    simp

/-- FTLC A9 Fold 3 (`(x <<< kl) >>> kr → ubfx` when `kl ≤ kr < 64`). -/
theorem fold_shl_ushr_to_ubfx (x : Word) (kl kr : Nat)
    (hle : kl ≤ kr) (hkr : kr < 64) :
    (x <<< kl) >>> kr = ubfx64 x (kr - kl) (64 - kr) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             ubfx64_getLsbD x (kr - kl) (64 - kr) i hi]
  by_cases hik : kr + i < 64
  · have hiw : i < 64 - kr := by omega
    have hnotlt : ¬ (kr + i < kl) := by omega
    have hidx : kr + i - kl = kr - kl + i := by omega
    simp only [hik, decide_true, hnotlt, decide_false, Bool.not_false, Bool.true_and,
               hiw, Bool.and_true, hidx]
  · have hniw : ¬ (i < 64 - kr) := by omega
    simp only [hik, decide_false, Bool.false_and, hniw, Bool.and_false]

/-- FTLC A9 Fold 3b (`(x <<< kl) >>> kr → ubfiz` when `kr ≤ kl < 64`). -/
theorem fold_shl_ushr_to_ubfiz (x : Word) (kl kr : Nat)
    (hle : kr ≤ kl) (hkl : kl < 64) :
    (x <<< kl) >>> kr = ubfiz64 x (kl - kr) (64 - kl) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             ubfiz64_getLsbD x (kl - kr) (64 - kl) i hi]
  by_cases hlow : i < kl - kr
  · have hlt_kl : kr + i < kl := by omega
    simp only [hlow, decide_true, Bool.not_true, Bool.false_and, hlt_kl, Bool.and_false]
  · by_cases hhigh : kr + i < 64
    · have hnotlt_kl : ¬ (kr + i < kl) := by omega
      have hsub_w : i - (kl - kr) < 64 - kl := by omega
      have hidx : kr + i - kl = i - (kl - kr) := by omega
      simp only [hlow, decide_false, Bool.not_false, Bool.true_and, hhigh, decide_true,
                 hnotlt_kl, hsub_w, Bool.and_true, hidx]
    · have hnsub_w : ¬ (i - (kl - kr) < 64 - kl) := by omega
      simp only [hhigh, decide_false, Bool.false_and, hnsub_w, Bool.and_false]

/-- FTLC A9 Fold 4 (`(x <<< kl) >>>s kr → sbfx` when `kl ≤ kr < 64`). -/
theorem fold_shl_sshr_to_sbfx (x : Word) (kl kr : Nat)
    (hle : kl ≤ kr) (hkr : kr < 64) :
    (x <<< kl).sshiftRight kr = sbfx64 x (kr - kl) (64 - kr) := by
  unfold sbfx64
  have h1 : 64 - (kr - kl + (64 - kr)) = kl := by omega
  have h2 : 64 - (64 - kr) = kr := by omega
  rw [h1, h2]

/-- FTLC A9 Fold 5 (low-mask zero-extension). -/
theorem fold_zext_mask_to_ubfx (x : Word) (w : Nat) :
    x &&& lowMask w = ubfx64 x 0 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, lowMask_getLsbD w i hi, ubfx64_getLsbD x 0 w i hi, Nat.zero_add]

/-- FTLC A9 Fold 6 (`(x &&& lowMask w) <<< lsb = ubfiz64 x lsb w`). -/
theorem fold_and_shl_to_ubfiz (x : Word) (lsb w : Nat) :
    (x &&& lowMask w) <<< lsb = ubfiz64 x lsb w :=
  rfl

/-- FTLC A9 Fold 7 (`(x <<< lsb) &&& (lowMask w <<< lsb) = ubfiz64 x lsb w`). -/
theorem fold_shl_and_to_ubfiz (x : Word) (lsb w : Nat) :
    (x <<< lsb) &&& (lowMask w <<< lsb) = ubfiz64 x lsb w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi_sub : i - lsb < 64 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             lowMask_getLsbD w (i - lsb) hi_sub, ubfiz64_getLsbD x lsb w i hi,
             hi, decide_true, Bool.true_and]
  by_cases hlt : i < lsb
  · simp [hlt]
  · simp [hlt]

/-- FTLC A9 Fold 8 (standard bitfield insert pattern). -/
theorem fold_or_masked_to_bfi (dst src : Word) (lsb w : Nat) :
    (dst &&& ~~~(lowMask w <<< lsb)) ||| ((src &&& lowMask w) <<< lsb) =
      bfi64 dst src lsb w :=
  rfl

/-- FTLC A9 Fold 8b (commuted bitfield insert pattern). -/
theorem fold_or_masked_comm_to_bfi (dst src : Word) (lsb w : Nat) :
    ((src &&& lowMask w) <<< lsb) ||| (dst &&& ~~~(lowMask w <<< lsb)) =
      bfi64 dst src lsb w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bfi64, BitVec.getLsbD_or, Bool.or_comm]

/-- FTLC A9 Fold 9 (`bfxil64` equals `bfi64` at `lsb = 0` with `ubfx64` source). -/
theorem bfxil_eq_bfi_ubfx (dst src : Word) (lsb w : Nat) :
    bfxil64 dst src lsb w = bfi64 dst (ubfx64 src lsb w) 0 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bfxil64_getLsbD dst src lsb w i hi, bfi64_getLsbD dst (ubfx64 src lsb w) 0 w i hi,
             Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero,
             ubfx64_getLsbD src lsb w i hi]
  by_cases hiw : i < w
  · simp [hiw]
  · simp [hiw]

/-! ## 6. Field-Extract / Field-Insert Algebraic Laws & Shift-Shift Composition -/

theorem ubfx_bfi_same (dst src : Word) (lsb w : Nat) (hbound : lsb + w ≤ 64) :
    ubfx64 (bfi64 dst src lsb w) lsb w = src &&& lowMask w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ubfx64_getLsbD _ lsb w i hi, BitVec.getLsbD_and, lowMask_getLsbD w i hi]
  by_cases hiw : i < w
  · have hlt : lsb + i < 64 := by omega
    rw [bfi64_getLsbD dst src lsb w (lsb + i) hlt]
    have h1 : lsb ≤ lsb + i ∧ lsb + i < lsb + w := by omega
    have hsub : lsb + i - lsb = i := by omega
    simp [hiw, h1, hsub]
  · simp [hiw]

theorem ubfx_bfi_disjoint_lo (dst src : Word) (lsb1 w1 lsb2 w2 : Nat)
    (hdisj : lsb1 + w1 ≤ lsb2) :
    ubfx64 (bfi64 dst src lsb2 w2) lsb1 w1 = ubfx64 dst lsb1 w1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ubfx64_getLsbD _ lsb1 w1 i hi]
  by_cases hiw : i < w1
  · by_cases hlt : lsb1 + i < 64
    · rw [bfi64_getLsbD dst src lsb2 w2 (lsb1 + i) hlt]
      have hnot : ¬ (lsb2 ≤ lsb1 + i ∧ lsb1 + i < lsb2 + w2) := by omega
      simp [hiw, hnot]
    · have hge : 64 ≤ lsb1 + i := by omega
      rw [word_getLsbD_ge _ _ hge, word_getLsbD_ge _ _ hge]
  · simp [hiw]

theorem ubfx_bfi_disjoint_hi (dst src : Word) (lsb1 w1 lsb2 w2 : Nat)
    (hdisj : lsb2 + w2 ≤ lsb1) :
    ubfx64 (bfi64 dst src lsb2 w2) lsb1 w1 = ubfx64 dst lsb1 w1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ubfx64_getLsbD _ lsb1 w1 i hi]
  by_cases hiw : i < w1
  · by_cases hlt : lsb1 + i < 64
    · rw [bfi64_getLsbD dst src lsb2 w2 (lsb1 + i) hlt]
      have hnot : ¬ (lsb2 ≤ lsb1 + i ∧ lsb1 + i < lsb2 + w2) := by omega
      simp [hiw, hnot]
    · have hge : 64 ≤ lsb1 + i := by omega
      rw [word_getLsbD_ge _ _ hge, word_getLsbD_ge _ _ hge]
  · simp [hiw]

theorem bfi_bfi_same_overwrite (dst src1 src2 : Word) (lsb w : Nat) :
    bfi64 (bfi64 dst src1 lsb w) src2 lsb w = bfi64 dst src2 lsb w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bfi64_getLsbD _ _ lsb w i hi]
  by_cases h : lsb ≤ i ∧ i < lsb + w
  · simp [h]
  · simp [h]

theorem bfi_bfi_disjoint_comm (dst s1 s2 : Word) (lsb1 w1 lsb2 w2 : Nat)
    (hdisj : lsb1 + w1 ≤ lsb2 ∨ lsb2 + w2 ≤ lsb1) :
    bfi64 (bfi64 dst s1 lsb1 w1) s2 lsb2 w2 =
      bfi64 (bfi64 dst s2 lsb2 w2) s1 lsb1 w1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bfi64_getLsbD _ _ lsb2 w2 i hi, bfi64_getLsbD _ _ lsb1 w1 i hi]
  by_cases h1 : lsb1 ≤ i ∧ i < lsb1 + w1
  · have h2 : ¬ (lsb2 ≤ i ∧ i < lsb2 + w2) := by omega
    simp [h1, h2]
  · by_cases h2 : lsb2 ≤ i ∧ i < lsb2 + w2
    · simp [h1, h2]
    · simp [h1, h2]

theorem bfi_zero_dst_eq_ubfiz (src : Word) (lsb w : Nat) :
    bfi64 0#64 src lsb w = ubfiz64 src lsb w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bfi64_getLsbD 0#64 src lsb w i hi, ubfiz64_getLsbD src lsb w i hi,
             BitVec.getLsbD_zero]
  by_cases h1 : lsb ≤ i
  · have hnotlt : ¬ (i < lsb) := by omega
    by_cases h2 : i < lsb + w
    · have hsub : i - lsb < w := by omega
      simp [h1, h2, hnotlt, hsub]
    · have hnsub : ¬ (i - lsb < w) := by omega
      simp [h1, h2, hnotlt, hnsub]
  · have hlt : i < lsb := by omega
    simp [h1, hlt]

theorem bfi_ubfx_identity (x : Word) (lsb w : Nat) :
    bfi64 x (ubfx64 x lsb w) lsb w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bfi64_getLsbD x (ubfx64 x lsb w) lsb w i hi]
  by_cases h : lsb ≤ i ∧ i < lsb + w
  · have hi_sub : i - lsb < 64 := by omega
    have hsub_w : i - lsb < w := by omega
    have hadd : lsb + (i - lsb) = i := by omega
    simp only [h, and_self, ite_true, ubfx64_getLsbD x lsb w (i - lsb) hi_sub,
               hsub_w, decide_true, Bool.and_true, hadd]
  · simp [h]

theorem ubfx_ubfx_compose (x : Word) (lsb1 w1 lsb2 w2 : Nat)
    (hinner : lsb2 + w2 ≤ w1) :
    ubfx64 (ubfx64 x lsb1 w1) lsb2 w2 = ubfx64 x (lsb1 + lsb2) w2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ubfx64_getLsbD _ lsb2 w2 i hi, ubfx64_getLsbD x (lsb1 + lsb2) w2 i hi]
  by_cases hiw2 : i < w2
  · by_cases hlt : lsb2 + i < 64
    · rw [ubfx64_getLsbD x lsb1 w1 (lsb2 + i) hlt]
      have hw1 : lsb2 + i < w1 := by omega
      have hadd : lsb1 + (lsb2 + i) = lsb1 + lsb2 + i := by omega
      simp [hiw2, hw1, hadd]
    · have hge1 : 64 ≤ lsb2 + i := by omega
      have hge2 : 64 ≤ lsb1 + lsb2 + i := by omega
      rw [word_getLsbD_ge _ _ hge1, word_getLsbD_ge _ _ hge2]
  · simp [hiw2]

theorem ubfx_ubfiz_same (x : Word) (lsb w : Nat) (hbound : lsb + w ≤ 64) :
    ubfx64 (ubfiz64 x lsb w) lsb w = x &&& lowMask w := by
  rw [← bfi_zero_dst_eq_ubfiz]
  exact ubfx_bfi_same 0#64 x lsb w hbound

theorem lowMask_and_lowMask (w1 w2 : Nat) :
    lowMask w1 &&& lowMask w2 = lowMask (min w1 w2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, lowMask_getLsbD w1 i hi, lowMask_getLsbD w2 i hi,
             lowMask_getLsbD (min w1 w2) i hi]
  by_cases h1 : i < w1 <;> by_cases h2 : i < w2
  · have hm : i < min w1 w2 := by omega
    simp [h1, h2, hm]
  · have hm : ¬ (i < min w1 w2) := by omega
    simp [h1, h2, hm]
  · have hm : ¬ (i < min w1 w2) := by omega
    simp [h1, h2, hm]
  · have hm : ¬ (i < min w1 w2) := by omega
    simp [h1, h2, hm]

theorem ubfx_redundant_wider_mask (x : Word) (lsb w1 w2 : Nat) (hle : w1 ≤ w2) :
    ubfx64 x lsb w1 &&& lowMask w2 = ubfx64 x lsb w1 := by
  unfold ubfx64
  rw [BitVec.and_assoc, lowMask_and_lowMask, Nat.min_eq_left hle]

theorem ubfx_idempotent_mask (x : Word) (lsb w : Nat) :
    ubfx64 x lsb w &&& lowMask w = ubfx64 x lsb w :=
  ubfx_redundant_wider_mask x lsb w w (Nat.le_refl w)

theorem shl_shl_compose (x : Word) (a b : Nat) :
    (x <<< a) <<< b = x <<< (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hb : i < b
  · have hab : i < a + b := by omega
    simp [hb, hab]
  · have hsub_lt : i - b < 64 := by omega
    by_cases ha : i - b < a
    · have hab : i < a + b := by omega
      simp [hb, hsub_lt, ha, hab]
    · have hnab : ¬ (i < a + b) := by omega
      have hidx : i - b - a = i - (a + b) := by omega
      simp [hb, hsub_lt, ha, hnab, hidx]

theorem ushr_ushr_compose (x : Word) (a b : Nat) :
    (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight]
  have h : a + (b + i) = a + b + i := by omega
  rw [h]

theorem sshr_sshr_compose (x : Word) (a b : Nat) :
    (x.sshiftRight a).sshiftRight b = x.sshiftRight (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hnotge : ¬ (64 ≤ i) := by omega
  simp only [BitVec.getLsbD_sshiftRight, hnotge, decide_false, Bool.not_false, Bool.true_and,
             word_msb_eq_getLsbD_63]
  have h63notge : ¬ (64 ≤ 63) := by omega
  by_cases hbi : b + i < 64
  · have hnotge_bi : ¬ (64 ≤ b + i) := by omega
    simp only [hbi, ite_true, hnotge_bi, decide_false, Bool.not_false, Bool.true_and]
    have hadd : a + (b + i) = a + b + i := by omega
    rw [hadd]
  · have hnabi : ¬ (a + b + i < 64) := by omega
    simp only [hbi, hnabi, ite_false, h63notge, decide_false, Bool.not_false, Bool.true_and]
    by_cases ha : a + 63 < 64
    · have ha0 : a = 0 := by omega
      subst ha0
      simp
    · simp [ha]

theorem sbfx_eq_ubfx_when_sign_zero (x : Word) (lsb w : Nat)
    (hw : 1 ≤ w) (hbound : lsb + w ≤ 64)
    (hsign : x.getLsbD (lsb + w - 1) = false) :
    sbfx64 x lsb w = ubfx64 x lsb w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sbfx64_getLsbD x lsb w i hw hbound hi, ubfx64_getLsbD x lsb w i hi]
  by_cases hiw : i < w
  · simp [hiw]
  · simp [hiw, hsign]

/-! ## 7. Verified Mask Recognizer, Expression Folder & Low-ZIR A9 Peephole Pass -/

def lowMaskWidthAux (m : Word) : Nat → Option Nat
  | 0 => none
  | w + 1 => if m == lowMask (w + 1) then some (w + 1) else lowMaskWidthAux m w

def lowMaskWidth? (m : Word) : Option Nat :=
  lowMaskWidthAux m 64

theorem lowMaskWidthAux_sound (m : Word) :
    ∀ (fuel w : Nat),
      lowMaskWidthAux m fuel = some w →
      m = lowMask w ∧ 1 ≤ w ∧ w ≤ fuel
  | 0, _, h => by simp [lowMaskWidthAux] at h
  | fuel + 1, w, h => by
    unfold lowMaskWidthAux at h
    cases heq : (m == lowMask (fuel + 1))
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      rcases lowMaskWidthAux_sound m fuel w h with ⟨hm, h1, hle⟩
      exact ⟨hm, h1, by omega⟩
    · simp only [heq, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨beq_iff_eq.1 heq, by omega, by omega⟩

theorem lowMaskWidth?_sound (m : Word) (w : Nat) (h : lowMaskWidth? m = some w) :
    m = lowMask w ∧ 1 ≤ w ∧ w ≤ 64 :=
  lowMaskWidthAux_sound m 64 w h

def shiftedMaskWidthAux (m : Word) (lsb : Nat) : Nat → Option Nat
  | 0 => none
  | w + 1 =>
    if m == (lowMask (w + 1) <<< lsb) then some (w + 1) else shiftedMaskWidthAux m lsb w

def shiftedMaskWidth? (m : Word) (lsb : Nat) : Option Nat :=
  shiftedMaskWidthAux m lsb 64

theorem shiftedMaskWidthAux_sound (m : Word) (lsb : Nat) :
    ∀ (fuel w : Nat),
      shiftedMaskWidthAux m lsb fuel = some w →
      m = lowMask w <<< lsb ∧ 1 ≤ w ∧ w ≤ fuel
  | 0, _, h => by simp [shiftedMaskWidthAux] at h
  | fuel + 1, w, h => by
    unfold shiftedMaskWidthAux at h
    cases heq : (m == (lowMask (fuel + 1) <<< lsb))
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      rcases shiftedMaskWidthAux_sound m lsb fuel w h with ⟨hm, h1, hle⟩
      exact ⟨hm, h1, by omega⟩
    · simp only [heq, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨beq_iff_eq.1 heq, by omega, by omega⟩

theorem shiftedMaskWidth?_sound (m : Word) (lsb w : Nat)
    (h : shiftedMaskWidth? m lsb = some w) :
    m = lowMask w <<< lsb ∧ 1 ≤ w ∧ w ≤ 64 :=
  shiftedMaskWidthAux_sound m lsb 64 w h

inductive BitfieldExpr where
  | var (v : VReg)
  | const (c : Word)
  | and (a b : BitfieldExpr)
  | or (a b : BitfieldExpr)
  | not (a : BitfieldExpr)
  | shl (a : BitfieldExpr) (s : Nat)
  | ushr (a : BitfieldExpr) (s : Nat)
  | sshr (a : BitfieldExpr) (s : Nat)
  | ubfx (a : BitfieldExpr) (lsb width : Nat)
  | sbfx (a : BitfieldExpr) (lsb width : Nat)
  | ubfiz (a : BitfieldExpr) (lsb width : Nat)
  | bfi (dst src : BitfieldExpr) (lsb width : Nat)
  deriving DecidableEq, Repr

def evalBfExpr (env : VReg → Word) : BitfieldExpr → Word
  | .var v => env v
  | .const c => c
  | .and a b => evalBfExpr env a &&& evalBfExpr env b
  | .or a b => evalBfExpr env a ||| evalBfExpr env b
  | .not a => ~~~(evalBfExpr env a)
  | .shl a s => evalBfExpr env a <<< s
  | .ushr a s => evalBfExpr env a >>> s
  | .sshr a s => (evalBfExpr env a).sshiftRight s
  | .ubfx a l w => ubfx64 (evalBfExpr env a) l w
  | .sbfx a l w => sbfx64 (evalBfExpr env a) l w
  | .ubfiz a l w => ubfiz64 (evalBfExpr env a) l w
  | .bfi d s l w => bfi64 (evalBfExpr env d) (evalBfExpr env s) l w

def foldBfStep : BitfieldExpr → BitfieldExpr
  | .and (.ushr x lsb) (.const m) =>
    match lowMaskWidth? m with
    | some w => .ubfx x lsb (min w (64 - lsb))
    | none => .and (.ushr x lsb) (.const m)
  | .and (.shl x lsb) (.const m) =>
    match shiftedMaskWidth? m lsb with
    | some w => .ubfiz x lsb w
    | none => .and (.shl x lsb) (.const m)
  | .and (.ubfx x lsb w1) (.const m) =>
    match lowMaskWidth? m with
    | some w2 => if w1 ≤ w2 then .ubfx x lsb w1 else .and (.ubfx x lsb w1) (.const m)
    | none => .and (.ubfx x lsb w1) (.const m)
  | .and x (.const m) =>
    match lowMaskWidth? m with
    | some w => .ubfx x 0 w
    | none => .and x (.const m)
  | .ushr (.and x (.const m)) lsb =>
    match lowMaskWidth? (m >>> lsb) with
    | some w => .ubfx x lsb w
    | none => .ushr (.and x (.const m)) lsb
  | .ushr (.shl x kl) kr =>
    if kl ≤ kr ∧ kr < 64 then .ubfx x (kr - kl) (64 - kr)
    else if kr ≤ kl ∧ kl < 64 then .ubfiz x (kl - kr) (64 - kl)
    else .ushr (.shl x kl) kr
  | .ushr (.ushr x a) b => .ushr x (a + b)
  | .sshr (.shl x kl) kr =>
    if kl ≤ kr ∧ kr < 64 then .sbfx x (kr - kl) (64 - kr)
    else .sshr (.shl x kl) kr
  | .sshr (.sshr x a) b => .sshr x (a + b)
  | .shl (.and x (.const m)) lsb =>
    match lowMaskWidth? m with
    | some w => .ubfiz x lsb w
    | none => .shl (.and x (.const m)) lsb
  | .shl (.shl x a) b => .shl x (a + b)
  | .ubfx (.ubfx x lsb1 w1) lsb2 w2 =>
    if lsb2 + w2 ≤ w1 then .ubfx x (lsb1 + lsb2) w2
    else .ubfx (.ubfx x lsb1 w1) lsb2 w2
  | .bfi (.const c) src lsb w =>
    if c == 0#64 then .ubfiz src lsb w else .bfi (.const c) src lsb w
  | e => e

theorem foldBfStep_sound (env : VReg → Word) (e : BitfieldExpr) :
    evalBfExpr env (foldBfStep e) = evalBfExpr env e := by
  match e with
  | .and (.ushr x lsb) (.const m) =>
    simp only [foldBfStep]
    cases h : lowMaskWidth? m with
    | none => rfl
    | some w =>
      rcases lowMaskWidth?_sound m w h with ⟨hm, _, _⟩
      simp only [evalBfExpr, hm]
      exact (fold_shr_and_to_ubfx (evalBfExpr env x) lsb w).symm
  | .and (.shl x lsb) (.const m) =>
    simp only [foldBfStep]
    cases h : shiftedMaskWidth? m lsb with
    | none => rfl
    | some w =>
      rcases shiftedMaskWidth?_sound m lsb w h with ⟨hm, _, _⟩
      simp only [evalBfExpr, hm]
      exact (fold_shl_and_to_ubfiz (evalBfExpr env x) lsb w).symm
  | .and (.ubfx x lsb w1) (.const m) =>
    simp only [foldBfStep]
    cases h : lowMaskWidth? m with
    | none => rfl
    | some w2 =>
      rcases lowMaskWidth?_sound m w2 h with ⟨hm, _, _⟩
      by_cases hle : w1 ≤ w2
      · simp only [hle, ite_true, evalBfExpr, hm]
        exact (ubfx_redundant_wider_mask (evalBfExpr env x) lsb w1 w2 hle).symm
      · simp only [hle, ite_false]
  | .and (.var v) (.const m)
  | .and (.const c) (.const m)
  | .and (.and _ _) (.const m)
  | .and (.or _ _) (.const m)
  | .and (.not _) (.const m)
  | .and (.sshr _ _) (.const m)
  | .and (.sbfx _ _ _) (.const m)
  | .and (.ubfiz _ _ _) (.const m)
  | .and (.bfi _ _ _ _) (.const m) =>
    simp only [foldBfStep]
    cases h : lowMaskWidth? m with
    | none => rfl
    | some w =>
      rcases lowMaskWidth?_sound m w h with ⟨hm, _, _⟩
      simp only [evalBfExpr, hm]
      exact (fold_zext_mask_to_ubfx _ w).symm
  | .ushr (.and x (.const m)) lsb =>
    simp only [foldBfStep]
    cases h : lowMaskWidth? (m >>> lsb) with
    | none => rfl
    | some w =>
      rcases lowMaskWidth?_sound (m >>> lsb) w h with ⟨hm, _, _⟩
      simp only [evalBfExpr]
      exact (fold_and_shr_to_ubfx (evalBfExpr env x) m lsb w hm).symm
  | .ushr (.shl x kl) kr =>
    simp only [foldBfStep]
    by_cases h1 : kl ≤ kr ∧ kr < 64
    · simp only [h1, and_self, ite_true, evalBfExpr]
      exact (fold_shl_ushr_to_ubfx (evalBfExpr env x) kl kr h1.1 h1.2).symm
    · simp only [h1, ite_false]
      by_cases h2 : kr ≤ kl ∧ kl < 64
      · simp only [h2, and_self, ite_true, evalBfExpr]
        exact (fold_shl_ushr_to_ubfiz (evalBfExpr env x) kl kr h2.1 h2.2).symm
      · simp only [h2, ite_false]
  | .ushr (.ushr x a) b =>
    simp only [foldBfStep, evalBfExpr]
    exact (ushr_ushr_compose (evalBfExpr env x) a b).symm
  | .sshr (.shl x kl) kr =>
    simp only [foldBfStep]
    by_cases h1 : kl ≤ kr ∧ kr < 64
    · simp only [h1, and_self, ite_true, evalBfExpr]
      exact (fold_shl_sshr_to_sbfx (evalBfExpr env x) kl kr h1.1 h1.2).symm
    · simp only [h1, ite_false]
  | .sshr (.sshr x a) b =>
    simp only [foldBfStep, evalBfExpr]
    exact (sshr_sshr_compose (evalBfExpr env x) a b).symm
  | .shl (.and x (.const m)) lsb =>
    simp only [foldBfStep]
    cases h : lowMaskWidth? m with
    | none => rfl
    | some w =>
      rcases lowMaskWidth?_sound m w h with ⟨hm, _, _⟩
      simp only [evalBfExpr, hm]
      exact (fold_and_shl_to_ubfiz (evalBfExpr env x) lsb w).symm
  | .shl (.shl x a) b =>
    simp only [foldBfStep, evalBfExpr]
    exact (shl_shl_compose (evalBfExpr env x) a b).symm
  | .ubfx (.ubfx x lsb1 w1) lsb2 w2 =>
    simp only [foldBfStep]
    by_cases h1 : lsb2 + w2 ≤ w1
    · simp only [h1, ite_true, evalBfExpr]
      exact (ubfx_ubfx_compose (evalBfExpr env x) lsb1 w1 lsb2 w2 h1).symm
    · simp only [h1, ite_false]
  | .bfi (.const c) src lsb w =>
    simp only [foldBfStep]
    cases h0 : (c == 0#64)
    · simp only [Bool.false_eq_true, ite_false]
    · have hc : c = 0#64 := beq_iff_eq.1 h0
      simp only [ite_true, evalBfExpr, hc]
      exact (bfi_zero_dst_eq_ubfiz (evalBfExpr env src) lsb w).symm
  | .var _ | .const _
  | .and _ (.var _) | .and _ (.and _ _) | .and _ (.or _ _) | .and _ (.not _)
  | .and _ (.shl _ _) | .and _ (.ushr _ _) | .and _ (.sshr _ _)
  | .and _ (.ubfx _ _ _) | .and _ (.sbfx _ _ _) | .and _ (.ubfiz _ _ _)
  | .and _ (.bfi _ _ _ _)
  | .or _ _ | .not _
  | .shl (.var _) _ | .shl (.const _) _ | .shl (.and _ (.var _)) _
  | .shl (.and _ (.and _ _)) _ | .shl (.and _ (.or _ _)) _ | .shl (.and _ (.not _)) _
  | .shl (.and _ (.shl _ _)) _ | .shl (.and _ (.ushr _ _)) _ | .shl (.and _ (.sshr _ _)) _
  | .shl (.and _ (.ubfx _ _ _)) _ | .shl (.and _ (.sbfx _ _ _)) _
  | .shl (.and _ (.ubfiz _ _ _)) _ | .shl (.and _ (.bfi _ _ _ _)) _
  | .shl (.or _ _) _ | .shl (.not _) _ | .shl (.ushr _ _) _ | .shl (.sshr _ _) _
  | .shl (.ubfx _ _ _) _ | .shl (.sbfx _ _ _) _ | .shl (.ubfiz _ _ _) _ | .shl (.bfi _ _ _ _) _
  | .ushr (.var _) _ | .ushr (.const _) _ | .ushr (.and _ (.var _)) _
  | .ushr (.and _ (.and _ _)) _ | .ushr (.and _ (.or _ _)) _ | .ushr (.and _ (.not _)) _
  | .ushr (.and _ (.shl _ _)) _ | .ushr (.and _ (.ushr _ _)) _ | .ushr (.and _ (.sshr _ _)) _
  | .ushr (.and _ (.ubfx _ _ _)) _ | .ushr (.and _ (.sbfx _ _ _)) _
  | .ushr (.and _ (.ubfiz _ _ _)) _ | .ushr (.and _ (.bfi _ _ _ _)) _
  | .ushr (.or _ _) _ | .ushr (.not _) _ | .ushr (.sshr _ _) _
  | .ushr (.ubfx _ _ _) _ | .ushr (.sbfx _ _ _) _ | .ushr (.ubfiz _ _ _) _
  | .ushr (.bfi _ _ _ _) _
  | .sshr (.var _) _ | .sshr (.const _) _ | .sshr (.and _ _) _ | .sshr (.or _ _) _
  | .sshr (.not _) _ | .sshr (.ushr _ _) _ | .sshr (.ubfx _ _ _) _ | .sshr (.sbfx _ _ _) _
  | .sshr (.ubfiz _ _ _) _ | .sshr (.bfi _ _ _ _) _
  | .ubfx (.var _) _ _ | .ubfx (.const _) _ _ | .ubfx (.and _ _) _ _ | .ubfx (.or _ _) _ _
  | .ubfx (.not _) _ _ | .ubfx (.shl _ _) _ _ | .ubfx (.ushr _ _) _ _ | .ubfx (.sshr _ _) _ _
  | .ubfx (.sbfx _ _ _) _ _ | .ubfx (.ubfiz _ _ _) _ _ | .ubfx (.bfi _ _ _ _) _ _
  | .sbfx _ _ _ | .ubfiz _ _ _
  | .bfi (.var _) _ _ _ | .bfi (.and _ _) _ _ _ | .bfi (.or _ _) _ _ _ | .bfi (.not _) _ _ _
  | .bfi (.shl _ _) _ _ _ | .bfi (.ushr _ _) _ _ _ | .bfi (.sshr _ _) _ _ _
  | .bfi (.ubfx _ _ _) _ _ _ | .bfi (.sbfx _ _ _) _ _ _ | .bfi (.ubfiz _ _ _) _ _ _
  | .bfi (.bfi _ _ _ _) _ _ _ =>
    simp [foldBfStep]

def foldBfExprAux : BitfieldExpr → BitfieldExpr
  | .var v => .var v
  | .const c => .const c
  | .and a b => foldBfStep (.and (foldBfExprAux a) (foldBfExprAux b))
  | .or a b => foldBfStep (.or (foldBfExprAux a) (foldBfExprAux b))
  | .not a => foldBfStep (.not (foldBfExprAux a))
  | .shl a s => foldBfStep (.shl (foldBfExprAux a) s)
  | .ushr a s => foldBfStep (.ushr (foldBfExprAux a) s)
  | .sshr a s => foldBfStep (.sshr (foldBfExprAux a) s)
  | .ubfx a l w => foldBfStep (.ubfx (foldBfExprAux a) l w)
  | .sbfx a l w => foldBfStep (.sbfx (foldBfExprAux a) l w)
  | .ubfiz a l w => foldBfStep (.ubfiz (foldBfExprAux a) l w)
  | .bfi d s l w => foldBfStep (.bfi (foldBfExprAux d) (foldBfExprAux s) l w)

def foldBfExpr (cryptosafe : Bool) (e : BitfieldExpr) : BitfieldExpr :=
  if cryptosafe then e else foldBfExprAux e

theorem foldBfExprAux_sound (env : VReg → Word) :
    ∀ e : BitfieldExpr, evalBfExpr env (foldBfExprAux e) = evalBfExpr env e
  | .var _ => rfl
  | .const _ => rfl
  | .and a b => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr,
               foldBfExprAux_sound env a, foldBfExprAux_sound env b]
  | .or a b => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr,
               foldBfExprAux_sound env a, foldBfExprAux_sound env b]
  | .not a => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr, foldBfExprAux_sound env a]
  | .shl a s => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr, foldBfExprAux_sound env a]
  | .ushr a s => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr, foldBfExprAux_sound env a]
  | .sshr a s => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr, foldBfExprAux_sound env a]
  | .ubfx a l w => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr, foldBfExprAux_sound env a]
  | .sbfx a l w => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr, foldBfExprAux_sound env a]
  | .ubfiz a l w => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr, foldBfExprAux_sound env a]
  | .bfi d s l w => by
    simp only [foldBfExprAux, foldBfStep_sound, evalBfExpr,
               foldBfExprAux_sound env d, foldBfExprAux_sound env s]

theorem foldBfExpr_sound (cryptosafe : Bool) (env : VReg → Word) (e : BitfieldExpr) :
    evalBfExpr env (foldBfExpr cryptosafe e) = evalBfExpr env e := by
  unfold foldBfExpr
  cases cryptosafe
  · exact foldBfExprAux_sound env e
  · rfl

theorem foldBfExpr_cryptosafe_noop (e : BitfieldExpr) :
    foldBfExpr true e = e := rfl

/-! ### 7b. Low-ZIR Basic-Block Peephole Pass for FTLC A9 Bitfield Folding -/

def foldA9Pair? (i1 i2 : IrInstr) : Option IrInstr :=
  if i1.secret || i2.secret || i1.dst != i2.dst then none
  else
    let d := i1.dst
    match i1.op, i2.op with
    | .shl x kl, .ushr y kr =>
      if y == d then
        if kl ≤ kr ∧ kr < 64 then some { dst := d, op := .ubfx x (kr - kl) (64 - kr), secret := false }
        else if kr ≤ kl ∧ kl < 64 then some { dst := d, op := .ubfiz x (kl - kr) (64 - kl), secret := false }
        else none
      else none
    | .shl x kl, .sshr y kr =>
      if y == d && decide (kl ≤ kr ∧ kr < 64) then
        some { dst := d, op := .sbfx x (kr - kl) (64 - kr), secret := false }
      else none
    | .shl x a, .shl y b =>
      if y == d then some { dst := d, op := .shl x (a + b), secret := false } else none
    | .ushr x a, .ushr y b =>
      if y == d then some { dst := d, op := .ushr x (a + b), secret := false } else none
    | .sshr x a, .sshr y b =>
      if y == d then some { dst := d, op := .sshr x (a + b), secret := false } else none
    | .ubfx x l1 w1, .ubfx y l2 w2 =>
      if y == d && decide (l2 + w2 ≤ w1) then
        some { dst := d, op := .ubfx x (l1 + l2) w2, secret := false }
      else none
    | _, _ => none

theorem foldA9Pair?_sound (cm : Nat → Word → Word) (vs : VRegState)
    (i1 i2 fused : IrInstr) (hf : foldA9Pair? i1 i2 = some fused) :
    execVRegList cm vs [fused] = execVRegList cm vs [i1, i2] := by
  unfold foldA9Pair? at hf
  by_cases hguard : (i1.secret || i2.secret || i1.dst != i2.dst) = true
  · simp [hguard] at hf
  · simp only [hguard, Bool.false_eq_true, ite_false] at hf
    have hdst : i1.dst = i2.dst := by
      simp only [Bool.or_eq_true, bne_iff_ne] at hguard
      cases hdeq : decide (i1.dst = i2.dst)
      · have hne : i1.dst ≠ i2.dst := of_decide_eq_false hdeq
        exact False.elim (hguard (Or.inr hne))
      · exact of_decide_eq_true hdeq
    cases hop1 : i1.op <;> cases hop2 : i2.op <;> simp only [hop1, hop2] at hf
    all_goals try contradiction
    · rename_i x a y b
      by_cases hy : (y == i1.dst) = true
      · have hyd : y = i1.dst := beq_iff_eq.1 hy
        simp only [hy, ite_true, Option.some.injEq] at hf
        subst hf; subst hyd
        simp only [execVRegList, stepVReg, evalOpVal, evalOpTrace, opWritesDst,
                   hop1, hop2, hdst, ite_true, List.append_nil]
        congr 1; funext r
        by_cases hr : r = i2.dst
        · subst hr; simp [shl_shl_compose]
        · simp [hr]
      · simp [hy] at hf
    · rename_i x kl y kr
      by_cases hy : (y == i1.dst) = true
      · have hyd : y = i1.dst := beq_iff_eq.1 hy
        simp only [hy, ite_true] at hf
        by_cases h1 : kl ≤ kr ∧ kr < 64
        · simp only [h1, and_self, ite_true, Option.some.injEq] at hf
          subst hf; subst hyd
          simp only [execVRegList, stepVReg, evalOpVal, evalOpTrace, opWritesDst,
                     hop1, hop2, hdst, ite_true, List.append_nil]
          congr 1; funext r
          by_cases hr : r = i2.dst
          · subst hr; simp [fold_shl_ushr_to_ubfx _ kl kr h1.1 h1.2]
          · simp [hr]
        · simp only [h1, ite_false] at hf
          by_cases h2 : kr ≤ kl ∧ kl < 64
          · simp only [h2, and_self, ite_true, Option.some.injEq] at hf
            subst hf; subst hyd
            simp only [execVRegList, stepVReg, evalOpVal, evalOpTrace, opWritesDst,
                       hop1, hop2, hdst, ite_true, List.append_nil]
            congr 1; funext r
            by_cases hr : r = i2.dst
            · subst hr; simp [fold_shl_ushr_to_ubfiz _ kl kr h2.1 h2.2]
            · simp [hr]
          · simp [h2] at hf
      · simp [hy] at hf
    · rename_i x kl y kr
      cases hcond : ((y == i1.dst) && decide (kl ≤ kr ∧ kr < 64))
      · simp only [hcond, Bool.false_eq_true, ite_false] at hf; contradiction
      · simp only [hcond, ite_true, Option.some.injEq] at hf
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hyd, hle, hkr⟩
        subst hf; subst hyd
        simp only [execVRegList, stepVReg, evalOpVal, evalOpTrace, opWritesDst,
                   hop1, hop2, hdst, ite_true, List.append_nil]
        congr 1; funext r
        by_cases hr : r = i2.dst
        · subst hr; simp [fold_shl_sshr_to_sbfx _ kl kr hle hkr]
        · simp [hr]
    · rename_i x a y b
      by_cases hy : (y == i1.dst) = true
      · have hyd : y = i1.dst := beq_iff_eq.1 hy
        simp only [hy, ite_true, Option.some.injEq] at hf
        subst hf; subst hyd
        simp only [execVRegList, stepVReg, evalOpVal, evalOpTrace, opWritesDst,
                   hop1, hop2, hdst, ite_true, List.append_nil]
        congr 1; funext r
        by_cases hr : r = i2.dst
        · subst hr; simp [ushr_ushr_compose]
        · simp [hr]
      · simp [hy] at hf
    · rename_i x a y b
      by_cases hy : (y == i1.dst) = true
      · have hyd : y = i1.dst := beq_iff_eq.1 hy
        simp only [hy, ite_true, Option.some.injEq] at hf
        subst hf; subst hyd
        simp only [execVRegList, stepVReg, evalOpVal, evalOpTrace, opWritesDst,
                   hop1, hop2, hdst, ite_true, List.append_nil]
        congr 1; funext r
        by_cases hr : r = i2.dst
        · subst hr; simp [sshr_sshr_compose]
        · simp [hr]
      · simp [hy] at hf
    · rename_i x l1 w1 y l2 w2
      cases hcond : ((y == i1.dst) && decide (l2 + w2 ≤ w1))
      · simp only [hcond, Bool.false_eq_true, ite_false] at hf; contradiction
      · simp only [hcond, ite_true, Option.some.injEq] at hf
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hyd, hle⟩
        subst hf; subst hyd
        simp only [execVRegList, stepVReg, evalOpVal, evalOpTrace, opWritesDst,
                   hop1, hop2, hdst, ite_true, List.append_nil]
        congr 1; funext r
        by_cases hr : r = i2.dst
        · subst hr; simp [ubfx_ubfx_compose _ l1 w1 l2 w2 hle]
        · simp [hr]

def foldA9List : List IrInstr → List IrInstr
  | [] => []
  | [i] => [i]
  | i1 :: i2 :: rest =>
    match foldA9Pair? i1 i2 with
    | some fused => fused :: foldA9List rest
    | none => i1 :: foldA9List (i2 :: rest)

def foldA9Prog (prog : LowZirProg) : LowZirProg :=
  if prog.cryptosafe then prog else { prog with instrs := foldA9List prog.instrs }

theorem execVRegList_append (cm : Nat → Word → Word) :
    ∀ (xs ys : List IrInstr) (vs : VRegState),
      execVRegList cm vs (xs ++ ys) =
        let (vs1, tr1) := execVRegList cm vs xs
        let (vs2, tr2) := execVRegList cm vs1 ys
        (vs2, tr1 ++ tr2)
  | [], ys, vs => by simp [execVRegList]
  | x :: xs, ys, vs => by
    simp only [List.cons_append, execVRegList, execVRegList_append cm xs ys, List.append_assoc]

theorem foldA9List_preserves_exec (cm : Nat → Word → Word) :
    ∀ (instrs : List IrInstr) (vs : VRegState),
      execVRegList cm vs (foldA9List instrs) = execVRegList cm vs instrs
  | [], _ => rfl
  | [_], _ => rfl
  | i1 :: i2 :: rest, vs => by
    simp only [foldA9List]
    cases hf : foldA9Pair? i1 i2 with
    | some fused =>
      dsimp only
      have hpair := foldA9Pair?_sound cm vs i1 i2 fused hf
      have h1 : fused :: foldA9List rest = [fused] ++ foldA9List rest := rfl
      have h2 : i1 :: i2 :: rest = [i1, i2] ++ rest := rfl
      rw [h1, h2, execVRegList_append, execVRegList_append, hpair]
      simp only [foldA9List_preserves_exec cm rest]
    | none =>
      dsimp only
      have h1 : i1 :: foldA9List (i2 :: rest) = [i1] ++ foldA9List (i2 :: rest) := rfl
      have h2 : i1 :: i2 :: rest = [i1] ++ (i2 :: rest) := rfl
      rw [h1, h2, execVRegList_append, execVRegList_append]
      simp only [foldA9List_preserves_exec cm (i2 :: rest)]

theorem foldA9Prog_preserves_exec (prog : LowZirProg) (vs0 : VRegState) :
    execProg (foldA9Prog prog) vs0 = execProg prog vs0 := by
  unfold foldA9Prog execProg
  cases prog.cryptosafe
  · exact foldA9List_preserves_exec prog.calleeModel prog.instrs vs0
  · rfl

theorem foldA9Prog_cryptosafe_noop (prog : LowZirProg) (hcs : prog.cryptosafe = true) :
    foldA9Prog prog = prog := by
  simp [foldA9Prog, hcs]

/-! ## 8. End-to-End Combined FTLC A9 + A7 Pipeline Composition Theorem -/

theorem ftlc_a9_then_a7_preserves_trace
    (prog : LowZirProg)
    (iv : VReg → LiveInterval)
    (cfg : RegModelCfg) (vregs : List VReg)
    (alloc0 : VReg → PReg) (moves : List (VReg × VReg))
    (vs0 : VRegState) (ps0 : PRegState)
    (hcov : CoversLiveVRegs iv vregs)
    (hlive : SoundLiveness iv (foldA9Prog prog))
    (hvalid0 : ValidAlloc iv cfg (foldA9Prog prog) alloc0)
    (hinit : StateAgreeAt iv (coalescePass (foldA9Prog prog) iv cfg vregs alloc0 moves) vs0 ps0 0) :
    let prog1 := foldA9Prog prog
    let alloc' := coalescePass prog1 iv cfg vregs alloc0 moves
    let prog2 := elimCoalescedMoves prog1 alloc'
    (execPhysProg prog2 cfg alloc' ps0).2 = (execProg prog vs0).2 := by
  intro prog1 alloc' prog2
  have ha7 : (execPhysProg prog2 cfg alloc' ps0).2 = (execProg prog1 vs0).2 :=
    ftlc_a7_coalesce_and_elim_preserves_trace prog1 iv cfg vregs alloc0 moves vs0 ps0
      hcov hlive hvalid0 hinit
  have ha9 : (execProg prog1 vs0).2 = (execProg prog vs0).2 :=
    congrArg Prod.snd (foldA9Prog_preserves_exec prog vs0)
  exact ha7.trans ha9

/-! ## 9. Concrete, Mechanized Counterexample Refutations (Pure Init, Zero `native_decide`) -/

def exRegCfg : RegModelCfg :=
  { callerSaved := fun p => p == 0 || p == 1
    isReserved := fun p => p == 18
    clobberVal := fun _ _ => 0xDEAD#64 }

/-- Counterexample 1 (A7 Overlapping Live-Interval Coalescing Corruption). -/
theorem counterexample_1_overlapping_coalesce_corrupts :
    let prog : LowZirProg :=
      { instrs := [
          { dst := 0, op := .const 10#64 },
          { dst := 1, op := .const 20#64 },
          { dst := 2, op := .add 0 1 },
          { dst := 2, op := .ret 2 }
        ] }
    let iv : VReg → LiveInterval := fun v =>
      if v = 0 then ⟨1, 3⟩ else if v = 1 then ⟨2, 3⟩ else if v = 2 then ⟨3, 4⟩ else ⟨0, 0⟩
    let allocGood : VReg → PReg := fun v => if v = 1 then 1 else 0
    let allocBad : VReg → PReg := rebindVReg allocGood 1 0
    intervalsOverlap (iv 1) (iv 0) = true ∧
    canCoalesceMove prog iv exRegCfg allocGood [0, 1, 2] 1 0 = false ∧
    (execProg prog (fun _ => 0#64)).2 = [.retEv 30#64] ∧
    (execPhysProg prog exRegCfg allocBad (fun _ => 0#64)).2 = [.retEv 40#64] ∧
    (execPhysProg prog exRegCfg allocBad (fun _ => 0#64)).2 ≠
      (execProg prog (fun _ => 0#64)).2 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · decide

/-- Counterexample 2 (A7 Call-Clobbered Register Coalescing Corruption). -/
theorem counterexample_2_call_clobber_coalesce_corrupts :
    let prog : LowZirProg :=
      { instrs := [
          { dst := 0, op := .const 7#64 },
          { dst := 1, op := .mov 0 },
          { dst := 2, op := .call 1 1 },
          { dst := 3, op := .add 1 2 },
          { dst := 3, op := .ret 3 }
        ] }
    let iv : VReg → LiveInterval := fun v =>
      if v = 0 then ⟨1, 2⟩ else if v = 1 then ⟨2, 4⟩
      else if v = 2 then ⟨3, 4⟩ else if v = 3 then ⟨4, 5⟩ else ⟨0, 0⟩
    let allocGood : VReg → PReg := fun v =>
      if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 1 else 0
    let allocBad : VReg → PReg := rebindVReg allocGood 1 0
    intervalsOverlap (iv 1) (iv 0) = false ∧
    crossesAnyCallAux (iv 1) 0 prog.instrs = true ∧
    canCoalesceMove prog iv exRegCfg allocGood [0, 1, 2, 3] 1 0 = false ∧
    (execProg prog (fun _ => 0#64)).2 = [.callEv 1 7#64 7#64, .retEv 14#64] ∧
    (execPhysProg prog exRegCfg allocBad (fun _ => 0#64)).2 =
      [.callEv 1 7#64 7#64, .retEv (0xDEAD#64 + 7#64)] ∧
    (execPhysProg prog exRegCfg allocBad (fun _ => 0#64)).2 ≠
      (execProg prog (fun _ => 0#64)).2 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · decide

/-- Counterexample 3 (A7 Dead-Def Clobber Corruption). -/
theorem counterexample_3_dead_def_clobber_corrupts :
    let prog : LowZirProg :=
      { instrs := [
          { dst := 0, op := .const 42#64 },
          { dst := 1, op := .const 99#64 },
          { dst := 0, op := .ret 0 }
        ] }
    let allocBad : VReg → PReg := fun _ => 0
    (execProg prog (fun _ => 0#64)).2 = [.retEv 42#64] ∧
    (execPhysProg prog exRegCfg allocBad (fun _ => 0#64)).2 = [.retEv 99#64] ∧
    (execPhysProg prog exRegCfg allocBad (fun _ => 0#64)).2 ≠
      (execProg prog (fun _ => 0#64)).2 := by
  refine ⟨rfl, rfl, by decide⟩

/-- Counterexample 4 (A7 Reserved Register `x18` Exclusion). -/
theorem counterexample_4_reserved_reg_rejected :
    let prog : LowZirProg :=
      { instrs := [{ dst := 0, op := .const 5#64 }, { dst := 1, op := .mov 0 }, { dst := 1, op := .ret 1 }] }
    let iv : VReg → LiveInterval := fun v =>
      if v = 0 then ⟨1, 2⟩ else if v = 1 then ⟨2, 3⟩ else ⟨0, 0⟩
    let alloc : VReg → PReg := fun v => if v = 0 then 18 else 2
    intervalsOverlap (iv 1) (iv 0) = false ∧
    canCoalesceMove prog iv exRegCfg alloc [0, 1] 1 0 = false := by
  exact ⟨by decide, by decide⟩

/-- Counterexample 5 (A7 `@cryptosafe` & `#secret` Fail-Closed Rejection). -/
theorem counterexample_5_cryptosafe_and_secret_rejected :
    let progCS : LowZirProg :=
      { instrs := [{ dst := 0, op := .const 5#64 }, { dst := 1, op := .mov 0 }, { dst := 1, op := .ret 1 }],
        cryptosafe := true }
    let progSec : LowZirProg :=
      { instrs := [{ dst := 0, op := .const 5#64, secret := true }, { dst := 1, op := .mov 0 }, { dst := 1, op := .ret 1 }],
        cryptosafe := false }
    let iv : VReg → LiveInterval := fun v =>
      if v = 0 then ⟨1, 2⟩ else if v = 1 then ⟨2, 3⟩ else ⟨0, 0⟩
    let alloc : VReg → PReg := fun v => if v = 0 then 2 else 3
    canCoalesceMove progCS iv exRegCfg alloc [0, 1] 1 0 = false ∧
    canCoalesceMove progSec iv exRegCfg alloc [0, 1] 1 0 = false := by
  exact ⟨by decide, by decide⟩

/-- Witness 6 (A7 Positive Witness — Valid Copy Coalescing Eliminates Move). -/
theorem witness_6_valid_coalesce_eliminates_move :
    let prog : LowZirProg :=
      { instrs := [{ dst := 0, op := .const 123#64 }, { dst := 1, op := .mov 0 }, { dst := 1, op := .ret 1 }] }
    let iv : VReg → LiveInterval := fun v =>
      if v = 0 then ⟨1, 2⟩ else if v = 1 then ⟨2, 3⟩ else ⟨0, 0⟩
    let alloc0 : VReg → PReg := fun v => if v = 0 then 2 else 3
    let alloc1 := coalesceMoveOnce prog iv exRegCfg [0, 1] alloc0 1 0
    canCoalesceMove prog iv exRegCfg alloc0 [0, 1] 1 0 = true ∧
    countEmittedMoves alloc0 [(1, 0)] = 1 ∧
    countEmittedMoves alloc1 [(1, 0)] = 0 ∧
    (execPhysProg (elimCoalescedMoves prog alloc1) exRegCfg alloc1 (fun _ => 0#64)).2 =
      (execProg prog (fun _ => 0#64)).2 := by
  exact ⟨by decide, by decide, by decide, rfl⟩

/-- Counterexample 7 (A9 Arithmetic vs. Logical Right Shift Mismatch). -/
theorem counterexample_7_sshr_vs_ubfx_mismatch :
    let x : Word := 0x8000000000000000#64
    (x <<< 0).sshiftRight 4 ≠ ubfx64 x 4 60 ∧
    (x <<< 0).sshiftRight 4 = sbfx64 x 4 60 := by
  exact ⟨by decide, by decide⟩

/-- Counterexample 8 (A9 `kl > kr` Mis-Fold to `ubfx` Refutation). -/
theorem counterexample_8_kl_gt_kr_ubfx_wrong :
    let x : Word := 1#64
    (x <<< 8) >>> 4 ≠ ubfx64 x (4 - 8) (64 - 4) ∧
    (x <<< 8) >>> 4 = ubfiz64 x (8 - 4) (64 - 8) := by
  exact ⟨by decide, by decide⟩

/-- Counterexample 9 (A9 Non-Contiguous Mask Refutation). -/
theorem counterexample_9_non_contiguous_mask_rejected :
    let x : Word := 0xFF#64
    let m : Word := 0x50#64
    lowMaskWidth? (m >>> 4) = none ∧
    (x &&& m) >>> 4 ≠ ubfx64 x 4 3 := by
  exact ⟨by decide, by decide⟩

/-- Counterexample 10 (A9 Mod-64 Hardware Shift Overflow Refutation). -/
theorem counterexample_10_mod64_shift_overflow_diverges :
    let x : Word := 1#64
    (x <<< 32) <<< 32 = 0#64 ∧
    x <<< ((32 + 32) % 64) = 1#64 ∧
    (x <<< 32) <<< 32 ≠ x <<< ((32 + 32) % 64) := by
  exact ⟨by decide, by decide, by decide⟩

/-- Counterexample 11 (A9 Overlapping Bitfield Insert Non-Commutativity). -/
theorem counterexample_11_overlapping_bfi_non_commutative :
    bfi64 (bfi64 0#64 0xFF#64 0 8) 0x00#64 4 8 ≠
      bfi64 (bfi64 0#64 0x00#64 4 8) 0xFF#64 0 8 := by
  decide

/-- Counterexample 12 (A9 Nested `ubfx` Inner-Width Violation Refutation). -/
theorem counterexample_12_nested_ubfx_width_violation :
    ubfx64 (ubfx64 0xFFFF#64 0 6) 4 4 ≠ ubfx64 0xFFFF#64 (0 + 4) 4 := by
  decide

end ZedVerify.FtlcA7A9LiveIntervalCoalesceAndBitfieldSound
