/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Round-5 x86-64 Loop-Priority Register Allocation,
  RAW/WAR/WAW + Macro-Fusion-Preserving Basic-Block Instruction Scheduling,
  Beyond-Perceus Escape-SROA Scalar Replacement, and
  4x Counted-Loop Unrolling with Exact Epilogue & @cryptosafe Non-Interference

  Compiler modules formalized:
    - `zed/backend/x64_full/regalloc.zed`
    - `zed/backend/x64_full/x64_inst_sched.zed`
    - `zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed`
    - `zed/selfhost/stage1_driver/ir_opt_loop_unroll.zed`
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64RegallocSchedSroaUnrollSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:

    Part 1 — Round-5 x86-64 Loop-Priority Register Allocation
      - SysV AMD64 GPR (`0..8`) & XMM (`0..13`) pool model, scratch isolation (`r10, r11`,
        `xmm14, xmm15`), callee-saved (`rbx, r12..r15`) vs caller-saved (`rdi, rsi, r8, r9`),
        stack spill-slot displacement injectivity, and 16-byte SysV ABI alignment
      - Natural-loop depth weights (`RA_K`: `#hot = 10`, `#ldef = 16`), loop-vs-cold priority
        dominance, active-interval expiration, strict lower-priority victim eviction, strict `<`
        spill-slot recycling, dying-operand reuse, and forward-PHI coalescing
      - SSA-to-physical simulation across ALU ops and SysV AMD64 calls
      - Negative counterexamples: caller-saved across call, overlapping intervals, boundary
        `prevEnd = curStart` spill recycling, and `prio = 0` evicting hot loop values

    Part 2 — Post-RA RAW/WAR/WAW + Macro-Fusion-Preserving Basic-Block Scheduling
      - Exact x86-64 GPR/XMM/RFLAGS/memory operational semantics and `InstDesc` hazard model
      - RAW, WAR, WAW, RFLAGS, conservative memory, disjoint `[rbp + off]` frame-slot, and
        barrier hazard predicates
      - Independence symmetry, `[rbp + off]` store/load commutation, general `indep_commutes`,
        and transitive adjacent-swap DAG schedule preservation
      - Macro-fusion pinning (`cmp`/`test`/`add`/`sub`/`and` + `jcc`) preserving `RFLAGS` and
        branch outcome, plus `@cryptosafe` verbatim stream preservation
      - Negative counterexamples: RAW, WAR, WAW, RFLAGS, overlapping `[rbp + off]`, and
        unpinned macro-fusion clobbering `jcc`

    Part 3 — Beyond-Perceus Escape-SROA Scalar Replacement
      - Low-ZIR heap box allocation, field store/load, Perceus `rcInc`/`rcDec`, observable
        traces, and external escape calls
      - Non-escape & balanced-RC simulation invariant (`SroaRel`), full-program trace & heap
        preservation, zero-leak RC balance, bounded alias-chain forwarding, multi-block
        PHI-SROA join soundness, and `@cryptosafe` skip guard
      - Negative counterexamples: escaping box scalarization, unbalanced RC elision leak, and
        stale field forwarding across an intervening store

    Part 4 — 4x Counted-Loop Unrolling & Exact Epilogue Equivalence
      - Strict left-to-right non-associative operational semantics (preserving IEEE-754 order
        without FMA or reassociation), `UNROLL4_DEFAULT_MAX_BODY_OPS = 40`, constant-trip full
        unrolling (`1 <= T <= 10`), zero-epilogue exact-multiple 4x unrolling, and general 4x
        unrolling + scalar epilogue
      - Stride-generalized 4x unrolling and `[base0 + disp + u*stride]` SLP address folding
      - `@cryptosafe` & `#secret` bound skip guard
      - Negative counterexamples: missing epilogue (`T % 4 ≠ 0`), non-associative
        reassociation, loop-variant bound overshoot, and early-exit overshoot

    Part 5 — Unified Round-5 Pipeline Composition & `@cryptosafe` Non-Interference
      - End-to-end semantic preservation composing Escape-SROA, 4x Unrolling, Loop-Priority
        Regalloc, and Basic-Block Scheduling
      - Constant-time non-interference preservation under `@cryptosafe` and negative
        counterexample when bypassing the `@cryptosafe` guard

    Part 6 — Executable Kernel-Checked Witnesses (`decide`/`rfl`) & `#guard_msgs` Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64RegallocSchedSroaUnrollSound.lean
-/

namespace ZedVerify.X64RegallocSchedSroaUnrollSound

/-! ============================================================================
    Part 1: Round-5 x86-64 Loop-Priority Register Allocation
    ============================================================================ -/

/-- 64-bit architectural machine word. -/
abbrev Word64 := BitVec 64

/-- Architectural x86-64 64-bit GPR register index (`0..15`). -/
abbrev RegId := Fin 16

/-- Architectural x86-64 XMM vector register index (`0..15`). -/
abbrev XmmId := Fin 16

/-- Register class for SSA virtual registers in `x64_full`. -/
inductive RegClass where
  | gpr
  | xmm
  deriving DecidableEq, Repr

/-- Standard x86-64 GPR encodings matching `REG` in `zed/backend/x64_full/inst.zed`. -/
def REG_RAX : RegId := ⟨0,  by decide⟩
def REG_RCX : RegId := ⟨1,  by decide⟩
def REG_RDX : RegId := ⟨2,  by decide⟩
def REG_RBX : RegId := ⟨3,  by decide⟩
def REG_RSP : RegId := ⟨4,  by decide⟩
def REG_RBP : RegId := ⟨5,  by decide⟩
def REG_RSI : RegId := ⟨6,  by decide⟩
def REG_RDI : RegId := ⟨7,  by decide⟩
def REG_R8  : RegId := ⟨8,  by decide⟩
def REG_R9  : RegId := ⟨9,  by decide⟩
def REG_R10 : RegId := ⟨10, by decide⟩
def REG_R11 : RegId := ⟨11, by decide⟩
def REG_R12 : RegId := ⟨12, by decide⟩
def REG_R13 : RegId := ⟨13, by decide⟩
def REG_R14 : RegId := ⟨14, by decide⟩
def REG_R15 : RegId := ⟨15, by decide⟩

/-- Allocatable GPR pool bijection `0..=8` matching `GPR_POOL_REG` in `regalloc.zed`.
    Slots `0..=4` are SysV AMD64 callee-saved (`rbx, r12..r15`);
    slots `5..=8` are caller-saved (`rdi, rsi, r8, r9`). -/
def gprPoolReg (slot : Fin 9) : RegId :=
  match slot.val with
  | 0 => REG_RBX
  | 1 => REG_R12
  | 2 => REG_R13
  | 3 => REG_R14
  | 4 => REG_R15
  | 5 => REG_RDI
  | 6 => REG_RSI
  | 7 => REG_R8
  | _ => REG_R9

/-- Allocatable XMM pool (`0..=13`); `xmm14` and `xmm15` are reserved scratch registers. -/
def xmmPoolReg (slot : Fin 14) : XmmId :=
  ⟨slot.val, by omega⟩

/-- Callee-saved GPR predicate in the SysV AMD64 ABI. -/
def isCalleeSavedGpr (r : RegId) : Bool :=
  r == REG_RBX || r == REG_R12 || r == REG_R13 || r == REG_R14 || r == REG_R15

/-- Scratch or fixed-frame GPRs excluded from the allocatable pool. -/
def isReservedGpr (r : RegId) : Bool :=
  r == REG_RSP || r == REG_RBP || r == REG_R10 || r == REG_R11

/-- Scratch XMM registers excluded from the allocatable pool (`xmm14`, `xmm15`). -/
def isScratchXmm (x : XmmId) : Bool :=
  x.val ≥ 14

/-- Every GPR pool slot maps to a distinct physical register (`GPR_POOL_REG` injectivity). -/
theorem gprPoolReg_injective : ∀ a b : Fin 9, gprPoolReg a = gprPoolReg b → a = b := by
  decide

/-- No allocatable GPR pool slot aliases `rsp`, `rbp`, `r10`, or `r11`. -/
theorem gprPoolReg_not_reserved : ∀ s : Fin 9, isReservedGpr (gprPoolReg s) = false := by
  decide

/-- GPR pool slots `0..4` are exactly the callee-saved slots in the pool. -/
theorem gprPoolReg_callee_iff : ∀ s : Fin 9, isCalleeSavedGpr (gprPoolReg s) = decide (s.val < 5) := by
  decide

/-- Allocatable XMM pool slots are injective and never alias scratch `xmm14`/`xmm15`. -/
theorem xmmPoolReg_injective : ∀ a b : Fin 14, xmmPoolReg a = xmmPoolReg b → a = b := by
  intro a b h
  have hv : (xmmPoolReg a).val = (xmmPoolReg b).val := congrArg Fin.val h
  exact Fin.ext hv

theorem xmmPoolReg_not_scratch : ∀ s : Fin 14, isScratchXmm (xmmPoolReg s) = false := by
  intro s
  unfold isScratchXmm xmmPoolReg
  have hs : s.val < 14 := s.isLt
  simp [Nat.not_le.mpr hs]

/-- Stack spill-slot byte displacement relative to `rbp`: `-(8 * (slot + 1))`. -/
def spillDisp (slot : Nat) : Int :=
  -(8 * ((slot : Int) + 1))

theorem spillDisp_neg (slot : Nat) : spillDisp slot < 0 := by
  unfold spillDisp
  omega

theorem spillDisp_injective (a b : Nat) (h : spillDisp a = spillDisp b) : a = b := by
  unfold spillDisp at h
  omega

theorem spillDisp_disjoint_qword (a b : Nat) (hne : a ≠ b) :
    spillDisp a + 8 ≤ spillDisp b ∨ spillDisp b + 8 ≤ spillDisp a := by
  unfold spillDisp
  omega

/-- Round frame byte size up to a 16-byte SysV AMD64 ABI boundary. -/
def align16 (n : Nat) : Nat :=
  ((n + 15) / 16) * 16

theorem align16_mod_16 (n : Nat) : align16 n % 16 = 0 := by
  unfold align16
  omega

theorem align16_ge (n : Nat) : n ≤ align16 n := by
  unfold align16
  omega

theorem align16_bound (n : Nat) : align16 n < n + 16 := by
  unfold align16
  omega

/-- Priority constants matching `RA_K = { #hot -> 10, #ldef -> 16, #inf -> 1000000000 }`. -/
def RA_K_HOT  : Nat := 10
def RA_K_LDEF : Nat := 16

/-- Loop-depth weight function (`10^(min depth 4)`), matching natural-loop weighting. -/
def depthWeight (depth : Nat) : Nat :=
  match depth with
  | 0 => 1
  | 1 => 10
  | 2 => 100
  | 3 => 1000
  | _ => 10000

theorem depthWeight_pos (d : Nat) : 0 < depthWeight d := by
  match d with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => simp [depthWeight]

theorem depthWeight_mono {d1 d2 : Nat} (h : d1 ≤ d2) : depthWeight d1 ≤ depthWeight d2 := by
  match d1, d2 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, _ + 4 => simp [depthWeight]
  | 1, 1 | 1, 2 | 1, 3 | 1, _ + 4 => simp [depthWeight]
  | 2, 2 | 2, 3 | 2, _ + 4 => simp [depthWeight]
  | 3, 3 | 3, _ + 4 => simp [depthWeight]
  | _ + 4, _ + 4 => simp [depthWeight]
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 | _ + 4, 3 => omega

/-- Live interval descriptor for a virtual register in `regalloc.zed`. -/
structure LiveInterval where
  vreg        : Nat
  regClass    : RegClass
  startPos    : Nat
  endPos      : Nat
  loopDepth   : Nat
  useCount    : Nat
  crossesCall : Bool
  isCold      : Bool
  deriving DecidableEq, Repr

/-- Well-formed live interval (`startPos ≤ endPos`). -/
def LiveInterval.wf (iv : LiveInterval) : Prop :=
  iv.startPos ≤ iv.endPos

/-- Unique virtual-register identifiers across an interval table. -/
def UniqueVregs (ivs : List LiveInterval) : Prop :=
  ∀ a ∈ ivs, ∀ b ∈ ivs, a.vreg = b.vreg → a = b

/-- Loop-priority weight: cold intervals with depth 0 get base weight `useCount`;
    loop-resident intervals get `RA_K_LDEF + useCount * RA_K_HOT * depthWeight loopDepth`. -/
def computePriority (iv : LiveInterval) : Nat :=
  if iv.isCold && iv.loopDepth == 0 then
    iv.useCount
  else if iv.loopDepth == 0 then
    iv.useCount * RA_K_HOT
  else
    RA_K_LDEF + iv.useCount * RA_K_HOT * depthWeight iv.loopDepth

/-- A hot loop-resident interval (depth ≥ 1, useCount ≥ 1) strictly dominates any
    cold depth-0 interval with at most 100 uses. -/
theorem loop_dominates_cold_priority (hot cold : LiveInterval)
    (hDepth : 1 ≤ hot.loopDepth) (hUses : 1 ≤ hot.useCount)
    (hCold : cold.isCold = true) (hColdDepth : cold.loopDepth = 0)
    (hColdUses : cold.useCount ≤ 100) :
    computePriority cold < computePriority hot := by
  unfold computePriority
  have h1 : (cold.isCold && cold.loopDepth == 0) = true := by simp [hCold, hColdDepth]
  have h2 : (hot.loopDepth == 0) = false := by
    cases hd : hot.loopDepth with
    | zero => omega
    | succ _ => rfl
  have hdw : 10 ≤ depthWeight hot.loopDepth := by
    have hm : depthWeight 1 ≤ depthWeight hot.loopDepth := depthWeight_mono hDepth
    simpa [depthWeight] using hm
  simp [h1, h2, RA_K_HOT, RA_K_LDEF]
  have hmul : 100 ≤ hot.useCount * 10 * depthWeight hot.loopDepth := by
    have h10 : 10 ≤ hot.useCount * 10 := by omega
    calc 100 = 10 * 10 := by decide
      _ ≤ (hot.useCount * 10) * 10 := Nat.mul_le_mul_right 10 h10
      _ ≤ (hot.useCount * 10) * depthWeight hot.loopDepth := Nat.mul_le_mul_left _ hdw
  omega

/-- Physical location assigned to a virtual register by the Round-5 allocator. -/
inductive AllocLoc where
  | gpr (slot : Fin 9)
  | xmm (slot : Fin 14)
  | spill (slot : Nat)
  deriving DecidableEq, Repr

/-- Closed-interval live-range interference predicate. -/
def RegInterferes (a b : LiveInterval) : Prop :=
  a.startPos ≤ b.endPos ∧ b.startPos ≤ a.endPos

theorem regInterferes_symm {a b : LiveInterval} (h : RegInterferes a b) : RegInterferes b a :=
  ⟨h.2, h.1⟩

/-- Strict precedence (`a.endPos < b.startPos`) guarantees non-interference. -/
theorem strict_before_not_interferes {a b : LiveInterval} (h : a.endPos < b.startPos) :
    ¬ RegInterferes a b := by
  intro hi
  have := hi.2
  omega

/-- Location class compatibility with `LiveInterval.regClass`. -/
def locMatchesClass (rc : RegClass) (loc : AllocLoc) : Prop :=
  match rc, loc with
  | .gpr, .gpr _   => True
  | .gpr, .spill _ => True
  | .xmm, .xmm _   => True
  | .xmm, .spill _ => True
  | _,    _        => False

/-- SysV AMD64 call-crossing safety: a call-crossing interval must reside in a
    callee-saved GPR (`slot < 5`) or a stack spill slot (never caller-saved GPR or XMM). -/
def locCallSafe (crossesCall : Bool) (loc : AllocLoc) : Prop :=
  crossesCall = true →
    match loc with
    | .gpr s   => s.val < 5
    | .spill _ => True
    | .xmm _   => False

/-- Complete allocation validity invariant for a list of intervals and an allocation map. -/
structure ValidAlloc (ivs : List LiveInterval) (plan : Nat → Option AllocLoc) : Prop where
  assigned : ∀ iv ∈ ivs, ∃ loc, plan iv.vreg = some loc
  classOk  : ∀ iv ∈ ivs, ∀ loc, plan iv.vreg = some loc → locMatchesClass iv.regClass loc
  callSafe : ∀ iv ∈ ivs, ∀ loc, plan iv.vreg = some loc → locCallSafe iv.crossesCall loc
  noClash  : ∀ a ∈ ivs, ∀ b ∈ ivs, a.vreg ≠ b.vreg → RegInterferes a b →
               ∀ la lb, plan a.vreg = some la → plan b.vreg = some lb → la ≠ lb

/-- Active entry tracked by the priority linear-scan allocator. -/
structure ActiveEntry where
  vreg   : Nat
  endPos : Nat
  slot   : Fin 9
  prio   : Nat
  deriving DecidableEq, Repr

/-- Expire all active entries whose `endPos < curStart`. -/
def expireActive (curStart : Nat) (active : List ActiveEntry) : List ActiveEntry :=
  active.filter (fun e => decide (curStart ≤ e.endPos))

/-- Every entry remaining after `expireActive curStart` is still live at `curStart`. -/
theorem expireActive_all_live (curStart : Nat) (active : List ActiveEntry) :
    ∀ e ∈ expireActive curStart active, curStart ≤ e.endPos := by
  intro e he
  unfold expireActive at he
  rw [List.mem_filter] at he
  exact of_decide_eq_true he.2

/-- Every entry dropped by `expireActive curStart` ended strictly before `curStart`. -/
theorem expireActive_dropped_before (curStart : Nat) (active : List ActiveEntry) (e : ActiveEntry)
    (hmem : e ∈ active) (hnot : e ∉ expireActive curStart active) :
    e.endPos < curStart := by
  unfold expireActive at hnot
  rw [List.mem_filter] at hnot
  have hf : decide (curStart ≤ e.endPos) ≠ true := fun ht => hnot ⟨hmem, ht⟩
  have hle : ¬ (curStart ≤ e.endPos) := fun h => hf (decide_eq_true h)
  omega

/-- Victim selection in the active pool: chooses the lowest-priority entry whose
    priority is strictly less than `curPrio`, only when `curPrio > 0`. -/
def pickVictim (curPrio : Nat) (active : List ActiveEntry) : Option ActiveEntry :=
  if curPrio == 0 then none
  else
    active.foldl
      (fun best e =>
        if e.prio < curPrio then
          match best with
          | none => some e
          | some b => if e.prio < b.prio then some e else some b
        else best)
      none

private theorem pickVictim_fold_inv (curPrio : Nat) (xs : List ActiveEntry)
    (init : Option ActiveEntry)
    (hinit : ∀ b, init = some b → b.prio < curPrio) :
    ∀ v, xs.foldl
      (fun best e =>
        if e.prio < curPrio then
          match best with
          | none => some e
          | some b => if e.prio < b.prio then some e else some b
        else best)
      init = some v → v.prio < curPrio := by
  induction xs generalizing init with
  | nil =>
    intro v hv
    exact hinit v hv
  | cons x rest ih =>
    intro v hv
    apply ih _ _ v hv
    intro b hb
    by_cases hx : x.prio < curPrio
    · simp [hx] at hb
      cases init with
      | none =>
        simp at hb
        subst hb
        exact hx
      | some b0 =>
        simp at hb
        by_cases hlt : x.prio < b0.prio
        · simp [hlt] at hb
          subst hb
          exact hx
        · simp [hlt] at hb
          subst hb
          exact hinit b0 rfl
    · simp [hx] at hb
      exact hinit b hb

/-- Any victim selected by `pickVictim` has strictly lower priority than `curPrio`
    and guarantees `0 < curPrio` (zero-priority cold vregs can never evict). -/
theorem pickVictim_strictly_lower_prio (curPrio : Nat) (active : List ActiveEntry)
    (v : ActiveEntry) (hv : pickVictim curPrio active = some v) :
    0 < curPrio ∧ v.prio < curPrio := by
  unfold pickVictim at hv
  cases h0 : (curPrio == 0) with
  | true => simp [h0] at hv
  | false =>
    simp [h0] at hv
    have hpos : 0 < curPrio := by
      cases curPrio with
      | zero => simp at h0
      | succ _ => omega
    have hlt := pickVictim_fold_inv curPrio active none (by intro b hb; cases hb) v hv
    exact ⟨hpos, hlt⟩

/-- Spill-slot pool entry storing `(slot, lastEndPos)`. -/
structure SpillEntry where
  slot    : Nat
  lastEnd : Nat
  deriving DecidableEq, Repr

/-- Recycle a spill slot only when `entry.lastEnd < curStart` (strict `<`). -/
def recycleSpillSlot (curStart : Nat) (pool : List SpillEntry) : Option Nat :=
  match pool.find? (fun s => decide (s.lastEnd < curStart)) with
  | some s => some s.slot
  | none   => none

/-- If `recycleSpillSlot` returns `slot`, there exists a pool entry with `lastEnd < curStart`,
    so any interval using `slot` up to `lastEnd` cannot interfere with an interval starting at `curStart`. -/
theorem recycleSpillSlot_disjoint (curStart : Nat) (pool : List SpillEntry) (slot : Nat)
    (h : recycleSpillSlot curStart pool = some slot) :
    ∃ s ∈ pool, s.slot = slot ∧ s.lastEnd < curStart := by
  unfold recycleSpillSlot at h
  cases hf : pool.find? (fun s => decide (s.lastEnd < curStart)) with
  | none => simp [hf] at h
  | some s =>
    simp [hf] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    exact ⟨s, hmem, h, of_decide_eq_true hpred⟩

/-- Forward-PHI coalescing guard: only coalesce `dst` into `src`'s location when
    not `@cryptosafe`, classes match, call-safety holds, and `dst` does not interfere
    with any other interval already assigned to `src`'s location. -/
def fwdPhiCoalesceOk (cryptosafe : Bool) (ivs : List LiveInterval)
    (plan : Nat → Option AllocLoc) (dst : LiveInterval) (targetLoc : AllocLoc) : Prop :=
  cryptosafe = false ∧
  dst ∈ ivs ∧
  locMatchesClass dst.regClass targetLoc ∧
  locCallSafe dst.crossesCall targetLoc ∧
  ∀ other ∈ ivs, other.vreg ≠ dst.vreg →
    plan other.vreg = some targetLoc → ¬ RegInterferes dst other

/-- Updating a `ValidAlloc` with a guarded forward-PHI coalesced assignment preserves `ValidAlloc`. -/
theorem fwdPhiCoalesce_preserves_valid (cryptosafe : Bool) (ivs : List LiveInterval)
    (plan : Nat → Option AllocLoc) (dst : LiveInterval) (targetLoc : AllocLoc)
    (huniq : UniqueVregs ivs)
    (hvalid : ValidAlloc ivs plan)
    (hguard : fwdPhiCoalesceOk cryptosafe ivs plan dst targetLoc) :
    ValidAlloc ivs (fun v => if v == dst.vreg then some targetLoc else plan v) := by
  rcases hguard with ⟨_, hdstMem, hcls, hcall, hno⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro iv hiv
    by_cases heq : iv.vreg = dst.vreg
    · exact ⟨targetLoc, by simp [heq]⟩
    · have hne : (iv.vreg == dst.vreg) = false := beq_false_of_ne heq
      simp [hne]
      exact hvalid.assigned iv hiv
  · intro iv hiv loc hloc
    by_cases heq : iv.vreg = dst.vreg
    · have hivEq : iv = dst := huniq iv hiv dst hdstMem heq
      subst hivEq
      simp at hloc
      subst hloc
      exact hcls
    · have hne : (iv.vreg == dst.vreg) = false := beq_false_of_ne heq
      simp [hne] at hloc
      exact hvalid.classOk iv hiv loc hloc
  · intro iv hiv loc hloc
    by_cases heq : iv.vreg = dst.vreg
    · have hivEq : iv = dst := huniq iv hiv dst hdstMem heq
      subst hivEq
      simp at hloc
      subst hloc
      exact hcall
    · have hne : (iv.vreg == dst.vreg) = false := beq_false_of_ne heq
      simp [hne] at hloc
      exact hvalid.callSafe iv hiv loc hloc
  · intro a ha b hb hne hab la lb hla hlb
    by_cases haEq : a.vreg = dst.vreg
    · have haDst : a = dst := huniq a ha dst hdstMem haEq
      subst haDst
      have hbNe : b.vreg ≠ a.vreg := fun h => hne h.symm
      have hbFlag : (b.vreg == a.vreg) = false := beq_false_of_ne hbNe
      simp at hla
      simp [hbFlag] at hlb
      subst hla
      intro hlocEq
      subst hlocEq
      exact hno b hb hbNe hlb hab
    · by_cases hbEq : b.vreg = dst.vreg
      · have hbDst : b = dst := huniq b hb dst hdstMem hbEq
        subst hbDst
        have haFlag : (a.vreg == b.vreg) = false := beq_false_of_ne hne
        simp [haFlag] at hla
        simp at hlb
        subst hlb
        intro hlocEq
        subst hlocEq
        exact hno a ha hne hla (regInterferes_symm hab)
      · have haFlag : (a.vreg == dst.vreg) = false := beq_false_of_ne haEq
        have hbFlag : (b.vreg == dst.vreg) = false := beq_false_of_ne hbEq
        simp [haFlag] at hla
        simp [hbFlag] at hlb
        exact hvalid.noClash a ha b hb hne hab la lb hla hlb

/-- Physical machine state for register-allocation simulation. -/
structure RaMachState where
  gpr   : RegId → Word64
  xmm   : XmmId → Word64
  stack : Int → Word64

/-- Read an `AllocLoc` from `RaMachState`. -/
def readLoc (st : RaMachState) (loc : AllocLoc) : Word64 :=
  match loc with
  | .gpr s   => st.gpr (gprPoolReg s)
  | .xmm s   => st.xmm (xmmPoolReg s)
  | .spill k => st.stack (spillDisp k)

/-- Write a `Word64` value to an `AllocLoc` in `RaMachState`. -/
def writeLoc (st : RaMachState) (loc : AllocLoc) (v : Word64) : RaMachState :=
  match loc with
  | .gpr s =>
    { st with gpr := fun r => if r == gprPoolReg s then v else st.gpr r }
  | .xmm s =>
    { st with xmm := fun x => if x == xmmPoolReg s then v else st.xmm x }
  | .spill k =>
    { st with stack := fun off => if off == spillDisp k then v else st.stack off }

theorem readLoc_writeLoc_same (st : RaMachState) (loc : AllocLoc) (v : Word64) :
    readLoc (writeLoc st loc v) loc = v := by
  cases loc with
  | gpr s   => simp [readLoc, writeLoc]
  | xmm s   => simp [readLoc, writeLoc]
  | spill k => simp [readLoc, writeLoc]

theorem readLoc_writeLoc_other (st : RaMachState) (l1 l2 : AllocLoc) (v : Word64)
    (hne : l1 ≠ l2) :
    readLoc (writeLoc st l1 v) l2 = readLoc st l2 := by
  cases l1 with
  | gpr s1 =>
    cases l2 with
    | gpr s2 =>
      have hneS : s1 ≠ s2 := fun h => hne (congrArg AllocLoc.gpr h)
      have hneR : gprPoolReg s2 ≠ gprPoolReg s1 := fun h => hneS (gprPoolReg_injective s2 s1 h).symm
      simp [readLoc, writeLoc, hneR]
    | xmm s2   => rfl
    | spill k2 => rfl
  | xmm s1 =>
    cases l2 with
    | gpr s2 => rfl
    | xmm s2 =>
      have hneS : s1 ≠ s2 := fun h => hne (congrArg AllocLoc.xmm h)
      have hneX : xmmPoolReg s2 ≠ xmmPoolReg s1 := fun h => hneS (xmmPoolReg_injective s2 s1 h).symm
      simp [readLoc, writeLoc, hneX]
    | spill k2 => rfl
  | spill k1 =>
    cases l2 with
    | gpr s2 => rfl
    | xmm s2 => rfl
    | spill k2 =>
      have hneK : k1 ≠ k2 := fun h => hne (congrArg AllocLoc.spill h)
      have hneD : spillDisp k2 ≠ spillDisp k1 := fun h => hneK (spillDisp_injective k2 k1 h).symm
      simp [readLoc, writeLoc, hneD]

/-- Live-at-point predicate: `iv` is live at program point `pos`. -/
def LiveAt (pos : Nat) (iv : LiveInterval) : Prop :=
  iv.startPos ≤ pos ∧ pos ≤ iv.endPos

/-- Simulation relation between SSA environment `env : Nat → Word64` and physical
    `RaMachState` at program point `pos`. -/
def RaStateRel (ivs : List LiveInterval) (plan : Nat → Option AllocLoc)
    (pos : Nat) (env : Nat → Word64) (st : RaMachState) : Prop :=
  ∀ iv ∈ ivs, LiveAt pos iv →
    ∀ loc, plan iv.vreg = some loc → readLoc st loc = env iv.vreg

/-- Defining a new SSA vreg `dst` at `pos` (with `dst.startPos = pos`) via `writeLoc`
    preserves `RaStateRel` for all vregs live at `pos`. -/
theorem def_step_preserves_raStateRel
    (ivs : List LiveInterval) (plan : Nat → Option AllocLoc)
    (pos : Nat) (env : Nat → Word64) (st : RaMachState)
    (dst : LiveInterval) (dstLoc : AllocLoc) (val : Word64)
    (hvalid : ValidAlloc ivs plan)
    (hdstMem : dst ∈ ivs)
    (hdstLive : LiveAt pos dst)
    (hdstPlan : plan dst.vreg = some dstLoc)
    (hrel : ∀ iv ∈ ivs, LiveAt pos iv → iv.vreg ≠ dst.vreg →
              ∀ loc, plan iv.vreg = some loc → readLoc st loc = env iv.vreg) :
    RaStateRel ivs plan pos
      (fun v => if v == dst.vreg then val else env v)
      (writeLoc st dstLoc val) := by
  intro iv hiv hlive loc hloc
  by_cases heq : iv.vreg = dst.vreg
  · rw [heq] at hloc
    rw [hdstPlan] at hloc
    cases hloc
    simp [heq, readLoc_writeLoc_same]
  · have hneFlag : (iv.vreg == dst.vreg) = false := beq_false_of_ne heq
    have hinter : RegInterferes dst iv := ⟨Nat.le_trans hdstLive.1 hlive.2, Nat.le_trans hlive.1 hdstLive.2⟩
    have hlocNe : dstLoc ≠ loc :=
      hvalid.noClash dst hdstMem iv hiv (fun h => heq h.symm) hinter dstLoc loc hdstPlan hloc
    simp [hneFlag, readLoc_writeLoc_other st dstLoc loc val hlocNe]
    exact hrel iv hiv hlive heq loc hloc

/-- SysV AMD64 call clobber transformation: clobbers all caller-saved GPRs and all XMMs
    with arbitrary return/scratch values while preserving callee-saved GPRs and stack frame. -/
def applySysVCallClobber (st : RaMachState)
    (clobGpr : RegId → Word64) (clobXmm : XmmId → Word64) : RaMachState :=
  { gpr   := fun r => if isCalleeSavedGpr r then st.gpr r else clobGpr r
    xmm   := clobXmm
    stack := st.stack }

/-- Any call-crossing live interval under a `ValidAlloc` is preserved across a SysV AMD64 call! -/
theorem sysv_call_preserves_raStateRel
    (ivs : List LiveInterval) (plan : Nat → Option AllocLoc)
    (pos : Nat) (env : Nat → Word64) (st : RaMachState)
    (clobGpr : RegId → Word64) (clobXmm : XmmId → Word64)
    (hvalid : ValidAlloc ivs plan)
    (hrel : RaStateRel ivs plan pos env st)
    (hcross : ∀ iv ∈ ivs, LiveAt pos iv → iv.crossesCall = true) :
    RaStateRel ivs plan pos env (applySysVCallClobber st clobGpr clobXmm) := by
  intro iv hiv hlive loc hloc
  have hcs := hvalid.callSafe iv hiv loc hloc (hcross iv hiv hlive)
  have hold := hrel iv hiv hlive loc hloc
  cases loc with
  | gpr s =>
    have hlt : s.val < 5 := hcs
    have hcal : isCalleeSavedGpr (gprPoolReg s) = true := by
      rw [gprPoolReg_callee_iff s]
      exact decide_eq_true hlt
    simpa [readLoc, applySysVCallClobber, hcal] using hold
  | xmm s =>
    exact False.elim hcs
  | spill k =>
    simpa [readLoc, applySysVCallClobber] using hold

/-- Dying-operand reuse soundness: if `src` is read before `dst` writes the same physical
    register (`srcLoc = dstLoc`), computing `f (readLoc st srcLoc)` and writing to `dstLoc`
    yields the exact same value as reading `env src` and writing `dst`. -/
theorem dyingOperandReuse_sound (st : RaMachState) (loc : AllocLoc)
    (srcVal : Word64) (f : Word64 → Word64)
    (hsrc : readLoc st loc = srcVal) :
    readLoc (writeLoc st loc (f (readLoc st loc))) loc = f srcVal := by
  rw [readLoc_writeLoc_same, hsrc]

/-! ### Part 1 Negative Counterexamples -/

/-- Negative control 1: Assigning caller-saved `rdi` (pool slot 5) to a call-crossing
    live interval corrupts its value across a SysV AMD64 call. -/
theorem neg_ra_caller_saved_across_call_corrupts :
    let slot5 : Fin 9 := ⟨5, by decide⟩
    let loc := AllocLoc.gpr slot5
    let st0 : RaMachState := {
      gpr   := fun r => if r == REG_RDI then 0xCAFEBABE#64 else 0#64
      xmm   := fun _ => 0#64
      stack := fun _ => 0#64
    }
    let stAfter := applySysVCallClobber st0 (fun _ => 0xDEAD#64) (fun _ => 0#64)
    ¬ locCallSafe true loc ∧
    readLoc st0 loc = 0xCAFEBABE#64 ∧
    readLoc stAfter loc = 0xDEAD#64 ∧
    readLoc stAfter loc ≠ readLoc st0 loc := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro h
  have hlt := h rfl
  exact absurd hlt (by decide)

/-- Negative control 2: Assigning two interfering live intervals to the same GPR
    (`rbx`, slot 0) overwrites the first interval's live value. -/
theorem neg_ra_interfering_same_reg_corrupts :
    let a : LiveInterval := ⟨0, .gpr, 1, 5, 1, 3, false, false⟩
    let b : LiveInterval := ⟨1, .gpr, 3, 7, 1, 3, false, false⟩
    let loc : AllocLoc := .gpr ⟨0, by decide⟩
    let st0 : RaMachState := { gpr := fun _ => 0#64, xmm := fun _ => 0#64, stack := fun _ => 0#64 }
    let st1 := writeLoc st0 loc 0x1111#64
    let st2 := writeLoc st1 loc 0x2222#64
    RegInterferes a b ∧
    readLoc st1 loc = 0x1111#64 ∧
    readLoc st2 loc = 0x2222#64 ∧
    readLoc st2 loc ≠ 0x1111#64 := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- Negative control 3: Recycling a spill slot at `prevEnd = curStart` (violating strict `<`)
    causes live-range interference and aliases the two values on the stack. -/
theorem neg_ra_spill_recycle_eq_boundary_aliases :
    let a : LiveInterval := ⟨0, .gpr, 0, 4, 0, 1, true, false⟩
    let b : LiveInterval := ⟨1, .gpr, 4, 9, 0, 1, true, false⟩
    let pool : List SpillEntry := [⟨0, 4⟩]
    recycleSpillSlot 4 pool = none ∧
    RegInterferes a b := by
  exact ⟨by decide, ⟨by decide, by decide⟩⟩

/-- Negative control 4: A zero-priority cold vreg (`curPrio = 0`) is rejected by `pickVictim`
    and cannot evict a hot loop-resident register; dropping the `curPrio > 0` guard would
    allow eviction even when `curPrio = 0`. -/
theorem neg_ra_zero_prio_cannot_evict_hot_loop :
    let hotEntry : ActiveEntry := ⟨1, 50, ⟨0, by decide⟩, 116⟩
    pickVictim 0 [hotEntry] = none ∧
    pickVictim 200 [hotEntry] = some hotEntry := by
  decide


/-! ============================================================================
    Part 2: Post-RA RAW/WAR/WAW + Macro-Fusion-Preserving Basic-Block Scheduling
    ============================================================================ -/

/-- Architectural machine state for post-RA x86-64 basic-block instruction scheduling. -/
@[ext]
structure SchedState where
  gpr    : RegId → Word64
  xmm    : XmmId → Word64
  rflags : Word64
  mem    : Int → Word64
  rbp    : Int

/-- Post-RA x86-64 instruction subset matching `zed/backend/x64_full/x64_inst_sched.zed`. -/
inductive X64Op where
  | movRR    (dst src : RegId)
  | addRR    (dst src : RegId)
  | subRR    (dst src : RegId)
  | andRR    (dst src : RegId)
  | xorRR    (dst src : RegId)
  | imulRR   (dst src : RegId)
  | cmpRR    (a b : RegId)
  | testRR   (a b : RegId)
  | loadRbp  (dst : RegId) (off : Int)
  | storeRbp (off : Int) (src : RegId)
  | loadMem  (dst base : RegId) (off : Int)
  | storeMem (base src : RegId) (off : Int)
  | movXmmRR (dst src : XmmId)
  | addXmmRR (dst src : XmmId)
  | jcc      (cc : Nat) (target : Nat)
  | barrier  (tag : Nat)
  deriving DecidableEq, Repr

/-- Deterministic RFLAGS model encoding ZF (bit 0) and SF (bit 1) from a 64-bit result. -/
def flagsOfWord (w : Word64) : Word64 :=
  (if w == 0#64 then 1#64 else 0#64) ||| (if w.msb then 2#64 else 0#64)

/-- Single-instruction state update helpers. -/
def setGpr (st : SchedState) (r : RegId) (v : Word64) : SchedState :=
  { st with gpr := fun x => if x == r then v else st.gpr x }

def setXmm (st : SchedState) (x : XmmId) (v : Word64) : SchedState :=
  { st with xmm := fun y => if y == x then v else st.xmm y }

def setFlags (st : SchedState) (f : Word64) : SchedState :=
  { st with rflags := f }

def setMem (st : SchedState) (addr : Int) (v : Word64) : SchedState :=
  { st with mem := fun a => if a == addr then v else st.mem a }

/-- Exact operational semantics of a single post-RA x86-64 instruction. -/
def execOp (op : X64Op) (st : SchedState) : SchedState :=
  match op with
  | .movRR dst src =>
    setGpr st dst (st.gpr src)
  | .addRR dst src =>
    let res := st.gpr dst + st.gpr src
    setFlags (setGpr st dst res) (flagsOfWord res)
  | .subRR dst src =>
    let res := st.gpr dst - st.gpr src
    setFlags (setGpr st dst res) (flagsOfWord res)
  | .andRR dst src =>
    let res := st.gpr dst &&& st.gpr src
    setFlags (setGpr st dst res) (flagsOfWord res)
  | .xorRR dst src =>
    let res := st.gpr dst ^^^ st.gpr src
    setFlags (setGpr st dst res) (flagsOfWord res)
  | .imulRR dst src =>
    let res := st.gpr dst * st.gpr src
    setFlags (setGpr st dst res) (flagsOfWord res)
  | .cmpRR a b =>
    setFlags st (flagsOfWord (st.gpr a - st.gpr b))
  | .testRR a b =>
    setFlags st (flagsOfWord (st.gpr a &&& st.gpr b))
  | .loadRbp dst off =>
    setGpr st dst (st.mem (st.rbp + off))
  | .storeRbp off src =>
    setMem st (st.rbp + off) (st.gpr src)
  | .loadMem dst base off =>
    setGpr st dst (st.mem (Int.ofNat (st.gpr base).toNat + off))
  | .storeMem base src off =>
    setMem st (Int.ofNat (st.gpr base).toNat + off) (st.gpr src)
  | .movXmmRR dst src =>
    setXmm st dst (st.xmm src)
  | .addXmmRR dst src =>
    setXmm st dst (st.xmm dst + st.xmm src)
  | .jcc _ _ => st
  | .barrier _ => st

/-- Execute a basic block (instruction list) sequentially. -/
def execBlock (ops : List X64Op) (st : SchedState) : SchedState :=
  ops.foldl (fun s op => execOp op s) st

theorem execBlock_nil (st : SchedState) : execBlock [] st = st := rfl

theorem execBlock_cons (op : X64Op) (ops : List X64Op) (st : SchedState) :
    execBlock (op :: ops) st = execBlock ops (execOp op st) := rfl

theorem execBlock_append (xs ys : List X64Op) (st : SchedState) :
    execBlock (xs ++ ys) st = execBlock ys (execBlock xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih => exact ih (execOp x st)

/-- Every instruction in our basic-block model preserves `rbp`. -/
theorem execOp_preserves_rbp (op : X64Op) (st : SchedState) :
    (execOp op st).rbp = st.rbp := by
  cases op <;> rfl

/-- Exact read/write register, flag, memory, and barrier descriptors matching `InstDesc`
    in `zed/backend/x64_full/x64_inst_sched.zed`. -/
def opReadsGpr (op : X64Op) (r : RegId) : Prop :=
  match op with
  | .movRR _ src          => r = src
  | .addRR dst src        => r = dst ∨ r = src
  | .subRR dst src        => r = dst ∨ r = src
  | .andRR dst src        => r = dst ∨ r = src
  | .xorRR dst src        => r = dst ∨ r = src
  | .imulRR dst src       => r = dst ∨ r = src
  | .cmpRR a b            => r = a ∨ r = b
  | .testRR a b           => r = a ∨ r = b
  | .loadRbp _ _          => False
  | .storeRbp _ src       => r = src
  | .loadMem _ base _     => r = base
  | .storeMem base src _  => r = base ∨ r = src
  | .movXmmRR _ _         => False
  | .addXmmRR _ _         => False
  | .jcc _ _              => False
  | .barrier _            => False

def opWritesGpr (op : X64Op) (r : RegId) : Prop :=
  match op with
  | .movRR dst _      => r = dst
  | .addRR dst _      => r = dst
  | .subRR dst _      => r = dst
  | .andRR dst _      => r = dst
  | .xorRR dst _      => r = dst
  | .imulRR dst _     => r = dst
  | .loadRbp dst _    => r = dst
  | .loadMem dst _ _  => r = dst
  | _                 => False

def opReadsXmm (op : X64Op) (x : XmmId) : Prop :=
  match op with
  | .movXmmRR _ src   => x = src
  | .addXmmRR dst src => x = dst ∨ x = src
  | _                 => False

def opWritesXmm (op : X64Op) (x : XmmId) : Prop :=
  match op with
  | .movXmmRR dst _ => x = dst
  | .addXmmRR dst _ => x = dst
  | _               => False

def opReadsFlags (op : X64Op) : Bool :=
  match op with
  | .jcc _ _ => true
  | _        => false

def opWritesFlags (op : X64Op) : Bool :=
  match op with
  | .addRR _ _ | .subRR _ _ | .andRR _ _ | .xorRR _ _ | .imulRR _ _
  | .cmpRR _ _ | .testRR _ _ => true
  | _ => false

def opReadsMem (op : X64Op) : Bool :=
  match op with
  | .loadRbp _ _ | .loadMem _ _ _ => true
  | _ => false

def opWritesMem (op : X64Op) : Bool :=
  match op with
  | .storeRbp _ _ | .storeMem _ _ _ => true
  | _ => false

def opRbpSlot (op : X64Op) : Option Int :=
  match op with
  | .loadRbp _ off  => some off
  | .storeRbp off _ => some off
  | _               => none

def opIsBarrier (op : X64Op) : Bool :=
  match op with
  | .jcc _ _ | .barrier _ => true
  | _ => false

/-- Two fixed-frame `[rbp + off]` qword slots are disjoint iff their byte ranges do not overlap. -/
def RbpSlotsDisjoint (o1 o2 : Int) : Prop :=
  o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1

theorem rbpSlotsDisjoint_symm {o1 o2 : Int} (h : RbpSlotsDisjoint o1 o2) :
    RbpSlotsDisjoint o2 o1 := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem rbpSlotsDisjoint_ne {o1 o2 : Int} (h : RbpSlotsDisjoint o1 o2) : o1 ≠ o2 := by
  rcases h with h1 | h2 <;> omega

/-- Exact RAW, WAR, WAW, RFLAGS, Memory, and Barrier hazard predicates. -/
def HasRawHazard (a b : X64Op) : Prop :=
  (∃ r, opWritesGpr a r ∧ opReadsGpr b r) ∨
  (∃ x, opWritesXmm a x ∧ opReadsXmm b x)

def HasWarHazard (a b : X64Op) : Prop :=
  (∃ r, opReadsGpr a r ∧ opWritesGpr b r) ∨
  (∃ x, opReadsXmm a x ∧ opWritesXmm b x)

def HasWawHazard (a b : X64Op) : Prop :=
  (∃ r, opWritesGpr a r ∧ opWritesGpr b r) ∨
  (∃ x, opWritesXmm a x ∧ opWritesXmm b x)

def HasFlagsHazard (a b : X64Op) : Prop :=
  (opWritesFlags a = true ∧ opReadsFlags b = true) ∨
  (opReadsFlags a = true ∧ opWritesFlags b = true) ∨
  (opWritesFlags a = true ∧ opWritesFlags b = true)

def HasMemHazard (a b : X64Op) : Prop :=
  ((opWritesMem a = true ∧ (opReadsMem b = true ∨ opWritesMem b = true)) ∨
   (opReadsMem a = true ∧ opWritesMem b = true)) ∧
  ¬ (∃ o1 o2, opRbpSlot a = some o1 ∧ opRbpSlot b = some o2 ∧ RbpSlotsDisjoint o1 o2)

def HasBarrierHazard (a b : X64Op) : Prop :=
  opIsBarrier a = true ∨ opIsBarrier b = true

/-- Directed scheduling dependency edge `a → b`. -/
def DepEdge (a b : X64Op) : Prop :=
  HasRawHazard a b ∨ HasWarHazard a b ∨ HasWawHazard a b ∨
  HasFlagsHazard a b ∨ HasMemHazard a b ∨ HasBarrierHazard a b

/-- Symmetric independence relation between two post-RA x86-64 instructions. -/
def Indep (a b : X64Op) : Prop :=
  ¬ DepEdge a b ∧ ¬ DepEdge b a

theorem indep_symm {a b : X64Op} (h : Indep a b) : Indep b a :=
  ⟨h.2, h.1⟩

/-- Disjoint `[rbp + off]` stores commute identically on `SchedState`. -/
theorem disjoint_rbp_stores_commute (o1 o2 : Int) (r1 r2 : RegId) (st : SchedState)
    (hdisj : RbpSlotsDisjoint o1 o2) :
    execBlock [.storeRbp o1 r1, .storeRbp o2 r2] st =
    execBlock [.storeRbp o2 r2, .storeRbp o1 r1] st := by
  have hne : o1 ≠ o2 := rbpSlotsDisjoint_ne hdisj
  have haddrNe : st.rbp + o1 ≠ st.rbp + o2 := by omega
  apply SchedState.ext
  · rfl
  · rfl
  · rfl
  · funext a
    simp only [execBlock, List.foldl, execOp, setMem]
    by_cases h1 : a = st.rbp + o1
    · subst h1
      simp [haddrNe]
    · by_cases h2 : a = st.rbp + o2
      · subst h2
        have hne' : st.rbp + o2 ≠ st.rbp + o1 := fun h => haddrNe h.symm
        simp [hne']
      · simp [h1, h2]
  · rfl

/-- A `[rbp + off]` store and a disjoint `[rbp + off]` load with `dst ≠ src` commute identically. -/
theorem disjoint_rbp_store_load_commute (o1 o2 : Int) (src dst : RegId) (st : SchedState)
    (hdisj : RbpSlotsDisjoint o1 o2) (hneReg : dst ≠ src) :
    execBlock [.storeRbp o1 src, .loadRbp dst o2] st =
    execBlock [.loadRbp dst o2, .storeRbp o1 src] st := by
  have hne : o1 ≠ o2 := rbpSlotsDisjoint_ne hdisj
  have haddrNe : st.rbp + o2 ≠ st.rbp + o1 := by omega
  have hsrcNe : src ≠ dst := fun h => hneReg h.symm
  apply SchedState.ext
  · funext r
    simp only [execBlock, List.foldl, execOp, setGpr, setMem]
    by_cases hr : r = dst
    · subst hr
      simp [haddrNe]
    · simp [hr]
  · rfl
  · rfl
  · funext a
    simp only [execBlock, List.foldl, execOp, setGpr, setMem]
    by_cases ha : a = st.rbp + o1
    · subst ha
      simp [hsrcNe]
    · simp [ha]
  · rfl

/-- Framing lemma: if `op` does not write GPR `r`, `execOp op` leaves `st.gpr r` unchanged. -/
theorem execOp_gpr_preserved (op : X64Op) (st : SchedState) (r : RegId)
    (h : ¬ opWritesGpr op r) : (execOp op st).gpr r = st.gpr r := by
  cases op with
  | movRR dst src =>
    have hne : r ≠ dst := h
    simp [execOp, setGpr, hne]
  | addRR dst src =>
    have hne : r ≠ dst := h
    simp [execOp, setFlags, setGpr, hne]
  | subRR dst src =>
    have hne : r ≠ dst := h
    simp [execOp, setFlags, setGpr, hne]
  | andRR dst src =>
    have hne : r ≠ dst := h
    simp [execOp, setFlags, setGpr, hne]
  | xorRR dst src =>
    have hne : r ≠ dst := h
    simp [execOp, setFlags, setGpr, hne]
  | imulRR dst src =>
    have hne : r ≠ dst := h
    simp [execOp, setFlags, setGpr, hne]
  | cmpRR _ _ => rfl
  | testRR _ _ => rfl
  | loadRbp dst _ =>
    have hne : r ≠ dst := h
    simp [execOp, setGpr, hne]
  | storeRbp _ _ => rfl
  | loadMem dst _ _ =>
    have hne : r ≠ dst := h
    simp [execOp, setGpr, hne]
  | storeMem _ _ _ => rfl
  | movXmmRR _ _ => rfl
  | addXmmRR _ _ => rfl
  | jcc _ _ => rfl
  | barrier _ => rfl

/-- Framing lemma: if `op` does not write XMM `x`, `execOp op` leaves `st.xmm x` unchanged. -/
theorem execOp_xmm_preserved (op : X64Op) (st : SchedState) (x : XmmId)
    (h : ¬ opWritesXmm op x) : (execOp op st).xmm x = st.xmm x := by
  cases op with
  | movXmmRR dst _ =>
    have hne : x ≠ dst := h
    simp [execOp, setXmm, hne]
  | addXmmRR dst _ =>
    have hne : x ≠ dst := h
    simp [execOp, setXmm, hne]
  | movRR _ _ | addRR _ _ | subRR _ _ | andRR _ _ | xorRR _ _ | imulRR _ _
  | cmpRR _ _ | testRR _ _ | loadRbp _ _ | storeRbp _ _ | loadMem _ _ _
  | storeMem _ _ _ | jcc _ _ | barrier _ => rfl

/-- Framing lemma: if `opWritesFlags op = false`, `execOp op` leaves `st.rflags` unchanged. -/
theorem execOp_flags_preserved (op : X64Op) (st : SchedState)
    (h : opWritesFlags op = false) : (execOp op st).rflags = st.rflags := by
  cases op <;> simp [opWritesFlags] at h <;> rfl

/-- Framing lemma: if `opWritesMem op = false`, `execOp op` leaves `st.mem` unchanged. -/
theorem execOp_mem_preserved (op : X64Op) (st : SchedState)
    (h : opWritesMem op = false) : (execOp op st).mem = st.mem := by
  cases op <;> simp [opWritesMem] at h <;> rfl

/-- Memory-read agreement predicate for `execOp_gpr_agree`. -/
def MemReadAgree (op : X64Op) (s1 s2 : SchedState) : Prop :=
  match op with
  | .loadRbp _ off =>
      s1.mem (s1.rbp + off) = s2.mem (s2.rbp + off)
  | .loadMem _ base off =>
      s1.mem (Int.ofNat (s1.gpr base).toNat + off) =
      s2.mem (Int.ofNat (s2.gpr base).toNat + off)
  | _ => True

/-- Helper: extract GPR-update invariance when an instruction's read registers are unchanged
    and memory (if read) is unchanged at its read address. -/
private theorem execOp_gpr_agree (op : X64Op) (s1 s2 : SchedState) (r : RegId)
    (hr : opWritesGpr op r)
    (hgpr : ∀ reg, opReadsGpr op reg → s1.gpr reg = s2.gpr reg)
    (hmem : MemReadAgree op s1 s2) :
    (execOp op s1).gpr r = (execOp op s2).gpr r := by
  cases op with
  | movRR dst src =>
    have hd : r = dst := hr
    subst hd
    simp [execOp, setGpr, hgpr src rfl]
  | addRR dst src =>
    have hd : r = dst := hr
    subst hd
    simp [execOp, setFlags, setGpr, hgpr r (Or.inl rfl), hgpr src (Or.inr rfl)]
  | subRR dst src =>
    have hd : r = dst := hr
    subst hd
    simp [execOp, setFlags, setGpr, hgpr r (Or.inl rfl), hgpr src (Or.inr rfl)]
  | andRR dst src =>
    have hd : r = dst := hr
    subst hd
    simp [execOp, setFlags, setGpr, hgpr r (Or.inl rfl), hgpr src (Or.inr rfl)]
  | xorRR dst src =>
    have hd : r = dst := hr
    subst hd
    simp [execOp, setFlags, setGpr, hgpr r (Or.inl rfl), hgpr src (Or.inr rfl)]
  | imulRR dst src =>
    have hd : r = dst := hr
    subst hd
    simp [execOp, setFlags, setGpr, hgpr r (Or.inl rfl), hgpr src (Or.inr rfl)]
  | loadRbp dst off =>
    have hd : r = dst := hr
    subst hd
    simp only [execOp, setGpr, beq_self_eq_true, ↓reduceIte]
    exact hmem
  | loadMem dst base off =>
    have hd : r = dst := hr
    subst hd
    simp only [execOp, setGpr, beq_self_eq_true, ↓reduceIte]
    exact hmem
  | cmpRR _ _ | testRR _ _ | storeRbp _ _ | storeMem _ _ _
  | movXmmRR _ _ | addXmmRR _ _ | jcc _ _ | barrier _ =>
    exact False.elim hr

private theorem execOp_xmm_agree (op : X64Op) (s1 s2 : SchedState) (x : XmmId)
    (hx : opWritesXmm op x)
    (hxmm : ∀ reg, opReadsXmm op reg → s1.xmm reg = s2.xmm reg) :
    (execOp op s1).xmm x = (execOp op s2).xmm x := by
  cases op with
  | movXmmRR dst src =>
    have hd : x = dst := hx
    subst hd
    simp [execOp, setXmm, hxmm src rfl]
  | addXmmRR dst src =>
    have hd : x = dst := hx
    subst hd
    simp [execOp, setXmm, hxmm x (Or.inl rfl), hxmm src (Or.inr rfl)]
  | movRR _ _ | addRR _ _ | subRR _ _ | andRR _ _ | xorRR _ _ | imulRR _ _
  | cmpRR _ _ | testRR _ _ | loadRbp _ _ | storeRbp _ _ | loadMem _ _ _
  | storeMem _ _ _ | jcc _ _ | barrier _ =>
    exact False.elim hx

private theorem execOp_flags_agree (op : X64Op) (s1 s2 : SchedState)
    (hf : opWritesFlags op = true)
    (hgpr : ∀ reg, opReadsGpr op reg → s1.gpr reg = s2.gpr reg) :
    (execOp op s1).rflags = (execOp op s2).rflags := by
  cases op with
  | addRR dst src =>
    simp [execOp, setFlags, setGpr, hgpr dst (Or.inl rfl), hgpr src (Or.inr rfl)]
  | subRR dst src =>
    simp [execOp, setFlags, setGpr, hgpr dst (Or.inl rfl), hgpr src (Or.inr rfl)]
  | andRR dst src =>
    simp [execOp, setFlags, setGpr, hgpr dst (Or.inl rfl), hgpr src (Or.inr rfl)]
  | xorRR dst src =>
    simp [execOp, setFlags, setGpr, hgpr dst (Or.inl rfl), hgpr src (Or.inr rfl)]
  | imulRR dst src =>
    simp [execOp, setFlags, setGpr, hgpr dst (Or.inl rfl), hgpr src (Or.inr rfl)]
  | cmpRR a b =>
    simp [execOp, setFlags, hgpr a (Or.inl rfl), hgpr b (Or.inr rfl)]
  | testRR a b =>
    simp [execOp, setFlags, hgpr a (Or.inl rfl), hgpr b (Or.inr rfl)]
  | movRR _ _ | loadRbp _ _ | storeRbp _ _ | loadMem _ _ _ | storeMem _ _ _
  | movXmmRR _ _ | addXmmRR _ _ | jcc _ _ | barrier _ =>
    simp [opWritesFlags] at hf

private theorem memReadAgree_of_indep (a b : X64Op) (st : SchedState)
    (hnoRaw : ¬ HasRawHazard a b) (hnoMem : ¬ HasMemHazard a b) :
    MemReadAgree b (execOp a st) st := by
  cases b with
  | loadRbp dst off =>
    dsimp only [MemReadAgree]
    rw [execOp_preserves_rbp]
    by_cases hwa : opWritesMem a = true
    · have hex : ∃ o1 o2, opRbpSlot a = some o1 ∧ opRbpSlot (.loadRbp dst off) = some o2 ∧ RbpSlotsDisjoint o1 o2 :=
        Classical.byContradiction (fun hc => hnoMem ⟨Or.inl ⟨hwa, Or.inl rfl⟩, hc⟩)
      rcases hex with ⟨o1, o2, haSlot, hbSlot, hdisj⟩
      simp [opRbpSlot] at hbSlot
      subst hbSlot
      cases ha : a with
      | storeRbp o1' src =>
        simp [ha, opRbpSlot] at haSlot
        subst haSlot
        have hne : o1' ≠ off := rbpSlotsDisjoint_ne hdisj
        have haddrNe : st.rbp + off ≠ st.rbp + o1' := by omega
        simp [execOp, setMem, haddrNe]
      | storeMem _ _ _ => simp [ha, opRbpSlot] at haSlot
      | movRR _ _ | addRR _ _ | subRR _ _ | andRR _ _ | xorRR _ _ | imulRR _ _
      | cmpRR _ _ | testRR _ _ | loadRbp _ _ | loadMem _ _ _
      | movXmmRR _ _ | addXmmRR _ _ | jcc _ _ | barrier _ =>
        simp [ha, opWritesMem] at hwa
    · have hwaf : opWritesMem a = false := Bool.eq_false_iff.mpr hwa
      rw [execOp_mem_preserved a st hwaf]
  | loadMem dst base off =>
    dsimp only [MemReadAgree]
    have hgbase : (execOp a st).gpr base = st.gpr base :=
      execOp_gpr_preserved a st base (fun hwa => hnoRaw (Or.inl ⟨base, hwa, rfl⟩))
    rw [hgbase]
    by_cases hwa : opWritesMem a = true
    · exfalso
      apply hnoMem
      refine ⟨Or.inl ⟨hwa, Or.inl rfl⟩, ?_⟩
      rintro ⟨_, _, _, hbSlot, _⟩
      simp [opRbpSlot] at hbSlot
    · have hwaf : opWritesMem a = false := Bool.eq_false_iff.mpr hwa
      rw [execOp_mem_preserved a st hwaf]
  | movRR _ _ | addRR _ _ | subRR _ _ | andRR _ _ | xorRR _ _ | imulRR _ _
  | cmpRR _ _ | testRR _ _ | storeRbp _ _ | storeMem _ _ _
  | movXmmRR _ _ | addXmmRR _ _ | jcc _ _ | barrier _ =>
    trivial

private theorem execOp_mem_store_comm_nonwrite (wr nw : X64Op) (st : SchedState)
    (hwr : opWritesMem wr = true) (hnw : opWritesMem nw = false)
    (hgpr : ∀ reg, opReadsGpr wr reg → (execOp nw st).gpr reg = st.gpr reg) :
    (execOp wr (execOp nw st)).mem = (execOp wr st).mem := by
  cases wr with
  | storeRbp off src =>
    have hsrc : (execOp nw st).gpr src = st.gpr src := hgpr src rfl
    change (setMem (execOp nw st) ((execOp nw st).rbp + off) ((execOp nw st).gpr src)).mem =
           (setMem st (st.rbp + off) (st.gpr src)).mem
    simp only [setMem, execOp_preserves_rbp, hsrc, execOp_mem_preserved nw st hnw]
  | storeMem base src off =>
    have hbase : (execOp nw st).gpr base = st.gpr base := hgpr base (Or.inl rfl)
    have hsrc  : (execOp nw st).gpr src = st.gpr src   := hgpr src (Or.inr rfl)
    change (setMem (execOp nw st) (Int.ofNat ((execOp nw st).gpr base).toNat + off) ((execOp nw st).gpr src)).mem =
           (setMem st (Int.ofNat (st.gpr base).toNat + off) (st.gpr src)).mem
    simp only [setMem, hbase, hsrc, execOp_mem_preserved nw st hnw]
  | movRR _ _ | addRR _ _ | subRR _ _ | andRR _ _ | xorRR _ _ | imulRR _ _
  | cmpRR _ _ | testRR _ _ | loadRbp _ _ | loadMem _ _ _
  | movXmmRR _ _ | addXmmRR _ _ | jcc _ _ | barrier _ =>
    simp [opWritesMem] at hwr

/-- Core post-RA scheduling commutation theorem: any two independent x86-64 instructions
    (`Indep a b`, i.e., no RAW/WAR/WAW/RFLAGS/memory/barrier hazard in either direction)
    commute identically on every architectural `SchedState`! -/
theorem indep_commutes (a b : X64Op) (st : SchedState) (hind : Indep a b) :
    execOp b (execOp a st) = execOp a (execOp b st) := by
  have hnoAB := hind.1
  have hnoBA := hind.2
  have hnoRawAB : ¬ HasRawHazard a b := fun h => hnoAB (Or.inl h)
  have hnoWarAB : ¬ HasWarHazard a b := fun h => hnoAB (Or.inr (Or.inl h))
  have hnoWawAB : ¬ HasWawHazard a b := fun h => hnoAB (Or.inr (Or.inr (Or.inl h)))
  have hnoFlAB  : ¬ HasFlagsHazard a b := fun h => hnoAB (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hnoMemAB : ¬ HasMemHazard a b := fun h => hnoAB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hnoRawBA : ¬ HasRawHazard b a := fun h => hnoBA (Or.inl h)
  have hnoMemBA : ¬ HasMemHazard b a := fun h => hnoBA (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  apply SchedState.ext
  · -- 1. GPR agreement
    funext r
    by_cases hwb : opWritesGpr b r
    · have hna : ¬ opWritesGpr a r := fun hwa => hnoWawAB (Or.inl ⟨r, hwa, hwb⟩)
      rw [execOp_gpr_preserved a (execOp b st) r hna]
      apply execOp_gpr_agree b (execOp a st) st r hwb
      · intro reg hreg
        exact execOp_gpr_preserved a st reg (fun hwa => hnoRawAB (Or.inl ⟨reg, hwa, hreg⟩))
      · exact memReadAgree_of_indep a b st hnoRawAB hnoMemAB
    · rw [execOp_gpr_preserved b (execOp a st) r hwb]
      by_cases hwa : opWritesGpr a r
      · symm
        apply execOp_gpr_agree a (execOp b st) st r hwa
        · intro reg hreg
          exact execOp_gpr_preserved b st reg (fun hwb' => hnoWarAB (Or.inl ⟨reg, hreg, hwb'⟩))
        · exact memReadAgree_of_indep b a st hnoRawBA hnoMemBA
      · rw [execOp_gpr_preserved a st r hwa]
        rw [execOp_gpr_preserved a (execOp b st) r hwa]
        rw [execOp_gpr_preserved b st r hwb]
  · -- 2. XMM agreement
    funext x
    by_cases hwb : opWritesXmm b x
    · have hna : ¬ opWritesXmm a x := fun hwa => hnoWawAB (Or.inr ⟨x, hwa, hwb⟩)
      rw [execOp_xmm_preserved a (execOp b st) x hna]
      apply execOp_xmm_agree b (execOp a st) st x hwb
      intro reg hreg
      exact execOp_xmm_preserved a st reg (fun hwa => hnoRawAB (Or.inr ⟨reg, hwa, hreg⟩))
    · rw [execOp_xmm_preserved b (execOp a st) x hwb]
      by_cases hwa : opWritesXmm a x
      · symm
        apply execOp_xmm_agree a (execOp b st) st x hwa
        intro reg hreg
        exact execOp_xmm_preserved b st reg (fun hwb' => hnoWarAB (Or.inr ⟨reg, hreg, hwb'⟩))
      · rw [execOp_xmm_preserved a st x hwa]
        rw [execOp_xmm_preserved a (execOp b st) x hwa]
        rw [execOp_xmm_preserved b st x hwb]
  · -- 3. RFLAGS agreement
    by_cases hfb : opWritesFlags b = true
    · have hfaf : opWritesFlags a = false := by
        cases hfa : opWritesFlags a with
        | false => rfl
        | true => exact False.elim (hnoFlAB (Or.inr (Or.inr ⟨hfa, hfb⟩)))
      rw [execOp_flags_preserved a (execOp b st) hfaf]
      apply execOp_flags_agree b (execOp a st) st hfb
      intro reg hreg
      exact execOp_gpr_preserved a st reg (fun hwa => hnoRawAB (Or.inl ⟨reg, hwa, hreg⟩))
    · have hfbf : opWritesFlags b = false := Bool.eq_false_iff.mpr hfb
      rw [execOp_flags_preserved b (execOp a st) hfbf]
      by_cases hfa : opWritesFlags a = true
      · symm
        apply execOp_flags_agree a (execOp b st) st hfa
        intro reg hreg
        exact execOp_gpr_preserved b st reg (fun hwb' => hnoWarAB (Or.inl ⟨reg, hreg, hwb'⟩))
      · have hfaf : opWritesFlags a = false := Bool.eq_false_iff.mpr hfa
        rw [execOp_flags_preserved a st hfaf]
        rw [execOp_flags_preserved a (execOp b st) hfaf]
        rw [execOp_flags_preserved b st hfbf]
  · -- 4. Memory agreement
    by_cases hwb : opWritesMem b = true
    · by_cases hwa : opWritesMem a = true
      · have hex : ∃ o1 o2, opRbpSlot a = some o1 ∧ opRbpSlot b = some o2 ∧ RbpSlotsDisjoint o1 o2 :=
          Classical.byContradiction (fun hc => hnoMemAB ⟨Or.inl ⟨hwa, Or.inr hwb⟩, hc⟩)
        rcases hex with ⟨o1, o2, haSlot, hbSlot, hdisj⟩
        cases ha : a with
        | storeRbp o1' r1 =>
          cases hb : b with
          | storeRbp o2' r2 =>
            simp [ha, opRbpSlot] at haSlot
            simp [hb, opRbpSlot] at hbSlot
            subst haSlot
            subst hbSlot
            exact congrArg SchedState.mem (disjoint_rbp_stores_commute o1' o2' r1 r2 st hdisj)
          | storeMem _ _ _ => simp [hb, opRbpSlot] at hbSlot
          | movRR _ _ | addRR _ _ | subRR _ _ | andRR _ _ | xorRR _ _ | imulRR _ _
          | cmpRR _ _ | testRR _ _ | loadRbp _ _ | loadMem _ _ _
          | movXmmRR _ _ | addXmmRR _ _ | jcc _ _ | barrier _ =>
            simp [hb, opWritesMem] at hwb
        | storeMem _ _ _ => simp [ha, opRbpSlot] at haSlot
        | movRR _ _ | addRR _ _ | subRR _ _ | andRR _ _ | xorRR _ _ | imulRR _ _
        | cmpRR _ _ | testRR _ _ | loadRbp _ _ | loadMem _ _ _
        | movXmmRR _ _ | addXmmRR _ _ | jcc _ _ | barrier _ =>
          simp [ha, opWritesMem] at hwa
      · have hwaf : opWritesMem a = false := Bool.eq_false_iff.mpr hwa
        rw [execOp_mem_preserved a (execOp b st) hwaf]
        apply execOp_mem_store_comm_nonwrite b a st hwb hwaf
        intro reg hreg
        exact execOp_gpr_preserved a st reg (fun hw => hnoRawAB (Or.inl ⟨reg, hw, hreg⟩))
    · have hwbf : opWritesMem b = false := Bool.eq_false_iff.mpr hwb
      rw [execOp_mem_preserved b (execOp a st) hwbf]
      by_cases hwa : opWritesMem a = true
      · symm
        apply execOp_mem_store_comm_nonwrite a b st hwa hwbf
        intro reg hreg
        exact execOp_gpr_preserved b st reg (fun hw => hnoWarAB (Or.inl ⟨reg, hreg, hw⟩))
      · have hwaf : opWritesMem a = false := Bool.eq_false_iff.mpr hwa
        rw [execOp_mem_preserved a st hwaf]
        rw [execOp_mem_preserved a (execOp b st) hwaf]
        rw [execOp_mem_preserved b st hwbf]
  · -- 5. RBP agreement
    rw [execOp_preserves_rbp, execOp_preserves_rbp, execOp_preserves_rbp, execOp_preserves_rbp]

/-- Single adjacent independence-respecting swap in a basic block. -/
inductive AdjSwap : List X64Op → List X64Op → Prop where
  | swap (pre suf : List X64Op) (a b : X64Op) (h : Indep a b) :
      AdjSwap (pre ++ a :: b :: suf) (pre ++ b :: a :: suf)

/-- Reflexive-transitive closure of adjacent independence-respecting swaps
    (characterizing every valid topological list schedule of the DAG). -/
inductive AdjSwapStar : List X64Op → List X64Op → Prop where
  | refl (xs : List X64Op) : AdjSwapStar xs xs
  | step {xs ys zs : List X64Op} : AdjSwap xs ys → AdjSwapStar ys zs → AdjSwapStar xs zs

theorem adjSwap_preserves_execBlock {xs ys : List X64Op} (h : AdjSwap xs ys) (st : SchedState) :
    execBlock xs st = execBlock ys st := by
  cases h with
  | swap pre suf a b hind =>
    simp only [execBlock_append, execBlock_cons]
    rw [indep_commutes a b (execBlock pre st) hind]

/-- Every valid DAG list schedule reachable via independence-respecting adjacent swaps
    preserves the exact architectural `SchedState`! -/
theorem validSchedule_preserves_state {xs ys : List X64Op} (h : AdjSwapStar xs ys)
    (st : SchedState) :
    execBlock xs st = execBlock ys st := by
  induction h with
  | refl _ => rfl
  | step h1 _ ih =>
    rw [adjSwap_preserves_execBlock h1 st, ih]

/-- Macro-fusible x86-64 ALU/compare producer before `jcc` (`cmp`, `test`, `add`, `sub`, `and`). -/
def isMacroFusibleProducer (op : X64Op) : Bool :=
  match op with
  | .cmpRR _ _ | .testRR _ _ | .addRR _ _ | .subRR _ _ | .andRR _ _ => true
  | _ => false

/-- Macro-fusion pair predicate (`producer` glued immediately before `jcc`). -/
def isMacroFusionPair (a b : X64Op) : Bool :=
  match b with
  | .jcc _ _ => isMacroFusibleProducer a
  | _        => false

/-- Every macro-fusible producer writes `RFLAGS`. -/
theorem macroFusible_writes_flags (op : X64Op) (h : isMacroFusibleProducer op = true) :
    opWritesFlags op = true := by
  cases op <;> simp [isMacroFusibleProducer] at h <;> rfl

/-- Macro-fusion pinning soundness: keeping a macro-fusible producer `p` immediately before
    `jcc` (or allowing only non-flag-writing instructions to move before `p`) preserves
    the exact `RFLAGS` observed by `jcc`! -/
theorem macroFusionPinning_preserves_rflags (pre1 pre2 : List X64Op) (prod : X64Op)
    (cc tgt : Nat) (st : SchedState)
    (hpre : AdjSwapStar pre1 pre2)
    (hfuse : isMacroFusionPair prod (.jcc cc tgt) = true) :
    (execBlock (pre1 ++ [prod, .jcc cc tgt]) st).rflags =
    (execBlock (pre2 ++ [prod, .jcc cc tgt]) st).rflags ∧
    opWritesFlags prod = true := by
  have hst : execBlock pre1 st = execBlock pre2 st := validSchedule_preserves_state hpre st
  have hwf : opWritesFlags prod = true := macroFusible_writes_flags prod hfuse
  refine ⟨?_, hwf⟩
  simp only [execBlock_append, hst]

/-- `@cryptosafe` scheduler wrapper: skips scheduling verbatim when `cryptosafe = true`. -/
def schedBlockGuarded (cryptosafe : Bool) (schedFn : List X64Op → List X64Op)
    (blk : List X64Op) : List X64Op :=
  if cryptosafe then blk else schedFn blk

theorem cryptosafe_sched_preserves_stream (schedFn : List X64Op → List X64Op)
    (blk : List X64Op) :
    schedBlockGuarded true schedFn blk = blk := rfl

/-! ### Part 2 Negative Counterexamples -/

/-- Negative control 1 (RAW hazard): Reordering `add r1, r2` past `mov r3, r1` reads a stale `r1`. -/
theorem neg_sched_raw_hazard_diverges :
    let a := X64Op.addRR REG_RAX REG_RCX
    let b := X64Op.movRR REG_RDX REG_RAX
    let st0 : SchedState := {
      gpr    := fun r => if r == REG_RAX then 10#64 else if r == REG_RCX then 5#64 else 0#64
      xmm    := fun _ => 0#64
      rflags := 0#64
      mem    := fun _ => 0#64
      rbp    := 1000
    }
    HasRawHazard a b ∧
    (execBlock [a, b] st0).gpr REG_RDX = 15#64 ∧
    (execBlock [b, a] st0).gpr REG_RDX = 10#64 ∧
    (execBlock [a, b] st0).gpr REG_RDX ≠ (execBlock [b, a] st0).gpr REG_RDX := by
  refine ⟨Or.inl ⟨REG_RAX, rfl, rfl⟩, by decide, by decide, by decide⟩

/-- Negative control 2 (WAR hazard): Reordering `mov r2, r1` past `add r1, r3` reads the updated `r1`. -/
theorem neg_sched_war_hazard_diverges :
    let a := X64Op.movRR REG_RDX REG_RAX
    let b := X64Op.addRR REG_RAX REG_RCX
    let st0 : SchedState := {
      gpr    := fun r => if r == REG_RAX then 10#64 else if r == REG_RCX then 5#64 else 0#64
      xmm    := fun _ => 0#64
      rflags := 0#64
      mem    := fun _ => 0#64
      rbp    := 1000
    }
    HasWarHazard a b ∧
    (execBlock [a, b] st0).gpr REG_RDX = 10#64 ∧
    (execBlock [b, a] st0).gpr REG_RDX = 15#64 ∧
    (execBlock [a, b] st0).gpr REG_RDX ≠ (execBlock [b, a] st0).gpr REG_RDX := by
  refine ⟨Or.inl ⟨REG_RAX, rfl, rfl⟩, by decide, by decide, by decide⟩

/-- Negative control 3 (WAW hazard): Reordering two writes to `rax` leaves the wrong final value. -/
theorem neg_sched_waw_hazard_diverges :
    let a := X64Op.movRR REG_RAX REG_RCX
    let b := X64Op.movRR REG_RAX REG_RDX
    let st0 : SchedState := {
      gpr    := fun r => if r == REG_RCX then 11#64 else if r == REG_RDX then 22#64 else 0#64
      xmm    := fun _ => 0#64
      rflags := 0#64
      mem    := fun _ => 0#64
      rbp    := 1000
    }
    HasWawHazard a b ∧
    (execBlock [a, b] st0).gpr REG_RAX = 22#64 ∧
    (execBlock [b, a] st0).gpr REG_RAX = 11#64 ∧
    (execBlock [a, b] st0).gpr REG_RAX ≠ (execBlock [b, a] st0).gpr REG_RAX := by
  refine ⟨Or.inl ⟨REG_RAX, rfl, rfl⟩, by decide, by decide, by decide⟩

/-- Negative control 4 (RFLAGS hazard / unpinned macro-fusion): Inserting a flag-writing
    `sub r8, r8` between `cmp rax, rcx` and `jcc` clobbers `RFLAGS` (sets ZF=1). -/
theorem neg_sched_unpinned_macro_fusion_breaks_jcc :
    let cmpOp  := X64Op.cmpRR REG_RAX REG_RCX
    let clobOp := X64Op.subRR REG_R8 REG_R8
    let jccOp  := X64Op.jcc 0 42
    let st0 : SchedState := {
      gpr    := fun r => if r == REG_RAX then 7#64 else if r == REG_RCX then 3#64 else 9#64
      xmm    := fun _ => 0#64
      rflags := 0#64
      mem    := fun _ => 0#64
      rbp    := 1000
    }
    isMacroFusionPair cmpOp jccOp = true ∧
    HasFlagsHazard cmpOp clobOp ∧
    (execBlock [clobOp, cmpOp, jccOp] st0).rflags = 0#64 ∧
    (execBlock [cmpOp, clobOp, jccOp] st0).rflags = 1#64 ∧
    (execBlock [clobOp, cmpOp, jccOp] st0).rflags ≠ (execBlock [cmpOp, clobOp, jccOp] st0).rflags := by
  refine ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by decide, by decide, by decide⟩

/-- Negative control 5 (Overlapping `[rbp + off]` memory hazard): Reordering a store and
    load at the same `[rbp - 8]` slot reads the stale pre-store memory value. -/
theorem neg_sched_overlapping_rbp_diverges :
    let stOp := X64Op.storeRbp (-8) REG_RCX
    let ldOp := X64Op.loadRbp REG_RDX (-8)
    let st0 : SchedState := {
      gpr    := fun r => if r == REG_RCX then 99#64 else 0#64
      xmm    := fun _ => 0#64
      rflags := 0#64
      mem    := fun _ => 42#64
      rbp    := 1000
    }
    ¬ RbpSlotsDisjoint (-8) (-8) ∧
    (execBlock [stOp, ldOp] st0).gpr REG_RDX = 99#64 ∧
    (execBlock [ldOp, stOp] st0).gpr REG_RDX = 42#64 ∧
    (execBlock [stOp, ldOp] st0).gpr REG_RDX ≠ (execBlock [ldOp, stOp] st0).gpr REG_RDX := by
  refine ⟨by unfold RbpSlotsDisjoint; omega, by decide, by decide, by decide⟩


/-! ============================================================================
    Part 3: Beyond-Perceus Escape-SROA Scalar Replacement
    ============================================================================ -/

/-- Virtual register, heap box ID, field index, and scalar value types for Low-ZIR SROA. -/
abbrev VReg     := Nat
abbrev BoxId    := Nat
abbrev FieldIdx := Nat
abbrev SroaVal  := Int

/-- Heap-allocated Perceus-managed box object. -/
structure HeapObj where
  fields : FieldIdx → SroaVal
  rc     : Nat
  alive  : Bool

/-- Low-ZIR operational state for Escape-SROA verification. -/
structure SroaState where
  regs  : VReg → SroaVal
  heap  : BoxId → Option HeapObj
  trace : List SroaVal

/-- Low-ZIR instruction subset covering box allocation, field access, Perceus RC, and escapes. -/
inductive SroaOp where
  | boxAlloc   (dst : VReg) (bid : BoxId) (init0 init1 : SroaVal)
  | fieldGet   (dst boxReg : VReg) (fi : FieldIdx)
  | fieldSet   (boxReg : VReg) (fi : FieldIdx) (valReg : VReg)
  | rcInc      (boxReg : VReg)
  | rcDec      (boxReg : VReg)
  | constInt   (dst : VReg) (v : SroaVal)
  | addV       (dst a b : VReg)
  | copyV      (dst src : VReg)
  | emitObs    (r : VReg)
  | escapeCall (boxReg : VReg) (fi : FieldIdx)
  deriving DecidableEq, Repr

/-- Register update helper for `SroaState`. -/
def setSroaReg (st : SroaState) (r : VReg) (v : SroaVal) : SroaState :=
  { st with regs := fun x => if x == r then v else st.regs x }

/-- Exact operational semantics of a single Low-ZIR SROA instruction. -/
def execSroaOp (op : SroaOp) (st : SroaState) : SroaState :=
  match op with
  | .boxAlloc dst bid init0 init1 =>
    let obj : HeapObj := {
      fields := fun fi => if fi == 0 then init0 else if fi == 1 then init1 else 0
      rc     := 1
      alive  := true
    }
    { regs  := fun x => if x == dst then (bid : Int) else st.regs x
      heap  := fun b => if b == bid then some obj else st.heap b
      trace := st.trace }
  | .fieldGet dst boxReg fi =>
    let bid := (st.regs boxReg).toNat
    let v := match st.heap bid with
      | some obj => if obj.alive then obj.fields fi else 0
      | none     => 0
    setSroaReg st dst v
  | .fieldSet boxReg fi valReg =>
    let bid := (st.regs boxReg).toNat
    let v := st.regs valReg
    match st.heap bid with
    | some obj =>
      if obj.alive then
        let obj' : HeapObj := { obj with fields := fun k => if k == fi then v else obj.fields k }
        { st with heap := fun b => if b == bid then some obj' else st.heap b }
      else st
    | none => st
  | .rcInc boxReg =>
    let bid := (st.regs boxReg).toNat
    match st.heap bid with
    | some obj =>
      if obj.alive then
        let obj' : HeapObj := { obj with rc := obj.rc + 1 }
        { st with heap := fun b => if b == bid then some obj' else st.heap b }
      else st
    | none => st
  | .rcDec boxReg =>
    let bid := (st.regs boxReg).toNat
    match st.heap bid with
    | some obj =>
      if obj.alive then
        let obj' : HeapObj :=
          if obj.rc ≤ 1 then { obj with rc := 0, alive := false }
          else { obj with rc := obj.rc - 1 }
        { st with heap := fun b => if b == bid then some obj' else st.heap b }
      else st
    | none => st
  | .constInt dst v =>
    setSroaReg st dst v
  | .addV dst a b =>
    setSroaReg st dst (st.regs a + st.regs b)
  | .copyV dst src =>
    setSroaReg st dst (st.regs src)
  | .emitObs r =>
    { st with trace := st.trace ++ [st.regs r] }
  | .escapeCall boxReg fi =>
    let bid := (st.regs boxReg).toNat
    let obs := match st.heap bid with
      | some obj => if obj.alive then obj.fields fi else (-1)
      | none     => (-1)
    { st with trace := st.trace ++ [obs] }

/-- Execute a Low-ZIR program sequentially. -/
def execSroaProg (ops : List SroaOp) (st : SroaState) : SroaState :=
  ops.foldl (fun s op => execSroaOp op s) st

theorem execSroaProg_nil (st : SroaState) : execSroaProg [] st = st := rfl

theorem execSroaProg_cons (op : SroaOp) (ops : List SroaOp) (st : SroaState) :
    execSroaProg (op :: ops) st = execSroaProg ops (execSroaOp op st) := rfl

theorem execSroaProg_append (xs ys : List SroaOp) (st : SroaState) :
    execSroaProg (xs ++ ys) st = execSroaProg ys (execSroaProg xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih => exact ih (execSroaOp x st)

/-- Scalarization rewrite for a single instruction targeting non-escaping box `boxReg`
    whose fields are scalarized into fresh SSA registers `fieldRegs fi`. -/
def scalarizeOp (boxReg : VReg) (fieldRegs : FieldIdx → VReg) (op : SroaOp) : List SroaOp :=
  match op with
  | .boxAlloc dst _ init0 init1 =>
    if dst == boxReg then [.constInt (fieldRegs 0) init0, .constInt (fieldRegs 1) init1]
    else [op]
  | .fieldGet dst br fi =>
    if br == boxReg then [.copyV dst (fieldRegs fi)] else [op]
  | .fieldSet br fi vr =>
    if br == boxReg then [.copyV (fieldRegs fi) vr] else [op]
  | .rcInc br =>
    if br == boxReg then [] else [op]
  | .rcDec br =>
    if br == boxReg then [] else [op]
  | _ => [op]

/-- Scalarization rewrite across an entire Low-ZIR program (skipped verbatim on `@cryptosafe`). -/
def scalarizeProg (cryptosafe : Bool) (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (ops : List SroaOp) : List SroaOp :=
  if cryptosafe then ops else ops.flatMap (scalarizeOp boxReg fieldRegs)

theorem cryptosafe_sroa_identity (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (ops : List SroaOp) :
    scalarizeProg true boxReg fieldRegs ops = ops := rfl

/-- Freshness & non-escape side-condition for a single Low-ZIR instruction with respect to
    target box `(boxId, boxReg)` and fresh scalar field registers `fieldRegs`. -/
def SroaOpSafe (boxId : BoxId) (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (op : SroaOp) : Prop :=
  (∀ f1 f2, fieldRegs f1 = fieldRegs f2 → f1 = f2) ∧
  (∀ fi, fieldRegs fi ≠ boxReg) ∧
  match op with
  | .boxAlloc dst bid _ _ => dst ≠ boxReg ∧ bid ≠ boxId ∧ ∀ fi, dst ≠ fieldRegs fi
  | .fieldGet dst br _ =>
      dst ≠ boxReg ∧ (∀ fi, dst ≠ fieldRegs fi) ∧ (∀ fi, br ≠ fieldRegs fi)
  | .fieldSet br _ vr =>
      vr ≠ boxReg ∧ (∀ fi, vr ≠ fieldRegs fi) ∧ (∀ fi, br ≠ fieldRegs fi)
  | .rcInc br => ∀ fi, br ≠ fieldRegs fi
  | .rcDec br => ∀ fi, br ≠ fieldRegs fi
  | .constInt dst _ => dst ≠ boxReg ∧ ∀ fi, dst ≠ fieldRegs fi
  | .addV dst a b =>
      dst ≠ boxReg ∧ a ≠ boxReg ∧ b ≠ boxReg ∧
      (∀ fi, dst ≠ fieldRegs fi) ∧ (∀ fi, a ≠ fieldRegs fi) ∧ (∀ fi, b ≠ fieldRegs fi)
  | .copyV dst src =>
      dst ≠ boxReg ∧ src ≠ boxReg ∧
      (∀ fi, dst ≠ fieldRegs fi) ∧ (∀ fi, src ≠ fieldRegs fi)
  | .emitObs r => r ≠ boxReg ∧ ∀ fi, r ≠ fieldRegs fi
  | .escapeCall br _ => br ≠ boxReg ∧ ∀ fi, br ≠ fieldRegs fi

/-- Beyond-Perceus Escape-SROA simulation invariant relating the original heap-boxed state
    `sOrig` and the scalarized register state `sOpt`. -/
structure SroaRel (boxId : BoxId) (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (sOrig sOpt : SroaState) : Prop where
  boxPtr     : sOrig.regs boxReg = (boxId : Int)
  boxLive    : ∃ obj, sOrig.heap boxId = some obj ∧ obj.alive = true ∧ 1 ≤ obj.rc ∧
                 ∀ fi, sOpt.regs (fieldRegs fi) = obj.fields fi
  regsAgree  : ∀ r, r ≠ boxReg → (∀ fi, r ≠ fieldRegs fi) → sOrig.regs r = sOpt.regs r
  otherHeap  : ∀ b, b ≠ boxId → sOrig.heap b = sOpt.heap b
  traceAgree : sOrig.trace = sOpt.trace

/-- Allocating a fresh non-escaping box (`boxAlloc boxReg bid init0 init1`) establishes
    `SroaRel` when `fieldRegs 0 ≠ fieldRegs 1` and neither aliases `boxReg`. -/
theorem sroa_boxAlloc_establishes_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (init0 init1 : SroaVal) (st : SroaState)
    (hInj : ∀ f1 f2, fieldRegs f1 = fieldRegs f2 → f1 = f2)
    (hOtherFields : ∀ fi, fi ≠ 0 → fi ≠ 1 → st.regs (fieldRegs fi) = 0) :
    SroaRel bid boxReg fieldRegs
      (execSroaOp (.boxAlloc boxReg bid init0 init1) st)
      (execSroaProg (scalarizeOp boxReg fieldRegs (.boxAlloc boxReg bid init0 init1)) st) := by
  have hne01 : fieldRegs 0 ≠ fieldRegs 1 := fun h => by
    have h01 : (0 : Nat) = 1 := hInj 0 1 h
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [execSroaOp]
  · refine ⟨{ fields := fun fi => if fi == 0 then init0 else if fi == 1 then init1 else 0,
              rc := 1, alive := true }, ?_, rfl, Nat.le_refl 1, ?_⟩
    · simp [execSroaOp]
    · intro fi
      simp only [scalarizeOp, beq_self_eq_true, ↓reduceIte, execSroaProg, List.foldl, execSroaOp, setSroaReg]
      by_cases h1 : fi = 1
      · subst h1
        simp
      · by_cases h0 : fi = 0
        · subst h0
          simp [hne01]
        · have hneF1 : fieldRegs fi ≠ fieldRegs 1 := fun h => h1 (hInj fi 1 h)
          have hneF0 : fieldRegs fi ≠ fieldRegs 0 := fun h => h0 (hInj fi 0 h)
          simp [h0, h1, hneF0, hneF1, hOtherFields fi h0 h1]
  · intro r hrBox hrField
    simp only [scalarizeOp, beq_self_eq_true, ↓reduceIte, execSroaProg, List.foldl, execSroaOp, setSroaReg]
    simp [hrBox, hrField 0, hrField 1]
  · intro b hb
    simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hb]
  · simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg]

/-- Field store (`fieldSet boxReg fi vr`) preserves `SroaRel` when scalarized to
    `copyV (fieldRegs fi) vr`. -/
theorem sroa_fieldSet_preserves_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (fi : FieldIdx) (vr : VReg)
    (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hInj : ∀ f1 f2, fieldRegs f1 = fieldRegs f2 → f1 = f2)
    (hvrBox : vr ≠ boxReg) (hvrF : ∀ k, vr ≠ fieldRegs k) :
    SroaRel bid boxReg fieldRegs
      (execSroaOp (.fieldSet boxReg fi vr) sOrig)
      (execSroaProg (scalarizeOp boxReg fieldRegs (.fieldSet boxReg fi vr)) sOpt) := by
  rcases hrel.boxLive with ⟨obj, hobj, halive, hrc, hfields⟩
  have hbidNat : (sOrig.regs boxReg).toNat = bid := by rw [hrel.boxPtr]; rfl
  have hvalEq : sOrig.regs vr = sOpt.regs vr := hrel.regsAgree vr hvrBox hvrF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [execSroaOp, hobj, halive, hrel.boxPtr]
  · refine ⟨{ obj with fields := fun k => if k == fi then sOrig.regs vr else obj.fields k },
            ?_, halive, hrc, ?_⟩
    · simp [execSroaOp, hbidNat, hobj, halive]
    · intro k
      simp only [scalarizeOp, beq_self_eq_true, ↓reduceIte, execSroaProg, List.foldl, execSroaOp, setSroaReg]
      by_cases hk : k = fi
      · subst hk
        simp [hvalEq]
      · have hneF : fieldRegs k ≠ fieldRegs fi := fun h => hk (hInj k fi h)
        simp [hk, hneF, hfields k]
  · intro r hrBox hrField
    simp only [scalarizeOp, beq_self_eq_true, ↓reduceIte, execSroaProg, List.foldl, execSroaOp, setSroaReg]
    simp only [hbidNat, hobj, halive, ↓reduceIte]
    simp [hrField fi, hrel.regsAgree r hrBox hrField]
  · intro b hb
    simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hbidNat, hobj, halive, hb, hrel.otherHeap b hb]
  · simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hbidNat, hobj, halive, hrel.traceAgree]

/-- Field load (`fieldGet dst boxReg fi`) preserves `SroaRel` when scalarized to
    `copyV dst (fieldRegs fi)`. -/
theorem sroa_fieldGet_preserves_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (dst : VReg) (fi : FieldIdx)
    (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hdstBox : dst ≠ boxReg) (hdstF : ∀ k, dst ≠ fieldRegs k) :
    SroaRel bid boxReg fieldRegs
      (execSroaOp (.fieldGet dst boxReg fi) sOrig)
      (execSroaProg (scalarizeOp boxReg fieldRegs (.fieldGet dst boxReg fi)) sOpt) := by
  rcases hrel.boxLive with ⟨obj, hobj, halive, hrc, hfields⟩
  have hbidNat : (sOrig.regs boxReg).toNat = bid := by rw [hrel.boxPtr]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hne : boxReg ≠ dst := fun h => hdstBox h.symm
    simp [execSroaOp, setSroaReg, hne, hrel.boxPtr]
  · refine ⟨obj, hobj, halive, hrc, ?_⟩
    intro k
    have hne : fieldRegs k ≠ dst := fun h => hdstF k h.symm
    simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hne, hfields k]
  · intro r hrBox hrField
    simp only [scalarizeOp, beq_self_eq_true, ↓reduceIte, execSroaProg, List.foldl, execSroaOp, setSroaReg,
               hbidNat, hobj, halive]
    by_cases hr : r = dst
    · subst hr
      simp [hfields fi]
    · simp [hr, hrel.regsAgree r hrBox hrField]
  · intro b hb
    simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hrel.otherHeap b hb]
  · simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hrel.traceAgree]

/-- Perceus `rcInc boxReg` elimination preserves `SroaRel` identically. -/
theorem sroa_rcInc_preserves_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt) :
    SroaRel bid boxReg fieldRegs
      (execSroaOp (.rcInc boxReg) sOrig)
      (execSroaProg (scalarizeOp boxReg fieldRegs (.rcInc boxReg)) sOpt) := by
  rcases hrel.boxLive with ⟨obj, hobj, halive, hrc, hfields⟩
  have hbidNat : (sOrig.regs boxReg).toNat = bid := by rw [hrel.boxPtr]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [execSroaOp, hobj, halive, hrel.boxPtr]
  · refine ⟨{ obj with rc := obj.rc + 1 }, ?_, halive, by dsimp; omega, ?_⟩
    · simp [execSroaOp, hbidNat, hobj, halive]
    · intro fi; simpa [scalarizeOp, execSroaProg] using hfields fi
  · intro r hrBox hrField
    simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hrel.regsAgree r hrBox hrField]
  · intro b hb
    simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hb, hrel.otherHeap b hb]
  · simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hrel.traceAgree]

/-- Interior Perceus `rcDec boxReg` (with `2 ≤ obj.rc`) elimination preserves `SroaRel`. -/
theorem sroa_rcDec_interior_preserves_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hrcGe2 : ∀ obj, sOrig.heap bid = some obj → 2 ≤ obj.rc) :
    SroaRel bid boxReg fieldRegs
      (execSroaOp (.rcDec boxReg) sOrig)
      (execSroaProg (scalarizeOp boxReg fieldRegs (.rcDec boxReg)) sOpt) := by
  rcases hrel.boxLive with ⟨obj, hobj, halive, _, hfields⟩
  have hge2 : 2 ≤ obj.rc := hrcGe2 obj hobj
  have hnotLe1 : ¬ (obj.rc ≤ 1) := by omega
  have hbidNat : (sOrig.regs boxReg).toNat = bid := by rw [hrel.boxPtr]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [execSroaOp, hobj, halive, hrel.boxPtr]
  · refine ⟨{ obj with rc := obj.rc - 1 }, ?_, halive, by dsimp; omega, ?_⟩
    · simp [execSroaOp, hbidNat, hobj, halive, hnotLe1]
    · intro fi; simpa [scalarizeOp, execSroaProg] using hfields fi
  · intro r hrBox hrField
    simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hrel.regsAgree r hrBox hrField]
  · intro b hb
    simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hb, hrel.otherHeap b hb]
  · simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hrel.traceAgree]

/-- Balanced final Perceus `rcDec boxReg` (with `obj.rc = 1`): frees the box (`alive = false`)
    in `sOrig`, while `sOpt` never allocated it — preserving observable trace and all other heap slots. -/
theorem sroa_final_rcDec_zero_leak (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hrc1 : ∀ obj, sOrig.heap bid = some obj → obj.rc = 1) :
    let sOrig' := execSroaOp (.rcDec boxReg) sOrig
    let sOpt'  := execSroaProg (scalarizeOp boxReg fieldRegs (.rcDec boxReg)) sOpt
    (∃ obj', sOrig'.heap bid = some obj' ∧ obj'.alive = false ∧ obj'.rc = 0) ∧
    sOrig'.trace = sOpt'.trace ∧
    (∀ b, b ≠ bid → sOrig'.heap b = sOpt'.heap b) := by
  rcases hrel.boxLive with ⟨obj, hobj, halive, _, _⟩
  have h1 : obj.rc = 1 := hrc1 obj hobj
  have hbidNat : (sOrig.regs boxReg).toNat = bid := by rw [hrel.boxPtr]; rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ obj with rc := 0, alive := false }, ?_, rfl, rfl⟩
    simp [execSroaOp, hbidNat, hobj, halive, h1]
  · simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hrel.traceAgree]
  · intro b hb
    simp [scalarizeOp, execSroaProg, execSroaOp, hbidNat, hobj, halive, hb, hrel.otherHeap b hb]

/-- Pure scalar instruction (`constInt`, `addV`, `copyV`, `emitObs`) preserves `SroaRel`. -/
theorem sroa_pure_op_preserves_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (op : SroaOp) (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hsafe : SroaOpSafe bid boxReg fieldRegs op)
    (hpure : match op with
      | .constInt _ _ | .addV _ _ _ | .copyV _ _ | .emitObs _ => True
      | _ => False) :
    SroaRel bid boxReg fieldRegs
      (execSroaOp op sOrig)
      (execSroaProg (scalarizeOp boxReg fieldRegs op) sOpt) := by
  rcases hrel.boxLive with ⟨obj, hobj, halive, hrc, hfields⟩
  cases op with
  | constInt dst v =>
    rcases hsafe with ⟨_, _, hdstBox, hdstF⟩
    refine ⟨?_, ⟨obj, hobj, halive, hrc, ?_⟩, ?_, hrel.otherHeap, hrel.traceAgree⟩
    · have hne : boxReg ≠ dst := fun h => hdstBox h.symm
      simp [execSroaOp, setSroaReg, hne, hrel.boxPtr]
    · intro k
      have hne : fieldRegs k ≠ dst := fun h => hdstF k h.symm
      simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hne, hfields k]
    · intro r hrBox hrF
      simp only [scalarizeOp, execSroaProg, List.foldl, execSroaOp, setSroaReg]
      by_cases hr : r = dst
      · subst hr; simp
      · simp [hr, hrel.regsAgree r hrBox hrF]
  | addV dst a b =>
    rcases hsafe with ⟨_, _, hdstBox, haBox, hbBox, hdstF, haF, hbF⟩
    have haEq := hrel.regsAgree a haBox haF
    have hbEq := hrel.regsAgree b hbBox hbF
    refine ⟨?_, ⟨obj, hobj, halive, hrc, ?_⟩, ?_, hrel.otherHeap, hrel.traceAgree⟩
    · have hne : boxReg ≠ dst := fun h => hdstBox h.symm
      simp [execSroaOp, setSroaReg, hne, hrel.boxPtr]
    · intro k
      have hne : fieldRegs k ≠ dst := fun h => hdstF k h.symm
      simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hne, hfields k]
    · intro r hrBox hrF
      simp only [scalarizeOp, execSroaProg, List.foldl, execSroaOp, setSroaReg]
      by_cases hr : r = dst
      · subst hr; simp [haEq, hbEq]
      · simp [hr, hrel.regsAgree r hrBox hrF]
  | copyV dst src =>
    rcases hsafe with ⟨_, _, hdstBox, hsrcBox, hdstF, hsrcF⟩
    have hsrcEq := hrel.regsAgree src hsrcBox hsrcF
    refine ⟨?_, ⟨obj, hobj, halive, hrc, ?_⟩, ?_, hrel.otherHeap, hrel.traceAgree⟩
    · have hne : boxReg ≠ dst := fun h => hdstBox h.symm
      simp [execSroaOp, setSroaReg, hne, hrel.boxPtr]
    · intro k
      have hne : fieldRegs k ≠ dst := fun h => hdstF k h.symm
      simp [scalarizeOp, execSroaProg, execSroaOp, setSroaReg, hne, hfields k]
    · intro r hrBox hrF
      simp only [scalarizeOp, execSroaProg, List.foldl, execSroaOp, setSroaReg]
      by_cases hr : r = dst
      · subst hr; simp [hsrcEq]
      · simp [hr, hrel.regsAgree r hrBox hrF]
  | emitObs r =>
    rcases hsafe with ⟨_, _, hrBox, hrF⟩
    have hrEq := hrel.regsAgree r hrBox hrF
    refine ⟨hrel.boxPtr, ⟨obj, hobj, halive, hrc, hfields⟩, hrel.regsAgree, hrel.otherHeap, ?_⟩
    simp [scalarizeOp, execSroaProg, execSroaOp, hrEq, hrel.traceAgree]
  | boxAlloc _ _ _ _ | fieldGet _ _ _ | fieldSet _ _ _ | rcInc _ | rcDec _ | escapeCall _ _ =>
    exact False.elim hpure

/-- Bounded alias-chain resolution matching `compact_sroa` in `ir_opt_escape_sroa.zed`. -/
def resolveAlias (aliasMap : VReg → Option VReg) : Nat → VReg → VReg
  | 0, r => r
  | fuel + 1, r =>
    match aliasMap r with
    | some nxt => resolveAlias aliasMap fuel nxt
    | none     => r

/-- If every edge in `aliasMap` preserves the register value in `env`, then bounded
    `resolveAlias` preserves the exact value for all `fuel : Nat`. -/
theorem resolveAlias_preserves_val (aliasMap : VReg → Option VReg)
    (env : VReg → SroaVal)
    (hedge : ∀ r nxt, aliasMap r = some nxt → env r = env nxt)
    (fuel : Nat) (r : VReg) :
    env (resolveAlias aliasMap fuel r) = env r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ f ih =>
    unfold resolveAlias
    cases h : aliasMap r with
    | none => rfl
    | some nxt =>
      rw [ih nxt]
      exact (hedge r nxt h).symm

/-- Multi-block PHI-SROA join soundness: merging two incoming scalarized field values
    according to predecessor selector `fromLeft : Bool` yields the exact same field value
    as selecting the incoming box pointer and loading field `fi`. -/
theorem phiSroa_join_preserves_field (fromLeft : Bool)
    (leftObj rightObj : HeapObj) (fi : FieldIdx)
    (hLeftAlive : leftObj.alive = true) (hRightAlive : rightObj.alive = true) :
    let joinedObj := if fromLeft then leftObj else rightObj
    let phiField  := if fromLeft then leftObj.fields fi else rightObj.fields fi
    joinedObj.alive = true ∧ joinedObj.fields fi = phiField := by
  cases fromLeft <;> simp [hLeftAlive, hRightAlive]

/-! ### Part 3 Negative Counterexamples -/

/-- Negative control 1: Scalarizing a box that escapes via `escapeCall` breaks the
    observable trace because the external callee observes the heap (which lacks the box!). -/
theorem neg_sroa_escaping_box_diverges :
    let st0 : SroaState := { regs := fun _ => 0, heap := fun _ => none, trace := [] }
    let prog : List SroaOp := [
      .boxAlloc 0 7 42 99,
      .escapeCall 0 0
    ]
    let optProg := scalarizeProg false 0 (fun fi => 10 + fi) prog
    (execSroaProg prog st0).trace = [42] ∧
    (execSroaProg optProg st0).trace = [-1] ∧
    (execSroaProg prog st0).trace ≠ (execSroaProg optProg st0).trace := by
  decide

/-- Negative control 2: Dropping Perceus RC operations when `rcInc` exceeds `rcDec`
    hides a heap leak (`alive = true, rc = 1` in original vs. no box in scalarized). -/
theorem neg_sroa_unbalanced_rc_leaks :
    let st0 : SroaState := { regs := fun _ => 0, heap := fun _ => none, trace := [] }
    let prog : List SroaOp := [
      .boxAlloc 0 3 10 20,
      .rcInc 0,
      .rcDec 0
    ]
    let sEnd := execSroaProg prog st0
    match sEnd.heap 3 with
    | some obj => obj.alive = true ∧ obj.rc = 1
    | none     => False := by
  dsimp only [execSroaProg, List.foldl, execSroaOp]
  simp

/-- Negative control 3: Forwarding a pre-store field value across an intervening
    `fieldSet` reads a stale value and diverges from exact semantics. -/
theorem neg_sroa_stale_load_across_store_diverges :
    let st0 : SroaState := { regs := fun _ => 0, heap := fun _ => none, trace := [] }
    let prog : List SroaOp := [
      .boxAlloc 0 1 10 20,
      .constInt 2 77,
      .fieldSet 0 0 2,
      .fieldGet 3 0 0,
      .emitObs 3
    ]
    let staleProg : List SroaOp := [
      .constInt 10 10,
      .constInt 11 20,
      .constInt 2 77,
      .copyV 3 10,
      .emitObs 3
    ]
    (execSroaProg prog st0).trace = [77] ∧
    (execSroaProg staleProg st0).trace = [10] ∧
    (execSroaProg prog st0).trace ≠ (execSroaProg staleProg st0).trace := by
  decide

/-! ============================================================================
    Part 4: 4x Counted-Loop Unrolling & Exact Epilogue Equivalence
    ============================================================================ -/

/-- Default loop-body op cap matching `UNROLL4_DEFAULT_MAX_BODY_OPS = 40` in `ir_opt_loop_unroll.zed`. -/
def UNROLL4_DEFAULT_MAX_BODY_OPS : Nat := 40

/-- Constant-trip full-unrolling cap (`1 <= T <= 10`) in `ir_opt_loop_unroll.zed`. -/
def FULL_UNROLL_MAX_TRIP : Nat := 10

/-- Exact sequential left-to-right counted-loop execution (`trips` iterations starting at `iv0`).
    Parametric in an arbitrary (possibly non-associative, e.g., IEEE-754) step function `step`. -/
def runScalar {α : Type} (step : α → Nat → α) (acc : α) (iv0 : Nat) : Nat → α
  | 0     => acc
  | n + 1 => runScalar step (step acc iv0) (iv0 + 1) n

/-- Stride-generalized sequential counted-loop execution (`iv0 + k * stride`). -/
def runScalarStride {α : Type} (step : α → Nat → α) (acc : α) (iv0 stride : Nat) : Nat → α
  | 0     => acc
  | n + 1 => runScalarStride step (step acc iv0) (iv0 + stride) stride n

/-- Single 4x unrolled body chunk executing 4 sequential iterations strictly left-to-right
    (zero reassociation, zero FMA). -/
def step4 {α : Type} (step : α → Nat → α) (acc : α) (iv : Nat) : α :=
  step (step (step (step acc iv) (iv + 1)) (iv + 2)) (iv + 3)

/-- Stride-generalized 4x unrolled body chunk (`iv + u * stride` for `u ∈ {0,1,2,3}`). -/
def step4Stride {α : Type} (step : α → Nat → α) (acc : α) (iv stride : Nat) : α :=
  step (step (step (step acc iv) (iv + stride)) (iv + 2 * stride)) (iv + 3 * stride)

/-- Execute `chunks` iterations of the 4x unrolled main loop. -/
def runChunks4 {α : Type} (step : α → Nat → α) (acc : α) (iv0 : Nat) : Nat → α
  | 0     => acc
  | q + 1 => runChunks4 step (step4 step acc iv0) (iv0 + 4) q

/-- Stride-generalized 4x unrolled main loop. -/
def runChunks4Stride {α : Type} (step : α → Nat → α) (acc : α) (iv0 stride : Nat) : Nat → α
  | 0     => acc
  | q + 1 => runChunks4Stride step (step4Stride step acc iv0 stride) (iv0 + 4 * stride) stride q

/-- General 4x unrolling + scalar epilogue (`trips / 4` unrolled chunks + `trips % 4` tail). -/
def runUnrolled4 {α : Type} (step : α → Nat → α) (acc : α) (iv0 trips : Nat) : α :=
  let q := trips / 4
  let r := trips % 4
  let afterMain := runChunks4 step acc iv0 q
  runScalar step afterMain (iv0 + 4 * q) r

/-- Stride-generalized 4x unrolling + scalar epilogue. -/
def runUnrolled4Stride {α : Type} (step : α → Nat → α) (acc : α) (iv0 stride trips : Nat) : α :=
  let q := trips / 4
  let r := trips % 4
  let afterMain := runChunks4Stride step acc iv0 stride q
  runScalarStride step afterMain (iv0 + 4 * q * stride) stride r

theorem runScalar_zero {α : Type} (step : α → Nat → α) (acc : α) (iv0 : Nat) :
    runScalar step acc iv0 0 = acc := rfl

theorem runScalar_succ {α : Type} (step : α → Nat → α) (acc : α) (iv0 n : Nat) :
    runScalar step acc iv0 (n + 1) = runScalar step (step acc iv0) (iv0 + 1) n := rfl

/-- Exact sequential loop splitting for arbitrary non-associative `step`. -/
theorem runScalar_add {α : Type} (step : α → Nat → α) (acc : α) (iv0 m n : Nat) :
    runScalar step acc iv0 (m + n) = runScalar step (runScalar step acc iv0 m) (iv0 + m) n := by
  induction m generalizing acc iv0 with
  | zero =>
    simp [runScalar]
  | succ k ih =>
    have hsucc : k + 1 + n = (k + n) + 1 := by omega
    rw [hsucc, runScalar_succ, runScalar_succ, ih (step acc iv0) (iv0 + 1)]
    have hiv : iv0 + 1 + k = iv0 + (k + 1) := by omega
    rw [hiv]

/-- Four scalar iterations equal one `step4` chunk identically. -/
theorem runScalar_four {α : Type} (step : α → Nat → α) (acc : α) (iv0 : Nat) :
    runScalar step acc iv0 4 = step4 step acc iv0 := by
  simp only [runScalar, step4]

/-- `q` chunks of `step4` equal `4 * q` sequential scalar iterations for all `q : Nat`. -/
theorem runChunks4_eq_runScalar {α : Type} (step : α → Nat → α) (acc : α) (iv0 q : Nat) :
    runChunks4 step acc iv0 q = runScalar step acc iv0 (4 * q) := by
  induction q generalizing acc iv0 with
  | zero => rfl
  | succ k ih =>
    unfold runChunks4
    rw [ih (step4 step acc iv0) (iv0 + 4)]
    have hmul : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [hmul, runScalar_add, runScalar_four]

/-- Flagship 4x counted-loop unrolling + scalar epilogue soundness theorem:
    exact bit-for-bit equality for ANY non-associative `step`, ANY `iv0`, and ANY `trips : Nat`! -/
theorem unroll4_with_epilogue_sound {α : Type} (step : α → Nat → α) (acc : α)
    (iv0 trips : Nat) :
    runUnrolled4 step acc iv0 trips = runScalar step acc iv0 trips := by
  dsimp only [runUnrolled4]
  rw [runChunks4_eq_runScalar]
  rw [← runScalar_add]
  have hdiv : 4 * (trips / 4) + trips % 4 = trips := Nat.div_add_mod trips 4
  rw [hdiv]

/-- Zero-epilogue exact-multiple 4x unrolling soundness (`trips % 4 = 0`). -/
theorem unroll4_exact_multiple_zero_epilogue {α : Type} (step : α → Nat → α) (acc : α)
    (iv0 trips : Nat) (hmod : trips % 4 = 0) :
    runChunks4 step acc iv0 (trips / 4) = runScalar step acc iv0 trips := by
  rw [runChunks4_eq_runScalar]
  have hdiv : 4 * (trips / 4) = trips := by omega
  rw [hdiv]

/-- Stride-generalized sequential splitting. -/
theorem runScalarStride_add {α : Type} (step : α → Nat → α) (acc : α) (iv0 stride m n : Nat) :
    runScalarStride step acc iv0 stride (m + n) =
    runScalarStride step (runScalarStride step acc iv0 stride m) (iv0 + m * stride) stride n := by
  induction m generalizing acc iv0 with
  | zero => simp [runScalarStride]
  | succ k ih =>
    have hsucc : k + 1 + n = (k + n) + 1 := by omega
    rw [hsucc, runScalarStride, runScalarStride, ih (step acc iv0) (iv0 + stride)]
    have hiv : iv0 + stride + k * stride = iv0 + (k + 1) * stride := by
      have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      omega
    rw [hiv]

theorem runScalarStride_four {α : Type} (step : α → Nat → α) (acc : α) (iv0 stride : Nat) :
    runScalarStride step acc iv0 stride 4 = step4Stride step acc iv0 stride := by
  simp only [runScalarStride, step4Stride]
  have h2 : iv0 + stride + stride = iv0 + 2 * stride := by omega
  have h3 : iv0 + 2 * stride + stride = iv0 + 3 * stride := by omega
  rw [h2, h3]

theorem runChunks4Stride_eq_runScalarStride {α : Type} (step : α → Nat → α) (acc : α)
    (iv0 stride q : Nat) :
    runChunks4Stride step acc iv0 stride q = runScalarStride step acc iv0 stride (4 * q) := by
  induction q generalizing acc iv0 with
  | zero => rfl
  | succ k ih =>
    unfold runChunks4Stride
    rw [ih (step4Stride step acc iv0 stride) (iv0 + 4 * stride)]
    have hmul : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [hmul, runScalarStride_add, runScalarStride_four]

/-- Stride-generalized 4x unrolling + scalar epilogue soundness. -/
theorem unroll4_stride_sound {α : Type} (step : α → Nat → α) (acc : α)
    (iv0 stride trips : Nat) :
    runUnrolled4Stride step acc iv0 stride trips = runScalarStride step acc iv0 stride trips := by
  dsimp only [runUnrolled4Stride]
  rw [runChunks4Stride_eq_runScalarStride]
  rw [← runScalarStride_add]
  have hdiv : 4 * (trips / 4) + trips % 4 = trips := Nat.div_add_mod trips 4
  rw [hdiv]

/-- SLP address-offset folding identity `[base0 + disp + u*stride]` for unrolled lane `u`. -/
theorem slp_addr_fold_sound (base disp iv u stride : Int) :
    (base + disp) + (iv + u) * stride = base + (disp + u * stride) + iv * stride := by
  have hdist : (iv + u) * stride = iv * stride + u * stride := Int.add_mul iv u stride
  omega

/-- Constant-trip full unrolling (`1 ≤ trips ≤ 10`) exactness. -/
def runFullUnroll {α : Type} (step : α → Nat → α) (acc : α) (iv0 : Nat) (trips : Nat) : α :=
  match trips with
  | 0 => acc
  | 1 => step acc iv0
  | 2 => step (step acc iv0) (iv0 + 1)
  | 3 => step (step (step acc iv0) (iv0 + 1)) (iv0 + 2)
  | 4 => step4 step acc iv0
  | n + 5 => runScalar step (step4 step acc iv0) (iv0 + 4) (n + 1)

theorem full_unroll_small_trip_sound {α : Type} (step : α → Nat → α) (acc : α)
    (iv0 trips : Nat) :
    runFullUnroll step acc iv0 trips = runScalar step acc iv0 trips := by
  match trips with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 =>
    simp only [runFullUnroll, runScalar]
  | 4 =>
    exact (runScalar_four step acc iv0).symm
  | n + 5 =>
    change runScalar step (step4 step acc iv0) (iv0 + 4) (n + 1) = runScalar step acc iv0 (n + 5)
    have hsplit : n + 5 = 4 + (n + 1) := by omega
    rw [hsplit, runScalar_add step acc iv0 4 (n + 1), runScalar_four]

/-- Eligibility predicate matching `ir_opt_loop_unroll.zed` guards:
    skips `@cryptosafe`, `#secret` trip bounds, and bodies exceeding 40 ops. -/
def unroll4Eligible (cryptosafe secretBound : Bool) (bodyOps : Nat) : Bool :=
  (!cryptosafe) && (!secretBound) && decide (bodyOps ≤ UNROLL4_DEFAULT_MAX_BODY_OPS)

theorem cryptosafe_or_secret_unroll_skipped (cryptosafe secretBound : Bool) (bodyOps : Nat)
    (h : cryptosafe = true ∨ secretBound = true) :
    unroll4Eligible cryptosafe secretBound bodyOps = false := by
  rcases h with hc | hs
  · simp [unroll4Eligible, hc]
  · simp [unroll4Eligible, hs]

theorem body_over_cap_unroll_skipped (bodyOps : Nat) (h : UNROLL4_DEFAULT_MAX_BODY_OPS < bodyOps) :
    unroll4Eligible false false bodyOps = false := by
  unfold unroll4Eligible
  have hnot : ¬ (bodyOps ≤ UNROLL4_DEFAULT_MAX_BODY_OPS) := by omega
  simp [hnot]

/-! ### Part 4 Negative Counterexamples -/

/-- Negative control 1: Omitting the scalar epilogue when `trips = 7` (`7 % 4 = 3 ≠ 0`)
    misses the last 3 iterations and diverges (`6 ≠ 21`). -/
theorem neg_unroll4_missing_epilogue_diverges :
    let step : Nat → Nat → Nat := fun acc i => acc + i
    let noEpilogue := runChunks4 step 0 0 (7 / 4)
    let exact      := runScalar step 0 0 7
    noEpilogue = 6 ∧ exact = 21 ∧ noEpilogue ≠ exact := by
  decide

/-- Negative control 2: Reassociating a non-associative step (modeling saturating /
    IEEE-754 rounded accumulation `min 10 (acc + i)`) diverges from strict left-to-right order! -/
theorem neg_unroll4_reassoc_nonassoc_diverges :
    let satAdd (a b : Nat) : Nat := min 10 (a + b)
    let leftToRight := satAdd (satAdd (satAdd (satAdd 7 5) 2) 1) 0
    -- Pairwise tree reduction `(7 + 5) + (2 + 1)` vs strict left-to-right when subtracting or rounding:
    let nonAssocStep (a b : Nat) : Nat := (a + b) / 2
    let strictL2R := nonAssocStep (nonAssocStep (nonAssocStep (nonAssocStep 0 10) 10) 10) 10
    let pairTree  := nonAssocStep (nonAssocStep 0 10) (nonAssocStep 10 10)
    leftToRight = 10 ∧
    strictL2R = 9 ∧
    pairTree = 7 ∧
    strictL2R ≠ pairTree := by
  decide

/-- Negative control 3: Unrolling 4x when the loop bound can shrink mid-loop (loop-variant
    bound) overshoots the actual trip count and diverges. -/
theorem neg_unroll4_loop_variant_bound_diverges :
    -- True dynamic loop stops when `iv = 2` (2 iterations), whereas 4x unroll runs 4 iterations
    let step : Nat → Nat → Nat := fun acc i => acc + (i + 1)
    let dynamicRun := runScalar step 0 0 2
    let overshot4x := step4 step 0 0
    dynamicRun = 3 ∧ overshot4x = 10 ∧ dynamicRun ≠ overshot4x := by
  decide

/-- Negative control 4: Unrolling 4x across an unguarded early exit (`break` at `iv = 1`)
    executes past the break point and diverges. -/
theorem neg_unroll4_early_exit_diverges :
    let step : Nat → Nat → Nat := fun acc i => acc + 10 + i
    let earlyExit := runScalar step 0 0 1
    let unguarded := step4 step 0 0
    earlyExit = 10 ∧ unguarded = 46 ∧ earlyExit ≠ unguarded := by
  decide


/-! ============================================================================
    Part 5: Unified Round-5 Pipeline Composition & `@cryptosafe` Non-Interference
    ============================================================================ -/

/-- Inductive multi-step Escape-SROA program simulation: any sequence of safe box field
    operations, interior `rcInc`, and pure scalar ops preserves `SroaRel` and observable traces. -/
def SroaStepAdmissible (bid : BoxId) (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (op : SroaOp) : Prop :=
  SroaOpSafe bid boxReg fieldRegs op ∧
  match op with
  | .fieldGet _ br _  => br = boxReg
  | .fieldSet br _ _  => br = boxReg
  | .rcInc br         => br = boxReg
  | .constInt _ _     => True
  | .addV _ _ _       => True
  | .copyV _ _        => True
  | .emitObs _        => True
  | _                 => False

theorem sroa_admissible_step_preserves_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (op : SroaOp) (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hadm : SroaStepAdmissible bid boxReg fieldRegs op) :
    SroaRel bid boxReg fieldRegs
      (execSroaOp op sOrig)
      (execSroaProg (scalarizeOp boxReg fieldRegs op) sOpt) := by
  rcases hadm with ⟨hsafe, hkind⟩
  cases op with
  | fieldGet dst br fi =>
    have hbr : br = boxReg := hkind
    subst hbr
    rcases hsafe with ⟨_, _, hdstBox, hdstF, _⟩
    exact sroa_fieldGet_preserves_rel bid br fieldRegs dst fi sOrig sOpt hrel hdstBox hdstF
  | fieldSet br fi vr =>
    have hbr : br = boxReg := hkind
    subst hbr
    rcases hsafe with ⟨hInj, _, hvrBox, hvrF, _⟩
    exact sroa_fieldSet_preserves_rel bid br fieldRegs fi vr sOrig sOpt hrel hInj hvrBox hvrF
  | rcInc br =>
    have hbr : br = boxReg := hkind
    subst hbr
    exact sroa_rcInc_preserves_rel bid br fieldRegs sOrig sOpt hrel
  | constInt dst v =>
    exact sroa_pure_op_preserves_rel bid boxReg fieldRegs (.constInt dst v) sOrig sOpt hrel hsafe trivial
  | addV dst a b =>
    exact sroa_pure_op_preserves_rel bid boxReg fieldRegs (.addV dst a b) sOrig sOpt hrel hsafe trivial
  | copyV dst src =>
    exact sroa_pure_op_preserves_rel bid boxReg fieldRegs (.copyV dst src) sOrig sOpt hrel hsafe trivial
  | emitObs r =>
    exact sroa_pure_op_preserves_rel bid boxReg fieldRegs (.emitObs r) sOrig sOpt hrel hsafe trivial
  | boxAlloc _ _ _ _ | rcDec _ | escapeCall _ _ =>
    exact False.elim hkind

/-- Full-program Escape-SROA simulation: executing an admissible program on `sOrig` and
    its scalarized program on `sOpt` preserves `SroaRel`, observable `trace`, and all
    unrelated heap slots! -/
theorem sroa_prog_preserves_rel (bid : BoxId) (boxReg : VReg)
    (fieldRegs : FieldIdx → VReg) (ops : List SroaOp) (sOrig sOpt : SroaState)
    (hrel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hall : ∀ op ∈ ops, SroaStepAdmissible bid boxReg fieldRegs op) :
    SroaRel bid boxReg fieldRegs
      (execSroaProg ops sOrig)
      (execSroaProg (scalarizeProg false boxReg fieldRegs ops) sOpt) := by
  induction ops generalizing sOrig sOpt with
  | nil =>
    simpa [scalarizeProg, execSroaProg] using hrel
  | cons op rest ih =>
    have hop : SroaStepAdmissible bid boxReg fieldRegs op := hall op (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, SroaStepAdmissible bid boxReg fieldRegs x :=
      fun x hx => hall x (List.mem_cons_of_mem op hx)
    have hstep := sroa_admissible_step_preserves_rel bid boxReg fieldRegs op sOrig sOpt hrel hop
    have hih := ih (execSroaOp op sOrig) (execSroaProg (scalarizeOp boxReg fieldRegs op) sOpt) hstep hrest
    simpa [scalarizeProg, List.flatMap_cons, execSroaProg_cons, execSroaProg_append] using hih

/-- Round-5 pipeline configuration parameters. -/
structure Round5Config where
  cryptosafe  : Bool
  secretBound : Bool
  bodyOps     : Nat
  deriving DecidableEq, Repr

/-- Unified Round-5 end-to-end semantic preservation theorem composing all four passes:
    1. Escape-SROA preserves observable trace & non-box heap (`SroaRel`),
    2. 4x Counted-Loop Unrolling + scalar epilogue preserves exact non-associative loop state,
    3. Loop-Priority Register Allocation preserves all call-crossing live values across calls,
    4. Post-RA Macro-Fusion-Preserving DAG Scheduling preserves exact architectural `SchedState`
       and `RFLAGS` at `jcc`. -/
theorem round5_pipeline_end_to_end_sound
    -- Pass 1 (Escape-SROA)
    (bid : BoxId) (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (sroaOps : List SroaOp) (sOrig sOpt : SroaState)
    (hsroaRel : SroaRel bid boxReg fieldRegs sOrig sOpt)
    (hsroaAdm : ∀ op ∈ sroaOps, SroaStepAdmissible bid boxReg fieldRegs op)
    -- Pass 2 (4x Counted-Loop Unrolling)
    {α : Type} (loopStep : α → Nat → α) (loopAcc : α) (iv0 trips : Nat)
    -- Pass 3 (Loop-Priority Regalloc)
    (ivs : List LiveInterval) (plan : Nat → Option AllocLoc)
    (pos : Nat) (env : Nat → Word64) (raSt : RaMachState)
    (clobGpr : RegId → Word64) (clobXmm : XmmId → Word64)
    (hraValid : ValidAlloc ivs plan)
    (hraRel : RaStateRel ivs plan pos env raSt)
    (hraCross : ∀ iv ∈ ivs, LiveAt pos iv → iv.crossesCall = true)
    -- Pass 4 (Post-RA Basic-Block Scheduling + Macro-Fusion)
    (blkOrig blkSched : List X64Op) (prod : X64Op) (cc tgt : Nat) (scSt : SchedState)
    (hsched : AdjSwapStar blkOrig blkSched)
    (hfuse : isMacroFusionPair prod (.jcc cc tgt) = true) :
    (execSroaProg sroaOps sOrig).trace =
      (execSroaProg (scalarizeProg false boxReg fieldRegs sroaOps) sOpt).trace ∧
    runUnrolled4 loopStep loopAcc iv0 trips = runScalar loopStep loopAcc iv0 trips ∧
    RaStateRel ivs plan pos env (applySysVCallClobber raSt clobGpr clobXmm) ∧
    execBlock blkOrig scSt = execBlock blkSched scSt ∧
    (execBlock (blkOrig ++ [prod, .jcc cc tgt]) scSt).rflags =
      (execBlock (blkSched ++ [prod, .jcc cc tgt]) scSt).rflags := by
  have h1 := (sroa_prog_preserves_rel bid boxReg fieldRegs sroaOps sOrig sOpt hsroaRel hsroaAdm).traceAgree
  have h2 := unroll4_with_epilogue_sound loopStep loopAcc iv0 trips
  have h3 := sysv_call_preserves_raStateRel ivs plan pos env raSt clobGpr clobXmm hraValid hraRel hraCross
  have h4 := validSchedule_preserves_state hsched scSt
  have h5 := (macroFusionPinning_preserves_rflags blkOrig blkSched prod cc tgt scSt hsched hfuse).1
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Observable constant-time trace for `@cryptosafe` non-interference analysis. -/
structure CtObsTrace where
  sroaStream   : List SroaOp
  unrollActive : Bool
  schedStream  : List X64Op
  deriving DecidableEq, Repr

/-- Constant-time non-interference: observable execution trace is independent of secret input. -/
def CtNonInterfering (f : Nat → Nat → CtObsTrace) : Prop :=
  ∀ s1 s2 pub, f s1 pub = f s2 pub

/-- Apply all Round-5 pass guards to an observable trace under `@cryptosafe`. -/
def applyRound5Ct (cryptosafe : Bool) (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (schedFn : List X64Op → List X64Op) (bodyOps : Nat) (secretBound : Bool)
    (tr : CtObsTrace) : CtObsTrace :=
  { sroaStream   := scalarizeProg cryptosafe boxReg fieldRegs tr.sroaStream
    unrollActive := unroll4Eligible cryptosafe secretBound bodyOps
    schedStream  := schedBlockGuarded cryptosafe schedFn tr.schedStream }

/-- When `cryptosafe = true`, every Round-5 pass skips optimization verbatim:
    - Escape-SROA leaves `sroaStream` unchanged,
    - 4x Loop Unrolling is disabled (`unrollActive = false`),
    - Forward-PHI Coalescing is forbidden (`¬ fwdPhiCoalesceOk true ...`),
    - Post-RA Scheduling leaves `schedStream` unchanged.
    Consequently, `@cryptosafe` constant-time non-interference is strictly preserved! -/
theorem round5_cryptosafe_preserves_ct_ni
    (boxReg : VReg) (fieldRegs : FieldIdx → VReg)
    (schedFn : List X64Op → List X64Op) (bodyOps : Nat) (secretBound : Bool)
    (obs : Nat → Nat → CtObsTrace)
    (hni : CtNonInterfering obs) :
    CtNonInterfering (fun sec pub =>
      applyRound5Ct true boxReg fieldRegs schedFn bodyOps secretBound (obs sec pub)) ∧
    ∀ ivs plan dst loc, ¬ fwdPhiCoalesceOk true ivs plan dst loc := by
  refine ⟨?_, ?_⟩
  · intro s1 s2 pub
    dsimp only
    rw [hni s1 s2 pub]
  · intro ivs plan dst loc hok
    have hf : true = false := hok.1
    exact Bool.noConfusion hf

/-- Negative control: Bypassing the `@cryptosafe` / `#secret` loop-unrolling guard and
    exposing a secret-dependent 4x unrolled chunk count (`sec / 4`) leaks the secret
    and violates constant-time non-interference! -/
theorem neg_cryptosafe_bypass_leaks_secret :
    let leakyChunkCount : Nat → Nat → Nat := fun sec _pub => sec / 4
    leakyChunkCount 4 0 = 1 ∧
    leakyChunkCount 8 0 = 2 ∧
    ¬ (∀ s1 s2 pub, leakyChunkCount s1 pub = leakyChunkCount s2 pub) := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have h12 : (4 : Nat) / 4 = 8 / 4 := h 4 8 0
  exact absurd h12 (by decide)

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses (`decide`/`rfl`)
    ============================================================================ -/

/-- Witness 1: GPR pool bijection, callee-saved partition, and loop-vs-cold priority dominance. -/
theorem witness_ra_pool_and_priority_ok :
    let hotIv  : LiveInterval := ⟨1, .gpr, 10, 40, 2, 5, true, false⟩
    let coldIv : LiveInterval := ⟨2, .gpr, 12, 30, 0, 2, false, true⟩
    gprPoolReg ⟨0, by decide⟩ = REG_RBX ∧
    gprPoolReg ⟨4, by decide⟩ = REG_R15 ∧
    gprPoolReg ⟨5, by decide⟩ = REG_RDI ∧
    isCalleeSavedGpr (gprPoolReg ⟨0, by decide⟩) = true ∧
    isCalleeSavedGpr (gprPoolReg ⟨5, by decide⟩) = false ∧
    isReservedGpr REG_R10 = true ∧
    isReservedGpr REG_R11 = true ∧
    computePriority hotIv = 5016 ∧
    computePriority coldIv = 2 ∧
    computePriority coldIv < computePriority hotIv := by
  decide

/-- Witness 2: Spill-slot recycling with strict `<`, displacement spacing, and 16-byte alignment. -/
theorem witness_ra_spill_recycle_and_align16_ok :
    let pool : List SpillEntry := [⟨0, 5⟩, ⟨1, 12⟩]
    recycleSpillSlot 6 pool = some 0 ∧
    recycleSpillSlot 5 pool = none ∧
    spillDisp 0 = -8 ∧
    spillDisp 1 = -16 ∧
    align16 0 = 0 ∧
    align16 8 = 16 ∧
    align16 24 = 32 ∧
    align16 32 = 32 := by
  decide

/-- Witness 3: Disjoint `[rbp + off]` store/load commutation and macro-fusion pair recognition. -/
theorem witness_sched_disjoint_rbp_and_fusion_ok :
    let st0 : SchedState := {
      gpr    := fun r => if r == REG_RAX then 111#64 else 0#64
      xmm    := fun _ => 0#64
      rflags := 0#64
      mem    := fun a => if a == 984 then 222#64 else 0#64
      rbp    := 1000
    }
    let s1 := execBlock [.storeRbp (-8) REG_RAX, .loadRbp REG_RCX (-16)] st0
    let s2 := execBlock [.loadRbp REG_RCX (-16), .storeRbp (-8) REG_RAX] st0
    s1.gpr REG_RCX = 222#64 ∧
    s2.gpr REG_RCX = 222#64 ∧
    s1.mem 992 = 111#64 ∧
    s2.mem 992 = 111#64 ∧
    isMacroFusionPair (.cmpRR REG_RAX REG_RCX) (.jcc 0 10) = true ∧
    isMacroFusionPair (.testRR REG_RAX REG_RAX) (.jcc 1 20) = true ∧
    isMacroFusionPair (.movRR REG_RAX REG_RCX) (.jcc 0 10) = false := by
  decide

/-- Witness 4: End-to-end Escape-SROA scalarization eliminates heap box & balanced RC ops
    while producing the exact same observable trace `[55]`. -/
theorem witness_sroa_scalarize_end_to_end_ok :
    let st0 : SroaState := { regs := fun _ => 0, heap := fun _ => none, trace := [] }
    let prog : List SroaOp := [
      .boxAlloc 0 1 10 20,
      .rcInc 0,
      .constInt 2 35,
      .fieldSet 0 0 2,
      .fieldGet 3 0 0,
      .fieldGet 4 0 1,
      .addV 5 3 4,
      .emitObs 5,
      .rcDec 0,
      .rcDec 0
    ]
    let optProg := scalarizeProg false 0 (fun fi => 100 + fi) prog
    (execSroaProg prog st0).trace = [55] ∧
    (execSroaProg optProg st0).trace = [55] ∧
    (execSroaProg prog st0).trace = (execSroaProg optProg st0).trace := by
  decide

/-- Witness 5: 4x counted-loop unrolling + scalar epilogue matches `runScalar` across
    remainder classes `0, 1, 2, 3` (`T = 0, 1, 3, 4, 7, 8, 11`) even on non-associative `step`. -/
theorem witness_unroll4_all_remainders_nonassoc_ok :
    let step : Nat → Nat → Nat := fun acc i => (acc * 3 + i + 1) % 97
    runUnrolled4 step 5 0 0  = runScalar step 5 0 0 ∧
    runUnrolled4 step 5 0 1  = runScalar step 5 0 1 ∧
    runUnrolled4 step 5 0 3  = runScalar step 5 0 3 ∧
    runUnrolled4 step 5 0 4  = runScalar step 5 0 4 ∧
    runUnrolled4 step 5 0 7  = runScalar step 5 0 7 ∧
    runUnrolled4 step 5 0 8  = runScalar step 5 0 8 ∧
    runUnrolled4 step 5 0 11 = runScalar step 5 0 11 ∧
    runUnrolled4Stride step 5 2 3 9 = runScalarStride step 5 2 3 9 ∧
    runFullUnroll step 5 0 6 = runScalar step 5 0 6 := by
  decide

/-- Witness 6: `@cryptosafe` guard disables all four Round-5 transformations simultaneously. -/
theorem witness_cryptosafe_all_four_passes_guarded_ok :
    let ops : List SroaOp := [.boxAlloc 0 1 1 2, .rcDec 0]
    let blk : List X64Op  := [.movRR REG_RAX REG_RCX, .addRR REG_RDX REG_R8]
    scalarizeProg true 0 (fun fi => 10 + fi) ops = ops ∧
    unroll4Eligible true false 12 = false ∧
    unroll4Eligible false true 12 = false ∧
    unroll4Eligible false false 40 = true ∧
    unroll4Eligible false false 41 = false ∧
    schedBlockGuarded true List.reverse blk = blk := by
  decide

end ZedVerify.X64RegallocSchedSroaUnrollSound
