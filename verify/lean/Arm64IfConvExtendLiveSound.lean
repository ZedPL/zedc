/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  P0-3 ARM64 `if_convert` `extend_if_conv_live` `CSEL` Soundness & `abs_diff` Counterexample
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Arm64IfConvExtendLiveSound.lean
  Mirrors:
    - zed/backend/arm64_full/regalloc.zed
      (`is_if_arm_blk`, `ext_arm_reads`, `extend_if_conv_live`, `compute_intervals`, `arm64_regalloc_cfg`)
    - zed/backend/arm64_full/if_convert.zed
      (`Arm64IfConvSite`, `lower_pure_arm_a64`, `reg_or_load_a64`, `arm64_lower_if_conv_site`)
    - zed/backend/arm64_full/lower.zed
      (`arm64_compile_cfg_fn_mode`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — AArch64 Condition Codes, Concrete `NZCV` Semantics, & `CSEL` Machine Model
      - `Arm64Cond`, `NZCV`, `cmpSigned`, `evalCond`, `evalCondDirect`
      - `evalCond_cmpSigned_eq` equivalence
      - `Arm64Inst` (pure ALU, `cmpReg`, `csel`), `Arm64State`, `execInst`, `execProg`

    Part 2 — SSA Live Intervals, Interference, Linear-Scan Validity, & `touchUse`
      - `interferes`, `ValidRegAlloc`, Wimmer–Franz `LinearScanReuseOk → ValidRegAlloc`
      - `touchUse`, `touchUseList`, monotonicity and lower-bound lemmas

    Part 3 — Two-Arm Convertible Diamond Model & `extend_if_conv_live`
      - `PureIrOp`, `evalIrOp`, `evalIrArm`, `lowerIrOp`, `lowerIrArm`
      - `TwoArmDiamond`, `DiamondWF`, `SsaDiamondLive`, `diamondTail`, `extendIfConvLive`

    Part 4 — Interference & Non-Clobber Guarantees of `extend_if_conv_live`
      - `extendIfConvLive_guarantees_interferes` (`then_v ≠ else_v → interferes then_v else_v`)
      - `extendIfConvLive_forces_distinct_regs` (`then_v ≠ else_v → r_then ≠ r_else`)
      - `extendIfConvLive_thenV_disjoint_from_elseDefs`
      - `extendIfConvLive_cmpLhs_disjoint_from_armDefs` / `cmpRhs`
      - `extendIfConvLive_elseReads_disjoint_from_thenDefs`
      - `extendIfConvLive_preElseV_disjoint_from_thenDefs`

    Part 5 — Exact Branch Semantics Preservation (`arm64_if_convert_extend_live_sound`)
      - `evalDiamondBranching` vs `lowerDiamondIfConv` (`then_arm ; else_arm ; cmp ; csel`)
      - `arm64_if_convert_extend_live_sound` (1-target `csel rd, r_then, r_else, cond`)
      - `arm64_if_convert_2target_csel_sound` (2-target parallel phi `csel` into `x8` and `x16`)

    Part 6 — Explicit Counterexample Without `extend_if_conv_live` (`abs_diff(a, b)`)
      - Concrete `absDiffDiamond` matching P0-3 (`ev_e2dbd82c`: `then = b - a`, `else = a - b`)
      - `absDiffUnextended_no_interference` and `absDiffBuggyAlloc_valid_without_extend` (`r_then = r_else = x11`)
      - `absDiff_without_extend_always_a_sub_b` (always returns `a - b`)
      - `absDiff_without_extend_breaks_spec` (explicit witness `a = 3, b = 10`: `-7 ≠ 7`)
      - `absDiff_without_extend_fails_for_all_lt` (breaks for every `a < b`)
      - `absDiff_with_extend_rejects_buggy_alloc` & `absDiff_with_extend_sound`

    Part 7 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64IfConvExtendLiveSound.lean
-/

namespace ZedVerify.Arm64IfConvExtendLiveSound

/-! ============================================================================
    Part 1: AArch64 Condition Codes, `NZCV` Flags, & Machine Semantics
    ============================================================================ -/

/-- SSA virtual register identifier (instruction index in `IrFunc`). -/
abbrev VReg := Nat

/-- Physical AArch64 general-purpose register identifier (`x0`..`x30`). -/
abbrev PhysReg := Nat

/-- Linear IR instruction position. -/
abbrev Pos := Nat

/-- AArch64 signed comparison condition codes used by `CMP` + `CSEL`. -/
inductive Arm64Cond where
  | eq  -- Z == 1
  | ne  -- Z == 0
  | lt  -- N != V
  | ge  -- N == V
  | le  -- Z == 1 || N != V
  | gt  -- Z == 0 && N == V
  deriving DecidableEq, Repr

/-- AArch64 PSTATE condition flags (`NZCV`). -/
structure NZCV where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Initial neutral flags state. -/
def NZCV.zero : NZCV := ⟨false, false, false, false⟩

/-- Exact signed comparison flag computation for `CMP lhs, rhs` (sets `N, Z, C, V`). -/
def cmpSigned (lhs rhs : Int) : NZCV :=
  { n := decide (lhs < rhs)
  , z := decide (lhs = rhs)
  , c := decide (rhs ≤ lhs)
  , v := false }

/-- Evaluates an AArch64 condition code against `NZCV` flags. -/
def evalCond (f : NZCV) : Arm64Cond → Bool
  | .eq => f.z
  | .ne => !f.z
  | .lt => f.n != f.v
  | .ge => f.n == f.v
  | .le => f.z || (f.n != f.v)
  | .gt => (!f.z) && (f.n == f.v)

/-- Direct mathematical semantics of a signed comparison condition on `(lhs, rhs)`. -/
def evalCondDirect (lhs rhs : Int) : Arm64Cond → Bool
  | .eq => decide (lhs = rhs)
  | .ne => decide (lhs ≠ rhs)
  | .lt => decide (lhs < rhs)
  | .ge => decide (lhs ≥ rhs)
  | .le => decide (lhs ≤ rhs)
  | .gt => decide (lhs > rhs)

/-- `CMP` followed by `evalCond` matches direct signed comparison semantics for all `Arm64Cond`. -/
theorem evalCond_cmpSigned_eq (lhs rhs : Int) (cond : Arm64Cond) :
    evalCond (cmpSigned lhs rhs) cond = evalCondDirect lhs rhs cond := by
  cases cond
  · simp [evalCond, cmpSigned, evalCondDirect]
  · simp [evalCond, cmpSigned, evalCondDirect]
  · simp [evalCond, cmpSigned, evalCondDirect]
  · simp only [evalCond, cmpSigned, evalCondDirect]
    by_cases h : lhs < rhs
    · have h2 : ¬ (lhs ≥ rhs) := by omega
      simp [h, h2]
    · have h2 : lhs ≥ rhs := by omega
      simp [h, h2]
  · simp only [evalCond, cmpSigned, evalCondDirect]
    by_cases h1 : lhs = rhs
    · simp [h1]
    · by_cases h2 : lhs < rhs
      · have h3 : lhs ≤ rhs := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (lhs ≤ rhs) := by omega
        simp [h1, h2, h3]
  · simp only [evalCond, cmpSigned, evalCondDirect]
    by_cases h1 : lhs = rhs
    · simp [h1]
    · by_cases h2 : lhs < rhs
      · have h3 : ¬ (lhs > rhs) := by omega
        simp [h1, h2, h3]
      · have h3 : lhs > rhs := by omega
        simp [h1, h2, h3]

/-- Subset of AArch64 instructions emitted by `arm64_lower_if_conv_site`. -/
inductive Arm64Inst where
  | movImm (rd : PhysReg) (imm : Int)
  | movReg (rd rn : PhysReg)
  | addReg (rd rn rm : PhysReg)
  | subReg (rd rn rm : PhysReg)
  | mulReg (rd rn rm : PhysReg)
  | negReg (rd rn : PhysReg)
  | cmpReg (rn rm : PhysReg)
  | csel   (rd rThen rElse : PhysReg) (cond : Arm64Cond)
  deriving DecidableEq, Repr

/-- AArch64 register file and `NZCV` flags state. -/
structure Arm64State where
  regs  : PhysReg → Int
  flags : NZCV

/-- Functional register-file update. -/
def writeReg (regs : PhysReg → Int) (rd : PhysReg) (val : Int) : PhysReg → Int :=
  fun r => if r = rd then val else regs r

theorem writeReg_eq (regs : PhysReg → Int) (rd : PhysReg) (val : Int) :
    writeReg regs rd val rd = val := by
  simp [writeReg]

theorem writeReg_ne (regs : PhysReg → Int) (rd r : PhysReg) (val : Int) (h : r ≠ rd) :
    writeReg regs rd val r = regs r := by
  simp [writeReg, h]

/-- Single-step operational semantics of `Arm64Inst`. -/
def execInst (st : Arm64State) : Arm64Inst → Arm64State
  | .movImm rd imm =>
      { st with regs := writeReg st.regs rd imm }
  | .movReg rd rn =>
      { st with regs := writeReg st.regs rd (st.regs rn) }
  | .addReg rd rn rm =>
      { st with regs := writeReg st.regs rd (st.regs rn + st.regs rm) }
  | .subReg rd rn rm =>
      { st with regs := writeReg st.regs rd (st.regs rn - st.regs rm) }
  | .mulReg rd rn rm =>
      { st with regs := writeReg st.regs rd (st.regs rn * st.regs rm) }
  | .negReg rd rn =>
      { st with regs := writeReg st.regs rd (-(st.regs rn)) }
  | .cmpReg rn rm =>
      { st with flags := cmpSigned (st.regs rn) (st.regs rm) }
  | .csel rd rThen rElse cond =>
      let chosen := if evalCond st.flags cond then st.regs rThen else st.regs rElse
      { st with regs := writeReg st.regs rd chosen }

/-- Multi-instruction execution of an AArch64 instruction sequence. -/
def execProg (prog : List Arm64Inst) (st : Arm64State) : Arm64State :=
  prog.foldl execInst st

theorem execProg_nil (st : Arm64State) :
    execProg [] st = st := rfl

theorem execProg_cons (inst : Arm64Inst) (rest : List Arm64Inst) (st : Arm64State) :
    execProg (inst :: rest) st = execProg rest (execInst st inst) := rfl

theorem execProg_append (p1 p2 : List Arm64Inst) (st : Arm64State) :
    execProg (p1 ++ p2) st = execProg p2 (execProg p1 st) := by
  simp [execProg, List.foldl_append]

theorem execInst_csel_rd (st : Arm64State) (rd rThen rElse : PhysReg) (cond : Arm64Cond) :
    (execInst st (.csel rd rThen rElse cond)).regs rd =
      if evalCond st.flags cond then st.regs rThen else st.regs rElse := by
  simp [execInst, writeReg]

theorem execInst_csel_other (st : Arm64State) (rd rThen rElse r : PhysReg) (cond : Arm64Cond)
    (h : r ≠ rd) :
    (execInst st (.csel rd rThen rElse cond)).regs r = st.regs r := by
  simp [execInst, writeReg, h]

theorem execInst_csel_preserves_flags (st : Arm64State) (rd rThen rElse : PhysReg) (cond : Arm64Cond) :
    (execInst st (.csel rd rThen rElse cond)).flags = st.flags := rfl

theorem execInst_cmpReg_preserves_regs (st : Arm64State) (rn rm r : PhysReg) :
    (execInst st (.cmpReg rn rm)).regs r = st.regs r := rfl

/-! ============================================================================
    Part 2: SSA Live Intervals, Interference, Linear-Scan Validity, & `touchUse`
    ============================================================================ -/

/-- Live-interval end map: vreg `v` (defined at SSA position `v`) is live over `[v, ends v]`. -/
abbrev LiveMap := VReg → Pos

/-- Every vreg's live interval ends at or after its definition position. -/
def WFEnds (ends : LiveMap) : Prop :=
  ∀ v : VReg, v ≤ ends v

/-- Two distinct vregs `u ≠ v` interfere iff their closed live intervals `[u, ends u]` and
    `[v, ends v]` overlap (`u ≤ ends v ∧ v ≤ ends u`). -/
def interferes (ends : LiveMap) (u v : VReg) : Prop :=
  u ≠ v ∧ u ≤ ends v ∧ v ≤ ends u

theorem interferes_symm {ends : LiveMap} {u v : VReg} (h : interferes ends u v) :
    interferes ends v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem interferes_irrefl (ends : LiveMap) (u : VReg) :
    ¬ interferes ends u u := by
  intro h
  exact h.1 rfl

/-- A register allocation `alloc : VReg → PhysReg` is valid for `ends` iff no two
    interfering vregs share a physical register. -/
def ValidRegAlloc (ends : LiveMap) (alloc : VReg → PhysReg) : Prop :=
  ∀ u v : VReg, interferes ends u v → alloc u ≠ alloc v

/-- Wimmer–Franz linear-scan invariant (`zed/backend/arm64_full/regalloc.zed:pick_bank_slot`):
    if a physical register is assigned to two distinct vregs `u < v`, the earlier vreg `u`
    must have expired strictly before `v` (`ends u < v`). -/
def LinearScanReuseOk (ends : LiveMap) (alloc : VReg → PhysReg) : Prop :=
  ∀ u v : VReg, u < v → alloc u = alloc v → ends u < v

/-- Linear-scan reuse discipline implies full interference-graph validity `ValidRegAlloc`. -/
theorem linearScanReuseOk_implies_validRegAlloc
    {ends : LiveMap} {alloc : VReg → PhysReg}
    (hscan : LinearScanReuseOk ends alloc) :
    ValidRegAlloc ends alloc := by
  intro u v hint heq
  rcases hint with ⟨hne, hule, hvle⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hexp : ends u < v := hscan u v hlt heq
    exact Nat.not_le_of_gt hexp hvle
  · have hexp : ends v < u := hscan v u hgt heq.symm
    exact Nat.not_le_of_gt hexp hule

/-- Mirrors `touch_use(ends, v, tail)` in `zed/backend/arm64_full/regalloc.zed`:
    extends vreg `v`'s live end to at least `tail`. -/
def touchUse (ends : LiveMap) (v : VReg) (tail : Pos) : LiveMap :=
  fun x => if x = v then Nat.max (ends x) tail else ends x

/-- Extends every vreg in `vs` to stay live through `tail` (mirrors `ext_arm_reads`). -/
def touchUseList (ends : LiveMap) (vs : List VReg) (tail : Pos) : LiveMap :=
  vs.foldl (fun acc v => touchUse acc v tail) ends

theorem touchUse_ge_orig (ends : LiveMap) (v : VReg) (tail : Pos) (x : VReg) :
    ends x ≤ touchUse ends v tail x := by
  unfold touchUse
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_refl _

theorem touchUse_target_ge (ends : LiveMap) (v : VReg) (tail : Pos) :
    tail ≤ touchUse ends v tail v := by
  simp only [touchUse, ↓reduceIte]
  exact Nat.le_max_right _ _

theorem touchUse_preserves_wf {ends : LiveMap} (hwf : WFEnds ends) (v : VReg) (tail : Pos) :
    WFEnds (touchUse ends v tail) := by
  intro x
  exact Nat.le_trans (hwf x) (touchUse_ge_orig ends v tail x)

theorem touchUseList_ge_orig (ends : LiveMap) (vs : List VReg) (tail : Pos) (x : VReg) :
    ends x ≤ touchUseList ends vs tail x := by
  induction vs generalizing ends with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
      simp only [touchUseList, List.foldl_cons]
      exact Nat.le_trans (touchUse_ge_orig ends hd tail x) (ih (touchUse ends hd tail))

theorem touchUseList_mem_ge (ends : LiveMap) (vs : List VReg) (tail : Pos) {v : VReg}
    (hmem : v ∈ vs) :
    tail ≤ touchUseList ends vs tail v := by
  induction vs generalizing ends with
  | nil => cases hmem
  | cons hd tl ih =>
      simp only [touchUseList, List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact Nat.le_trans (touchUse_target_ge ends v tail)
          (touchUseList_ge_orig (touchUse ends v tail) tl tail v)
      · exact ih (touchUse ends hd tail) htl

theorem touchUseList_preserves_wf {ends : LiveMap} (hwf : WFEnds ends)
    (vs : List VReg) (tail : Pos) :
    WFEnds (touchUseList ends vs tail) := by
  intro x
  exact Nat.le_trans (hwf x) (touchUseList_ge_orig ends vs tail x)

/-! ============================================================================
    Part 3: Two-Arm Convertible Diamond Model & `extend_if_conv_live`
    ============================================================================ -/

/-- Pure trap-free IR operations permitted inside a convertible ARM64 diamond arm
    (mirrors `arm64_if_arm_is_pure_trap_free` / `lower_pure_arm_a64`). -/
inductive PureIrOp where
  | constI64 (dst : VReg) (imm : Int)
  | mov      (dst a0 : VReg)
  | add      (dst a0 a1 : VReg)
  | sub      (dst a0 a1 : VReg)
  | mul      (dst a0 a1 : VReg)
  | neg      (dst a0 : VReg)
  deriving DecidableEq, Repr

/-- Destination vreg defined by a `PureIrOp`. -/
def PureIrOp.dst : PureIrOp → VReg
  | .constI64 d _  => d
  | .mov d _       => d
  | .add d _ _     => d
  | .sub d _ _     => d
  | .mul d _ _     => d
  | .neg d _       => d

/-- Source vregs read by a `PureIrOp`. -/
def PureIrOp.reads : PureIrOp → List VReg
  | .constI64 _ _  => []
  | .mov _ a0      => [a0]
  | .add _ a0 a1   => [a0, a1]
  | .sub _ a0 a1   => [a0, a1]
  | .mul _ a0 a1   => [a0, a1]
  | .neg _ a0      => [a0]

/-- All source vregs read across an arm slice. -/
def armReads (ops : List PureIrOp) : List VReg :=
  ops.foldl (fun acc op => acc ++ op.reads) []

private theorem mem_foldl_append_reads_acc (ops : List PureIrOp) (acc : List VReg) {u : VReg}
    (h : u ∈ acc) :
    u ∈ ops.foldl (fun a o => a ++ o.reads) acc := by
  induction ops generalizing acc with
  | nil => exact h
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      exact ih (acc ++ hd.reads) (List.mem_append_left hd.reads h)

theorem mem_armReads_of_mem {ops : List PureIrOp} {op : PureIrOp} {u : VReg}
    (hop : op ∈ ops) (hu : u ∈ op.reads) :
    u ∈ armReads ops := by
  unfold armReads
  have go : ∀ (acc : List VReg), u ∈ ops.foldl (fun a o => a ++ o.reads) acc := by
    induction ops with
    | nil => cases hop
    | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hop with rfl | htl
        · exact mem_foldl_append_reads_acc tl (acc ++ op.reads) (List.mem_append_right acc hu)
        · exact ih htl (acc ++ hd.reads)
  exact go []

/-- Pure SSA operational semantics of a single `PureIrOp`. -/
def evalIrOp (env : VReg → Int) : PureIrOp → (VReg → Int)
  | .constI64 d imm => fun x => if x = d then imm else env x
  | .mov d a0       => fun x => if x = d then env a0 else env x
  | .add d a0 a1    => fun x => if x = d then env a0 + env a1 else env x
  | .sub d a0 a1    => fun x => if x = d then env a0 - env a1 else env x
  | .mul d a0 a1    => fun x => if x = d then env a0 * env a1 else env x
  | .neg d a0       => fun x => if x = d then -(env a0) else env x

/-- Sequential SSA evaluation of a pure arm slice. -/
def evalIrArm (env : VReg → Int) (ops : List PureIrOp) : VReg → Int :=
  ops.foldl evalIrOp env

/-- Lowers a single `PureIrOp` to an AArch64 instruction using physical register assignment `alloc`. -/
def lowerIrOp (alloc : VReg → PhysReg) : PureIrOp → Arm64Inst
  | .constI64 d imm => .movImm (alloc d) imm
  | .mov d a0       => .movReg (alloc d) (alloc a0)
  | .add d a0 a1    => .addReg (alloc d) (alloc a0) (alloc a1)
  | .sub d a0 a1    => .subReg (alloc d) (alloc a0) (alloc a1)
  | .mul d a0 a1    => .mulReg (alloc d) (alloc a0) (alloc a1)
  | .neg d a0       => .negReg (alloc d) (alloc a0)

/-- Lowers a pure arm slice to AArch64 instructions (mirrors `lower_pure_arm_a64`). -/
def lowerIrArm (alloc : VReg → PhysReg) (ops : List PureIrOp) : List Arm64Inst :=
  ops.map (lowerIrOp alloc)

/-- SSA read-closure predicate: every instruction in `ops` reads only vregs already in `Known`
    (pre-branch vregs or earlier instructions in the same arm). -/
def ArmReadsFrom (Known : VReg → Prop) : List PureIrOp → Prop
  | [] => True
  | op :: rest =>
      (∀ u ∈ op.reads, Known u) ∧
      ArmReadsFrom (fun v => Known v ∨ v = op.dst) rest

/-- Vregs defined either in `Known` or by an instruction in `ops`. -/
def ArmKnownAfter (Known : VReg → Prop) (ops : List PureIrOp) (v : VReg) : Prop :=
  Known v ∨ ∃ op ∈ ops, op.dst = v

/-- A two-arm convertible diamond (`br_if cmp_v, tb, eb` joining via `thenV` and `elseV`
    into `csel dstReg, r_then, r_else, cond`). -/
structure TwoArmDiamond where
  ti        : Pos
  cmpLhs    : VReg
  cmpRhs    : VReg
  cond      : Arm64Cond
  thenStart : Pos
  thenEnd   : Pos
  thenOps   : List PureIrOp
  thenV     : VReg
  elseStart : Pos
  elseEnd   : Pos
  elseOps   : List PureIrOp
  elseV     : VReg
  dstReg    : PhysReg

/-- Tail position of a two-arm diamond (`max(ti, t_en, e_en)`), matching
    `zed/backend/arm64_full/regalloc.zed:217-218`. -/
def diamondTail (d : TwoArmDiamond) : Pos :=
  Nat.max (Nat.max d.ti d.thenEnd) d.elseEnd

/-- Exact formal model of `extend_if_conv_live` for a two-arm diamond
    (`zed/backend/arm64_full/regalloc.zed:188-230`):
    extends `cmpLhs`, `cmpRhs`, `thenV`, `elseV`, and all operands read by `thenOps` and `elseOps`
    to stay live through `diamondTail d`. -/
def extendIfConvLive (d : TwoArmDiamond) (ends : LiveMap) : LiveMap :=
  let tail := diamondTail d
  let e1 := touchUse (touchUse ends d.cmpLhs tail) d.cmpRhs tail
  let e2 := touchUse e1 d.thenV tail
  let e3 := touchUse e2 d.elseV tail
  let e4 := touchUseList e3 (armReads d.thenOps) tail
  touchUseList e4 (armReads d.elseOps) tail

/-- Structural SSA well-formedness of a two-arm diamond:
    - `cmpLhs, cmpRhs` are defined before `br_if` (`< ti`)
    - `then` block spans `[thenStart, thenEnd]` after `ti`, `else` block spans `[elseStart, elseEnd]` after `thenEnd`
    - each arm's ops define vregs in strictly increasing SSA order within that arm's span
    - each arm only reads pre-branch vregs (`< ti`) or earlier defs in the SAME arm
    - `thenV` is defined before `ti` or by an op in `thenOps`
    - `elseV` is defined before `ti` or by an op in `elseOps`. -/
structure DiamondWF (d : TwoArmDiamond) : Prop where
  cmpLhs_lt_ti     : d.cmpLhs < d.ti
  cmpRhs_lt_ti     : d.cmpRhs < d.ti
  ti_lt_thenStart  : d.ti < d.thenStart
  thenStart_le_end : d.thenStart ≤ d.thenEnd
  thenEnd_lt_else  : d.thenEnd < d.elseStart
  elseStart_le_end : d.elseStart ≤ d.elseEnd
  thenOps_dst_in   : ∀ op ∈ d.thenOps, d.thenStart ≤ op.dst ∧ op.dst < d.thenEnd
  elseOps_dst_in   : ∀ op ∈ d.elseOps, d.elseStart ≤ op.dst ∧ op.dst < d.elseEnd
  thenOps_ordered  : d.thenOps.Pairwise (fun a b => a.dst < b.dst)
  elseOps_ordered  : d.elseOps.Pairwise (fun a b => a.dst < b.dst)
  thenOps_reads_wf : ArmReadsFrom (fun v => v < d.ti) d.thenOps
  elseOps_reads_wf : ArmReadsFrom (fun v => v < d.ti) d.elseOps
  thenV_known      : ArmKnownAfter (fun v => v < d.ti) d.thenOps d.thenV
  elseV_known      : ArmKnownAfter (fun v => v < d.ti) d.elseOps d.elseV

/-- Standard baseline SSA liveness on the original diamond CFG (before `extend_if_conv_live`):
    every operand read by an instruction at `op.dst` is live at least through `op.dst`,
    and each arm's edge value is live at least through that arm's `jmp` terminator. -/
structure SsaDiamondLive (d : TwoArmDiamond) (ends : LiveMap) : Prop where
  then_uses_live : ∀ op ∈ d.thenOps, ∀ u ∈ op.reads, op.dst ≤ ends u
  else_uses_live : ∀ op ∈ d.elseOps, ∀ u ∈ op.reads, op.dst ≤ ends u
  thenV_live     : d.thenEnd ≤ ends d.thenV
  elseV_live     : d.elseEnd ≤ ends d.elseV
  cmpLhs_live    : d.ti ≤ ends d.cmpLhs
  cmpRhs_live    : d.ti ≤ ends d.cmpRhs

theorem DiamondWF.thenV_bounds {d : TwoArmDiamond} (hd : DiamondWF d) :
    d.thenV < d.ti ∨ (d.thenStart ≤ d.thenV ∧ d.thenV < d.thenEnd) := by
  rcases hd.thenV_known with h | ⟨op, hop, hdst⟩
  · exact Or.inl h
  · rw [← hdst]; exact Or.inr (hd.thenOps_dst_in op hop)

theorem DiamondWF.elseV_bounds {d : TwoArmDiamond} (hd : DiamondWF d) :
    d.elseV < d.ti ∨ (d.elseStart ≤ d.elseV ∧ d.elseV < d.elseEnd) := by
  rcases hd.elseV_known with h | ⟨op, hop, hdst⟩
  · exact Or.inl h
  · rw [← hdst]; exact Or.inr (hd.elseOps_dst_in op hop)

/-! ============================================================================
    Part 4: Interference & Non-Clobber Guarantees of `extend_if_conv_live`
    ============================================================================ -/

theorem diamondTail_ge_ti (d : TwoArmDiamond) : d.ti ≤ diamondTail d :=
  Nat.le_trans (Nat.le_max_left d.ti d.thenEnd) (Nat.le_max_left _ d.elseEnd)

theorem diamondTail_ge_thenEnd (d : TwoArmDiamond) : d.thenEnd ≤ diamondTail d :=
  Nat.le_trans (Nat.le_max_right d.ti d.thenEnd) (Nat.le_max_left _ d.elseEnd)

theorem diamondTail_ge_elseEnd (d : TwoArmDiamond) : d.elseEnd ≤ diamondTail d :=
  Nat.le_max_right _ d.elseEnd

theorem extendIfConvLive_ge_orig (d : TwoArmDiamond) (ends : LiveMap) (x : VReg) :
    ends x ≤ extendIfConvLive d ends x := by
  unfold extendIfConvLive
  let tail := diamondTail d
  let e0 := touchUse ends d.cmpLhs tail
  let e1 := touchUse e0 d.cmpRhs tail
  let e2 := touchUse e1 d.thenV tail
  let e3 := touchUse e2 d.elseV tail
  let e4 := touchUseList e3 (armReads d.thenOps) tail
  exact Nat.le_trans (touchUse_ge_orig ends d.cmpLhs tail x)
    (Nat.le_trans (touchUse_ge_orig e0 d.cmpRhs tail x)
      (Nat.le_trans (touchUse_ge_orig e1 d.thenV tail x)
        (Nat.le_trans (touchUse_ge_orig e2 d.elseV tail x)
          (Nat.le_trans (touchUseList_ge_orig e3 (armReads d.thenOps) tail x)
            (touchUseList_ge_orig e4 (armReads d.elseOps) tail x)))))

theorem extendIfConvLive_preserves_wf {d : TwoArmDiamond} {ends : LiveMap} (hwf : WFEnds ends) :
    WFEnds (extendIfConvLive d ends) := by
  intro x
  exact Nat.le_trans (hwf x) (extendIfConvLive_ge_orig d ends x)

theorem extendIfConvLive_cmpLhs_ge_tail (d : TwoArmDiamond) (ends : LiveMap) :
    diamondTail d ≤ extendIfConvLive d ends d.cmpLhs := by
  unfold extendIfConvLive
  let tail := diamondTail d
  let e0 := touchUse ends d.cmpLhs tail
  let e1 := touchUse e0 d.cmpRhs tail
  let e2 := touchUse e1 d.thenV tail
  let e3 := touchUse e2 d.elseV tail
  let e4 := touchUseList e3 (armReads d.thenOps) tail
  exact Nat.le_trans (touchUse_target_ge ends d.cmpLhs tail)
    (Nat.le_trans (touchUse_ge_orig e0 d.cmpRhs tail d.cmpLhs)
      (Nat.le_trans (touchUse_ge_orig e1 d.thenV tail d.cmpLhs)
        (Nat.le_trans (touchUse_ge_orig e2 d.elseV tail d.cmpLhs)
          (Nat.le_trans (touchUseList_ge_orig e3 (armReads d.thenOps) tail d.cmpLhs)
            (touchUseList_ge_orig e4 (armReads d.elseOps) tail d.cmpLhs)))))

theorem extendIfConvLive_cmpRhs_ge_tail (d : TwoArmDiamond) (ends : LiveMap) :
    diamondTail d ≤ extendIfConvLive d ends d.cmpRhs := by
  unfold extendIfConvLive
  let tail := diamondTail d
  let e0 := touchUse ends d.cmpLhs tail
  let e1 := touchUse e0 d.cmpRhs tail
  let e2 := touchUse e1 d.thenV tail
  let e3 := touchUse e2 d.elseV tail
  let e4 := touchUseList e3 (armReads d.thenOps) tail
  exact Nat.le_trans (touchUse_target_ge e0 d.cmpRhs tail)
    (Nat.le_trans (touchUse_ge_orig e1 d.thenV tail d.cmpRhs)
      (Nat.le_trans (touchUse_ge_orig e2 d.elseV tail d.cmpRhs)
        (Nat.le_trans (touchUseList_ge_orig e3 (armReads d.thenOps) tail d.cmpRhs)
          (touchUseList_ge_orig e4 (armReads d.elseOps) tail d.cmpRhs))))

theorem extendIfConvLive_thenV_ge_tail (d : TwoArmDiamond) (ends : LiveMap) :
    diamondTail d ≤ extendIfConvLive d ends d.thenV := by
  unfold extendIfConvLive
  let tail := diamondTail d
  let e0 := touchUse ends d.cmpLhs tail
  let e1 := touchUse e0 d.cmpRhs tail
  let e2 := touchUse e1 d.thenV tail
  let e3 := touchUse e2 d.elseV tail
  let e4 := touchUseList e3 (armReads d.thenOps) tail
  exact Nat.le_trans (touchUse_target_ge e1 d.thenV tail)
    (Nat.le_trans (touchUse_ge_orig e2 d.elseV tail d.thenV)
      (Nat.le_trans (touchUseList_ge_orig e3 (armReads d.thenOps) tail d.thenV)
        (touchUseList_ge_orig e4 (armReads d.elseOps) tail d.thenV)))

theorem extendIfConvLive_elseV_ge_tail (d : TwoArmDiamond) (ends : LiveMap) :
    diamondTail d ≤ extendIfConvLive d ends d.elseV := by
  unfold extendIfConvLive
  let tail := diamondTail d
  let e0 := touchUse ends d.cmpLhs tail
  let e1 := touchUse e0 d.cmpRhs tail
  let e2 := touchUse e1 d.thenV tail
  let e3 := touchUse e2 d.elseV tail
  let e4 := touchUseList e3 (armReads d.thenOps) tail
  exact Nat.le_trans (touchUse_target_ge e2 d.elseV tail)
    (Nat.le_trans (touchUseList_ge_orig e3 (armReads d.thenOps) tail d.elseV)
      (touchUseList_ge_orig e4 (armReads d.elseOps) tail d.elseV))

theorem extendIfConvLive_elseRead_ge_tail (d : TwoArmDiamond) (ends : LiveMap)
    {op : PureIrOp} {u : VReg} (hop : op ∈ d.elseOps) (hu : u ∈ op.reads) :
    diamondTail d ≤ extendIfConvLive d ends u := by
  unfold extendIfConvLive
  exact touchUseList_mem_ge _ (armReads d.elseOps) (diamondTail d) (mem_armReads_of_mem hop hu)

/-- **Core Theorem 1**: `extend_if_conv_live` guarantees `interferes(then_v, else_v)`
    whenever `then_v ≠ else_v`. -/
theorem extendIfConvLive_guarantees_interferes
    {d : TwoArmDiamond} (hd : DiamondWF d) (ends : LiveMap)
    (hne : d.thenV ≠ d.elseV) :
    interferes (extendIfConvLive d ends) d.thenV d.elseV := by
  refine ⟨hne, ?_, ?_⟩
  · have ht_le : d.thenV ≤ diamondTail d := by
      rcases hd.thenV_bounds with h | ⟨_, h⟩
      · exact Nat.le_trans (Nat.le_of_lt h) (diamondTail_ge_ti d)
      · exact Nat.le_trans (Nat.le_of_lt h) (diamondTail_ge_thenEnd d)
    exact Nat.le_trans ht_le (extendIfConvLive_elseV_ge_tail d ends)
  · have he_le : d.elseV ≤ diamondTail d := by
      rcases hd.elseV_bounds with h | ⟨_, h⟩
      · exact Nat.le_trans (Nat.le_of_lt h) (diamondTail_ge_ti d)
      · exact Nat.le_trans (Nat.le_of_lt h) (diamondTail_ge_elseEnd d)
    exact Nat.le_trans he_le (extendIfConvLive_thenV_ge_tail d ends)

/-- **Core Theorem 2**: Under any valid register allocation over `extend_if_conv_live`
    intervals, `then_v ≠ else_v` forces `r_then ≠ r_else`. -/
theorem extendIfConvLive_forces_distinct_regs
    {d : TwoArmDiamond} {ends : LiveMap} {alloc : VReg → PhysReg}
    (hd : DiamondWF d)
    (hvalid : ValidRegAlloc (extendIfConvLive d ends) alloc)
    (hne : d.thenV ≠ d.elseV) :
    alloc d.thenV ≠ alloc d.elseV :=
  hvalid d.thenV d.elseV (extendIfConvLive_guarantees_interferes hd ends hne)

/-- No instruction in `elseOps` can overwrite `alloc d.thenV`. -/
theorem extendIfConvLive_thenV_disjoint_from_elseDefs
    {d : TwoArmDiamond} {ends : LiveMap} {alloc : VReg → PhysReg}
    (hd : DiamondWF d) (hwf : WFEnds ends)
    (hvalid : ValidRegAlloc (extendIfConvLive d ends) alloc)
    {op : PureIrOp} (hop : op ∈ d.elseOps) :
    alloc op.dst ≠ alloc d.thenV := by
  have hdst := hd.elseOps_dst_in op hop
  have hwf' := extendIfConvLive_preserves_wf (d := d) hwf
  have hlt : d.thenV < op.dst := by
    have hti_le_te : d.ti < d.thenEnd := Nat.lt_of_lt_of_le hd.ti_lt_thenStart hd.thenStart_le_end
    have hte_lt_dst : d.thenEnd < op.dst := Nat.lt_of_lt_of_le hd.thenEnd_lt_else hdst.1
    rcases hd.thenV_bounds with h | ⟨_, h⟩
    · exact Nat.lt_trans (Nat.lt_trans h hti_le_te) hte_lt_dst
    · exact Nat.lt_trans h hte_lt_dst
  have hint : interferes (extendIfConvLive d ends) op.dst d.thenV := by
    refine ⟨Nat.ne_of_gt hlt, ?_, ?_⟩
    · exact Nat.le_trans (Nat.le_of_lt hdst.2)
        (Nat.le_trans (diamondTail_ge_elseEnd d) (extendIfConvLive_thenV_ge_tail d ends))
    · exact Nat.le_trans (Nat.le_of_lt hlt) (hwf' op.dst)
  exact hvalid op.dst d.thenV hint

/-- No instruction in `thenOps` or `elseOps` can overwrite `alloc d.cmpLhs`. -/
theorem extendIfConvLive_cmpLhs_disjoint_from_armDefs
    {d : TwoArmDiamond} {ends : LiveMap} {alloc : VReg → PhysReg}
    (hd : DiamondWF d) (hwf : WFEnds ends)
    (hvalid : ValidRegAlloc (extendIfConvLive d ends) alloc)
    {op : PureIrOp} (hop : op ∈ d.thenOps ++ d.elseOps) :
    alloc op.dst ≠ alloc d.cmpLhs := by
  have hwf' := extendIfConvLive_preserves_wf (d := d) hwf
  have hbounds : d.cmpLhs < op.dst ∧ op.dst ≤ diamondTail d := by
    rcases List.mem_append.mp hop with ht | he
    · have h1 := hd.thenOps_dst_in op ht
      refine ⟨Nat.lt_of_lt_of_le (Nat.lt_trans hd.cmpLhs_lt_ti hd.ti_lt_thenStart) h1.1,
              Nat.le_trans (Nat.le_of_lt h1.2) (diamondTail_ge_thenEnd d)⟩
    · have h1 := hd.elseOps_dst_in op he
      have hti_lt_es : d.ti < d.elseStart :=
        Nat.lt_trans (Nat.lt_of_lt_of_le hd.ti_lt_thenStart hd.thenStart_le_end) hd.thenEnd_lt_else
      refine ⟨Nat.lt_of_lt_of_le (Nat.lt_trans hd.cmpLhs_lt_ti hti_lt_es) h1.1,
              Nat.le_trans (Nat.le_of_lt h1.2) (diamondTail_ge_elseEnd d)⟩
  have hint : interferes (extendIfConvLive d ends) op.dst d.cmpLhs :=
    ⟨Nat.ne_of_gt hbounds.1,
     Nat.le_trans hbounds.2 (extendIfConvLive_cmpLhs_ge_tail d ends),
     Nat.le_trans (Nat.le_of_lt hbounds.1) (hwf' op.dst)⟩
  exact hvalid op.dst d.cmpLhs hint

/-- No instruction in `thenOps` or `elseOps` can overwrite `alloc d.cmpRhs`. -/
theorem extendIfConvLive_cmpRhs_disjoint_from_armDefs
    {d : TwoArmDiamond} {ends : LiveMap} {alloc : VReg → PhysReg}
    (hd : DiamondWF d) (hwf : WFEnds ends)
    (hvalid : ValidRegAlloc (extendIfConvLive d ends) alloc)
    {op : PureIrOp} (hop : op ∈ d.thenOps ++ d.elseOps) :
    alloc op.dst ≠ alloc d.cmpRhs := by
  have hwf' := extendIfConvLive_preserves_wf (d := d) hwf
  have hbounds : d.cmpRhs < op.dst ∧ op.dst ≤ diamondTail d := by
    rcases List.mem_append.mp hop with ht | he
    · have h1 := hd.thenOps_dst_in op ht
      refine ⟨Nat.lt_of_lt_of_le (Nat.lt_trans hd.cmpRhs_lt_ti hd.ti_lt_thenStart) h1.1,
              Nat.le_trans (Nat.le_of_lt h1.2) (diamondTail_ge_thenEnd d)⟩
    · have h1 := hd.elseOps_dst_in op he
      have hti_lt_es : d.ti < d.elseStart :=
        Nat.lt_trans (Nat.lt_of_lt_of_le hd.ti_lt_thenStart hd.thenStart_le_end) hd.thenEnd_lt_else
      refine ⟨Nat.lt_of_lt_of_le (Nat.lt_trans hd.cmpRhs_lt_ti hti_lt_es) h1.1,
              Nat.le_trans (Nat.le_of_lt h1.2) (diamondTail_ge_elseEnd d)⟩
  have hint : interferes (extendIfConvLive d ends) op.dst d.cmpRhs :=
    ⟨Nat.ne_of_gt hbounds.1,
     Nat.le_trans hbounds.2 (extendIfConvLive_cmpRhs_ge_tail d ends),
     Nat.le_trans (Nat.le_of_lt hbounds.1) (hwf' op.dst)⟩
  exact hvalid op.dst d.cmpRhs hint

/-- No instruction in `thenOps` can overwrite any pre-branch operand read by `elseOps`. -/
theorem extendIfConvLive_elseReads_disjoint_from_thenDefs
    {d : TwoArmDiamond} {ends : LiveMap} {alloc : VReg → PhysReg}
    (hd : DiamondWF d) (hwf : WFEnds ends)
    (hvalid : ValidRegAlloc (extendIfConvLive d ends) alloc)
    {opT opE : PureIrOp} (hopT : opT ∈ d.thenOps) (hopE : opE ∈ d.elseOps)
    {u : VReg} (hu : u ∈ opE.reads) (hpre : u < d.ti) :
    alloc opT.dst ≠ alloc u := by
  have hwf' := extendIfConvLive_preserves_wf (d := d) hwf
  have hdstT := hd.thenOps_dst_in opT hopT
  have hlt : u < opT.dst :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hpre hd.ti_lt_thenStart) hdstT.1
  have hint : interferes (extendIfConvLive d ends) opT.dst u :=
    ⟨Nat.ne_of_gt hlt,
     Nat.le_trans (Nat.le_of_lt hdstT.2)
       (Nat.le_trans (diamondTail_ge_thenEnd d) (extendIfConvLive_elseRead_ge_tail d ends hopE hu)),
     Nat.le_trans (Nat.le_of_lt hlt) (hwf' opT.dst)⟩
  exact hvalid opT.dst u hint

/-- No instruction in `thenOps` can overwrite `alloc d.elseV` when `d.elseV < d.ti`. -/
theorem extendIfConvLive_preElseV_disjoint_from_thenDefs
    {d : TwoArmDiamond} {ends : LiveMap} {alloc : VReg → PhysReg}
    (hd : DiamondWF d) (hwf : WFEnds ends)
    (hvalid : ValidRegAlloc (extendIfConvLive d ends) alloc)
    {opT : PureIrOp} (hopT : opT ∈ d.thenOps) (hpre : d.elseV < d.ti) :
    alloc opT.dst ≠ alloc d.elseV := by
  have hwf' := extendIfConvLive_preserves_wf (d := d) hwf
  have hdstT := hd.thenOps_dst_in opT hopT
  have hlt : d.elseV < opT.dst :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hpre hd.ti_lt_thenStart) hdstT.1
  have hint : interferes (extendIfConvLive d ends) opT.dst d.elseV :=
    ⟨Nat.ne_of_gt hlt,
     Nat.le_trans (Nat.le_of_lt hdstT.2)
       (Nat.le_trans (diamondTail_ge_thenEnd d) (extendIfConvLive_elseV_ge_tail d ends)),
     Nat.le_trans (Nat.le_of_lt hlt) (hwf' opT.dst)⟩
  exact hvalid opT.dst d.elseV hint

/-! ============================================================================
    Part 5: Exact Branch Semantics Preservation (`arm64_if_convert_extend_live_sound`)
    ============================================================================ -/

/-- Reference branching semantics of a two-arm diamond: evaluates ONLY the taken arm. -/
def evalDiamondBranching (d : TwoArmDiamond) (env : VReg → Int) : Int :=
  if evalCondDirect (env d.cmpLhs) (env d.cmpRhs) d.cond then
    evalIrArm env d.thenOps d.thenV
  else
    evalIrArm env d.elseOps d.elseV

/-- Lowered branchless ARM64 `CSEL` sequence for a two-arm diamond
    (mirrors `arm64_lower_if_conv_site` in `zed/backend/arm64_full/if_convert.zed:464-471`). -/
def lowerDiamondIfConv (d : TwoArmDiamond) (alloc : VReg → PhysReg) : List Arm64Inst :=
  lowerIrArm alloc d.thenOps ++
  lowerIrArm alloc d.elseOps ++
  [Arm64Inst.cmpReg (alloc d.cmpLhs) (alloc d.cmpRhs),
   Arm64Inst.csel d.dstReg (alloc d.thenV) (alloc d.elseV) d.cond]

/-- `execInst` on `lowerIrOp alloc op` preserves any register `r ≠ alloc op.dst`. -/
theorem execInst_lowerIrOp_other
    (alloc : VReg → PhysReg) (op : PureIrOp) (st : Arm64State) (r : PhysReg)
    (hne : r ≠ alloc op.dst) :
    (execInst st (lowerIrOp alloc op)).regs r = st.regs r := by
  cases op <;> simp [PureIrOp.dst] at hne <;> simp [lowerIrOp, execInst, writeReg, hne]

/-- `evalIrOp` preserves any vreg `v ≠ op.dst`. -/
theorem evalIrOp_other (env : VReg → Int) (op : PureIrOp) (v : VReg) (hne : v ≠ op.dst) :
    evalIrOp env op v = env v := by
  cases op <;> simp [PureIrOp.dst] at hne <;> simp [evalIrOp, hne]

/-- Executing `lowerIrArm` leaves any physical register untouched if no op writes to it. -/
theorem execProg_lowerIrArm_preserves_unwritten
    (alloc : VReg → PhysReg) (ops : List PureIrOp) (st : Arm64State) (r : PhysReg)
    (hdisj : ∀ op ∈ ops, alloc op.dst ≠ r) :
    (execProg (lowerIrArm alloc ops) st).regs r = st.regs r := by
  induction ops generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      have hhd : alloc hd.dst ≠ r := hdisj hd (List.mem_cons_self ..)
      have htl : ∀ op ∈ tl, alloc op.dst ≠ r := fun op hop => hdisj op (List.mem_cons_of_mem _ hop)
      change (execProg (lowerIrArm alloc tl) (execInst st (lowerIrOp alloc hd))).regs r = st.regs r
      rw [ih (execInst st (lowerIrOp alloc hd)) htl]
      exact execInst_lowerIrOp_other alloc hd st r (Ne.symm hhd)

/-- Evaluating a single `PureIrOp` into `regs` matches `evalIrOp` on its destination whenever
    `st.regs (alloc u) = env u` for all `u ∈ op.reads`. -/
theorem execInst_lowerIrOp_dst
    (alloc : VReg → PhysReg) (op : PureIrOp) (env : VReg → Int) (st : Arm64State)
    (hreads : ∀ u ∈ op.reads, st.regs (alloc u) = env u) :
    (execInst st (lowerIrOp alloc op)).regs (alloc op.dst) = evalIrOp env op op.dst := by
  cases op with
  | constI64 d imm =>
      simp [lowerIrOp, execInst, evalIrOp, PureIrOp.dst, writeReg]
  | mov d a0 =>
      have h0 := hreads a0 (by simp [PureIrOp.reads])
      simp [lowerIrOp, execInst, evalIrOp, PureIrOp.dst, writeReg, h0]
  | add d a0 a1 =>
      have h0 := hreads a0 (by simp [PureIrOp.reads])
      have h1 := hreads a1 (by simp [PureIrOp.reads])
      simp [lowerIrOp, execInst, evalIrOp, PureIrOp.dst, writeReg, h0, h1]
  | sub d a0 a1 =>
      have h0 := hreads a0 (by simp [PureIrOp.reads])
      have h1 := hreads a1 (by simp [PureIrOp.reads])
      simp [lowerIrOp, execInst, evalIrOp, PureIrOp.dst, writeReg, h0, h1]
  | mul d a0 a1 =>
      have h0 := hreads a0 (by simp [PureIrOp.reads])
      have h1 := hreads a1 (by simp [PureIrOp.reads])
      simp [lowerIrOp, execInst, evalIrOp, PureIrOp.dst, writeReg, h0, h1]
  | neg d a0 =>
      have h0 := hreads a0 (by simp [PureIrOp.reads])
      simp [lowerIrOp, execInst, evalIrOp, PureIrOp.dst, writeReg, h0]

/-- Register-file simulation invariant at frontier `cur` over `Known` vregs:
    every vreg `v` in `Known` that is still live at or beyond `cur` (`cur ≤ ends v`)
    holds `env v` in its allocated physical register `alloc v`. -/
def RegsSim (ends : LiveMap) (alloc : VReg → PhysReg) (Known : VReg → Prop) (cur : Pos)
    (env : VReg → Int) (st : Arm64State) : Prop :=
  ∀ v : VReg, Known v → cur ≤ ends v → st.regs (alloc v) = env v

/-- Forward simulation of a pure SSA arm slice under `ValidRegAlloc`:
    starting from `RegsSim ends alloc Known cur env st`, executing `lowerIrArm alloc ops`
    preserves `RegsSim` at `endPos` for every vreg in `ArmKnownAfter Known ops`. -/
theorem execProg_lowerIrArm_sim
    (ends : LiveMap) (alloc : VReg → PhysReg)
    (hwf : WFEnds ends) (hvalid : ValidRegAlloc ends alloc)
    (ops : List PureIrOp) (Known : VReg → Prop) (cur endPos : Pos)
    (env : VReg → Int) (st : Arm64State)
    (hcur_le : cur ≤ endPos)
    (hknown_lt : ∀ v, Known v → v < cur)
    (hdst_bounds : ∀ op ∈ ops, cur ≤ op.dst ∧ op.dst < endPos)
    (hord : ops.Pairwise (fun a b => a.dst < b.dst))
    (hreads_from : ArmReadsFrom Known ops)
    (hreads_live : ∀ op ∈ ops, ∀ u ∈ op.reads, op.dst ≤ ends u)
    (hsim : RegsSim ends alloc Known cur env st) :
    RegsSim ends alloc (ArmKnownAfter Known ops) endPos
      (evalIrArm env ops) (execProg (lowerIrArm alloc ops) st) := by
  induction ops generalizing Known cur env st with
  | nil =>
      intro v hv hlive
      rcases hv with hk | ⟨_, hmem, _⟩
      · exact hsim v hk (Nat.le_trans hcur_le hlive)
      · cases hmem
  | cons hd tl ih =>
      have hhd_b := hdst_bounds hd (List.mem_cons_self ..)
      have hord_hd : ∀ op ∈ tl, hd.dst < op.dst := (List.pairwise_cons.mp hord).1
      have hord_tl : tl.Pairwise (fun a b => a.dst < b.dst) := (List.pairwise_cons.mp hord).2
      rcases hreads_from with ⟨hhd_reads, htl_reads⟩
      have hhd_agree : ∀ u ∈ hd.reads, st.regs (alloc u) = env u := by
        intro u hu
        have hku : Known u := hhd_reads u hu
        have hlu : hd.dst ≤ ends u := hreads_live hd (List.mem_cons_self ..) u hu
        exact hsim u hku (Nat.le_trans hhd_b.1 hlu)
      let Known' : VReg → Prop := fun v => Known v ∨ v = hd.dst
      have hsim' : RegsSim ends alloc Known' (hd.dst + 1)
          (evalIrOp env hd) (execInst st (lowerIrOp alloc hd)) := by
        intro v hv hlive
        rcases hv with hk | rfl
        · have hv_lt : v < hd.dst := Nat.lt_of_lt_of_le (hknown_lt v hk) hhd_b.1
          have hne : v ≠ hd.dst := Nat.ne_of_lt hv_lt
          have hlive_hd : hd.dst ≤ ends v := Nat.le_trans (Nat.le_succ hd.dst) hlive
          have hint : interferes ends v hd.dst :=
            ⟨hne, Nat.le_trans (Nat.le_of_lt hv_lt) (hwf hd.dst), hlive_hd⟩
          have hreg_ne : alloc v ≠ alloc hd.dst := hvalid v hd.dst hint
          rw [execInst_lowerIrOp_other alloc hd st (alloc v) hreg_ne,
              evalIrOp_other env hd v hne]
          exact hsim v hk (Nat.le_trans hhd_b.1 hlive_hd)
        · exact execInst_lowerIrOp_dst alloc hd env st hhd_agree
      have htl_sim : RegsSim ends alloc (ArmKnownAfter Known' tl) endPos
          (evalIrArm (evalIrOp env hd) tl)
          (execProg (lowerIrArm alloc tl) (execInst st (lowerIrOp alloc hd))) := by
        apply ih Known' (hd.dst + 1) (evalIrOp env hd) (execInst st (lowerIrOp alloc hd))
        · exact Nat.succ_le_of_lt hhd_b.2
        · intro v hv
          rcases hv with hk | rfl
          · exact Nat.lt_trans (Nat.lt_of_lt_of_le (hknown_lt v hk) hhd_b.1) (Nat.lt_succ_self _)
          · exact Nat.lt_succ_self _
        · intro op hop
          have hb := hdst_bounds op (List.mem_cons_of_mem _ hop)
          have hlt := hord_hd op hop
          exact ⟨Nat.succ_le_of_lt hlt, hb.2⟩
        · exact hord_tl
        · exact htl_reads
        · intro op hop; exact hreads_live op (List.mem_cons_of_mem _ hop)
        · exact hsim'
      intro v hv hlive
      change (execProg (lowerIrArm alloc tl) (execInst st (lowerIrOp alloc hd))).regs (alloc v) =
        evalIrArm (evalIrOp env hd) tl v
      apply htl_sim v _ hlive
      rcases hv with hk | ⟨op, hop, hdst⟩
      · exact Or.inl (Or.inl hk)
      · rcases List.mem_cons.mp hop with rfl | htl
        · exact Or.inl (Or.inr hdst.symm)
        · exact Or.inr ⟨op, htl, hdst⟩

/-- **Core Theorem 3 (Main Soundness Theorem)**:
    For ANY well-formed pure two-arm diamond `d`, baseline SSA liveness `ends`, and ANY
    valid register allocation `alloc` over `extendIfConvLive d ends`, executing the lowered
    branchless ARM64 `CSEL` sequence (`then_arm ; else_arm ; cmp ; csel rd, r_then, r_else, cond`)
    produces in `rd` the EXACT same value as the original branching diamond! -/
theorem arm64_if_convert_extend_live_sound
    (d : TwoArmDiamond) (ends : LiveMap) (alloc : VReg → PhysReg)
    (env : VReg → Int) (st : Arm64State)
    (hd : DiamondWF d)
    (hwf : WFEnds ends)
    (hlive : SsaDiamondLive d ends)
    (hvalid : ValidRegAlloc (extendIfConvLive d ends) alloc)
    (hinit : ∀ v : VReg, v < d.ti → st.regs (alloc v) = env v) :
    (execProg (lowerDiamondIfConv d alloc) st).regs d.dstReg =
      evalDiamondBranching d env := by
  let ends' := extendIfConvLive d ends
  have hwf' : WFEnds ends' := extendIfConvLive_preserves_wf (d := d) hwf
  have hmono : ∀ x, ends x ≤ ends' x := extendIfConvLive_ge_orig d ends
  -- Step 1: Simulate `thenOps` from `st` -> `st1`.
  let st1 := execProg (lowerIrArm alloc d.thenOps) st
  have hsim_then : RegsSim ends' alloc (ArmKnownAfter (fun v => v < d.ti) d.thenOps) d.thenEnd
      (evalIrArm env d.thenOps) st1 := by
    apply execProg_lowerIrArm_sim ends' alloc hwf' hvalid d.thenOps
      (fun v => v < d.ti) d.thenStart d.thenEnd env st
    · exact hd.thenStart_le_end
    · intro v hv; exact Nat.lt_trans hv hd.ti_lt_thenStart
    · exact hd.thenOps_dst_in
    · exact hd.thenOps_ordered
    · exact hd.thenOps_reads_wf
    · intro op hop u hu; exact Nat.le_trans (hlive.then_uses_live op hop u hu) (hmono u)
    · intro v hv _; exact hinit v hv
  -- Extract `st1.regs (alloc d.thenV) = evalIrArm env d.thenOps d.thenV`.
  have hst1_thenV : st1.regs (alloc d.thenV) = evalIrArm env d.thenOps d.thenV := by
    apply hsim_then d.thenV hd.thenV_known
    exact Nat.le_trans (diamondTail_ge_thenEnd d) (extendIfConvLive_thenV_ge_tail d ends)
  -- Step 2: Show `st1` still agrees with `env` on every pre-branch vreg live through `elseStart`.
  have hst1_pre_else : RegsSim ends' alloc (fun v => v < d.ti) d.elseStart env st1 := by
    intro v hv hlive_v
    have hdisj_then : ∀ op ∈ d.thenOps, alloc op.dst ≠ alloc v := by
      intro op hop
      have hdst := hd.thenOps_dst_in op hop
      have hlt : v < op.dst := Nat.lt_of_lt_of_le (Nat.lt_trans hv hd.ti_lt_thenStart) hdst.1
      have hle_es : op.dst ≤ d.elseStart :=
        Nat.le_of_lt (Nat.lt_trans hdst.2 hd.thenEnd_lt_else)
      have hint : interferes ends' op.dst v :=
        ⟨Nat.ne_of_gt hlt, Nat.le_trans hle_es hlive_v, Nat.le_trans (Nat.le_of_lt hlt) (hwf' op.dst)⟩
      exact hvalid op.dst v hint
    rw [execProg_lowerIrArm_preserves_unwritten alloc d.thenOps st (alloc v) hdisj_then]
    exact hinit v hv
  -- Step 3: Simulate `elseOps` from `st1` -> `st2`.
  let st2 := execProg (lowerIrArm alloc d.elseOps) st1
  have hsim_else : RegsSim ends' alloc (ArmKnownAfter (fun v => v < d.ti) d.elseOps) d.elseEnd
      (evalIrArm env d.elseOps) st2 := by
    apply execProg_lowerIrArm_sim ends' alloc hwf' hvalid d.elseOps
      (fun v => v < d.ti) d.elseStart d.elseEnd env st1
    · exact hd.elseStart_le_end
    · intro v hv
      have hti_lt_es : d.ti < d.elseStart :=
        Nat.lt_trans (Nat.lt_of_lt_of_le hd.ti_lt_thenStart hd.thenStart_le_end) hd.thenEnd_lt_else
      exact Nat.lt_trans hv hti_lt_es
    · exact hd.elseOps_dst_in
    · exact hd.elseOps_ordered
    · exact hd.elseOps_reads_wf
    · intro op hop u hu; exact Nat.le_trans (hlive.else_uses_live op hop u hu) (hmono u)
    · exact hst1_pre_else
  -- Extract `st2.regs (alloc d.elseV) = evalIrArm env d.elseOps d.elseV`.
  have hst2_elseV : st2.regs (alloc d.elseV) = evalIrArm env d.elseOps d.elseV := by
    apply hsim_else d.elseV hd.elseV_known
    exact Nat.le_trans (diamondTail_ge_elseEnd d) (extendIfConvLive_elseV_ge_tail d ends)
  -- Step 4: `elseOps` does NOT clobber `alloc d.thenV`!
  have hst2_thenV : st2.regs (alloc d.thenV) = evalIrArm env d.thenOps d.thenV := by
    have hdisj : ∀ op ∈ d.elseOps, alloc op.dst ≠ alloc d.thenV :=
      fun op hop => extendIfConvLive_thenV_disjoint_from_elseDefs hd hwf hvalid hop
    rw [execProg_lowerIrArm_preserves_unwritten alloc d.elseOps st1 (alloc d.thenV) hdisj]
    exact hst1_thenV
  -- Step 5: Neither `thenOps` nor `elseOps` clobbers `alloc d.cmpLhs` or `alloc d.cmpRhs`!
  have hst2_cmpLhs : st2.regs (alloc d.cmpLhs) = env d.cmpLhs := by
    have hdisj_e : ∀ op ∈ d.elseOps, alloc op.dst ≠ alloc d.cmpLhs :=
      fun op hop => extendIfConvLive_cmpLhs_disjoint_from_armDefs hd hwf hvalid
        (List.mem_append_right _ hop)
    have hdisj_t : ∀ op ∈ d.thenOps, alloc op.dst ≠ alloc d.cmpLhs :=
      fun op hop => extendIfConvLive_cmpLhs_disjoint_from_armDefs hd hwf hvalid
        (List.mem_append_left _ hop)
    rw [execProg_lowerIrArm_preserves_unwritten alloc d.elseOps st1 (alloc d.cmpLhs) hdisj_e,
        execProg_lowerIrArm_preserves_unwritten alloc d.thenOps st (alloc d.cmpLhs) hdisj_t]
    exact hinit d.cmpLhs hd.cmpLhs_lt_ti
  have hst2_cmpRhs : st2.regs (alloc d.cmpRhs) = env d.cmpRhs := by
    have hdisj_e : ∀ op ∈ d.elseOps, alloc op.dst ≠ alloc d.cmpRhs :=
      fun op hop => extendIfConvLive_cmpRhs_disjoint_from_armDefs hd hwf hvalid
        (List.mem_append_right _ hop)
    have hdisj_t : ∀ op ∈ d.thenOps, alloc op.dst ≠ alloc d.cmpRhs :=
      fun op hop => extendIfConvLive_cmpRhs_disjoint_from_armDefs hd hwf hvalid
        (List.mem_append_left _ hop)
    rw [execProg_lowerIrArm_preserves_unwritten alloc d.elseOps st1 (alloc d.cmpRhs) hdisj_e,
        execProg_lowerIrArm_preserves_unwritten alloc d.thenOps st (alloc d.cmpRhs) hdisj_t]
    exact hinit d.cmpRhs hd.cmpRhs_lt_ti
  -- Step 6: Execute `CMP` + `CSEL` and match `evalDiamondBranching`.
  unfold lowerDiamondIfConv evalDiamondBranching
  rw [execProg_append, execProg_append]
  change (execProg
    [Arm64Inst.cmpReg (alloc d.cmpLhs) (alloc d.cmpRhs),
     Arm64Inst.csel d.dstReg (alloc d.thenV) (alloc d.elseV) d.cond] st2).regs d.dstReg = _
  simp only [execProg_cons, execProg_nil, execInst_csel_rd, execInst_cmpReg_preserves_regs]
  have hflags : (execInst st2 (.cmpReg (alloc d.cmpLhs) (alloc d.cmpRhs))).flags =
      cmpSigned (env d.cmpLhs) (env d.cmpRhs) := by
    simp [execInst, hst2_cmpLhs, hst2_cmpRhs]
  rw [hflags, evalCond_cmpSigned_eq, hst2_thenV, hst2_elseV]

/-- Corollary for 2-target parallel phi `CSEL` (`arm64_lower_if_conv_site` lines 472–477):
    when `csel dstX, r_thenX, r_elseX, cond` is followed by `csel dstY, r_thenY, r_elseY, cond`
    with `dstX ≠ dstY` and `dstX` disjoint from `{r_thenY, r_elseY}` (e.g. `dstX = x8`, `dstY = x16`),
    `NZCV` flags are preserved across the first `CSEL` and both targets receive exact branch values. -/
theorem arm64_if_convert_2target_csel_sound
    (st : Arm64State) (lhs rhs : Int) (cond : Arm64Cond)
    (dstX dstY rThenX rElseX rThenY rElseY : PhysReg)
    (hflags : st.flags = cmpSigned lhs rhs)
    (hdst_ne : dstX ≠ dstY)
    (hx_not_ty : dstX ≠ rThenY)
    (hx_not_ey : dstX ≠ rElseY) :
    let st' := execProg
      [Arm64Inst.csel dstX rThenX rElseX cond,
       Arm64Inst.csel dstY rThenY rElseY cond] st
    st'.regs dstX = (if evalCondDirect lhs rhs cond then st.regs rThenX else st.regs rElseX) ∧
    st'.regs dstY = (if evalCondDirect lhs rhs cond then st.regs rThenY else st.regs rElseY) := by
  dsimp only
  simp only [execProg_cons, execProg_nil]
  have h1 := execInst_csel_rd st dstX rThenX rElseX cond
  have h1_flags : (execInst st (.csel dstX rThenX rElseX cond)).flags = cmpSigned lhs rhs := by
    rw [execInst_csel_preserves_flags, hflags]
  have h1_ty : (execInst st (.csel dstX rThenX rElseX cond)).regs rThenY = st.regs rThenY :=
    execInst_csel_other st dstX rThenX rElseX rThenY cond (Ne.symm hx_not_ty)
  have h1_ey : (execInst st (.csel dstX rThenX rElseX cond)).regs rElseY = st.regs rElseY :=
    execInst_csel_other st dstX rThenX rElseX rElseY cond (Ne.symm hx_not_ey)
  constructor
  · rw [execInst_csel_other _ dstY rThenY rElseY dstX cond hdst_ne, h1, hflags, evalCond_cmpSigned_eq]
  · rw [execInst_csel_rd, h1_flags, evalCond_cmpSigned_eq, h1_ty, h1_ey]

/-! ============================================================================
    Part 6: Explicit Counterexample Without `extend_if_conv_live` (`abs_diff(a, b)`)
    ============================================================================ -/

/-- Mathematical specification of `abs_diff(a, b)`. -/
def absDiffSpec (a b : Int) : Int :=
  if a < b then b - a else a - b

/-- Concrete two-arm diamond for `abs_diff(a, b)` matching P0-3 (`ev_e2dbd82c`):
    - `v0 = a`, `v1 = b`, `v2 = cmp_lt v0, v1`, `ti = 3` (`br_if v2, then_blk, else_blk`)
    - `then_blk` `[4..5]`: `v4 = sub v1, v0` (`b - a`), `jmp join(v4)` at pos `5`
    - `else_blk` `[6..7]`: `v6 = sub v0, v1` (`a - b`), `jmp join(v6)` at pos `7`
    - `dstReg = 8` (`x8`). -/
def absDiffDiamond : TwoArmDiamond :=
  { ti        := 3
  , cmpLhs    := 0
  , cmpRhs    := 1
  , cond      := .lt
  , thenStart := 4
  , thenEnd   := 5
  , thenOps   := [.sub 4 1 0]
  , thenV     := 4
  , elseStart := 6
  , elseEnd   := 7
  , elseOps   := [.sub 6 0 1]
  , elseV     := 6
  , dstReg    := 8 }

/-- `absDiffDiamond` is a well-formed two-arm diamond. -/
theorem absDiffDiamond_wf : DiamondWF absDiffDiamond := by
  refine
    { cmpLhs_lt_ti     := by decide
    , cmpRhs_lt_ti     := by decide
    , ti_lt_thenStart  := by decide
    , thenStart_le_end := by decide
    , thenEnd_lt_else  := by decide
    , elseStart_le_end := by decide
    , thenOps_dst_in   := by
        intro op hop
        simp [absDiffDiamond] at hop
        subst hop
        decide
    , elseOps_dst_in   := by
        intro op hop
        simp [absDiffDiamond] at hop
        subst hop
        decide
    , thenOps_ordered  := by simp [absDiffDiamond]
    , elseOps_ordered  := by simp [absDiffDiamond]
    , thenOps_reads_wf := by
        simp [absDiffDiamond, ArmReadsFrom, PureIrOp.reads]
    , elseOps_reads_wf := by
        simp [absDiffDiamond, ArmReadsFrom, PureIrOp.reads]
    , thenV_known      := by
        exact Or.inr ⟨.sub 4 1 0, by simp [absDiffDiamond], rfl⟩
    , elseV_known      := by
        exact Or.inr ⟨.sub 6 0 1, by simp [absDiffDiamond], rfl⟩ }

/-- The reference branching semantics of `absDiffDiamond` equals `absDiffSpec a b`. -/
theorem absDiffDiamond_branching_eq_spec (env : VReg → Int) :
    evalDiamondBranching absDiffDiamond env = absDiffSpec (env 0) (env 1) := by
  simp only [evalDiamondBranching, absDiffDiamond, evalCondDirect, evalIrArm, evalIrOp,
             absDiffSpec, List.foldl_cons, List.foldl_nil, ↓reduceIte]
  by_cases h : env 0 < env 1 <;> simp [h]

/-- Baseline SSA live-interval end map on `absDiffDiamond` WITHOUT `extend_if_conv_live`:
    - `v0 (a)` live through `6` (`sub 6 0 1`)
    - `v1 (b)` live through `6` (`sub 6 0 1`)
    - `v4 (then_v)` live ONLY through `5` (`jmp join(v4)`)
    - `v6 (else_v)` live ONLY through `7` (`jmp join(v6)`). -/
def absDiffUnextendedEnds (v : VReg) : Pos :=
  if v = 0 then 6
  else if v = 1 then 6
  else if v = 2 then 3
  else if v = 3 then 3
  else if v = 4 then 5
  else if v = 5 then 5
  else if v = 6 then 7
  else if v = 7 then 7
  else v

theorem absDiffUnextendedEnds_wf : WFEnds absDiffUnextendedEnds := by
  intro v
  dsimp only [absDiffUnextendedEnds, VReg, Pos] at *
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem absDiffUnextendedEnds_ssaLive : SsaDiamondLive absDiffDiamond absDiffUnextendedEnds := by
  refine
    { then_uses_live := by
        intro op hop u hu
        simp [absDiffDiamond] at hop
        subst hop
        simp [PureIrOp.reads] at hu
        rcases hu with rfl | rfl <;> decide
    , else_uses_live := by
        intro op hop u hu
        simp [absDiffDiamond] at hop
        subst hop
        simp [PureIrOp.reads] at hu
        rcases hu with rfl | rfl <;> decide
    , thenV_live  := by decide
    , elseV_live  := by decide
    , cmpLhs_live := by decide
    , cmpRhs_live := by decide }

/-- Without `extend_if_conv_live`, `then_v = 4` (`[4, 5]`) and `else_v = 6` (`[6, 7]`)
    do NOT interfere! -/
theorem absDiffUnextended_no_interference :
    ¬ interferes absDiffUnextendedEnds 4 6 := by
  intro ⟨_, _, hle⟩
  simp [absDiffUnextendedEnds] at hle

/-- Buggy register allocation produced without `extend_if_conv_live` (P0-3 `ev_e2dbd82c`):
    `a ↦ x0`, `b ↦ x1`, and BOTH `then_v (4) ↦ x11` AND `else_v (6) ↦ x11` (`r_then = r_else`)! -/
def absDiffBuggyAlloc (v : VReg) : PhysReg :=
  if v = 0 then 0
  else if v = 1 then 1
  else if v = 4 then 11
  else if v = 6 then 11
  else v + 20

/-- `absDiffBuggyAlloc` (`r_then = r_else = x11`) is a completely VALID linear-scan
    allocation under the unextended live intervals `absDiffUnextendedEnds`! -/
private theorem absDiffBuggyAlloc_eq_cases {u v : VReg}
    (heq : absDiffBuggyAlloc u = absDiffBuggyAlloc v) :
    u = v ∨ (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) := by
  unfold absDiffBuggyAlloc at heq
  by_cases hu0 : u = 0
  · subst hu0; simp at heq
    by_cases hv0 : v = 0; · exact Or.inl hv0.symm
    by_cases hv1 : v = 1; · subst hv1; simp at heq
    by_cases hv4 : v = 4; · subst hv4; simp at heq
    by_cases hv6 : v = 6; · subst hv6; simp at heq
    simp [hv0, hv1, hv4, hv6] at heq
  · by_cases hu1 : u = 1
    · subst hu1; simp at heq
      by_cases hv0 : v = 0; · subst hv0; simp at heq
      by_cases hv1 : v = 1; · exact Or.inl hv1.symm
      by_cases hv4 : v = 4; · subst hv4; simp at heq
      by_cases hv6 : v = 6; · subst hv6; simp at heq
      simp [hv0, hv1, hv4, hv6] at heq
    · by_cases hu4 : u = 4
      · subst hu4; simp at heq
        by_cases hv0 : v = 0; · subst hv0; simp at heq
        by_cases hv1 : v = 1; · subst hv1; simp at heq
        by_cases hv4 : v = 4; · exact Or.inl hv4.symm
        by_cases hv6 : v = 6; · exact Or.inr (Or.inl ⟨rfl, hv6⟩)
        simp [hv0, hv1, hv4, hv6] at heq
      · by_cases hu6 : u = 6
        · subst hu6; simp at heq
          by_cases hv0 : v = 0; · subst hv0; simp at heq
          by_cases hv1 : v = 1; · subst hv1; simp at heq
          by_cases hv4 : v = 4; · exact Or.inr (Or.inr ⟨rfl, hv4⟩)
          by_cases hv6 : v = 6; · exact Or.inl hv6.symm
          simp [hv0, hv1, hv4, hv6] at heq
        · simp [hu0, hu1, hu4, hu6] at heq
          by_cases hv0 : v = 0; · subst hv0; simp at heq
          by_cases hv1 : v = 1; · subst hv1; simp at heq
          by_cases hv4 : v = 4; · subst hv4; simp at heq
          by_cases hv6 : v = 6; · subst hv6; simp at heq
          simp [hv0, hv1, hv4, hv6] at heq
          exact Or.inl (by omega)

theorem absDiffBuggyAlloc_valid_without_extend :
    ValidRegAlloc absDiffUnextendedEnds absDiffBuggyAlloc := by
  apply linearScanReuseOk_implies_validRegAlloc
  intro u v hlt heq
  rcases absDiffBuggyAlloc_eq_cases heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hlt (Nat.lt_irrefl _)
  · decide
  · exact absurd hlt (by decide)

/-- Initial ARM64 machine state carrying arguments `a` in `x0` and `b` in `x1`. -/
def absDiffInitState (a b : Int) : Arm64State :=
  { regs  := fun r => if r = 0 then a else if r = 1 then b else 0
  , flags := NZCV.zero }

/-- **P0-3 Silent Miscompilation Theorem**:
    Without `extend_if_conv_live`, `absDiffBuggyAlloc` (`r_then = r_else = x11`) emits
    `sub x11, x1, x0 ; sub x11, x0, x1 ; cmp x0, x1 ; csel x8, x11, x11, lt`,
    which ALWAYS returns `a - b` regardless of `a < b` (reproducing Ghidra's
    `return param_1 - param_2;`)! -/
theorem absDiff_without_extend_always_a_sub_b (a b : Int) :
    (execProg (lowerDiamondIfConv absDiffDiamond absDiffBuggyAlloc)
      (absDiffInitState a b)).regs absDiffDiamond.dstReg = a - b := by
  simp [lowerDiamondIfConv, absDiffDiamond, lowerIrArm, lowerIrOp, absDiffBuggyAlloc,
        execProg, execInst, writeReg, absDiffInitState]

/-- **Explicit Counterexample Theorem (`a = 3, b = 10`)**:
    Without `extend_if_conv_live`, there exists a valid register allocation with
    `r_then = r_else = x11` for which the lowered `CSEL` sequence returns `-7`,
    breaking `abs_diff(3, 10) = 7`. -/
theorem absDiff_without_extend_breaks_spec :
    ∃ (alloc : VReg → PhysReg) (a b : Int),
      ValidRegAlloc absDiffUnextendedEnds alloc ∧
      alloc absDiffDiamond.thenV = alloc absDiffDiamond.elseV ∧
      (execProg (lowerDiamondIfConv absDiffDiamond alloc) (absDiffInitState a b)).regs
        absDiffDiamond.dstReg ≠ absDiffSpec a b := by
  refine ⟨absDiffBuggyAlloc, 3, 10, absDiffBuggyAlloc_valid_without_extend, rfl, ?_⟩
  rw [absDiff_without_extend_always_a_sub_b]
  decide

/-- Stronger universal counterexample: without `extend_if_conv_live`, the lowered `CSEL`
    sequence breaks `abs_diff(a, b)` for EVERY pair `(a, b)` with `a < b`. -/
theorem absDiff_without_extend_fails_for_all_lt (a b : Int) (hlt : a < b) :
    (execProg (lowerDiamondIfConv absDiffDiamond absDiffBuggyAlloc)
      (absDiffInitState a b)).regs absDiffDiamond.dstReg ≠ absDiffSpec a b := by
  rw [absDiff_without_extend_always_a_sub_b]
  simp only [absDiffSpec, hlt, ↓reduceIte]
  omega

/-- **Contrast Theorem 1**: With `extend_if_conv_live`, `then_v = 4` and `else_v = 6`
    interfere, so `absDiffBuggyAlloc` (`x11`/`x11`) is REJECTED by register allocation. -/
theorem absDiff_with_extend_rejects_buggy_alloc :
    interferes (extendIfConvLive absDiffDiamond absDiffUnextendedEnds) 4 6 ∧
    ¬ ValidRegAlloc (extendIfConvLive absDiffDiamond absDiffUnextendedEnds) absDiffBuggyAlloc := by
  have hint : interferes (extendIfConvLive absDiffDiamond absDiffUnextendedEnds) 4 6 :=
    extendIfConvLive_guarantees_interferes absDiffDiamond_wf absDiffUnextendedEnds (by decide)
  refine ⟨hint, ?_⟩
  intro hvalid
  exact hvalid 4 6 hint rfl

/-- Fixed register allocation permitted under `extend_if_conv_live`:
    `a ↦ x0`, `b ↦ x1`, `then_v (4) ↦ x11`, `else_v (6) ↦ x12` (`r_then ≠ r_else`). -/
def absDiffFixedAlloc (v : VReg) : PhysReg :=
  if v = 0 then 0
  else if v = 1 then 1
  else if v = 4 then 11
  else if v = 6 then 12
  else v + 20

private theorem absDiffFixedAlloc_inj {u v : VReg}
    (heq : absDiffFixedAlloc u = absDiffFixedAlloc v) : u = v := by
  unfold absDiffFixedAlloc at heq
  by_cases hu0 : u = 0
  · subst hu0; simp at heq
    by_cases hv0 : v = 0; · exact hv0.symm
    by_cases hv1 : v = 1; · subst hv1; simp at heq
    by_cases hv4 : v = 4; · subst hv4; simp at heq
    by_cases hv6 : v = 6; · subst hv6; simp at heq
    simp [hv0, hv1, hv4, hv6] at heq
  · by_cases hu1 : u = 1
    · subst hu1; simp at heq
      by_cases hv0 : v = 0; · subst hv0; simp at heq
      by_cases hv1 : v = 1; · exact hv1.symm
      by_cases hv4 : v = 4; · subst hv4; simp at heq
      by_cases hv6 : v = 6; · subst hv6; simp at heq
      simp [hv0, hv1, hv4, hv6] at heq
    · by_cases hu4 : u = 4
      · subst hu4; simp at heq
        by_cases hv0 : v = 0; · subst hv0; simp at heq
        by_cases hv1 : v = 1; · subst hv1; simp at heq
        by_cases hv4 : v = 4; · exact hv4.symm
        by_cases hv6 : v = 6; · subst hv6; simp at heq
        simp [hv0, hv1, hv4, hv6] at heq
      · by_cases hu6 : u = 6
        · subst hu6; simp at heq
          by_cases hv0 : v = 0; · subst hv0; simp at heq
          by_cases hv1 : v = 1; · subst hv1; simp at heq
          by_cases hv4 : v = 4; · subst hv4; simp at heq
          by_cases hv6 : v = 6; · exact hv6.symm
          simp [hv0, hv1, hv4, hv6] at heq
        · simp [hu0, hu1, hu4, hu6] at heq
          by_cases hv0 : v = 0; · subst hv0; simp at heq
          by_cases hv1 : v = 1; · subst hv1; simp at heq
          by_cases hv4 : v = 4; · subst hv4; simp at heq
          by_cases hv6 : v = 6; · subst hv6; simp at heq
          simp [hv0, hv1, hv4, hv6] at heq
          exact heq

theorem absDiffFixedAlloc_valid_with_extend :
    ValidRegAlloc (extendIfConvLive absDiffDiamond absDiffUnextendedEnds) absDiffFixedAlloc := by
  intro u v hint heq
  exact hint.1 (absDiffFixedAlloc_inj heq)

/-- **Contrast Theorem 2**: With `extend_if_conv_live`, ANY valid register allocation
    (instantiated here with `absDiffFixedAlloc`, `x11` and `x12`) preserves exact
    `abs_diff(a, b)` semantics for all `a, b : Int`! -/
theorem absDiff_with_extend_sound (a b : Int) :
    (execProg (lowerDiamondIfConv absDiffDiamond absDiffFixedAlloc)
      (absDiffInitState a b)).regs absDiffDiamond.dstReg = absDiffSpec a b := by
  let env : VReg → Int := fun v => if v = 0 then a else if v = 1 then b else 0
  have hmain := arm64_if_convert_extend_live_sound
    absDiffDiamond absDiffUnextendedEnds absDiffFixedAlloc env (absDiffInitState a b)
    absDiffDiamond_wf absDiffUnextendedEnds_wf absDiffUnextendedEnds_ssaLive
    absDiffFixedAlloc_valid_with_extend
    (by
      intro v hv
      match v with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 n)))
  rw [hmain, absDiffDiamond_branching_eq_spec]
  simp [env]

end ZedVerify.Arm64IfConvExtendLiveSound

/-! ============================================================================
    Part 7: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.Arm64IfConvExtendLiveSound.extendIfConvLive_guarantees_interferes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Arm64IfConvExtendLiveSound.extendIfConvLive_guarantees_interferes

/--
info: 'ZedVerify.Arm64IfConvExtendLiveSound.extendIfConvLive_forces_distinct_regs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Arm64IfConvExtendLiveSound.extendIfConvLive_forces_distinct_regs

/--
info: 'ZedVerify.Arm64IfConvExtendLiveSound.arm64_if_convert_extend_live_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Arm64IfConvExtendLiveSound.arm64_if_convert_extend_live_sound

/--
info: 'ZedVerify.Arm64IfConvExtendLiveSound.arm64_if_convert_2target_csel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Arm64IfConvExtendLiveSound.arm64_if_convert_2target_csel_sound

/--
info: 'ZedVerify.Arm64IfConvExtendLiveSound.absDiff_without_extend_breaks_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Arm64IfConvExtendLiveSound.absDiff_without_extend_breaks_spec

/--
info: 'ZedVerify.Arm64IfConvExtendLiveSound.absDiff_with_extend_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Arm64IfConvExtendLiveSound.absDiff_with_extend_sound
