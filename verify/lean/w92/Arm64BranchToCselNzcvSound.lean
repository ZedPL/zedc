/-
  Zero-Trust Lean 4 Formal Soundness Proofs:
  ARM64 Diamond-Branch -> CSEL / CSINC / CSINV If-Conversion
  (NZCV Flag Preservation, Condition Inversion, Trap-Free Speculation,
   Compositional Downstream Flag-Consumer Equivalence, and Negative Counterexamples)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w92/Arm64BranchToCselNzcvSound.lean
  Mirrors:
    - `zed/backend/arm64_full/arm64_opt_branch_csel.zed`
      (`try_word_2arm_diamond`, `try_word_1arm_diamond`, `@cryptosafe` skip, target barriers)
    - `zed/backend/arm64_full/arm64_opt_branch_csel_helpers.zed`
      (`arm64_invert_cond`, `arm64_match_diamond_arm_word`, `arm64_fuse_diamond_arms`,
       `arm64_word_reads_nzcv`, `arm64_encode_csel_zr`, `arm64_encode_csinc_zr`,
       `arm64_encode_csinv`)
    - `zed/backend/arm64_full/arm64_neon_ldpstp_csel_opt.zed`
      (`try_fuse_csel_diamond`: `B.cond +12; MOV Xd, Xtrue; B +8; MOV Xd, Xfalse`
       -> `CSEL Xd, Xtrue, Xfalse, invert(cond)`)

  Standalone (zero external imports beyond Lean 4 core `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/Arm64BranchToCselNzcvSound.lean
-/

namespace ZedVerify.W92.Arm64BranchToCselNzcvSound

/-! ============================================================================
    Part 1: AArch64 PSTATE NZCV Flags & All 16 Architectural Condition Codes
    ============================================================================ -/

/-- AArch64 PSTATE condition flags `(N, Z, C, V)`. -/
structure Nzcv where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- All 16 AArch64 4-bit condition codes (`0b0000` through `0b1111`). -/
inductive CondCode where
  | eq  -- 0b0000 (0):  Z == 1
  | ne  -- 0b0001 (1):  Z == 0
  | cs  -- 0b0010 (2):  C == 1 (HS)
  | cc  -- 0b0011 (3):  C == 0 (LO)
  | mi  -- 0b0100 (4):  N == 1
  | pl  -- 0b0101 (5):  N == 0
  | vs  -- 0b0110 (6):  V == 1
  | vc  -- 0b0111 (7):  V == 0
  | hi  -- 0b1000 (8):  C == 1 && Z == 0
  | ls  -- 0b1001 (9):  !(C == 1 && Z == 0)
  | ge  -- 0b1010 (10): N == V
  | lt  -- 0b1011 (11): N != V
  | gt  -- 0b1100 (12): Z == 0 && N == V
  | le  -- 0b1101 (13): !(Z == 0 && N == V)
  | al  -- 0b1110 (14): Always (true)
  | nv  -- 0b1111 (15): Architectural NV (also evaluates to true in AArch64!)
  deriving DecidableEq, Repr

/-- Architectural 4-bit encoding of each condition code (`0..=15`). -/
def CondCode.toBit4 : CondCode → Nat
  | .eq => 0
  | .ne => 1
  | .cs => 2
  | .cc => 3
  | .mi => 4
  | .pl => 5
  | .vs => 6
  | .vc => 7
  | .hi => 8
  | .ls => 9
  | .ge => 10
  | .lt => 11
  | .gt => 12
  | .le => 13
  | .al => 14
  | .nv => 15

/-- Exact AArch64 `ConditionHolds(cond)` evaluation on PSTATE `NZCV`. -/
def evalCond : CondCode → Nzcv → Bool
  | .eq, f => f.z
  | .ne, f => !f.z
  | .cs, f => f.c
  | .cc, f => !f.c
  | .mi, f => f.n
  | .pl, f => !f.n
  | .vs, f => f.v
  | .vc, f => !f.v
  | .hi, f => f.c && !f.z
  | .ls, f => !f.c || f.z
  | .ge, f => f.n == f.v
  | .lt, f => f.n != f.v
  | .gt, f => !f.z && (f.n == f.v)
  | .le, f => f.z || (f.n != f.v)
  | .al, _ => true
  | .nv, _ => true

/-- Matches `A64_COND[#max_invertible] = 13`: only `0..=13` invert semantically via bit-0 XOR. -/
def isInvertible (c : CondCode) : Bool :=
  c.toBit4 ≤ 13

/-- Safe architectural condition inversion (`arm64_invert_cond`): rejects `al (14)` and `nv (15)`. -/
def invertCond : CondCode → Option CondCode
  | .eq => some .ne
  | .ne => some .eq
  | .cs => some .cc
  | .cc => some .cs
  | .mi => some .pl
  | .pl => some .mi
  | .vs => some .vc
  | .vc => some .vs
  | .hi => some .ls
  | .ls => some .hi
  | .ge => some .lt
  | .lt => some .ge
  | .gt => some .le
  | .le => some .gt
  | .al => none
  | .nv => none

/-- Unchecked bit-0 XOR inversion (used in negative counterexample for `al`/`nv`). -/
def rawFlipBit0 : CondCode → CondCode
  | .eq => .ne
  | .ne => .eq
  | .cs => .cc
  | .cc => .cs
  | .mi => .pl
  | .pl => .mi
  | .vs => .vc
  | .vc => .vs
  | .hi => .ls
  | .ls => .hi
  | .ge => .lt
  | .lt => .ge
  | .gt => .le
  | .le => .gt
  | .al => .nv
  | .nv => .al

/-- Theorem 1.1: For every invertible condition `c` and every `NZCV` state `f`,
    `invertCond c = some c'` implies `evalCond c' f = !(evalCond c f)`. -/
theorem invertCond_eval_neg (c c' : CondCode) (f : Nzcv)
    (h : invertCond c = some c') :
    evalCond c' f = !(evalCond c f) := by
  cases c <;> cases f <;> simp [invertCond] at h <;> subst h <;>
    rename_i n z cFlag v <;> cases n <;> cases z <;> cases cFlag <;> cases v <;> rfl

/-- Theorem 1.2: `invertCond` succeeds if and only if `isInvertible c = true` (`toBit4 ≤ 13`). -/
theorem invertCond_isSome_iff (c : CondCode) :
    (invertCond c).isSome = isInvertible c := by
  cases c <;> rfl

/-- Theorem 1.3: `invertCond` is an involution on invertible condition codes. -/
theorem invertCond_involutive (c c' : CondCode) (h : invertCond c = some c') :
    invertCond c' = some c := by
  cases c <;> simp [invertCond] at h <;> subst h <;> rfl

/-- Theorem 1.4: On every invertible condition code, `invertCond` matches `bitXor(cond, 1)`. -/
theorem invertCond_bit4_xor (c c' : CondCode) (h : invertCond c = some c') :
    c'.toBit4 = c.toBit4 ^^^ 1 := by
  cases c <;> simp [invertCond] at h <;> subst h <;> decide

/-- Theorem 1.5: `invertCond` rejects `al` and `nv`. -/
theorem invertCond_al_nv_none :
    invertCond .al = none ∧ invertCond .nv = none := by
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 2: AArch64 64-Bit Register File, Memory, Traps & Operational Semantics
    ============================================================================ -/

/-- 64-bit architectural register/memory word. -/
abbrev Word64 := BitVec 64

/-- Architectural 5-bit register index (`0..30` are `X0..X30`; `31` is `XZR`). -/
abbrev RegId := Fin 32

/-- Zero register `XZR` (index 31). -/
def XZR : RegId := ⟨31, by decide⟩

/-- Mirrors `ok_r30(r)`: general-purpose writable register `X0..X30` (excludes `XZR=31`). -/
def isGpr (r : RegId) : Bool :=
  r.val ≤ 30

/-- Hardware/runtime trap classes that cannot be introduced by branchless speculation. -/
inductive TrapKind where
  | divByZero
  | memFault
  | checkedOverflow
  | syscallTrap
  deriving DecidableEq, Repr

/-- Full architectural execution state: 31 GPRs, PSTATE NZCV, byte/word memory, observable trace. -/
structure ExecState where
  regs  : RegId → Word64
  nzcv  : Nzcv
  mem   : Word64 → Option Word64
  trace : List Nat

/-- Architectural read: `XZR` (31) always reads as `0#64`. -/
def ExecState.readReg (s : ExecState) (r : RegId) : Word64 :=
  if r = XZR then 0#64 else s.regs r

/-- Architectural write: writes to `XZR` (31) are discarded. -/
def ExecState.writeReg (s : ExecState) (r : RegId) (v : Word64) : ExecState :=
  if r = XZR then s
  else { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- Read-after-write on the same writable GPR returns the written value. -/
theorem readReg_writeReg_same (s : ExecState) (r : RegId) (v : Word64)
    (hgpr : isGpr r = true) :
    (s.writeReg r v).readReg r = v := by
  have hne : r ≠ XZR := by
    intro h
    rw [h] at hgpr
    exact Bool.false_ne_true hgpr
  simp [ExecState.writeReg, ExecState.readReg, hne]

/-- Read-after-write on a distinct register is unaffected. -/
theorem readReg_writeReg_other (s : ExecState) (r r' : RegId) (v : Word64)
    (hne : r' ≠ r) :
    (s.writeReg r v).readReg r' = s.readReg r' := by
  by_cases hzr : r = XZR
  · simp [ExecState.writeReg, hzr]
  · by_cases hzr' : r' = XZR
    · simp [ExecState.readReg, hzr']
    · simp [ExecState.writeReg, ExecState.readReg, hzr, hzr', hne]

/-- Writing a register preserves `nzcv`, `mem`, and `trace`. -/
theorem writeReg_preserves_nzcv_mem_trace (s : ExecState) (r : RegId) (v : Word64) :
    (s.writeReg r v).nzcv = s.nzcv ∧
    (s.writeReg r v).mem = s.mem ∧
    (s.writeReg r v).trace = s.trace := by
  by_cases hzr : r = XZR
  · simp [ExecState.writeReg, hzr]
  · simp [ExecState.writeReg, hzr]

/-- Writing the same register twice overwrites the first value. -/
theorem writeReg_writeReg_same (s : ExecState) (r : RegId) (v1 v2 : Word64) :
    (s.writeReg r v1).writeReg r v2 = s.writeReg r v2 := by
  by_cases hzr : r = XZR
  · simp [ExecState.writeReg, hzr]
  · simp only [ExecState.writeReg, hzr, ↓reduceIte]
    congr 1
    funext r'
    by_cases h : r' = r <;> simp [h]

/-- Writing the current value of `r` back to `r` is a state identity. -/
theorem writeReg_readReg_self (s : ExecState) (r : RegId) :
    s.writeReg r (s.readReg r) = s := by
  by_cases hzr : r = XZR
  · simp [ExecState.writeReg, hzr]
  · simp only [ExecState.writeReg, ExecState.readReg, hzr, ↓reduceIte]
    cases s with
    | mk regs nzcv mem trace =>
      simp only [ExecState.mk.injEq, and_true]
      funext r'
      by_cases h : r' = r
      · subst h; simp
      · simp [h]

/-- Signed 64-bit addition overflow check (`(a.msb == b.msb) && ((a + b).msb != a.msb)`). -/
def saddOverflow64 (a b : Word64) : Bool :=
  (a.msb == b.msb) && ((a + b).msb != a.msb)

/-- Unsigned 64-bit addition carry-out check (`a.toNat + b.toNat ≥ 2^64`). -/
def uaddCarry64 (a b : Word64) : Bool :=
  a.toNat + b.toNat ≥ 18446744073709551616

/-- Compute NZCV flags produced by 64-bit `ADDS a, b`. -/
def nzcvOfAdd (a b : Word64) : Nzcv :=
  let res := a + b
  { n := res.msb
    z := res == 0#64
    c := uaddCarry64 a b
    v := saddOverflow64 a b }

/-- Compute NZCV flags produced by 64-bit `SUBS a, b` (`a + (~b) + 1`). -/
def nzcvOfSub (a b : Word64) : Nzcv :=
  let res := a - b
  { n := res.msb
    z := res == 0#64
    c := decide (a.toNat ≥ b.toNat)
    v := (a.msb != b.msb) && (res.msb != a.msb) }

/-- Compute NZCV flags produced by 64-bit `ANDS a, b`. -/
def nzcvOfAnd (a b : Word64) : Nzcv :=
  let res := a &&& b
  { n := res.msb
    z := res == 0#64
    c := false
    v := false }

/-- Architectural execution outcome: either a new state or a hardware/runtime trap. -/
abbrev Outcome := Except TrapKind ExecState

/-- Decidable observable projections of an `Outcome` for executable witnesses. -/
def outcomeReg (o : Outcome) (r : RegId) : Option Word64 :=
  match o with
  | .ok s => some (s.readReg r)
  | .error _ => none

def outcomeNzcv (o : Outcome) : Option Nzcv :=
  match o with
  | .ok s => some s.nzcv
  | .error _ => none

def outcomeMem (o : Outcome) (addr : Word64) : Option (Option Word64) :=
  match o with
  | .ok s => some (s.mem addr)
  | .error _ => none

def outcomeTrap (o : Outcome) : Option TrapKind :=
  match o with
  | .ok _ => none
  | .error e => some e

/-- Subset of AArch64 instructions covering pure diamond arms, `CSEL`-family ops,
    flag-clobbering ALU ops (`ADDS`/`SUBS`/`ANDS`), and trapping/side-effecting ops
    (`LDR`/`STR`/`SDIV`/`checkedAdd`/`SVC`). -/
inductive ArmInst where
  -- Pure non-flag-setting single-instruction diamond arms (matching `arm64_match_diamond_arm_word`)
  | movReg     (rd rm : RegId)               -- ORR Xd, XZR, Xm
  | movzZero   (rd : RegId)                  -- MOVZ Xd, #0
  | movzOne    (rd : RegId)                  -- MOVZ Xd, #1
  | movnZero   (rd : RegId)                  -- MOVN Xd, #0  (~0 = -1)
  | addImm1    (rd rn : RegId)               -- ADD Xd, Xn, #1  (S=0)
  | mvnReg     (rd rm : RegId)               -- ORN Xd, XZR, Xm (~Xm)
  -- General pure non-flag-setting register ALU ops (eligible for temp-based speculation)
  | addReg     (rd rn rm : RegId)            -- ADD Xd, Xn, Xm  (S=0)
  | subReg     (rd rn rm : RegId)            -- SUB Xd, Xn, Xm  (S=0)
  -- Conditional-select family (S=0, never traps, never modifies NZCV)
  | csel       (rd rn rm : RegId) (cond : CondCode)
  | csinc      (rd rn rm : RegId) (cond : CondCode)
  | csinv      (rd rn rm : RegId) (cond : CondCode)
  | csneg      (rd rn rm : RegId) (cond : CondCode)
  -- Flag-clobbering instructions (write NZCV!)
  | addsImm1   (rd rn : RegId)               -- ADDS Xd, Xn, #1 (S=1)
  | subsReg    (rd rn rm : RegId)            -- SUBS Xd, Xn, Xm (S=1)
  | andsReg    (rd rn rm : RegId)            -- ANDS Xd, Xn, Xm (S=1)
  -- Trapping or side-effecting instructions (UNSAFE to speculate!)
  | ldr        (rd rn : RegId)               -- LDR Xd, [Xn] (traps if unmapped)
  | str        (rt rn : RegId)               -- STR Xt, [Xn] (mutates mem / traps if unmapped)
  | sdivChecked (rd rn rm : RegId)           -- Checked division (traps divByZero if Xm == 0)
  | checkedAdd (rd rn rm : RegId)            -- Checked i64 add (traps on signed overflow)
  | svc        (imm : Nat)                   -- Syscall (observable trace side effect)
  deriving DecidableEq, Repr

/-- Exact operational semantics of one AArch64 instruction. -/
def stepInst (i : ArmInst) (s : ExecState) : Outcome :=
  match i with
  | .movReg rd rm =>
    .ok (s.writeReg rd (s.readReg rm))
  | .movzZero rd =>
    .ok (s.writeReg rd 0#64)
  | .movzOne rd =>
    .ok (s.writeReg rd 1#64)
  | .movnZero rd =>
    .ok (s.writeReg rd (~~~0#64))
  | .addImm1 rd rn =>
    .ok (s.writeReg rd (s.readReg rn + 1#64))
  | .mvnReg rd rm =>
    .ok (s.writeReg rd (~~~(s.readReg rm)))
  | .addReg rd rn rm =>
    .ok (s.writeReg rd (s.readReg rn + s.readReg rm))
  | .subReg rd rn rm =>
    .ok (s.writeReg rd (s.readReg rn - s.readReg rm))
  | .csel rd rn rm cond =>
    let v := if evalCond cond s.nzcv then s.readReg rn else s.readReg rm
    .ok (s.writeReg rd v)
  | .csinc rd rn rm cond =>
    let v := if evalCond cond s.nzcv then s.readReg rn else s.readReg rm + 1#64
    .ok (s.writeReg rd v)
  | .csinv rd rn rm cond =>
    let v := if evalCond cond s.nzcv then s.readReg rn else ~~~(s.readReg rm)
    .ok (s.writeReg rd v)
  | .csneg rd rn rm cond =>
    let v := if evalCond cond s.nzcv then s.readReg rn else -(s.readReg rm)
    .ok (s.writeReg rd v)
  | .addsImm1 rd rn =>
    let a := s.readReg rn
    let s1 := s.writeReg rd (a + 1#64)
    .ok { s1 with nzcv := nzcvOfAdd a 1#64 }
  | .subsReg rd rn rm =>
    let a := s.readReg rn
    let b := s.readReg rm
    let s1 := s.writeReg rd (a - b)
    .ok { s1 with nzcv := nzcvOfSub a b }
  | .andsReg rd rn rm =>
    let a := s.readReg rn
    let b := s.readReg rm
    let s1 := s.writeReg rd (a &&& b)
    .ok { s1 with nzcv := nzcvOfAnd a b }
  | .ldr rd rn =>
    match s.mem (s.readReg rn) with
    | some v => .ok (s.writeReg rd v)
    | none   => .error .memFault
  | .str rt rn =>
    let addr := s.readReg rn
    match s.mem addr with
    | some _ =>
      let v := s.readReg rt
      .ok { s with mem := fun a => if a = addr then some v else s.mem a }
    | none => .error .memFault
  | .sdivChecked rd rn rm =>
    let b := s.readReg rm
    if b = 0#64 then .error .divByZero
    else .ok (s.writeReg rd (BitVec.sdiv (s.readReg rn) b))
  | .checkedAdd rd rn rm =>
    let a := s.readReg rn
    let b := s.readReg rm
    if saddOverflow64 a b then .error .checkedOverflow
    else .ok (s.writeReg rd (a + b))
  | .svc imm =>
    .ok { s with trace := s.trace ++ [imm] }

/-- Sequential execution of a straight-line instruction list (fail-fast on trap). -/
def execSeq : List ArmInst → ExecState → Outcome
  | [], s => .ok s
  | i :: rest, s =>
    match stepInst i s with
    | .ok s' => execSeq rest s'
    | .error e => .error e

/-! ============================================================================
    Part 3: Static Purity, NZCV Preservation & Trap-Free Speculation Predicates
    ============================================================================ -/

/-- Instruction is guaranteed never to raise a hardware or checked-arithmetic trap. -/
def isTrapFree : ArmInst → Bool
  | .movReg _ _      => true
  | .movzZero _      => true
  | .movzOne _       => true
  | .movnZero _      => true
  | .addImm1 _ _     => true
  | .mvnReg _ _      => true
  | .addReg _ _ _    => true
  | .subReg _ _ _    => true
  | .csel _ _ _ _    => true
  | .csinc _ _ _ _   => true
  | .csinv _ _ _ _   => true
  | .csneg _ _ _ _   => true
  | .addsImm1 _ _    => true
  | .subsReg _ _ _   => true
  | .andsReg _ _ _   => true
  | .ldr _ _         => false
  | .str _ _         => false
  | .sdivChecked _ _ _ => false
  | .checkedAdd _ _ _  => false
  | .svc _           => true

/-- Instruction never modifies PSTATE `NZCV` flags. -/
def preservesNzcv : ArmInst → Bool
  | .addsImm1 _ _  => false
  | .subsReg _ _ _ => false
  | .andsReg _ _ _ => false
  | _              => true

/-- Instruction never mutates memory or appends to the observable syscall trace. -/
def preservesMemAndTrace : ArmInst → Bool
  | .str _ _ => false
  | .svc _   => false
  | _        => true

/-- Instruction reads `NZCV` flags (mirrors `arm64_word_reads_nzcv`). -/
def readsNzcv : ArmInst → Bool
  | .csel _ _ _ _  => true
  | .csinc _ _ _ _ => true
  | .csinv _ _ _ _ => true
  | .csneg _ _ _ _ => true
  | _              => false

/-- Combined speculation-safety gate: trap-free, NZCV-preserving, and memory/trace-pure. -/
def isSpeculationSafe (i : ArmInst) : Bool :=
  isTrapFree i && preservesNzcv i && preservesMemAndTrace i

/-- Theorem 3.1: Every `isTrapFree` instruction terminates normally (never traps). -/
theorem stepInst_trapFree_totality (i : ArmInst) (s : ExecState)
    (htf : isTrapFree i = true) :
    ∃ s', stepInst i s = .ok s' := by
  cases i <;> simp [isTrapFree] at htf <;> exact ⟨_, rfl⟩

/-- Theorem 3.2: Every `preservesNzcv` instruction leaves `s.nzcv` bit-for-bit identical. -/
theorem stepInst_preservesNzcv (i : ArmInst) (s s' : ExecState)
    (hp : preservesNzcv i = true) (hstep : stepInst i s = .ok s') :
    s'.nzcv = s.nzcv := by
  cases i <;> simp [preservesNzcv] at hp
  all_goals simp only [stepInst] at hstep
  all_goals try (injection hstep with hs; subst hs; exact (writeReg_preserves_nzcv_mem_trace _ _ _).1)
  · split at hstep
    · injection hstep with hs
      subst hs
      exact (writeReg_preserves_nzcv_mem_trace _ _ _).1
    · simp at hstep
  · split at hstep
    · injection hstep with hs
      subst hs
      rfl
    · simp at hstep
  · split at hstep
    · simp at hstep
    · injection hstep with hs
      subst hs
      exact (writeReg_preserves_nzcv_mem_trace _ _ _).1
  · split at hstep
    · simp at hstep
    · injection hstep with hs
      subst hs
      exact (writeReg_preserves_nzcv_mem_trace _ _ _).1
  · injection hstep with hs
    subst hs
    rfl

/-- Theorem 3.3: Every `preservesMemAndTrace` instruction leaves `mem` and `trace` unchanged. -/
theorem stepInst_preservesMemTrace (i : ArmInst) (s s' : ExecState)
    (hp : preservesMemAndTrace i = true) (hstep : stepInst i s = .ok s') :
    s'.mem = s.mem ∧ s'.trace = s.trace := by
  cases i <;> simp [preservesMemAndTrace] at hp
  all_goals simp only [stepInst] at hstep
  all_goals try (injection hstep with hs; subst hs; exact (writeReg_preserves_nzcv_mem_trace _ _ _).2)
  · split at hstep
    · injection hstep with hs
      subst hs
      exact (writeReg_preserves_nzcv_mem_trace _ _ _).2
    · simp at hstep
  · split at hstep
    · simp at hstep
    · injection hstep with hs
      subst hs
      exact (writeReg_preserves_nzcv_mem_trace _ _ _).2
  · split at hstep
    · simp at hstep
    · injection hstep with hs
      subst hs
      exact (writeReg_preserves_nzcv_mem_trace _ _ _).2

/-- Theorem 3.4: All four conditional-select instructions are unconditionally speculation-safe
    (trap-free, NZCV-preserving, and memory/trace-pure). -/
theorem csel_family_speculation_safe (rd rn rm : RegId) (cond : CondCode) :
    isSpeculationSafe (.csel rd rn rm cond) = true ∧
    isSpeculationSafe (.csinc rd rn rm cond) = true ∧
    isSpeculationSafe (.csinv rd rn rm cond) = true ∧
    isSpeculationSafe (.csneg rd rn rm cond) = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    Part 4: Diamond-Branch Semantics & Exact Wave O29 / NEON Peephole Lowering
    ============================================================================ -/

/-- Operational semantics of a 2-arm ARM64 diamond:
    `B.cond L_then; elseInst; B L_join; L_then: thenInst; L_join:` -/
def execDiamond2Arm (cond : CondCode) (thenInst elseInst : ArmInst) (s : ExecState) : Outcome :=
  if evalCond cond s.nzcv then stepInst thenInst s else stepInst elseInst s

/-- Operational semantics of a 1-arm ARM64 diamond:
    `B.cond L_join; elseInst; L_join:` (when `cond` holds, `elseInst` is skipped). -/
def execDiamond1Arm (cond : CondCode) (elseInst : ArmInst) (s : ExecState) : Outcome :=
  if evalCond cond s.nzcv then .ok s else stepInst elseInst s

/-- Operational semantics of the inverted-branch 2-arm diamond in `arm64_neon_ldpstp_csel_opt.zed`:
    `B.cond +12; MOV Xd, Xtrue; B +8; MOV Xd, Xfalse`
    When `cond` holds, the branch jumps to `MOV Xd, Xfalse`; when `cond` is false,
    control falls through to `MOV Xd, Xtrue`. -/
def execNeonDiamond (cond : CondCode) (rd xTrue xFalse : RegId) (s : ExecState) : Outcome :=
  if evalCond cond s.nzcv
  then stepInst (.movReg rd xFalse) s
  else stepInst (.movReg rd xTrue) s

/-- Pure single-instruction diamond arm classification (mirrors `K_ARM_MOV/INC/INV`). -/
inductive ArmTag where
  | mov  -- `rd := src`
  | inc  -- `rd := src + 1`
  | inv  -- `rd := ~src`
  deriving DecidableEq, Repr

/-- Value computed by a classified arm on state `s`. -/
def evalArmTag (tag : ArmTag) (src : RegId) (s : ExecState) : Word64 :=
  match tag with
  | .mov => s.readReg src
  | .inc => s.readReg src + 1#64
  | .inv => ~~~(s.readReg src)

/-- Exact mirror of `arm64_match_diamond_arm_word` in `arm64_opt_branch_csel_helpers.zed`.
    Accepts ONLY pure, trap-free, non-flag-setting single-instruction register updates to `X0..X30`. -/
def classifyDiamondArm : ArmInst → Option (ArmTag × RegId × RegId)
  | .movReg rd rm =>
    if isGpr rd then some (.mov, rd, rm) else none
  | .movzZero rd =>
    if isGpr rd then some (.mov, rd, XZR) else none
  | .movzOne rd =>
    if isGpr rd then some (.inc, rd, XZR) else none
  | .movnZero rd =>
    if isGpr rd then some (.inv, rd, XZR) else none
  | .addImm1 rd rn =>
    if isGpr rd && isGpr rn then some (.inc, rd, rn) else none
  | .mvnReg rd rm =>
    if isGpr rd && isGpr rm then some (.inv, rd, rm) else none
  | _ => none

/-- Exact mirror of `arm64_fuse_diamond_arms` in `arm64_opt_branch_csel_helpers.zed`. -/
def fuseDiamondArms (rd : RegId) (cond : CondCode)
    (tTag : ArmTag) (tSrc : RegId) (eTag : ArmTag) (eSrc : RegId) : Option ArmInst :=
  match invertCond cond with
  | none => none
  | some inv =>
    if !isGpr rd then none
    else match tTag, eTag with
      | .mov, .mov => some (.csel rd tSrc eSrc cond)
      | .mov, .inc => some (.csinc rd tSrc eSrc cond)
      | .inc, .mov => some (.csinc rd eSrc tSrc inv)
      | .mov, .inv => some (.csinv rd tSrc eSrc cond)
      | .inv, .mov => some (.csinv rd eSrc tSrc inv)
      | _, _       => none

/-- Exact mirror of `try_word_2arm_diamond` with `@cryptosafe` and interior-target barrier guards. -/
def lowerDiamond2Arm (cond : CondCode) (thenInst elseInst : ArmInst)
    (cryptosafe : Bool) (interiorTargetCount : Nat) : Option ArmInst :=
  if cryptosafe || interiorTargetCount ≠ 0 then none
  else match classifyDiamondArm thenInst, classifyDiamondArm elseInst with
    | some (tTag, trd, tSrc), some (eTag, erd, eSrc) =>
      if trd = erd then fuseDiamondArms trd cond tTag tSrc eTag eSrc else none
    | _, _ => none

/-- Exact mirror of `try_word_1arm_diamond` with `@cryptosafe` and interior-target barrier guards. -/
def lowerDiamond1Arm (cond : CondCode) (elseInst : ArmInst)
    (cryptosafe : Bool) (interiorTargetCount : Nat) : Option ArmInst :=
  if cryptosafe || interiorTargetCount ≠ 0 then none
  else match classifyDiamondArm elseInst with
    | some (eTag, erd, eSrc) => fuseDiamondArms erd cond .mov erd eTag eSrc
    | none => none

/-- Exact mirror of `try_fuse_csel_diamond` in `arm64_neon_ldpstp_csel_opt.zed`. -/
def lowerNeonCselDiamond (cond : CondCode) (rd xTrue xFalse : RegId)
    (cryptosafe : Bool) (interiorTargetCount : Nat) : Option ArmInst :=
  if cryptosafe || interiorTargetCount ≠ 0 || !isGpr rd || !isGpr xTrue || !isGpr xFalse then none
  else match invertCond cond with
    | none => none
    | some inv => some (.csel rd xTrue xFalse inv)

/-! ============================================================================
    Part 5: Soundness & NZCV Preservation Theorems for Peephole Diamond Fusion
    ============================================================================ -/

/-- Theorem 5.1: Every instruction accepted by `classifyDiamondArm` is speculation-safe
    (trap-free, NZCV-preserving, memory/trace-pure), targets a writable GPR `X0..X30`,
    and has exact register-update semantics `s.writeReg rd (evalArmTag tag src s)`. -/
theorem classifyDiamondArm_sound (i : ArmInst) (tag : ArmTag) (rd src : RegId) (s : ExecState)
    (h : classifyDiamondArm i = some (tag, rd, src)) :
    isSpeculationSafe i = true ∧
    isGpr rd = true ∧
    stepInst i s = .ok (s.writeReg rd (evalArmTag tag src s)) := by
  cases i <;> simp [classifyDiamondArm] at h
  · rcases h with ⟨hgpr, rfl, rfl, rfl⟩
    exact ⟨rfl, hgpr, rfl⟩
  · rcases h with ⟨hgpr, rfl, rfl, rfl⟩
    refine ⟨rfl, hgpr, ?_⟩
    simp [stepInst, evalArmTag, ExecState.readReg]
  · rcases h with ⟨hgpr, rfl, rfl, rfl⟩
    refine ⟨rfl, hgpr, ?_⟩
    simp [stepInst, evalArmTag, ExecState.readReg]
  · rcases h with ⟨hgpr, rfl, rfl, rfl⟩
    refine ⟨rfl, hgpr, ?_⟩
    simp [stepInst, evalArmTag, ExecState.readReg]
  · rcases h with ⟨⟨hgpr, _⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, hgpr, rfl⟩
  · rcases h with ⟨⟨hgpr, _⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, hgpr, rfl⟩

/-- Theorem 5.2: Core `fuseDiamondArms` soundness — the fused `CSEL`/`CSINC`/`CSINV`
    evaluates identically to selecting between `evalArmTag tTag tSrc s` and
    `evalArmTag eTag eSrc s` under `evalCond cond s.nzcv`, while preserving `NZCV`. -/
theorem fuseDiamondArms_sound (rd : RegId) (cond : CondCode)
    (tTag : ArmTag) (tSrc : RegId) (eTag : ArmTag) (eSrc : RegId)
    (cselInst : ArmInst) (s : ExecState)
    (hfuse : fuseDiamondArms rd cond tTag tSrc eTag eSrc = some cselInst) :
    stepInst cselInst s =
      .ok (s.writeReg rd (if evalCond cond s.nzcv
                          then evalArmTag tTag tSrc s
                          else evalArmTag eTag eSrc s)) := by
  unfold fuseDiamondArms at hfuse
  cases hinv : invertCond cond with
  | none => simp [hinv] at hfuse
  | some inv =>
    simp only [hinv] at hfuse
    by_cases hgpr : isGpr rd = true
    · simp only [hgpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfuse
      have hneg := invertCond_eval_neg cond inv s.nzcv hinv
      cases tTag <;> cases eTag <;> simp at hfuse <;> subst hfuse
      · simp [stepInst, evalArmTag]
      · simp [stepInst, evalArmTag]
      · simp [stepInst, evalArmTag]
      · simp only [stepInst, evalArmTag, hneg]
        cases evalCond cond s.nzcv <;> rfl
      · simp only [stepInst, evalArmTag, hneg]
        cases evalCond cond s.nzcv <;> rfl
    · simp [hgpr] at hfuse

/-- Theorem 5.3 (Main 2-Arm Diamond Soundness):
    If `lowerDiamond2Arm` fuses a 2-arm diamond into `cselInst`, then for EVERY architectural
    state `s`, executing `cselInst` produces the EXACT same `Outcome` (all 32 registers,
    `NZCV`, memory, trace, and trap-freedom) as executing the original branch diamond. -/
theorem lowerDiamond2Arm_sound (cond : CondCode) (thenInst elseInst cselInst : ArmInst)
    (cryptosafe : Bool) (interiorTargetCount : Nat) (s : ExecState)
    (h : lowerDiamond2Arm cond thenInst elseInst cryptosafe interiorTargetCount = some cselInst) :
    stepInst cselInst s = execDiamond2Arm cond thenInst elseInst s := by
  unfold lowerDiamond2Arm at h
  split at h
  · simp at h
  · cases ht : classifyDiamondArm thenInst with
    | none => simp [ht] at h
    | some tInfo =>
      rcases tInfo with ⟨tTag, trd, tSrc⟩
      cases he : classifyDiamondArm elseInst with
      | none => simp [ht, he] at h
      | some eInfo =>
        rcases eInfo with ⟨eTag, erd, eSrc⟩
        simp only [ht, he] at h
        split at h
        · rename_i hrd
          subst hrd
          have htS := classifyDiamondArm_sound thenInst tTag trd tSrc s ht
          have heS := classifyDiamondArm_sound elseInst eTag trd eSrc s he
          have hfS := fuseDiamondArms_sound trd cond tTag tSrc eTag eSrc cselInst s h
          rw [hfS]
          unfold execDiamond2Arm
          rw [htS.2.2, heS.2.2]
          cases evalCond cond s.nzcv <;> rfl
        · simp at h

/-- Theorem 5.4 (2-Arm Diamond NZCV Preservation & Trap-Freedom):
    Any fused 2-arm `CSEL`/`CSINC`/`CSINV` instruction is guaranteed trap-free and preserves
    PSTATE `NZCV`, memory, and trace bit-for-bit identically to the entry state. -/
theorem lowerDiamond2Arm_preserves_nzcv_and_trapFree
    (cond : CondCode) (thenInst elseInst cselInst : ArmInst)
    (cryptosafe : Bool) (interiorTargetCount : Nat) (s : ExecState)
    (h : lowerDiamond2Arm cond thenInst elseInst cryptosafe interiorTargetCount = some cselInst) :
    ∃ s', stepInst cselInst s = .ok s' ∧
          s'.nzcv = s.nzcv ∧ s'.mem = s.mem ∧ s'.trace = s.trace := by
  unfold lowerDiamond2Arm at h
  split at h
  · simp at h
  · cases ht : classifyDiamondArm thenInst with
    | none => simp [ht] at h
    | some tInfo =>
      rcases tInfo with ⟨tTag, trd, tSrc⟩
      cases he : classifyDiamondArm elseInst with
      | none => simp [ht, he] at h
      | some eInfo =>
        rcases eInfo with ⟨eTag, erd, eSrc⟩
        simp only [ht, he] at h
        split at h
        · rename_i hrd
          subst hrd
          have hfS := fuseDiamondArms_sound trd cond tTag tSrc eTag eSrc cselInst s h
          refine ⟨_, hfS, ?_⟩
          exact writeReg_preserves_nzcv_mem_trace s trd _
        · simp at h

/-- Theorem 5.5 (Main 1-Arm Diamond Soundness):
    If `lowerDiamond1Arm` fuses `B.cond +8; elseInst` into `cselInst`, then for EVERY state `s`,
    `stepInst cselInst s = execDiamond1Arm cond elseInst s` (exact full-state equality,
    using `writeReg_readReg_self` on the skipped `cond = true` path). -/
theorem lowerDiamond1Arm_sound (cond : CondCode) (elseInst cselInst : ArmInst)
    (cryptosafe : Bool) (interiorTargetCount : Nat) (s : ExecState)
    (h : lowerDiamond1Arm cond elseInst cryptosafe interiorTargetCount = some cselInst) :
    stepInst cselInst s = execDiamond1Arm cond elseInst s := by
  unfold lowerDiamond1Arm at h
  split at h
  · simp at h
  · cases he : classifyDiamondArm elseInst with
    | none => simp [he] at h
    | some eInfo =>
      rcases eInfo with ⟨eTag, erd, eSrc⟩
      simp only [he] at h
      have heS := classifyDiamondArm_sound elseInst eTag erd eSrc s he
      have hfS := fuseDiamondArms_sound erd cond .mov erd eTag eSrc cselInst s h
      rw [hfS]
      unfold execDiamond1Arm
      rw [heS.2.2]
      cases evalCond cond s.nzcv
      · rfl
      · simp [evalArmTag, writeReg_readReg_self]

/-- Theorem 5.6 (NEON Pass Inverted-Branch 2-Arm Diamond Soundness):
    Mirrors `try_fuse_csel_diamond`: `B.cond +12; MOV Xd, Xtrue; B +8; MOV Xd, Xfalse`
    fuses soundly to `CSEL Xd, Xtrue, Xfalse, invert(cond)`. -/
theorem lowerNeonCselDiamond_sound (cond : CondCode) (rd xTrue xFalse : RegId)
    (cselInst : ArmInst) (cryptosafe : Bool) (interiorTargetCount : Nat) (s : ExecState)
    (h : lowerNeonCselDiamond cond rd xTrue xFalse cryptosafe interiorTargetCount = some cselInst) :
    stepInst cselInst s = execNeonDiamond cond rd xTrue xFalse s := by
  unfold lowerNeonCselDiamond at h
  split at h
  · simp at h
  · cases hinv : invertCond cond with
    | none => simp [hinv] at h
    | some inv =>
      simp only [hinv, Option.some.injEq] at h
      subst h
      have hneg := invertCond_eval_neg cond inv s.nzcv hinv
      unfold stepInst execNeonDiamond
      simp only [hneg]
      cases evalCond cond s.nzcv <;> rfl

/-- Theorem 5.7 (Compositional Downstream NZCV-Consumer Preservation):
    If a 2-arm diamond is followed by ANY instruction `next` (e.g., a second `CSEL`,
    `CSINC`, `CSINV`, or `B.cond` consuming `NZCV`), replacing the diamond with the fused
    `cselInst` yields the EXACT same final `Outcome` after executing `next`. -/
theorem lowerDiamond2Arm_compositional_next (cond : CondCode)
    (thenInst elseInst cselInst next : ArmInst)
    (cryptosafe : Bool) (interiorTargetCount : Nat) (s : ExecState)
    (h : lowerDiamond2Arm cond thenInst elseInst cryptosafe interiorTargetCount = some cselInst) :
    execSeq [cselInst, next] s =
      (match execDiamond2Arm cond thenInst elseInst s with
       | .ok s1 => stepInst next s1
       | .error e => .error e) := by
  have hEq := lowerDiamond2Arm_sound cond thenInst elseInst cselInst
    cryptosafe interiorTargetCount s h
  simp only [execSeq, hEq]
  cases execDiamond2Arm cond thenInst elseInst s with
  | error e => rfl
  | ok s1 =>
    dsimp only
    cases stepInst next s1 <;> rfl

/-- Theorem 5.8 (`@cryptosafe` & Interior-Target Barrier Enforcement):
    Setting `cryptosafe = true` or `interiorTargetCount > 0` unconditionally disables
    all three diamond-to-CSEL lowerings (preserving ARMv8.4-DIT and CFG entry barriers). -/
theorem guards_block_fusion (cond : CondCode) (thenInst elseInst : ArmInst)
    (rd xTrue xFalse : RegId) (k : Nat) :
    lowerDiamond2Arm cond thenInst elseInst true k = none ∧
    lowerDiamond1Arm cond elseInst true k = none ∧
    lowerNeonCselDiamond cond rd xTrue xFalse true k = none ∧
    lowerDiamond2Arm cond thenInst elseInst false (k + 1) = none ∧
    lowerDiamond1Arm cond elseInst false (k + 1) = none ∧
    lowerNeonCselDiamond cond rd xTrue xFalse false (k + 1) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [lowerDiamond2Arm, lowerDiamond1Arm, lowerNeonCselDiamond]

/-! ============================================================================
    Part 6: General Speculative If-Conversion (Multi-Op Arms via Scratch Temps)
    ============================================================================ -/

/-- Pure register-only expression evaluated by a single speculative arm instruction. -/
inductive SpecOp where
  | mov   (rm : RegId)
  | add1  (rn : RegId)
  | mvn   (rm : RegId)
  | add   (rn rm : RegId)
  | sub   (rn rm : RegId)
  deriving DecidableEq, Repr

/-- Materialize a `SpecOp` targeting destination register `dst`. -/
def SpecOp.toInst (dst : RegId) : SpecOp → ArmInst
  | .mov rm    => .movReg dst rm
  | .add1 rn   => .addImm1 dst rn
  | .mvn rm    => .mvnReg dst rm
  | .add rn rm => .addReg dst rn rm
  | .sub rn rm => .subReg dst rn rm

/-- Source registers read by a `SpecOp`. -/
def SpecOp.reads : SpecOp → List RegId
  | .mov rm    => [rm]
  | .add1 rn   => [rn]
  | .mvn rm    => [rm]
  | .add rn rm => [rn, rm]
  | .sub rn rm => [rn, rm]

/-- Pure value computed by a `SpecOp` in state `s`. -/
def SpecOp.eval (op : SpecOp) (s : ExecState) : Word64 :=
  match op with
  | .mov rm    => s.readReg rm
  | .add1 rn   => s.readReg rn + 1#64
  | .mvn rm    => ~~~(s.readReg rm)
  | .add rn rm => s.readReg rn + s.readReg rm
  | .sub rn rm => s.readReg rn - s.readReg rm

/-- Every `SpecOp` materializes to a speculation-safe instruction with exact `writeReg` semantics. -/
theorem specOp_stepInst (dst : RegId) (op : SpecOp) (s : ExecState) :
    isSpeculationSafe (op.toInst dst) = true ∧
    stepInst (op.toInst dst) s = .ok (s.writeReg dst (op.eval s)) := by
  cases op <;> exact ⟨rfl, rfl⟩

/-- Writing a register `r` not in `op.reads` leaves `op.eval` invariant. -/
theorem specOp_eval_writeReg_disjoint (op : SpecOp) (s : ExecState) (r : RegId) (v : Word64)
    (hdisj : r ∉ op.reads) :
    op.eval (s.writeReg r v) = op.eval s := by
  cases op with
  | mov rm =>
    have hne : rm ≠ r := fun h => hdisj (by simp [SpecOp.reads, h])
    simp [SpecOp.eval, readReg_writeReg_other s r rm v hne]
  | add1 rn =>
    have hne : rn ≠ r := fun h => hdisj (by simp [SpecOp.reads, h])
    simp [SpecOp.eval, readReg_writeReg_other s r rn v hne]
  | mvn rm =>
    have hne : rm ≠ r := fun h => hdisj (by simp [SpecOp.reads, h])
    simp [SpecOp.eval, readReg_writeReg_other s r rm v hne]
  | add rn rm =>
    have hne1 : rn ≠ r := fun h => hdisj (by simp [SpecOp.reads, h])
    have hne2 : rm ≠ r := fun h => hdisj (by simp [SpecOp.reads, h])
    simp [SpecOp.eval, readReg_writeReg_other s r rn v hne1,
          readReg_writeReg_other s r rm v hne2]
  | sub rn rm =>
    have hne1 : rn ≠ r := fun h => hdisj (by simp [SpecOp.reads, h])
    have hne2 : rm ≠ r := fun h => hdisj (by simp [SpecOp.reads, h])
    simp [SpecOp.eval, readReg_writeReg_other s r rn v hne1,
          readReg_writeReg_other s r rm v hne2]

/-- Speculative 3-instruction if-conversion sequence:
    `[tOp -> tmpT; eOp -> tmpE; CSEL rd, tmpT, tmpE, cond]`. -/
def speculateDiamondSeq (cond : CondCode) (rd tmpT tmpE : RegId)
    (tOp eOp : SpecOp) : List ArmInst :=
  [tOp.toInst tmpT, eOp.toInst tmpE, .csel rd tmpT tmpE cond]

/-- Two execution states agree modulo scratch temporary registers `{tmpT, tmpE}`. -/
def agreeOutsideTemps (tmpT tmpE : RegId) (s1 s2 : ExecState) : Prop :=
  (∀ r : RegId, r ≠ tmpT → r ≠ tmpE → s1.readReg r = s2.readReg r) ∧
  s1.nzcv = s2.nzcv ∧
  s1.mem = s2.mem ∧
  s1.trace = s2.trace

/-- Theorem 6.1 (General Speculative If-Conversion Soundness):
    For ANY two trap-free, NZCV-preserving `SpecOp`s `tOp`, `eOp`, writable GPR temporaries
    `tmpT ≠ tmpE` with `tmpT ∉ eOp.reads` (no write-after-read hazard), and any `rd`:
    executing `[tOp -> tmpT, eOp -> tmpE, CSEL rd, tmpT, tmpE, cond]` terminates without trapping
    and agrees with `execDiamond2Arm cond (tOp.toInst rd) (eOp.toInst rd) s` on `rd`,
    every non-temp register, `NZCV`, `mem`, and `trace`! -/
theorem speculateDiamond_sound (cond : CondCode) (rd tmpT tmpE : RegId)
    (tOp eOp : SpecOp) (s : ExecState)
    (hGprT : isGpr tmpT = true) (hGprE : isGpr tmpE = true)
    (hNeqTE : tmpT ≠ tmpE)
    (hNoWar : tmpT ∉ eOp.reads) :
    ∃ sSpec sOrig,
      execSeq (speculateDiamondSeq cond rd tmpT tmpE tOp eOp) s = .ok sSpec ∧
      execDiamond2Arm cond (tOp.toInst rd) (eOp.toInst rd) s = .ok sOrig ∧
      sSpec.readReg rd = sOrig.readReg rd ∧
      agreeOutsideTemps tmpT tmpE sSpec sOrig := by
  let s1 := s.writeReg tmpT (tOp.eval s)
  let s2 := s1.writeReg tmpE (eOp.eval s1)
  have hEvalE : eOp.eval s1 = eOp.eval s :=
    specOp_eval_writeReg_disjoint eOp s tmpT (tOp.eval s) hNoWar
  have hNzcv1 : s1.nzcv = s.nzcv := (writeReg_preserves_nzcv_mem_trace s tmpT _).1
  have hNzcv2 : s2.nzcv = s.nzcv := by
    rw [(writeReg_preserves_nzcv_mem_trace s1 tmpE _).1, hNzcv1]
  have hMem2 : s2.mem = s.mem := by
    rw [(writeReg_preserves_nzcv_mem_trace s1 tmpE _).2.1,
        (writeReg_preserves_nzcv_mem_trace s tmpT _).2.1]
  have hTrace2 : s2.trace = s.trace := by
    rw [(writeReg_preserves_nzcv_mem_trace s1 tmpE _).2.2,
        (writeReg_preserves_nzcv_mem_trace s tmpT _).2.2]
  have hReadT : s2.readReg tmpT = tOp.eval s := by
    rw [readReg_writeReg_other s1 tmpE tmpT (eOp.eval s1) hNeqTE]
    exact readReg_writeReg_same s tmpT (tOp.eval s) hGprT
  have hReadE : s2.readReg tmpE = eOp.eval s := by
    rw [readReg_writeReg_same s1 tmpE (eOp.eval s1) hGprE, hEvalE]
  let chosen := if evalCond cond s.nzcv then tOp.eval s else eOp.eval s
  let sSpec := s2.writeReg rd chosen
  let sOrig := s.writeReg rd chosen
  have hExecSpec : execSeq (speculateDiamondSeq cond rd tmpT tmpE tOp eOp) s = .ok sSpec := by
    simp only [speculateDiamondSeq, execSeq]
    rw [(specOp_stepInst tmpT tOp s).2]
    dsimp only
    change (match stepInst (eOp.toInst tmpE) s1 with
      | Except.ok s' =>
        match stepInst (.csel rd tmpT tmpE cond) s' with
        | Except.ok s'' => Except.ok s''
        | Except.error e => Except.error e
      | Except.error e => Except.error e) = Except.ok sSpec
    rw [(specOp_stepInst tmpE eOp s1).2]
    dsimp only
    change (match stepInst (.csel rd tmpT tmpE cond) s2 with
      | Except.ok s'' => Except.ok s''
      | Except.error e => Except.error e) = Except.ok sSpec
    simp only [stepInst, hNzcv2, hReadT, hReadE]
    rfl
  have hExecOrig : execDiamond2Arm cond (tOp.toInst rd) (eOp.toInst rd) s = .ok sOrig := by
    unfold execDiamond2Arm
    rw [(specOp_stepInst rd tOp s).2, (specOp_stepInst rd eOp s).2]
    dsimp only [sOrig, chosen]
    cases evalCond cond s.nzcv <;> rfl
  refine ⟨sSpec, sOrig, hExecSpec, hExecOrig, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hzr : rd = XZR
    · simp [ExecState.readReg, hzr]
    · have hgprRd : isGpr rd = true := by
        simp only [isGpr, decide_eq_true_eq]
        have hlt : rd.val < 32 := rd.isLt
        have hne : rd.val ≠ 31 := fun hv => hzr (Fin.ext hv)
        omega
      rw [readReg_writeReg_same s2 rd chosen hgprRd,
          readReg_writeReg_same s rd chosen hgprRd]
  · intro r hrT hrE
    by_cases hrr : r = rd
    · subst hrr
      by_cases hzr : r = XZR
      · simp [ExecState.readReg, hzr]
      · have hgprR : isGpr r = true := by
          simp only [isGpr, decide_eq_true_eq]
          have hlt : r.val < 32 := r.isLt
          have hne : r.val ≠ 31 := fun hv => hzr (Fin.ext hv)
          omega
        rw [readReg_writeReg_same s2 r chosen hgprR,
            readReg_writeReg_same s r chosen hgprR]
    · rw [readReg_writeReg_other s2 rd r chosen hrr,
          readReg_writeReg_other s rd r chosen hrr,
          readReg_writeReg_other s1 tmpE r (eOp.eval s1) hrE,
          readReg_writeReg_other s tmpT r (tOp.eval s) hrT]
  · rw [(writeReg_preserves_nzcv_mem_trace s2 rd chosen).1,
        (writeReg_preserves_nzcv_mem_trace s rd chosen).1, hNzcv2]
  · rw [(writeReg_preserves_nzcv_mem_trace s2 rd chosen).2.1,
        (writeReg_preserves_nzcv_mem_trace s rd chosen).2.1, hMem2]
  · rw [(writeReg_preserves_nzcv_mem_trace s2 rd chosen).2.2,
        (writeReg_preserves_nzcv_mem_trace s rd chosen).2.2, hTrace2]

/-! ============================================================================
    Part 7: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

def r0 : RegId := ⟨0, by decide⟩
def r1 : RegId := ⟨1, by decide⟩
def r2 : RegId := ⟨2, by decide⟩
def r3 : RegId := ⟨3, by decide⟩
def r10 : RegId := ⟨10, by decide⟩
def r11 : RegId := ⟨11, by decide⟩

def mkTestState (x0 x1 x2 x3 : Word64) (f : Nzcv)
    (mem : Word64 → Option Word64 := fun _ => none) : ExecState :=
  { regs := fun r =>
      if r = r0 then x0
      else if r = r1 then x1
      else if r = r2 then x2
      else if r = r3 then x3
      else 0#64
    nzcv := f
    mem := mem
    trace := [] }

def nzcvEq : Nzcv := { n := false, z := true,  c := true,  v := false }
def nzcvLt : Nzcv := { n := true,  z := false, c := false, v := false }
def nzcvGt : Nzcv := { n := false, z := false, c := true,  v := false }

/-- Witness 1: 2-arm `MOV`/`MOV` diamond lowers to `CSEL X0, X1, X2, eq` and matches
    both `Z=1` (`X0 = 100`) and `Z=0` (`X0 = 200`) with exact `NZCV` preservation. -/
theorem witness_01_2arm_mov_csel :
    lowerDiamond2Arm .eq (.movReg r0 r1) (.movReg r0 r2) false 0 =
      some (.csel r0 r1 r2 .eq) ∧
    let o1 := stepInst (.csel r0 r1 r2 .eq) (mkTestState 9#64 100#64 200#64 0#64 nzcvEq)
    let o2 := stepInst (.csel r0 r1 r2 .eq) (mkTestState 9#64 100#64 200#64 0#64 nzcvLt)
    outcomeReg o1 r0 = some 100#64 ∧ outcomeNzcv o1 = some nzcvEq ∧
    outcomeReg o2 r0 = some 200#64 ∧ outcomeNzcv o2 = some nzcvLt := by
  decide

/-- Witness 2: 2-arm `ADD #1`/`MOV` diamond (`then: X0 = X1 + 1`, `else: X0 = X2`) under `lt`
    lowers to inverted `CSINC X0, X2, X1, ge` and handles 64-bit wraparound `0xFFFF...FFFF + 1 = 0`. -/
theorem witness_02_2arm_inc_mov_csinc_inverted_wrap :
    lowerDiamond2Arm .lt (.addImm1 r0 r1) (.movReg r0 r2) false 0 =
      some (.csinc r0 r2 r1 .ge) ∧
    let o1 := stepInst (.csinc r0 r2 r1 .ge)
      (mkTestState 0#64 0xFFFFFFFFFFFFFFFF#64 77#64 0#64 nzcvLt)
    let o2 := stepInst (.csinc r0 r2 r1 .ge)
      (mkTestState 0#64 0xFFFFFFFFFFFFFFFF#64 77#64 0#64 nzcvGt)
    outcomeReg o1 r0 = some 0#64 ∧ outcomeNzcv o1 = some nzcvLt ∧
    outcomeReg o2 r0 = some 77#64 ∧ outcomeNzcv o2 = some nzcvGt := by
  decide

/-- Witness 3: 2-arm `MOVZ #0`/`MOVN #0` (`0` vs `~0 = -1`) lowers to `CSINV X0, XZR, XZR, gt`. -/
theorem witness_03_2arm_movz0_movn0_csinv :
    lowerDiamond2Arm .gt (.movzZero r0) (.movnZero r0) false 0 =
      some (.csinv r0 XZR XZR .gt) ∧
    let o1 := stepInst (.csinv r0 XZR XZR .gt) (mkTestState 5#64 0#64 0#64 0#64 nzcvGt)
    let o2 := stepInst (.csinv r0 XZR XZR .gt) (mkTestState 5#64 0#64 0#64 0#64 nzcvEq)
    outcomeReg o1 r0 = some 0#64 ∧ outcomeNzcv o1 = some nzcvGt ∧
    outcomeReg o2 r0 = some 0xFFFFFFFFFFFFFFFF#64 ∧ outcomeNzcv o2 = some nzcvEq := by
  decide

/-- Witness 4: 1-arm diamond `B.eq +8; ADD X0, X1, #1` lowers to `CSINC X0, X0, X1, eq`
    preserving `X0` when `eq` holds and writing `X1 + 1` when `eq` is false. -/
theorem witness_04_1arm_add1_csinc :
    lowerDiamond1Arm .eq (.addImm1 r0 r1) false 0 =
      some (.csinc r0 r0 r1 .eq) ∧
    let o1 := stepInst (.csinc r0 r0 r1 .eq) (mkTestState 42#64 10#64 0#64 0#64 nzcvEq)
    let o2 := stepInst (.csinc r0 r0 r1 .eq) (mkTestState 42#64 10#64 0#64 0#64 nzcvLt)
    outcomeReg o1 r0 = some 42#64 ∧ outcomeNzcv o1 = some nzcvEq ∧
    outcomeReg o2 r0 = some 11#64 ∧ outcomeNzcv o2 = some nzcvLt := by
  decide

/-- Witness 5: Compositional downstream `CSEL` reading preserved `NZCV` after fused `CSINC`. -/
theorem witness_05_downstream_nzcv_consumer :
    let o := execSeq [.csinc r0 r0 r1 .eq, .csel r3 r2 r1 .eq]
      (mkTestState 42#64 10#64 99#64 0#64 nzcvEq)
    outcomeReg o r0 = some 42#64 ∧
    outcomeReg o r3 = some 99#64 ∧
    outcomeNzcv o = some nzcvEq := by
  decide

/-- Witness 6: Speculative 3-op sequence `[ADD r10, r1, r2; SUB r11, r1, r2; CSEL r0, r10, r11, gt]`
    computes `r1 + r2 = 30` when `gt` holds and `r1 - r2 = 10` when `gt` is false, preserving `NZCV`. -/
theorem witness_06_speculative_add_sub_csel :
    let o1 := execSeq (speculateDiamondSeq .gt r0 r10 r11 (.add r1 r2) (.sub r1 r2))
      (mkTestState 0#64 20#64 10#64 0#64 nzcvGt)
    let o2 := execSeq (speculateDiamondSeq .gt r0 r10 r11 (.add r1 r2) (.sub r1 r2))
      (mkTestState 0#64 20#64 10#64 0#64 nzcvLt)
    outcomeReg o1 r0 = some 30#64 ∧ outcomeNzcv o1 = some nzcvGt ∧
    outcomeReg o2 r0 = some 10#64 ∧ outcomeNzcv o2 = some nzcvLt := by
  decide

/-! ============================================================================
    Part 8: Negative Counterexample Theorems (Proving Every Guard Is Necessary!)
    ============================================================================ -/

/-- Counterexample 1 (Condition `al = 14` Bit-0 Flip Does NOT Negate!):
    In AArch64, `al (14)` and `nv (15)` BOTH evaluate to `true`. Blindly doing `cond ^ 1`
    on `al` yields `nv`, which fails to negate `evalCond .al f` for EVERY `f : Nzcv`!
    This proves why `cond ≤ 13` (`max_invertible`) is strictly required. -/
theorem neg_01_al_bit0_flip_does_not_negate (f : Nzcv) :
    rawFlipBit0 .al = .nv ∧
    evalCond (rawFlipBit0 .al) f = true ∧
    evalCond (rawFlipBit0 .al) f ≠ !(evalCond .al f) := by
  simp [rawFlipBit0, evalCond]

/-- Counterexample 2 (Flag-Clobbering `ADDS` Breaks Speculative `CSEL`!):
    In state `s` with `Z = true` (`nzcvEq`), `r1 = 10`, `r2 = 20`:
    - Original diamond (`if eq then ADDS r0, r1, #1 else MOV r0, r2`) takes the `then` arm
      and produces `r0 = 11`.
    - Unsoundly speculating `ADDS r10, r1, #1` before `CSEL r0, r10, r11, eq` clobbers `Z`
      from `true` to `false` (since `10 + 1 = 11 ≠ 0`), causing `CSEL` to pick the WRONG arm
      (`r0 = 20 ≠ 11`)!
    - Also `classifyDiamondArm (.addsImm1 r0 r1) = none` (rejected fail-closed). -/
theorem neg_02_flag_clobber_adds_breaks_speculation :
    classifyDiamondArm (.addsImm1 r0 r1) = none ∧
    let s := mkTestState 0#64 10#64 20#64 0#64 nzcvEq
    let orig := execDiamond2Arm .eq (.addsImm1 r0 r1) (.movReg r0 r2) s
    let badSpec := execSeq [.addsImm1 r10 r1, .movReg r11 r2, .csel r0 r10 r11 .eq] s
    outcomeReg orig r0 = some 11#64 ∧
    outcomeReg badSpec r0 = some 20#64 ∧
    outcomeReg orig r0 ≠ outcomeReg badSpec r0 := by
  decide

/-- Counterexample 3 (Speculating `SDIV` in Untaken Arm Introduces Spurious `divByZero` Trap!):
    When `eq` holds (`nzcvEq`), `r1 = 10`, `r2 = 0`:
    - Original diamond (`if eq then MOV r0, r1 else SDIV r0, r1, r2`) takes `MOV` and succeeds
      with `r0 = 10` (never divides by zero!).
    - Speculating `SDIV` before `CSEL` traps with `.error .divByZero`!
    - Also `isTrapFree (.sdivChecked r11 r1 r2) = false` and `classifyDiamondArm` rejects it. -/
theorem neg_03_trapping_div_by_zero_speculation_unsound :
    isTrapFree (.sdivChecked r11 r1 r2) = false ∧
    classifyDiamondArm (.sdivChecked r0 r1 r2) = none ∧
    let s := mkTestState 0#64 10#64 0#64 0#64 nzcvEq
    let orig := execDiamond2Arm .eq (.movReg r0 r1) (.sdivChecked r0 r1 r2) s
    let badSpec := execSeq [.movReg r10 r1, .sdivChecked r11 r1 r2, .csel r0 r10 r11 .eq] s
    outcomeReg orig r0 = some 10#64 ∧
    outcomeTrap orig = none ∧
    outcomeTrap badSpec = some .divByZero := by
  decide

/-- Counterexample 4 (Speculating Unmapped `LDR` in Untaken Arm Introduces Spurious `memFault`!):
    When `eq` holds (`nzcvEq`) and address `r2 = 0` is unmapped (`mem = fun _ => none`):
    - Original diamond succeeds with `r0 = 10`.
    - Speculating `LDR r11, [r2]` before `CSEL` traps with `.error .memFault`! -/
theorem neg_04_trapping_ldr_mem_fault_speculation_unsound :
    isTrapFree (.ldr r11 r2) = false ∧
    classifyDiamondArm (.ldr r0 r2) = none ∧
    let s := mkTestState 0#64 10#64 0#64 0#64 nzcvEq (fun _ => none)
    let orig := execDiamond2Arm .eq (.movReg r0 r1) (.ldr r0 r2) s
    let badSpec := execSeq [.movReg r10 r1, .ldr r11 r2, .csel r0 r10 r11 .eq] s
    outcomeReg orig r0 = some 10#64 ∧
    outcomeTrap orig = none ∧
    outcomeTrap badSpec = some .memFault := by
  decide

/-- Counterexample 5 (Speculating `checkedAdd` Overflow in Untaken Arm Traps `checkedOverflow`!):
    Mirrors Zed's `ir_op_is_checked_int` guard: `i64::MAX + 1` overflows signed 64-bit integer.
    When `eq` holds, the untaken `checkedAdd` arm never runs in the diamond, but speculating it
    triggers `.error .checkedOverflow`! -/
theorem neg_05_trapping_checked_add_overflow_speculation_unsound :
    isTrapFree (.checkedAdd r11 r1 r2) = false ∧
    classifyDiamondArm (.checkedAdd r0 r1 r2) = none ∧
    let s := mkTestState 0#64 0x7FFFFFFFFFFFFFFF#64 1#64 0#64 nzcvEq
    let orig := execDiamond2Arm .eq (.movReg r0 r2) (.checkedAdd r0 r1 r2) s
    let badSpec := execSeq [.movReg r10 r2, .checkedAdd r11 r1 r2, .csel r0 r10 r11 .eq] s
    outcomeReg orig r0 = some 1#64 ∧
    outcomeTrap orig = none ∧
    outcomeTrap badSpec = some .checkedOverflow := by
  decide

/-- Counterexample 6 (Speculating `STR` in Untaken Arm Corrupts Memory!):
    When `eq` holds and address `r2 = 0x1000` is mapped to `some 55`:
    - Original diamond leaves `mem 0x1000 = some 55`.
    - Speculating `STR r1, [r2]` (with `r1 = 999`) overwrites `mem 0x1000` to `some 999`! -/
theorem neg_06_store_side_effect_corrupts_memory :
    preservesMemAndTrace (.str r1 r2) = false ∧
    let initMem : Word64 → Option Word64 := fun a => if a = 0x1000#64 then some 55#64 else none
    let s := mkTestState 0#64 999#64 0x1000#64 0#64 nzcvEq initMem
    let orig := execDiamond2Arm .eq (.movReg r0 r1) (.str r1 r2) s
    let badSpec := execSeq [.movReg r10 r1, .str r1 r2, .csel r0 r10 r10 .eq] s
    outcomeMem orig 0x1000#64 = some (some 55#64) ∧
    outcomeMem badSpec 0x1000#64 = some (some 999#64) ∧
    outcomeMem orig 0x1000#64 ≠ outcomeMem badSpec 0x1000#64 := by
  decide

/-- Counterexample 7 (Write-After-Read Temp Clobber Breaks Speculative Sequence!):
    If `tmpT = r1` aliases an input read by `eOp = .add r1 r2`, then `tOp` (`ADD r1, r2, #1`)
    overwrites `r1` before `eOp` reads it, producing the wrong value (`31` instead of `25`)
    when `cond` is false! Proves why `tmpT ∉ eOp.reads` is strictly necessary. -/
theorem neg_07_war_temp_clobber_breaks_speculation :
    let s := mkTestState 0#64 10#64 15#64 0#64 nzcvLt
    let tOp : SpecOp := .add1 r2   -- 15 + 1 = 16
    let eOp : SpecOp := .add r1 r2 -- 10 + 15 = 25
    let orig := execDiamond2Arm .eq (tOp.toInst r0) (eOp.toInst r0) s
    let badSpec := execSeq (speculateDiamondSeq .eq r0 r1 r11 tOp eOp) s
    outcomeReg orig r0 = some 25#64 ∧
    outcomeReg badSpec r0 = some 31#64 ∧
    outcomeReg orig r0 ≠ outcomeReg badSpec r0 := by
  decide

/-- Counterexample 8 (Mismatched Destinations & `XZR` Destination Rejected Fail-Closed):
    2-arm diamonds writing distinct registers (`X0` vs `X1`) or writing `XZR (31)` are
    rejected (`none`) by `lowerDiamond2Arm`. -/
theorem neg_08_mismatched_rd_and_xzr_rejected :
    lowerDiamond2Arm .eq (.movReg r0 r1) (.movReg r1 r2) false 0 = none ∧
    lowerDiamond2Arm .eq (.movReg XZR r1) (.movReg XZR r2) false 0 = none ∧
    lowerDiamond1Arm .eq (.movReg XZR r1) false 0 = none := by
  decide

/-! ============================================================================
    Part 9: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.invertCond_eval_neg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms invertCond_eval_neg

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.invertCond_bit4_xor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms invertCond_bit4_xor

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.stepInst_trapFree_totality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stepInst_trapFree_totality

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.stepInst_preservesNzcv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stepInst_preservesNzcv

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.classifyDiamondArm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms classifyDiamondArm_sound

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.lowerDiamond2Arm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowerDiamond2Arm_sound

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.lowerDiamond2Arm_preserves_nzcv_and_trapFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowerDiamond2Arm_preserves_nzcv_and_trapFree

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.lowerDiamond1Arm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowerDiamond1Arm_sound

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.lowerNeonCselDiamond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowerNeonCselDiamond_sound

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.lowerDiamond2Arm_compositional_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowerDiamond2Arm_compositional_next

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.speculateDiamond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms speculateDiamond_sound

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.neg_01_al_bit0_flip_does_not_negate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_01_al_bit0_flip_does_not_negate

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.neg_02_flag_clobber_adds_breaks_speculation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_02_flag_clobber_adds_breaks_speculation

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.neg_03_trapping_div_by_zero_speculation_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_03_trapping_div_by_zero_speculation_unsound

/-- info: 'ZedVerify.W92.Arm64BranchToCselNzcvSound.neg_07_war_temp_clobber_breaks_speculation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_07_war_temp_clobber_breaks_speculation

end ZedVerify.W92.Arm64BranchToCselNzcvSound
