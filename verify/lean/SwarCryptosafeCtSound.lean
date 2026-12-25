/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  `@cryptosafe` Policy Rejection of Secret-Indexed LUTs & Branches,
  SWAR Constant-Time Lowering, Hardware DOIT/DIT/`Zkt` Opcode Whitelist,
  Padded Loops, Return Wiping, and End-to-End Trace Invariance

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SwarCryptosafeCtSound.lean
  Mirrors:
    - `zed/selfhost/check/effects/cryptosafe_leak.zed`
        (`E_CRYPTOSAFE_SECRET_INDEX`, `E_CRYPTOSAFE_SECRET_LOOP`)
    - `zed/selfhost/codegen/match_gen/lut.zed`
        (dense `.rodata` LUT packing & `@cryptosafe` LUT exclusion)
    - `zed/selfhost/rt/codec_text_bin/swar.zed`
        (`swar_splat`, `swar_has_zero`, 8-lane 64-bit SWAR operations)
    - `zed/backend/mop_verify/cryptosafe_doit.zed`
        (`CryptoIsa` = `#x86Doit | #arm64Dit | #riscvZkt`, `DoitOpcodeClass`,
         PC-independence, address-independence, branchless `cmov`/`csel`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Security Lattice, Hardware DOIT/DIT/`Zkt` ISA Model,
             Microarchitectural Leakage Trace, and Low-Equivalence Algebra
    Part 2 — SWAR / Low-ZIR Instruction & Statement AST, Big-Step
             Operational Semantics, and Trace Composition Laws
    Part 3 — Executable `@cryptosafe` Policy Checker, Secret Taint Analysis,
             and Policy-Acceptance / Rejection Specification
    Part 4 — Single-Step, Loop, Full-Scan LUT, and End-to-End Constant-Time
             Trace Invariance & Non-Interference Soundness Theorems
    Part 5 — Verified `@cryptosafe` Lowering Passes (Secret Branch -> `ctSelect`,
             Secret-Indexed LUT -> SWAR Full-Scan, Secret-Stop -> Padded Loop,
             and Return Wiping) & End-to-End Pipeline Soundness
    Part 6 — Bit-Exact 64-Bit SWAR & Branchless Constant-Time Primitives
             (`UInt8`/`UInt64` Algebraic & Exhaustive Kernel Proofs)
    Part 7 — Constructive Negative-Control Counterexamples (12 theorems
             proving strict necessity of every `@cryptosafe` policy rule)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SwarCryptosafeCtSound.lean
-/

namespace ZedVerify.SwarCryptosafeCtSound

/-! ============================================================================
    Part 1: Security Lattice, Hardware DOIT/DIT/`Zkt` ISA Model,
            Microarchitectural Leakage Trace, and Low-Equivalence Algebra
    ============================================================================ -/

/-- Virtual register identifier in Low-ZIR / SWAR-IR. -/
abbrev VReg := Nat

/-- Flat memory word address. -/
abbrev Addr := Nat

/-- Read-only `.rodata` lookup-table identifier. -/
abbrev TableId := Nat

/-- Two-point confidentiality lattice: `pub < secret`. -/
inductive SecLevel where
  | pub
  | secret
  deriving DecidableEq, Repr

namespace SecLevel

/-- Security lattice join (least upper bound): any secret input taints the output. -/
def join : SecLevel → SecLevel → SecLevel
  | .pub, .pub => .pub
  | _, _ => .secret

/-- Security lattice meet (greatest lower bound). -/
def meet : SecLevel → SecLevel → SecLevel
  | .secret, .secret => .secret
  | _, _ => .pub

/-- Lattice partial order (`pub ≤ pub`, `pub ≤ secret`, `secret ≤ secret`). -/
def le : SecLevel → SecLevel → Bool
  | .pub, _ => true
  | .secret, .secret => true
  | .secret, .pub => false

/-- Predicate asserting a security level is strictly public. -/
def isPublic : SecLevel → Bool
  | .pub => true
  | .secret => false

/-- Predicate asserting a security level is secret. -/
def isSecret : SecLevel → Bool
  | .pub => false
  | .secret => true

theorem join_comm (a b : SecLevel) : join a b = join b a := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : SecLevel) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_idem (a : SecLevel) : join a a = a := by
  cases a <;> rfl

theorem join_public_left (a : SecLevel) : join .pub a = a := by
  cases a <;> rfl

theorem join_public_right (a : SecLevel) : join a .pub = a := by
  cases a <;> rfl

theorem join_secret_left (a : SecLevel) : join .secret a = .secret := by
  cases a <;> rfl

theorem join_secret_right (a : SecLevel) : join a .secret = .secret := by
  cases a <;> rfl

theorem join_eq_public_iff (a b : SecLevel) :
    join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> decide

theorem join_eq_secret_iff (a b : SecLevel) :
    join a b = .secret ↔ a = .secret ∨ b = .secret := by
  cases a <;> cases b <;> decide

theorem meet_comm (a b : SecLevel) : meet a b = meet b a := by
  cases a <;> cases b <;> rfl

theorem meet_assoc (a b c : SecLevel) : meet (meet a b) c = meet a (meet b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem meet_idem (a : SecLevel) : meet a a = a := by
  cases a <;> rfl

theorem meet_secret_left (a : SecLevel) : meet .secret a = a := by
  cases a <;> rfl

theorem meet_secret_right (a : SecLevel) : meet a .secret = a := by
  cases a <;> rfl

theorem meet_public_left (a : SecLevel) : meet .pub a = .pub := by
  cases a <;> rfl

theorem meet_public_right (a : SecLevel) : meet a .pub = .pub := by
  cases a <;> rfl

theorem join_meet_absorb (a b : SecLevel) : join a (meet a b) = a := by
  cases a <;> cases b <;> rfl

theorem meet_join_absorb (a b : SecLevel) : meet a (join a b) = a := by
  cases a <;> cases b <;> rfl

theorem le_refl (a : SecLevel) : le a a = true := by
  cases a <;> rfl

theorem le_trans (a b c : SecLevel) (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le]

theorem le_antisymm (a b : SecLevel) (hab : le a b = true) (hba : le b a = true) :
    a = b := by
  cases a <;> cases b <;> simp_all [le]

theorem le_public_right_eq (a : SecLevel) (h : le a .pub = true) : a = .pub := by
  cases a <;> simp_all [le]

theorem le_join_left (a b : SecLevel) : le a (join a b) = true := by
  cases a <;> cases b <;> rfl

theorem le_join_right (a b : SecLevel) : le b (join a b) = true := by
  cases a <;> cases b <;> rfl

theorem join_le_iff (a b c : SecLevel) :
    le (join a b) c = true ↔ le a c = true ∧ le b c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_mono_join (a₁ a₂ b₁ b₂ : SecLevel)
    (ha : le a₁ a₂ = true) (hb : le b₁ b₂ = true) :
    le (join a₁ b₁) (join a₂ b₂) = true := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [le, join]

theorem isPublic_iff (a : SecLevel) : isPublic a = true ↔ a = .pub := by
  cases a <;> decide

theorem isSecret_iff (a : SecLevel) : isSecret a = true ↔ a = .secret := by
  cases a <;> decide

theorem isPublic_neg_isSecret (a : SecLevel) : isPublic a = !(isSecret a) := by
  cases a <;> rfl

end SecLevel

/-- Target ISA constant-time execution profile (mirrors `cryptosafe_doit.zed`). -/
inductive CryptoIsa where
  | x86Doit
  | arm64Dit
  | riscvZkt
  deriving DecidableEq, Repr

/-- Active hardware execution mode (ISA + whether hardware DIT/DOIT bit is set). -/
structure HwMode where
  isa : CryptoIsa
  ditActive : Bool
  deriving DecidableEq, Repr

/-- Constant-time opcode classification matching `DoitOpcodeClass`. -/
inductive CtOpClass where
  | ctFixed
  | ctDitMul
  | varTime
  deriving DecidableEq, Repr

/-- ALU and SWAR operations in the Low-ZIR / SWAR-IR machine. -/
inductive AluOp where
  | add
  | sub
  | bitAnd
  | bitOr
  | bitXor
  | bitNot
  | shlImm (amt : Nat)
  | shrImm (amt : Nat)
  | eqBit
  | ltBit
  | swarSplat
  | swarHasZero
  | swarAsciiMask
  | swarXorEq
  | swarByteLane (lane : Nat)
  | mul
  | udiv
  | urem
  | varShift
  | fdiv
  deriving DecidableEq, Repr

/-- Classifies each `AluOp` into `ctFixed`, `ctDitMul`, or `varTime`. -/
def aluOpClass : AluOp → CtOpClass
  | .add           => .ctFixed
  | .sub           => .ctFixed
  | .bitAnd        => .ctFixed
  | .bitOr         => .ctFixed
  | .bitXor        => .ctFixed
  | .bitNot        => .ctFixed
  | .shlImm _      => .ctFixed
  | .shrImm _      => .ctFixed
  | .eqBit         => .ctFixed
  | .ltBit         => .ctFixed
  | .swarSplat     => .ctFixed
  | .swarHasZero   => .ctFixed
  | .swarAsciiMask => .ctFixed
  | .swarXorEq     => .ctFixed
  | .swarByteLane _ => .ctFixed
  | .mul           => .ctDitMul
  | .udiv          => .varTime
  | .urem          => .varTime
  | .varShift      => .varTime
  | .fdiv          => .varTime

/-- Whether `op` is guaranteed data-independent timing under `hw` on secret operands. -/
def opIsCtOnSecret (hw : HwMode) (op : AluOp) : Bool :=
  match aluOpClass op with
  | .ctFixed  => true
  | .ctDitMul => hw.isa == .riscvZkt || hw.ditActive
  | .varTime  => false

/-- Constant-time fixed latency (cycles) for fixed-time ops. -/
def fixedOpLatency : AluOp → Nat
  | .add            => 1
  | .sub            => 1
  | .bitAnd         => 1
  | .bitOr          => 1
  | .bitXor         => 1
  | .bitNot         => 1
  | .shlImm _       => 1
  | .shrImm _       => 1
  | .eqBit          => 1
  | .ltBit          => 1
  | .swarSplat      => 2
  | .swarHasZero    => 3
  | .swarAsciiMask  => 1
  | .swarXorEq      => 4
  | .swarByteLane _ => 1
  | .mul            => 3
  | .udiv           => 20
  | .urem           => 20
  | .varShift       => 2
  | .fdiv           => 14

/-- Data-dependent microarchitectural cycle latency model. -/
def opLatency (hw : HwMode) (op : AluOp) (v1 v2 : Nat) : Nat :=
  match aluOpClass op with
  | .ctFixed => fixedOpLatency op
  | .ctDitMul =>
      if hw.isa == .riscvZkt || hw.ditActive then 3
      else if v1 == 0 || v2 == 0 then 1 else 3
  | .varTime =>
      match op with
      | .udiv     => if v2 == 0 then 1 else 10 + (v1 % 8) + (v2 % 4)
      | .urem     => if v2 == 0 then 1 else 10 + (v1 % 8) + (v2 % 4)
      | .varShift => 1 + (v2 % 64)
      | .fdiv     => 8 + (v1 % 6) + (v2 % 6)
      | _         => fixedOpLatency op

theorem opLatency_ct_independent (hw : HwMode) (op : AluOp)
    (hct : opIsCtOnSecret hw op = true) (v1 v2 w1 w2 : Nat) :
    opLatency hw op v1 v2 = opLatency hw op w1 w2 := by
  unfold opIsCtOnSecret at hct
  unfold opLatency
  cases hcls : aluOpClass op with
  | ctFixed => rfl
  | ctDitMul =>
      rw [hcls] at hct
      simp [hct]
  | varTime =>
      rw [hcls] at hct
      simp at hct

theorem opLatency_public_eq (hw : HwMode) (op : AluOp) (v1 v2 : Nat) :
    opLatency hw op v1 v2 = opLatency hw op v1 v2 := rfl

theorem opIsCtOnSecret_swar_all (hw : HwMode) (lane : Nat) :
    opIsCtOnSecret hw .swarSplat = true ∧
    opIsCtOnSecret hw .swarHasZero = true ∧
    opIsCtOnSecret hw .swarAsciiMask = true ∧
    opIsCtOnSecret hw .swarXorEq = true ∧
    opIsCtOnSecret hw (.swarByteLane lane) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem opIsCtOnSecret_riscvZkt_mul (dit : Bool) :
    opIsCtOnSecret { isa := .riscvZkt, ditActive := dit } .mul = true := rfl

theorem opIsCtOnSecret_x86_mul_dit_true :
    opIsCtOnSecret { isa := .x86Doit, ditActive := true } .mul = true := rfl

theorem opIsCtOnSecret_x86_mul_dit_false :
    opIsCtOnSecret { isa := .x86Doit, ditActive := false } .mul = false := rfl

theorem opIsCtOnSecret_arm64_mul_dit_false :
    opIsCtOnSecret { isa := .arm64Dit, ditActive := false } .mul = false := rfl

/-- Microarchitectural side-channel leakage event emitted by each machine step. -/
inductive CtEvent where
  | evConst (imm : Nat)
  | evMov
  | evAlu (op : AluOp) (cycles : Nat)
  | evCtSelect
  | evMemLoad (addr : Addr)
  | evMemStore (addr : Addr)
  | evLutLookup (tableId : TableId) (idx : Nat)
  | evBranch (taken : Bool)
  | evLoopIter (iter : Nat)
  | evWhileCond (cont : Bool)
  | evWipeReg (r : VReg)
  | evWipeMem (addr : Addr)
  deriving DecidableEq, Repr

abbrev Trace := List CtEvent
abbrev RegFile := VReg → Nat
abbrev Mem := Addr → Nat
abbrev LutStore := TableId → Nat → Nat

def RegFile.set (rf : RegFile) (r : VReg) (v : Nat) : RegFile :=
  fun r' => if r' == r then v else rf r'

def Mem.set (m : Mem) (a : Addr) (v : Nat) : Mem :=
  fun a' => if a' == a then v else m a'

theorem RegFile.set_eq (rf : RegFile) (r : VReg) (v : Nat) :
    (rf.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) (r r' : VReg) (v : Nat) (h : r' ≠ r) :
    (rf.set r v) r' = rf r' := by
  simp [RegFile.set, h]

theorem Mem.set_eq (m : Mem) (a : Addr) (v : Nat) :
    (m.set a v) a = v := by
  simp [Mem.set]

theorem Mem.set_ne (m : Mem) (a a' : Addr) (v : Nat) (h : a' ≠ a) :
    (m.set a v) a' = m a' := by
  simp [Mem.set, h]

structure State where
  regs : RegFile
  mem  : Mem
  luts : LutStore
  hw   : HwMode

structure TypingEnv where
  regSec : VReg → SecLevel
  memSec : Addr → SecLevel

structure LowEq (Γ : TypingEnv) (s₁ s₂ : State) : Prop where
  hw_eq   : s₁.hw = s₂.hw
  luts_eq : s₁.luts = s₂.luts
  regs_eq : ∀ r, Γ.regSec r = .pub → s₁.regs r = s₂.regs r
  mem_eq  : ∀ a, Γ.memSec a = .pub → s₁.mem a = s₂.mem a

theorem LowEq.refl (Γ : TypingEnv) (s : State) : LowEq Γ s s :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem LowEq.symm {Γ : TypingEnv} {s₁ s₂ : State} (h : LowEq Γ s₁ s₂) :
    LowEq Γ s₂ s₁ :=
  ⟨h.hw_eq.symm, h.luts_eq.symm,
   fun r hr => (h.regs_eq r hr).symm,
   fun a ha => (h.mem_eq a ha).symm⟩

theorem LowEq.trans {Γ : TypingEnv} {s₁ s₂ s₃ : State}
    (h12 : LowEq Γ s₁ s₂) (h23 : LowEq Γ s₂ s₃) : LowEq Γ s₁ s₃ :=
  ⟨h12.hw_eq.trans h23.hw_eq,
   h12.luts_eq.trans h23.luts_eq,
   fun r hr => (h12.regs_eq r hr).trans (h23.regs_eq r hr),
   fun a ha => (h12.mem_eq a ha).trans (h23.mem_eq a ha)⟩

theorem LowEq.set_reg_secret {Γ : TypingEnv} {s₁ s₂ : State}
    (h : LowEq Γ s₁ s₂) (r : VReg) (hsec : Γ.regSec r = .secret) (v₁ v₂ : Nat) :
    LowEq Γ { s₁ with regs := s₁.regs.set r v₁ } { s₂ with regs := s₂.regs.set r v₂ } := by
  refine ⟨h.hw_eq, h.luts_eq, ?_, h.mem_eq⟩
  intro r' hr'
  by_cases heq : r' = r
  · subst heq
    rw [hsec] at hr'
    cases hr'
  · simp [RegFile.set, heq, h.regs_eq r' hr']

theorem LowEq.set_reg_eq {Γ : TypingEnv} {s₁ s₂ : State}
    (h : LowEq Γ s₁ s₂) (r : VReg) (v : Nat) :
    LowEq Γ { s₁ with regs := s₁.regs.set r v } { s₂ with regs := s₂.regs.set r v } := by
  refine ⟨h.hw_eq, h.luts_eq, ?_, h.mem_eq⟩
  intro r' hr'
  by_cases heq : r' = r
  · subst heq; simp [RegFile.set]
  · simp [RegFile.set, heq, h.regs_eq r' hr']

theorem LowEq.set_mem_secret {Γ : TypingEnv} {s₁ s₂ : State}
    (h : LowEq Γ s₁ s₂) (a : Addr) (hsec : Γ.memSec a = .secret) (v₁ v₂ : Nat) :
    LowEq Γ { s₁ with mem := s₁.mem.set a v₁ } { s₂ with mem := s₂.mem.set a v₂ } := by
  refine ⟨h.hw_eq, h.luts_eq, h.regs_eq, ?_⟩
  intro a' ha'
  by_cases heq : a' = a
  · subst heq
    rw [hsec] at ha'
    cases ha'
  · simp [Mem.set, heq, h.mem_eq a' ha']

theorem LowEq.set_mem_eq {Γ : TypingEnv} {s₁ s₂ : State}
    (h : LowEq Γ s₁ s₂) (a : Addr) (v : Nat) :
    LowEq Γ { s₁ with mem := s₁.mem.set a v } { s₂ with mem := s₂.mem.set a v } := by
  refine ⟨h.hw_eq, h.luts_eq, h.regs_eq, ?_⟩
  intro a' ha'
  by_cases heq : a' = a
  · subst heq; simp [Mem.set]
  · simp [Mem.set, heq, h.mem_eq a' ha']

theorem LowEq.weaken {Γ₁ Γ₂ : TypingEnv} {s₁ s₂ : State}
    (hreg : ∀ r, SecLevel.le (Γ₁.regSec r) (Γ₂.regSec r) = true)
    (hmem : ∀ a, SecLevel.le (Γ₁.memSec a) (Γ₂.memSec a) = true)
    (h : LowEq Γ₁ s₁ s₂) : LowEq Γ₂ s₁ s₂ := by
  refine ⟨h.hw_eq, h.luts_eq, ?_, ?_⟩
  · intro r hr
    have h1 := hreg r
    rw [hr] at h1
    exact h.regs_eq r (SecLevel.le_public_right_eq _ h1)
  · intro a ha
    have h1 := hmem a
    rw [ha] at h1
    exact h.mem_eq a (SecLevel.le_public_right_eq _ h1)

/-! ============================================================================
    Part 2: SWAR / Low-ZIR Instruction & Statement AST, Big-Step
            Operational Semantics, and Trace Composition Laws
    ============================================================================ -/

def swarLoNat : Nat := 0x0101010101010101
def swarHiNat : Nat := 0x8080808080808080
def wordMod   : Nat := 1 <<< 64

def evalAlu (op : AluOp) (v1 v2 : Nat) : Nat :=
  match op with
  | .add            => (v1 + v2) % wordMod
  | .sub            => (v1 + wordMod - (v2 % wordMod)) % wordMod
  | .bitAnd         => v1 &&& v2
  | .bitOr          => v1 ||| v2
  | .bitXor         => v1 ^^^ v2
  | .bitNot         => (wordMod - 1) ^^^ (v1 % wordMod)
  | .shlImm amt     => (v1 <<< (amt % 64)) % wordMod
  | .shrImm amt     => v1 >>> (amt % 64)
  | .eqBit          => if v1 == v2 then 1 else 0
  | .ltBit          => if v1 < v2 then 1 else 0
  | .swarSplat      => ((v1 &&& 0xFF) * swarLoNat) % wordMod
  | .swarHasZero    =>
      let x := v1 % wordMod
      let subLo := (x + wordMod - swarLoNat) % wordMod
      let notX := (wordMod - 1) ^^^ x
      subLo &&& notX &&& swarHiNat
  | .swarAsciiMask  => v1 &&& swarHiNat
  | .swarXorEq      =>
      let bcast := ((v2 &&& 0xFF) * swarLoNat) % wordMod
      let x := (v1 % wordMod) ^^^ bcast
      let subLo := (x + wordMod - swarLoNat) % wordMod
      let notX := (wordMod - 1) ^^^ x
      subLo &&& notX &&& swarHiNat
  | .swarByteLane lane => (v1 >>> ((lane % 8) * 8)) &&& 0xFF
  | .mul            => (v1 * v2) % wordMod
  | .udiv           => if v2 == 0 then 0 else v1 / v2
  | .urem           => if v2 == 0 then 0 else v1 % v2
  | .varShift       => v1 >>> (v2 % 64)
  | .fdiv           => if v2 == 0 then 0 else v1 / v2

inductive Instr where
  | const (dst : VReg) (imm : Nat)
  | mov (dst src : VReg)
  | alu (dst : VReg) (op : AluOp) (lhs rhs : VReg)
  | ctSelect (dst cond tVal fVal : VReg)
  | load (dst addrReg : VReg)
  | store (addrReg valReg : VReg)
  | lutLookup (dst : VReg) (tableId : TableId) (idxReg : VReg)
  | swarFullScanLut (dst : VReg) (tableId : TableId) (tableLen : Nat) (idxReg : VReg)
  | wipeReg (r : VReg)
  | wipeMem (addrReg : VReg)
  deriving DecidableEq, Repr

def evalFullScanLutAux (luts : LutStore) (tableId : TableId) (idx : Nat) :
    Nat → Nat → Nat × Trace
  | 0, acc => (acc, [])
  | k + 1, acc =>
      let (accPrev, trPrev) := evalFullScanLutAux luts tableId idx k acc
      let entry := luts tableId k
      let accNext := if idx == k then entry else accPrev
      (accNext, trPrev ++ [.evLutLookup tableId k, .evCtSelect])

def evalFullScanLut (luts : LutStore) (tableId : TableId) (tableLen : Nat) (idx : Nat) :
    Nat × Trace :=
  evalFullScanLutAux luts tableId idx tableLen 0

def fullScanLutTrace (tableId : TableId) : Nat → Trace
  | 0     => []
  | k + 1 => fullScanLutTrace tableId k ++ [.evLutLookup tableId k, .evCtSelect]

theorem evalFullScanLutAux_trace_eq (luts : LutStore) (tableId : TableId)
    (idx : Nat) (len acc : Nat) :
    (evalFullScanLutAux luts tableId idx len acc).2 = fullScanLutTrace tableId len := by
  induction len generalizing acc with
  | zero => rfl
  | succ k ih =>
      simp [evalFullScanLutAux, fullScanLutTrace, ih]

theorem evalFullScanLut_trace_indep (luts₁ luts₂ : LutStore) (tableId : TableId)
    (tableLen idx₁ idx₂ : Nat) :
    (evalFullScanLut luts₁ tableId tableLen idx₁).2 =
    (evalFullScanLut luts₂ tableId tableLen idx₂).2 := by
  simp [evalFullScanLut, evalFullScanLutAux_trace_eq]

theorem evalFullScanLutAux_val_ge (luts : LutStore) (tableId : TableId)
    (idx len acc : Nat) (hge : len ≤ idx) :
    (evalFullScanLutAux luts tableId idx len acc).1 = acc := by
  induction len generalizing acc with
  | zero => rfl
  | succ k ih =>
      have hk : k ≤ idx := Nat.le_trans (Nat.le_succ k) hge
      have hne : idx ≠ k := Nat.ne_of_gt hge
      simp [evalFullScanLutAux, ih acc hk, hne]

theorem evalFullScanLutAux_val_lt (luts : LutStore) (tableId : TableId)
    (idx len acc : Nat) (hlt : idx < len) :
    (evalFullScanLutAux luts tableId idx len acc).1 = luts tableId idx := by
  induction len generalizing acc with
  | zero => cases hlt
  | succ k ih =>
      by_cases heq : idx = k
      · subst heq
        simp [evalFullScanLutAux]
      · have hlt' : idx < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) heq
        simp [evalFullScanLutAux, heq, ih acc hlt']

theorem evalFullScanLut_val_eq (luts : LutStore) (tableId : TableId)
    (tableLen idx : Nat) (hlt : idx < tableLen) :
    (evalFullScanLut luts tableId tableLen idx).1 = luts tableId idx :=
  evalFullScanLutAux_val_lt luts tableId idx tableLen 0 hlt

def evalInstr (i : Instr) (s : State) : State × Trace :=
  match i with
  | .const dst imm =>
      ({ s with regs := s.regs.set dst imm }, [.evConst imm])
  | .mov dst src =>
      ({ s with regs := s.regs.set dst (s.regs src) }, [.evMov])
  | .alu dst op lhs rhs =>
      let v1 := s.regs lhs
      let v2 := s.regs rhs
      let res := evalAlu op v1 v2
      let cyc := opLatency s.hw op v1 v2
      ({ s with regs := s.regs.set dst res }, [.evAlu op cyc])
  | .ctSelect dst cond tVal fVal =>
      let res := if s.regs cond != 0 then s.regs tVal else s.regs fVal
      ({ s with regs := s.regs.set dst res }, [.evCtSelect])
  | .load dst addrReg =>
      let a := s.regs addrReg
      ({ s with regs := s.regs.set dst (s.mem a) }, [.evMemLoad a])
  | .store addrReg valReg =>
      let a := s.regs addrReg
      let v := s.regs valReg
      ({ s with mem := s.mem.set a v }, [.evMemStore a])
  | .lutLookup dst tableId idxReg =>
      let idx := s.regs idxReg
      let v := s.luts tableId idx
      ({ s with regs := s.regs.set dst v }, [.evLutLookup tableId idx])
  | .swarFullScanLut dst tableId tableLen idxReg =>
      let idx := s.regs idxReg
      let (v, tr) := evalFullScanLut s.luts tableId tableLen idx
      ({ s with regs := s.regs.set dst v }, tr)
  | .wipeReg r =>
      ({ s with regs := s.regs.set r 0 }, [.evWipeReg r])
  | .wipeMem addrReg =>
      let a := s.regs addrReg
      ({ s with mem := s.mem.set a 0 }, [.evWipeMem a])

inductive Stmt where
  | nop
  | instr (i : Instr)
  | seq (s1 s2 : Stmt)
  | branch (cond : VReg) (thenBr elseBr : Stmt)
  | countedLoop (bound : Nat) (body : Stmt)
  | whileLoop (cond : VReg) (fuel : Nat) (body : Stmt)
  | paddedLoop (bound : Nat) (stopCond : VReg) (doneReg : VReg) (dstReg : VReg) (stepBody : Stmt)
  | cryptosafeBlock (body : Stmt) (wipeRegs : List VReg)
  deriving DecidableEq, Repr

def evalWipeList : List VReg → State → State × Trace
  | [], s => (s, [])
  | r :: rs, s =>
      let s1 := { s with regs := s.regs.set r 0 }
      let (s2, tr2) := evalWipeList rs s1
      (s2, .evWipeReg r :: tr2)

theorem evalWipeList_trace (rs : List VReg) (s : State) :
    (evalWipeList rs s).2 = rs.map CtEvent.evWipeReg := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
      simp [evalWipeList, ih]

theorem evalWipeList_zeroes_mem (rs : List VReg) (s : State) (r : VReg) (hmem : r ∈ rs) :
    (evalWipeList rs s).1.regs r = 0 := by
  induction rs generalizing s with
  | nil => cases hmem
  | cons r0 rs ih =>
      simp [evalWipeList]
      cases hmem with
      | head =>
          clear ih
          suffices ∀ (l : List VReg) (st : State), st.regs r = 0 →
              (evalWipeList l st).1.regs r = 0 by
            exact this rs _ (RegFile.set_eq s.regs r 0)
          intro l
          induction l with
          | nil => intro st hst; exact hst
          | cons r1 l' ihl =>
              intro st hst
              simp [evalWipeList]
              apply ihl
              by_cases heq : r = r1
              · subst heq; exact RegFile.set_eq st.regs r 0
              · dsimp; rw [RegFile.set_ne st.regs r1 r 0 heq]; exact hst
      | tail _ htail =>
          exact ih _ htail

def evalCountedLoop (evalBody : State → State × Trace) : Nat → Nat → State → State × Trace
  | 0, _, s => (s, [])
  | n + 1, idx, s =>
      let (s1, tr1) := evalBody s
      let (s2, tr2) := evalCountedLoop evalBody n (idx + 1) s1
      (s2, (.evLoopIter idx :: tr1) ++ tr2)

def evalWhileLoop (cond : VReg) (evalBody : State → State × Trace) : Nat → State → State × Trace
  | 0, s => (s, [])
  | f + 1, s =>
      if s.regs cond != 0 then
        let (s1, tr1) := evalBody s
        let (s2, tr2) := evalWhileLoop cond evalBody f s1
        (s2, (.evWhileCond true :: tr1) ++ tr2)
      else
        (s, [.evWhileCond false])

def evalPaddedLoop (stopCond doneReg dstReg : VReg) (evalBody : State → State × Trace) :
    Nat → Nat → State → State × Trace
  | 0, _, s => (s, [])
  | n + 1, idx, s =>
      let oldDst := s.regs dstReg
      let alreadyDone := s.regs doneReg != 0
      let stopNow := s.regs stopCond != 0
      let nextDoneVal := if alreadyDone || stopNow then 1 else 0
      let (sBody, trBody) := evalBody s
      let candDst := sBody.regs dstReg
      let commitDst := if alreadyDone then oldDst else candDst
      let s1 := { sBody with
        regs := (sBody.regs.set doneReg nextDoneVal).set dstReg commitDst
      }
      let (s2, tr2) := evalPaddedLoop stopCond doneReg dstReg evalBody n (idx + 1) s1
      (s2, (.evLoopIter idx :: trBody) ++ [.evCtSelect, .evCtSelect] ++ tr2)

def evalStmt : Stmt → State → State × Trace
  | .nop, s => (s, [])
  | .instr i, s => evalInstr i s
  | .seq s1 s2, s =>
      let (st1, tr1) := evalStmt s1 s
      let (st2, tr2) := evalStmt s2 st1
      (st2, tr1 ++ tr2)
  | .branch cond tBr eBr, s =>
      if s.regs cond != 0 then
        let (st1, tr1) := evalStmt tBr s
        (st1, .evBranch true :: tr1)
      else
        let (st1, tr1) := evalStmt eBr s
        (st1, .evBranch false :: tr1)
  | .countedLoop bound body, s =>
      evalCountedLoop (evalStmt body) bound 0 s
  | .whileLoop cond fuel body, s =>
      evalWhileLoop cond (evalStmt body) fuel s
  | .paddedLoop bound stopCond doneReg dstReg stepBody, s =>
      evalPaddedLoop stopCond doneReg dstReg (evalStmt stepBody) bound 0 s
  | .cryptosafeBlock body wipeRegs, s =>
      let (st1, tr1) := evalStmt body s
      let (st2, tr2) := evalWipeList wipeRegs st1
      (st2, tr1 ++ tr2)

theorem evalInstr_preserves_hw_luts (i : Instr) (s : State) :
    (evalInstr i s).1.hw = s.hw ∧ (evalInstr i s).1.luts = s.luts := by
  cases i <;> simp [evalInstr]

theorem evalWipeList_preserves_hw_luts (rs : List VReg) (s : State) :
    (evalWipeList rs s).1.hw = s.hw ∧ (evalWipeList rs s).1.luts = s.luts := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
      simp [evalWipeList]
      exact ih _

theorem evalCountedLoop_preserves_hw_luts (f : State → State × Trace)
    (hf : ∀ st, (f st).1.hw = st.hw ∧ (f st).1.luts = st.luts)
    (n idx : Nat) (s : State) :
    (evalCountedLoop f n idx s).1.hw = s.hw ∧
    (evalCountedLoop f n idx s).1.luts = s.luts := by
  induction n generalizing idx s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      simp [evalCountedLoop]
      have h1 := hf s
      have h2 := ih (idx + 1) (f s).1
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem evalWhileLoop_preserves_hw_luts (cond : VReg) (f : State → State × Trace)
    (hf : ∀ st, (f st).1.hw = st.hw ∧ (f st).1.luts = st.luts)
    (fuel : Nat) (s : State) :
    (evalWhileLoop cond f fuel s).1.hw = s.hw ∧
    (evalWhileLoop cond f fuel s).1.luts = s.luts := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
      unfold evalWhileLoop
      split
      · have h1 := hf s
        have h2 := ih (f s).1
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      · exact ⟨rfl, rfl⟩

theorem evalPaddedLoop_preserves_hw_luts (stopCond doneReg dstReg : VReg)
    (f : State → State × Trace)
    (hf : ∀ st, (f st).1.hw = st.hw ∧ (f st).1.luts = st.luts)
    (n idx : Nat) (s : State) :
    (evalPaddedLoop stopCond doneReg dstReg f n idx s).1.hw = s.hw ∧
    (evalPaddedLoop stopCond doneReg dstReg f n idx s).1.luts = s.luts := by
  induction n generalizing idx s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      simp only [evalPaddedLoop]
      have h1 := hf s
      have h2 := ih (idx + 1) { (f s).1 with
        regs := ((f s).1.regs.set doneReg
          (if (s.regs doneReg != 0) || (s.regs stopCond != 0) then 1 else 0)).set dstReg
          (if (s.regs doneReg != 0) then s.regs dstReg else (f s).1.regs dstReg) }
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem evalStmt_preserves_hw_luts (stmt : Stmt) (s : State) :
    (evalStmt stmt s).1.hw = s.hw ∧ (evalStmt stmt s).1.luts = s.luts := by
  induction stmt generalizing s with
  | nop => exact ⟨rfl, rfl⟩
  | instr i => exact evalInstr_preserves_hw_luts i s
  | seq s1 s2 ih1 ih2 =>
      simp only [evalStmt]
      have h1 := ih1 s
      have h2 := ih2 (evalStmt s1 s).1
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  | branch cond tBr eBr iht ihe =>
      unfold evalStmt
      split
      · exact iht s
      · exact ihe s
  | countedLoop bound body ih =>
      exact evalCountedLoop_preserves_hw_luts (evalStmt body) ih bound 0 s
  | whileLoop cond fuel body ih =>
      exact evalWhileLoop_preserves_hw_luts cond (evalStmt body) ih fuel s
  | paddedLoop bound stopCond doneReg dstReg stepBody ih =>
      exact evalPaddedLoop_preserves_hw_luts stopCond doneReg dstReg (evalStmt stepBody) ih bound 0 s
  | cryptosafeBlock body wipeRegs ih =>
      simp only [evalStmt]
      have h1 := ih s
      have h2 := evalWipeList_preserves_hw_luts wipeRegs (evalStmt body s).1
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-! ============================================================================
    Part 3: Executable `@cryptosafe` Policy Checker & Taint Enforcement
    ============================================================================ -/

inductive PolicyError where
  | secretLutIndex (tableId : TableId) (idxReg : VReg)
  | secretMemAddress (addrReg : VReg)
  | secretBranch (cond : VReg)
  | secretWhileGuard (cond : VReg)
  | varTimeSecretOp (op : AluOp)
  | ditRequiredForSecretMul (isa : CryptoIsa)
  | secretToPublicReg (dst : VReg)
  | secretToPublicMem (addrReg : VReg)
  | paddedLoopPublicDest (r : VReg)
  deriving DecidableEq, Repr

inductive PolicyResult where
  | ok
  | reject (errs : List PolicyError)
  deriving DecidableEq, Repr

def PolicyResult.combine : PolicyResult → PolicyResult → PolicyResult
  | .ok, r => r
  | r, .ok => r
  | .reject e1, .reject e2 => .reject (e1 ++ e2)

theorem PolicyResult.combine_eq_ok_iff (r1 r2 : PolicyResult) :
    r1.combine r2 = .ok ↔ r1 = .ok ∧ r2 = .ok := by
  cases r1 <;> cases r2 <;> simp [PolicyResult.combine]

def PolicyResult.require (cond : Bool) (err : PolicyError) : PolicyResult :=
  if cond then .ok else .reject [err]

theorem PolicyResult.require_eq_ok_iff (cond : Bool) (err : PolicyError) :
    PolicyResult.require cond err = .ok ↔ cond = true := by
  cases cond <;> simp [PolicyResult.require]

def checkInstr (Γ : TypingEnv) (hw : HwMode) (i : Instr) : PolicyResult :=
  match i with
  | .const _ _ =>
      .ok
  | .mov dst src =>
      PolicyResult.require (SecLevel.le (Γ.regSec src) (Γ.regSec dst)) (.secretToPublicReg dst)
  | .alu dst op lhs rhs =>
      let inSec := SecLevel.join (Γ.regSec lhs) (Γ.regSec rhs)
      let flowCheck := PolicyResult.require (SecLevel.le inSec (Γ.regSec dst)) (.secretToPublicReg dst)
      let ctCheck :=
        match inSec with
        | .pub => .ok
        | .secret =>
            match aluOpClass op with
            | .ctFixed  => .ok
            | .ctDitMul =>
                PolicyResult.require (hw.isa == .riscvZkt || hw.ditActive)
                  (.ditRequiredForSecretMul hw.isa)
            | .varTime  => .reject [.varTimeSecretOp op]
      flowCheck.combine ctCheck
  | .ctSelect dst cond tVal fVal =>
      let inSec := SecLevel.join (Γ.regSec cond) (SecLevel.join (Γ.regSec tVal) (Γ.regSec fVal))
      PolicyResult.require (SecLevel.le inSec (Γ.regSec dst)) (.secretToPublicReg dst)
  | .load dst addrReg =>
      let addrCheck := PolicyResult.require (Γ.regSec addrReg == .pub) (.secretMemAddress addrReg)
      let dstCheck := PolicyResult.require (Γ.regSec dst == .secret) (.secretToPublicReg dst)
      addrCheck.combine dstCheck
  | .store addrReg valReg =>
      let addrCheck := PolicyResult.require (Γ.regSec addrReg == .pub) (.secretMemAddress addrReg)
      let valCheck := PolicyResult.require (Γ.regSec valReg == .pub) (.secretToPublicMem addrReg)
      addrCheck.combine valCheck
  | .lutLookup _dst tableId idxReg =>
      PolicyResult.require (Γ.regSec idxReg == .pub) (.secretLutIndex tableId idxReg)
  | .swarFullScanLut dst _tableId _tableLen idxReg =>
      PolicyResult.require (SecLevel.le (Γ.regSec idxReg) (Γ.regSec dst)) (.secretToPublicReg dst)
  | .wipeReg _ =>
      .ok
  | .wipeMem addrReg =>
      PolicyResult.require (Γ.regSec addrReg == .pub) (.secretMemAddress addrReg)

def checkStmt (Γ : TypingEnv) (hw : HwMode) : Stmt → PolicyResult
  | .nop => .ok
  | .instr i => checkInstr Γ hw i
  | .seq s1 s2 => (checkStmt Γ hw s1).combine (checkStmt Γ hw s2)
  | .branch cond tBr eBr =>
      let cCheck := PolicyResult.require (Γ.regSec cond == .pub) (.secretBranch cond)
      cCheck.combine ((checkStmt Γ hw tBr).combine (checkStmt Γ hw eBr))
  | .countedLoop _ body =>
      checkStmt Γ hw body
  | .whileLoop cond _ body =>
      let cCheck := PolicyResult.require (Γ.regSec cond == .pub) (.secretWhileGuard cond)
      cCheck.combine (checkStmt Γ hw body)
  | .paddedLoop _ stopCond doneReg dstReg stepBody =>
      let d1 := PolicyResult.require (SecLevel.le (Γ.regSec stopCond) (Γ.regSec doneReg))
                  (.paddedLoopPublicDest doneReg)
      let d2 := PolicyResult.require (SecLevel.le (Γ.regSec doneReg) (Γ.regSec dstReg))
                  (.paddedLoopPublicDest dstReg)
      (d1.combine d2).combine (checkStmt Γ hw stepBody)
  | .cryptosafeBlock body _ =>
      checkStmt Γ hw body

def PolicyAccepted (Γ : TypingEnv) (hw : HwMode) (s : Stmt) : Prop :=
  checkStmt Γ hw s = .ok

instance (Γ : TypingEnv) (hw : HwMode) (s : Stmt) : Decidable (PolicyAccepted Γ hw s) :=
  inferInstanceAs (Decidable (checkStmt Γ hw s = .ok))

/-! ============================================================================
    Part 4: Single-Step, Loop, Full-Scan LUT, and End-to-End Constant-Time
            Trace Invariance & Non-Interference Soundness Theorems
    ============================================================================ -/

theorem evalInstr_mov_ct_sound (Γ : TypingEnv) (hw : HwMode) (dst src : VReg)
    (s₁ s₂ : State) (hlow : LowEq Γ s₁ s₂)
    (hchk : checkInstr Γ hw (.mov dst src) = .ok) :
    (evalInstr (.mov dst src) s₁).2 = (evalInstr (.mov dst src) s₂).2 ∧
    LowEq Γ (evalInstr (.mov dst src) s₁).1 (evalInstr (.mov dst src) s₂).1 := by
  simp only [checkInstr, PolicyResult.require_eq_ok_iff] at hchk
  refine ⟨rfl, ?_⟩
  cases hdst : Γ.regSec dst with
  | secret =>
      exact hlow.set_reg_secret dst hdst (s₁.regs src) (s₂.regs src)
  | pub =>
      rw [hdst] at hchk
      have hsrc : Γ.regSec src = .pub := SecLevel.le_public_right_eq _ hchk
      have hval : s₁.regs src = s₂.regs src := hlow.regs_eq src hsrc
      simp only [evalInstr, hval]
      exact hlow.set_reg_eq dst (s₂.regs src)

theorem evalInstr_alu_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (dst : VReg) (op : AluOp) (lhs rhs : VReg)
    (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂)
    (hchk : checkInstr Γ hw (.alu dst op lhs rhs) = .ok) :
    (evalInstr (.alu dst op lhs rhs) s₁).2 = (evalInstr (.alu dst op lhs rhs) s₂).2 ∧
    LowEq Γ (evalInstr (.alu dst op lhs rhs) s₁).1 (evalInstr (.alu dst op lhs rhs) s₂).1 := by
  simp only [checkInstr, PolicyResult.combine_eq_ok_iff, PolicyResult.require_eq_ok_iff] at hchk
  rcases hchk with ⟨hflow, hct⟩
  have hhw2 : s₂.hw = hw := hlow.hw_eq.symm.trans hhw
  cases hin : SecLevel.join (Γ.regSec lhs) (Γ.regSec rhs) with
  | pub =>
      have ⟨hlhs, hrhs⟩ := (SecLevel.join_eq_public_iff _ _).mp hin
      have hv1 : s₁.regs lhs = s₂.regs lhs := hlow.regs_eq lhs hlhs
      have hv2 : s₁.regs rhs = s₂.regs rhs := hlow.regs_eq rhs hrhs
      refine ⟨?_, ?_⟩
      · simp only [evalInstr, hv1, hv2, hhw, hhw2]
      · simp only [evalInstr, hv1, hv2]
        exact hlow.set_reg_eq dst (evalAlu op (s₂.regs lhs) (s₂.regs rhs))
  | secret =>
      rw [hin] at hflow hct
      have hdst : Γ.regSec dst = .secret := by
        cases hd : Γ.regSec dst with
        | pub => rw [hd] at hflow; simp [SecLevel.le] at hflow
        | secret => rfl
      have hopCt : opIsCtOnSecret hw op = true := by
        unfold opIsCtOnSecret
        cases hcls : aluOpClass op with
        | ctFixed => rfl
        | ctDitMul =>
            rw [hcls] at hct
            simpa [PolicyResult.require_eq_ok_iff] using hct
        | varTime =>
            rw [hcls] at hct
            cases hct
      have hlat : opLatency s₁.hw op (s₁.regs lhs) (s₁.regs rhs) =
                  opLatency s₂.hw op (s₂.regs lhs) (s₂.regs rhs) := by
        rw [hhw, hhw2]
        exact opLatency_ct_independent hw op hopCt _ _ _ _
      refine ⟨?_, ?_⟩
      · simp only [evalInstr, hlat]
      · exact hlow.set_reg_secret dst hdst _ _

theorem evalInstr_ctSelect_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (dst cond tVal fVal : VReg)
    (s₁ s₂ : State) (hlow : LowEq Γ s₁ s₂)
    (hchk : checkInstr Γ hw (.ctSelect dst cond tVal fVal) = .ok) :
    (evalInstr (.ctSelect dst cond tVal fVal) s₁).2 =
      (evalInstr (.ctSelect dst cond tVal fVal) s₂).2 ∧
    LowEq Γ (evalInstr (.ctSelect dst cond tVal fVal) s₁).1
            (evalInstr (.ctSelect dst cond tVal fVal) s₂).1 := by
  simp only [checkInstr, PolicyResult.require_eq_ok_iff] at hchk
  refine ⟨rfl, ?_⟩
  cases hdst : Γ.regSec dst with
  | secret =>
      exact hlow.set_reg_secret dst hdst _ _
  | pub =>
      rw [hdst] at hchk
      have hall := SecLevel.le_public_right_eq _ hchk
      have ⟨hcond, htf⟩ := (SecLevel.join_eq_public_iff _ _).mp hall
      have ⟨htv, hfv⟩ := (SecLevel.join_eq_public_iff _ _).mp htf
      have hvc : s₁.regs cond = s₂.regs cond := hlow.regs_eq cond hcond
      have hvt : s₁.regs tVal = s₂.regs tVal := hlow.regs_eq tVal htv
      have hvf : s₁.regs fVal = s₂.regs fVal := hlow.regs_eq fVal hfv
      simp only [evalInstr, hvc, hvt, hvf]
      exact hlow.set_reg_eq dst (if s₂.regs cond != 0 then s₂.regs tVal else s₂.regs fVal)

theorem evalInstr_lutLookup_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (dst : VReg) (tableId : TableId) (idxReg : VReg)
    (s₁ s₂ : State) (hlow : LowEq Γ s₁ s₂)
    (hchk : checkInstr Γ hw (.lutLookup dst tableId idxReg) = .ok) :
    (evalInstr (.lutLookup dst tableId idxReg) s₁).2 =
      (evalInstr (.lutLookup dst tableId idxReg) s₂).2 ∧
    LowEq Γ (evalInstr (.lutLookup dst tableId idxReg) s₁).1
            (evalInstr (.lutLookup dst tableId idxReg) s₂).1 := by
  simp only [checkInstr, PolicyResult.require_eq_ok_iff, beq_iff_eq] at hchk
  have hidx : s₁.regs idxReg = s₂.regs idxReg := hlow.regs_eq idxReg hchk
  have hlut : s₁.luts = s₂.luts := hlow.luts_eq
  refine ⟨?_, ?_⟩
  · simp only [evalInstr, hidx]
  · have hreg := hlow.set_reg_eq dst (s₂.luts tableId (s₂.regs idxReg))
    simpa only [evalInstr, hidx, hlut] using hreg

theorem evalInstr_swarFullScanLut_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (dst : VReg) (tableId : TableId) (tableLen : Nat) (idxReg : VReg)
    (s₁ s₂ : State) (hlow : LowEq Γ s₁ s₂)
    (hchk : checkInstr Γ hw (.swarFullScanLut dst tableId tableLen idxReg) = .ok) :
    (evalInstr (.swarFullScanLut dst tableId tableLen idxReg) s₁).2 =
      (evalInstr (.swarFullScanLut dst tableId tableLen idxReg) s₂).2 ∧
    LowEq Γ (evalInstr (.swarFullScanLut dst tableId tableLen idxReg) s₁).1
            (evalInstr (.swarFullScanLut dst tableId tableLen idxReg) s₂).1 := by
  simp only [checkInstr, PolicyResult.require_eq_ok_iff] at hchk
  refine ⟨?_, ?_⟩
  · simp only [evalInstr]
    exact evalFullScanLut_trace_indep s₁.luts s₂.luts tableId tableLen (s₁.regs idxReg) (s₂.regs idxReg)
  · cases hdst : Γ.regSec dst with
    | secret =>
        exact hlow.set_reg_secret dst hdst _ _
    | pub =>
        rw [hdst] at hchk
        have hidxSec : Γ.regSec idxReg = .pub := SecLevel.le_public_right_eq _ hchk
        have hidxEq : s₁.regs idxReg = s₂.regs idxReg := hlow.regs_eq idxReg hidxSec
        have hlutEq : s₁.luts = s₂.luts := hlow.luts_eq
        have hreg := hlow.set_reg_eq dst (evalFullScanLut s₂.luts tableId tableLen (s₂.regs idxReg)).1
        simpa only [evalInstr, hidxEq, hlutEq] using hreg

theorem evalInstr_ct_sound (Γ : TypingEnv) (hw : HwMode) (i : Instr)
    (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂)
    (hchk : checkInstr Γ hw i = .ok) :
    (evalInstr i s₁).2 = (evalInstr i s₂).2 ∧
    LowEq Γ (evalInstr i s₁).1 (evalInstr i s₂).1 := by
  cases i with
  | const dst imm =>
      exact ⟨rfl, hlow.set_reg_eq dst imm⟩
  | mov dst src =>
      exact evalInstr_mov_ct_sound Γ hw dst src s₁ s₂ hlow hchk
  | alu dst op lhs rhs =>
      exact evalInstr_alu_ct_sound Γ hw dst op lhs rhs s₁ s₂ hhw hlow hchk
  | ctSelect dst cond tVal fVal =>
      exact evalInstr_ctSelect_ct_sound Γ hw dst cond tVal fVal s₁ s₂ hlow hchk
  | load dst addrReg =>
      simp only [checkInstr, PolicyResult.combine_eq_ok_iff,
                 PolicyResult.require_eq_ok_iff, beq_iff_eq] at hchk
      rcases hchk with ⟨haddr, hdst⟩
      have ha : s₁.regs addrReg = s₂.regs addrReg := hlow.regs_eq addrReg haddr
      refine ⟨?_, ?_⟩
      · simp only [evalInstr, ha]
      · simp only [evalInstr, ha]
        exact hlow.set_reg_secret dst hdst (s₁.mem (s₂.regs addrReg)) (s₂.mem (s₂.regs addrReg))
  | store addrReg valReg =>
      simp only [checkInstr, PolicyResult.combine_eq_ok_iff,
                 PolicyResult.require_eq_ok_iff, beq_iff_eq] at hchk
      rcases hchk with ⟨haddr, hval⟩
      have ha : s₁.regs addrReg = s₂.regs addrReg := hlow.regs_eq addrReg haddr
      have hv : s₁.regs valReg = s₂.regs valReg := hlow.regs_eq valReg hval
      refine ⟨?_, ?_⟩
      · simp only [evalInstr, ha]
      · simp only [evalInstr, ha, hv]
        exact hlow.set_mem_eq (s₂.regs addrReg) (s₂.regs valReg)
  | lutLookup dst tableId idxReg =>
      exact evalInstr_lutLookup_ct_sound Γ hw dst tableId idxReg s₁ s₂ hlow hchk
  | swarFullScanLut dst tableId tableLen idxReg =>
      exact evalInstr_swarFullScanLut_ct_sound Γ hw dst tableId tableLen idxReg s₁ s₂ hlow hchk
  | wipeReg r =>
      exact ⟨rfl, hlow.set_reg_eq r 0⟩
  | wipeMem addrReg =>
      simp only [checkInstr, PolicyResult.require_eq_ok_iff, beq_iff_eq] at hchk
      have ha : s₁.regs addrReg = s₂.regs addrReg := hlow.regs_eq addrReg hchk
      refine ⟨?_, ?_⟩
      · simp only [evalInstr, ha]
      · simp only [evalInstr, ha]
        exact hlow.set_mem_eq (s₂.regs addrReg) 0

theorem evalWipeList_ct_sound (Γ : TypingEnv) (rs : List VReg) (s₁ s₂ : State)
    (hlow : LowEq Γ s₁ s₂) :
    (evalWipeList rs s₁).2 = (evalWipeList rs s₂).2 ∧
    LowEq Γ (evalWipeList rs s₁).1 (evalWipeList rs s₂).1 := by
  induction rs generalizing s₁ s₂ with
  | nil => exact ⟨rfl, hlow⟩
  | cons r rs ih =>
      simp only [evalWipeList]
      have hlow1 := hlow.set_reg_eq r 0
      have ⟨htr, hlow2⟩ := ih _ _ hlow1
      exact ⟨congrArg (CtEvent.evWipeReg r :: ·) htr, hlow2⟩

theorem evalCountedLoop_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (f : State → State × Trace)
    (hf_hw : ∀ st, (f st).1.hw = st.hw)
    (hf_ct : ∀ st₁ st₂, st₁.hw = hw → LowEq Γ st₁ st₂ →
      (f st₁).2 = (f st₂).2 ∧ LowEq Γ (f st₁).1 (f st₂).1)
    (n idx : Nat) (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂) :
    (evalCountedLoop f n idx s₁).2 = (evalCountedLoop f n idx s₂).2 ∧
    LowEq Γ (evalCountedLoop f n idx s₁).1 (evalCountedLoop f n idx s₂).1 := by
  induction n generalizing idx s₁ s₂ with
  | zero => exact ⟨rfl, hlow⟩
  | succ n ih =>
      simp only [evalCountedLoop]
      have ⟨htr1, hlow1⟩ := hf_ct s₁ s₂ hhw hlow
      have hhw1 : (f s₁).1.hw = hw := (hf_hw s₁).trans hhw
      have ⟨htr2, hlow2⟩ := ih (idx + 1) (f s₁).1 (f s₂).1 hhw1 hlow1
      refine ⟨?_, hlow2⟩
      rw [htr1, htr2]

theorem evalWhileLoop_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (cond : VReg) (hcond : Γ.regSec cond = .pub)
    (f : State → State × Trace)
    (hf_hw : ∀ st, (f st).1.hw = st.hw)
    (hf_ct : ∀ st₁ st₂, st₁.hw = hw → LowEq Γ st₁ st₂ →
      (f st₁).2 = (f st₂).2 ∧ LowEq Γ (f st₁).1 (f st₂).1)
    (fuel : Nat) (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂) :
    (evalWhileLoop cond f fuel s₁).2 = (evalWhileLoop cond f fuel s₂).2 ∧
    LowEq Γ (evalWhileLoop cond f fuel s₁).1 (evalWhileLoop cond f fuel s₂).1 := by
  induction fuel generalizing s₁ s₂ with
  | zero => exact ⟨rfl, hlow⟩
  | succ fuel ih =>
      have hc : s₁.regs cond = s₂.regs cond := hlow.regs_eq cond hcond
      unfold evalWhileLoop
      rw [hc]
      split
      · have ⟨htr1, hlow1⟩ := hf_ct s₁ s₂ hhw hlow
        have hhw1 : (f s₁).1.hw = hw := (hf_hw s₁).trans hhw
        have ⟨htr2, hlow2⟩ := ih (f s₁).1 (f s₂).1 hhw1 hlow1
        refine ⟨?_, hlow2⟩
        dsimp only
        rw [htr1, htr2]
      · exact ⟨rfl, hlow⟩

theorem evalPaddedLoop_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (stopCond doneReg dstReg : VReg)
    (hd1 : SecLevel.le (Γ.regSec stopCond) (Γ.regSec doneReg) = true)
    (hd2 : SecLevel.le (Γ.regSec doneReg) (Γ.regSec dstReg) = true)
    (f : State → State × Trace)
    (hf_hw : ∀ st, (f st).1.hw = st.hw)
    (hf_ct : ∀ st₁ st₂, st₁.hw = hw → LowEq Γ st₁ st₂ →
      (f st₁).2 = (f st₂).2 ∧ LowEq Γ (f st₁).1 (f st₂).1)
    (n idx : Nat) (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂) :
    (evalPaddedLoop stopCond doneReg dstReg f n idx s₁).2 =
      (evalPaddedLoop stopCond doneReg dstReg f n idx s₂).2 ∧
    LowEq Γ (evalPaddedLoop stopCond doneReg dstReg f n idx s₁).1
            (evalPaddedLoop stopCond doneReg dstReg f n idx s₂).1 := by
  induction n generalizing idx s₁ s₂ with
  | zero => exact ⟨rfl, hlow⟩
  | succ n ih =>
      simp only [evalPaddedLoop]
      have ⟨htrBody, hlowBody⟩ := hf_ct s₁ s₂ hhw hlow
      let dn1 := if (s₁.regs doneReg != 0) || (s₁.regs stopCond != 0) then 1 else 0
      let dn2 := if (s₂.regs doneReg != 0) || (s₂.regs stopCond != 0) then 1 else 0
      let cd1 := if s₁.regs doneReg != 0 then s₁.regs dstReg else (f s₁).1.regs dstReg
      let cd2 := if s₂.regs doneReg != 0 then s₂.regs dstReg else (f s₂).1.regs dstReg
      let mid1 : State := { (f s₁).1 with regs := (f s₁).1.regs.set doneReg dn1 }
      let mid2 : State := { (f s₂).1 with regs := (f s₂).1.regs.set doneReg dn2 }
      have hlowStep1 : LowEq Γ mid1 mid2 := by
        cases hdone : Γ.regSec doneReg with
        | secret =>
            exact hlowBody.set_reg_secret doneReg hdone dn1 dn2
        | pub =>
            rw [hdone] at hd1
            have hstopPub : Γ.regSec stopCond = .pub := SecLevel.le_public_right_eq _ hd1
            have heqDone : s₁.regs doneReg = s₂.regs doneReg := hlow.regs_eq doneReg hdone
            have heqStop : s₁.regs stopCond = s₂.regs stopCond := hlow.regs_eq stopCond hstopPub
            have hdn : dn1 = dn2 := by simp [dn1, dn2, heqDone, heqStop]
            have hreg := hlowBody.set_reg_eq doneReg dn2
            simpa only [mid1, mid2, hdn] using hreg
      let nxt1 : State := { mid1 with regs := mid1.regs.set dstReg cd1 }
      let nxt2 : State := { mid2 with regs := mid2.regs.set dstReg cd2 }
      have hlowStep2 : LowEq Γ nxt1 nxt2 := by
        cases hdst : Γ.regSec dstReg with
        | secret =>
            exact hlowStep1.set_reg_secret dstReg hdst cd1 cd2
        | pub =>
            rw [hdst] at hd2
            have hdonePub : Γ.regSec doneReg = .pub := SecLevel.le_public_right_eq _ hd2
            have heqDone : s₁.regs doneReg = s₂.regs doneReg := hlow.regs_eq doneReg hdonePub
            have heqOldDst : s₁.regs dstReg = s₂.regs dstReg := hlow.regs_eq dstReg hdst
            have heqNewDst : (f s₁).1.regs dstReg = (f s₂).1.regs dstReg :=
              hlowBody.regs_eq dstReg hdst
            have hcd : cd1 = cd2 := by simp [cd1, cd2, heqDone, heqOldDst, heqNewDst]
            have hreg := hlowStep1.set_reg_eq dstReg cd2
            simpa only [nxt1, nxt2, hcd] using hreg
      have hhw1 : nxt1.hw = hw := (hf_hw s₁).trans hhw
      have ⟨htrRest, hlowRest⟩ := ih (idx + 1) nxt1 nxt2 hhw1 hlowStep2
      refine ⟨?_, hlowRest⟩
      dsimp only [nxt1, nxt2, mid1, mid2, dn1, dn2, cd1, cd2] at htrRest
      rw [htrBody, htrRest]

/-- MASTER THEOREM: End-to-End `@cryptosafe` Constant-Time Trace Invariance. -/
theorem evalStmt_ct_sound (Γ : TypingEnv) (hw : HwMode) (stmt : Stmt)
    (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂)
    (hacc : PolicyAccepted Γ hw stmt) :
    (evalStmt stmt s₁).2 = (evalStmt stmt s₂).2 ∧
    LowEq Γ (evalStmt stmt s₁).1 (evalStmt stmt s₂).1 := by
  unfold PolicyAccepted at hacc
  induction stmt generalizing s₁ s₂ with
  | nop =>
      exact ⟨rfl, hlow⟩
  | instr i =>
      exact evalInstr_ct_sound Γ hw i s₁ s₂ hhw hlow hacc
  | seq a b iha ihb =>
      simp only [checkStmt, PolicyResult.combine_eq_ok_iff] at hacc
      rcases hacc with ⟨ha, hb⟩
      simp only [evalStmt]
      have ⟨htr1, hlow1⟩ := iha s₁ s₂ hhw hlow ha
      have hhw1 : (evalStmt a s₁).1.hw = hw := (evalStmt_preserves_hw_luts a s₁).1.trans hhw
      have ⟨htr2, hlow2⟩ := ihb (evalStmt a s₁).1 (evalStmt a s₂).1 hhw1 hlow1 hb
      rw [htr1, htr2]
      exact ⟨rfl, hlow2⟩
  | branch cond tBr eBr iht ihe =>
      simp only [checkStmt, PolicyResult.combine_eq_ok_iff,
                 PolicyResult.require_eq_ok_iff, beq_iff_eq] at hacc
      rcases hacc with ⟨hcond, ht, he⟩
      have hce : s₁.regs cond = s₂.regs cond := hlow.regs_eq cond hcond
      unfold evalStmt
      rw [hce]
      split
      · have ⟨htr, hlow'⟩ := iht s₁ s₂ hhw hlow ht
        exact ⟨congrArg (CtEvent.evBranch true :: ·) htr, hlow'⟩
      · have ⟨htr, hlow'⟩ := ihe s₁ s₂ hhw hlow he
        exact ⟨congrArg (CtEvent.evBranch false :: ·) htr, hlow'⟩
  | countedLoop bound body ih =>
      simp only [checkStmt] at hacc
      exact evalCountedLoop_ct_sound Γ hw (evalStmt body)
        (fun st => (evalStmt_preserves_hw_luts body st).1)
        (fun st₁ st₂ h1 hl => ih st₁ st₂ h1 hl hacc)
        bound 0 s₁ s₂ hhw hlow
  | whileLoop cond fuel body ih =>
      simp only [checkStmt, PolicyResult.combine_eq_ok_iff,
                 PolicyResult.require_eq_ok_iff, beq_iff_eq] at hacc
      rcases hacc with ⟨hcond, hbody⟩
      exact evalWhileLoop_ct_sound Γ hw cond hcond (evalStmt body)
        (fun st => (evalStmt_preserves_hw_luts body st).1)
        (fun st₁ st₂ h1 hl => ih st₁ st₂ h1 hl hbody)
        fuel s₁ s₂ hhw hlow
  | paddedLoop bound stopCond doneReg dstReg stepBody ih =>
      simp only [checkStmt, PolicyResult.combine_eq_ok_iff,
                 PolicyResult.require_eq_ok_iff] at hacc
      rcases hacc with ⟨⟨hd1, hd2⟩, hbody⟩
      exact evalPaddedLoop_ct_sound Γ hw stopCond doneReg dstReg hd1 hd2 (evalStmt stepBody)
        (fun st => (evalStmt_preserves_hw_luts stepBody st).1)
        (fun st₁ st₂ h1 hl => ih st₁ st₂ h1 hl hbody)
        bound 0 s₁ s₂ hhw hlow
  | cryptosafeBlock body wipeRegs ih =>
      simp only [checkStmt] at hacc
      simp only [evalStmt]
      have ⟨htr1, hlow1⟩ := ih s₁ s₂ hhw hlow hacc
      have ⟨htr2, hlow2⟩ := evalWipeList_ct_sound Γ wipeRegs (evalStmt body s₁).1 (evalStmt body s₂).1 hlow1
      rw [htr1, htr2]
      exact ⟨rfl, hlow2⟩

theorem cryptosafe_trace_invariant_under_secret_reg (Γ : TypingEnv) (stmt : Stmt)
    (s : State) (r : VReg) (hsec : Γ.regSec r = .secret) (v₁ v₂ : Nat)
    (hacc : PolicyAccepted Γ s.hw stmt) :
    (evalStmt stmt { s with regs := s.regs.set r v₁ }).2 =
    (evalStmt stmt { s with regs := s.regs.set r v₂ }).2 := by
  have hlow : LowEq Γ { s with regs := s.regs.set r v₁ } { s with regs := s.regs.set r v₂ } :=
    (LowEq.refl Γ s).set_reg_secret r hsec v₁ v₂
  exact (evalStmt_ct_sound Γ s.hw stmt { s with regs := s.regs.set r v₁ } { s with regs := s.regs.set r v₂ } rfl hlow hacc).1

theorem cryptosafe_trace_invariant_under_secret_mem (Γ : TypingEnv) (stmt : Stmt)
    (s : State) (a : Addr) (hsec : Γ.memSec a = .secret) (v₁ v₂ : Nat)
    (hacc : PolicyAccepted Γ s.hw stmt) :
    (evalStmt stmt { s with mem := s.mem.set a v₁ }).2 =
    (evalStmt stmt { s with mem := s.mem.set a v₂ }).2 := by
  have hlow : LowEq Γ { s with mem := s.mem.set a v₁ } { s with mem := s.mem.set a v₂ } :=
    (LowEq.refl Γ s).set_mem_secret a hsec v₁ v₂
  exact (evalStmt_ct_sound Γ s.hw stmt { s with mem := s.mem.set a v₁ } { s with mem := s.mem.set a v₂ } rfl hlow hacc).1

theorem cryptosafe_trace_length_invariant (Γ : TypingEnv) (hw : HwMode) (stmt : Stmt)
    (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂)
    (hacc : PolicyAccepted Γ hw stmt) :
    (evalStmt stmt s₁).2.length = (evalStmt stmt s₂).2.length := by
  rw [(evalStmt_ct_sound Γ hw stmt s₁ s₂ hhw hlow hacc).1]

theorem cryptosafe_block_return_wipe_and_ct_sound (Γ : TypingEnv) (hw : HwMode)
    (body : Stmt) (wipeRegs : List VReg) (s₁ s₂ : State)
    (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂)
    (hacc : PolicyAccepted Γ hw (.cryptosafeBlock body wipeRegs)) :
    (evalStmt (.cryptosafeBlock body wipeRegs) s₁).2 =
      (evalStmt (.cryptosafeBlock body wipeRegs) s₂).2 ∧
    (∀ r ∈ wipeRegs, (evalStmt (.cryptosafeBlock body wipeRegs) s₁).1.regs r = 0) ∧
    (∀ r ∈ wipeRegs, (evalStmt (.cryptosafeBlock body wipeRegs) s₂).1.regs r = 0) := by
  have hct := evalStmt_ct_sound Γ hw (.cryptosafeBlock body wipeRegs) s₁ s₂ hhw hlow hacc
  refine ⟨hct.1, ?_, ?_⟩
  · intro r hr
    simp only [evalStmt]
    exact evalWipeList_zeroes_mem wipeRegs (evalStmt body s₁).1 r hr
  · intro r hr
    simp only [evalStmt]
    exact evalWipeList_zeroes_mem wipeRegs (evalStmt body s₂).1 r hr

theorem policy_accepted_branch_cond_public (Γ : TypingEnv) (hw : HwMode)
    (cond : VReg) (tBr eBr : Stmt)
    (hacc : PolicyAccepted Γ hw (.branch cond tBr eBr)) :
    Γ.regSec cond = .pub := by
  unfold PolicyAccepted at hacc
  simp only [checkStmt, PolicyResult.combine_eq_ok_iff,
             PolicyResult.require_eq_ok_iff, beq_iff_eq] at hacc
  exact hacc.1

theorem policy_accepted_lut_index_public (Γ : TypingEnv) (hw : HwMode)
    (dst : VReg) (tableId : TableId) (idxReg : VReg)
    (hacc : PolicyAccepted Γ hw (.instr (.lutLookup dst tableId idxReg))) :
    Γ.regSec idxReg = .pub := by
  unfold PolicyAccepted at hacc
  simp only [checkStmt, checkInstr, PolicyResult.require_eq_ok_iff, beq_iff_eq] at hacc
  exact hacc

theorem policy_accepted_while_cond_public (Γ : TypingEnv) (hw : HwMode)
    (cond : VReg) (fuel : Nat) (body : Stmt)
    (hacc : PolicyAccepted Γ hw (.whileLoop cond fuel body)) :
    Γ.regSec cond = .pub := by
  unfold PolicyAccepted at hacc
  simp only [checkStmt, PolicyResult.combine_eq_ok_iff,
             PolicyResult.require_eq_ok_iff, beq_iff_eq] at hacc
  exact hacc.1

/-! ============================================================================
    Part 5: Verified `@cryptosafe` Lowering Passes & End-to-End Pipeline Soundness
    ============================================================================ -/

/-- Pass 1: Branch-to-`ctSelect` lowering (`design/04-04 §7.2`, `design/05-04 §6.1`). -/
def lowerSecretBranch (Γ : TypingEnv) : Stmt → Stmt
  | .branch c (.instr (.mov d1 tVal)) (.instr (.mov d2 fVal)) =>
      if Γ.regSec c == .secret && d1 == d2 then
        .instr (.ctSelect d1 c tVal fVal)
      else
        .branch c (.instr (.mov d1 tVal)) (.instr (.mov d2 fVal))
  | .seq s1 s2 => .seq (lowerSecretBranch Γ s1) (lowerSecretBranch Γ s2)
  | .branch c tBr eBr => .branch c (lowerSecretBranch Γ tBr) (lowerSecretBranch Γ eBr)
  | .countedLoop n body => .countedLoop n (lowerSecretBranch Γ body)
  | .whileLoop c f body => .whileLoop c f (lowerSecretBranch Γ body)
  | .paddedLoop n sc dr dst body => .paddedLoop n sc dr dst (lowerSecretBranch Γ body)
  | .cryptosafeBlock body ws => .cryptosafeBlock (lowerSecretBranch Γ body) ws
  | s => s

theorem lowerSecretBranch_diamond_state_equiv (Γ : TypingEnv)
    (c dst tVal fVal : VReg) (hsec : Γ.regSec c = .secret) (s : State) :
    (evalStmt (lowerSecretBranch Γ (.branch c (.instr (.mov dst tVal)) (.instr (.mov dst fVal)))) s).1 =
    (evalStmt (.branch c (.instr (.mov dst tVal)) (.instr (.mov dst fVal))) s).1 := by
  simp only [lowerSecretBranch, hsec, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold evalStmt
  simp only [evalInstr]
  split <;> rfl

theorem lowerSecretBranch_upgrades_policy (Γ : TypingEnv) (hw : HwMode)
    (c dst tVal fVal : VReg)
    (hsec : Γ.regSec c = .secret) (hdst : Γ.regSec dst = .secret) :
    checkStmt Γ hw (.branch c (.instr (.mov dst tVal)) (.instr (.mov dst fVal))) ≠ .ok ∧
    PolicyAccepted Γ hw
      (lowerSecretBranch Γ (.branch c (.instr (.mov dst tVal)) (.instr (.mov dst fVal)))) := by
  constructor
  · intro h
    simp only [checkStmt, PolicyResult.combine_eq_ok_iff,
               PolicyResult.require_eq_ok_iff, beq_iff_eq] at h
    rw [hsec] at h
    cases h.1
  · unfold PolicyAccepted
    simp [lowerSecretBranch, hsec, checkStmt, checkInstr, PolicyResult.require, hdst, SecLevel.le]
    cases SecLevel.join (Γ.regSec tVal) (Γ.regSec fVal) <;> rfl

/-- Pass 2: Secret-Indexed `.rodata` LUT -> SWAR Full-Scan Lowering. -/
def lowerSecretLut (Γ : TypingEnv) (tableLenOf : TableId → Nat) : Stmt → Stmt
  | .instr (.lutLookup dst tid idxReg) =>
      if Γ.regSec idxReg == .secret then
        .instr (.swarFullScanLut dst tid (tableLenOf tid) idxReg)
      else
        .instr (.lutLookup dst tid idxReg)
  | .seq s1 s2 => .seq (lowerSecretLut Γ tableLenOf s1) (lowerSecretLut Γ tableLenOf s2)
  | .branch c tBr eBr => .branch c (lowerSecretLut Γ tableLenOf tBr) (lowerSecretLut Γ tableLenOf eBr)
  | .countedLoop n body => .countedLoop n (lowerSecretLut Γ tableLenOf body)
  | .whileLoop c f body => .whileLoop c f (lowerSecretLut Γ tableLenOf body)
  | .paddedLoop n sc dr dst body =>
      .paddedLoop n sc dr dst (lowerSecretLut Γ tableLenOf body)
  | .cryptosafeBlock body ws => .cryptosafeBlock (lowerSecretLut Γ tableLenOf body) ws
  | s => s

theorem lowerSecretLut_state_equiv (Γ : TypingEnv) (tableLenOf : TableId → Nat)
    (dst : VReg) (tid : TableId) (idxReg : VReg)
    (hsec : Γ.regSec idxReg = .secret) (s : State)
    (hinBounds : s.regs idxReg < tableLenOf tid) :
    (evalStmt (lowerSecretLut Γ tableLenOf (.instr (.lutLookup dst tid idxReg))) s).1 =
    (evalStmt (.instr (.lutLookup dst tid idxReg)) s).1 := by
  simp only [lowerSecretLut, hsec, beq_self_eq_true, ↓reduceIte, evalStmt, evalInstr]
  rw [evalFullScanLut_val_eq s.luts tid (tableLenOf tid) (s.regs idxReg) hinBounds]

theorem lowerSecretLut_upgrades_policy (Γ : TypingEnv) (hw : HwMode)
    (tableLenOf : TableId → Nat)
    (dst : VReg) (tid : TableId) (idxReg : VReg)
    (hsec : Γ.regSec idxReg = .secret) (hdst : Γ.regSec dst = .secret) :
    checkStmt Γ hw (.instr (.lutLookup dst tid idxReg)) ≠ .ok ∧
    PolicyAccepted Γ hw
      (lowerSecretLut Γ tableLenOf (.instr (.lutLookup dst tid idxReg))) := by
  constructor
  · simp [checkStmt, checkInstr, PolicyResult.require, hsec]
  · unfold PolicyAccepted
    simp [lowerSecretLut, hsec, checkStmt, checkInstr, PolicyResult.require, hdst, SecLevel.le]

/-- Full `@cryptosafe` lowering pipeline:
    branch-to-`ctSelect` + LUT-to-SWAR-full-scan + return wiping. -/
def cryptosafeLowerPipeline (Γ : TypingEnv) (tableLenOf : TableId → Nat)
    (wipeRegs : List VReg) (src : Stmt) : Stmt :=
  let s1 := lowerSecretBranch Γ src
  let s2 := lowerSecretLut Γ tableLenOf s1
  .cryptosafeBlock s2 wipeRegs

theorem cryptosafe_lowering_pipeline_sound (Γ : TypingEnv) (hw : HwMode)
    (tableLenOf : TableId → Nat) (wipeRegs : List VReg) (src : Stmt)
    (s₁ s₂ : State) (hhw : s₁.hw = hw) (hlow : LowEq Γ s₁ s₂)
    (hacc : PolicyAccepted Γ hw (cryptosafeLowerPipeline Γ tableLenOf wipeRegs src)) :
    let lowered := cryptosafeLowerPipeline Γ tableLenOf wipeRegs src
    (evalStmt lowered s₁).2 = (evalStmt lowered s₂).2 ∧
    LowEq Γ (evalStmt lowered s₁).1 (evalStmt lowered s₂).1 ∧
    (∀ r ∈ wipeRegs, (evalStmt lowered s₁).1.regs r = 0) ∧
    (∀ r ∈ wipeRegs, (evalStmt lowered s₂).1.regs r = 0) := by
  dsimp only
  have hct := evalStmt_ct_sound Γ hw _ s₁ s₂ hhw hlow hacc
  have hwipe := cryptosafe_block_return_wipe_and_ct_sound Γ hw
    (lowerSecretLut Γ tableLenOf (lowerSecretBranch Γ src)) wipeRegs s₁ s₂ hhw hlow hacc
  exact ⟨hct.1, hct.2, hwipe.2.1, hwipe.2.2⟩

/-! ============================================================================
    Part 6: Bit-Exact 64-Bit SWAR & Branchless Constant-Time Primitives
            (`UInt8`/`UInt64` Algebraic & Exhaustive Kernel Proofs)
    ============================================================================ -/

def ctMask64 (c : Bool) : UInt64 :=
  if c then 0xFFFFFFFFFFFFFFFF else 0

def ctSelect64 (c : Bool) (a b : UInt64) : UInt64 :=
  (a &&& ctMask64 c) ||| (b &&& (~~~(ctMask64 c)))

def ctSwap64 (c : Bool) (a b : UInt64) : UInt64 × UInt64 :=
  let diff := (a ^^^ b) &&& ctMask64 c
  (a ^^^ diff, b ^^^ diff)

def ctMask8 (c : Bool) : UInt8 :=
  if c then 0xFF else 0

def ctSelect8 (c : Bool) (a b : UInt8) : UInt8 :=
  (a &&& ctMask8 c) ||| (b &&& (~~~(ctMask8 c)))

theorem ctMask64_true : ctMask64 true = 0xFFFFFFFFFFFFFFFF := rfl
theorem ctMask64_false : ctMask64 false = 0 := rfl

theorem uint64_and_allOnes (a : UInt64) : a &&& (0xFFFFFFFFFFFFFFFF : UInt64) = a := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec &&& BitVec.allOnes 64 = a.toBitVec
  exact BitVec.and_allOnes

theorem ctSelect64_true (a b : UInt64) : ctSelect64 true a b = a := by
  simp only [ctSelect64, ctMask64, ↓reduceIte]
  rw [uint64_and_allOnes]
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem ctSelect64_false (a b : UInt64) : ctSelect64 false a b = b := by
  simp [ctSelect64, ctMask64]

theorem ctSelect64_same (c : Bool) (a : UInt64) : ctSelect64 c a a = a := by
  cases c
  · exact ctSelect64_false a a
  · exact ctSelect64_true a a

theorem ctSwap64_false (a b : UInt64) : ctSwap64 false a b = (a, b) := by
  simp [ctSwap64, ctMask64]

theorem ctSwap64_true (a b : UInt64) : ctSwap64 true a b = (b, a) := by
  simp only [ctSwap64, ctMask64, ↓reduceIte]
  rw [uint64_and_allOnes]
  apply Prod.ext
  · apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor]
    rw [BitVec.xor_comm a.toBitVec b.toBitVec, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem ctSwap64_involutive (c : Bool) (a b : UInt64) :
    let (x, y) := ctSwap64 c a b
    ctSwap64 c x y = (a, b) := by
  cases c
  · simp [ctSwap64_false]
  · simp [ctSwap64_true]

theorem uint8_and_allOnes (a : UInt8) : a &&& (0xFF : UInt8) = a := by
  apply UInt8.eq_of_toBitVec_eq
  change a.toBitVec &&& BitVec.allOnes 8 = a.toBitVec
  exact BitVec.and_allOnes

theorem ctSelect8_true (a b : UInt8) : ctSelect8 true a b = a := by
  simp only [ctSelect8, ctMask8, ↓reduceIte]
  rw [uint8_and_allOnes]
  apply UInt8.eq_of_toBitVec_eq
  simp

theorem ctSelect8_false (a b : UInt8) : ctSelect8 false a b = b := by
  simp [ctSelect8, ctMask8]

def swarLo64 : UInt64 := 0x0101010101010101
def swarHi64 : UInt64 := 0x8080808080808080

def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 |||
  (b1.toUInt64 <<< 8) |||
  (b2.toUInt64 <<< 16) |||
  (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) |||
  (b5.toUInt64 <<< 40) |||
  (b6.toUInt64 <<< 48) |||
  (b7.toUInt64 <<< 56)

def lane8 (w : UInt64) (k : Nat) : UInt8 :=
  ((w >>> (k * 8).toUInt64) &&& 0xFF).toUInt8

def swarSplat64 (b : UInt8) : UInt64 :=
  b.toUInt64 * swarLo64

def swarHasZero64 (x : UInt64) : UInt64 :=
  (x - swarLo64) &&& (~~~x) &&& swarHi64

def swarAsciiOnly64 (w : UInt64) : Bool :=
  (w &&& swarHi64) == 0

def swarByteEqMask64 (w : UInt64) (b : UInt8) : UInt64 :=
  swarHasZero64 (w ^^^ swarSplat64 b)

def swarByteHasZero (b : UInt8) : Bool :=
  ((b - 1) &&& (~~~b) &&& (0x80 : UInt8)) != 0

theorem swar_byte_has_zero_iff (b : UInt8) :
    swarByteHasZero b = (b == 0) := by
  revert b
  decide

theorem swar_byte_ascii_iff (b : UInt8) :
    ((b &&& (0x80 : UInt8)) == 0) = (b < 128) := by
  revert b
  decide

theorem swar_splat_all_lanes (b : UInt8) :
    lane8 (swarSplat64 b) 0 = b ∧
    lane8 (swarSplat64 b) 1 = b ∧
    lane8 (swarSplat64 b) 2 = b ∧
    lane8 (swarSplat64 b) 3 = b ∧
    lane8 (swarSplat64 b) 4 = b ∧
    lane8 (swarSplat64 b) 5 = b ∧
    lane8 (swarSplat64 b) 6 = b ∧
    lane8 (swarSplat64 b) 7 = b := by
  revert b
  decide

theorem swar_splat_eq_pack8 (b : UInt8) :
    swarSplat64 b = pack8 b b b b b b b b := by
  revert b
  decide

def ctByteInRange (b lo hi : UInt8) : Bool :=
  (b - lo) <= (hi - lo)

def ctIsAsciiDigit (b : UInt8) : Bool :=
  ctByteInRange b 48 57

def ctIsAsciiHex (b : UInt8) : Bool :=
  ctByteInRange b 48 57 || ctByteInRange b 65 70 || ctByteInRange b 97 102

def specIsAsciiDigit (b : UInt8) : Bool :=
  (48 <= b) && (b <= 57)

def specIsAsciiHex (b : UInt8) : Bool :=
  ((48 <= b) && (b <= 57)) || ((65 <= b) && (b <= 70)) || ((97 <= b) && (b <= 102))

theorem ct_is_ascii_digit_equiv (b : UInt8) :
    ctIsAsciiDigit b = specIsAsciiDigit b := by
  revert b
  decide

theorem ct_is_ascii_hex_equiv (b : UInt8) :
    ctIsAsciiHex b = specIsAsciiHex b := by
  revert b
  decide

def ctToLowerAscii (b : UInt8) : UInt8 :=
  let isUpper := ctByteInRange b 65 90
  ctSelect8 isUpper (b ||| 0x20) b

def specToLowerAscii (b : UInt8) : UInt8 :=
  if 65 <= b && b <= 90 then b + 32 else b

theorem ct_to_lower_ascii_equiv (b : UInt8) :
    ctToLowerAscii b = specToLowerAscii b := by
  revert b
  decide

def presentSbox (x : Nat) : Nat :=
  match x with
  | 0  => 0xC | 1  => 0x5 | 2  => 0x6 | 3  => 0xB
  | 4  => 0x9 | 5  => 0x0 | 6  => 0xA | 7  => 0xD
  | 8  => 0x3 | 9  => 0xE | 10 => 0xF | 11 => 0x8
  | 12 => 0x4 | 13 => 0x7 | 14 => 0x1 | 15 => 0x2
  | _  => 0

def presentSboxInv (x : Nat) : Nat :=
  match x with
  | 0  => 0x5 | 1  => 0xE | 2  => 0xF | 3  => 0x8
  | 4  => 0xC | 5  => 0x1 | 6  => 0x2 | 7  => 0xD
  | 8  => 0xB | 9  => 0x4 | 10 => 0x6 | 11 => 0x3
  | 12 => 0x0 | 13 => 0x7 | 14 => 0x9 | 15 => 0xA
  | _  => 0

def sboxLutStore : LutStore :=
  fun tid idx => if tid == 0 then presentSbox idx else 0

theorem present_sbox_left_inv (x : Fin 16) :
    presentSboxInv (presentSbox x.val) = x.val := by
  revert x
  decide

theorem present_sbox_right_inv (x : Fin 16) :
    presentSbox (presentSboxInv x.val) = x.val := by
  revert x
  decide

theorem present_sbox_fullscan_exact_and_ct (x : Fin 16) :
    (evalFullScanLut sboxLutStore 0 16 x.val).1 = presentSbox x.val ∧
    (evalFullScanLut sboxLutStore 0 16 x.val).2 = fullScanLutTrace 0 16 := by
  constructor
  · exact evalFullScanLut_val_eq sboxLutStore 0 16 x.val x.isLt
  · exact evalFullScanLutAux_trace_eq sboxLutStore 0 x.val 16 0

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (12 Theorems)
            Proving Strict Necessity of Every `@cryptosafe` Policy Rule
    ============================================================================ -/

def stdEnv : TypingEnv where
  regSec r := if r < 10 then .pub else .secret
  memSec a := if a < 16 then .pub else .secret

def hwX86DitOn   : HwMode := { isa := .x86Doit,  ditActive := true  }
def hwX86DitOff  : HwMode := { isa := .x86Doit,  ditActive := false }
def hwArm64DitOn : HwMode := { isa := .arm64Dit, ditActive := true  }
def hwArm64DitOff: HwMode := { isa := .arm64Dit, ditActive := false }
def hwRiscvZktOff: HwMode := { isa := .riscvZkt, ditActive := false }

def mkState (hw : HwMode) (r10 r11 r12 : Nat) : State where
  regs r :=
    if r == 0 then 0
    else if r == 1 then 1
    else if r == 2 then 4
    else if r == 10 then r10
    else if r == 11 then r11
    else if r == 12 then r12
    else 0
  mem _ := 0
  luts := sboxLutStore
  hw := hw

theorem mkState_lowEq (hw : HwMode) (a10 a11 a12 b10 b11 b12 : Nat) :
    LowEq stdEnv (mkState hw a10 a11 a12) (mkState hw b10 b11 b12) := by
  refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
  intro r hr
  simp only [stdEnv] at hr
  have hlt : r < 10 := by
    by_cases h : r < 10
    · exact h
    · simp [h] at hr
  have h10 : r ≠ 10 := Nat.ne_of_lt hlt
  have h11 : r ≠ 11 := Nat.ne_of_lt (Nat.lt_trans hlt (by decide))
  have h12 : r ≠ 12 := Nat.ne_of_lt (Nat.lt_trans hlt (by decide))
  simp [mkState, h10, h11, h12]

theorem neg_ctrl_1_secret_lut_index_leaks_and_rejected :
    let prog := Stmt.instr (.lutLookup 12 0 10)
    let s₁ := mkState hwX86DitOn 3 0 0
    let s₂ := mkState hwX86DitOn 11 0 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.secretLutIndex 0 10] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 3 0 0 11 0 0, by decide, ?_⟩
  decide

theorem neg_ctrl_2_secret_branch_leaks_and_rejected :
    let prog := Stmt.branch 10 (.instr (.mov 12 11)) (.instr (.mov 12 0))
    let s₁ := mkState hwX86DitOn 1 42 0
    let s₂ := mkState hwX86DitOn 0 42 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.secretBranch 10] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 1 42 0 0 42 0, by decide, ?_⟩
  decide

theorem neg_ctrl_3_secret_while_loop_leaks_and_rejected :
    let prog := Stmt.whileLoop 10 3 (.instr (.alu 10 .sub 10 1))
    let s₁ := mkState hwX86DitOn 2 0 0
    let s₂ := mkState hwX86DitOn 0 0 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.secretWhileGuard 10] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 2 0 0 0 0 0, by decide, ?_⟩
  decide

theorem neg_ctrl_4_secret_mem_load_leaks_and_rejected :
    let prog := Stmt.instr (.load 12 10)
    let s₁ := mkState hwX86DitOn 4 0 0
    let s₂ := mkState hwX86DitOn 9 0 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.secretMemAddress 10] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 4 0 0 9 0 0, by decide, ?_⟩
  decide

theorem neg_ctrl_5_secret_mem_store_leaks_and_rejected :
    let prog := Stmt.instr (.store 10 1)
    let s₁ := mkState hwX86DitOn 20 0 0
    let s₂ := mkState hwX86DitOn 25 0 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.secretMemAddress 10] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 20 0 0 25 0 0, by decide, ?_⟩
  decide

theorem neg_ctrl_6_secret_udiv_vartime_leaks_and_rejected :
    let prog := Stmt.instr (.alu 12 .udiv 10 11)
    let s₁ := mkState hwX86DitOn 100 5 0
    let s₂ := mkState hwX86DitOn 100 0 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.varTimeSecretOp .udiv] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 100 5 0 100 0 0, by decide, ?_⟩
  decide

theorem neg_ctrl_7_x86_secret_mul_no_dit_leaks_and_rejected :
    let prog := Stmt.instr (.alu 12 .mul 10 11)
    let s₁ := mkState hwX86DitOff 0 7 0
    let s₂ := mkState hwX86DitOff 5 7 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOff prog = .reject [.ditRequiredForSecretMul .x86Doit] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOff 0 7 0 5 7 0, by decide, ?_⟩
  decide

theorem neg_ctrl_8_arm64_secret_mul_no_dit_leaks_and_rejected :
    let prog := Stmt.instr (.alu 12 .mul 10 11)
    let s₁ := mkState hwArm64DitOff 0 9 0
    let s₂ := mkState hwArm64DitOff 3 9 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwArm64DitOff prog = .reject [.ditRequiredForSecretMul .arm64Dit] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwArm64DitOff 0 9 0 3 9 0, by decide, ?_⟩
  decide

theorem neg_ctrl_9_secret_to_public_reg_breaks_loweq_and_rejected :
    let prog := Stmt.seq (.instr (.mov 0 10)) (.branch 0 .nop .nop)
    let s₁ := mkState hwX86DitOn 1 0 0
    let s₂ := mkState hwX86DitOn 0 0 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.secretToPublicReg 0] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 1 0 0 0 0 0, by decide, ?_⟩
  decide

theorem neg_ctrl_10_secret_to_public_mem_breaks_loweq_and_rejected :
    let prog := Stmt.instr (.store 0 10)
    let s₁ := mkState hwX86DitOn 77 0 0
    let s₂ := mkState hwX86DitOn 88 0 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.secretToPublicMem 0] ∧
    (evalStmt prog s₁).1.mem 0 ≠ (evalStmt prog s₂).1.mem 0 := by
  refine ⟨mkState_lowEq hwX86DitOn 77 0 0 88 0 0, by decide, ?_⟩
  decide

theorem neg_ctrl_11_padded_loop_public_dest_rejected :
    let prog := Stmt.paddedLoop 4 10 0 12 .nop
    checkStmt stdEnv hwX86DitOn prog = .reject [.paddedLoopPublicDest 0] := by
  decide

theorem neg_ctrl_12_secret_varshift_leaks_and_rejected :
    let prog := Stmt.instr (.alu 12 .varShift 10 11)
    let s₁ := mkState hwX86DitOn 255 1 0
    let s₂ := mkState hwX86DitOn 255 7 0
    LowEq stdEnv s₁ s₂ ∧
    checkStmt stdEnv hwX86DitOn prog = .reject [.varTimeSecretOp .varShift] ∧
    (evalStmt prog s₁).2 ≠ (evalStmt prog s₂).2 := by
  refine ⟨mkState_lowEq hwX86DitOn 255 1 0 255 7 0, by decide, ?_⟩
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Axiom Audit (`#guard_msgs`)
    ============================================================================ -/

theorem witness_1_branchless_secret_eq_ct :
    let prog := Stmt.seq
      (.instr (.alu 12 .eqBit 10 11))
      (.instr (.ctSelect 13 12 1 0))
    let s₁ := mkState hwX86DitOn 0x41 0x41 0
    let s₂ := mkState hwX86DitOn 0x41 0xFF 0
    checkStmt stdEnv hwX86DitOn prog = .ok ∧
    (evalStmt prog s₁).2 = (evalStmt prog s₂).2 ∧
    (evalStmt prog s₁).1.regs 13 = 1 ∧
    (evalStmt prog s₂).1.regs 13 = 0 := by
  decide

theorem witness_2_swar_fullscan_sbox_ct :
    let prog := Stmt.instr (.swarFullScanLut 12 0 16 10)
    let s₁ := mkState hwX86DitOn 3 0 0
    let s₂ := mkState hwX86DitOn 11 0 0
    checkStmt stdEnv hwX86DitOn prog = .ok ∧
    (evalStmt prog s₁).2 = (evalStmt prog s₂).2 ∧
    (evalStmt prog s₁).1.regs 12 = 0xB ∧
    (evalStmt prog s₂).1.regs 12 = 0x8 := by
  decide

theorem witness_3_padded_loop_secret_stop_ct :
    let step := Stmt.instr (.alu 12 .add 12 1)
    let prog := Stmt.paddedLoop 4 10 11 12 step
    let s₁ := mkState hwX86DitOn 1 0 100
    let s₂ := mkState hwX86DitOn 0 0 100
    checkStmt stdEnv hwX86DitOn prog = .ok ∧
    (evalStmt prog s₁).2 = (evalStmt prog s₂).2 ∧
    (evalStmt prog s₁).1.regs 12 = 101 ∧
    (evalStmt prog s₂).1.regs 12 = 104 := by
  decide

theorem witness_4_x86_dit_on_secret_mul_ct :
    let prog := Stmt.instr (.alu 12 .mul 10 11)
    let s₁ := mkState hwX86DitOn 0 7 0
    let s₂ := mkState hwX86DitOn 5 7 0
    checkStmt stdEnv hwX86DitOn prog = .ok ∧
    (evalStmt prog s₁).2 = (evalStmt prog s₂).2 ∧
    (evalStmt prog s₁).2 = [.evAlu .mul 3] := by
  decide

theorem witness_5_riscv_zkt_secret_mul_ct :
    let prog := Stmt.instr (.alu 12 .mul 10 11)
    let s₁ := mkState hwRiscvZktOff 0 13 0
    let s₂ := mkState hwRiscvZktOff 9 13 0
    checkStmt stdEnv hwRiscvZktOff prog = .ok ∧
    (evalStmt prog s₁).2 = (evalStmt prog s₂).2 ∧
    (evalStmt prog s₁).2 = [.evAlu .mul 3] := by
  decide

theorem witness_6_end_to_end_lowering_pipeline :
    let rawProg := Stmt.seq
      (.instr (.lutLookup 12 0 10))
      (.branch 11 (.instr (.mov 13 12)) (.instr (.mov 13 10)))
    let lowered := cryptosafeLowerPipeline stdEnv (fun _ => 16) [10, 11, 12] rawProg
    let s₁ := mkState hwX86DitOn 3 1 0
    let s₂ := mkState hwX86DitOn 11 0 0
    checkStmt stdEnv hwX86DitOn rawProg ≠ .ok ∧
    checkStmt stdEnv hwX86DitOn lowered = .ok ∧
    (evalStmt lowered s₁).2 = (evalStmt lowered s₂).2 ∧
    (evalStmt lowered s₁).1.regs 13 = 0xB ∧
    (evalStmt lowered s₂).1.regs 13 = 11 ∧
    (evalStmt lowered s₁).1.regs 10 = 0 ∧
    (evalStmt lowered s₁).1.regs 11 = 0 ∧
    (evalStmt lowered s₁).1.regs 12 = 0 := by
  decide

theorem witness_7_swar_word_ops_ct_all_isas :
    let prog := Stmt.cryptosafeBlock
      (.seq (.instr (.alu 12 .swarSplat 10 0))
       (.seq (.instr (.alu 13 .swarXorEq 11 10))
             (.instr (.alu 14 .swarAsciiMask 11 0))))
      [10, 11, 12]
    let s₁ := mkState hwArm64DitOn 0x41 0x4142434445464748 0
    let s₂ := mkState hwArm64DitOn 0x7A 0x9091929394959697 0
    checkStmt stdEnv hwX86DitOff prog = .ok ∧
    checkStmt stdEnv hwArm64DitOff prog = .ok ∧
    checkStmt stdEnv hwRiscvZktOff prog = .ok ∧
    (evalStmt prog s₁).2 = (evalStmt prog s₂).2 ∧
    (evalStmt prog s₁).1.regs 10 = 0 ∧
    (evalStmt prog s₂).1.regs 10 = 0 := by
  decide

theorem witness_8_public_lut_index_accepted :
    let prog := Stmt.instr (.lutLookup 12 0 2)
    let s₁ := mkState hwX86DitOn 5 9 13
    let s₂ := mkState hwX86DitOn 14 2 7
    checkStmt stdEnv hwX86DitOn prog = .ok ∧
    (evalStmt prog s₁).2 = (evalStmt prog s₂).2 ∧
    (evalStmt prog s₁).1.regs 12 = 0x9 := by
  decide

theorem witness_9_swar_byte_eq_mask_lanes :
    let w := pack8 0x41 0x42 0x43 0x44 0x45 0x46 0x47 0x48
    swarAsciiOnly64 w = true ∧
    lane8 (swarByteEqMask64 w 0x43) 2 = 0x80 ∧
    lane8 (swarByteEqMask64 w 0x43) 0 = 0x00 ∧
    swarByteEqMask64 w 0x5A = 0 := by
  decide

theorem witness_10_ct_swap_and_select64 :
    let k1 : UInt64 := 0x0123456789ABCDEF
    let k2 : UInt64 := 0xFEDCBA9876543210
    ctSwap64 true k1 k2 = (k2, k1) ∧
    ctSwap64 false k1 k2 = (k1, k2) ∧
    ctSelect64 true k1 k2 = k1 ∧
    ctSelect64 false k1 k2 = k2 := by
  decide


/-! ============================================================================
    Part 8b: Constant-Time Secret Byte-Slice Equality, Multi-Word SWAR
             Accumulation, and Policy-Rejection Completeness Lemmas
    ============================================================================ -/

/-- Constant-time full-scan equality accumulator over two byte lists of equal length:
    XORs every pair `(a, b)` and ORs into `acc` without ever short-circuiting! -/
def ctBytesDiffAcc : List UInt8 → List UInt8 → UInt8
  | [], [] => 0
  | a :: as, b :: bs => (a ^^^ b) ||| ctBytesDiffAcc as bs
  | _, _ => 0xFF

/-- Constant-time byte-slice equality predicate: `true` iff `ctBytesDiffAcc xs ys == 0`. -/
def ctBytesEq (xs ys : List UInt8) : Bool :=
  xs.length == ys.length && ctBytesDiffAcc xs ys == 0

/-- Observable trace of `ctBytesDiffAcc`: depends ONLY on the lengths of `xs, ys`,
    never on any secret byte values! -/
def ctBytesDiffTrace : List UInt8 → List UInt8 → Trace
  | [], [] => []
  | _ :: as, _ :: bs => .evAlu .bitXor 1 :: .evAlu .bitOr 1 :: ctBytesDiffTrace as bs
  | _, _ => []

theorem uint8_or_eq_zero_iff (a b : UInt8) :
    (a ||| b = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hbv : a.toBitVec ||| b.toBitVec = 0#8 := by
      have := congrArg UInt8.toBitVec h
      simpa using this
    constructor
    · apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i
      have hi := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi
      cases ha : a.toBitVec.getLsbD i <;> simp_all
    · apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i
      have hi := congrArg (fun v => v.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi
      cases hb : b.toBitVec.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩
    rfl

theorem uint8_xor_eq_zero_iff (a b : UInt8) :
    (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    have hbv : a.toBitVec ^^^ b.toBitVec = 0#8 := by
      have := congrArg UInt8.toBitVec h
      simpa using this
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i
    have hi := congrArg (fun v => v.getLsbD i) hbv
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> simp_all
  · intro h
    subst h
    apply UInt8.eq_of_toBitVec_eq
    simp

/-- Functional correctness of constant-time full-scan byte-slice equality:
    for equal-length byte slices `xs, ys`, `ctBytesDiffAcc xs ys = 0 ↔ xs = ys`! -/
theorem ctBytesDiffAcc_eq_zero_iff (xs ys : List UInt8) (hlen : xs.length = ys.length) :
    ctBytesDiffAcc xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [ctBytesDiffAcc]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [ctBytesDiffAcc, uint8_or_eq_zero_iff, uint8_xor_eq_zero_iff,
                     ih ys hlen, List.cons.injEq]

/-- Trace invariance of constant-time byte-slice comparison:
    any two pairs of equal-length secret byte slices emit the EXACT same trace! -/
theorem ctBytesDiffTrace_indep (xs₁ ys₁ xs₂ ys₂ : List UInt8)
    (h1 : xs₁.length = ys₁.length)
    (h2 : xs₂.length = ys₂.length)
    (h12 : xs₁.length = xs₂.length) :
    ctBytesDiffTrace xs₁ ys₁ = ctBytesDiffTrace xs₂ ys₂ := by
  induction xs₁ generalizing ys₁ xs₂ ys₂ with
  | nil =>
      cases ys₁ with
      | nil =>
          cases xs₂ with
          | nil =>
              cases ys₂ with
              | nil => rfl
              | cons _ _ => simp at h2
          | cons _ _ => simp at h12
      | cons _ _ => simp at h1
  | cons _ xs₁ ih =>
      cases ys₁ with
      | nil => simp at h1
      | cons _ ys₁ =>
          cases xs₂ with
          | nil => simp at h12
          | cons _ xs₂ =>
              cases ys₂ with
              | nil => simp at h2
              | cons _ ys₂ =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h12
                  simp only [ctBytesDiffTrace, ih ys₁ xs₂ ys₂ h1 h2 h12]

/-- Policy-rejection completeness lemma: any program containing a secret-indexed
    `lutLookup` inside a sequential composition is guaranteed to be rejected! -/
theorem checkStmt_seq_rejects_left (Γ : TypingEnv) (hw : HwMode) (s1 s2 : Stmt)
    (hrej : checkStmt Γ hw s1 ≠ .ok) :
    checkStmt Γ hw (.seq s1 s2) ≠ .ok := by
  intro h
  simp only [checkStmt, PolicyResult.combine_eq_ok_iff] at h
  exact hrej h.1

theorem checkStmt_seq_rejects_right (Γ : TypingEnv) (hw : HwMode) (s1 s2 : Stmt)
    (hrej : checkStmt Γ hw s2 ≠ .ok) :
    checkStmt Γ hw (.seq s1 s2) ≠ .ok := by
  intro h
  simp only [checkStmt, PolicyResult.combine_eq_ok_iff] at h
  exact hrej h.2

theorem checkStmt_countedLoop_rejects_body (Γ : TypingEnv) (hw : HwMode) (n : Nat) (body : Stmt)
    (hrej : checkStmt Γ hw body ≠ .ok) :
    checkStmt Γ hw (.countedLoop n body) ≠ .ok := by
  simpa [checkStmt] using hrej

theorem checkStmt_cryptosafeBlock_rejects_body (Γ : TypingEnv) (hw : HwMode)
    (body : Stmt) (ws : List VReg) (hrej : checkStmt Γ hw body ≠ .ok) :
    checkStmt Γ hw (.cryptosafeBlock body ws) ≠ .ok := by
  simpa [checkStmt] using hrej

/-- Positive Witness 11: Constant-time 8-byte secret MAC comparison (`ctBytesEq`)
    matches on equal keys, rejects on 1-bit difference in the first or last byte,
    and emits identical traces in all three cases! -/
theorem witness_11_ct_mac_bytes_eq_and_trace_indep :
    let mac1 : List UInt8 := [0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23, 0x45, 0x67]
    let mac2 : List UInt8 := [0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23, 0x45, 0x67]
    let mac3 : List UInt8 := [0xCE, 0xAD, 0xBE, 0xEF, 0x01, 0x23, 0x45, 0x67]
    let mac4 : List UInt8 := [0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23, 0x45, 0x66]
    ctBytesEq mac1 mac2 = true ∧
    ctBytesEq mac1 mac3 = false ∧
    ctBytesEq mac1 mac4 = false ∧
    ctBytesDiffTrace mac1 mac2 = ctBytesDiffTrace mac1 mac3 ∧
    ctBytesDiffTrace mac1 mac2 = ctBytesDiffTrace mac1 mac4 := by
  decide

/-! ============================================================================
    Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.SwarCryptosafeCtSound.evalInstr_ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.evalInstr_ct_sound

/-- info: 'ZedVerify.SwarCryptosafeCtSound.evalStmt_ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.evalStmt_ct_sound

/-- info: 'ZedVerify.SwarCryptosafeCtSound.cryptosafe_trace_invariant_under_secret_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.cryptosafe_trace_invariant_under_secret_reg

/-- info: 'ZedVerify.SwarCryptosafeCtSound.cryptosafe_trace_invariant_under_secret_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.cryptosafe_trace_invariant_under_secret_mem

/-- info: 'ZedVerify.SwarCryptosafeCtSound.cryptosafe_block_return_wipe_and_ct_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.cryptosafe_block_return_wipe_and_ct_sound

/-- info: 'ZedVerify.SwarCryptosafeCtSound.lowerSecretBranch_diamond_state_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.lowerSecretBranch_diamond_state_equiv

/-- info: 'ZedVerify.SwarCryptosafeCtSound.lowerSecretBranch_upgrades_policy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.lowerSecretBranch_upgrades_policy

/-- info: 'ZedVerify.SwarCryptosafeCtSound.lowerSecretLut_state_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.lowerSecretLut_state_equiv

/-- info: 'ZedVerify.SwarCryptosafeCtSound.lowerSecretLut_upgrades_policy' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.lowerSecretLut_upgrades_policy

/-- info: 'ZedVerify.SwarCryptosafeCtSound.cryptosafe_lowering_pipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.cryptosafe_lowering_pipeline_sound

/-- info: 'ZedVerify.SwarCryptosafeCtSound.swar_byte_has_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.swar_byte_has_zero_iff

/-- info: 'ZedVerify.SwarCryptosafeCtSound.ct_is_ascii_hex_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.ct_is_ascii_hex_equiv

/-- info: 'ZedVerify.SwarCryptosafeCtSound.present_sbox_fullscan_exact_and_ct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.present_sbox_fullscan_exact_and_ct

/-- info: 'ZedVerify.SwarCryptosafeCtSound.neg_ctrl_1_secret_lut_index_leaks_and_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.neg_ctrl_1_secret_lut_index_leaks_and_rejected

/-- info: 'ZedVerify.SwarCryptosafeCtSound.neg_ctrl_2_secret_branch_leaks_and_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.neg_ctrl_2_secret_branch_leaks_and_rejected

/-- info: 'ZedVerify.SwarCryptosafeCtSound.witness_6_end_to_end_lowering_pipeline' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SwarCryptosafeCtSound.witness_6_end_to_end_lowering_pipeline

end ZedVerify.SwarCryptosafeCtSound
