/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Machine-Level x86-64 SIB Addressing-Mode Folding (`[base + idx*8 + disp]`),
  Dead-Temp Memory-Operand Folding, and Redundant Stack-Reload Elimination

  Compiler modules formalized:
    - `zed/backend/x64_full/x64_peephole.zed` (`EbbCache`, `cache_step`, `try_ebb_rbp`, `try_rewrite_pair`)
    - `zed/backend/x64_full/x64_peephole_ext.zed` (Rules B1/B1+/B2/B3 SIB folding, Rules C/C+ dead-temp forwarding)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64LoopSibPeepholeSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:

    Part 1 — Architectural x86-64 Machine Model & 64-Bit SIB Effective-Address Algebra
      - 64-bit machine words (`BitVec 64`), 16 GPRs (`Fin 16`), 16 XMMs (`Fin 16`), `RFlags`,
        and 64-bit addressed memory
      - Signed 32-bit displacement bounds (`fitsI32`), sign-extension homomorphism (`disp64`),
        injectivity of `disp64` on signed 32-bit displacements, and exact `[base + idx*8 + disp]`
        (`scale = 3`) SIB effective-address identities
      - Live-register / live-flags observational equivalence (`EqOn`) with reflexivity, symmetry,
        transitivity, and liveness monotonicity

    Part 2 — Machine-Level SIB Addressing-Mode Folding (`[base + idx*8 + disp]`)
      - Rule B1: `lea_sib tmp, [base + idx*scale + d1]; load_mem dst, [tmp + d2]` ->
        `load_sib dst, [base + idx*scale + (d1 + d2)]` (including specialized `idx*8` corollary)
      - Rule B1+: `add_rr base, idx; load_mem dst, [base + d]` -> `load_sib dst, [base + idx*1 + d]`
      - Rule B2 (4-inst & 3-inst): `[mov tmp, idx]; shl tmp, s; lea_sib addr, [base + tmp*1]; load_mem dst, [addr + d]`
        -> `load_sib dst, [base + idx*(1<<s) + d]` (including explicit `idx*8` corollaries)
      - Rule B3: `mov tmp, idx; shl tmp, s; lea_sib dst, [base + tmp*1 + d]` ->
        `lea_sib dst, [base + idx*(1<<s) + d]`
      - Rule B-Mem: `lea_mem tmp, [base + d1]` folded into `load_mem` and `store_mem`
      - Multi-iteration counted-loop induction theorem preserving live state across `N` iterations

    Part 3 — Dead-Temp Memory-Operand Folding (Rules C / C+ & Load-Op Fusion)
      - Rule C1: dead-temp destination forwarding (`load_sib`/`load_mem`/`lea_sib` + `mov_rr`)
      - Rule C2: dead-temp source forwarding into `load_mem`, `store_mem`, and `load_sib`
      - Rule C-AddSub: `mov tmp, src; add_ri/sub_ri tmp, imm` -> `lea_mem tmp, [src + ±imm]`
      - Dead-temp load-into-ALU and load-into-CMP memory-operand folding (`load_mem`/`load_sib` +
        `add_rr`/`cmp_rr` -> `add_mem`/`add_sib`/`cmp_sib`) with exact `RFLAGS` preservation

    Part 4 — Redundant Stack-Reload Elimination (`EbbCache` / `try_ebb_rbp` Soundness)
      - Exact EBB `[rbp + disp]` 8-byte aligned frame-slot cache model and `CacheValid` invariant
      - Soundness of `cacheStep` across ALU, memory, XMM, frame-pointer, label-barrier, and
        conservative non-`rbp` alias-barrier instructions
      - Full-state preservation for redundant reload elision, cross-register reload forwarding,
        redundant store elision, and dead prior-store elimination
      - Inductive whole-block soundness of the executable `ebbRewrite` pass and `@cryptosafe` guard

    Part 5 — Negative Counterexample & Boundary Necessity Theorems
      - 12 constructive counterexamples proving necessity of every side condition: live temp in
        Rule B1, live flags in Rules B1+ and B2, `base ≠ tmp` in Rule B2, `src ≠ tmp` in `lea_mem`
        store folding, `fitsI32` signed 32-bit overflow boundary, `dst ≠ tmp` in dead-temp ALU
        folding, label-barrier reset, non-`rbp` alias invalidation, `rbp` write invalidation,
        intervening load blocking dead-store elimination, and `@cryptosafe` guard necessity

    Part 6 — Unified Pipeline Composition & Kernel-Checked Executable Witnesses (`decide`/`rfl`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64LoopSibPeepholeSound.lean
-/

namespace ZedVerify.X64LoopSibPeepholeSound

/-! ============================================================================
    Part 1: Architectural x86-64 Machine Model & SIB Effective-Address Algebra
    ============================================================================ -/

/-- 64-bit architectural machine word. -/
abbrev Word64 := BitVec 64

/-- Architectural x86-64 general-purpose register index (`0..15`). -/
abbrev Reg := Fin 16

/-- Architectural x86-64 XMM vector/scalar register index (`0..15`). -/
abbrev XmmReg := Fin 16

/-- x86-64 SIB scale exponent (`0 -> *1`, `1 -> *2`, `2 -> *4`, `3 -> *8`). -/
abbrev Scale := Fin 4

def REG_RAX : Reg := ⟨0, by decide⟩
def REG_RCX : Reg := ⟨1, by decide⟩
def REG_RDX : Reg := ⟨2, by decide⟩
def REG_RBX : Reg := ⟨3, by decide⟩
def REG_RSP : Reg := ⟨4, by decide⟩
def REG_RBP : Reg := ⟨5, by decide⟩
def REG_RSI : Reg := ⟨6, by decide⟩
def REG_RDI : Reg := ⟨7, by decide⟩
def REG_R8  : Reg := ⟨8, by decide⟩
def REG_R9  : Reg := ⟨9, by decide⟩
def REG_R10 : Reg := ⟨10, by decide⟩
def REG_R11 : Reg := ⟨11, by decide⟩

def SCALE_1 : Scale := ⟨0, by decide⟩
def SCALE_2 : Scale := ⟨1, by decide⟩
def SCALE_4 : Scale := ⟨2, by decide⟩
def SCALE_8 : Scale := ⟨3, by decide⟩

/-- Frame/stack pointer predicate (`rbp` or `rsp`), matching `is_fp` in `x64_peephole.zed`. -/
def isFramePtr (r : Reg) : Bool :=
  r == REG_RBP || r == REG_RSP

/-- Signed 32-bit displacement encodability predicate (`fits_i32` in `bytes_util.zed`). -/
def fitsI32 (d : Int) : Bool :=
  decide (-2147483648 ≤ d ∧ d ≤ 2147483647)

/-- 64-bit two's-complement sign-extension of an integer displacement. -/
def disp64 (d : Int) : Word64 :=
  BitVec.ofInt 64 d

/-- Exact x86-64 SIB effective address `[base + idx * 2^scale + disp]`. -/
def sibAddr (baseVal idxVal : Word64) (s : Scale) (d : Int) : Word64 :=
  baseVal + (idxVal <<< s.val) + disp64 d

/-- Exact x86-64 architectural condition flags (`RFLAGS`). -/
structure RFlags where
  zf : Bool
  sf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Exact x86-64 architectural machine state. -/
structure MState where
  gpr   : Reg → Word64
  xmm   : XmmReg → Word64
  flags : RFlags
  mem   : Word64 → Word64

def MState.setGpr (s : MState) (r : Reg) (v : Word64) : MState :=
  { s with gpr := fun r' => if r' = r then v else s.gpr r' }

def MState.setXmm (s : MState) (x : XmmReg) (v : Word64) : MState :=
  { s with xmm := fun x' => if x' = x then v else s.xmm x' }

def MState.setFlags (s : MState) (f : RFlags) : MState :=
  { s with flags := f }

def MState.setMem (s : MState) (a v : Word64) : MState :=
  { s with mem := fun a' => if a' = a then v else s.mem a' }

@[simp] theorem setGpr_gpr_same (s : MState) (r : Reg) (v : Word64) :
    (s.setGpr r v).gpr r = v := by
  simp [MState.setGpr]

@[simp] theorem setGpr_gpr_ne (s : MState) {r r' : Reg} (h : r' ≠ r) (v : Word64) :
    (s.setGpr r v).gpr r' = s.gpr r' := by
  simp [MState.setGpr, h]

@[simp] theorem setGpr_xmm (s : MState) (r : Reg) (v : Word64) :
    (s.setGpr r v).xmm = s.xmm := rfl

@[simp] theorem setGpr_flags (s : MState) (r : Reg) (v : Word64) :
    (s.setGpr r v).flags = s.flags := rfl

@[simp] theorem setGpr_mem (s : MState) (r : Reg) (v : Word64) :
    (s.setGpr r v).mem = s.mem := rfl

@[simp] theorem setXmm_xmm_same (s : MState) (x : XmmReg) (v : Word64) :
    (s.setXmm x v).xmm x = v := by
  simp [MState.setXmm]

@[simp] theorem setXmm_xmm_ne (s : MState) {x x' : XmmReg} (h : x' ≠ x) (v : Word64) :
    (s.setXmm x v).xmm x' = s.xmm x' := by
  simp [MState.setXmm, h]

@[simp] theorem setXmm_gpr (s : MState) (x : XmmReg) (v : Word64) :
    (s.setXmm x v).gpr = s.gpr := rfl

@[simp] theorem setXmm_flags (s : MState) (x : XmmReg) (v : Word64) :
    (s.setXmm x v).flags = s.flags := rfl

@[simp] theorem setXmm_mem (s : MState) (x : XmmReg) (v : Word64) :
    (s.setXmm x v).mem = s.mem := rfl

@[simp] theorem setMem_mem_same (s : MState) (a v : Word64) :
    (s.setMem a v).mem a = v := by
  simp [MState.setMem]

@[simp] theorem setMem_mem_ne (s : MState) {a a' : Word64} (h : a' ≠ a) (v : Word64) :
    (s.setMem a v).mem a' = s.mem a' := by
  simp [MState.setMem, h]

@[simp] theorem setMem_gpr (s : MState) (a v : Word64) :
    (s.setMem a v).gpr = s.gpr := rfl

@[simp] theorem setMem_xmm (s : MState) (a v : Word64) :
    (s.setMem a v).xmm = s.xmm := rfl

@[simp] theorem setMem_flags (s : MState) (a v : Word64) :
    (s.setMem a v).flags = s.flags := rfl

@[simp] theorem setFlags_gpr (s : MState) (f : RFlags) :
    (s.setFlags f).gpr = s.gpr := rfl

@[simp] theorem setFlags_xmm (s : MState) (f : RFlags) :
    (s.setFlags f).xmm = s.xmm := rfl

@[simp] theorem setFlags_mem (s : MState) (f : RFlags) :
    (s.setFlags f).mem = s.mem := rfl

@[simp] theorem setFlags_flags (s : MState) (f : RFlags) :
    (s.setFlags f).flags = f := rfl

theorem setGpr_self (s : MState) (r : Reg) :
    s.setGpr r (s.gpr r) = s := by
  cases s
  simp only [MState.setGpr, MState.mk.injEq, and_true]
  funext r'
  by_cases h : r' = r
  · subst h; simp
  · simp [h]

theorem setXmm_self (s : MState) (x : XmmReg) :
    s.setXmm x (s.xmm x) = s := by
  cases s
  simp only [MState.setXmm, MState.mk.injEq, true_and, and_true]
  funext x'
  by_cases h : x' = x
  · subst h; simp
  · simp [h]

theorem setMem_self (s : MState) (a : Word64) :
    s.setMem a (s.mem a) = s := by
  cases s
  simp only [MState.setMem, MState.mk.injEq, true_and]
  funext a'
  by_cases h : a' = a
  · subst h; simp
  · simp [h]

theorem setMem_overwrite (s : MState) (a v1 v2 : Word64) :
    (s.setMem a v1).setMem a v2 = s.setMem a v2 := by
  cases s
  simp only [MState.setMem, MState.mk.injEq, true_and]
  funext a'
  by_cases h : a' = a
  · subst h; simp
  · simp [h]

/-! ### Displacement & SIB Algebraic Lemmas -/

theorem disp64_zero : disp64 0 = 0#64 := by
  decide

theorem disp64_add (d1 d2 : Int) : disp64 (d1 + d2) = disp64 d1 + disp64 d2 := by
  simp [disp64, BitVec.ofInt_add]

theorem disp64_neg (d : Int) : disp64 (-d) = -disp64 d := by
  simp [disp64, BitVec.ofInt_neg]

theorem disp64_sub (d1 d2 : Int) : disp64 (d1 - d2) = disp64 d1 - disp64 d2 := by
  rw [Int.sub_eq_add_neg, disp64_add, disp64_neg, BitVec.sub_eq_add_neg]

/-- `disp64` is injective on all signed 32-bit displacements (`fitsI32`).
    This justifies distinct `[rbp + d1]` and `[rbp + d2]` frame slots never aliasing in `EbbCache`. -/
theorem fitsI32_disp64_injective {d1 d2 : Int}
    (h1 : fitsI32 d1 = true) (h2 : fitsI32 d2 = true)
    (heq : disp64 d1 = disp64 d2) : d1 = d2 := by
  simp only [fitsI32, decide_eq_true_eq] at h1 h2
  have hs : (disp64 d1).toInt = (disp64 d2).toInt := congrArg BitVec.toInt heq
  have ht1 : (disp64 d1).toInt = d1 := by
    simp only [disp64, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have ht2 : (disp64 d2).toInt = d2 := by
    simp only [disp64, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  omega

/-- Exact `[base + idx*8 + disp]` identity for `SCALE_8` (`s = 3`). -/
theorem bitvec_add_left_cancel {a b c : Word64} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun w => (-a) + w) h
  simpa [BitVec.add_assoc] using h1

theorem sibAddr_scale8_eq_mul8 (b i : Word64) (d : Int) :
    sibAddr b i SCALE_8 d = b + i * 8#64 + disp64 d := by
  unfold sibAddr SCALE_8
  have hsh : i <<< 3 = i * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  rw [hsh]

/-- Exact `[base + idx*1 + disp]` identity for `SCALE_1` (`s = 0`). -/
theorem sibAddr_scale1 (b i : Word64) (d : Int) :
    sibAddr b i SCALE_1 d = b + i + disp64 d := by
  unfold sibAddr SCALE_1
  have hsh : i <<< 0 = i := BitVec.shiftLeft_zero i
  rw [hsh]

/-- Combining two additive displacements into a single SIB effective address. -/
theorem sibAddr_add_disp (b i : Word64) (s : Scale) (d1 d2 : Int) :
    sibAddr b i s d1 + disp64 d2 = sibAddr b i s (d1 + d2) := by
  unfold sibAddr
  rw [disp64_add, BitVec.add_assoc]

/-- Folding a pre-shifted index `i <<< s.val` into a scaled SIB effective address. -/
theorem sibAddr_shifted_index (b i : Word64) (s : Scale) (d : Int) :
    sibAddr b (i <<< s.val) SCALE_1 d = sibAddr b i s d := by
  rw [sibAddr_scale1]
  rfl

/-- Commutativity of base and index when scale is `SCALE_1` (`s = 0`). -/
theorem sibAddr_comm_scale1 (b i : Word64) (d : Int) :
    sibAddr b i SCALE_1 d = sibAddr i b SCALE_1 d := by
  rw [sibAddr_scale1, sibAddr_scale1, BitVec.add_comm b i]

/-- Combining two additive displacements in a base+disp address. -/
theorem base_add_disp_add (b : Word64) (d1 d2 : Int) :
    (b + disp64 d1) + disp64 d2 = b + disp64 (d1 + d2) := by
  rw [BitVec.add_assoc, disp64_add]

/-! ### Flag Computation Helpers & Instruction Semantics -/

/-- Exact flags produced by 64-bit addition `a + b`. -/
def addFlags (a b : Word64) : RFlags :=
  let res := a + b
  { zf := res == 0#64
    sf := res.msb
    cf := BitVec.uaddOverflow a b
    of := BitVec.saddOverflow a b }

/-- Exact flags produced by 64-bit subtraction / comparison `a - b`. -/
def subFlags (a b : Word64) : RFlags :=
  let res := a - b
  { zf := res == 0#64
    sf := res.msb
    cf := BitVec.usubOverflow a b
    of := BitVec.ssubOverflow a b }

/-- Exact flags produced by 64-bit left shift `a <<< sh` (mod 64). -/
def shlFlags (a : Word64) (sh : Nat) : RFlags :=
  let res := a <<< (sh % 64)
  { zf := res == 0#64
    sf := res.msb
    cf := if sh % 64 == 0 then false else a.getLsbD (64 - (sh % 64))
    of := res.msb != a.msb }

/-- x86-64 machine instructions modeled for SIB folding, dead-temp folding, and EBB reload elimination. -/
inductive Inst where
  | nop
  | movRR (dst src : Reg)
  | movRI (dst : Reg) (imm : Int)
  | addRR (dst src : Reg)
  | addRI (dst : Reg) (imm : Int)
  | subRI (dst : Reg) (imm : Int)
  | shlRI (dst : Reg) (sh : Nat)
  | leaMem (dst base : Reg) (disp : Int)
  | leaSib (dst base idx : Reg) (scale : Scale) (disp : Int)
  | loadMem (dst base : Reg) (disp : Int)
  | loadSib (dst base idx : Reg) (scale : Scale) (disp : Int)
  | storeMem (base src : Reg) (disp : Int)
  | storeZeroMem (base : Reg) (disp : Int)
  | addMem (dst base : Reg) (disp : Int)
  | addSib (dst base idx : Reg) (scale : Scale) (disp : Int)
  | cmpRR (a b : Reg)
  | cmpMem (a base : Reg) (disp : Int)
  | cmpSib (a base idx : Reg) (scale : Scale) (disp : Int)
  | movsdRR (dst src : XmmReg)
  | movsdLoad (dst : XmmReg) (base : Reg) (disp : Int)
  | movsdStore (base : Reg) (src : XmmReg) (disp : Int)
  | pushR (src : Reg)
  | popR (dst : Reg)
  | labelBarrier
  | opaqueCall (eff : MState → MState)

/-- Single-instruction architectural operational semantics. -/
def execInst (ins : Inst) (s : MState) : MState :=
  match ins with
  | .nop => s
  | .movRR dst src => s.setGpr dst (s.gpr src)
  | .movRI dst imm => s.setGpr dst (disp64 imm)
  | .addRR dst src =>
      let a := s.gpr dst
      let b := s.gpr src
      (s.setGpr dst (a + b)).setFlags (addFlags a b)
  | .addRI dst imm =>
      let a := s.gpr dst
      let b := disp64 imm
      (s.setGpr dst (a + b)).setFlags (addFlags a b)
  | .subRI dst imm =>
      let a := s.gpr dst
      let b := disp64 imm
      (s.setGpr dst (a - b)).setFlags (subFlags a b)
  | .shlRI dst sh =>
      let a := s.gpr dst
      (s.setGpr dst (a <<< (sh % 64))).setFlags (shlFlags a sh)
  | .leaMem dst base disp =>
      s.setGpr dst (s.gpr base + disp64 disp)
  | .leaSib dst base idx scale disp =>
      s.setGpr dst (sibAddr (s.gpr base) (s.gpr idx) scale disp)
  | .loadMem dst base disp =>
      s.setGpr dst (s.mem (s.gpr base + disp64 disp))
  | .loadSib dst base idx scale disp =>
      s.setGpr dst (s.mem (sibAddr (s.gpr base) (s.gpr idx) scale disp))
  | .storeMem base src disp =>
      s.setMem (s.gpr base + disp64 disp) (s.gpr src)
  | .storeZeroMem base disp =>
      s.setMem (s.gpr base + disp64 disp) 0#64
  | .addMem dst base disp =>
      let a := s.gpr dst
      let b := s.mem (s.gpr base + disp64 disp)
      (s.setGpr dst (a + b)).setFlags (addFlags a b)
  | .addSib dst base idx scale disp =>
      let a := s.gpr dst
      let b := s.mem (sibAddr (s.gpr base) (s.gpr idx) scale disp)
      (s.setGpr dst (a + b)).setFlags (addFlags a b)
  | .cmpRR a b =>
      s.setFlags (subFlags (s.gpr a) (s.gpr b))
  | .cmpMem a base disp =>
      s.setFlags (subFlags (s.gpr a) (s.mem (s.gpr base + disp64 disp)))
  | .cmpSib a base idx scale disp =>
      s.setFlags (subFlags (s.gpr a) (s.mem (sibAddr (s.gpr base) (s.gpr idx) scale disp)))
  | .movsdRR dst src =>
      s.setXmm dst (s.xmm src)
  | .movsdLoad dst base disp =>
      s.setXmm dst (s.mem (s.gpr base + disp64 disp))
  | .movsdStore base src disp =>
      s.setMem (s.gpr base + disp64 disp) (s.xmm src)
  | .pushR src =>
      let sp' := s.gpr REG_RSP - 8#64
      (s.setGpr REG_RSP sp').setMem sp' (s.gpr src)
  | .popR dst =>
      let sp := s.gpr REG_RSP
      (s.setGpr dst (s.mem sp)).setGpr REG_RSP (sp + 8#64)
  | .labelBarrier => s
  | .opaqueCall eff => eff s

/-- Sequential execution of an instruction list. -/
def execSeq : List Inst → MState → MState
  | [], s => s
  | ins :: rest, s => execSeq rest (execInst ins s)

@[simp] theorem execSeq_nil (s : MState) : execSeq [] s = s := rfl

@[simp] theorem execSeq_cons (ins : Inst) (rest : List Inst) (s : MState) :
    execSeq (ins :: rest) s = execSeq rest (execInst ins s) := rfl

theorem execSeq_append (p1 p2 : List Inst) (s : MState) :
    execSeq (p1 ++ p2) s = execSeq p2 (execSeq p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons ins rest ih => exact ih (execInst ins s)

/-! ### Live-State Observational Equivalence (`EqOn`) -/

/-- Two machine states are observationally equivalent on live GPRs, all XMMs, memory,
    and (when `liveFlags = true`) `RFLAGS`. -/
structure EqOn (liveGpr : Reg → Bool) (liveFlags : Bool) (s1 s2 : MState) : Prop where
  gpr_eq   : ∀ r, liveGpr r = true → s1.gpr r = s2.gpr r
  xmm_eq   : s1.xmm = s2.xmm
  flags_eq : liveFlags = true → s1.flags = s2.flags
  mem_eq   : s1.mem = s2.mem

theorem EqOn.refl (liveGpr : Reg → Bool) (liveFlags : Bool) (s : MState) :
    EqOn liveGpr liveFlags s s :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl⟩

theorem EqOn.symm {liveGpr : Reg → Bool} {liveFlags : Bool} {s1 s2 : MState}
    (h : EqOn liveGpr liveFlags s1 s2) : EqOn liveGpr liveFlags s2 s1 :=
  ⟨fun r hr => (h.gpr_eq r hr).symm, h.xmm_eq.symm, fun hf => (h.flags_eq hf).symm, h.mem_eq.symm⟩

theorem EqOn.trans {liveGpr : Reg → Bool} {liveFlags : Bool} {s1 s2 s3 : MState}
    (h12 : EqOn liveGpr liveFlags s1 s2) (h23 : EqOn liveGpr liveFlags s2 s3) :
    EqOn liveGpr liveFlags s1 s3 :=
  ⟨fun r hr => (h12.gpr_eq r hr).trans (h23.gpr_eq r hr),
   h12.xmm_eq.trans h23.xmm_eq,
   fun hf => (h12.flags_eq hf).trans (h23.flags_eq hf),
   h12.mem_eq.trans h23.mem_eq⟩

theorem EqOn.of_eq {liveGpr : Reg → Bool} {liveFlags : Bool} {s1 s2 : MState}
    (h : s1 = s2) : EqOn liveGpr liveFlags s1 s2 := by
  subst h; exact EqOn.refl _ _ _

theorem EqOn.weaken {lg1 lg2 : Reg → Bool} {lf1 lf2 : Bool} {s1 s2 : MState}
    (hg : ∀ r, lg2 r = true → lg1 r = true)
    (hf : lf2 = true → lf1 = true)
    (h : EqOn lg1 lf1 s1 s2) : EqOn lg2 lf2 s1 s2 :=
  ⟨fun r hr => h.gpr_eq r (hg r hr), h.xmm_eq, fun hfl => h.flags_eq (hf hfl), h.mem_eq⟩

/-- Architectural SIB encoding constraint: `RSP` (`reg 4`) cannot be encoded as a SIB index register. -/
def validSibIdx (idx : Reg) : Bool :=
  idx != REG_RSP

/-! ============================================================================
    Part 2: Machine-Level SIB Addressing-Mode Folding (`[base + idx*8 + disp]`)
    ============================================================================ -/

/-- **Rule B1 (`x64_peephole_ext.zed`)**:
    `lea_sib tmp, [base + idx*scale + d1]; load_mem dst, [tmp + d2]`
    folds into `load_sib dst, [base + idx*scale + (d1 + d2)]`
    preserving all live GPRs, all XMMs, all `RFLAGS` (even when `liveFlags = true`), and memory. -/
theorem ruleB1_leaSib_loadMem_sound
    (tmp base idx dst : Reg) (scale : Scale) (d1 d2 : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (_hIdx : validSibIdx idx = true)
    (_hDisp : fitsI32 (d1 + d2) = true)
    (hDead : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.leaSib tmp base idx scale d1, .loadMem dst tmp d2] s)
      (execSeq [.loadSib dst base idx scale (d1 + d2)] s) := by
  refine ⟨?_, rfl, fun _ => rfl, rfl⟩
  intro r hr
  simp only [execSeq, execInst, setGpr_gpr_same, setGpr_mem]
  by_cases hrd : r = dst
  · subst hrd
    simp only [setGpr_gpr_same, sibAddr_add_disp]
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrt : r = tmp
    · subst hrt
      cases hDead with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrt]

/-- **Rule B1 specialized to `[base + idx*8 + disp]` (`SCALE_8`)**:
    explicitly verifies the `idx * 8` addressing formula. -/
theorem ruleB1_scale8_sound
    (tmp base idx dst : Reg) (d1 d2 : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hIdx : validSibIdx idx = true)
    (hDisp : fitsI32 (d1 + d2) = true)
    (hDead : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.leaSib tmp base idx SCALE_8 d1, .loadMem dst tmp d2] s)
      (execSeq [.loadSib dst base idx SCALE_8 (d1 + d2)] s) ∧
    (execSeq [.loadSib dst base idx SCALE_8 (d1 + d2)] s).gpr dst =
      s.mem (s.gpr base + s.gpr idx * 8#64 + disp64 (d1 + d2)) := by
  constructor
  · exact ruleB1_leaSib_loadMem_sound tmp base idx dst SCALE_8 d1 d2 liveGpr liveFlags hIdx hDisp hDead s
  · simp only [execSeq, execInst, setGpr_gpr_same, sibAddr_scale8_eq_mul8]

/-- **Rule B1+ (`x64_peephole_ext.zed`)**:
    `add_rr base, idx; load_mem dst, [base + d]`
    folds into `load_sib dst, [base + idx*1 + d]` when `base` is dead or overwritten by `dst`
    and `RFLAGS` are dead. -/
theorem ruleB1p_addRR_loadMem_sound
    (base idx dst : Reg) (d : Int)
    (liveGpr : Reg → Bool)
    (_hIdx : validSibIdx idx = true)
    (hDead : dst = base ∨ liveGpr base = false)
    (s : MState) :
    EqOn liveGpr false
      (execSeq [.addRR base idx, .loadMem dst base d] s)
      (execSeq [.loadSib dst base idx SCALE_1 d] s) := by
  refine ⟨?_, rfl, (fun h => by cases h), rfl⟩
  intro r hr
  simp only [execSeq, execInst, setFlags_gpr, setFlags_mem, setGpr_gpr_same, setGpr_mem]
  by_cases hrd : r = dst
  · subst hrd
    simp only [setGpr_gpr_same, sibAddr_scale1]
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrb : r = base
    · subst hrb
      cases hDead with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrb]

/-- **Rule B2 (4-instruction shifted-index SIB load, `x64_peephole_ext.zed`)**:
    `mov tmp, idx; shl tmp, s; lea_sib addr, [base + tmp*1 + 0]; load_mem dst, [addr + d]`
    folds into `load_sib dst, [base + idx*(1<<s) + d]` when `base ≠ tmp`, `idx ≠ RSP`,
    both `tmp` and `addr` are dead or overwritten by `dst`, and `RFLAGS` are dead. -/
theorem ruleB2_4inst_sib_load_sound
    (tmp addr base idx dst : Reg) (scale : Scale) (d : Int)
    (liveGpr : Reg → Bool)
    (hBaseNeTmp : base ≠ tmp)
    (_hIdx : validSibIdx idx = true)
    (hDeadTmp : dst = tmp ∨ liveGpr tmp = false)
    (hDeadAddr : dst = addr ∨ liveGpr addr = false)
    (s : MState) :
    EqOn liveGpr false
      (execSeq [.movRR tmp idx, .shlRI tmp scale.val, .leaSib addr base tmp SCALE_1 0, .loadMem dst addr d] s)
      (execSeq [.loadSib dst base idx scale d] s) := by
  have hMod : scale.val % 64 = scale.val := Nat.mod_eq_of_lt (Nat.lt_trans scale.isLt (by decide))
  refine ⟨?_, rfl, (fun h => by cases h), rfl⟩
  intro r hr
  simp only [execSeq, execInst, setFlags_gpr, setFlags_mem, setGpr_gpr_same, setGpr_mem, hMod]
  by_cases hrd : r = dst
  · subst hrd
    simp only [setGpr_gpr_same, setGpr_gpr_ne _ hBaseNeTmp]
    have h0 : sibAddr (s.gpr base) (s.gpr idx <<< scale.val) SCALE_1 0 + disp64 d =
              sibAddr (s.gpr base) (s.gpr idx) scale d := by
      rw [sibAddr_add_disp, Int.zero_add, sibAddr_shifted_index]
    rw [h0]
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hra : r = addr
    · subst hra
      cases hDeadAddr with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp only [setGpr_gpr_ne _ hra]
      by_cases hrt : r = tmp
      · subst hrt
        cases hDeadTmp with
        | inl heq => exact absurd heq.symm hrd
        | inr hdead => rw [hdead] at hr; cases hr
      · simp [setGpr_gpr_ne _ hrt]

/-- **Rule B2 (4-instruction) specialized to `[base + idx*8 + disp]` (`shl tmp, 3`)**:
    directly proves the canonical 64-bit array element load folding. -/
theorem ruleB2_4inst_scale8_sound
    (tmp addr base idx dst : Reg) (d : Int)
    (liveGpr : Reg → Bool)
    (hBaseNeTmp : base ≠ tmp)
    (hIdx : validSibIdx idx = true)
    (hDeadTmp : dst = tmp ∨ liveGpr tmp = false)
    (hDeadAddr : dst = addr ∨ liveGpr addr = false)
    (s : MState) :
    EqOn liveGpr false
      (execSeq [.movRR tmp idx, .shlRI tmp 3, .leaSib addr base tmp SCALE_1 0, .loadMem dst addr d] s)
      (execSeq [.loadSib dst base idx SCALE_8 d] s) ∧
    (execSeq [.loadSib dst base idx SCALE_8 d] s).gpr dst =
      s.mem (s.gpr base + s.gpr idx * 8#64 + disp64 d) := by
  constructor
  · exact ruleB2_4inst_sib_load_sound tmp addr base idx dst SCALE_8 d liveGpr hBaseNeTmp hIdx hDeadTmp hDeadAddr s
  · simp only [execSeq, execInst, setGpr_gpr_same, sibAddr_scale8_eq_mul8]

/-- **Rule B2 (3-instruction in-place shifted-index SIB load, `x64_peephole_ext.zed`)**:
    `shl idx, s; lea_sib addr, [base + idx*1 + 0]; load_mem dst, [addr + d]`
    folds into `load_sib dst, [base + idx*(1<<s) + d]` when `base ≠ idx`, `idx ≠ RSP`,
    both `idx` and `addr` are dead or overwritten by `dst`, and `RFLAGS` are dead. -/
theorem ruleB2_3inst_sib_load_sound
    (addr base idx dst : Reg) (scale : Scale) (d : Int)
    (liveGpr : Reg → Bool)
    (hBaseNeIdx : base ≠ idx)
    (_hIdx : validSibIdx idx = true)
    (hDeadIdx : dst = idx ∨ liveGpr idx = false)
    (hDeadAddr : dst = addr ∨ liveGpr addr = false)
    (s : MState) :
    EqOn liveGpr false
      (execSeq [.shlRI idx scale.val, .leaSib addr base idx SCALE_1 0, .loadMem dst addr d] s)
      (execSeq [.loadSib dst base idx scale d] s) := by
  have hMod : scale.val % 64 = scale.val := Nat.mod_eq_of_lt (Nat.lt_trans scale.isLt (by decide))
  refine ⟨?_, rfl, (fun h => by cases h), rfl⟩
  intro r hr
  simp only [execSeq, execInst, setFlags_gpr, setFlags_mem, setGpr_gpr_same, setGpr_mem, hMod]
  by_cases hrd : r = dst
  · subst hrd
    simp only [setGpr_gpr_same, setGpr_gpr_ne _ hBaseNeIdx]
    have h0 : sibAddr (s.gpr base) (s.gpr idx <<< scale.val) SCALE_1 0 + disp64 d =
              sibAddr (s.gpr base) (s.gpr idx) scale d := by
      rw [sibAddr_add_disp, Int.zero_add, sibAddr_shifted_index]
    rw [h0]
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hra : r = addr
    · subst hra
      cases hDeadAddr with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp only [setGpr_gpr_ne _ hra]
      by_cases hri : r = idx
      · subst hri
        cases hDeadIdx with
        | inl heq => exact absurd heq.symm hrd
        | inr hdead => rw [hdead] at hr; cases hr
      · simp [setGpr_gpr_ne _ hri]

/-- **Rule B3 (3-instruction shifted-index SIB LEA, `x64_peephole_ext.zed`)**:
    `mov tmp, idx; shl tmp, s; lea_sib dst, [base + tmp*1 + d]`
    folds into `lea_sib dst, [base + idx*(1<<s) + d]`. -/
theorem ruleB3_shifted_leaSib_sound
    (tmp base idx dst : Reg) (scale : Scale) (d : Int)
    (liveGpr : Reg → Bool)
    (hBaseNeTmp : base ≠ tmp)
    (_hIdx : validSibIdx idx = true)
    (hDeadTmp : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr false
      (execSeq [.movRR tmp idx, .shlRI tmp scale.val, .leaSib dst base tmp SCALE_1 d] s)
      (execSeq [.leaSib dst base idx scale d] s) := by
  have hMod : scale.val % 64 = scale.val := Nat.mod_eq_of_lt (Nat.lt_trans scale.isLt (by decide))
  refine ⟨?_, rfl, (fun h => by cases h), rfl⟩
  intro r hr
  simp only [execSeq, execInst, setFlags_gpr, setGpr_gpr_same, hMod]
  by_cases hrd : r = dst
  · subst hrd
    simp only [setGpr_gpr_same, setGpr_gpr_ne _ hBaseNeTmp, sibAddr_shifted_index]
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrt : r = tmp
    · subst hrt
      cases hDeadTmp with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrt]

/-- **Rule B-Mem Load (`x64_peephole_ext.zed`)**:
    `lea_mem tmp, [base + d1]; load_mem dst, [tmp + d2]` -> `load_mem dst, [base + (d1 + d2)]`. -/
theorem ruleB_leaMem_loadMem_sound
    (tmp base dst : Reg) (d1 d2 : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (_hDisp : fitsI32 (d1 + d2) = true)
    (hDead : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.leaMem tmp base d1, .loadMem dst tmp d2] s)
      (execSeq [.loadMem dst base (d1 + d2)] s) := by
  refine ⟨?_, rfl, fun _ => rfl, rfl⟩
  intro r hr
  simp only [execSeq, execInst, setGpr_gpr_same, setGpr_mem]
  by_cases hrd : r = dst
  · subst hrd
    simp only [setGpr_gpr_same, base_add_disp_add]
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrt : r = tmp
    · subst hrt
      cases hDead with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrt]

/-- **Rule B-Mem Store (`x64_peephole_ext.zed`)**:
    `lea_mem tmp, [base + d1]; store_mem [tmp + d2], src` -> `store_mem [base + (d1 + d2)], src`
    when `src ≠ tmp` and `tmp` is dead. -/
theorem ruleB_leaMem_storeMem_sound
    (tmp base src : Reg) (d1 d2 : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (_hDisp : fitsI32 (d1 + d2) = true)
    (hSrcNeTmp : src ≠ tmp)
    (hDead : liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.leaMem tmp base d1, .storeMem tmp src d2] s)
      (execSeq [.storeMem base src (d1 + d2)] s) := by
  refine ⟨?_, rfl, fun _ => rfl, ?_⟩
  · intro r hr
    simp only [execSeq, execInst, setMem_gpr]
    have hrt : r ≠ tmp := by
      intro h; subst h; rw [hDead] at hr; cases hr
    simp [setGpr_gpr_ne _ hrt]
  · simp only [execSeq, execInst, setGpr_gpr_same, setGpr_gpr_ne _ hSrcNeTmp, base_add_disp_add,
      MState.setMem, setGpr_mem]

/-- Counted-loop execution of a machine body for `n` iterations. -/
def execLoop (body : List Inst) : Nat → MState → MState
  | 0, s => s
  | n + 1, s => execLoop body n (execSeq body s)

/-- **Loop-Body SIB Peephole Induction Theorem**:
    If `optBody` is `EqOn liveGpr liveFlags`-equivalent to `origBody` on every state,
    and `origBody` respects `EqOn liveGpr liveFlags` (i.e. only reads live registers/flags),
    then executing `n` iterations of `origBody` and `n` iterations of `optBody` yields
    `EqOn liveGpr liveFlags`-equivalent architectural states for every `n : Nat`. -/
theorem loop_body_peephole_sound
    (origBody optBody : List Inst)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hCong : ∀ s1 s2, EqOn liveGpr liveFlags s1 s2 →
      EqOn liveGpr liveFlags (execSeq origBody s1) (execSeq origBody s2))
    (hStep : ∀ s, EqOn liveGpr liveFlags (execSeq origBody s) (execSeq optBody s))
    (n : Nat) :
    ∀ s1 s2, EqOn liveGpr liveFlags s1 s2 →
      EqOn liveGpr liveFlags (execLoop origBody n s1) (execLoop optBody n s2) := by
  induction n with
  | zero =>
      intro s1 s2 h
      exact h
  | succ k ih =>
      intro s1 s2 h
      have h1 : EqOn liveGpr liveFlags (execSeq origBody s1) (execSeq origBody s2) := hCong s1 s2 h
      have h2 : EqOn liveGpr liveFlags (execSeq origBody s2) (execSeq optBody s2) := hStep s2
      exact ih (execSeq origBody s1) (execSeq optBody s2) (h1.trans h2)

/-! ============================================================================
    Part 3: Dead-Temp Memory-Operand Folding (Rules C / C+ & Load-Op Fusion)
    ============================================================================ -/

/-- **Rule C1 (`x64_peephole_ext.zed`, SIB load destination forwarding)**:
    `load_sib tmp, [base + idx*scale + d]; mov dst, tmp` -> `load_sib dst, [base + idx*scale + d]`
    when `tmp` is dead. -/
theorem ruleC1_loadSib_mov_sound
    (tmp base idx dst : Reg) (scale : Scale) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hDead : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.loadSib tmp base idx scale d, .movRR dst tmp] s)
      (execSeq [.loadSib dst base idx scale d] s) := by
  refine ⟨?_, rfl, fun _ => rfl, rfl⟩
  intro r hr
  simp only [execSeq, execInst, setGpr_gpr_same]
  by_cases hrd : r = dst
  · subst hrd; simp
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrt : r = tmp
    · subst hrt
      cases hDead with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrt]

/-- **Rule C1 (`load_mem` destination forwarding)**:
    `load_mem tmp, [base + d]; mov dst, tmp` -> `load_mem dst, [base + d]`. -/
theorem ruleC1_loadMem_mov_sound
    (tmp base dst : Reg) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hDead : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.loadMem tmp base d, .movRR dst tmp] s)
      (execSeq [.loadMem dst base d] s) := by
  refine ⟨?_, rfl, fun _ => rfl, rfl⟩
  intro r hr
  simp only [execSeq, execInst, setGpr_gpr_same]
  by_cases hrd : r = dst
  · subst hrd; simp
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrt : r = tmp
    · subst hrt
      cases hDead with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrt]

/-- **Rule C2 (`x64_peephole_ext.zed`, source forwarding into `load_mem`)**:
    `mov tmp, src; load_mem dst, [tmp + d]` -> `load_mem dst, [src + d]`. -/
theorem ruleC2_mov_loadMem_sound
    (tmp src dst : Reg) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hDead : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.movRR tmp src, .loadMem dst tmp d] s)
      (execSeq [.loadMem dst src d] s) := by
  refine ⟨?_, rfl, fun _ => rfl, rfl⟩
  intro r hr
  simp only [execSeq, execInst, setGpr_gpr_same, setGpr_mem]
  by_cases hrd : r = dst
  · subst hrd; simp
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrt : r = tmp
    · subst hrt
      cases hDead with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrt]

/-- **Rule C2 (`x64_peephole_ext.zed`, source forwarding into `store_mem`)**:
    `mov tmp, src; store_mem [base + d], val` with `tmp` substituted by `src` in `base` and/or `val`
    when `tmp` is dead. -/
theorem ruleC2_mov_storeMem_sound
    (tmp src base val : Reg) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hDead : liveGpr tmp = false)
    (s : MState) :
    let base' := if base = tmp then src else base
    let val'  := if val = tmp then src else val
    EqOn liveGpr liveFlags
      (execSeq [.movRR tmp src, .storeMem base val d] s)
      (execSeq [.storeMem base' val' d] s) := by
  intro base' val'
  refine ⟨?_, rfl, fun _ => rfl, ?_⟩
  · intro r hr
    simp only [execSeq, execInst, setMem_gpr]
    have hrt : r ≠ tmp := by
      intro h; subst h; rw [hDead] at hr; cases hr
    simp [setGpr_gpr_ne _ hrt]
  · simp only [execSeq, execInst, base', val']
    by_cases hb : base = tmp <;> by_cases hv : val = tmp <;>
      simp [hb, hv, MState.setGpr, MState.setMem]

/-- **Rule C2 (`x64_peephole_ext.zed`, source forwarding into `load_sib`)**:
    `mov tmp, src; load_sib dst, [base + idx*scale + d]` with `tmp` replaced by `src` in
    `base` and/or `idx` (respecting `src ≠ RSP` when `idx = tmp`). -/
theorem ruleC2_mov_loadSib_sound
    (tmp src base idx dst : Reg) (scale : Scale) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (_hIdx : idx = tmp → validSibIdx src = true)
    (hDead : dst = tmp ∨ liveGpr tmp = false)
    (s : MState) :
    let base' := if base = tmp then src else base
    let idx'  := if idx = tmp then src else idx
    EqOn liveGpr liveFlags
      (execSeq [.movRR tmp src, .loadSib dst base idx scale d] s)
      (execSeq [.loadSib dst base' idx' scale d] s) := by
  intro base' idx'
  refine ⟨?_, rfl, fun _ => rfl, rfl⟩
  intro r hr
  simp only [execSeq, execInst, setGpr_mem]
  by_cases hrd : r = dst
  · subst hrd
    simp only [setGpr_gpr_same, base', idx']
    by_cases hb : base = tmp <;> by_cases hi : idx = tmp <;>
      simp [hb, hi, MState.setGpr]
  · simp only [setGpr_gpr_ne _ hrd]
    by_cases hrt : r = tmp
    · subst hrt
      cases hDead with
      | inl heq => exact absurd heq.symm hrd
      | inr hdead => rw [hdead] at hr; cases hr
    · simp [setGpr_gpr_ne _ hrt]

/-- **Rule C-Add (`x64_peephole_ext.zed`)**:
    `mov tmp, src; add_ri tmp, imm` -> `lea_mem tmp, [src + imm]` when `RFLAGS` are dead. -/
theorem ruleC_mov_addRI_to_lea_sound
    (tmp src : Reg) (imm : Int)
    (liveGpr : Reg → Bool)
    (_hDisp : fitsI32 imm = true)
    (s : MState) :
    EqOn liveGpr false
      (execSeq [.movRR tmp src, .addRI tmp imm] s)
      (execSeq [.leaMem tmp src imm] s) := by
  refine ⟨?_, rfl, (fun h => by cases h), rfl⟩
  intro r _hr
  simp only [execSeq, execInst, setFlags_gpr, setGpr_gpr_same]
  by_cases hrt : r = tmp
  · subst hrt; simp
  · simp [setGpr_gpr_ne _ hrt]

/-- **Rule C-Sub (`x64_peephole_ext.zed`)**:
    `mov tmp, src; sub_ri tmp, imm` -> `lea_mem tmp, [src + (-imm)]` when `fitsI32 (-imm)` and
    `RFLAGS` are dead. -/
theorem ruleC_mov_subRI_to_lea_sound
    (tmp src : Reg) (imm : Int)
    (liveGpr : Reg → Bool)
    (_hDisp : fitsI32 (-imm) = true)
    (s : MState) :
    EqOn liveGpr false
      (execSeq [.movRR tmp src, .subRI tmp imm] s)
      (execSeq [.leaMem tmp src (-imm)] s) := by
  refine ⟨?_, rfl, (fun h => by cases h), rfl⟩
  intro r _hr
  simp only [execSeq, execInst, setFlags_gpr, setGpr_gpr_same, disp64_neg]
  by_cases hrt : r = tmp
  · subst hrt; simp [BitVec.sub_eq_add_neg]
  · simp [setGpr_gpr_ne _ hrt]

/-- **Dead-Temp Memory-Operand Folding (`load_mem` + `add_rr` -> `add_mem`)**:
    Folds a dead temporary holding a loaded memory value directly into the memory operand of `add`,
    preserving ALL live GPRs, XMMs, memory, AND exact `RFLAGS`! -/
theorem deadTemp_loadMem_addRR_sound
    (tmp base dst : Reg) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hDstNeTmp : dst ≠ tmp)
    (hDead : liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.loadMem tmp base d, .addRR dst tmp] s)
      (execSeq [.addMem dst base d] s) := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · intro r hr
    simp only [execSeq, execInst, setFlags_gpr, setGpr_gpr_same, setGpr_gpr_ne _ hDstNeTmp]
    by_cases hrd : r = dst
    · subst hrd; simp
    · simp only [setGpr_gpr_ne _ hrd]
      have hrt : r ≠ tmp := by
        intro h; subst h; rw [hDead] at hr; cases hr
      simp [setGpr_gpr_ne _ hrt]
  · intro _hf
    simp only [execSeq, execInst, setFlags_flags, setGpr_gpr_same, setGpr_gpr_ne _ hDstNeTmp]

/-- **Dead-Temp SIB Memory-Operand Folding (`load_sib` + `add_rr` -> `add_sib`)**:
    Folds a dead temporary loaded from `[base + idx*scale + d]` directly into `add dst, [base + idx*scale + d]`,
    preserving ALL live GPRs, XMMs, memory, AND exact `RFLAGS`! -/
theorem deadTemp_loadSib_addRR_sound
    (tmp base idx dst : Reg) (scale : Scale) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hDstNeTmp : dst ≠ tmp)
    (hDead : liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.loadSib tmp base idx scale d, .addRR dst tmp] s)
      (execSeq [.addSib dst base idx scale d] s) := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · intro r hr
    simp only [execSeq, execInst, setFlags_gpr, setGpr_gpr_same, setGpr_gpr_ne _ hDstNeTmp]
    by_cases hrd : r = dst
    · subst hrd; simp
    · simp only [setGpr_gpr_ne _ hrd]
      have hrt : r ≠ tmp := by
        intro h; subst h; rw [hDead] at hr; cases hr
      simp [setGpr_gpr_ne _ hrt]
  · intro _hf
    simp only [execSeq, execInst, setFlags_flags, setGpr_gpr_same, setGpr_gpr_ne _ hDstNeTmp]

/-- **Dead-Temp SIB Compare Folding (`load_sib` + `cmp_rr` -> `cmp_sib`)**:
    Folds a dead temporary loaded from `[base + idx*scale + d]` directly into `cmp a, [base + idx*scale + d]`,
    preserving ALL live GPRs, XMMs, memory, AND exact `RFLAGS`! -/
theorem deadTemp_loadSib_cmpRR_sound
    (tmp base idx a : Reg) (scale : Scale) (d : Int)
    (liveGpr : Reg → Bool) (liveFlags : Bool)
    (hANeTmp : a ≠ tmp)
    (hDead : liveGpr tmp = false)
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq [.loadSib tmp base idx scale d, .cmpRR a tmp] s)
      (execSeq [.cmpSib a base idx scale d] s) := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · intro r hr
    simp only [execSeq, execInst, setFlags_gpr]
    have hrt : r ≠ tmp := by
      intro h; subst h; rw [hDead] at hr; cases hr
    simp [setGpr_gpr_ne _ hrt]
  · intro _hf
    simp only [execSeq, execInst, setFlags_flags, setGpr_gpr_same, setGpr_gpr_ne _ hANeTmp]

/-! ============================================================================
    Part 4: Redundant Stack-Reload Elimination (`EbbCache` / `try_ebb_rbp`)
    ============================================================================ -/

/-- Exact `[rbp + disp]` 8-byte aligned signed-32-bit frame-slot predicate,
    matching `is_rbp_slot` in `zed/backend/x64_full/x64_peephole.zed`. -/
def isRbpSlot (base : Reg) (disp : Int) : Bool :=
  base == REG_RBP && disp % 8 == 0 && fitsI32 disp

/-- Extended basic block `[rbp + disp]` frame-slot register cache (`EbbCache` in `x64_peephole.zed`). -/
structure EbbCache where
  gs : Reg → Option Int
  xs : XmmReg → Option Int

/-- Empty cache with no known frame-slot bindings. -/
def emptyCache : EbbCache :=
  { gs := fun _ => none, xs := fun _ => none }

/-- Semantic validity invariant of `EbbCache` on machine state `s`:
    every cached GPR/XMM holds the exact current 64-bit word stored at `[rbp + disp]`,
    and every cached displacement is an 8-byte aligned signed-32-bit frame offset. -/
structure CacheValid (c : EbbCache) (s : MState) : Prop where
  gpr_valid : ∀ r d, c.gs r = some d →
    isFramePtr r = false ∧ d % 8 = 0 ∧ fitsI32 d = true ∧
    s.gpr r = s.mem (s.gpr REG_RBP + disp64 d)
  xmm_valid : ∀ x d, c.xs x = some d →
    d % 8 = 0 ∧ fitsI32 d = true ∧
    s.xmm x = s.mem (s.gpr REG_RBP + disp64 d)

theorem emptyCache_valid (s : MState) : CacheValid emptyCache s :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- Invalidate all GPR entries caching displacement `d`. -/
def invGprSlot (gs : Reg → Option Int) (d : Int) : Reg → Option Int :=
  fun r => if gs r == some d then none else gs r

/-- Invalidate all XMM entries caching displacement `d`. -/
def invXmmSlot (xs : XmmReg → Option Int) (d : Int) : XmmReg → Option Int :=
  fun x => if xs x == some d then none else xs x

/-- Update one GPR entry in `EbbCache`. -/
def setGprSlot (gs : Reg → Option Int) (r : Reg) (v : Option Int) : Reg → Option Int :=
  fun r' => if r' = r then v else gs r'

/-- Update one XMM entry in `EbbCache`. -/
def setXmmSlot (xs : XmmReg → Option Int) (x : XmmReg) (v : Option Int) : XmmReg → Option Int :=
  fun x' => if x' = x then v else xs x'

/-- Find a GPR currently caching `[rbp + d]`, matching `find_slot_reg` in `x64_peephole.zed`. -/
def findGprSlot (gs : Reg → Option Int) (d : Int) : Option Reg :=
  (List.finRange 16).find? (fun r => gs r == some d)

/-- Find an XMM register currently caching `[rbp + d]`. -/
def findXmmSlot (xs : XmmReg → Option Int) (d : Int) : Option XmmReg :=
  (List.finRange 16).find? (fun x => xs x == some d)

theorem findGprSlot_some {gs : Reg → Option Int} {d : Int} {r : Reg}
    (h : findGprSlot gs d = some r) : gs r = some d := by
  unfold findGprSlot at h
  have hp := List.find?_some h
  simpa using hp

theorem findXmmSlot_some {xs : XmmReg → Option Int} {d : Int} {x : XmmReg}
    (h : findXmmSlot xs d = some x) : xs x = some d := by
  unfold findXmmSlot at h
  have hp := List.find?_some h
  simpa using hp

/-- Abstract transfer function for `EbbCache`, mirroring `cache_step` in `x64_peephole.zed`. -/
def cacheStep (c : EbbCache) (ins : Inst) : EbbCache :=
  match ins with
  | .nop | .cmpRR _ _ | .cmpMem _ _ _ | .cmpSib _ _ _ _ _ => c
  | .movRR dst src =>
      if isFramePtr dst then emptyCache
      else
        let v := if isFramePtr src then none else c.gs src
        { c with gs := setGprSlot c.gs dst v }
  | .movsdRR dst src =>
      { c with xs := setXmmSlot c.xs dst (c.xs src) }
  | .loadMem dst base disp =>
      if isFramePtr dst then emptyCache
      else
        let v := if isRbpSlot base disp then some disp else none
        { c with gs := setGprSlot c.gs dst v }
  | .movsdLoad dst base disp =>
      let v := if isRbpSlot base disp then some disp else none
      { c with xs := setXmmSlot c.xs dst v }
  | .storeMem base src disp =>
      if isRbpSlot base disp then
        let g0 := invGprSlot c.gs disp
        let x0 := invXmmSlot c.xs disp
        let g1 := if isFramePtr src then g0 else setGprSlot g0 src (some disp)
        { gs := g1, xs := x0 }
      else emptyCache
  | .movsdStore base src disp =>
      if isRbpSlot base disp then
        let g0 := invGprSlot c.gs disp
        let x0 := invXmmSlot c.xs disp
        let x1 := setXmmSlot x0 src (some disp)
        { gs := g0, xs := x1 }
      else emptyCache
  | .storeZeroMem base disp =>
      if isRbpSlot base disp then
        { gs := invGprSlot c.gs disp, xs := invXmmSlot c.xs disp }
      else emptyCache
  | .movRI dst _ | .addRR dst _ | .addRI dst _ | .subRI dst _ | .shlRI dst _
  | .leaMem dst _ _ | .leaSib dst _ _ _ _ | .loadSib dst _ _ _ _
  | .addMem dst _ _ | .addSib dst _ _ _ _ =>
      if isFramePtr dst then emptyCache
      else { c with gs := setGprSlot c.gs dst none }
  | .pushR _ | .popR _ | .labelBarrier | .opaqueCall _ => emptyCache

/-- Helper lemma: writing a non-frame-pointer GPR `dst` does not alter `s.gpr REG_RBP`. -/
theorem ne_rbp_of_not_framePtr {r : Reg} (h : isFramePtr r = false) : r ≠ REG_RBP := by
  intro heq
  subst heq
  simp [isFramePtr] at h

/-- **Main Cache Invariant Preservation Theorem**:
    `cacheStep` preserves `CacheValid` across every instruction in the x86-64 model! -/
theorem cacheStep_preserves_valid (c : EbbCache) (ins : Inst) (s : MState)
    (hv : CacheValid c s) :
    CacheValid (cacheStep c ins) (execInst ins s) := by
  cases ins with
  | nop => exact hv
  | cmpRR a b =>
      refine ⟨fun r d h => ?_, fun x d h => ?_⟩
      · exact hv.gpr_valid r d h
      · exact hv.xmm_valid x d h
  | cmpMem a base disp =>
      refine ⟨fun r d h => ?_, fun x d h => ?_⟩
      · exact hv.gpr_valid r d h
      · exact hv.xmm_valid x d h
  | cmpSib a base idx sc disp =>
      refine ⟨fun r d h => ?_, fun x d h => ?_⟩
      · exact hv.gpr_valid r d h
      · exact hv.xmm_valid x d h
  | labelBarrier => exact emptyCache_valid _
  | opaqueCall eff => exact emptyCache_valid _
  | pushR src => exact emptyCache_valid _
  | popR dst => exact emptyCache_valid _
  | movRR dst src =>
      simp only [cacheStep, execInst]
      by_cases hfp : isFramePtr dst = true
      · simp [hfp, emptyCache_valid]
      · have hfpF : isFramePtr dst = false := Bool.eq_false_iff.mpr hfp
        have hNeRbp : REG_RBP ≠ dst := (ne_rbp_of_not_framePtr hfpF).symm
        simp only [hfpF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro r d hr
          simp only [setGprSlot] at hr
          by_cases hrd : r = dst
          · subst hrd
            simp only [↓reduceIte] at hr
            by_cases hsfp : isFramePtr src = true
            · simp [hsfp] at hr
            · have hsfpF : isFramePtr src = false := Bool.eq_false_iff.mpr hsfp
              simp only [hsfpF, Bool.false_eq_true, ↓reduceIte] at hr
              obtain ⟨_, hmod, hfit, hval⟩ := hv.gpr_valid src d hr
              refine ⟨hfpF, hmod, hfit, ?_⟩
              simp [setGpr_gpr_same, setGpr_gpr_ne _ hNeRbp, hval]
          · simp only [hrd, ↓reduceIte] at hr
            obtain ⟨hrfp, hmod, hfit, hval⟩ := hv.gpr_valid r d hr
            refine ⟨hrfp, hmod, hfit, ?_⟩
            simp [setGpr_gpr_ne _ hrd, setGpr_gpr_ne _ hNeRbp, hval]
        · intro x d hx
          obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
          refine ⟨hmod, hfit, ?_⟩
          simp [setGpr_gpr_ne _ hNeRbp, hval]
  | movsdRR dst src =>
      simp only [cacheStep, execInst]
      refine ⟨fun r d hr => hv.gpr_valid r d hr, ?_⟩
      intro x d hx
      simp only [setXmmSlot] at hx
      by_cases hxd : x = dst
      · subst hxd
        simp only [↓reduceIte] at hx
        obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid src d hx
        refine ⟨hmod, hfit, ?_⟩
        simp [setXmm_xmm_same, hval]
      · simp only [hxd, ↓reduceIte] at hx
        obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
        refine ⟨hmod, hfit, ?_⟩
        simp [setXmm_xmm_ne _ hxd, hval]
  | loadMem dst base disp =>
      simp only [cacheStep, execInst]
      by_cases hfp : isFramePtr dst = true
      · simp [hfp, emptyCache_valid]
      · have hfpF : isFramePtr dst = false := Bool.eq_false_iff.mpr hfp
        have hNeRbp : REG_RBP ≠ dst := (ne_rbp_of_not_framePtr hfpF).symm
        simp only [hfpF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro r d hr
          simp only [setGprSlot] at hr
          by_cases hrd : r = dst
          · subst hrd
            simp only [↓reduceIte] at hr
            by_cases hsl : isRbpSlot base disp = true
            · simp only [hsl, ↓reduceIte, Option.some.injEq] at hr
              subst hr
              simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl
              obtain ⟨⟨hbr, hmod⟩, hfit⟩ := hsl
              subst hbr
              refine ⟨hfpF, hmod, hfit, ?_⟩
              simp [setGpr_gpr_same, setGpr_gpr_ne _ hNeRbp]
            · simp [hsl] at hr
          · simp only [hrd, ↓reduceIte] at hr
            obtain ⟨hrfp, hmod, hfit, hval⟩ := hv.gpr_valid r d hr
            refine ⟨hrfp, hmod, hfit, ?_⟩
            simp [setGpr_gpr_ne _ hrd, setGpr_gpr_ne _ hNeRbp, hval]
        · intro x d hx
          obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
          refine ⟨hmod, hfit, ?_⟩
          simp [setGpr_gpr_ne _ hNeRbp, hval]
  | movsdLoad dst base disp =>
      simp only [cacheStep, execInst]
      refine ⟨fun r d hr => hv.gpr_valid r d hr, ?_⟩
      intro x d hx
      simp only [setXmmSlot] at hx
      by_cases hxd : x = dst
      · subst hxd
        simp only [↓reduceIte] at hx
        by_cases hsl : isRbpSlot base disp = true
        · simp only [hsl, ↓reduceIte, Option.some.injEq] at hx
          subst hx
          simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl
          obtain ⟨⟨hbr, hmod⟩, hfit⟩ := hsl
          subst hbr
          refine ⟨hmod, hfit, ?_⟩
          simp [setXmm_xmm_same]
        · simp [hsl] at hx
      · simp only [hxd, ↓reduceIte] at hx
        obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
        refine ⟨hmod, hfit, ?_⟩
        simp [setXmm_xmm_ne _ hxd, hval]
  | storeMem base src disp =>
      simp only [cacheStep, execInst]
      by_cases hsl : isRbpSlot base disp = true
      · simp only [hsl, ↓reduceIte]
        have hsl' := hsl
        simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl'
        obtain ⟨⟨hbr, hmodDisp⟩, hfitDisp⟩ := hsl'
        subst hbr
        refine ⟨?_, ?_⟩
        · intro r d hr
          by_cases hsfp : isFramePtr src = true
          · simp only [hsfp, ↓reduceIte, invGprSlot] at hr
            by_cases heq : c.gs r = some disp
            · simp [heq] at hr
            · have hbeq : (c.gs r == some disp) = false := beq_false_of_ne heq
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hr
              obtain ⟨hrfp, hmod, hfit, hval⟩ := hv.gpr_valid r d hr
              have hneD : d ≠ disp := by
                intro h; subst h; exact heq hr
              have hneAddr : s.gpr REG_RBP + disp64 d ≠ s.gpr REG_RBP + disp64 disp := by
                intro haddr
                have hdeq : disp64 d = disp64 disp := bitvec_add_left_cancel haddr
                exact hneD (fitsI32_disp64_injective hfit hfitDisp hdeq)
              refine ⟨hrfp, hmod, hfit, ?_⟩
              simp [setMem_mem_ne _ hneAddr, hval]
          · have hsfpF : isFramePtr src = false := Bool.eq_false_iff.mpr hsfp
            simp only [hsfpF, Bool.false_eq_true, ↓reduceIte, setGprSlot] at hr
            by_cases hrs : r = src
            · subst hrs
              simp only [↓reduceIte, Option.some.injEq] at hr
              subst hr
              refine ⟨hsfpF, hmodDisp, hfitDisp, ?_⟩
              simp [setMem_mem_same]
            · simp only [hrs, ↓reduceIte, invGprSlot] at hr
              by_cases heq : c.gs r = some disp
              · simp [heq] at hr
              · have hbeq : (c.gs r == some disp) = false := beq_false_of_ne heq
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hr
                obtain ⟨hrfp, hmod, hfit, hval⟩ := hv.gpr_valid r d hr
                have hneD : d ≠ disp := by
                  intro h; subst h; exact heq hr
                have hneAddr : s.gpr REG_RBP + disp64 d ≠ s.gpr REG_RBP + disp64 disp := by
                  intro haddr
                  have hdeq : disp64 d = disp64 disp := bitvec_add_left_cancel haddr
                  exact hneD (fitsI32_disp64_injective hfit hfitDisp hdeq)
                refine ⟨hrfp, hmod, hfit, ?_⟩
                simp [setMem_mem_ne _ hneAddr, hval]
        · intro x d hx
          simp only [invXmmSlot] at hx
          by_cases heq : c.xs x = some disp
          · simp [heq] at hx
          · have hbeq : (c.xs x == some disp) = false := beq_false_of_ne heq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hx
            obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
            have hneD : d ≠ disp := by
              intro h; subst h; exact heq hx
            have hneAddr : s.gpr REG_RBP + disp64 d ≠ s.gpr REG_RBP + disp64 disp := by
              intro haddr
              have hdeq : disp64 d = disp64 disp := bitvec_add_left_cancel haddr
              exact hneD (fitsI32_disp64_injective hfit hfitDisp hdeq)
            refine ⟨hmod, hfit, ?_⟩
            simp [setMem_mem_ne _ hneAddr, hval]
      · simp [hsl, emptyCache_valid]
  | movsdStore base src disp =>
      simp only [cacheStep, execInst]
      by_cases hsl : isRbpSlot base disp = true
      · simp only [hsl, ↓reduceIte]
        have hsl' := hsl
        simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl'
        obtain ⟨⟨hbr, hmodDisp⟩, hfitDisp⟩ := hsl'
        subst hbr
        refine ⟨?_, ?_⟩
        · intro r d hr
          simp only [invGprSlot] at hr
          by_cases heq : c.gs r = some disp
          · simp [heq] at hr
          · have hbeq : (c.gs r == some disp) = false := beq_false_of_ne heq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hr
            obtain ⟨hrfp, hmod, hfit, hval⟩ := hv.gpr_valid r d hr
            have hneD : d ≠ disp := by
              intro h; subst h; exact heq hr
            have hneAddr : s.gpr REG_RBP + disp64 d ≠ s.gpr REG_RBP + disp64 disp := by
              intro haddr
              have hdeq : disp64 d = disp64 disp := bitvec_add_left_cancel haddr
              exact hneD (fitsI32_disp64_injective hfit hfitDisp hdeq)
            refine ⟨hrfp, hmod, hfit, ?_⟩
            simp [setMem_mem_ne _ hneAddr, hval]
        · intro x d hx
          simp only [setXmmSlot] at hx
          by_cases hxs : x = src
          · subst hxs
            simp only [↓reduceIte, Option.some.injEq] at hx
            subst hx
            refine ⟨hmodDisp, hfitDisp, ?_⟩
            simp [setMem_mem_same]
          · simp only [hxs, ↓reduceIte, invXmmSlot] at hx
            by_cases heq : c.xs x = some disp
            · simp [heq] at hx
            · have hbeq : (c.xs x == some disp) = false := beq_false_of_ne heq
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hx
              obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
              have hneD : d ≠ disp := by
                intro h; subst h; exact heq hx
              have hneAddr : s.gpr REG_RBP + disp64 d ≠ s.gpr REG_RBP + disp64 disp := by
                intro haddr
                have hdeq : disp64 d = disp64 disp := bitvec_add_left_cancel haddr
                exact hneD (fitsI32_disp64_injective hfit hfitDisp hdeq)
              refine ⟨hmod, hfit, ?_⟩
              simp [setMem_mem_ne _ hneAddr, hval]
      · simp [hsl, emptyCache_valid]
  | storeZeroMem base disp =>
      simp only [cacheStep, execInst]
      by_cases hsl : isRbpSlot base disp = true
      · simp only [hsl, ↓reduceIte]
        have hsl' := hsl
        simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl'
        obtain ⟨⟨hbr, _hmodDisp⟩, hfitDisp⟩ := hsl'
        subst hbr
        refine ⟨?_, ?_⟩
        · intro r d hr
          simp only [invGprSlot] at hr
          by_cases heq : c.gs r = some disp
          · simp [heq] at hr
          · have hbeq : (c.gs r == some disp) = false := beq_false_of_ne heq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hr
            obtain ⟨hrfp, hmod, hfit, hval⟩ := hv.gpr_valid r d hr
            have hneD : d ≠ disp := by
              intro h; subst h; exact heq hr
            have hneAddr : s.gpr REG_RBP + disp64 d ≠ s.gpr REG_RBP + disp64 disp := by
              intro haddr
              have hdeq : disp64 d = disp64 disp := bitvec_add_left_cancel haddr
              exact hneD (fitsI32_disp64_injective hfit hfitDisp hdeq)
            refine ⟨hrfp, hmod, hfit, ?_⟩
            simp [setMem_mem_ne _ hneAddr, hval]
        · intro x d hx
          simp only [invXmmSlot] at hx
          by_cases heq : c.xs x = some disp
          · simp [heq] at hx
          · have hbeq : (c.xs x == some disp) = false := beq_false_of_ne heq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hx
            obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
            have hneD : d ≠ disp := by
              intro h; subst h; exact heq hx
            have hneAddr : s.gpr REG_RBP + disp64 d ≠ s.gpr REG_RBP + disp64 disp := by
              intro haddr
              have hdeq : disp64 d = disp64 disp := bitvec_add_left_cancel haddr
              exact hneD (fitsI32_disp64_injective hfit hfitDisp hdeq)
            refine ⟨hmod, hfit, ?_⟩
            simp [setMem_mem_ne _ hneAddr, hval]
      · simp [hsl, emptyCache_valid]
  | movRI dst _ | addRR dst _ | addRI dst _ | subRI dst _ | shlRI dst _
  | leaMem dst _ _ | leaSib dst _ _ _ _ | loadSib dst _ _ _ _
  | addMem dst _ _ | addSib dst _ _ _ _ =>
      simp only [cacheStep, execInst]
      by_cases hfp : isFramePtr dst = true
      · simp [hfp, emptyCache_valid]
      · have hfpF : isFramePtr dst = false := Bool.eq_false_iff.mpr hfp
        have hNeRbp : REG_RBP ≠ dst := (ne_rbp_of_not_framePtr hfpF).symm
        simp only [hfpF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro r d hr
          simp only [setGprSlot] at hr
          by_cases hrd : r = dst
          · subst hrd; simp at hr
          · simp only [hrd, ↓reduceIte] at hr
            obtain ⟨hrfp, hmod, hfit, hval⟩ := hv.gpr_valid r d hr
            refine ⟨hrfp, hmod, hfit, ?_⟩
            simp [setGpr_gpr_ne _ hrd, setGpr_gpr_ne _ hNeRbp, hval]
        · intro x d hx
          obtain ⟨hmod, hfit, hval⟩ := hv.xmm_valid x d hx
          refine ⟨hmod, hfit, ?_⟩
          simp [setGpr_gpr_ne _ hNeRbp, hval]

/-- **Redundant Stack-Reload Elision (`try_ebb_rbp` Case 1)**:
    If `dst` already caches `[rbp + disp]`, `load_mem dst, [rbp + disp]` is a complete no-op. -/
theorem ebb_redundant_reload_elide_sound
    (c : EbbCache) (s : MState) (dst base : Reg) (disp : Int)
    (hv : CacheValid c s)
    (hsl : isRbpSlot base disp = true)
    (hHit : c.gs dst = some disp) :
    execInst (.loadMem dst base disp) s = s := by
  simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl
  obtain ⟨⟨hbr, _⟩, _⟩ := hsl
  subst hbr
  obtain ⟨_, _, _, hval⟩ := hv.gpr_valid dst disp hHit
  simp only [execInst, ← hval, setGpr_self]

/-- **Cross-Register Stack-Reload Forwarding (`try_ebb_rbp` Case 2)**:
    If another register `r` caches `[rbp + disp]`, `load_mem dst, [rbp + disp]`
    is semantically identical to `mov dst, r`! -/
theorem ebb_cross_reg_reload_forward_sound
    (c : EbbCache) (s : MState) (dst base r : Reg) (disp : Int)
    (hv : CacheValid c s)
    (hsl : isRbpSlot base disp = true)
    (hHit : c.gs r = some disp) :
    execInst (.loadMem dst base disp) s = execInst (.movRR dst r) s := by
  simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl
  obtain ⟨⟨hbr, _⟩, _⟩ := hsl
  subst hbr
  obtain ⟨_, _, _, hval⟩ := hv.gpr_valid r disp hHit
  simp only [execInst, ← hval]

/-- **Redundant XMM Stack-Reload Elision (`try_ebb_rbp` XMM Case 1)**. -/
theorem ebb_redundant_xmm_reload_elide_sound
    (c : EbbCache) (s : MState) (dst : XmmReg) (base : Reg) (disp : Int)
    (hv : CacheValid c s)
    (hsl : isRbpSlot base disp = true)
    (hHit : c.xs dst = some disp) :
    execInst (.movsdLoad dst base disp) s = s := by
  simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl
  obtain ⟨⟨hbr, _⟩, _⟩ := hsl
  subst hbr
  obtain ⟨_, _, hval⟩ := hv.xmm_valid dst disp hHit
  simp only [execInst, ← hval, setXmm_self]

/-- **Cross-Register XMM Stack-Reload Forwarding (`try_ebb_rbp` XMM Case 2)**. -/
theorem ebb_cross_xmm_reload_forward_sound
    (c : EbbCache) (s : MState) (dst x : XmmReg) (base : Reg) (disp : Int)
    (hv : CacheValid c s)
    (hsl : isRbpSlot base disp = true)
    (hHit : c.xs x = some disp) :
    execInst (.movsdLoad dst base disp) s = execInst (.movsdRR dst x) s := by
  simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl
  obtain ⟨⟨hbr, _⟩, _⟩ := hsl
  subst hbr
  obtain ⟨_, _, hval⟩ := hv.xmm_valid x disp hHit
  simp only [execInst, ← hval]

/-- **Redundant Stack-Store Elision (`try_ebb_rbp` Store Case 1)**:
    If `src` already caches `[rbp + disp]`, `store_mem [rbp + disp], src` is a complete no-op. -/
theorem ebb_redundant_store_elide_sound
    (c : EbbCache) (s : MState) (base src : Reg) (disp : Int)
    (hv : CacheValid c s)
    (hsl : isRbpSlot base disp = true)
    (hHit : c.gs src = some disp) :
    execInst (.storeMem base src disp) s = s := by
  simp only [isRbpSlot, Bool.and_eq_true, beq_iff_eq] at hsl
  obtain ⟨⟨hbr, _⟩, _⟩ := hsl
  subst hbr
  obtain ⟨_, _, _, hval⟩ := hv.gpr_valid src disp hHit
  simp only [execInst, hval, setMem_self]

/-- **Dead Prior Stack-Store Elimination (`try_ebb_rbp` Store Case 2)**:
    Back-to-back stores to the same `[rbp + disp]` frame slot make the first store dead. -/
theorem ebb_dead_prior_store_elide_sound
    (base src1 src2 : Reg) (disp : Int) (s : MState) :
    execSeq [.storeMem base src1 disp, .storeMem base src2 disp] s =
    execSeq [.storeMem base src2 disp] s := by
  simp only [execSeq, execInst, setMem_gpr, setMem_overwrite]

/-- Executable EBB redundant stack-reload & redundant stack-store elimination pass,
    directly mirroring `try_ebb_rbp` in `zed/backend/x64_full/x64_peephole.zed`. -/
def ebbRewrite (c : EbbCache) : List Inst → List Inst
  | [] => []
  | ins :: rest =>
      match ins with
      | .loadMem dst base disp =>
          if isRbpSlot base disp && !isFramePtr dst then
            if c.gs dst == some disp then
              ebbRewrite c rest
            else
              match findGprSlot c.gs disp with
              | some r =>
                  .movRR dst r :: ebbRewrite (cacheStep c (.loadMem dst base disp)) rest
              | none =>
                  ins :: ebbRewrite (cacheStep c ins) rest
          else
            ins :: ebbRewrite (cacheStep c ins) rest
      | .movsdLoad dst base disp =>
          if isRbpSlot base disp then
            if c.xs dst == some disp then
              ebbRewrite c rest
            else
              match findXmmSlot c.xs disp with
              | some x =>
                  .movsdRR dst x :: ebbRewrite (cacheStep c (.movsdLoad dst base disp)) rest
              | none =>
                  ins :: ebbRewrite (cacheStep c ins) rest
          else
            ins :: ebbRewrite (cacheStep c ins) rest
      | .storeMem base src disp =>
          if isRbpSlot base disp && !isFramePtr src && c.gs src == some disp then
            ebbRewrite c rest
          else
            ins :: ebbRewrite (cacheStep c ins) rest
      | _ =>
          ins :: ebbRewrite (cacheStep c ins) rest

/-- **Whole-Block EBB Stack-Reload Elimination Soundness Theorem**:
    For ANY instruction stream `prog` and ANY machine state `s` satisfying `CacheValid c s`,
    `ebbRewrite c prog` produces the EXACT same full machine state (all GPRs, all XMMs,
    all `RFLAGS`, and all memory) as `prog`! -/
theorem ebbRewrite_sound (prog : List Inst) :
    ∀ (c : EbbCache) (s : MState), CacheValid c s →
      execSeq (ebbRewrite c prog) s = execSeq prog s := by
  induction prog with
  | nil =>
      intro c s _
      rfl
  | cons ins rest ih =>
      intro c s hv
      cases ins with
      | loadMem dst base disp =>
          simp only [ebbRewrite]
          by_cases hcond : (isRbpSlot base disp && !isFramePtr dst) = true
          · simp only [hcond, ↓reduceIte]
            have hsl : isRbpSlot base disp = true := by
              exact (Bool.and_eq_true _ _ |>.mp hcond).1
            by_cases hsame : (c.gs dst == some disp) = true
            · simp only [hsame, ↓reduceIte]
              have hhit : c.gs dst = some disp := beq_iff_eq.mp hsame
              have hnoop : execInst (.loadMem dst base disp) s = s :=
                ebb_redundant_reload_elide_sound c s dst base disp hv hsl hhit
              rw [execSeq_cons, hnoop]
              exact ih c s hv
            · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
              cases hfind : findGprSlot c.gs disp with
              | some r =>
                  have hhit : c.gs r = some disp := findGprSlot_some hfind
                  have hfwd : execInst (.loadMem dst base disp) s = execInst (.movRR dst r) s :=
                    ebb_cross_reg_reload_forward_sound c s dst base r disp hv hsl hhit
                  simp only [execSeq_cons, ← hfwd]
                  exact ih (cacheStep c (.loadMem dst base disp))
                    (execInst (.loadMem dst base disp) s)
                    (cacheStep_preserves_valid c (.loadMem dst base disp) s hv)
              | none =>
                  simp only [execSeq_cons]
                  exact ih (cacheStep c (.loadMem dst base disp))
                    (execInst (.loadMem dst base disp) s)
                    (cacheStep_preserves_valid c (.loadMem dst base disp) s hv)
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, execSeq_cons]
            exact ih (cacheStep c (.loadMem dst base disp))
              (execInst (.loadMem dst base disp) s)
              (cacheStep_preserves_valid c (.loadMem dst base disp) s hv)
      | movsdLoad dst base disp =>
          simp only [ebbRewrite]
          by_cases hsl : isRbpSlot base disp = true
          · simp only [hsl, ↓reduceIte]
            by_cases hsame : (c.xs dst == some disp) = true
            · simp only [hsame, ↓reduceIte]
              have hhit : c.xs dst = some disp := beq_iff_eq.mp hsame
              have hnoop : execInst (.movsdLoad dst base disp) s = s :=
                ebb_redundant_xmm_reload_elide_sound c s dst base disp hv hsl hhit
              rw [execSeq_cons, hnoop]
              exact ih c s hv
            · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
              cases hfind : findXmmSlot c.xs disp with
              | some x =>
                  have hhit : c.xs x = some disp := findXmmSlot_some hfind
                  have hfwd : execInst (.movsdLoad dst base disp) s = execInst (.movsdRR dst x) s :=
                    ebb_cross_xmm_reload_forward_sound c s dst x base disp hv hsl hhit
                  simp only [execSeq_cons, ← hfwd]
                  exact ih (cacheStep c (.movsdLoad dst base disp))
                    (execInst (.movsdLoad dst base disp) s)
                    (cacheStep_preserves_valid c (.movsdLoad dst base disp) s hv)
              | none =>
                  simp only [execSeq_cons]
                  exact ih (cacheStep c (.movsdLoad dst base disp))
                    (execInst (.movsdLoad dst base disp) s)
                    (cacheStep_preserves_valid c (.movsdLoad dst base disp) s hv)
          · simp only [hsl, Bool.false_eq_true, ↓reduceIte, execSeq_cons]
            exact ih (cacheStep c (.movsdLoad dst base disp))
              (execInst (.movsdLoad dst base disp) s)
              (cacheStep_preserves_valid c (.movsdLoad dst base disp) s hv)
      | storeMem base src disp =>
          simp only [ebbRewrite]
          by_cases hcond : (isRbpSlot base disp && !isFramePtr src && (c.gs src == some disp)) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨hsl, _⟩, hhit⟩ := hcond
            have hnoop : execInst (.storeMem base src disp) s = s :=
              ebb_redundant_store_elide_sound c s base src disp hv hsl hhit
            rw [execSeq_cons, hnoop]
            exact ih c s hv
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, execSeq_cons]
            exact ih (cacheStep c (.storeMem base src disp))
              (execInst (.storeMem base src disp) s)
              (cacheStep_preserves_valid c (.storeMem base src disp) s hv)
      | nop | movRR _ _ | movRI _ _ | addRR _ _ | addRI _ _ | subRI _ _ | shlRI _ _
      | leaMem _ _ _ | leaSib _ _ _ _ _ | loadSib _ _ _ _ _ | storeZeroMem _ _
      | addMem _ _ _ | addSib _ _ _ _ _ | cmpRR _ _ | cmpMem _ _ _ | cmpSib _ _ _ _ _
      | movsdRR _ _ | movsdStore _ _ _ | pushR _ | popR _ | labelBarrier | opaqueCall _ =>
          simp only [ebbRewrite, execSeq_cons]
          exact ih (cacheStep c _) (execInst _ s) (cacheStep_preserves_valid c _ s hv)

/-- Top-level `@cryptosafe`-guarded EBB peephole pass (mirrors `is_cryptosafe` skip in `x64_peephole_ext.zed`). -/
def ebbPeepholeGuarded (isCryptosafe : Bool) (prog : List Inst) : List Inst :=
  if isCryptosafe then prog else ebbRewrite emptyCache prog

theorem ebbPeepholeGuarded_sound (isCryptosafe : Bool) (prog : List Inst) (s : MState) :
    execSeq (ebbPeepholeGuarded isCryptosafe prog) s = execSeq prog s := by
  cases isCryptosafe
  · exact ebbRewrite_sound prog emptyCache s (emptyCache_valid s)
  · rfl

theorem ebbPeepholeGuarded_cryptosafe_verbatim (prog : List Inst) :
    ebbPeepholeGuarded true prog = prog := rfl

/-! ============================================================================
    Part 5: Negative Counterexample & Boundary Necessity Theorems
    ============================================================================ -/

/-- Default zeroed flags for counterexamples. -/
def zeroFlags : RFlags := { zf := false, sf := false, cf := false, of := false }

/-- **Negative Counterexample 1 (Live-Temp Violation in SIB Rule B1)**:
    Dropping the dead-temp condition (`dst ≠ tmp ∧ liveGpr tmp = true`) breaks soundness:
    `lea_sib r10, [rdi + rsi*8 + 0]; load_mem rax, [r10 + 8]` updates `r10`, whereas
    `load_sib rax, [rdi + rsi*8 + 8]` leaves `r10` untouched! -/
theorem neg_ruleB1_live_temp_unsound :
    ∃ s : MState,
      (execSeq [.leaSib REG_R10 REG_RDI REG_RSI SCALE_8 0, .loadMem REG_RAX REG_R10 8] s).gpr REG_R10 ≠
      (execSeq [.loadSib REG_RAX REG_RDI REG_RSI SCALE_8 8] s).gpr REG_R10 := by
  refine ⟨{ gpr := fun r => if r = REG_RDI then 100#64 else if r = REG_RSI then 2#64 else 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun _ => 42#64 }, ?_⟩
  decide

/-- **Negative Counterexample 2 (Live-Flags Violation in SIB Rule B1+)**:
    Dropping `flags_dead` when folding `add_rr rdi, rsi; load_mem rax, [rdi + 0]` into
    `load_sib rax, [rdi + rsi*1 + 0]` breaks `RFLAGS.zf` when `rdi + rsi = 0`! -/
theorem neg_ruleB1p_live_flags_unsound :
    ∃ s : MState,
      (execSeq [.addRR REG_RDI REG_RSI, .loadMem REG_RAX REG_RDI 0] s).flags.zf ≠
      (execSeq [.loadSib REG_RAX REG_RDI REG_RSI SCALE_1 0] s).flags.zf := by
  refine ⟨{ gpr := fun _ => 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun _ => 99#64 }, ?_⟩
  decide

/-- **Negative Counterexample 3 (Live-Flags Violation in SIB Rule B2)**:
    Dropping `flags_dead` when folding `mov r10, rsi; shl r10, 3; lea_sib r11, [rdi + r10*1]; load_mem rax, [r11]`
    into `load_sib rax, [rdi + rsi*8]` breaks `RFLAGS.zf` when `rsi = 0`! -/
theorem neg_ruleB2_live_flags_unsound :
    ∃ s : MState,
      (execSeq [.movRR REG_R10 REG_RSI, .shlRI REG_R10 3,
                .leaSib REG_R11 REG_RDI REG_R10 SCALE_1 0, .loadMem REG_RAX REG_R11 0] s).flags.zf ≠
      (execSeq [.loadSib REG_RAX REG_RDI REG_RSI SCALE_8 0] s).flags.zf := by
  refine ⟨{ gpr := fun _ => 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun _ => 7#64 }, ?_⟩
  decide

/-- **Negative Counterexample 4 (`base = tmp` Violation in SIB Rule B2)**:
    If `base = tmp`, `mov rdi, rsi` clobbers `base` before `lea_sib`, so folding into
    `load_sib rax, [rdi + rsi*8]` reads the wrong address! -/
theorem neg_ruleB2_base_eq_tmp_unsound :
    ∃ s : MState,
      (execSeq [.movRR REG_RDI REG_RSI, .shlRI REG_RDI 3,
                .leaSib REG_R11 REG_RDI REG_RDI SCALE_1 0, .loadMem REG_RAX REG_R11 0] s).gpr REG_RAX ≠
      (execSeq [.loadSib REG_RAX REG_RDI REG_RSI SCALE_8 0] s).gpr REG_RAX := by
  refine ⟨{ gpr := fun r => if r = REG_RDI then 100#64 else if r = REG_RSI then 1#64 else 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun a => if a = 16#64 then 111#64 else 222#64 }, ?_⟩
  decide

/-- **Negative Counterexample 5 (`src = tmp` Violation in `lea_mem` + `store_mem` Folding)**:
    When `src = tmp`, `lea_mem r10, [rdi + 8]; store_mem [r10 + 0], r10` stores the newly
    computed address `rdi + 8`, whereas `store_mem [rdi + 8], r10` stores the old `r10`! -/
theorem neg_leaMem_storeMem_src_eq_tmp_unsound :
    ∃ s : MState,
      (execSeq [.leaMem REG_R10 REG_RDI 8, .storeMem REG_R10 REG_R10 0] s).mem 108#64 ≠
      (execSeq [.storeMem REG_RDI REG_R10 8] s).mem 108#64 := by
  refine ⟨{ gpr := fun r => if r = REG_RDI then 100#64 else 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun _ => 0#64 }, ?_⟩
  decide

/-- **Negative Counterexample 6 (`fitsI32` Signed 32-Bit Displacement Overflow Boundary)**:
    `d1 = 2147483647` and `d2 = 1` each fit in signed `i32`, yet `d1 + d2 = 2147483648` overflows
    signed `i32` (`fitsI32 (d1 + d2) = false`), and wrapping `d1 + d2` to signed 32-bit (`-2147483648`)
    yields a completely different 64-bit sign-extended displacement! -/
theorem neg_fitsI32_overflow_boundary :
    fitsI32 2147483647 = true ∧
    fitsI32 1 = true ∧
    fitsI32 (2147483647 + 1) = false ∧
    disp64 (-2147483648) ≠ disp64 2147483647 + disp64 1 := by
  decide

/-- **Negative Counterexample 7 (`dst = tmp` Violation in Dead-Temp `load_mem` + `add_rr` Folding)**:
    When `dst = tmp`, `load_mem rax, [rdi + 0]; add_rr rax, rax` computes `2 * mem[rdi]`,
    whereas `add_mem rax, [rdi + 0]` computes `old_rax + mem[rdi]`! -/
theorem neg_deadTemp_addMem_dst_eq_tmp_unsound :
    ∃ s : MState,
      (execSeq [.loadMem REG_RAX REG_RDI 0, .addRR REG_RAX REG_RAX] s).gpr REG_RAX ≠
      (execSeq [.addMem REG_RAX REG_RDI 0] s).gpr REG_RAX := by
  refine ⟨{ gpr := fun r => if r = REG_RAX then 1#64 else 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun _ => 10#64 }, ?_⟩
  decide

/-- **Negative Counterexample 8 (Missing Label-Barrier Reset in EBB Stack-Reload Elimination)**:
    Reusing a cached `[rbp - 8]` binding from predecessor A (`mem[rbp - 8] = 10`, `rax = 10`)
    across a CFG merge where predecessor B has `mem[rbp - 8] = 20, rax = 10` yields a stale value! -/
theorem neg_ebb_missing_label_barrier_unsound :
    ∃ sA sB : MState,
      let cA := cacheStep emptyCache (.loadMem REG_RAX REG_RBP (-8))
      CacheValid cA (execInst (.loadMem REG_RAX REG_RBP (-8)) sA) ∧
      (execSeq (ebbRewrite cA [.loadMem REG_RCX REG_RBP (-8)]) sB).gpr REG_RCX ≠
      (execSeq [.loadMem REG_RCX REG_RBP (-8)] sB).gpr REG_RCX := by
  let sA : MState :=
    { gpr := fun r => if r = REG_RBP then 1000#64 else 0#64
      xmm := fun _ => 0#64
      flags := zeroFlags
      mem := fun _ => 10#64 }
  let sB : MState :=
    { gpr := fun r => if r = REG_RBP then 1000#64 else if r = REG_RAX then 10#64 else 0#64
      xmm := fun _ => 0#64
      flags := zeroFlags
      mem := fun _ => 20#64 }
  refine ⟨sA, sB, ?_, ?_⟩
  · exact cacheStep_preserves_valid emptyCache (.loadMem REG_RAX REG_RBP (-8)) sA (emptyCache_valid sA)
  · decide

/-- **Negative Counterexample 9 (Missing Non-`rbp` Store Alias Invalidation in EBB Cache)**:
    When `rdi = rbp - 8`, `store_mem [rdi + 0], rcx` mutates `[rbp - 8]`. Failing to reset
    `EbbCache` on non-`rbp` stores causes a subsequent `load_mem rdx, [rbp - 8]` to read stale `rax`! -/
theorem neg_ebb_non_rbp_alias_store_unsound :
    ∃ s : MState,
      let s1 := execSeq [.loadMem REG_RAX REG_RBP (-8), .storeMem REG_RDI REG_RCX 0] s
      (execInst (.movRR REG_RDX REG_RAX) s1).gpr REG_RDX ≠
      (execInst (.loadMem REG_RDX REG_RBP (-8)) s1).gpr REG_RDX := by
  refine ⟨{ gpr := fun r =>
              if r = REG_RBP then 1000#64
              else if r = REG_RDI then 992#64
              else if r = REG_RCX then 777#64
              else 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun _ => 111#64 }, ?_⟩
  decide

/-- **Negative Counterexample 10 (Missing `rbp` Modification Invalidation in EBB Cache)**:
    If `rbp` is modified (`add_ri rbp, 16`), `[rbp - 8]` points to a new stack address;
    reusing the pre-shift cached register returns the wrong stack slot! -/
theorem neg_ebb_rbp_modify_invalidation_necessary :
    ∃ s : MState,
      let s1 := execSeq [.loadMem REG_RAX REG_RBP (-8), .addRI REG_RBP 16] s
      (execInst (.movRR REG_RDX REG_RAX) s1).gpr REG_RDX ≠
      (execInst (.loadMem REG_RDX REG_RBP (-8)) s1).gpr REG_RDX := by
  refine ⟨{ gpr := fun r => if r = REG_RBP then 1000#64 else 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun a => if a = 992#64 then 11#64 else 22#64 }, ?_⟩
  decide

/-- **Negative Counterexample 11 (Intervening Load Blocks Dead Prior-Store Elimination)**:
    Deleting the first store in `[store_mem [rbp - 8], rcx; load_mem rax, [rbp - 8]; store_mem [rbp - 8], rdx]`
    breaks `rax`! -/
theorem neg_dead_store_with_intervening_load_unsound :
    ∃ s : MState,
      (execSeq [.storeMem REG_RBP REG_RCX (-8), .loadMem REG_RAX REG_RBP (-8),
                .storeMem REG_RBP REG_RDX (-8)] s).gpr REG_RAX ≠
      (execSeq [.loadMem REG_RAX REG_RBP (-8), .storeMem REG_RBP REG_RDX (-8)] s).gpr REG_RAX := by
  refine ⟨{ gpr := fun r =>
              if r = REG_RBP then 1000#64
              else if r = REG_RCX then 55#64
              else if r = REG_RDX then 66#64
              else 0#64
            xmm := fun _ => 0#64
            flags := zeroFlags
            mem := fun _ => 0#64 }, ?_⟩
  decide

/-- **Negative Counterexample 12 (`@cryptosafe` Guard Necessity)**:
    Bypassing `isCryptosafe = true` alters the emitted instruction count (and thus constant-time
    microarchitectural footprint), whereas `ebbPeepholeGuarded true` preserves the stream verbatim. -/
theorem neg_cryptosafe_bypass_alters_stream :
    let prog : List Inst := [.loadMem REG_RAX REG_RBP (-8), .loadMem REG_RAX REG_RBP (-8)]
    (ebbPeepholeGuarded false prog).length ≠ prog.length ∧
    ebbPeepholeGuarded true prog = prog :=
  ⟨by decide, rfl⟩

/-! ============================================================================
    Part 6: Unified Pipeline Composition & Kernel-Checked Executable Witnesses
    ============================================================================ -/

/-- **Unified Peephole Pipeline Composition Theorem**:
    Composing a live-state-preserving SIB / dead-temp rewrite (`p1 -> p2`) with the
    `@cryptosafe`-guarded EBB stack-reload elimination pass (`ebbPeepholeGuarded`) preserves
    `EqOn liveGpr liveFlags` end-to-end. -/
theorem unified_sib_deadtemp_ebb_pipeline_sound
    (p1 p2 : List Inst) (liveGpr : Reg → Bool) (liveFlags : Bool) (isCryptosafe : Bool)
    (hStage1 : ∀ s, EqOn liveGpr liveFlags (execSeq p1 s) (execSeq p2 s))
    (s : MState) :
    EqOn liveGpr liveFlags
      (execSeq p1 s)
      (execSeq (ebbPeepholeGuarded isCryptosafe p2) s) := by
  have h1 := hStage1 s
  have h2 : execSeq (ebbPeepholeGuarded isCryptosafe p2) s = execSeq p2 s :=
    ebbPeepholeGuarded_sound isCryptosafe p2 s
  rw [h2]
  exact h1

/-- Witness 1: 4-instruction loop-body `[base + idx*8 + disp]` SIB folding matches exact
    64-bit array indexing (`base = 4096, idx = 5, disp = 16 -> addr = 4096 + 5*8 + 16 = 4152`). -/
theorem witness_sib_scale8_4inst_ok :
    let st0 : MState :=
      { gpr := fun r => if r = REG_RDI then 4096#64 else if r = REG_RSI then 5#64 else 0#64
        xmm := fun _ => 0#64
        flags := zeroFlags
        mem := fun a => if a = 4152#64 then 0xCAFEBABE#64 else 0#64 }
    let orig : List Inst :=
      [.movRR REG_R10 REG_RSI, .shlRI REG_R10 3,
       .leaSib REG_R11 REG_RDI REG_R10 SCALE_1 0, .loadMem REG_RAX REG_R11 16]
    let opt : List Inst :=
      [.loadSib REG_RAX REG_RDI REG_RSI SCALE_8 16]
    (execSeq orig st0).gpr REG_RAX = 0xCAFEBABE#64 ∧
    (execSeq opt st0).gpr REG_RAX = 0xCAFEBABE#64 := by
  decide

/-- Witness 2: Dead-temp SIB memory-operand folding (`load_sib` + `add_rr` -> `add_sib`)
    preserves both the accumulated sum and exact `RFLAGS`. -/
theorem witness_deadTemp_addSib_ok :
    let st0 : MState :=
      { gpr := fun r =>
          if r = REG_RAX then 100#64
          else if r = REG_RDI then 4096#64
          else if r = REG_RSI then 3#64
          else 0#64
        xmm := fun _ => 0#64
        flags := zeroFlags
        mem := fun a => if a = 4120#64 then 23#64 else 0#64 }
    let orig : List Inst := [.loadSib REG_R10 REG_RDI REG_RSI SCALE_8 0, .addRR REG_RAX REG_R10]
    let opt  : List Inst := [.addSib REG_RAX REG_RDI REG_RSI SCALE_8 0]
    (execSeq orig st0).gpr REG_RAX = 123#64 ∧
    (execSeq opt st0).gpr REG_RAX = 123#64 ∧
    (execSeq orig st0).flags = (execSeq opt st0).flags := by
  decide

/-- Witness 3: EBB `[rbp - 8]` stack-reload elimination performs redundant reload elision,
    cross-register forwarding, redundant store elision, and conservative alias invalidation. -/
theorem witness_ebb_reload_elim_and_invalidation_ok :
    let st0 : MState :=
      { gpr := fun r =>
          if r = REG_RBP then 2000#64
          else if r = REG_RDI then 1992#64
          else if r = REG_R8 then 999#64
          else 0#64
        xmm := fun _ => 0#64
        flags := zeroFlags
        mem := fun a => if a = 1992#64 then 42#64 else 0#64 }
    let prog : List Inst :=
      [ .loadMem REG_RAX REG_RBP (-8),
        .loadMem REG_RAX REG_RBP (-8),
        .loadMem REG_RCX REG_RBP (-8),
        .storeMem REG_RBP REG_RCX (-8),
        .storeMem REG_RDI REG_R8 0,
        .loadMem REG_RDX REG_RBP (-8) ]
    let opt := ebbPeepholeGuarded false prog
    opt.length = 4 ∧
    (execSeq prog st0).gpr REG_RAX = 42#64 ∧
    (execSeq opt st0).gpr REG_RAX = 42#64 ∧
    (execSeq prog st0).gpr REG_RCX = 42#64 ∧
    (execSeq opt st0).gpr REG_RCX = 42#64 ∧
    (execSeq prog st0).gpr REG_RDX = 999#64 ∧
    (execSeq opt st0).gpr REG_RDX = 999#64 := by
  decide

end ZedVerify.X64LoopSibPeepholeSound
