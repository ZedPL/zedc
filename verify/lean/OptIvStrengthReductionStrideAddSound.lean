/-
  Wave w75 — Formal Zero-Trust Lean 4.36.0 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptIvStrengthReductionStrideAddSound.lean

  Induction-Variable Strength Reduction (`base + i * stride` -> `ptr' = ptr + stride`):
  Formalizes loop-carried pointer/address strength reduction for monotonic unit-step
  induction variables (`i' = i + 1`) over flat array buffers, proving:
    1. Exact recurrence equivalence in `Nat`: for all `base`, `stride`, `i : Nat`,
       iterative addition `iterPtr base stride i` equals `base + i * stride`, with
       monotonicity, strict monotonicity for positive strides, and general initial
       index offset `i0`.
    2. Exact 64-bit machine word (`BitVec 64`) equivalence and overflow-freedom:
       inside proven 64-bit bounds `base + i * stride < 2^64`, `iterPtrW64` matches
       `base + i * stride` without wraparound at every prefix step `k ≤ i` (and
       fits in signed `I64` when `base + i * stride ≤ 2^63 - 1`).
    3. Proven flat-array bounds and alignment preservation: for any valid array
       region `(base, len, stride, capBytes)` with `len * stride ≤ capBytes` and
       `base + capBytes < 2^64`, every iteration `i < len` stays strictly in-bounds,
       stride-aligned, and overflow-free (including the post-increment latch update
       `ptr' = ptr + stride`).
    4. Concrete Low-ZIR loop IR, dual operational semantics (checked mul-add vs.
       strength-reduced stride-add), fail-closed decidable gate `srGate` (checking
       `@cryptosafe`, secret-taint, unit step, array bounds, overflow safety, and
       loop-invariance of base/stride/length), full N-iteration lockstep bisimulation,
       trap-freedom, and exact multiply-elimination accounting.
    5. Concrete nontrivial executable/decidable witnesses (`decide`) and 7 constructive
       negative-control counterexamples proving that dropping any precondition breaks
       soundness or is rejected fail-closed by `srGate`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptIvStrengthReductionStrideAddSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptIvStrengthReductionStrideAddSound.lean
-/

namespace ZedVerify.OptIvStrengthReductionStrideAddSound

/-! ============================================================================
    Section 1: Exact `Nat` Recurrence & 64-Bit (`BitVec 64`) Overflow-Free Algebra
    ============================================================================ -/

/-- 64-bit machine word matching Low-ZIR `TY_I64` / linear byte address width. -/
abbrev W64 := BitVec 64

/-- Unsigned 64-bit modulus `2^64`. -/
def U64_LIMIT : Nat := 2 ^ 64

/-- Signed 64-bit non-negative ceiling `2^63 - 1`. -/
def I64_MAX : Nat := 2 ^ 63 - 1

/-- Loop-carried iterative addition starting at `base` and adding `stride` each step. -/
def iterPtr (base stride : Nat) : Nat → Nat
  | 0 => base
  | i + 1 => iterPtr base stride i + stride

/-- Exact closed-form recurrence: iterative addition equals `base + i * stride` for all `Nat`. -/
theorem iterPtr_eq_base_add_mul (base stride : Nat) :
    ∀ i : Nat, iterPtr base stride i = base + i * stride
  | 0 => by simp [iterPtr]
  | i + 1 => by
      simp only [iterPtr, iterPtr_eq_base_add_mul base stride i, Nat.add_mul, Nat.one_mul,
        Nat.add_assoc]

/-- Step relation for `iterPtr`. -/
theorem iterPtr_succ (base stride i : Nat) :
    iterPtr base stride (i + 1) = iterPtr base stride i + stride := rfl

/-- Monotonicity of `iterPtr` in the iteration index `i`. -/
theorem iterPtr_mono (base stride : Nat) {i j : Nat} (h : i ≤ j) :
    iterPtr base stride i ≤ iterPtr base stride j := by
  rw [iterPtr_eq_base_add_mul, iterPtr_eq_base_add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right stride h) base

/-- Strict monotonicity of `iterPtr` when `stride > 0`. -/
theorem iterPtr_strict_mono (base stride : Nat) (hstride : 0 < stride) {i j : Nat} (h : i < j) :
    iterPtr base stride i < iterPtr base stride j := by
  rw [iterPtr_eq_base_add_mul, iterPtr_eq_base_add_mul]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hstride) base

/-- Generalization to a non-zero initial index `i0`: starting `ptr` at `base + i0 * stride`
    and adding `stride` `k` times equals `base + (i0 + k) * stride`. -/
theorem iterPtr_from_init (base stride i0 k : Nat) :
    iterPtr (base + i0 * stride) stride k = base + (i0 + k) * stride := by
  rw [iterPtr_eq_base_add_mul, Nat.add_mul, Nat.add_assoc]

/-- Loop-carried 64-bit machine-word pointer recurrence `ptr' = ptr + stride`. -/
def iterPtrW64 (base stride : W64) : Nat → W64
  | 0 => base
  | i + 1 => iterPtrW64 base stride i + stride

/-- Exact modular identity in `BitVec 64` for all `i : Nat`. -/
theorem iterPtrW64_eq_base_add_mul (base stride : W64) :
    ∀ i : Nat, iterPtrW64 base stride i = base + BitVec.ofNat 64 i * stride
  | 0 => by simp [iterPtrW64]
  | i + 1 => by
      simp only [iterPtrW64, iterPtrW64_eq_base_add_mul base stride i]
      have hcast : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [hcast, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]

/-- `iterPtrW64` on `BitVec.ofNat 64` inputs equals `BitVec.ofNat 64 (iterPtr ...)`. -/
theorem iterPtrW64_ofNat (base stride : Nat) :
    ∀ i : Nat,
      iterPtrW64 (BitVec.ofNat 64 base) (BitVec.ofNat 64 stride) i =
        BitVec.ofNat 64 (iterPtr base stride i)
  | 0 => rfl
  | i + 1 => by
      simp only [iterPtrW64, iterPtr, iterPtrW64_ofNat base stride i]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- Exact 64-bit unsigned no-overflow theorem: when `base + i * stride < 2^64`,
    `iterPtrW64` matches `base + i * stride` with zero wraparound. -/
theorem iterPtrW64_toNat_no_overflow (base stride i : Nat)
    (hbound : base + i * stride < U64_LIMIT) :
    (iterPtrW64 (BitVec.ofNat 64 base) (BitVec.ofNat 64 stride) i).toNat =
      base + i * stride := by
  rw [iterPtrW64_ofNat, iterPtr_eq_base_add_mul, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hbound

/-- Every prefix iteration `k ≤ i` is also overflow-free and exact in `BitVec 64`. -/
theorem iterPtrW64_prefix_no_overflow (base stride i k : Nat)
    (hk : k ≤ i) (hbound : base + i * stride < U64_LIMIT) :
    (iterPtrW64 (BitVec.ofNat 64 base) (BitVec.ofNat 64 stride) k).toNat =
      base + k * stride := by
  have hle : base + k * stride ≤ base + i * stride :=
    Nat.add_le_add_left (Nat.mul_le_mul_right stride hk) base
  exact iterPtrW64_toNat_no_overflow base stride k (Nat.lt_of_le_of_lt hle hbound)

/-- Non-zero initial index `i0` in `BitVec 64`: exact and overflow-free whenever
    `base + (i0 + k) * stride < 2^64`. -/
theorem iterPtrW64_from_init_toNat_no_overflow (base stride i0 k : Nat)
    (hbound : base + (i0 + k) * stride < U64_LIMIT) :
    (iterPtrW64 (BitVec.ofNat 64 (base + i0 * stride)) (BitVec.ofNat 64 stride) k).toNat =
      base + (i0 + k) * stride := by
  rw [iterPtrW64_ofNat, iterPtr_from_init, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hbound

/-- Signed 64-bit (`I64`) no-overflow exactness: when `base + i * stride ≤ 2^63 - 1`,
    both unsigned `.toNat` and signed `.toInt` match `base + k * stride` for all `k ≤ i`. -/
theorem iterPtrW64_toInt_no_overflow (base stride i k : Nat)
    (hk : k ≤ i) (hbound : base + i * stride ≤ I64_MAX) :
    (iterPtrW64 (BitVec.ofNat 64 base) (BitVec.ofNat 64 stride) k).toInt =
      ((base + k * stride : Nat) : Int) := by
  have hle : base + k * stride ≤ I64_MAX :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right stride hk) base) hbound
  have hltU : base + k * stride < U64_LIMIT := by
    unfold I64_MAX U64_LIMIT at *; omega
  have htoNat :
      (iterPtrW64 (BitVec.ofNat 64 base) (BitVec.ofNat 64 stride) k).toNat =
        base + k * stride :=
    iterPtrW64_toNat_no_overflow base stride k hltU
  rw [BitVec.toInt_eq_toNat_cond, htoNat]
  have hhalf : 2 * (base + k * stride) < 2 ^ 64 := by
    unfold I64_MAX at hle; omega
  simp [hhalf]

/-! ============================================================================
    Section 2: Proven Flat-Array Bounds, Stride Alignment & Latch Overflow Safety
    ============================================================================ -/

/-- Flat contiguous array memory region with base byte address, element count,
    element byte stride, and total byte capacity. -/
structure ArrayRegion where
  base : Nat
  len : Nat
  stride : Nat
  capBytes : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a flat array region in the 64-bit linear address space. -/
def ValidArrayRegion (r : ArrayRegion) : Prop :=
  0 < r.stride ∧ r.len * r.stride ≤ r.capBytes ∧ r.base + r.capBytes < U64_LIMIT

/-- Predicate asserting an element slice `[addr, addr + r.stride)` lies inside `r`. -/
def InArrayBounds (r : ArrayRegion) (addr : Nat) : Prop :=
  r.base ≤ addr ∧ addr + r.stride ≤ r.base + r.capBytes

/-- Executable boolean bounds check for a byte address within `r`. -/
def inArrayBoundsBool (r : ArrayRegion) (addr : Nat) : Bool :=
  decide (r.base ≤ addr) && decide (addr + r.stride ≤ r.base + r.capBytes)

theorem inArrayBoundsBool_iff (r : ArrayRegion) (addr : Nat) :
    inArrayBoundsBool r addr = true ↔ InArrayBounds r addr := by
  simp [inArrayBoundsBool, InArrayBounds]

/-- Predicate asserting `addr` is aligned to `r.stride` from `r.base`. -/
def AlignedToStride (r : ArrayRegion) (addr : Nat) : Prop :=
  ∃ k : Nat, addr = r.base + k * r.stride

/-- Inside proven array bounds (`i < r.len`), `iterPtr` matches `base + i * stride`,
    is in-bounds, stride-aligned, and both `ptr` and the post-increment latch pointer
    `ptr + stride` are strictly below `2^64` (zero unsigned overflow). -/
theorem iterPtr_in_bounds_and_no_overflow (r : ArrayRegion) (hval : ValidArrayRegion r)
    {i : Nat} (hi : i < r.len) :
    iterPtr r.base r.stride i = r.base + i * r.stride ∧
    InArrayBounds r (iterPtr r.base r.stride i) ∧
    AlignedToStride r (iterPtr r.base r.stride i) ∧
    iterPtr r.base r.stride i + r.stride < U64_LIMIT ∧
    (iterPtrW64 (BitVec.ofNat 64 r.base) (BitVec.ofNat 64 r.stride) i).toNat =
      r.base + i * r.stride ∧
    (iterPtrW64 (BitVec.ofNat 64 r.base) (BitVec.ofNat 64 r.stride) i +
      BitVec.ofNat 64 r.stride).toNat = r.base + (i + 1) * r.stride := by
  rcases hval with ⟨_, hcap, hu64⟩
  have hi1 : i + 1 ≤ r.len := hi
  have hmul : (i + 1) * r.stride ≤ r.len * r.stride := Nat.mul_le_mul_right r.stride hi1
  have hmulCap : (i + 1) * r.stride ≤ r.capBytes := Nat.le_trans hmul hcap
  have hstepCap : r.base + i * r.stride + r.stride ≤ r.base + r.capBytes := by
    have h1 : i * r.stride + r.stride = (i + 1) * r.stride := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hstepU64 : r.base + (i + 1) * r.stride < U64_LIMIT := by
    have h1 : r.base + (i + 1) * r.stride ≤ r.base + r.capBytes := Nat.add_le_add_left hmulCap r.base
    exact Nat.lt_of_le_of_lt h1 hu64
  have hcurU64 : r.base + i * r.stride < U64_LIMIT := by
    have h1 : i * r.stride ≤ (i + 1) * r.stride := Nat.mul_le_mul_right r.stride (Nat.le_succ i)
    have h2 : r.base + i * r.stride ≤ r.base + (i + 1) * r.stride := Nat.add_le_add_left h1 r.base
    exact Nat.lt_of_le_of_lt h2 hstepU64
  have heq : iterPtr r.base r.stride i = r.base + i * r.stride :=
    iterPtr_eq_base_add_mul r.base r.stride i
  have hwCur : (iterPtrW64 (BitVec.ofNat 64 r.base) (BitVec.ofNat 64 r.stride) i).toNat =
      r.base + i * r.stride :=
    iterPtrW64_toNat_no_overflow r.base r.stride i hcurU64
  have hwNext : (iterPtrW64 (BitVec.ofNat 64 r.base) (BitVec.ofNat 64 r.stride) i +
      BitVec.ofNat 64 r.stride).toNat = r.base + (i + 1) * r.stride := by
    change (iterPtrW64 (BitVec.ofNat 64 r.base) (BitVec.ofNat 64 r.stride) (i + 1)).toNat =
      r.base + (i + 1) * r.stride
    exact iterPtrW64_toNat_no_overflow r.base r.stride (i + 1) hstepU64
  refine ⟨heq, ?_, ?_, ?_, hwCur, hwNext⟩
  · rw [heq]
    exact ⟨Nat.le_add_right r.base (i * r.stride), hstepCap⟩
  · exact ⟨i, heq⟩
  · rw [heq]
    exact Nat.lt_of_le_of_lt hstepCap hu64

/-! ============================================================================
    Section 3: Low-ZIR Loop IR, Fail-Closed SR Gate & Rewrite Pass
    ============================================================================ -/

abbrev Reg := Nat
abbrev ByteAddr := Nat
abbrev RegFile := Reg → Int
abbrev FlatMem := ByteAddr → Int

def setReg (regs : RegFile) (r : Reg) (v : Int) : RegFile :=
  fun x => if x == r then v else regs x

def writeMem (mem : FlatMem) (addr : ByteAddr) (v : Int) : FlatMem :=
  fun a => if a == addr then v else mem a

/-- Original Low-ZIR loop body instructions before IV strength reduction. -/
inductive LoopOp where
  | loadIndexed (dst : Reg)
  | storeIndexed (src : Reg)
  | aluAdd (dst lhs rhs : Reg)
  | aluSub (dst lhs rhs : Reg)
  | aluConst (dst : Reg) (c : Int)
  | mutateBase (newBase : Nat)
  | mutateStride (newStride : Nat)
  | resizeArray (newLen : Nat)
  deriving DecidableEq, Repr

/-- Strength-reduced Low-ZIR loop body instructions using loop-carried `ptr : W64`. -/
inductive SrLoopOp where
  | loadPtr (dst : Reg)
  | storePtr (src : Reg)
  | aluAdd (dst lhs rhs : Reg)
  | aluSub (dst lhs rhs : Reg)
  | aluConst (dst : Reg) (c : Int)
  | nop
  deriving DecidableEq, Repr

/-- Counted loop descriptor modeling a single-entry Low-ZIR natural loop. -/
structure CountedLoop where
  iInit : Nat
  nLimit : Nat
  iStep : Nat
  region : ArrayRegion
  body : List LoopOp
  cryptosafe : Bool
  secretIdx : Bool
  deriving DecidableEq, Repr

/-- True iff a single loop body op preserves `base`, `stride`, and array `len`. -/
def isInvariantPureOp : LoopOp → Bool
  | .loadIndexed _ => true
  | .storeIndexed _ => true
  | .aluAdd _ _ _ => true
  | .aluSub _ _ _ => true
  | .aluConst _ _ => true
  | .mutateBase _ => false
  | .mutateStride _ => false
  | .resizeArray _ => false

/-- Number of indexed memory operations in a loop body (each performs `base + i * stride`). -/
def countIndexedOps : List LoopOp → Nat
  | [] => 0
  | .loadIndexed _ :: rest => 1 + countIndexedOps rest
  | .storeIndexed _ :: rest => 1 + countIndexedOps rest
  | _ :: rest => countIndexedOps rest

/-- Fail-closed static eligibility gate for IV strength reduction.
    Rejects `@cryptosafe` functions, secret-tainted IVs, non-unit steps, out-of-bounds
    trip counts, zero strides, potential 64-bit address wraparound, and any loop-variant
    mutation of `base`, `stride`, or array `len`. -/
def srGate (lp : CountedLoop) : Bool :=
  !lp.cryptosafe &&
  !lp.secretIdx &&
  (lp.iStep == 1) &&
  decide (lp.iInit ≤ lp.nLimit) &&
  decide (lp.nLimit ≤ lp.region.len) &&
  decide (0 < lp.region.stride) &&
  decide (lp.region.len * lp.region.stride ≤ lp.region.capBytes) &&
  decide (lp.region.base + lp.region.capBytes < U64_LIMIT) &&
  lp.body.all isInvariantPureOp

/-- Extracted semantic preconditions guaranteed whenever `srGate lp = true`. -/
structure SrGateFacts (lp : CountedLoop) : Prop where
  notCryptosafe : lp.cryptosafe = false
  notSecretIdx : lp.secretIdx = false
  unitStep : lp.iStep = 1
  initLeLimit : lp.iInit ≤ lp.nLimit
  limitLeLen : lp.nLimit ≤ lp.region.len
  validRegion : ValidArrayRegion lp.region
  bodyInvariant : ∀ op ∈ lp.body, isInvariantPureOp op = true

theorem srGate_sound (lp : CountedLoop) (h : srGate lp = true) : SrGateFacts lp := by
  unfold srGate at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hcs, hsec⟩, hstep⟩, hinit⟩, hlim⟩, hstr⟩, hcap⟩, hu64⟩, hbody⟩
  exact ⟨hcs, hsec, hstep, hinit, hlim, ⟨hstr, hcap, hu64⟩, hbody⟩

/-- Strength-reduction lowering of a single loop-invariant pure instruction. -/
def lowerLoopOp : LoopOp → SrLoopOp
  | .loadIndexed dst => .loadPtr dst
  | .storeIndexed src => .storePtr src
  | .aluAdd dst lhs rhs => .aluAdd dst lhs rhs
  | .aluSub dst lhs rhs => .aluSub dst lhs rhs
  | .aluConst dst c => .aluConst dst c
  | .mutateBase _ => .nop
  | .mutateStride _ => .nop
  | .resizeArray _ => .nop

/-- Lower an entire loop body from mul-add indexing to pointer-based addressing. -/
def lowerBody (body : List LoopOp) : List SrLoopOp :=
  body.map lowerLoopOp

/-! ============================================================================
    Section 4: Dual Operational Semantics & N-Iteration Lockstep Bisimulation
    ============================================================================ -/

/-- Execution state tracking registers, flat memory, dynamic array metadata
    (for original loops that might mutate base/stride/len), and cost counters. -/
structure ExecState where
  regs : RegFile
  mem : FlatMem
  region : ArrayRegion
  muls : Nat
  adds : Nat
  oobTraps : Nat

/-- Execution outcome: normal termination with final state, or `#outOfBounds` trap. -/
inductive ExecOutcome where
  | ok (st : ExecState)
  | trap

/-- Observable state equivalence compares registers and memory (ignoring perf counters). -/
def StateEquiv (s1 s2 : ExecState) : Prop :=
  s1.regs = s2.regs ∧ s1.mem = s2.mem

theorem StateEquiv.refl (s : ExecState) : StateEquiv s s := ⟨rfl, rfl⟩

/-- Execute one original Low-ZIR loop-body instruction at induction value `i`. -/
def execOrigOp (i : Nat) (op : LoopOp) (st : ExecState) : ExecOutcome :=
  match op with
  | .loadIndexed dst =>
      let addr := st.region.base + i * st.region.stride
      let st1 := { st with muls := st.muls + 1, adds := st.adds + 1 }
      if inArrayBoundsBool st.region addr && decide (i < st.region.len) then
        .ok { st1 with regs := setReg st1.regs dst (st1.mem addr) }
      else
        .trap
  | .storeIndexed src =>
      let addr := st.region.base + i * st.region.stride
      let st1 := { st with muls := st.muls + 1, adds := st.adds + 1 }
      if inArrayBoundsBool st.region addr && decide (i < st.region.len) then
        .ok { st1 with mem := writeMem st1.mem addr (st1.regs src) }
      else
        .trap
  | .aluAdd dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (st.regs lhs + st.regs rhs) }
  | .aluSub dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (st.regs lhs - st.regs rhs) }
  | .aluConst dst c =>
      .ok { st with regs := setReg st.regs dst c }
  | .mutateBase newBase =>
      .ok { st with region := { st.region with base := newBase } }
  | .mutateStride newStride =>
      .ok { st with region := { st.region with stride := newStride } }
  | .resizeArray newLen =>
      .ok { st with region := { st.region with len := newLen } }

/-- Execute a list of original loop-body instructions at induction value `i`. -/
def execOrigBody (i : Nat) : List LoopOp → ExecState → ExecOutcome
  | [], st => .ok st
  | op :: rest, st =>
      match execOrigOp i op st with
      | .ok st' => execOrigBody i rest st'
      | .trap => .trap

/-- Execute one strength-reduced loop-body instruction using loop-carried `ptr : W64`
    (zero per-operation multiplies, zero per-operation address adds). -/
def execSrOp (ptr : W64) (op : SrLoopOp) (st : ExecState) : ExecState :=
  match op with
  | .loadPtr dst =>
      { st with regs := setReg st.regs dst (st.mem ptr.toNat) }
  | .storePtr src =>
      { st with mem := writeMem st.mem ptr.toNat (st.regs src) }
  | .aluAdd dst lhs rhs =>
      { st with regs := setReg st.regs dst (st.regs lhs + st.regs rhs) }
  | .aluSub dst lhs rhs =>
      { st with regs := setReg st.regs dst (st.regs lhs - st.regs rhs) }
  | .aluConst dst c =>
      { st with regs := setReg st.regs dst c }
  | .nop => st

/-- Execute a list of strength-reduced loop-body instructions at pointer `ptr`. -/
def execSrBody (ptr : W64) : List SrLoopOp → ExecState → ExecState
  | [], st => st
  | op :: rest, st => execSrBody ptr rest (execSrOp ptr op st)

/-- Fuel-bounded original loop execution: runs iterations while `i < nLimit`, advancing
    `i' = i + iStep`. -/
def execOrigLoopAux (nLimit iStep : Nat) (body : List LoopOp) :
    Nat → Nat → ExecState → ExecOutcome
  | 0, _, st => .ok st
  | fuel + 1, i, st =>
      if i < nLimit then
        match execOrigBody i body st with
        | .ok st' => execOrigLoopAux nLimit iStep body fuel (i + iStep) st'
        | .trap => .trap
      else
        .ok st

/-- Original loop entry point with exact trip-count fuel `nLimit - iInit`. -/
def execOrigLoop (lp : CountedLoop) (st : ExecState) : ExecOutcome :=
  execOrigLoopAux lp.nLimit lp.iStep lp.body (lp.nLimit - lp.iInit) lp.iInit
    { st with region := lp.region }

/-- Fuel-bounded strength-reduced loop execution: runs `fuel` iterations with
    loop-carried `ptr' = ptr + strideW64` (counting 1 latch add per iteration, 0 muls). -/
def execSrLoopAux (strideW64 : W64) (body : List SrLoopOp) :
    Nat → W64 → ExecState → ExecState
  | 0, _, st => st
  | fuel + 1, ptr, st =>
      let st1 := execSrBody ptr body st
      let st2 := { st1 with adds := st1.adds + 1 }
      execSrLoopAux strideW64 body fuel (ptr + strideW64) st2

/-- Strength-reduced loop entry point: preheader initializes
    `ptr0 = BitVec.ofNat 64 (base + iInit * stride)` and runs `nLimit - iInit` steps. -/
def execSrLoop (lp : CountedLoop) (st : ExecState) : ExecState :=
  let ptr0 := BitVec.ofNat 64 (lp.region.base + lp.iInit * lp.region.stride)
  let strideW64 := BitVec.ofNat 64 lp.region.stride
  execSrLoopAux strideW64 (lowerBody lp.body) (lp.nLimit - lp.iInit) ptr0
    { st with region := lp.region }

/-- Single-instruction lockstep bisimulation between `execOrigOp` and `execSrOp`. -/
theorem sr_op_bisim (r : ArrayRegion) (i : Nat) (ptr : W64) (op : LoopOp)
    (stO stS : ExecState)
    (hreg : stO.region = r)
    (heq : StateEquiv stO stS)
    (hval : ValidArrayRegion r)
    (hi : i < r.len)
    (hptr : ptr.toNat = r.base + i * r.stride)
    (hpure : isInvariantPureOp op = true) :
    ∃ stO',
      execOrigOp i op stO = .ok stO' ∧
      stO'.region = r ∧
      StateEquiv stO' (execSrOp ptr (lowerLoopOp op) stS) ∧
      stO'.oobTraps = stO.oobTraps ∧
      (execSrOp ptr (lowerLoopOp op) stS).oobTraps = stS.oobTraps ∧
      (execSrOp ptr (lowerLoopOp op) stS).muls = stS.muls ∧
      stO'.muls = stO.muls + countIndexedOps [op] := by
  have hbounds := iterPtr_in_bounds_and_no_overflow r hval hi
  have hinb : inArrayBoundsBool r (r.base + i * r.stride) = true := by
    rw [inArrayBoundsBool_iff]
    rw [← hbounds.1]
    exact hbounds.2.1
  rcases heq with ⟨hregs, hmem⟩
  cases op with
  | loadIndexed dst =>
      refine ⟨{ stO with
          muls := stO.muls + 1
          adds := stO.adds + 1
          regs := setReg stO.regs dst (stO.mem (r.base + i * r.stride)) }, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
      · simp [execOrigOp, hreg, hinb, hi]
      · exact hreg
      · simp [lowerLoopOp, execSrOp, StateEquiv, hregs, hmem, hptr]
      · simp [countIndexedOps]
  | storeIndexed src =>
      refine ⟨{ stO with
          muls := stO.muls + 1
          adds := stO.adds + 1
          mem := writeMem stO.mem (r.base + i * r.stride) (stO.regs src) }, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
      · simp [execOrigOp, hreg, hinb, hi]
      · exact hreg
      · simp [lowerLoopOp, execSrOp, StateEquiv, hregs, hmem, hptr]
      · simp [countIndexedOps]
  | aluAdd dst lhs rhs =>
      refine ⟨{ stO with regs := setReg stO.regs dst (stO.regs lhs + stO.regs rhs) },
        rfl, hreg, ?_, rfl, rfl, rfl, ?_⟩
      · simp [lowerLoopOp, execSrOp, StateEquiv, hregs, hmem]
      · simp [countIndexedOps]
  | aluSub dst lhs rhs =>
      refine ⟨{ stO with regs := setReg stO.regs dst (stO.regs lhs - stO.regs rhs) },
        rfl, hreg, ?_, rfl, rfl, rfl, ?_⟩
      · simp [lowerLoopOp, execSrOp, StateEquiv, hregs, hmem]
      · simp [countIndexedOps]
  | aluConst dst c =>
      refine ⟨{ stO with regs := setReg stO.regs dst c },
        rfl, hreg, ?_, rfl, rfl, rfl, ?_⟩
      · simp [lowerLoopOp, execSrOp, StateEquiv, hregs, hmem]
      · simp [countIndexedOps]
  | mutateBase _ => simp [isInvariantPureOp] at hpure
  | mutateStride _ => simp [isInvariantPureOp] at hpure
  | resizeArray _ => simp [isInvariantPureOp] at hpure

/-- Full loop-body lockstep bisimulation over any invariant pure instruction list. -/
theorem sr_body_bisim (r : ArrayRegion) (i : Nat) (ptr : W64) :
    ∀ (body : List LoopOp) (stO stS : ExecState),
      stO.region = r →
      StateEquiv stO stS →
      ValidArrayRegion r →
      i < r.len →
      ptr.toNat = r.base + i * r.stride →
      (∀ op ∈ body, isInvariantPureOp op = true) →
      ∃ stO',
        execOrigBody i body stO = .ok stO' ∧
        stO'.region = r ∧
        StateEquiv stO' (execSrBody ptr (lowerBody body) stS) ∧
        stO'.oobTraps = stO.oobTraps ∧
        (execSrBody ptr (lowerBody body) stS).oobTraps = stS.oobTraps ∧
        (execSrBody ptr (lowerBody body) stS).muls = stS.muls ∧
        stO'.muls = stO.muls + countIndexedOps body
  | [], stO, stS, hreg, heq, _, _, _, _ =>
      ⟨stO, rfl, hreg, heq, rfl, rfl, rfl, by simp [countIndexedOps]⟩
  | op :: rest, stO, stS, hreg, heq, hval, hi, hptr, hpure => by
      have hopPure : isInvariantPureOp op = true := hpure op (List.mem_cons_self ..)
      have hrestPure : ∀ x ∈ rest, isInvariantPureOp x = true :=
        fun x hx => hpure x (List.mem_cons_of_mem op hx)
      obtain ⟨stO1, hstepO, hreg1, heq1, htrapO1, htrapS1, hmulsS1, hmulsO1⟩ :=
        sr_op_bisim r i ptr op stO stS hreg heq hval hi hptr hopPure
      obtain ⟨stO2, hstepRest, hreg2, heq2, htrapO2, htrapS2, hmulsS2, hmulsO2⟩ :=
        sr_body_bisim r i ptr rest stO1 (execSrOp ptr (lowerLoopOp op) stS)
          hreg1 heq1 hval hi hptr hrestPure
      refine ⟨stO2, ?_, hreg2, heq2, ?_, ?_, ?_, ?_⟩
      · simp [execOrigBody, hstepO, hstepRest]
      · omega
      · change (execSrBody ptr (lowerBody rest) (execSrOp ptr (lowerLoopOp op) stS)).oobTraps = stS.oobTraps
        exact htrapS2.trans htrapS1
      · change (execSrBody ptr (lowerBody rest) (execSrOp ptr (lowerLoopOp op) stS)).muls = stS.muls
        exact hmulsS2.trans hmulsS1
      · have hcnt : countIndexedOps (op :: rest) = countIndexedOps [op] + countIndexedOps rest := by
          cases op <;> simp [countIndexedOps]
        omega

/-- Multi-iteration lockstep bisimulation over `fuel` remaining iterations (`i + fuel = nLimit`). -/
theorem sr_loop_aux_bisim (r : ArrayRegion) (nLimit : Nat) (body : List LoopOp)
    (hval : ValidArrayRegion r)
    (hlim : nLimit ≤ r.len)
    (hpure : ∀ op ∈ body, isInvariantPureOp op = true) :
    ∀ (fuel i : Nat) (ptr : W64) (stO stS : ExecState),
      i + fuel = nLimit →
      stO.region = r →
      StateEquiv stO stS →
      ptr.toNat = r.base + i * r.stride →
      ∃ stO',
        execOrigLoopAux nLimit 1 body fuel i stO = .ok stO' ∧
        stO'.region = r ∧
        StateEquiv stO' (execSrLoopAux (BitVec.ofNat 64 r.stride) (lowerBody body) fuel ptr stS) ∧
        stO'.oobTraps = stO.oobTraps ∧
        (execSrLoopAux (BitVec.ofNat 64 r.stride) (lowerBody body) fuel ptr stS).oobTraps = stS.oobTraps ∧
        (execSrLoopAux (BitVec.ofNat 64 r.stride) (lowerBody body) fuel ptr stS).muls = stS.muls ∧
        stO'.muls = stO.muls + fuel * countIndexedOps body
  | 0, _, _, stO, stS, _, hreg, heq, _ =>
      ⟨stO, rfl, hreg, heq, rfl, rfl, rfl, by simp⟩
  | fuel + 1, i, ptr, stO, stS, hsum, hreg, heq, hptr => by
      have hiLim : i < nLimit := by omega
      have hiLen : i < r.len := Nat.lt_of_lt_of_le hiLim hlim
      obtain ⟨stO1, hbodyO, hreg1, heq1, htrapO1, htrapS1, hmulsS1, hmulsO1⟩ :=
        sr_body_bisim r i ptr body stO stS hreg heq hval hiLen hptr hpure
      have hbounds := iterPtr_in_bounds_and_no_overflow r hval hiLen
      have hptrNext : (ptr + BitVec.ofNat 64 r.stride).toNat = r.base + (i + 1) * r.stride := by
        have hstepU64 : r.base + (i + 1) * r.stride < U64_LIMIT := by
          have h1 : r.base + i * r.stride + r.stride = r.base + (i + 1) * r.stride := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          have h2 := hbounds.2.2.2.1
          rw [hbounds.1] at h2
          omega
        have hstrU64 : r.stride < U64_LIMIT := by
          have h1 : r.stride ≤ r.base + (i + 1) * r.stride := by
            have h2 : r.stride ≤ (i + 1) * r.stride := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          exact Nat.lt_of_le_of_lt h1 hstepU64
        unfold U64_LIMIT at hstrU64 hstepU64
        rw [BitVec.toNat_add, hptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstrU64]
        have h1 : r.base + i * r.stride + r.stride = r.base + (i + 1) * r.stride := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [h1]
        exact Nat.mod_eq_of_lt hstepU64
      let stS1 := execSrBody ptr (lowerBody body) stS
      let stS2 := { stS1 with adds := stS1.adds + 1 }
      have heq2 : StateEquiv stO1 stS2 := heq1
      obtain ⟨stO2, htailO, hreg2, heqTail, htrapO2, htrapS2, hmulsS2, hmulsO2⟩ :=
        sr_loop_aux_bisim r nLimit body hval hlim hpure fuel (i + 1)
          (ptr + BitVec.ofNat 64 r.stride) stO1 stS2 (by omega) hreg1 heq2 hptrNext
      refine ⟨stO2, ?_, hreg2, heqTail, ?_, ?_, ?_, ?_⟩
      · simp [execOrigLoopAux, hiLim, hbodyO, htailO]
      · omega
      · simp only [execSrLoopAux]; exact htrapS2.trans htrapS1
      · simp only [execSrLoopAux]; exact hmulsS2.trans hmulsS1
      · have hmulSucc : (fuel + 1) * countIndexedOps body =
            countIndexedOps body + fuel * countIndexedOps body := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega

/-- **Master Soundness Theorem (`opt_iv_strength_reduction_stride_add_sound`)**:
    Whenever `srGate lp = true`:
    1. Every iteration `i` with `lp.iInit ≤ i < lp.nLimit` satisfies exact recurrence
       `iterPtr base stride i = base + i * stride`, array bounds, and 64-bit overflow-freedom.
    2. `execOrigLoop lp st` terminates trap-free with `.ok stO`.
    3. `execSrLoop lp st` produces bit-identical registers and memory (`StateEquiv stO (execSrLoop lp st)`).
    4. Both original and strength-reduced executions incur zero new OOB traps.
    5. The strength-reduced loop executes ZERO multiplies (`muls = st.muls`), eliminating
       exactly `(nLimit - iInit) * countIndexedOps body` multiplies. -/
theorem opt_iv_strength_reduction_stride_add_sound (lp : CountedLoop) (st : ExecState)
    (hgate : srGate lp = true) :
    (∀ i, i < lp.nLimit →
      (iterPtrW64 (BitVec.ofNat 64 lp.region.base) (BitVec.ofNat 64 lp.region.stride) i).toNat =
        lp.region.base + i * lp.region.stride ∧
      InArrayBounds lp.region (iterPtr lp.region.base lp.region.stride i)) ∧
    ∃ stO,
      execOrigLoop lp st = .ok stO ∧
      StateEquiv stO (execSrLoop lp st) ∧
      stO.oobTraps = st.oobTraps ∧
      (execSrLoop lp st).oobTraps = st.oobTraps ∧
      (execSrLoop lp st).muls = st.muls ∧
      stO.muls = st.muls + (lp.nLimit - lp.iInit) * countIndexedOps lp.body := by
  have hf := srGate_sound lp hgate
  refine ⟨?_, ?_⟩
  · intro i hi
    have hiLen : i < lp.region.len := Nat.lt_of_lt_of_le hi hf.limitLeLen
    have hb := iterPtr_in_bounds_and_no_overflow lp.region hf.validRegion hiLen
    exact ⟨hb.2.2.2.2.1, hb.2.1⟩
  · have hptr0 :
        (BitVec.ofNat 64 (lp.region.base + lp.iInit * lp.region.stride)).toNat =
          lp.region.base + lp.iInit * lp.region.stride := by
      have hleLen : lp.iInit ≤ lp.region.len := Nat.le_trans hf.initLeLimit hf.limitLeLen
      have hmul : lp.iInit * lp.region.stride ≤ lp.region.len * lp.region.stride :=
        Nat.mul_le_mul_right lp.region.stride hleLen
      have hcap := hf.validRegion.2.1
      have hu64 := hf.validRegion.2.2
      have hlt : lp.region.base + lp.iInit * lp.region.stride < U64_LIMIT := by
        have h1 : lp.region.base + lp.iInit * lp.region.stride ≤
            lp.region.base + lp.region.capBytes :=
          Nat.add_le_add_left (Nat.le_trans hmul hcap) lp.region.base
        exact Nat.lt_of_le_of_lt h1 hu64
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    let st0 := { st with region := lp.region }
    obtain ⟨stO, horig, _, heq, htrapO, htrapS, hmulsS, hmulsO⟩ :=
      sr_loop_aux_bisim lp.region lp.nLimit lp.body hf.validRegion hf.limitLeLen hf.bodyInvariant
        (lp.nLimit - lp.iInit) lp.iInit
        (BitVec.ofNat 64 (lp.region.base + lp.iInit * lp.region.stride))
        st0 st0 (by have := hf.initLeLimit; omega) rfl (StateEquiv.refl st0) hptr0
    refine ⟨stO, ?_, heq, htrapO, htrapS, hmulsS, hmulsO⟩
    unfold execOrigLoop
    rw [hf.unitStep]
    exact horig

/-! ============================================================================
    Section 5: Concrete Nontrivial Executable / Decidable Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 1: Array sum loop (`base = 4096`, `stride = 8`, `len = 5`, `0..5`). -/
def witnessSumRegion : ArrayRegion :=
  { base := 4096, len := 5, stride := 8, capBytes := 40 }

def witnessSumLoop : CountedLoop :=
  { iInit := 0
    nLimit := 5
    iStep := 1
    region := witnessSumRegion
    body := [.loadIndexed 1, .aluAdd 0 0 1]
    cryptosafe := false
    secretIdx := false }

def witnessSumMem : FlatMem := fun addr =>
  if addr == 4096 then 10
  else if addr == 4104 then 20
  else if addr == 4112 then 30
  else if addr == 4120 then 40
  else if addr == 4128 then 50
  else 0

def witnessSumInitState : ExecState :=
  { regs := fun _ => 0
    mem := witnessSumMem
    region := witnessSumRegion
    muls := 0
    adds := 0
    oobTraps := 0 }

theorem witness_sum_gate_passes : srGate witnessSumLoop = true := by decide

theorem witness_sum_exact_value_and_muls :
    (match execOrigLoop witnessSumLoop witnessSumInitState with
     | .ok s => (s.regs 0, s.muls, s.oobTraps)
     | .trap => (-1, 999, 1)) = (150, 5, 0) ∧
    (let s := execSrLoop witnessSumLoop witnessSumInitState
     (s.regs 0, s.muls, s.oobTraps)) = (150, 0, 0) := by
  decide

/-- Witness 2: Non-zero start `iInit = 1`, 16-byte struct stride, in-place read-modify-write. -/
def witnessRmwRegion : ArrayRegion :=
  { base := 8192, len := 4, stride := 16, capBytes := 64 }

def witnessRmwLoop : CountedLoop :=
  { iInit := 1
    nLimit := 4
    iStep := 1
    region := witnessRmwRegion
    body := [.loadIndexed 1, .aluConst 2 7, .aluAdd 1 1 2, .storeIndexed 1]
    cryptosafe := false
    secretIdx := false }

def witnessRmwMem : FlatMem := fun addr =>
  if addr == 8192 then 100
  else if addr == 8208 then 200
  else if addr == 8224 then 300
  else if addr == 8240 then 400
  else 0

def witnessRmwInitState : ExecState :=
  { regs := fun _ => 0
    mem := witnessRmwMem
    region := witnessRmwRegion
    muls := 0
    adds := 0
    oobTraps := 0 }

theorem witness_rmw_gate_passes : srGate witnessRmwLoop = true := by decide

theorem witness_rmw_exact_mem_and_muls :
    (match execOrigLoop witnessRmwLoop witnessRmwInitState with
     | .ok s => (s.mem 8192, s.mem 8208, s.mem 8224, s.mem 8240, s.muls)
     | .trap => (-1, -1, -1, -1, 999)) = (100, 207, 307, 407, 6) ∧
    (let s := execSrLoop witnessRmwLoop witnessRmwInitState
     (s.mem 8192, s.mem 8208, s.mem 8224, s.mem 8240, s.muls)) = (100, 207, 307, 407, 0) := by
  decide

/-- Witness 3: High 64-bit address near `2^64 - 64` remains exact without wraparound. -/
theorem witness_high_addr_no_overflow :
    (iterPtrW64 (BitVec.ofNat 64 (U64_LIMIT - 64)) (BitVec.ofNat 64 8) 7).toNat =
      (U64_LIMIT - 64) + 7 * 8 := by
  decide

/-! ============================================================================
    Section 6: Negative-Control Counterexamples (Necessity of Every Precondition)
    ============================================================================ -/

/-- CE1: Dropping the 64-bit no-overflow bound causes `BitVec 64` wraparound,
    breaking exact equality with `base + i * stride`. -/
theorem ce1_dropping_u64_bound_wraps :
    (iterPtrW64 (BitVec.ofNat 64 (U64_LIMIT - 16)) (BitVec.ofNat 64 8) 3).toNat = 8 ∧
    (iterPtrW64 (BitVec.ofNat 64 (U64_LIMIT - 16)) (BitVec.ofNat 64 8) 3).toNat ≠
      (U64_LIMIT - 16) + 3 * 8 := by
  decide

/-- CE2: Dropping monotonic unit step (`iStep = 2` instead of `1`) causes
    `ptr' = ptr + stride` to diverge from `base + i * stride` and produce a wrong sum. -/
def ce2NonUnitStepLoop : CountedLoop :=
  { witnessSumLoop with iStep := 2 }

theorem ce2_non_unit_step_rejected_and_diverges :
    srGate ce2NonUnitStepLoop = false ∧
    (match execOrigLoop ce2NonUnitStepLoop witnessSumInitState with
     | .ok s => s.regs 0
     | .trap => -1) = 90 ∧
    (execSrLoop ce2NonUnitStepLoop witnessSumInitState).regs 0 = 150 ∧
    (match execOrigLoop ce2NonUnitStepLoop witnessSumInitState with
     | .ok s => s.regs 0
     | .trap => -1) ≠ (execSrLoop ce2NonUnitStepLoop witnessSumInitState).regs 0 := by
  decide

/-- CE3: Dropping proven array bounds (`nLimit = 6 > len = 5`) causes the original
    checked loop to trap with `#outOfBounds` while unchecked SR silently reads OOB. -/
def ce3OobLoop : CountedLoop :=
  { witnessSumLoop with nLimit := 6 }

theorem ce3_oob_trip_count_rejected_and_traps :
    srGate ce3OobLoop = false ∧
    (match execOrigLoop ce3OobLoop witnessSumInitState with
     | .trap => true
     | .ok _ => false) = true := by
  decide

/-- CE4: Dropping loop-invariant `base` (`mutateBase` inside body) causes original
    indexing to switch to the new buffer while loop-carried `ptr` stays on the old buffer. -/
def ce4MutateBaseLoop : CountedLoop :=
  { iInit := 0
    nLimit := 2
    iStep := 1
    region := { base := 4096, len := 2, stride := 8, capBytes := 16 }
    body := [.loadIndexed 1, .aluAdd 0 0 1, .mutateBase 8192]
    cryptosafe := false
    secretIdx := false }

def ce4Mem : FlatMem := fun addr =>
  if addr == 4096 then 10
  else if addr == 4104 then 20
  else if addr == 8200 then 999
  else 0

def ce4InitState : ExecState :=
  { regs := fun _ => 0
    mem := ce4Mem
    region := ce4MutateBaseLoop.region
    muls := 0
    adds := 0
    oobTraps := 0 }

theorem ce4_mutate_base_rejected_and_diverges :
    srGate ce4MutateBaseLoop = false ∧
    (match execOrigLoop ce4MutateBaseLoop ce4InitState with
     | .ok s => s.regs 0
     | .trap => -1) = 1009 ∧
    (execSrLoop ce4MutateBaseLoop ce4InitState).regs 0 = 30 ∧
    (match execOrigLoop ce4MutateBaseLoop ce4InitState with
     | .ok s => s.regs 0
     | .trap => -1) ≠ (execSrLoop ce4MutateBaseLoop ce4InitState).regs 0 := by
  decide

/-- CE5: Dropping loop-invariant `stride` (`mutateStride` inside body) causes
    original `base + i * newStride` to diverge from `ptr' = ptr + oldStride`. -/
def ce5MutateStrideLoop : CountedLoop :=
  { iInit := 0
    nLimit := 2
    iStep := 1
    region := { base := 4096, len := 2, stride := 8, capBytes := 32 }
    body := [.loadIndexed 1, .aluAdd 0 0 1, .mutateStride 16]
    cryptosafe := false
    secretIdx := false }

def ce5Mem : FlatMem := fun addr =>
  if addr == 4096 then 10
  else if addr == 4104 then 20
  else if addr == 4112 then 777
  else 0

def ce5InitState : ExecState :=
  { regs := fun _ => 0
    mem := ce5Mem
    region := ce5MutateStrideLoop.region
    muls := 0
    adds := 0
    oobTraps := 0 }

theorem ce5_mutate_stride_rejected_and_diverges :
    srGate ce5MutateStrideLoop = false ∧
    (match execOrigLoop ce5MutateStrideLoop ce5InitState with
     | .ok s => s.regs 0
     | .trap => -1) = 787 ∧
    (execSrLoop ce5MutateStrideLoop ce5InitState).regs 0 = 30 ∧
    (match execOrigLoop ce5MutateStrideLoop ce5InitState with
     | .ok s => s.regs 0
     | .trap => -1) ≠ (execSrLoop ce5MutateStrideLoop ce5InitState).regs 0 := by
  decide

/-- CE6: `@cryptosafe` functions and secret-tainted IVs are rejected fail-closed by `srGate`. -/
theorem ce6_cryptosafe_and_secret_rejected :
    srGate { witnessSumLoop with cryptosafe := true } = false ∧
    srGate { witnessSumLoop with secretIdx := true } = false := by
  decide

/-- CE7: Shrinking the array mid-loop (`resizeArray 1`) causes the original checked
    loop to trap on iteration 1 while unchecked SR continues reading. -/
def ce7ResizeLoop : CountedLoop :=
  { iInit := 0
    nLimit := 2
    iStep := 1
    region := { base := 4096, len := 2, stride := 8, capBytes := 16 }
    body := [.loadIndexed 1, .aluAdd 0 0 1, .resizeArray 1]
    cryptosafe := false
    secretIdx := false }

theorem ce7_resize_array_rejected_and_traps :
    srGate ce7ResizeLoop = false ∧
    (match execOrigLoop ce7ResizeLoop witnessSumInitState with
     | .trap => true
     | .ok _ => false) = true := by
  decide

end ZedVerify.OptIvStrengthReductionStrideAddSound
