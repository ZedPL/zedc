/-
  ARM64 NEON 2-Lane Vectorization of Independent Contiguous Element Operations (ZedPL/zedc)
  Module: verify/lean/Arm64NeonFmaVecSound.lean
  Task:   w95_lean_04_arm64_neon_vec

  Formalizes ARM64 NEON 2-lane (`.2d`, 128-bit) vectorization of independent contiguous
  element operations (binary `FADD.2D`/`FSUB.2D`/`FMUL.2D`/`ADD.2D`, scalar-broadcast
  `DUP.2D + FMUL.2D`, fused `FMLA.2D` / AXPY `DUP.2D + FMLA.2D`, and non-contracting
  `FMUL.2D + FADD.2D`), proving exact lane-wise and full-memory equivalence to scalar
  execution, exact frame preservation, exact-once strip-mined index coverage, fail-closed
  contraction/`@cryptosafe` gating, and constructive necessity counterexamples.

  Sections:
    1. Exact 64-Bit Element Representation (`Val64`), 128-Bit NEON `.2D` Registers (`Vec2`),
       and Parametric Arithmetic Oracle (`ArithOracle`)
    2. Element-Wise Operation Semantics & Single-Step Lane-Wise Equivalence
    3. Flat Word-Addressed Memory (`Mem`), Contiguous 2-Lane `LD1.2D`/`ST1.2D`, & Framing
    4. Straight-Line 2-Lane SLP Vectorization of Independent Contiguous Pairs
    5. Safe-Aliasing Legality, 2-Lane Strip-Mining (`n / 2` Pairs + `n % 2` Tail),
       & Full-Loop Memory Equivalence to Scalar Execution
    6. Strip-Mined Index Partition & Exact-Once `[0, n)` Coverage
    7. Fail-Closed Compiler Legality Gate (`@cryptosafe`, `#secret`, Feature, & FMA Policy)
    8. Constructive Negative-Control Counterexamples (Kernel-Checked via `decide`)
    9. Master Composition Theorem & Executable Witnesses (`n = 0..5`)

  Pure Lean 4 `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64NeonFmaVecSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Arm64NeonFmaVecSound.lean
-/

namespace ZedVerify.Arm64NeonFmaVecSound

/-! ## Section 1: Exact 64-Bit Elements, 128-Bit ARM64 NEON `.2D` Registers, & Oracle -/

/-- Exact 64-bit element bit-pattern (models IEEE-754 `f64` preserving `-0.0`, `+0.0`,
    subnormals, infinities, and NaN payloads, as well as 64-bit integer `i64` words). -/
abbrev Val64 : Type := BitVec 64

/-- A 128-bit ARM64 NEON `V.2D` register holding two independent 64-bit lanes. -/
structure Vec2 (α : Type) where
  lane0 : α
  lane1 : α
  deriving DecidableEq, Repr

/-- Extract lane `k ∈ {0, 1}` from a 2-lane NEON register. -/
def Vec2.lane {α : Type} (v : Vec2 α) : Fin 2 → α
  | ⟨0, _⟩ => v.lane0
  | ⟨1, _⟩ => v.lane1

/-- Build a 2-lane NEON register from a lane-indexed function. -/
def Vec2.ofFn {α : Type} (f : Fin 2 → α) : Vec2 α where
  lane0 := f ⟨0, by decide⟩
  lane1 := f ⟨1, by decide⟩

/-- Broadcast a scalar value into both lanes (`DUP Vd.2D, Vn.D[0]`). -/
def Vec2.dup {α : Type} (x : α) : Vec2 α where
  lane0 := x
  lane1 := x

/-- Lane-wise unary map over a 2-lane NEON register. -/
def Vec2.map {α β : Type} (f : α → β) (v : Vec2 α) : Vec2 β where
  lane0 := f v.lane0
  lane1 := f v.lane1

/-- Lane-wise binary operation over two 2-lane NEON registers. -/
def Vec2.zipWith {α β γ : Type} (f : α → β → γ) (u : Vec2 α) (v : Vec2 β) : Vec2 γ where
  lane0 := f u.lane0 v.lane0
  lane1 := f u.lane1 v.lane1

/-- Lane-wise ternary operation over three 2-lane NEON registers (e.g., `FMLA.2D`). -/
def Vec2.zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (u : Vec2 α) (v : Vec2 β) (w : Vec2 γ) : Vec2 δ where
  lane0 := f u.lane0 v.lane0 w.lane0
  lane1 := f u.lane1 v.lane1 w.lane1

theorem Vec2.ext {α : Type} {u v : Vec2 α}
    (h0 : u.lane0 = v.lane0) (h1 : u.lane1 = v.lane1) : u = v := by
  cases u
  cases v
  simp only at h0 h1
  rw [h0, h1]

theorem Vec2.lane_ext {α : Type} {u v : Vec2 α}
    (h : ∀ k : Fin 2, u.lane k = v.lane k) : u = v :=
  Vec2.ext (h ⟨0, by decide⟩) (h ⟨1, by decide⟩)

theorem Vec2.lane_dup {α : Type} (x : α) (k : Fin 2) :
    (Vec2.dup x).lane k = x := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem Vec2.lane_zipWith {α β γ : Type} (f : α → β → γ) (u : Vec2 α) (v : Vec2 β) (k : Fin 2) :
    (Vec2.zipWith f u v).lane k = f (u.lane k) (v.lane k) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem Vec2.lane_zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (u : Vec2 α) (v : Vec2 β) (w : Vec2 γ) (k : Fin 2) :
    (Vec2.zipWith3 f u v w).lane k = f (u.lane k) (v.lane k) (w.lane k) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Parametric scalar arithmetic oracle with ZERO algebraic assumptions
    (no associativity, commutativity, distributivity, or FMA-vs-mul+add identity). -/
structure ArithOracle where
  /-- Scalar IEEE-754 `FADD Dd, Dn, Dm`. -/
  fadd : Val64 → Val64 → Val64
  /-- Scalar IEEE-754 `FSUB Dd, Dn, Dm`. -/
  fsub : Val64 → Val64 → Val64
  /-- Scalar IEEE-754 `FMUL Dd, Dn, Dm`. -/
  fmul : Val64 → Val64 → Val64
  /-- Scalar IEEE-754 fused multiply-accumulate `FMADD Dd, Dn, Dm, Da` (`rn(acc + a * b)`). -/
  fma  : Val64 → Val64 → Val64 → Val64
  /-- Scalar 64-bit two's-complement `ADD Xd, Xn, Xm`. -/
  iadd : Val64 → Val64 → Val64

/-! ## Section 2: Element-Wise Operations & Single-Step Lane-Wise Equivalence -/

/-- Supported element-wise ARM64 NEON `.2D` arithmetic operations. -/
inductive NeonElemOp where
  /-- Binary `FADD Vd.2D, Vn.2D, Vm.2D` (`a + b`). -/
  | fadd2d
  /-- Binary `FSUB Vd.2D, Vn.2D, Vm.2D` (`a - b`). -/
  | fsub2d
  /-- Binary `FMUL Vd.2D, Vn.2D, Vm.2D` (`a * b`). -/
  | fmul2d
  /-- Binary 64-bit integer `ADD Vd.2D, Vn.2D, Vm.2D` (`a +_64 b`). -/
  | iadd2d
  /-- Broadcast scale `DUP Vb.2D, V0.D[0]; FMUL Vd.2D, Vn.2D, Vb.2D` (`a * alpha`). -/
  | scaleFmul2d (alpha : Val64)
  /-- Fused multiply-accumulate `FMLA Vd.2D, Vn.2D, Vm.2D` (`fma(acc, a, b)`). -/
  | fmla2d
  /-- Broadcast AXPY `DUP Va.2D, V0.D[0]; FMLA Vd.2D, Va.2D, Vx.2D` (`fma(acc, alpha, a)`). -/
  | axpyFma2d (alpha : Val64)
  /-- Strictly non-contracting `FMUL Vt.2D, Vn.2D, Vm.2D; FADD Vd.2D, Vc.2D, Vt.2D`. -/
  | nonContractMulAdd2d
  deriving DecidableEq, Repr

/-- Scalar reference semantics for each element operation on inputs `(a, b, acc)`. -/
def evalScalarOp (oracle : ArithOracle) (op : NeonElemOp) (a b acc : Val64) : Val64 :=
  match op with
  | .fadd2d              => oracle.fadd a b
  | .fsub2d              => oracle.fsub a b
  | .fmul2d              => oracle.fmul a b
  | .iadd2d              => oracle.iadd a b
  | .scaleFmul2d alpha   => oracle.fmul a alpha
  | .fmla2d              => oracle.fma acc a b
  | .axpyFma2d alpha     => oracle.fma acc alpha a
  | .nonContractMulAdd2d => oracle.fadd acc (oracle.fmul a b)

/-- ARM64 NEON 2-lane `.2D` register semantics corresponding to each `NeonElemOp`. -/
def evalNeon2dOp (oracle : ArithOracle) (op : NeonElemOp)
    (va vb vacc : Vec2 Val64) : Vec2 Val64 :=
  match op with
  | .fadd2d              => Vec2.zipWith oracle.fadd va vb
  | .fsub2d              => Vec2.zipWith oracle.fsub va vb
  | .fmul2d              => Vec2.zipWith oracle.fmul va vb
  | .iadd2d              => Vec2.zipWith oracle.iadd va vb
  | .scaleFmul2d alpha   => Vec2.zipWith oracle.fmul va (Vec2.dup alpha)
  | .fmla2d              => Vec2.zipWith3 oracle.fma vacc va vb
  | .axpyFma2d alpha     => Vec2.zipWith3 oracle.fma vacc (Vec2.dup alpha) va
  | .nonContractMulAdd2d =>
      let prod := Vec2.zipWith oracle.fmul va vb
      Vec2.zipWith oracle.fadd vacc prod

/-- Exact register-level lane-wise equivalence: for every `NeonElemOp` and every lane `k : Fin 2`,
    executing the ARM64 NEON 2-lane instruction on `(va, vb, vacc)` and extracting lane `k`
    produces the exact same 64-bit bit-pattern as executing the scalar instruction on lane `k`. -/
theorem evalNeon2dOp_lane_eq (oracle : ArithOracle) (op : NeonElemOp)
    (va vb vacc : Vec2 Val64) (k : Fin 2) :
    (evalNeon2dOp oracle op va vb vacc).lane k =
      evalScalarOp oracle op (va.lane k) (vb.lane k) (vacc.lane k) := by
  cases op with
  | fadd2d => exact Vec2.lane_zipWith oracle.fadd va vb k
  | fsub2d => exact Vec2.lane_zipWith oracle.fsub va vb k
  | fmul2d => exact Vec2.lane_zipWith oracle.fmul va vb k
  | iadd2d => exact Vec2.lane_zipWith oracle.iadd va vb k
  | scaleFmul2d alpha =>
      simp only [evalNeon2dOp, evalScalarOp, Vec2.lane_zipWith, Vec2.lane_dup]
  | fmla2d => exact Vec2.lane_zipWith3 oracle.fma vacc va vb k
  | axpyFma2d alpha =>
      simp only [evalNeon2dOp, evalScalarOp, Vec2.lane_zipWith3, Vec2.lane_dup]
  | nonContractMulAdd2d =>
      simp only [evalNeon2dOp, evalScalarOp, Vec2.lane_zipWith]

theorem evalNeon2dOp_lane0 (oracle : ArithOracle) (op : NeonElemOp)
    (va vb vacc : Vec2 Val64) :
    (evalNeon2dOp oracle op va vb vacc).lane0 =
      evalScalarOp oracle op va.lane0 vb.lane0 vacc.lane0 :=
  evalNeon2dOp_lane_eq oracle op va vb vacc ⟨0, by decide⟩

theorem evalNeon2dOp_lane1 (oracle : ArithOracle) (op : NeonElemOp)
    (va vb vacc : Vec2 Val64) :
    (evalNeon2dOp oracle op va vb vacc).lane1 =
      evalScalarOp oracle op va.lane1 vb.lane1 vacc.lane1 :=
  evalNeon2dOp_lane_eq oracle op va vb vacc ⟨1, by decide⟩

/-! ## Section 3: Flat Word-Addressed Memory, Contiguous `LD1.2D`/`ST1.2D`, & Framing -/

/-- Flat 64-bit word-addressed memory (`addr` is an 8-byte element index). -/
abbrev Mem : Type := Nat → Val64

/-- Scalar 64-bit load (`LDR Dt, [Xn]` / `LDR Xt, [Xn]`). -/
def Mem.read (m : Mem) (addr : Nat) : Val64 := m addr

/-- Scalar 64-bit store (`STR Dt, [Xn]` / `STR Xt, [Xn]`). -/
def Mem.write (m : Mem) (addr : Nat) (v : Val64) : Mem :=
  fun a => if a = addr then v else m a

/-- Contiguous 128-bit 2-lane NEON load (`LD1 {Vt.2D}, [Xn]` / `LDR Qt, [Xn]`). -/
def Mem.ld1_2d (m : Mem) (base : Nat) : Vec2 Val64 where
  lane0 := m base
  lane1 := m (base + 1)

/-- Contiguous 128-bit 2-lane NEON store (`ST1 {Vt.2D}, [Xn]` / `STR Qt, [Xn]`). -/
def Mem.st1_2d (m : Mem) (base : Nat) (v : Vec2 Val64) : Mem :=
  (m.write base v.lane0).write (base + 1) v.lane1

theorem Mem.read_write_self (m : Mem) (addr : Nat) (v : Val64) :
    (m.write addr v) addr = v := by
  simp [Mem.write]

theorem Mem.read_write_ne (m : Mem) (addr a : Nat) (v : Val64) (h : a ≠ addr) :
    (m.write addr v) a = m a := by
  simp [Mem.write, h]

theorem Mem.write_comm (m : Mem) (a1 a2 : Nat) (v1 v2 : Val64) (h : a1 ≠ a2) :
    (m.write a1 v1).write a2 v2 = (m.write a2 v2).write a1 v1 := by
  funext a
  simp only [Mem.write]
  by_cases h2 : a = a2 <;> by_cases h1 : a = a1
  · exact absurd (h1.symm.trans h2) h
  · subst h2; simp [Ne.symm h]
  · subst h1; simp [h]
  · simp [h1, h2]

theorem Mem.ld1_2d_st1_2d_self (m : Mem) (base : Nat) (v : Vec2 Val64) :
    (m.st1_2d base v).ld1_2d base = v := by
  apply Vec2.ext
  · simp [Mem.ld1_2d, Mem.st1_2d, Mem.write]
  · simp [Mem.ld1_2d, Mem.st1_2d, Mem.write]

theorem Mem.st1_2d_read_other (m : Mem) (base a : Nat) (v : Vec2 Val64)
    (h0 : a ≠ base) (h1 : a ≠ base + 1) :
    (m.st1_2d base v) a = m a := by
  simp [Mem.st1_2d, Mem.write, h0, h1]

/-! ## Section 4: Straight-Line 2-Lane SLP Vectorization of Independent Contiguous Pairs -/

/-- Operand base addresses for a single element-wise kernel step at offset `idx`. -/
structure KernelLayout where
  op       : NeonElemOp
  dstBase  : Nat
  srcABase : Nat
  srcBBase : Nat
  srcCBase : Nat
  deriving DecidableEq, Repr

/-- Does `op` read from operand stream `srcB`? -/
def NeonElemOp.readsB : NeonElemOp → Bool
  | .fadd2d | .fsub2d | .fmul2d | .iadd2d | .fmla2d | .nonContractMulAdd2d => true
  | .scaleFmul2d _ | .axpyFma2d _ => false

/-- Does `op` read from operand stream `srcC` (accumulator)? -/
def NeonElemOp.readsC : NeonElemOp → Bool
  | .fmla2d | .axpyFma2d _ | .nonContractMulAdd2d => true
  | .fadd2d | .fsub2d | .fmul2d | .iadd2d | .scaleFmul2d _ => false

/-- Pure element evaluation at index `idx` from memory state `m`. -/
def evalElemAt (oracle : ArithOracle) (k : KernelLayout) (m : Mem) (idx : Nat) : Val64 :=
  evalScalarOp oracle k.op (m (k.srcABase + idx)) (m (k.srcBBase + idx)) (m (k.srcCBase + idx))

/-- Single scalar element execution at index `idx`. -/
def stepScalar (oracle : ArithOracle) (k : KernelLayout) (m : Mem) (idx : Nat) : Mem :=
  m.write (k.dstBase + idx) (evalElemAt oracle k m idx)

/-- Single 2-lane ARM64 NEON vector step at base index `idx` (processes `idx` and `idx + 1`). -/
def stepNeon2d (oracle : ArithOracle) (k : KernelLayout) (m : Mem) (idx : Nat) : Mem :=
  let va := m.ld1_2d (k.srcABase + idx)
  let vb := m.ld1_2d (k.srcBBase + idx)
  let vc := m.ld1_2d (k.srcCBase + idx)
  let vr := evalNeon2dOp oracle k.op va vb vc
  m.st1_2d (k.dstBase + idx) vr

/-- Exact pair-independence condition at index `idx`: lane 0's store to `dstBase + idx`
    cannot alias any address read by lane 1 (`src*Base + idx + 1`). -/
def PairIndependent (k : KernelLayout) (idx : Nat) : Prop :=
  k.dstBase + idx ≠ k.srcABase + idx + 1 ∧
  (k.op.readsB = true → k.dstBase + idx ≠ k.srcBBase + idx + 1) ∧
  (k.op.readsC = true → k.dstBase + idx ≠ k.srcCBase + idx + 1)

/-- Helper: `evalScalarOp` ignores `b` when `readsB = false` and ignores `acc` when `readsC = false`. -/
theorem evalScalarOp_congr (oracle : ArithOracle) (op : NeonElemOp)
    {a1 a2 b1 b2 c1 c2 : Val64}
    (ha : a1 = a2)
    (hb : op.readsB = true → b1 = b2)
    (hc : op.readsC = true → c1 = c2) :
    evalScalarOp oracle op a1 b1 c1 = evalScalarOp oracle op a2 b2 c2 := by
  cases op with
  | fadd2d => simp [evalScalarOp, ha, hb rfl]
  | fsub2d => simp [evalScalarOp, ha, hb rfl]
  | fmul2d => simp [evalScalarOp, ha, hb rfl]
  | iadd2d => simp [evalScalarOp, ha, hb rfl]
  | scaleFmul2d alpha => simp [evalScalarOp, ha]
  | fmla2d => simp [evalScalarOp, ha, hb rfl, hc rfl]
  | axpyFma2d alpha => simp [evalScalarOp, ha, hc rfl]
  | nonContractMulAdd2d => simp [evalScalarOp, ha, hb rfl, hc rfl]

/-- **Straight-Line 2-Lane SLP Equivalence Theorem**:
    Executing 1 ARM64 NEON 2-lane vector step (`LD1.2D` + `OP.2D` + `ST1.2D`) at `idx`
    produces the EXACT same memory state as executing two consecutive scalar steps at
    `idx` and `idx + 1`, provided lane 0's store does not alias lane 1's loads. -/
theorem stepNeon2d_eq_two_stepScalar (oracle : ArithOracle) (k : KernelLayout)
    (m : Mem) (idx : Nat) (hIndep : PairIndependent k idx) :
    stepNeon2d oracle k m idx = stepScalar oracle k (stepScalar oracle k m idx) (idx + 1) := by
  rcases hIndep with ⟨hA, hB, hC⟩
  let m1 := stepScalar oracle k m idx
  have hElem1 : evalElemAt oracle k m1 (idx + 1) = evalElemAt oracle k m (idx + 1) := by
    unfold evalElemAt
    apply evalScalarOp_congr
    · show m1 (k.srcABase + (idx + 1)) = m (k.srcABase + (idx + 1))
      have hne : k.srcABase + (idx + 1) ≠ k.dstBase + idx := by omega
      exact Mem.read_write_ne m (k.dstBase + idx) (k.srcABase + (idx + 1)) _ hne
    · intro hrb
      show m1 (k.srcBBase + (idx + 1)) = m (k.srcBBase + (idx + 1))
      have hne : k.srcBBase + (idx + 1) ≠ k.dstBase + idx := by
        have := hB hrb
        omega
      exact Mem.read_write_ne m (k.dstBase + idx) (k.srcBBase + (idx + 1)) _ hne
    · intro hrc
      show m1 (k.srcCBase + (idx + 1)) = m (k.srcCBase + (idx + 1))
      have hne : k.srcCBase + (idx + 1) ≠ k.dstBase + idx := by
        have := hC hrc
        omega
      exact Mem.read_write_ne m (k.dstBase + idx) (k.srcCBase + (idx + 1)) _ hne
  have hL0 :
      (evalNeon2dOp oracle k.op (m.ld1_2d (k.srcABase + idx))
        (m.ld1_2d (k.srcBBase + idx)) (m.ld1_2d (k.srcCBase + idx))).lane0 =
      evalElemAt oracle k m idx := by
    rw [evalNeon2dOp_lane0]
    rfl
  have hL1 :
      (evalNeon2dOp oracle k.op (m.ld1_2d (k.srcABase + idx))
        (m.ld1_2d (k.srcBBase + idx)) (m.ld1_2d (k.srcCBase + idx))).lane1 =
      evalElemAt oracle k m (idx + 1) := by
    rw [evalNeon2dOp_lane1]
    simp only [Mem.ld1_2d, evalElemAt, Nat.add_assoc]
  show stepNeon2d oracle k m idx = stepScalar oracle k m1 (idx + 1)
  dsimp only [stepNeon2d, Mem.st1_2d, stepScalar]
  rw [hL0, hL1, hElem1]
  have hDstAssoc : k.dstBase + idx + 1 = k.dstBase + (idx + 1) := Nat.add_assoc _ _ _
  rw [hDstAssoc]
  rfl

/-- Symmetric pair independence: neither lane's store aliases the other lane's loads. -/
def PairMutuallyIndependent (k : KernelLayout) (idx : Nat) : Prop :=
  PairIndependent k idx ∧
  k.dstBase + (idx + 1) ≠ k.srcABase + idx ∧
  (k.op.readsB = true → k.dstBase + (idx + 1) ≠ k.srcBBase + idx) ∧
  (k.op.readsC = true → k.dstBase + (idx + 1) ≠ k.srcCBase + idx)

/-- When both lanes are mutually independent, executing lane 1 then lane 0 produces the
    exact same memory state as lane 0 then lane 1 (and as 2-lane NEON). -/
theorem stepScalar_pair_comm (oracle : ArithOracle) (k : KernelLayout)
    (m : Mem) (idx : Nat) (hMut : PairMutuallyIndependent k idx) :
    stepScalar oracle k (stepScalar oracle k m (idx + 1)) idx =
      stepNeon2d oracle k m idx := by
  rcases hMut with ⟨hIndep, hA1, hB1, hC1⟩
  rw [stepNeon2d_eq_two_stepScalar oracle k m idx hIndep]
  rcases hIndep with ⟨hA0, hB0, hC0⟩
  have hElem0 :
      evalElemAt oracle k (stepScalar oracle k m (idx + 1)) idx = evalElemAt oracle k m idx := by
    unfold evalElemAt stepScalar
    apply evalScalarOp_congr
    · exact Mem.read_write_ne m (k.dstBase + (idx + 1)) (k.srcABase + idx) _ (Ne.symm hA1)
    · intro hrb
      exact Mem.read_write_ne m (k.dstBase + (idx + 1)) (k.srcBBase + idx) _ (Ne.symm (hB1 hrb))
    · intro hrc
      exact Mem.read_write_ne m (k.dstBase + (idx + 1)) (k.srcCBase + idx) _ (Ne.symm (hC1 hrc))
  have hElem1 :
      evalElemAt oracle k (stepScalar oracle k m idx) (idx + 1) = evalElemAt oracle k m (idx + 1) := by
    unfold evalElemAt stepScalar
    apply evalScalarOp_congr
    · have hne : k.srcABase + (idx + 1) ≠ k.dstBase + idx := by omega
      exact Mem.read_write_ne m (k.dstBase + idx) (k.srcABase + (idx + 1)) _ hne
    · intro hrb
      have hne : k.srcBBase + (idx + 1) ≠ k.dstBase + idx := by
        have := hB0 hrb
        omega
      exact Mem.read_write_ne m (k.dstBase + idx) (k.srcBBase + (idx + 1)) _ hne
    · intro hrc
      have hne : k.srcCBase + (idx + 1) ≠ k.dstBase + idx := by
        have := hC0 hrc
        omega
      exact Mem.read_write_ne m (k.dstBase + idx) (k.srcCBase + (idx + 1)) _ hne
  show (stepScalar oracle k m (idx + 1)).write (k.dstBase + idx)
        (evalElemAt oracle k (stepScalar oracle k m (idx + 1)) idx) =
      (stepScalar oracle k m idx).write (k.dstBase + (idx + 1))
        (evalElemAt oracle k (stepScalar oracle k m idx) (idx + 1))
  rw [hElem0, hElem1]
  unfold stepScalar
  have hDstNe : k.dstBase + (idx + 1) ≠ k.dstBase + idx := by omega
  exact Mem.write_comm m (k.dstBase + (idx + 1)) (k.dstBase + idx) _ _ hDstNe

/-! ## Section 5: Safe-Aliasing Legality, 2-Lane Strip-Mining, & Full-Loop Equivalence -/

/-- Two contiguous slices `[base1, base1 + n)` and `[base2, base2 + n)` are completely disjoint. -/
def DisjointRange (base1 base2 n : Nat) : Prop :=
  base1 + n ≤ base2 ∨ base2 + n ≤ base1

/-- Decidable check for `DisjointRange`. -/
def disjointRangeBool (base1 base2 n : Nat) : Bool :=
  decide (base1 + n ≤ base2) || decide (base2 + n ≤ base1)

theorem disjointRangeBool_eq_true_iff (base1 base2 n : Nat) :
    disjointRangeBool base1 base2 n = true ↔ DisjointRange base1 base2 n := by
  simp [disjointRangeBool, DisjointRange]

/-- Exact aliasing legality between destination `dst` and source `src` over `n` contiguous
    elements: either completely disjoint OR exact same base (in-place element-wise update).
    Partial overlaps (`dst = src + 1`, etc.) are rejected. -/
def SafeAlias (dst src n : Nat) : Prop :=
  DisjointRange dst src n ∨ dst = src

/-- Decidable check for `SafeAlias`. -/
def safeAliasBool (dst src n : Nat) : Bool :=
  disjointRangeBool dst src n || decide (dst = src)

theorem safeAliasBool_eq_true_iff (dst src n : Nat) :
    safeAliasBool dst src n = true ↔ SafeAlias dst src n := by
  simp [safeAliasBool, SafeAlias, disjointRangeBool_eq_true_iff]

/-- Full loop legality: every active read operand stream satisfies `SafeAlias` with `dst`. -/
def KernelLegal (k : KernelLayout) (n : Nat) : Prop :=
  SafeAlias k.dstBase k.srcABase n ∧
  (k.op.readsB = true → SafeAlias k.dstBase k.srcBBase n) ∧
  (k.op.readsC = true → SafeAlias k.dstBase k.srcCBase n)

/-- Decidable legality check for `KernelLegal`. -/
def kernelLegalBool (k : KernelLayout) (n : Nat) : Bool :=
  safeAliasBool k.dstBase k.srcABase n &&
  (!k.op.readsB || safeAliasBool k.dstBase k.srcBBase n) &&
  (!k.op.readsC || safeAliasBool k.dstBase k.srcCBase n)

theorem kernelLegalBool_eq_true_iff (k : KernelLayout) (n : Nat) :
    kernelLegalBool k n = true ↔ KernelLegal k n := by
  unfold kernelLegalBool KernelLegal
  cases hB : k.op.readsB <;> cases hC : k.op.readsC <;>
    simp [safeAliasBool_eq_true_iff, and_assoc]

/-- `SafeAlias` over `n` implies `dst + i ≠ src + j` whenever `i < n`, `j < n`, and `i ≠ j`. -/
theorem safeAlias_ne_of_idx_ne {dst src n i j : Nat}
    (hSafe : SafeAlias dst src n) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    dst + i ≠ src + j := by
  rcases hSafe with hDisj | hEq
  · rcases hDisj with h1 | h2 <;> omega
  · omega

/-- `KernelLegal k n` implies `PairIndependent k idx` for every in-bounds pair `idx + 1 < n`. -/
theorem kernelLegal_implies_pairIndependent {k : KernelLayout} {n idx : Nat}
    (hLegal : KernelLegal k n) (hBound : idx + 1 < n) :
    PairIndependent k idx := by
  rcases hLegal with ⟨hA, hB, hC⟩
  have hi : idx < n := by omega
  have hij : idx ≠ idx + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := safeAlias_ne_of_idx_ne hA hi hBound hij
    omega
  · intro hrb
    have := safeAlias_ne_of_idx_ne (hB hrb) hi hBound hij
    omega
  · intro hrc
    have := safeAlias_ne_of_idx_ne (hC hrc) hi hBound hij
    omega

/-- Scalar reference loop executing `count` sequential iterations starting at `start`. -/
def execScalarFrom (oracle : ArithOracle) (k : KernelLayout) (start count : Nat) (m : Mem) : Mem :=
  match count with
  | 0 => m
  | c + 1 => execScalarFrom oracle k (start + 1) c (stepScalar oracle k m start)

/-- Full scalar reference loop over `[0, n)`. -/
def execScalarLoop (oracle : ArithOracle) (k : KernelLayout) (n : Nat) (m : Mem) : Mem :=
  execScalarFrom oracle k 0 n m

/-- ARM64 NEON 2-lane vector main loop executing `pairs` vector iterations (`2 * pairs` elements)
    starting at `start`. -/
def execNeonPairsFrom (oracle : ArithOracle) (k : KernelLayout) (start pairs : Nat) (m : Mem) : Mem :=
  match pairs with
  | 0 => m
  | p + 1 => execNeonPairsFrom oracle k (start + 2) p (stepNeon2d oracle k m start)

/-- Full ARM64 NEON strip-mined loop over `[0, n)`:
    `n / 2` contiguous 2-lane NEON iterations followed by the `n % 2` scalar tail. -/
def execNeonVecLoop (oracle : ArithOracle) (k : KernelLayout) (n : Nat) (m : Mem) : Mem :=
  let pairs := n / 2
  let mVec := execNeonPairsFrom oracle k 0 pairs m
  if n % 2 = 1 then stepScalar oracle k mVec (2 * pairs) else mVec

/-- Split lemma for `execScalarFrom` over `a + b` iterations. -/
theorem execScalarFrom_add (oracle : ArithOracle) (k : KernelLayout)
    (start a b : Nat) (m : Mem) :
    execScalarFrom oracle k start (a + b) m =
      execScalarFrom oracle k (start + a) b (execScalarFrom oracle k start a m) := by
  induction a generalizing start m with
  | zero =>
      simp [execScalarFrom]
  | succ a ih =>
      have hAssoc : a + 1 + b = (a + b) + 1 := by omega
      rw [hAssoc]
      simp only [execScalarFrom]
      rw [ih (start + 1) (stepScalar oracle k m start)]
      have hStart : start + 1 + a = start + (a + 1) := by omega
      rw [hStart]

/-- `pairs` NEON 2-lane iterations equal `2 * pairs` scalar iterations whenever every pair
    is within the legal range `n`. -/
theorem execNeonPairsFrom_eq_execScalarFrom (oracle : ArithOracle) (k : KernelLayout)
    (n : Nat) (hLegal : KernelLegal k n) :
    ∀ (pairs start : Nat) (m : Mem), start + 2 * pairs ≤ n →
      execNeonPairsFrom oracle k start pairs m =
        execScalarFrom oracle k start (2 * pairs) m := by
  intro pairs
  induction pairs with
  | zero =>
      intro start m _
      simp [execNeonPairsFrom, execScalarFrom]
  | succ p ih =>
      intro start m hBound
      simp only [execNeonPairsFrom]
      have hPairBound : start + 1 < n := by omega
      have hIndep : PairIndependent k start := kernelLegal_implies_pairIndependent hLegal hPairBound
      rw [stepNeon2d_eq_two_stepScalar oracle k m start hIndep]
      have hRestBound : start + 2 + 2 * p ≤ n := by omega
      rw [ih (start + 2) _ hRestBound]
      have hSplit : 2 * (p + 1) = 2 + 2 * p := by omega
      rw [hSplit, execScalarFrom_add]
      rfl

/-- **Main Full-Loop Equivalence Theorem**:
    For every `n : Nat`, every arithmetic oracle `oracle`, every `KernelLayout` satisfying
    `KernelLegal k n`, and every initial memory `m`, the ARM64 NEON 2-lane strip-mined loop
    (`n / 2` vector pairs + `n % 2` scalar tail) produces the EXACT same memory state as the
    scalar loop over `[0, n)`. -/
theorem execNeonVecLoop_eq_execScalarLoop (oracle : ArithOracle) (k : KernelLayout)
    (n : Nat) (m : Mem) (hLegal : KernelLegal k n) :
    execNeonVecLoop oracle k n m = execScalarLoop oracle k n m := by
  dsimp only [execNeonVecLoop, execScalarLoop]
  have hPairsBound : 0 + 2 * (n / 2) ≤ n := by omega
  rw [execNeonPairsFrom_eq_execScalarFrom oracle k n hLegal (n / 2) 0 m hPairsBound]
  by_cases hOdd : n % 2 = 1
  · simp only [hOdd, ↓reduceIte]
    have hDecomp : n = 2 * (n / 2) + 1 := by omega
    have hRhs : execScalarFrom oracle k 0 n m = execScalarFrom oracle k 0 (2 * (n / 2) + 1) m :=
      congrArg (fun c => execScalarFrom oracle k 0 c m) hDecomp
    rw [hRhs, execScalarFrom_add]
    simp [execScalarFrom]
  · simp only [hOdd, ↓reduceIte]
    have hEven : 2 * (n / 2) = n := by omega
    rw [hEven]

/-- Frame preservation of `execScalarFrom`: no address outside `[dstBase + start, dstBase + start + count)`
    is modified. -/
theorem execScalarFrom_frame (oracle : ArithOracle) (k : KernelLayout)
    (start count : Nat) (m : Mem) (addr : Nat)
    (hOut : addr < k.dstBase + start ∨ k.dstBase + start + count ≤ addr) :
    execScalarFrom oracle k start count m addr = m addr := by
  induction count generalizing start m with
  | zero =>
      rfl
  | succ c ih =>
      simp only [execScalarFrom]
      have hOutNext : addr < k.dstBase + (start + 1) ∨ k.dstBase + (start + 1) + c ≤ addr := by
        omega
      rw [ih (start + 1) (stepScalar oracle k m start) hOutNext]
      have hNe : addr ≠ k.dstBase + start := by omega
      exact Mem.read_write_ne m (k.dstBase + start) addr _ hNe

/-- **Frame Preservation Theorem for NEON 2-Lane Loop**:
    Every memory address outside `[dstBase, dstBase + n)` is strictly untouched. -/
theorem execNeonVecLoop_frame (oracle : ArithOracle) (k : KernelLayout)
    (n : Nat) (m : Mem) (hLegal : KernelLegal k n) (addr : Nat)
    (hOut : addr < k.dstBase ∨ k.dstBase + n ≤ addr) :
    execNeonVecLoop oracle k n m addr = m addr := by
  rw [execNeonVecLoop_eq_execScalarLoop oracle k n m hLegal]
  exact execScalarFrom_frame oracle k 0 n m addr (by simpa using hOut)

/-- Closed-form element specification for `execScalarFrom`: under `KernelLegal k n`,
    every element `i` in `[start, start + count)` receives `evalElemAt oracle k m i`
    computed from the INITIAL memory `m` (zero cross-iteration interference). -/
theorem execScalarFrom_elem_spec (oracle : ArithOracle) (k : KernelLayout)
    (n : Nat) (hLegal : KernelLegal k n) :
    ∀ (count start : Nat) (m : Mem) (i : Nat),
      start + count ≤ n → start ≤ i → i < start + count →
      execScalarFrom oracle k start count m (k.dstBase + i) = evalElemAt oracle k m i := by
  intro count
  induction count with
  | zero =>
      intro start m i _ hle hlt
      omega
  | succ c ih =>
      intro start m i hBound hle hlt
      simp only [execScalarFrom]
      by_cases hEq : i = start
      · subst hEq
        have hOut : k.dstBase + i < k.dstBase + (i + 1) ∨
            k.dstBase + (i + 1) + c ≤ k.dstBase + i := Or.inl (by omega)
        rw [execScalarFrom_frame oracle k (i + 1) c (stepScalar oracle k m i) (k.dstBase + i) hOut]
        exact Mem.read_write_self m (k.dstBase + i) _
      · have hBoundNext : (start + 1) + c ≤ n := by omega
        have hleNext : start + 1 ≤ i := by omega
        have hltNext : i < (start + 1) + c := by omega
        rw [ih (start + 1) (stepScalar oracle k m start) i hBoundNext hleNext hltNext]
        rcases hLegal with ⟨hA, hB, hC⟩
        have hStartLt : start < n := by omega
        have hILt : i < n := by omega
        have hNeIdx : start ≠ i := Ne.symm hEq
        unfold evalElemAt stepScalar
        apply evalScalarOp_congr
        · exact Mem.read_write_ne m (k.dstBase + start) (k.srcABase + i) _
            (Ne.symm (safeAlias_ne_of_idx_ne hA hStartLt hILt hNeIdx))
        · intro hrb
          exact Mem.read_write_ne m (k.dstBase + start) (k.srcBBase + i) _
            (Ne.symm (safeAlias_ne_of_idx_ne (hB hrb) hStartLt hILt hNeIdx))
        · intro hrc
          exact Mem.read_write_ne m (k.dstBase + start) (k.srcCBase + i) _
            (Ne.symm (safeAlias_ne_of_idx_ne (hC hrc) hStartLt hILt hNeIdx))

/-- **Exact Closed-Form Element-Wise Specification for NEON 2-Lane Execution**:
    For every `i < n`, the NEON 2-lane strip-mined loop writes the exact scalar value
    `evalElemAt oracle k m i` at `dstBase + i`. -/
theorem execNeonVecLoop_elem_spec (oracle : ArithOracle) (k : KernelLayout)
    (n : Nat) (m : Mem) (hLegal : KernelLegal k n) (i : Nat) (hi : i < n) :
    execNeonVecLoop oracle k n m (k.dstBase + i) = evalElemAt oracle k m i := by
  rw [execNeonVecLoop_eq_execScalarLoop oracle k n m hLegal]
  exact execScalarFrom_elem_spec oracle k n hLegal n 0 m i (by omega) (by omega) (by omega)

/-! ## Section 6: Strip-Mined Index Partition & Exact-Once `[0, n)` Coverage -/

/-- Exact list of element indices visited by `pairs` NEON 2-lane steps starting at `start`. -/
def vecPairIndicesFrom (start pairs : Nat) : List Nat :=
  match pairs with
  | 0 => []
  | p + 1 => start :: (start + 1) :: vecPairIndicesFrom (start + 2) p

/-- Complete strip-mined index trace of `execNeonVecLoop` over `[0, n)`. -/
def vecLoopIndices (n : Nat) : List Nat :=
  let pairs := n / 2
  vecPairIndicesFrom 0 pairs ++ (if n % 2 = 1 then [2 * pairs] else [])

/-- Helper: `List.range' start (2 * pairs)` equals `vecPairIndicesFrom start pairs`. -/
theorem vecPairIndicesFrom_eq_range' (pairs start : Nat) :
    vecPairIndicesFrom start pairs = List.range' start (2 * pairs) := by
  induction pairs generalizing start with
  | zero =>
      simp [vecPairIndicesFrom]
  | succ p ih =>
      have hTwo : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
      rw [hTwo]
      simp only [vecPairIndicesFrom, List.range']
      rw [ih (start + 2)]

/-- **Exact-Once Strip-Mining Coverage Theorem**:
    For every `n : Nat`, the indices visited by the ARM64 NEON 2-lane vector loop plus
    its scalar tail equal `List.range n` — complete `[0, n)` coverage, zero duplicates,
    zero skipped elements, and zero out-of-bounds accesses. -/
theorem vecLoopIndices_eq_range (n : Nat) :
    vecLoopIndices n = List.range n := by
  dsimp only [vecLoopIndices]
  rw [vecPairIndicesFrom_eq_range']
  rw [List.range'_eq_map_range]
  simp only [Nat.zero_add, List.map_id']
  by_cases hOdd : n % 2 = 1
  · simp only [hOdd, ↓reduceIte]
    have hDecomp : n = 2 * (n / 2) + 1 := by omega
    have hRhs : List.range n = List.range (2 * (n / 2) + 1) := congrArg List.range hDecomp
    rw [hRhs, List.range_succ]
  · simp only [hOdd, ↓reduceIte, List.append_nil]
    have hEven : 2 * (n / 2) = n := by omega
    rw [hEven]

theorem vecLoopIndices_length (n : Nat) :
    (vecLoopIndices n).length = n := by
  rw [vecLoopIndices_eq_range, List.length_range]

theorem vecLoopIndices_mem_iff (n i : Nat) :
    i ∈ vecLoopIndices n ↔ i < n := by
  rw [vecLoopIndices_eq_range, List.mem_range]

/-! ## Section 7: Fail-Closed Compiler Legality Gate (`@cryptosafe`, `#secret`, & FMA Policy) -/

/-- Compiler flags and hardware capability context controlling ARM64 NEON 2-lane lowering. -/
structure NeonGateConfig where
  /-- Function carries `@cryptosafe` attribute (must skip vectorization verbatim). -/
  cryptosafe     : Bool
  /-- Loop IR contains `#secret`-tainted values (must skip vectorization verbatim). -/
  hasSecretTaint : Bool
  /-- Target CPU advertises ARM64 AdvSIMD/NEON + FMA (`NEON_FMA_MASK`). -/
  hasNeonFeature : Bool
  /-- Source loop is stride-1 contiguous. -/
  unitStride     : Bool
  /-- Function opted into `@approx` floating-point semantics. -/
  allowApprox    : Bool
  /-- Compiler flag `-ffp-contract=fast` is enabled. -/
  fpContractFast : Bool
  deriving DecidableEq, Repr

/-- Does the requested lowering contract a separate `FMUL + FADD` into `FMLA.2D`? -/
def requestsFmaContraction (srcOp loweredOp : NeonElemOp) : Bool :=
  match srcOp, loweredOp with
  | .nonContractMulAdd2d, .fmla2d => true
  | _, _ => false

/-- Fail-closed rejection reasons mirroring `arm64_opt_neon_vec.zed` and `arm64_neon_f64x2.zed`. -/
inductive NeonGateDecision where
  | accepted
  | rejectedCryptosafeOrSecret
  | rejectedMissingNeonFeature
  | rejectedNonUnitStride
  | rejectedAliasingHazard
  | rejectedStrictFpContraction
  | rejectedOpMismatch
  deriving DecidableEq, Repr

/-- Fail-closed ARM64 NEON 2-lane vectorization gate.
    Only accepts when:
    1. Neither `@cryptosafe` nor `#secret` taint is present,
    2. Hardware supports NEON (`hasNeonFeature = true`),
    3. Loop is stride-1 contiguous (`unitStride = true`),
    4. `kernelLegalBool k n = true` (no aliasing hazard),
    5. Either `loweredOp = k.op` (bit-exact lowering) OR FMA contraction is explicitly
       authorized by BOTH `allowApprox = true` AND `fpContractFast = true`. -/
def neonVecGate (cfg : NeonGateConfig) (k : KernelLayout) (loweredOp : NeonElemOp) (n : Nat) :
    NeonGateDecision :=
  if cfg.cryptosafe || cfg.hasSecretTaint then
    .rejectedCryptosafeOrSecret
  else if !cfg.hasNeonFeature then
    .rejectedMissingNeonFeature
  else if !cfg.unitStride then
    .rejectedNonUnitStride
  else if !kernelLegalBool k n then
    .rejectedAliasingHazard
  else if loweredOp == k.op then
    .accepted
  else if requestsFmaContraction k.op loweredOp then
    if cfg.allowApprox && cfg.fpContractFast then .accepted
    else .rejectedStrictFpContraction
  else
    .rejectedOpMismatch

/-- Execute the gated ARM64 NEON 2-lane vectorization pass: uses NEON 2-lane execution when
    `neonVecGate` accepts, and falls back to scalar execution verbatim otherwise. -/
def runNeonVecPass (oracle : ArithOracle) (cfg : NeonGateConfig)
    (k : KernelLayout) (loweredOp : NeonElemOp) (n : Nat) (m : Mem) : Mem :=
  match neonVecGate cfg k loweredOp n with
  | .accepted => execNeonVecLoop oracle { k with op := loweredOp } n m
  | _         => execScalarLoop oracle k n m

/-- `@cryptosafe` or `#secret` taint ALWAYS forces fail-closed rejection (never vectorizes). -/
theorem neonVecGate_cryptosafe_always_rejects (cfg : NeonGateConfig)
    (k : KernelLayout) (loweredOp : NeonElemOp) (n : Nat)
    (hCs : cfg.cryptosafe = true ∨ cfg.hasSecretTaint = true) :
    neonVecGate cfg k loweredOp n = .rejectedCryptosafeOrSecret := by
  unfold neonVecGate
  rcases hCs with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Under strict IEEE-754 mode (`allowApprox = false` OR `fpContractFast = false`),
    `neonVecGate` NEVER permits contracting `nonContractMulAdd2d` into `fmla2d`. -/
theorem neonVecGate_forbids_strict_fma_contraction (cfg : NeonGateConfig)
    (k : KernelLayout) (n : Nat)
    (hSrc : k.op = .nonContractMulAdd2d)
    (hStrict : cfg.allowApprox = false ∨ cfg.fpContractFast = false) :
    neonVecGate cfg k .fmla2d n ≠ .accepted := by
  have hStrictAnd : (cfg.allowApprox && cfg.fpContractFast) = false := by
    rcases hStrict with hA | hF
    · simp [hA]
    · simp [hF]
  unfold neonVecGate
  rw [hSrc]
  simp only [requestsFmaContraction, hStrictAnd, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  cases cfg.cryptosafe <;> cases cfg.hasSecretTaint <;> cases cfg.hasNeonFeature <;>
    cases cfg.unitStride <;> cases kernelLegalBool k n <;> simp

/-- **Strict-Mode Gated Pass Soundness Theorem**:
    Whenever strict IEEE-754 bit-exactness is active (`allowApprox = false` or
    `fpContractFast = false`), `runNeonVecPass` ALWAYS produces the exact same memory state
    as `execScalarLoop` — for EVERY kernel, EVERY length `n`, EVERY hardware/aliasing
    configuration, and EVERY attempted `loweredOp`. -/
theorem runNeonVecPass_strict_sound (oracle : ArithOracle) (cfg : NeonGateConfig)
    (k : KernelLayout) (loweredOp : NeonElemOp) (n : Nat) (m : Mem)
    (hStrict : cfg.allowApprox = false ∨ cfg.fpContractFast = false) :
    runNeonVecPass oracle cfg k loweredOp n m = execScalarLoop oracle k n m := by
  unfold runNeonVecPass
  cases hDec : neonVecGate cfg k loweredOp n with
  | accepted =>
      unfold neonVecGate at hDec
      by_cases hCs : (cfg.cryptosafe || cfg.hasSecretTaint) = true
      · simp [hCs] at hDec
      · by_cases hFeat : cfg.hasNeonFeature = false
        · simp [hCs, hFeat] at hDec
        · by_cases hStride : cfg.unitStride = false
          · simp [hCs, hFeat, hStride] at hDec
          · by_cases hLeg : kernelLegalBool k n = false
            · simp [hCs, hFeat, hStride, hLeg] at hDec
            · have hLegTrue : kernelLegalBool k n = true := by
                cases h : kernelLegalBool k n <;> simp_all
              have hLegal : KernelLegal k n := (kernelLegalBool_eq_true_iff k n).mp hLegTrue
              by_cases hOpEq : (loweredOp == k.op) = true
              · have hEq : loweredOp = k.op := eq_of_beq hOpEq
                subst hEq
                exact execNeonVecLoop_eq_execScalarLoop oracle k n m hLegal
              · have hStrictAnd : (cfg.allowApprox && cfg.fpContractFast) = false := by
                  rcases hStrict with hA | hF
                  · simp [hA]
                  · simp [hF]
                have hCsF : (cfg.cryptosafe || cfg.hasSecretTaint) = false := by
                  cases h : (cfg.cryptosafe || cfg.hasSecretTaint) <;> simp_all
                have hFeatT : cfg.hasNeonFeature = true := by
                  cases h : cfg.hasNeonFeature <;> simp_all
                have hStrideT : cfg.unitStride = true := by
                  cases h : cfg.unitStride <;> simp_all
                have hOpNe : (loweredOp == k.op) = false := by
                  cases h : (loweredOp == k.op) <;> simp_all
                simp only [hCsF, hFeatT, hStrideT, hLegTrue, hOpNe, hStrictAnd,
                  Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDec
                cases hReq : requestsFmaContraction k.op loweredOp <;> simp [hReq] at hDec
  | rejectedCryptosafeOrSecret => rfl
  | rejectedMissingNeonFeature => rfl
  | rejectedNonUnitStride => rfl
  | rejectedAliasingHazard => rfl
  | rejectedStrictFpContraction => rfl
  | rejectedOpMismatch => rfl

/-! ## Section 8: Constructive Negative-Control Counterexamples (Kernel-Checked) -/

/-- Exact 64-bit bitvector wrap-around oracle used for concrete executable tests. -/
def bitvecOracle : ArithOracle where
  fadd x y     := x + y
  fsub x y     := x - y
  fmul x y     := x * y
  fma  acc a b := acc + a * b
  iadd x y     := x + y

/-- Helper to build a finite-support `Mem` from a list of `(addr, val)` pairs. -/
def memOfList (entries : List (Nat × Val64)) : Mem :=
  entries.foldr (fun (a, v) acc => acc.write a v) (fun _ => 0#64)

/-- **Negative Control 1 (Loop-Carried Aliasing Hazard: `dst = src + 1`)**:
    When `a[i + 1] = a[i] + b[i]` (`dstBase = 1`, `srcABase = 0`, `srcBBase = 10`, `n = 2`),
    the scalar loop computes `a[1] = a[0] + b[0] = 1 + 10 = 11` and then
    `a[2] = a[1] + b[1] = 11 + 20 = 31`, whereas 2-lane NEON loads `(a[0], a[1]) = (1, 5)`
    before storing, producing `a[2] = 5 + 20 = 25 ≠ 31`.
    Proves the `SafeAlias` / `PairIndependent` precondition is strictly necessary. -/
theorem neg_ctrl_1_loop_carried_alias_breaks_equiv :
    let k : KernelLayout :=
      { op := .iadd2d, dstBase := 1, srcABase := 0, srcBBase := 10, srcCBase := 0 }
    let m0 := memOfList [(0, 1#64), (1, 5#64), (2, 0#64), (10, 10#64), (11, 20#64)]
    kernelLegalBool k 2 = false ∧
    execNeonVecLoop bitvecOracle k 2 m0 2 ≠ execScalarLoop bitvecOracle k 2 m0 2 := by
  decide

/-- **Negative Control 2 (Missing Scalar Tail on Odd Trip Count `n = 3`)**:
    Omitting the `n % 2` scalar tail leaves element `2` stale (`0#64`) while scalar execution
    computes `30#64 + 3#64 = 33#64`. Proves the `n % 2` scalar tail is strictly necessary. -/
theorem neg_ctrl_2_missing_tail_breaks_odd_trip_count :
    let k : KernelLayout :=
      { op := .iadd2d, dstBase := 20, srcABase := 0, srcBBase := 10, srcCBase := 0 }
    let m0 := memOfList [(0, 10#64), (1, 20#64), (2, 30#64), (10, 1#64), (11, 2#64), (12, 3#64)]
    let mNoTail := execNeonPairsFrom bitvecOracle k 0 (3 / 2) m0
    mNoTail 22 ≠ execScalarLoop bitvecOracle k 3 m0 22 := by
  decide

/-- Scalar loop with arbitrary stride `s` (for Negative Control 3). -/
def execStridedScalar (oracle : ArithOracle) (k : KernelLayout) (stride n : Nat) (m : Mem) : Mem :=
  let rec go (i : Nat) (rem : Nat) (cur : Mem) : Mem :=
    match rem with
    | 0 => cur
    | r + 1 => go (i + stride) r (stepScalar oracle k cur i)
  go 0 n m

/-- **Negative Control 3 (Non-Unit Stride `stride = 2` Vectorized as Contiguous `.2D`)**:
    Vectorizing a stride-2 loop (`dst[0], dst[2]`) with contiguous `LD1.2D`/`ST1.2D`
    clobbers `dst[1]` (`21`) and leaves `dst[2]` (`22`) stale.
    Proves the unit-stride contiguity precondition is strictly necessary. -/
theorem neg_ctrl_3_non_unit_stride_clobbers_adjacent :
    let k : KernelLayout :=
      { op := .iadd2d, dstBase := 20, srcABase := 0, srcBBase := 10, srcCBase := 0 }
    let m0 := memOfList
      [(0, 1#64), (1, 99#64), (2, 2#64), (10, 10#64), (11, 88#64), (12, 20#64), (21, 777#64)]
    execNeonVecLoop bitvecOracle k 2 m0 21 ≠ execStridedScalar bitvecOracle k 2 2 m0 21 := by
  decide

/-- Concrete IEEE-754 binary64 cancellation bit-patterns:
    - `onePlusEps`  = `1 + 2^-52` = `0x3FF0000000000001`
    - `oneMinusEps` = `1 - 2^-52` = `0x3FEFFFFFFFFFFFFE`
    - `negOne`      = `-1.0`      = `0xBFF0000000000000`
    - `posZero`     = `+0.0`      = `0x0000000000000000`
    - `negTwoPowNeg104` = `-2^-104` = `0xB970000000000000`
    Exact product `(1 + 2^-52)(1 - 2^-52) = 1 - 2^-104`:
    - Unfused `fmul` rounds `1 - 2^-104` to `1.0`, then `fadd (-1.0) 1.0 = +0.0`.
    - Fused `fma` computes `rn(-1.0 + (1 - 2^-104)) = -2^-104 ≠ +0.0`. -/
def f64OnePlusEps      : Val64 := 0x3FF0000000000001#64
def f64OneMinusEps     : Val64 := 0x3FEFFFFFFFFFFFFE#64
def f64PosOne          : Val64 := 0x3FF0000000000000#64
def f64NegOne          : Val64 := 0xBFF0000000000000#64
def f64PosZero         : Val64 := 0x0000000000000000#64
def f64NegTwoPowNeg104 : Val64 := 0xB970000000000000#64

/-- Concrete IEEE-754 oracle exhibiting the exact `(1 + 2^-52)(1 - 2^-52) - 1` cancellation split. -/
def ieeeCancellationOracle : ArithOracle where
  fadd acc p :=
    if acc == f64NegOne && p == f64PosOne then f64PosZero else acc + p
  fsub x y := x - y
  fmul a b :=
    if a == f64OnePlusEps && b == f64OneMinusEps then f64PosOne else a * b
  fma acc a b :=
    if acc == f64NegOne && a == f64OnePlusEps && b == f64OneMinusEps then
      f64NegTwoPowNeg104
    else
      acc + a * b
  iadd x y := x + y

/-- **Negative Control 4 (Unauthorized FMA Contraction Breaks Strict IEEE-754 Bit-Exactness)**:
    Contracting `FMUL.2D + FADD.2D` (`nonContractMulAdd2d`) into `FMLA.2D` (`fmla2d`) produces
    `-2^-104` (`0xB970000000000000`) instead of `+0.0` (`0x0000000000000000`), while the
    strict-mode gate rejects contraction and preserves bit-exact `+0.0`. -/
theorem neg_ctrl_4_unauthorized_fma_contraction_diverges :
    let kSrc : KernelLayout :=
      { op := .nonContractMulAdd2d, dstBase := 30, srcABase := 0, srcBBase := 10, srcCBase := 20 }
    let kFma : KernelLayout := { kSrc with op := .fmla2d }
    let strictCfg : NeonGateConfig :=
      { cryptosafe := false, hasSecretTaint := false, hasNeonFeature := true,
        unitStride := true, allowApprox := false, fpContractFast := true }
    let m0 := memOfList
      [(0, f64OnePlusEps), (1, f64OnePlusEps),
       (10, f64OneMinusEps), (11, f64OneMinusEps),
       (20, f64NegOne), (21, f64NegOne)]
    execNeonVecLoop ieeeCancellationOracle kFma 2 m0 30 = f64NegTwoPowNeg104 ∧
    execScalarLoop ieeeCancellationOracle kSrc 2 m0 30 = f64PosZero ∧
    execNeonVecLoop ieeeCancellationOracle kFma 2 m0 30 ≠
      execScalarLoop ieeeCancellationOracle kSrc 2 m0 30 ∧
    neonVecGate strictCfg kSrc .fmla2d 2 = .rejectedStrictFpContraction ∧
    runNeonVecPass ieeeCancellationOracle strictCfg kSrc .fmla2d 2 m0 30 = f64PosZero := by
  decide

/-- **Negative Control 5 (`@cryptosafe` & `#secret` Fail-Closed Rejection)**:
    Even on a completely legal stride-1 disjoint loop, setting `cryptosafe = true` or
    `hasSecretTaint = true` forces `.rejectedCryptosafeOrSecret`. -/
theorem neg_ctrl_5_cryptosafe_and_secret_rejected :
    let k : KernelLayout :=
      { op := .fadd2d, dstBase := 20, srcABase := 0, srcBBase := 10, srcCBase := 0 }
    let cfgCs : NeonGateConfig :=
      { cryptosafe := true, hasSecretTaint := false, hasNeonFeature := true,
        unitStride := true, allowApprox := true, fpContractFast := true }
    let cfgSec : NeonGateConfig :=
      { cryptosafe := false, hasSecretTaint := true, hasNeonFeature := true,
        unitStride := true, allowApprox := true, fpContractFast := true }
    neonVecGate cfgCs k .fadd2d 4 = .rejectedCryptosafeOrSecret ∧
    neonVecGate cfgSec k .fadd2d 4 = .rejectedCryptosafeOrSecret := by
  decide

/-! ## Section 9: Master Composition Theorem & Concrete Edge-Case Witnesses (`n = 0..5`) -/

/-- **Master Soundness Theorem (`arm64_neon_2lane_vec_sound`)**:
    Combines all five pillars of ARM64 NEON 2-lane vectorization soundness:
    1. Exact register-level lane-wise equivalence for every `NeonElemOp` and lane `k : Fin 2`,
    2. Exact full-memory equivalence between 2-lane strip-mined NEON and scalar execution,
    3. Exact closed-form element specification for every `i < n`,
    4. Exact frame preservation for every address outside `[dstBase, dstBase + n)`,
    5. Exact-once `[0, n)` index coverage (`vecLoopIndices n = List.range n`). -/
theorem arm64_neon_2lane_vec_sound (oracle : ArithOracle) (k : KernelLayout)
    (n : Nat) (m : Mem) (hLegal : KernelLegal k n) :
    (∀ va vb vc (lane : Fin 2),
      (evalNeon2dOp oracle k.op va vb vc).lane lane =
        evalScalarOp oracle k.op (va.lane lane) (vb.lane lane) (vc.lane lane)) ∧
    execNeonVecLoop oracle k n m = execScalarLoop oracle k n m ∧
    (∀ i, i < n → execNeonVecLoop oracle k n m (k.dstBase + i) = evalElemAt oracle k m i) ∧
    (∀ addr, (addr < k.dstBase ∨ k.dstBase + n ≤ addr) →
      execNeonVecLoop oracle k n m addr = m addr) ∧
    vecLoopIndices n = List.range n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro va vb vc lane
    exact evalNeon2dOp_lane_eq oracle k.op va vb vc lane
  · exact execNeonVecLoop_eq_execScalarLoop oracle k n m hLegal
  · intro i hi
    exact execNeonVecLoop_elem_spec oracle k n m hLegal i hi
  · intro addr hOut
    exact execNeonVecLoop_frame oracle k n m hLegal addr hOut
  · exact vecLoopIndices_eq_range n

/-- Concrete kernel-checked witnesses for `n = 0, 1, 2, 3, 4, 5` covering separate-output
    `FADD.2D`, `FSUB.2D`, `FMUL.2D`, `ADD.2D`, `scaleFmul2d`, in-place `FMLA.2D`, and
    in-place `axpyFma2d` (`dstBase = srcCBase`). -/
theorem concrete_edge_witnesses_n0_to_n5 :
    let m0 := memOfList
      [(0, 2#64), (1, 3#64), (2, 5#64), (3, 7#64), (4, 11#64),
       (10, 13#64), (11, 17#64), (12, 19#64), (13, 23#64), (14, 29#64),
       (20, 100#64), (21, 200#64), (22, 300#64), (23, 400#64), (24, 500#64)]
    let kAdd   : KernelLayout := { op := .iadd2d, dstBase := 30, srcABase := 0, srcBBase := 10, srcCBase := 0 }
    let kScale : KernelLayout := { op := .scaleFmul2d 3#64, dstBase := 30, srcABase := 0, srcBBase := 0, srcCBase := 0 }
    let kFmla  : KernelLayout := { op := .fmla2d, dstBase := 20, srcABase := 0, srcBBase := 10, srcCBase := 20 }
    let kAxpy  : KernelLayout := { op := .axpyFma2d 4#64, dstBase := 20, srcABase := 0, srcBBase := 0, srcCBase := 20 }
    (∀ i ∈ [0, 1, 2, 3, 4],
      execNeonVecLoop bitvecOracle kAdd 0 m0 (30 + i) = execScalarLoop bitvecOracle kAdd 0 m0 (30 + i)) ∧
    (∀ i ∈ [0, 1, 2, 3, 4],
      execNeonVecLoop bitvecOracle kAdd 1 m0 (30 + i) = execScalarLoop bitvecOracle kAdd 1 m0 (30 + i)) ∧
    (∀ i ∈ [0, 1, 2, 3, 4],
      execNeonVecLoop bitvecOracle kScale 2 m0 (30 + i) = execScalarLoop bitvecOracle kScale 2 m0 (30 + i)) ∧
    (∀ i ∈ [0, 1, 2, 3, 4],
      execNeonVecLoop bitvecOracle kFmla 3 m0 (20 + i) = execScalarLoop bitvecOracle kFmla 3 m0 (20 + i)) ∧
    (∀ i ∈ [0, 1, 2, 3, 4],
      execNeonVecLoop bitvecOracle kAxpy 4 m0 (20 + i) = execScalarLoop bitvecOracle kAxpy 4 m0 (20 + i)) ∧
    (∀ i ∈ [0, 1, 2, 3, 4],
      execNeonVecLoop bitvecOracle kFmla 5 m0 (20 + i) = execScalarLoop bitvecOracle kFmla 5 m0 (20 + i)) ∧
    vecLoopIndices 0 = [] ∧
    vecLoopIndices 1 = [0] ∧
    vecLoopIndices 2 = [0, 1] ∧
    vecLoopIndices 3 = [0, 1, 2] ∧
    vecLoopIndices 4 = [0, 1, 2, 3] ∧
    vecLoopIndices 5 = [0, 1, 2, 3, 4] := by
  decide

end ZedVerify.Arm64NeonFmaVecSound
