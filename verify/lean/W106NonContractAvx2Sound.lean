/-
  Wave 106 — Zero-Trust Lean 4.36 Formal Proof (`w106_56_W106NonContractAvx2Sound`)
  Repository: ZedPL/zedc — Module: verify/lean/W106NonContractAvx2Sound.lean
  Proves lane-wise and whole-loop bit-exact IEEE-754 non-contracting equivalence
  (`vmulpd` followed by `vaddpd`, strictly forbidding FMA contraction) between
  scalar `f64` inner loops (`mulsd` + `addsd`), 4-wide AVX2 (`vmulpd` + `vaddpd`),
  2-wide SSE2 (`mulpd` + `addpd`), and hybrid AVX2+SSE2+scalar epilogue loops.
  Includes an executable IEEE-754 binary64 RNE arithmetic model proving
  constructively that FMA contraction (`vfmadd213pd`) breaks equivalence.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W106NonContractAvx2Sound.lean
-/
namespace ZedVerify.W106NonContractAvx2Sound

/-! ## Section 1: IEEE-754 Binary64 Model & Double-Rounding vs FMA Separation -/
abbrev F64Bits := UInt64

/-- Abstract bit-exact IEEE-754 scalar ALU (`addsd`, `mulsd`, `vfmadd213sd`).
    Makes NO associativity, commutativity, or FMA-contraction assumptions. -/
structure F64Alu where
  fadd : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits
  ffma : F64Bits → F64Bits → F64Bits → F64Bits
structure Dyadic where
  mant : Int
  exp  : Int
  deriving DecidableEq, Repr
def Dyadic.add (x y : Dyadic) : Dyadic :=
  if x.exp ≤ y.exp then ⟨x.mant + y.mant * Int.ofNat (2 ^ (y.exp - x.exp).toNat), x.exp⟩
  else ⟨x.mant * Int.ofNat (2 ^ (x.exp - y.exp).toNat) + y.mant, y.exp⟩
def Dyadic.mul (x y : Dyadic) : Dyadic := ⟨x.mant * y.mant, x.exp + y.exp⟩
inductive F64Val where
  | zero (neg : Bool) | inf (neg : Bool) | nan | finite (neg : Bool) (d : Dyadic)
  deriving DecidableEq, Repr
def posZeroBits : F64Bits := 0x0000000000000000
def negZeroBits : F64Bits := 0x8000000000000000
def posInfBits  : F64Bits := 0x7ff0000000000000
def negInfBits  : F64Bits := 0xfff0000000000000
def canonQNaN   : F64Bits := 0x7ff8000000000000
def encodeZero (neg : Bool) : F64Bits := if neg then negZeroBits else posZeroBits
def encodeInf  (neg : Bool) : F64Bits := if neg then negInfBits else posInfBits
def decodeF64 (b : F64Bits) : F64Val :=
  let neg := (b >>> 63) != 0
  let exp := ((b >>> 52) &&& 0x7ff).toNat
  let frac := (b &&& 0xfffffffffffff).toNat
  if exp == 2047 then if frac == 0 then .inf neg else .nan
  else if exp == 0 then
    if frac == 0 then .zero neg
    else .finite neg ⟨if neg then -(Int.ofNat frac) else Int.ofNat frac, -1074⟩
  else
    let sig := (2 ^ 52) + frac
    .finite neg ⟨if neg then -(Int.ofNat sig) else Int.ofNat sig, Int.ofNat exp - 1075⟩
def packF64 (neg : Bool) (sig : Nat) (exp : Int) : F64Bits :=
  if sig == 0 then encodeZero neg
  else if exp > 971 then encodeInf neg
  else
    let sbit : F64Bits := if neg then ((1 : F64Bits) <<< 63) else 0
    if exp == -1074 && sig < 2 ^ 52 then sbit ||| UInt64.ofNat sig
    else sbit ||| (UInt64.ofNat (exp + 1075).toNat <<< 52) ||| UInt64.ofNat (sig - 2 ^ 52)
def roundShiftRNE (m k : Nat) : Nat :=
  if k == 0 then m
  else
    let q := m / (2 ^ k); let r := m % (2 ^ k); let half := 2 ^ (k - 1)
    if r > half then q + 1 else if r < half then q else if q % 2 == 1 then q + 1 else q
def roundDyadicRNE (d : Dyadic) (zeroSign : Bool := false) : F64Bits :=
  if d.mant == 0 then encodeZero zeroSign
  else
    let neg := d.mant < 0; let m := d.mant.natAbs
    let targetExp : Int := max (d.exp + Int.ofNat (Nat.log2 m) - 52) (-1074)
    let (rSig, fExp) : Nat × Int :=
      if d.exp ≥ targetExp then (m * (2 ^ (d.exp - targetExp).toNat), targetExp)
      else
        let rs := roundShiftRNE m (targetExp - d.exp).toNat
        if rs == 2 ^ 53 then (2 ^ 52, targetExp + 1) else (rs, targetExp)
    packF64 neg rSig fExp
def ieeeAdd (a b : F64Bits) : F64Bits :=
  match decodeF64 a, decodeF64 b with
  | .nan, _ | _, .nan => canonQNaN
  | .inf sa, .inf sb => if sa == sb then encodeInf sa else canonQNaN
  | .inf sa, _ => encodeInf sa
  | _, .inf sb => encodeInf sb
  | .zero sa, .zero sb => encodeZero (sa && sb)
  | .zero _, .finite _ _ => b
  | .finite _ _, .zero _ => a
  | .finite _ da, .finite _ db => roundDyadicRNE (Dyadic.add da db) false
def ieeeMul (a b : F64Bits) : F64Bits :=
  match decodeF64 a, decodeF64 b with
  | .nan, _ | _, .nan | .inf _, .zero _ | .zero _, .inf _ => canonQNaN
  | .inf sa, .inf sb | .inf sa, .finite sb _ | .finite sa _, .inf sb => encodeInf (sa != sb)
  | .zero sa, .zero sb | .zero sa, .finite sb _ | .finite sa _, .zero sb => encodeZero (sa != sb)
  | .finite sa da, .finite sb db => roundDyadicRNE (Dyadic.mul da db) (sa != sb)

/-- Single-rounding IEEE-754 binary64 fused multiply-add `round(a * b + c)`. -/
def ieeeFma (a b c : F64Bits) : F64Bits :=
  match decodeF64 a, decodeF64 b, decodeF64 c with
  | .nan, _, _ | _, .nan, _ | _, _, .nan => canonQNaN
  | .inf _, .zero _, _ | .zero _, .inf _, _ => canonQNaN
  | .inf sa, .inf sb, .inf sc | .inf sa, .finite sb _, .inf sc
  | .finite sa _, .inf sb, .inf sc => if (sa != sb) == sc then encodeInf sc else canonQNaN
  | .inf sa, .inf sb, _ | .inf sa, .finite sb _, _ | .finite sa _, .inf sb, _ =>
      encodeInf (sa != sb)
  | _, _, .inf sc => encodeInf sc
  | .zero sa, .zero sb, .zero sc | .zero sa, .finite sb _, .zero sc
  | .finite sa _, .zero sb, .zero sc => encodeZero ((sa != sb) && sc)
  | .zero _, _, .finite _ _ | _, .zero _, .finite _ _ => c
  | .finite sa da, .finite sb db, .zero sc =>
      let prod := Dyadic.mul da db
      if prod.mant == 0 then encodeZero ((sa != sb) && sc) else roundDyadicRNE prod (sa != sb)
  | .finite _ da, .finite _ db, .finite _ dc =>
      roundDyadicRNE (Dyadic.add (Dyadic.mul da db) dc) false
def concreteF64Alu : F64Alu := { fadd := ieeeAdd, fmul := ieeeMul, ffma := ieeeFma }

/-- Catastrophic cancellation witness: `a = b = 1 + 2^-52`, `c = -(1 + 2^-51)`.
    Unfused `round(round(a*b) + c) = +0.0`, while FMA `round(a*b + c) = 2^-104`. -/
def witnessA : F64Bits := 0x3ff0000000000001
def witnessB : F64Bits := 0x3ff0000000000001
def witnessC : F64Bits := 0xbff0000000000002
def twoPowNeg104Bits : F64Bits := 0x3970000000000000
theorem concrete_unfused_witness :
    concreteF64Alu.fadd (concreteF64Alu.fmul witnessA witnessB) witnessC = posZeroBits := by decide
theorem concrete_fma_witness :
    concreteF64Alu.ffma witnessA witnessB witnessC = twoPowNeg104Bits := by decide
theorem concrete_fma_diverges_from_unfused :
    concreteF64Alu.ffma witnessA witnessB witnessC ≠
      concreteF64Alu.fadd (concreteF64Alu.fmul witnessA witnessB) witnessC := by decide

/-! ## Section 2: 4-Wide AVX2 (`Ymm4`) & 2-Wide SSE2 (`Xmm2`) Vector Semantics -/
structure Ymm4 where
  l0 : F64Bits
  l1 : F64Bits
  l2 : F64Bits
  l3 : F64Bits
  deriving DecidableEq, Repr
structure Xmm2 where
  l0 : F64Bits
  l1 : F64Bits
  deriving DecidableEq, Repr
def Ymm4.zero : Ymm4 := ⟨0, 0, 0, 0⟩
def Xmm2.zero : Xmm2 := ⟨0, 0⟩
def Ymm4.lo (v : Ymm4) : Xmm2 := ⟨v.l0, v.l1⟩
def Ymm4.hi (v : Ymm4) : Xmm2 := ⟨v.l2, v.l3⟩
def Ymm4.ofHalves (lo hi : Xmm2) : Ymm4 := ⟨lo.l0, lo.l1, hi.l0, hi.l1⟩
def Ymm4.lane (v : Ymm4) : Fin 4 → F64Bits
  | ⟨0, _⟩ => v.l0 | ⟨1, _⟩ => v.l1 | ⟨2, _⟩ => v.l2 | ⟨3, _⟩ => v.l3
def Xmm2.lane (v : Xmm2) : Fin 2 → F64Bits
  | ⟨0, _⟩ => v.l0 | ⟨1, _⟩ => v.l1
def vmulpd4 (alu : F64Alu) (x y : Ymm4) : Ymm4 :=
  ⟨alu.fmul x.l0 y.l0, alu.fmul x.l1 y.l1, alu.fmul x.l2 y.l2, alu.fmul x.l3 y.l3⟩
def vaddpd4 (alu : F64Alu) (x y : Ymm4) : Ymm4 :=
  ⟨alu.fadd x.l0 y.l0, alu.fadd x.l1 y.l1, alu.fadd x.l2 y.l2, alu.fadd x.l3 y.l3⟩
def vfmadd213pd4 (alu : F64Alu) (a b c : Ymm4) : Ymm4 :=
  ⟨alu.ffma a.l0 b.l0 c.l0, alu.ffma a.l1 b.l1 c.l1,
   alu.ffma a.l2 b.l2 c.l2, alu.ffma a.l3 b.l3 c.l3⟩
def mulpd2 (alu : F64Alu) (x y : Xmm2) : Xmm2 := ⟨alu.fmul x.l0 y.l0, alu.fmul x.l1 y.l1⟩
def addpd2 (alu : F64Alu) (x y : Xmm2) : Xmm2 := ⟨alu.fadd x.l0 y.l0, alu.fadd x.l1 y.l1⟩
def vfmadd213pd2 (alu : F64Alu) (a b c : Xmm2) : Xmm2 :=
  ⟨alu.ffma a.l0 b.l0 c.l0, alu.ffma a.l1 b.l1 c.l1⟩
inductive ContractMode where | strictNonContract | fmaContract deriving DecidableEq, Repr
def lowerAvx2MulAdd (alu : F64Alu) (m : ContractMode) (a b c : Ymm4) : Ymm4 :=
  match m with | .strictNonContract => vaddpd4 alu (vmulpd4 alu a b) c
               | .fmaContract => vfmadd213pd4 alu a b c
def lowerSse2MulAdd (alu : F64Alu) (m : ContractMode) (a b c : Xmm2) : Xmm2 :=
  match m with | .strictNonContract => addpd2 alu (mulpd2 alu a b) c
               | .fmaContract => vfmadd213pd2 alu a b c
theorem avx2_noncontract_lane_exact (alu : F64Alu) (a b c : Ymm4) (k : Fin 4) :
    (lowerAvx2MulAdd alu .strictNonContract a b c).lane k =
      alu.fadd (alu.fmul (a.lane k) (b.lane k)) (c.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
theorem sse2_noncontract_lane_exact (alu : F64Alu) (a b c : Xmm2) (k : Fin 2) :
    (lowerSse2MulAdd alu .strictNonContract a b c).lane k =
      alu.fadd (alu.fmul (a.lane k) (b.lane k)) (c.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ => rfl
theorem avx2_eq_sse2_halves_noncontract (alu : F64Alu) (a b c : Ymm4) :
    lowerAvx2MulAdd alu .strictNonContract a b c =
      Ymm4.ofHalves (lowerSse2MulAdd alu .strictNonContract a.lo b.lo c.lo)
        (lowerSse2MulAdd alu .strictNonContract a.hi b.hi c.hi) := rfl

/-! ## Section 3: x86-64 Instruction-Stream Machine & Non-Contracting Gate -/
abbrev Mem := Nat → F64Bits
def Mem.write (m : Mem) (idx : Nat) (v : F64Bits) : Mem := fun i => if i = idx then v else m i
def loadYmm4 (m : Mem) (base : Nat) : Ymm4 := ⟨m base, m (base + 1), m (base + 2), m (base + 3)⟩
def storeYmm4 (m : Mem) (base : Nat) (v : Ymm4) : Mem :=
  (((m.write base v.l0).write (base + 1) v.l1).write (base + 2) v.l2).write (base + 3) v.l3
def loadXmm2 (m : Mem) (base : Nat) : Xmm2 := ⟨m base, m (base + 1)⟩
def storeXmm2 (m : Mem) (base : Nat) (v : Xmm2) : Mem :=
  (m.write base v.l0).write (base + 1) v.l1
inductive BufId where | bufA | bufB | bufC deriving DecidableEq, Repr
inductive X64VecInst where
  | vmovupdLoad4 (dst : Fin 4) (src : BufId) (base : Nat)
  | vmulpd4Inst  (dst s1 s2 : Fin 4)
  | vaddpd4Inst  (dst s1 s2 : Fin 4)
  | vmovupdStore4 (src : Fin 4) (base : Nat)
  | movupdLoad2  (dst : Fin 4) (src : BufId) (base : Nat)
  | mulpd2Inst   (dst s1 s2 : Fin 4)
  | addpd2Inst   (dst s1 s2 : Fin 4)
  | movupdStore2 (src : Fin 4) (base : Nat)
  | scalarMulAdd (idx : Nat)
  | vfmadd213pd4Inst (dst s1 s2 : Fin 4)
  | vfmadd213pd2Inst (dst s1 s2 : Fin 4)
  deriving DecidableEq, Repr

/-- Strict non-contracting instruction predicate: forbids any FMA3 contraction op. -/
def isNonContractInst : X64VecInst → Prop
  | .vfmadd213pd4Inst _ _ _ => False
  | .vfmadd213pd2Inst _ _ _ => False
  | _ => True
def noFmaContract : List X64VecInst → Prop
  | [] => True
  | inst :: rest => isNonContractInst inst ∧ noFmaContract rest
theorem noFmaContract_append {p1 p2 : List X64VecInst}
    (h1 : noFmaContract p1) (h2 : noFmaContract p2) : noFmaContract (p1 ++ p2) := by
  induction p1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩
structure MachineState where
  bufA : Mem
  bufB : Mem
  bufC : Mem
  out  : Mem
  ymm  : Fin 4 → Ymm4
  xmm  : Fin 4 → Xmm2
def initMachine (a b c out : Mem) : MachineState :=
  { bufA := a, bufB := b, bufC := c, out := out,
    ymm := fun _ => Ymm4.zero, xmm := fun _ => Xmm2.zero }
def readBuf (st : MachineState) : BufId → Mem
  | .bufA => st.bufA | .bufB => st.bufB | .bufC => st.bufC
def setYmm (regs : Fin 4 → Ymm4) (r : Fin 4) (v : Ymm4) : Fin 4 → Ymm4 :=
  fun k => if k = r then v else regs k
def setXmm (regs : Fin 4 → Xmm2) (r : Fin 4) (v : Xmm2) : Fin 4 → Xmm2 :=
  fun k => if k = r then v else regs k
def execInst (alu : F64Alu) (st : MachineState) : X64VecInst → MachineState
  | .vmovupdLoad4 dst src base =>
      { st with ymm := setYmm st.ymm dst (loadYmm4 (readBuf st src) base) }
  | .vmulpd4Inst dst s1 s2 =>
      { st with ymm := setYmm st.ymm dst (vmulpd4 alu (st.ymm s1) (st.ymm s2)) }
  | .vaddpd4Inst dst s1 s2 =>
      { st with ymm := setYmm st.ymm dst (vaddpd4 alu (st.ymm s1) (st.ymm s2)) }
  | .vmovupdStore4 src base => { st with out := storeYmm4 st.out base (st.ymm src) }
  | .movupdLoad2 dst src base =>
      { st with xmm := setXmm st.xmm dst (loadXmm2 (readBuf st src) base) }
  | .mulpd2Inst dst s1 s2 =>
      { st with xmm := setXmm st.xmm dst (mulpd2 alu (st.xmm s1) (st.xmm s2)) }
  | .addpd2Inst dst s1 s2 =>
      { st with xmm := setXmm st.xmm dst (addpd2 alu (st.xmm s1) (st.xmm s2)) }
  | .movupdStore2 src base => { st with out := storeXmm2 st.out base (st.xmm src) }
  | .scalarMulAdd idx =>
      { st with out := st.out.write idx (alu.fadd (alu.fmul (st.bufA idx) (st.bufB idx)) (st.bufC idx)) }
  | .vfmadd213pd4Inst dst s1 s2 =>
      { st with ymm := setYmm st.ymm dst (vfmadd213pd4 alu (st.ymm dst) (st.ymm s1) (st.ymm s2)) }
  | .vfmadd213pd2Inst dst s1 s2 =>
      { st with xmm := setXmm st.xmm dst (vfmadd213pd2 alu (st.xmm dst) (st.xmm s1) (st.xmm s2)) }
def execProg (alu : F64Alu) (st : MachineState) : List X64VecInst → MachineState
  | [] => st
  | inst :: rest => execProg alu (execInst alu st inst) rest
theorem execProg_append (alu : F64Alu) (st : MachineState) (p1 p2 : List X64VecInst) :
    execProg alu st (p1 ++ p2) = execProg alu (execProg alu st p1) p2 := by
  induction p1 generalizing st with | nil => rfl | cons inst _ ih => exact ih (execInst alu st inst)
def emitAvx2Chunk (base : Nat) : List X64VecInst :=
  [.vmovupdLoad4 0 .bufA base, .vmovupdLoad4 1 .bufB base, .vmovupdLoad4 2 .bufC base,
   .vmulpd4Inst 3 0 1, .vaddpd4Inst 3 3 2, .vmovupdStore4 3 base]
def emitSse2Chunk (base : Nat) : List X64VecInst :=
  [.movupdLoad2 0 .bufA base, .movupdLoad2 1 .bufB base, .movupdLoad2 2 .bufC base,
   .mulpd2Inst 3 0 1, .addpd2Inst 3 3 2, .movupdStore2 3 base]
def emitScalarLoop (start : Nat) : Nat → List X64VecInst
  | 0 => [] | len + 1 => .scalarMulAdd start :: emitScalarLoop (start + 1) len
def emitAvx2Trips (start : Nat) : Nat → List X64VecInst
  | 0 => [] | trips + 1 => emitAvx2Chunk start ++ emitAvx2Trips (start + 4) trips
def emitSse2Trips (start : Nat) : Nat → List X64VecInst
  | 0 => [] | trips + 1 => emitSse2Chunk start ++ emitSse2Trips (start + 2) trips
def emitAvx2Program (n : Nat) : List X64VecInst :=
  emitAvx2Trips 0 (n / 4) ++ emitScalarLoop (4 * (n / 4)) (n % 4)
def emitSse2Program (n : Nat) : List X64VecInst :=
  emitSse2Trips 0 (n / 2) ++ emitScalarLoop (2 * (n / 2)) (n % 2)
def emitHybridProgram (n : Nat) : List X64VecInst :=
  let q4 := n / 4; let r4 := n % 4
  emitAvx2Trips 0 q4 ++ emitSse2Trips (4 * q4) (r4 / 2) ++
    emitScalarLoop (4 * q4 + 2 * (r4 / 2)) (r4 % 2)
theorem emitScalarLoop_noFma (start len : Nat) : noFmaContract (emitScalarLoop start len) := by
  induction len generalizing start with | zero => trivial | succ _ ih => exact ⟨trivial, ih _⟩
theorem emitAvx2Trips_noFma (start trips : Nat) : noFmaContract (emitAvx2Trips start trips) := by
  induction trips generalizing start with
  | zero => trivial
  | succ _ ih =>
      exact noFmaContract_append ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ (ih _)
theorem emitSse2Trips_noFma (start trips : Nat) : noFmaContract (emitSse2Trips start trips) := by
  induction trips generalizing start with
  | zero => trivial
  | succ _ ih =>
      exact noFmaContract_append ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ (ih _)
theorem emitAvx2Program_noFma (n : Nat) : noFmaContract (emitAvx2Program n) :=
  noFmaContract_append (emitAvx2Trips_noFma 0 (n / 4)) (emitScalarLoop_noFma _ _)
theorem emitSse2Program_noFma (n : Nat) : noFmaContract (emitSse2Program n) :=
  noFmaContract_append (emitSse2Trips_noFma 0 (n / 2)) (emitScalarLoop_noFma _ _)
theorem emitHybridProgram_noFma (n : Nat) : noFmaContract (emitHybridProgram n) :=
  noFmaContract_append
    (noFmaContract_append (emitAvx2Trips_noFma 0 (n / 4)) (emitSse2Trips_noFma _ _))
    (emitScalarLoop_noFma _ _)

/-! ## Section 4: Chunk & Loop Semantics and Exact Equivalence Proofs -/
def scalarSpec (alu : F64Alu) (a b c out : Mem) (start len : Nat) : Mem :=
  fun i => if start ≤ i ∧ i < start + len then alu.fadd (alu.fmul (a i) (b i)) (c i) else out i
theorem scalarSpec_zero (alu : F64Alu) (a b c out : Mem) (start : Nat) :
    scalarSpec alu a b c out start 0 = out := by
  funext i; unfold scalarSpec; split <;> first | omega | rfl
theorem execProg_preserves_inputs (alu : F64Alu) (st : MachineState) (p : List X64VecInst) :
    (execProg alu st p).bufA = st.bufA ∧
    (execProg alu st p).bufB = st.bufB ∧
    (execProg alu st p).bufC = st.bufC := by
  induction p generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons inst _ ih =>
      have hS : (execInst alu st inst).bufA = st.bufA ∧ (execInst alu st inst).bufB = st.bufB ∧
                (execInst alu st inst).bufC = st.bufC := by cases inst <;> exact ⟨rfl, rfl, rfl⟩
      rcases ih (execInst alu st inst) with ⟨hA, hB, hC⟩
      exact ⟨hA.trans hS.1, hB.trans hS.2.1, hC.trans hS.2.2⟩
theorem execScalarLoop_spec (alu : F64Alu) (st : MachineState) (start len : Nat) :
    (execProg alu st (emitScalarLoop start len)).out =
      scalarSpec alu st.bufA st.bufB st.bufC st.out start len := by
  induction len generalizing st start with
  | zero => exact (scalarSpec_zero alu st.bufA st.bufB st.bufC st.out start).symm
  | succ k ih =>
      simp only [emitScalarLoop, execProg]; rw [ih]
      funext i; simp only [execInst, scalarSpec, Mem.write]
      by_cases hEq : i = start
      · rw [hEq]
        simp [show ¬(start + 1 ≤ start ∧ start < start + 1 + k) by omega,
              show start ≤ start ∧ start < start + (k + 1) by omega]
      · have hIff : (start + 1 ≤ i ∧ i < start + 1 + k) ↔ (start ≤ i ∧ i < start + (k + 1)) := by
          omega
        by_cases hIn : start + 1 ≤ i ∧ i < start + 1 + k
        · simp [hIn, hIff.mp hIn]
        · simp [hIn, show ¬(start ≤ i ∧ i < start + (k + 1)) from fun h => hIn (hIff.mpr h), hEq]

/-- Single 4-wide AVX2 chunk `vmulpd` + `vaddpd` matches 4 scalar `f64` iterations. -/
theorem execAvx2Chunk_spec (alu : F64Alu) (st : MachineState) (base : Nat) :
    (execProg alu st (emitAvx2Chunk base)).out =
      scalarSpec alu st.bufA st.bufB st.bufC st.out base 4 := by
  funext i
  simp only [emitAvx2Chunk, execProg, execInst, readBuf, setYmm, loadYmm4, storeYmm4,
    vmulpd4, vaddpd4, scalarSpec, Mem.write]
  by_cases h3 : i = base + 3
  · rw [h3]; simp [show base ≤ base + 3 ∧ base + 3 < base + 4 by omega]
  · by_cases h2 : i = base + 2
    · rw [h2]; simp [show base ≤ base + 2 ∧ base + 2 < base + 4 by omega]
    · by_cases h1 : i = base + 1
      · rw [h1]; simp [show base ≤ base + 1 ∧ base + 1 < base + 4 by omega]
      · by_cases h0 : i = base
        · rw [h0]; simp [show base ≤ base ∧ base < base + 4 by omega]
        · simp [h3, h2, h1, h0, show ¬(base ≤ i ∧ i < base + 4) by omega]

/-- Single 2-wide SSE2 chunk `mulpd` + `addpd` matches 2 scalar `f64` iterations. -/
theorem execSse2Chunk_spec (alu : F64Alu) (st : MachineState) (base : Nat) :
    (execProg alu st (emitSse2Chunk base)).out =
      scalarSpec alu st.bufA st.bufB st.bufC st.out base 2 := by
  funext i
  simp only [emitSse2Chunk, execProg, execInst, readBuf, setXmm, loadXmm2, storeXmm2,
    mulpd2, addpd2, scalarSpec, Mem.write]
  by_cases h1 : i = base + 1
  · rw [h1]; simp [show base ≤ base + 1 ∧ base + 1 < base + 2 by omega]
  · by_cases h0 : i = base
    · rw [h0]; simp [show base ≤ base ∧ base < base + 2 by omega]
    · simp [h1, h0, show ¬(base ≤ i ∧ i < base + 2) by omega]
theorem scalarSpec_compose (alu : F64Alu) (a b c out : Mem) (start len1 len2 : Nat) :
    scalarSpec alu a b c (scalarSpec alu a b c out start len1) (start + len1) len2 =
      scalarSpec alu a b c out start (len1 + len2) := by
  funext i; simp only [scalarSpec]
  by_cases h2 : start + len1 ≤ i ∧ i < start + len1 + len2
  · simp [h2, show start ≤ i ∧ i < start + (len1 + len2) by omega]
  · by_cases h1 : start ≤ i ∧ i < start + len1
    · simp [h2, h1, show start ≤ i ∧ i < start + (len1 + len2) by omega]
    · simp [h2, h1, show ¬(start ≤ i ∧ i < start + (len1 + len2)) by omega]
theorem scalarSpec_compose_zero (alu : F64Alu) (a b c out : Mem) (len1 len2 : Nat) :
    scalarSpec alu a b c (scalarSpec alu a b c out 0 len1) len1 len2 =
      scalarSpec alu a b c out 0 (len1 + len2) := by
  simpa [Nat.zero_add] using scalarSpec_compose alu a b c out 0 len1 len2
theorem execAvx2Trips_spec (alu : F64Alu) (st : MachineState) (start trips : Nat) :
    (execProg alu st (emitAvx2Trips start trips)).out =
      scalarSpec alu st.bufA st.bufB st.bufC st.out start (4 * trips) := by
  induction trips generalizing st start with
  | zero => exact (scalarSpec_zero alu st.bufA st.bufB st.bufC st.out start).symm
  | succ k ih =>
      simp only [emitAvx2Trips, execProg_append]; rw [ih]
      have hInp := execProg_preserves_inputs alu st (emitAvx2Chunk start)
      rw [hInp.1, hInp.2.1, hInp.2.2, execAvx2Chunk_spec, scalarSpec_compose]
      rw [show 4 + 4 * k = 4 * (k + 1) by omega]
theorem execSse2Trips_spec (alu : F64Alu) (st : MachineState) (start trips : Nat) :
    (execProg alu st (emitSse2Trips start trips)).out =
      scalarSpec alu st.bufA st.bufB st.bufC st.out start (2 * trips) := by
  induction trips generalizing st start with
  | zero => exact (scalarSpec_zero alu st.bufA st.bufB st.bufC st.out start).symm
  | succ k ih =>
      simp only [emitSse2Trips, execProg_append]; rw [ih]
      have hInp := execProg_preserves_inputs alu st (emitSse2Chunk start)
      rw [hInp.1, hInp.2.1, hInp.2.2, execSse2Chunk_spec, scalarSpec_compose]
      rw [show 2 + 2 * k = 2 * (k + 1) by omega]

/-! ## Section 5: Whole-Loop Equivalence, Aliasing, Frame & Negative Controls -/
def runScalarLoop (alu : F64Alu) (a b c out : Mem) (n : Nat) : Mem :=
  (execProg alu (initMachine a b c out) (emitScalarLoop 0 n)).out
def runAvx2Loop (alu : F64Alu) (a b c out : Mem) (n : Nat) : Mem :=
  (execProg alu (initMachine a b c out) (emitAvx2Program n)).out
def runSse2Loop (alu : F64Alu) (a b c out : Mem) (n : Nat) : Mem :=
  (execProg alu (initMachine a b c out) (emitSse2Program n)).out
def runHybridLoop (alu : F64Alu) (a b c out : Mem) (n : Nat) : Mem :=
  (execProg alu (initMachine a b c out) (emitHybridProgram n)).out

/-- Main Theorem 1: 4-wide AVX2 (`vmulpd` + `vaddpd`) + scalar tail equals scalar `f64`. -/
theorem avx2_loop_bit_exact_equiv_scalar (alu : F64Alu) (a b c out : Mem) (n : Nat) :
    runAvx2Loop alu a b c out n = runScalarLoop alu a b c out n := by
  unfold runAvx2Loop runScalarLoop emitAvx2Program
  rw [execProg_append, execScalarLoop_spec]
  have hInp := execProg_preserves_inputs alu (initMachine a b c out) (emitAvx2Trips 0 (n / 4))
  rw [hInp.1, hInp.2.1, hInp.2.2, execAvx2Trips_spec, scalarSpec_compose_zero]
  rw [Nat.div_add_mod n 4, execScalarLoop_spec]

/-- Main Theorem 2: 2-wide SSE2 (`mulpd` + `addpd`) + scalar tail equals scalar `f64`. -/
theorem sse2_loop_bit_exact_equiv_scalar (alu : F64Alu) (a b c out : Mem) (n : Nat) :
    runSse2Loop alu a b c out n = runScalarLoop alu a b c out n := by
  unfold runSse2Loop runScalarLoop emitSse2Program
  rw [execProg_append, execScalarLoop_spec]
  have hInp := execProg_preserves_inputs alu (initMachine a b c out) (emitSse2Trips 0 (n / 2))
  rw [hInp.1, hInp.2.1, hInp.2.2, execSse2Trips_spec, scalarSpec_compose_zero]
  rw [Nat.div_add_mod n 2, execScalarLoop_spec]

/-- Main Theorem 3: Hybrid AVX2 (4-wide) -> SSE2 (2-wide) -> scalar (1-wide) equals scalar. -/
theorem hybrid_loop_bit_exact_equiv_scalar (alu : F64Alu) (a b c out : Mem) (n : Nat) :
    runHybridLoop alu a b c out n = runScalarLoop alu a b c out n := by
  unfold runHybridLoop runScalarLoop emitHybridProgram
  simp only [execProg_append, execScalarLoop_spec]
  have hI1 := execProg_preserves_inputs alu (initMachine a b c out) (emitAvx2Trips 0 (n / 4))
  have hI2 := execProg_preserves_inputs alu
    (execProg alu (initMachine a b c out) (emitAvx2Trips 0 (n / 4)))
    (emitSse2Trips (4 * (n / 4)) (n % 4 / 2))
  rw [hI2.1, hI2.2.1, hI2.2.2, hI1.1, hI1.2.1, hI1.2.2]
  rw [execSse2Trips_spec, hI1.1, hI1.2.1, hI1.2.2, execAvx2Trips_spec]
  rw [scalarSpec_compose_zero, scalarSpec_compose_zero]
  rw [show 4 * (n / 4) + 2 * (n % 4 / 2) + n % 4 % 2 = n by omega]
theorem avx2_equiv_sse2_all_lanes (alu : F64Alu) (a b c out : Mem) (n i : Nat) :
    runAvx2Loop alu a b c out n i = runSse2Loop alu a b c out n i := by
  rw [avx2_loop_bit_exact_equiv_scalar, sse2_loop_bit_exact_equiv_scalar]
theorem frame_preserved_oob (alu : F64Alu) (a b c out : Mem) (n i : Nat) (hi : n ≤ i) :
    runAvx2Loop alu a b c out n i = out i ∧ runSse2Loop alu a b c out n i = out i := by
  rw [avx2_loop_bit_exact_equiv_scalar, sse2_loop_bit_exact_equiv_scalar]
  unfold runScalarLoop; rw [execScalarLoop_spec]; simp only [initMachine, scalarSpec]
  split <;> first | omega | exact ⟨rfl, rfl⟩
theorem in_place_axpy_aliasing_sound (alu : F64Alu) (a b c : Mem) (n : Nat) :
    runAvx2Loop alu a b c c n = runScalarLoop alu a b c c n ∧
    runSse2Loop alu a b c c n = runScalarLoop alu a b c c n :=
  ⟨avx2_loop_bit_exact_equiv_scalar alu a b c c n,
   sse2_loop_bit_exact_equiv_scalar alu a b c c n⟩

/-- Negative Control 1: FMA3 contraction (`vfmadd213pd` 4-wide) breaks AVX2 equivalence. -/
theorem fma_contraction_breaks_avx2_equiv :
    ∃ a b c : Ymm4,
      (lowerAvx2MulAdd concreteF64Alu .fmaContract a b c).lane ⟨0, by decide⟩ ≠
      (lowerAvx2MulAdd concreteF64Alu .strictNonContract a b c).lane ⟨0, by decide⟩ :=
  ⟨⟨witnessA, 0, 0, 0⟩, ⟨witnessB, 0, 0, 0⟩, ⟨witnessC, 0, 0, 0⟩,
   concrete_fma_diverges_from_unfused⟩

/-- Negative Control 2: FMA3 contraction (`vfmadd213pd` 2-wide) breaks SSE2 equivalence. -/
theorem fma_contraction_breaks_sse2_equiv :
    ∃ a b c : Xmm2,
      (lowerSse2MulAdd concreteF64Alu .fmaContract a b c).lane ⟨0, by decide⟩ ≠
      (lowerSse2MulAdd concreteF64Alu .strictNonContract a b c).lane ⟨0, by decide⟩ :=
  ⟨⟨witnessA, 0⟩, ⟨witnessB, 0⟩, ⟨witnessC, 0⟩, concrete_fma_diverges_from_unfused⟩

/-- Master W106 Soundness Theorem: bundles zero-FMA emission, bit-exact AVX2/SSE2/hybrid
    equivalence, out-of-bounds frame preservation, and FMA-contraction rejection. -/
theorem w106_noncontract_avx2_sse2_master_soundness
    (alu : F64Alu) (a b c out : Mem) (n : Nat) :
    noFmaContract (emitAvx2Program n) ∧ noFmaContract (emitSse2Program n) ∧
    noFmaContract (emitHybridProgram n) ∧
    runAvx2Loop alu a b c out n = runScalarLoop alu a b c out n ∧
    runSse2Loop alu a b c out n = runScalarLoop alu a b c out n ∧
    runHybridLoop alu a b c out n = runScalarLoop alu a b c out n ∧
    (∀ i, n ≤ i → runAvx2Loop alu a b c out n i = out i) ∧
    (∃ xa xb xc : Ymm4,
      (lowerAvx2MulAdd concreteF64Alu .fmaContract xa xb xc).lane ⟨0, by decide⟩ ≠
      (lowerAvx2MulAdd concreteF64Alu .strictNonContract xa xb xc).lane ⟨0, by decide⟩) :=
  ⟨emitAvx2Program_noFma n, emitSse2Program_noFma n, emitHybridProgram_noFma n,
   avx2_loop_bit_exact_equiv_scalar alu a b c out n,
   sse2_loop_bit_exact_equiv_scalar alu a b c out n,
   hybrid_loop_bit_exact_equiv_scalar alu a b c out n,
   fun i hi => (frame_preserved_oob alu a b c out n i hi).1,
   fma_contraction_breaks_avx2_equiv⟩

end ZedVerify.W106NonContractAvx2Sound
