/-
  Wave 107 — Zero-Trust Lean 4 Formal Proof (`w107_02_W107PackedF32Neon4sAvx2Sound`)
  Repository: ZedPL/zedc — Module: verify/lean/W107PackedF32Neon4sAvx2Sound.lean
  Proves:
  1. Packed `S1Arr` 4-byte `f32` layout soundness (`S1_ARR_AUX_PACKED_F32`): disjoint `4 * i`
     byte spans, halved footprint (`4 * n` vs `8 * n`), LE byte roundtrip & frame
     preservation, and `0` per-element RC ops on drop (`elem_rc = 0`).
  2. Strict IEEE-754 binary32 lane-wise equivalence: ARM64 NEON 4-wide (`fadd.4s`, `fsub.4s`,
     `fmul.4s`, `fdiv.4s`) and x86-64 AVX2 8-wide (`vaddps`, `vsubps`, `vmulps`, `vdivps`)
     plus scalar epilogue (`n % 4` / `n % 8`) are bit-for-bit identical to scalar `f32` loops
     for all lengths `n : Nat`.
  3. `@approx` FMA contraction gate: `fmla.4s` / `vfmadd231ps` is emitted iff
     `allow_approx = true`; when `allow_approx = false`, non-contracted `fmul` + `fadd` is
     strictly enforced, with constructive binary32 RNE divergence witnesses.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W107PackedF32Neon4sAvx2Sound.lean
-/
namespace ZedVerify.W107PackedF32Neon4sAvx2Sound

/-! ## Section 1: Packed `S1Arr` 4-Byte `f32` Layout Soundness (`S1_ARR_AUX_PACKED_F32`) -/
def S1_KIND_ARR : Nat := 1
def S1_ARR_AUX_ELEM_RC : Nat := 0x001
def S1_ARR_AUX_PACKED_F32 : Nat := 0x100
def S1_ARR_AUX_WIDE_TRIE : Nat := 0x200
def S1_ARR_AUX_SHARED_COW : Nat := 0x400
def S1_ARR_AUX_FLAT : Nat := 0x800
def packMeta (kind aux : Nat) : Nat := kind ||| (aux <<< 3)
def metaKind (m : Nat) : Nat := m &&& 0x7
def metaAux (m : Nat) : Nat := (m >>> 3) &&& 0xFFF
def elemRcBit (aux : Nat) : Nat := aux &&& S1_ARR_AUX_ELEM_RC
def S1_ARR_AUX_PACKED_F32_FLAT : Nat := S1_ARR_AUX_FLAT ||| S1_ARR_AUX_PACKED_F32
def S1_ARR_META_PACKED_F32 : Nat := packMeta S1_KIND_ARR S1_ARR_AUX_PACKED_F32_FLAT
theorem packed_f32_aux_disjoint_flags :
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_ELEM_RC) = 0 ∧
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_WIDE_TRIE) = 0 ∧
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_SHARED_COW) = 0 ∧
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_FLAT) = 0 := by decide
theorem packed_f32_meta_roundtrip :
    metaKind S1_ARR_META_PACKED_F32 = S1_KIND_ARR ∧
    metaAux S1_ARR_META_PACKED_F32 = S1_ARR_AUX_PACKED_F32_FLAT ∧
    elemRcBit (metaAux S1_ARR_META_PACKED_F32) = 0 := by decide
def packedF32Offset (i : Nat) : Nat := 4 * i
def inPackedSpan (i b : Nat) : Prop := packedF32Offset i ≤ b ∧ b < packedF32Offset i + 4
def packedF32Bytes (n : Nat) : Nat := 4 * n
def boxedWordBytes (n : Nat) : Nat := 8 * n
def dropElemRcOps (aux len : Nat) : Nat := if elemRcBit aux == 0 then 0 else len
theorem packedF32Offset_disjoint (i j b : Nat) (hne : i ≠ j) :
    ¬(inPackedSpan i b ∧ inPackedSpan j b) := by unfold inPackedSpan packedF32Offset; omega
/-- Negative control: any stride `0 < stride < 4` causes adjacent 4-byte `f32` slots to overlap. -/
theorem packedF32_stride_lt4_overlaps (stride : Nat) (hpos : 0 < stride) (hlt : stride < 4) :
    ∃ b, (0 ≤ b ∧ b < 4) ∧ (stride ≤ b ∧ b < stride + 4) :=
  ⟨stride, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
theorem packedF32_simd_spans_in_bounds (base n : Nat) :
    (base < n → packedF32Offset base + 4 ≤ packedF32Bytes n) ∧
    (base + 4 ≤ n → packedF32Offset base + 16 ≤ packedF32Bytes n) ∧
    (base + 8 ≤ n → packedF32Offset base + 32 ≤ packedF32Bytes n) := by
  unfold packedF32Offset packedF32Bytes
  exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
theorem packedF32_halves_footprint (n : Nat) :
    2 * packedF32Bytes n = boxedWordBytes n ∧ packedF32Bytes n ≤ boxedWordBytes n ∧
    (0 < n → packedF32Bytes n < boxedWordBytes n) := by
  unfold packedF32Bytes boxedWordBytes; exact ⟨by omega, by omega, fun _ => by omega⟩
theorem packedF32_drop_zero_elem_rc (n : Nat) :
    dropElemRcOps S1_ARR_AUX_PACKED_F32_FLAT n = 0 := rfl
abbrev F32Bits := UInt32
abbrev ByteMem := Nat → UInt8
def f32Byte0 (v : F32Bits) : UInt8 := UInt8.ofNat (v.toNat % 256)
def f32Byte1 (v : F32Bits) : UInt8 := UInt8.ofNat ((v.toNat / 256) % 256)
def f32Byte2 (v : F32Bits) : UInt8 := UInt8.ofNat ((v.toNat / 65536) % 256)
def f32Byte3 (v : F32Bits) : UInt8 := UInt8.ofNat ((v.toNat / 16777216) % 256)
def packLEBytes (b0 b1 b2 b3 : UInt8) : F32Bits :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)
def readF32LE (m : ByteMem) (i : Nat) : F32Bits :=
  packLEBytes (m (4 * i)) (m (4 * i + 1)) (m (4 * i + 2)) (m (4 * i + 3))
def writeF32LE (m : ByteMem) (i : Nat) (v : F32Bits) : ByteMem := fun a =>
  if a = 4 * i then f32Byte0 v else if a = 4 * i + 1 then f32Byte1 v
  else if a = 4 * i + 2 then f32Byte2 v else if a = 4 * i + 3 then f32Byte3 v else m a
theorem packLEBytes_roundtrip (v : F32Bits) :
    packLEBytes (f32Byte0 v) (f32Byte1 v) (f32Byte2 v) (f32Byte3 v) = v := by
  apply UInt32.toNat_inj.mp; unfold packLEBytes f32Byte0 f32Byte1 f32Byte2 f32Byte3
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  have h8 : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun _ => rfl
  have h32 : ∀ x : Nat, (UInt32.ofNat x).toNat = x % 4294967296 := fun _ => rfl
  rw [h32, h8, h8, h8, h8]; omega
theorem readF32LE_writeF32LE_same (m : ByteMem) (i : Nat) (v : F32Bits) :
    readF32LE (writeF32LE m i v) i = v := by
  unfold readF32LE writeF32LE
  simp only [↓reduceIte, show 4 * i + 1 ≠ 4 * i by omega, show 4 * i + 2 ≠ 4 * i by omega,
    show 4 * i + 2 ≠ 4 * i + 1 by omega, show 4 * i + 3 ≠ 4 * i by omega,
    show 4 * i + 3 ≠ 4 * i + 1 by omega, show 4 * i + 3 ≠ 4 * i + 2 by omega]
  exact packLEBytes_roundtrip v
theorem readF32LE_writeF32LE_other (m : ByteMem) (i j : Nat) (v : F32Bits) (hne : i ≠ j) :
    readF32LE (writeF32LE m i v) j = readF32LE m j := by
  have hb : ∀ k, k < 4 → writeF32LE m i v (4 * j + k) = m (4 * j + k) := by
    intro k hk; unfold writeF32LE
    simp only [show 4 * j + k ≠ 4 * i by omega, show 4 * j + k ≠ 4 * i + 1 by omega,
      show 4 * j + k ≠ 4 * i + 2 by omega, show 4 * j + k ≠ 4 * i + 3 by omega, ↓reduceIte]
  unfold readF32LE; have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

/-! ## Section 2: IEEE-754 Binary32 ALU & Executable RNE Model (FMA Separation) -/
structure F32Alu where
  fadd : F32Bits → F32Bits → F32Bits
  fsub : F32Bits → F32Bits → F32Bits
  fmul : F32Bits → F32Bits → F32Bits
  fdiv : F32Bits → F32Bits → F32Bits
  ffma : F32Bits → F32Bits → F32Bits → F32Bits
inductive BinOp where | add | sub | mul | div deriving DecidableEq, Repr
def F32Alu.evalBinOp (alu : F32Alu) : BinOp → F32Bits → F32Bits → F32Bits
  | .add => alu.fadd | .sub => alu.fsub | .mul => alu.fmul | .div => alu.fdiv
abbrev Dyadic := Int × Int
def dyAdd (x y : Dyadic) : Dyadic :=
  if x.2 ≤ y.2 then (x.1 + y.1 * Int.ofNat (2 ^ (y.2 - x.2).toNat), x.2)
  else (x.1 * Int.ofNat (2 ^ (x.2 - y.2).toNat) + y.1, y.2)
def dyMul (x y : Dyadic) : Dyadic := (x.1 * y.1, x.2 + y.2)
def encZero (n : Bool) : F32Bits := if n then 0x80000000 else 0x00000000
def encInf  (n : Bool) : F32Bits := if n then 0xff800000 else 0x7f800000
def f32QNaN : F32Bits := 0x7fc00000
def decFin (b : F32Bits) : Option (Bool × Dyadic) :=
  let neg := (b >>> 31) != 0; let e := ((b >>> 23) &&& 0xff).toNat; let f := (b &&& 0x7fffff).toNat
  if e == 255 then none else if e == 0 then some (neg, (if neg then -(Int.ofNat f) else Int.ofNat f, -149))
  else let s := 2 ^ 23 + f; some (neg, (if neg then -(Int.ofNat s) else Int.ofNat s, Int.ofNat e - 150))
def roundShiftRNE (m k : Nat) : Nat :=
  if k == 0 then m else
    let q := m / (2 ^ k); let r := m % (2 ^ k); let h := 2 ^ (k - 1)
    if r > h then q + 1 else if r < h then q else if q % 2 == 1 then q + 1 else q
def roundF32RNE (d : Dyadic) (zs : Bool := false) : F32Bits :=
  if d.1 == 0 then encZero zs else
    let neg := d.1 < 0; let m := d.1.natAbs
    let te : Int := max (d.2 + Int.ofNat (Nat.log2 m) - 23) (-149)
    let (rs, fe) : Nat × Int :=
      if d.2 ≥ te then (m * (2 ^ (d.2 - te).toNat), te)
      else let r := roundShiftRNE m (te - d.2).toNat
           if r == 2 ^ 24 then (2 ^ 23, te + 1) else (r, te)
    if rs == 0 then encZero neg else if fe > 104 then encInf neg else
      let sb : F32Bits := if neg then ((1 : F32Bits) <<< 31) else 0
      if fe == -149 && rs < 2 ^ 23 then sb ||| UInt32.ofNat rs
      else sb ||| (UInt32.ofNat (fe + 150).toNat <<< 23) ||| UInt32.ofNat (rs - 2 ^ 23)
def ieee32Add (a b : F32Bits) : F32Bits :=
  match decFin a, decFin b with
  | some (sa, da), some (sb, db) => roundF32RNE (dyAdd da db) (sa && sb) | _, _ => f32QNaN
def ieee32Mul (a b : F32Bits) : F32Bits :=
  match decFin a, decFin b with
  | some (sa, da), some (sb, db) => roundF32RNE (dyMul da db) (sa != sb) | _, _ => f32QNaN
def ieee32Fma (a b c : F32Bits) : F32Bits :=
  match decFin a, decFin b, decFin c with
  | some (_, da), some (_, db), some (_, dc) => roundF32RNE (dyAdd (dyMul da db) dc) false
  | _, _, _ => f32QNaN
def concreteF32Alu : F32Alu where
  fadd := ieee32Add; fsub := fun a b => ieee32Add a (b ^^^ 0x80000000)
  fmul := ieee32Mul; fdiv := fun _ _ => f32QNaN; ffma := ieee32Fma
/-- Witness: `(1 + 2^-23)^2 - (1 + 2^-22)`. Unfused gives `+0.0`; FMA retains `2^-46`. -/
def witnessA : F32Bits := 0x3f800001
def witnessB : F32Bits := 0x3f800001
def witnessC : F32Bits := 0xbf800002
theorem concrete_unfused_mul_add_eq_zero :
    concreteF32Alu.fadd (concreteF32Alu.fmul witnessA witnessB) witnessC = 0x00000000 := by decide
theorem concrete_fma_eq_two_neg46 :
    concreteF32Alu.ffma witnessA witnessB witnessC = 0x28800000 := by decide
theorem concrete_fma_diverges_from_unfused :
    concreteF32Alu.ffma witnessA witnessB witnessC ≠
    concreteF32Alu.fadd (concreteF32Alu.fmul witnessA witnessB) witnessC := by decide

/-! ## Section 3: ARM64 NEON `f32x4` (`.4s`) & x86-64 AVX2 `f32x8` (`*ps`) Machine -/
abbrev F32Mem := Nat → F32Bits
abbrev Vec (w : Nat) := Fin w → F32Bits
def writeMem1 (m : F32Mem) (idx : Nat) (v : F32Bits) : F32Mem := fun i => if i = idx then v else m i
def Vec.zero {w : Nat} : Vec w := fun _ => 0
def Vec.load {w : Nat} (m : F32Mem) (base : Nat) : Vec w := fun l => m (base + l.val)
def Vec.store {w : Nat} (m : F32Mem) (base : Nat) (v : Vec w) : F32Mem :=
  fun i => if h : base ≤ i ∧ i < base + w then v ⟨i - base, by omega⟩ else m i
def Vec.map2 {w : Nat} (f : F32Bits → F32Bits → F32Bits) (x y : Vec w) : Vec w := fun l => f (x l) (y l)
def Vec.map3 {w : Nat} (f : F32Bits → F32Bits → F32Bits → F32Bits) (x y z : Vec w) : Vec w :=
  fun l => f (x l) (y l) (z l)
inductive SimdInstr where
  | scalar_bin (op : BinOp) (idx : Nat) | scalar_muladd (idx : Nat) | scalar_fma (idx : Nat)
  | neon_ld_abc (base : Nat) | neon_bin_4s (op : BinOp) | neon_fmul_4s | neon_fadd_acc_4s
  | neon_fmla_4s | neon_st_4s (base : Nat)
  | avx2_ld_abc (base : Nat) | avx2_bin_ps (op : BinOp) | avx2_vmulps | avx2_vaddps_acc
  | avx2_vfmadd231ps | avx2_st_ps (base : Nat)
  deriving DecidableEq, Repr
def usesFmaInstr : SimdInstr → Bool
  | .scalar_fma _ | .neon_fmla_4s | .avx2_vfmadd231ps => true | _ => false
def noFma (prog : List SimdInstr) : Prop := ∀ ins ∈ prog, usesFmaInstr ins = false
def hasFma (prog : List SimdInstr) : Bool := prog.any usesFmaInstr
structure MachineState where
  bufA : F32Mem
  bufB : F32Mem
  bufC : F32Mem
  out  : F32Mem
  v0   : Vec 4
  v1   : Vec 4
  v2   : Vec 4
  vRes : Vec 4
  y0   : Vec 8
  y1   : Vec 8
  y2   : Vec 8
  yRes : Vec 8
def initMachine (a b c out : F32Mem) : MachineState :=
  { bufA := a, bufB := b, bufC := c, out := out, v0 := Vec.zero, v1 := Vec.zero,
    v2 := Vec.zero, vRes := Vec.zero, y0 := Vec.zero, y1 := Vec.zero, y2 := Vec.zero,
    yRes := Vec.zero }
def execInstr (alu : F32Alu) (st : MachineState) : SimdInstr → MachineState
  | .scalar_bin op idx =>
      let v := alu.evalBinOp op (st.bufA idx) (st.bufB idx)
      { st with out := writeMem1 st.out idx v }
  | .scalar_muladd idx =>
      let v := alu.fadd (alu.fmul (st.bufA idx) (st.bufB idx)) (st.bufC idx)
      { st with out := writeMem1 st.out idx v }
  | .scalar_fma idx =>
      let v := alu.ffma (st.bufA idx) (st.bufB idx) (st.bufC idx)
      { st with out := writeMem1 st.out idx v }
  | .neon_ld_abc b =>
      { st with v0 := Vec.load st.bufA b, v1 := Vec.load st.bufB b, v2 := Vec.load st.bufC b }
  | .neon_bin_4s op => { st with vRes := Vec.map2 (alu.evalBinOp op) st.v0 st.v1 }
  | .neon_fmul_4s => { st with vRes := Vec.map2 alu.fmul st.v0 st.v1 }
  | .neon_fadd_acc_4s => { st with vRes := Vec.map2 alu.fadd st.vRes st.v2 }
  | .neon_fmla_4s => { st with vRes := Vec.map3 alu.ffma st.v0 st.v1 st.v2 }
  | .neon_st_4s b => { st with out := Vec.store st.out b st.vRes }
  | .avx2_ld_abc b =>
      { st with y0 := Vec.load st.bufA b, y1 := Vec.load st.bufB b, y2 := Vec.load st.bufC b }
  | .avx2_bin_ps op => { st with yRes := Vec.map2 (alu.evalBinOp op) st.y0 st.y1 }
  | .avx2_vmulps => { st with yRes := Vec.map2 alu.fmul st.y0 st.y1 }
  | .avx2_vaddps_acc => { st with yRes := Vec.map2 alu.fadd st.yRes st.y2 }
  | .avx2_vfmadd231ps => { st with yRes := Vec.map3 alu.ffma st.y0 st.y1 st.y2 }
  | .avx2_st_ps b => { st with out := Vec.store st.out b st.yRes }
def execProg (alu : F32Alu) (st : MachineState) (prog : List SimdInstr) : MachineState :=
  prog.foldl (execInstr alu) st
theorem execProg_cons (alu : F32Alu) (st : MachineState) (ins : SimdInstr) (r : List SimdInstr) :
    execProg alu st (ins :: r) = execProg alu (execInstr alu st ins) r := rfl
theorem execProg_append (alu : F32Alu) (st : MachineState) (p1 p2 : List SimdInstr) :
    execProg alu st (p1 ++ p2) = execProg alu (execProg alu st p1) p2 := List.foldl_append
theorem execInstr_preserves_inputs (alu : F32Alu) (st : MachineState) (ins : SimdInstr) :
    (execInstr alu st ins).bufA = st.bufA ∧ (execInstr alu st ins).bufB = st.bufB ∧
    (execInstr alu st ins).bufC = st.bufC := by cases ins <;> exact ⟨rfl, rfl, rfl⟩
theorem execProg_preserves_inputs (alu : F32Alu) (st : MachineState) (prog : List SimdInstr) :
    (execProg alu st prog).bufA = st.bufA ∧ (execProg alu st prog).bufB = st.bufB ∧
    (execProg alu st prog).bufC = st.bufC := by
  induction prog generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons ins rest ih =>
      rw [execProg_cons]; have h1 := execInstr_preserves_inputs alu st ins
      have h2 := ih (execInstr alu st ins)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-! ## Section 4: Strict IEEE-754 Binary32 Lane-Wise Equivalence (NEON `.4s` & AVX2 `*ps`) -/
def rangeSpec (f : Nat → F32Bits) (out : F32Mem) (start count : Nat) : F32Mem :=
  fun i => if start ≤ i ∧ i < start + count then f i else out i
theorem rangeSpec_zero (f : Nat → F32Bits) (out : F32Mem) (s : Nat) :
    rangeSpec f out s 0 = out := by funext i; unfold rangeSpec; split <;> first | omega | rfl
theorem Vec.store_eq_rangeSpec {w : Nat} (m : F32Mem) (b : Nat) (f : Nat → F32Bits) :
    Vec.store m b (fun l : Fin w => f (b + l.val)) = rangeSpec f m b w := by
  funext i; unfold Vec.store rangeSpec
  by_cases h : b ≤ i ∧ i < b + w
  · simp [h, Nat.add_sub_of_le h.1]
  · simp [h]
theorem rangeSpec_compose (f : Nat → F32Bits) (out : F32Mem) (s k1 k2 : Nat) :
    rangeSpec f (rangeSpec f out s k1) (s + k1) k2 = rangeSpec f out s (k1 + k2) := by
  funext i; unfold rangeSpec
  by_cases h2 : s + k1 ≤ i ∧ i < s + k1 + k2
  · simp [h2, show s ≤ i ∧ i < s + (k1 + k2) by omega]
  · by_cases h1 : s ≤ i ∧ i < s + k1
    · simp [h2, h1, show s ≤ i ∧ i < s + (k1 + k2) by omega]
    · simp [h2, h1, show ¬(s ≤ i ∧ i < s + (k1 + k2)) by omega]
def emitTrips (chunk : Nat → List SimdInstr) (step : Nat) : Nat → Nat → List SimdInstr
  | _, 0 => [] | b, t + 1 => chunk b ++ emitTrips chunk step (b + step) t
def emitScalarLoop (mk : Nat → SimdInstr) : Nat → Nat → List SimdInstr
  | _, 0 => [] | s, n + 1 => mk s :: emitScalarLoop mk (s + 1) n
theorem execTrips_spec (alu : F32Alu) (chunk : Nat → List SimdInstr) (step : Nat)
    (spec : F32Mem → F32Mem → F32Mem → Nat → F32Bits)
    (hC : ∀ st b, (execProg alu st (chunk b)).out = rangeSpec (spec st.bufA st.bufB st.bufC) st.out b step)
    (st : MachineState) (s t : Nat) :
    (execProg alu st (emitTrips chunk step s t)).out =
      rangeSpec (spec st.bufA st.bufB st.bufC) st.out s (step * t) := by
  induction t generalizing st s with
  | zero => exact (rangeSpec_zero _ st.out s).symm
  | succ k ih =>
      simp only [emitTrips, execProg_append]; rw [ih]
      have hI := execProg_preserves_inputs alu st (chunk s)
      rw [hI.1, hI.2.1, hI.2.2, hC, rangeSpec_compose, Nat.mul_succ, Nat.add_comm]
theorem execScalarLoop_spec (alu : F32Alu) (mk : Nat → SimdInstr)
    (spec : F32Mem → F32Mem → F32Mem → Nat → F32Bits)
    (hS : ∀ st i, (execInstr alu st (mk i)).out = writeMem1 st.out i (spec st.bufA st.bufB st.bufC i))
    (st : MachineState) (s n : Nat) :
    (execProg alu st (emitScalarLoop mk s n)).out =
      rangeSpec (spec st.bufA st.bufB st.bufC) st.out s n := by
  induction n generalizing st s with
  | zero => exact (rangeSpec_zero _ st.out s).symm
  | succ k ih =>
      rw [emitScalarLoop, execProg_cons, ih]
      have hI := execInstr_preserves_inputs alu st (mk s)
      rw [hI.1, hI.2.1, hI.2.2, hS]; funext i; unfold rangeSpec writeMem1
      by_cases hi : i = s
      · rw [hi]; simp [show ¬(s + 1 ≤ s ∧ s < s + 1 + k) by omega]
      · by_cases hR : s + 1 ≤ i ∧ i < s + 1 + k
        · simp [hR, show s ≤ i ∧ i < s + (k + 1) by omega]
        · simp [hR, hi, show ¬(s ≤ i ∧ i < s + (k + 1)) by omega]
theorem execSimdWithEpilogue_equiv_scalar (alu : F32Alu) (w : Nat)
    (chunk : Nat → List SimdInstr) (mk : Nat → SimdInstr)
    (spec : F32Mem → F32Mem → F32Mem → Nat → F32Bits)
    (hC : ∀ st b, (execProg alu st (chunk b)).out = rangeSpec (spec st.bufA st.bufB st.bufC) st.out b w)
    (hS : ∀ st i, (execInstr alu st (mk i)).out = writeMem1 st.out i (spec st.bufA st.bufB st.bufC i))
    (st : MachineState) (n : Nat) :
    (execProg alu st (emitTrips chunk w 0 (n / w) ++ emitScalarLoop mk (w * (n / w)) (n % w))).out =
      (execProg alu st (emitScalarLoop mk 0 n)).out := by
  rw [execProg_append, execScalarLoop_spec alu mk spec hS]
  have hI := execProg_preserves_inputs alu st (emitTrips chunk w 0 (n / w))
  rw [hI.1, hI.2.1, hI.2.2, execTrips_spec alu chunk w spec hC]
  have hComp := rangeSpec_compose (spec st.bufA st.bufB st.bufC) st.out 0 (w * (n / w)) (n % w)
  simp only [Nat.zero_add] at hComp
  rw [hComp, Nat.div_add_mod n w, execScalarLoop_spec alu mk spec hS]
def emitNeon4sBinChunk (op : BinOp) (b : Nat) : List SimdInstr :=
  [.neon_ld_abc b, .neon_bin_4s op, .neon_st_4s b]
def emitNeon4sBinProgram (op : BinOp) (n : Nat) : List SimdInstr :=
  emitTrips (emitNeon4sBinChunk op) 4 0 (n / 4) ++ emitScalarLoop (.scalar_bin op) (4 * (n / 4)) (n % 4)
def emitAvx2BinChunk (op : BinOp) (b : Nat) : List SimdInstr :=
  [.avx2_ld_abc b, .avx2_bin_ps op, .avx2_st_ps b]
def emitAvx2BinProgram (op : BinOp) (n : Nat) : List SimdInstr :=
  emitTrips (emitAvx2BinChunk op) 8 0 (n / 8) ++ emitScalarLoop (.scalar_bin op) (8 * (n / 8)) (n % 8)
theorem execNeon4sBinChunk_spec (alu : F32Alu) (op : BinOp) (st : MachineState) (b : Nat) :
    (execProg alu st (emitNeon4sBinChunk op b)).out =
      rangeSpec (fun i => alu.evalBinOp op (st.bufA i) (st.bufB i)) st.out b 4 :=
  Vec.store_eq_rangeSpec st.out b (fun i => alu.evalBinOp op (st.bufA i) (st.bufB i))
theorem execAvx2BinChunk_spec (alu : F32Alu) (op : BinOp) (st : MachineState) (b : Nat) :
    (execProg alu st (emitAvx2BinChunk op b)).out =
      rangeSpec (fun i => alu.evalBinOp op (st.bufA i) (st.bufB i)) st.out b 8 :=
  Vec.store_eq_rangeSpec st.out b (fun i => alu.evalBinOp op (st.bufA i) (st.bufB i))
def runScalarBinOp (alu : F32Alu) (op : BinOp) (a b out : F32Mem) (n : Nat) : F32Mem :=
  (execProg alu (initMachine a b out out) (emitScalarLoop (.scalar_bin op) 0 n)).out
def runNeon4sBinOp (alu : F32Alu) (op : BinOp) (a b out : F32Mem) (n : Nat) : F32Mem :=
  (execProg alu (initMachine a b out out) (emitNeon4sBinProgram op n)).out
def runAvx2BinOp (alu : F32Alu) (op : BinOp) (a b out : F32Mem) (n : Nat) : F32Mem :=
  (execProg alu (initMachine a b out out) (emitAvx2BinProgram op n)).out
/-- ARM64 NEON 4-wide (`fadd.4s`/`fsub.4s`/`fmul.4s`/`fdiv.4s`) + `n % 4` epilogue
    is bit-for-bit identical to scalar `f32` for all `n : Nat`. -/
theorem neon4s_binop_bit_exact_equiv_scalar (alu : F32Alu) (op : BinOp) (a b out : F32Mem) (n : Nat) :
    runNeon4sBinOp alu op a b out n = runScalarBinOp alu op a b out n :=
  execSimdWithEpilogue_equiv_scalar alu 4 (emitNeon4sBinChunk op) (.scalar_bin op)
    (fun ma mb _ i => alu.evalBinOp op (ma i) (mb i))
    (execNeon4sBinChunk_spec alu op) (fun _ _ => rfl) (initMachine a b out out) n
/-- x86-64 AVX2 8-wide (`vaddps`/`vsubps`/`vmulps`/`vdivps`) + `n % 8` epilogue
    is bit-for-bit identical to scalar `f32` for all `n : Nat`. -/
theorem avx2_binop_bit_exact_equiv_scalar (alu : F32Alu) (op : BinOp) (a b out : F32Mem) (n : Nat) :
    runAvx2BinOp alu op a b out n = runScalarBinOp alu op a b out n :=
  execSimdWithEpilogue_equiv_scalar alu 8 (emitAvx2BinChunk op) (.scalar_bin op)
    (fun ma mb _ i => alu.evalBinOp op (ma i) (mb i))
    (execAvx2BinChunk_spec alu op) (fun _ _ => rfl) (initMachine a b out out) n
theorem neon4s_equiv_avx2_all_ops (alu : F32Alu) (op : BinOp) (a b out : F32Mem) (n i : Nat) :
    runNeon4sBinOp alu op a b out n i = runAvx2BinOp alu op a b out n i := by
  rw [neon4s_binop_bit_exact_equiv_scalar, avx2_binop_bit_exact_equiv_scalar]
theorem binop_frame_preserved_oob (alu : F32Alu) (op : BinOp) (a b out : F32Mem) (n i : Nat) (hi : n ≤ i) :
    runNeon4sBinOp alu op a b out n i = out i ∧ runAvx2BinOp alu op a b out n i = out i := by
  rw [neon4s_binop_bit_exact_equiv_scalar, avx2_binop_bit_exact_equiv_scalar]; unfold runScalarBinOp
  rw [execScalarLoop_spec alu (.scalar_bin op) (fun ma mb _ j => alu.evalBinOp op (ma j) (mb j))
    (fun _ _ => rfl)]
  simp only [initMachine, rangeSpec]; split <;> first | omega | exact ⟨rfl, rfl⟩

/-! ## Section 5: `@approx` FMA Contraction Gate (`fmla.4s` / `vfmadd231ps`) & Master Theorem -/
def mulAddSpecFn (alu : F32Alu) (aa : Bool) (a b c : F32Mem) (i : Nat) : F32Bits :=
  if aa then alu.ffma (a i) (b i) (c i) else alu.fadd (alu.fmul (a i) (b i)) (c i)
def mkScalarMulAdd (aa : Bool) (i : Nat) : SimdInstr := if aa then .scalar_fma i else .scalar_muladd i
def emitNeon4sMulAddChunk (aa : Bool) (b : Nat) : List SimdInstr :=
  if aa then [.neon_ld_abc b, .neon_fmla_4s, .neon_st_4s b]
  else [.neon_ld_abc b, .neon_fmul_4s, .neon_fadd_acc_4s, .neon_st_4s b]
def emitNeon4sMulAdd (aa : Bool) (n : Nat) : List SimdInstr :=
  emitTrips (emitNeon4sMulAddChunk aa) 4 0 (n / 4) ++ emitScalarLoop (mkScalarMulAdd aa) (4 * (n / 4)) (n % 4)
def emitAvx2MulAddChunk (aa : Bool) (b : Nat) : List SimdInstr :=
  if aa then [.avx2_ld_abc b, .avx2_vfmadd231ps, .avx2_st_ps b]
  else [.avx2_ld_abc b, .avx2_vmulps, .avx2_vaddps_acc, .avx2_st_ps b]
def emitAvx2MulAdd (aa : Bool) (n : Nat) : List SimdInstr :=
  emitTrips (emitAvx2MulAddChunk aa) 8 0 (n / 8) ++ emitScalarLoop (mkScalarMulAdd aa) (8 * (n / 8)) (n % 8)
theorem noFma_append {p1 p2 : List SimdInstr} (h1 : noFma p1) (h2 : noFma p2) :
    noFma (p1 ++ p2) := fun ins h => (List.mem_append.mp h).elim (h1 ins) (h2 ins)
theorem noFma_emitTrips (chunk : Nat → List SimdInstr) (step : Nat) (hc : ∀ b, noFma (chunk b))
    (s t : Nat) : noFma (emitTrips chunk step s t) := by
  induction t generalizing s with
  | zero => intro _ h; cases h | succ _ ih => exact noFma_append (hc s) (ih (s + step))
theorem noFma_emitScalarLoop (mk : Nat → SimdInstr) (hmk : ∀ i, usesFmaInstr (mk i) = false)
    (s n : Nat) : noFma (emitScalarLoop mk s n) := by
  induction n generalizing s with
  | zero => intro _ h; cases h
  | succ _ ih => intro ins h; rcases List.mem_cons.mp h with rfl | h; exact hmk s; exact ih (s + 1) ins h
theorem emitNeon4sMulAdd_false_noFma (n : Nat) : noFma (emitNeon4sMulAdd false n) := by
  apply noFma_append (noFma_emitTrips _ 4 _ 0 (n / 4)) (noFma_emitScalarLoop _ (fun _ => rfl) _ _)
  intro b ins h; simp only [emitNeon4sMulAddChunk, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> rfl
theorem emitAvx2MulAdd_false_noFma (n : Nat) : noFma (emitAvx2MulAdd false n) := by
  apply noFma_append (noFma_emitTrips _ 8 _ 0 (n / 8)) (noFma_emitScalarLoop _ (fun _ => rfl) _ _)
  intro b ins h; simp only [emitAvx2MulAddChunk, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> rfl
theorem noFma_implies_hasFma_false {p : List SimdInstr} (h : noFma p) : hasFma p = false := by
  unfold hasFma; cases hAny : p.any usesFmaInstr with
  | false => rfl
  | true => rcases List.any_eq_true.mp hAny with ⟨ins, hm, hf⟩; rw [h ins hm] at hf; cases hf
/-- Gate Iff (NEON): for `n ≥ 4`, `fmla.4s` is emitted iff `allow_approx = true`. -/
theorem emitNeon4sMulAdd_fma_iff_approx (aa : Bool) (n : Nat) (hn : 4 ≤ n) :
    hasFma (emitNeon4sMulAdd aa n) = true ↔ aa = true := by
  cases aa with
  | false => simp [noFma_implies_hasFma_false (emitNeon4sMulAdd_false_noFma n)]
  | true =>
      refine ⟨fun _ => rfl, fun _ => ?_⟩; unfold hasFma emitNeon4sMulAdd
      rcases (⟨n / 4 - 1, by omega⟩ : ∃ k, n / 4 = k + 1) with ⟨k, hk⟩
      rw [hk]; simp [emitTrips, emitNeon4sMulAddChunk, usesFmaInstr]
/-- Gate Iff (AVX2): for `n ≥ 8`, `vfmadd231ps` is emitted iff `allow_approx = true`. -/
theorem emitAvx2MulAdd_fma_iff_approx (aa : Bool) (n : Nat) (hn : 8 ≤ n) :
    hasFma (emitAvx2MulAdd aa n) = true ↔ aa = true := by
  cases aa with
  | false => simp [noFma_implies_hasFma_false (emitAvx2MulAdd_false_noFma n)]
  | true =>
      refine ⟨fun _ => rfl, fun _ => ?_⟩; unfold hasFma emitAvx2MulAdd
      rcases (⟨n / 8 - 1, by omega⟩ : ∃ k, n / 8 = k + 1) with ⟨k, hk⟩
      rw [hk]; simp [emitTrips, emitAvx2MulAddChunk, usesFmaInstr]
theorem execScalarMulAdd_step (alu : F32Alu) (aa : Bool) (st : MachineState) (i : Nat) :
    (execInstr alu st (mkScalarMulAdd aa i)).out =
      writeMem1 st.out i (mulAddSpecFn alu aa st.bufA st.bufB st.bufC i) := by cases aa <;> rfl
theorem execNeon4sMulAddChunk_spec (alu : F32Alu) (aa : Bool) (st : MachineState) (b : Nat) :
    (execProg alu st (emitNeon4sMulAddChunk aa b)).out =
      rangeSpec (mulAddSpecFn alu aa st.bufA st.bufB st.bufC) st.out b 4 := by
  cases aa
  · exact Vec.store_eq_rangeSpec (w := 4) st.out b (mulAddSpecFn alu false st.bufA st.bufB st.bufC)
  · exact Vec.store_eq_rangeSpec (w := 4) st.out b (mulAddSpecFn alu true st.bufA st.bufB st.bufC)
theorem execAvx2MulAddChunk_spec (alu : F32Alu) (aa : Bool) (st : MachineState) (b : Nat) :
    (execProg alu st (emitAvx2MulAddChunk aa b)).out =
      rangeSpec (mulAddSpecFn alu aa st.bufA st.bufB st.bufC) st.out b 8 := by
  cases aa
  · exact Vec.store_eq_rangeSpec (w := 8) st.out b (mulAddSpecFn alu false st.bufA st.bufB st.bufC)
  · exact Vec.store_eq_rangeSpec (w := 8) st.out b (mulAddSpecFn alu true st.bufA st.bufB st.bufC)
def runScalarMulAdd (alu : F32Alu) (aa : Bool) (a b c out : F32Mem) (n : Nat) : F32Mem :=
  (execProg alu (initMachine a b c out) (emitScalarLoop (mkScalarMulAdd aa) 0 n)).out
def runNeon4sMulAdd (alu : F32Alu) (aa : Bool) (a b c out : F32Mem) (n : Nat) : F32Mem :=
  (execProg alu (initMachine a b c out) (emitNeon4sMulAdd aa n)).out
def runAvx2MulAdd (alu : F32Alu) (aa : Bool) (a b c out : F32Mem) (n : Nat) : F32Mem :=
  (execProg alu (initMachine a b c out) (emitAvx2MulAdd aa n)).out
theorem neon4s_muladd_bit_exact_equiv_scalar (alu : F32Alu) (aa : Bool)
    (a b c out : F32Mem) (n : Nat) :
    runNeon4sMulAdd alu aa a b c out n = runScalarMulAdd alu aa a b c out n :=
  execSimdWithEpilogue_equiv_scalar alu 4 (emitNeon4sMulAddChunk aa) (mkScalarMulAdd aa)
    (mulAddSpecFn alu aa) (execNeon4sMulAddChunk_spec alu aa) (execScalarMulAdd_step alu aa)
    (initMachine a b c out) n
theorem avx2_muladd_bit_exact_equiv_scalar (alu : F32Alu) (aa : Bool)
    (a b c out : F32Mem) (n : Nat) :
    runAvx2MulAdd alu aa a b c out n = runScalarMulAdd alu aa a b c out n :=
  execSimdWithEpilogue_equiv_scalar alu 8 (emitAvx2MulAddChunk aa) (mkScalarMulAdd aa)
    (mulAddSpecFn alu aa) (execAvx2MulAddChunk_spec alu aa) (execScalarMulAdd_step alu aa)
    (initMachine a b c out) n
/-- Negative Control: `@approx` (`fmla.4s` / `vfmadd231ps`) diverges from strict scalar `f32`. -/
theorem approx_fma_diverges_from_strict_scalar :
    let a : F32Mem := fun _ => witnessA; let b : F32Mem := fun _ => witnessB
    let c : F32Mem := fun _ => witnessC; let z : F32Mem := fun _ => 0
    runNeon4sMulAdd concreteF32Alu true a b c z 4 0 ≠
      runScalarMulAdd concreteF32Alu false a b c z 4 0 ∧
    runAvx2MulAdd concreteF32Alu true a b c z 8 0 ≠
      runScalarMulAdd concreteF32Alu false a b c z 8 0 := by
  dsimp only; rw [neon4s_muladd_bit_exact_equiv_scalar, avx2_muladd_bit_exact_equiv_scalar]
  unfold runScalarMulAdd
  simp only [execScalarLoop_spec concreteF32Alu _ _ (execScalarMulAdd_step concreteF32Alu true),
    execScalarLoop_spec concreteF32Alu _ _ (execScalarMulAdd_step concreteF32Alu false),
    initMachine, rangeSpec, mulAddSpecFn, Nat.zero_le, Nat.zero_add,
    Nat.zero_lt_succ, and_self, ↓reduceIte, Bool.false_eq_true]
  exact concrete_fma_diverges_from_unfused

/-- Master W107 Soundness Theorem: bundles packed `S1Arr` 4-byte `f32` layout soundness,
    strict IEEE-754 binary32 NEON `.4s` and AVX2 `*ps` bit-exact equivalence for all `n : Nat`,
    and `@approx` FMA contraction gate enforcement. -/
theorem w107_packed_f32_neon4s_avx2_master_soundness
    (alu : F32Alu) (op : BinOp) (a b c out : F32Mem) (n : Nat) :
    (∀ i j k, i ≠ j → ¬(inPackedSpan i k ∧ inPackedSpan j k)) ∧
    2 * packedF32Bytes n = boxedWordBytes n ∧ dropElemRcOps S1_ARR_AUX_PACKED_F32_FLAT n = 0 ∧
    runNeon4sBinOp alu op a b out n = runScalarBinOp alu op a b out n ∧
    runAvx2BinOp alu op a b out n = runScalarBinOp alu op a b out n ∧
    noFma (emitNeon4sMulAdd false n) ∧ noFma (emitAvx2MulAdd false n) ∧
    runNeon4sMulAdd alu false a b c out n = runScalarMulAdd alu false a b c out n ∧
    runAvx2MulAdd alu false a b c out n = runScalarMulAdd alu false a b c out n ∧
    (∀ aa, 4 ≤ n → (hasFma (emitNeon4sMulAdd aa n) = true ↔ aa = true)) ∧
    (∀ aa, 8 ≤ n → (hasFma (emitAvx2MulAdd aa n) = true ↔ aa = true)) :=
  ⟨packedF32Offset_disjoint, (packedF32_halves_footprint n).1, packedF32_drop_zero_elem_rc n,
   neon4s_binop_bit_exact_equiv_scalar alu op a b out n,
   avx2_binop_bit_exact_equiv_scalar alu op a b out n,
   emitNeon4sMulAdd_false_noFma n, emitAvx2MulAdd_false_noFma n,
   neon4s_muladd_bit_exact_equiv_scalar alu false a b c out n,
   avx2_muladd_bit_exact_equiv_scalar alu false a b c out n,
   fun aa hn => emitNeon4sMulAdd_fma_iff_approx aa n hn,
   fun aa hn => emitAvx2MulAdd_fma_iff_approx aa n hn⟩

end ZedVerify.W107PackedF32Neon4sAvx2Sound
