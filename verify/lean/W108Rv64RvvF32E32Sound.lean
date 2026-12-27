/-
  Wave 108 — Zero-Trust Lean 4.36 Formal Proof (`w108_11_W108Rv64RvvF32E32Sound`)
  Repository: ZedPL/zedc — Module: verify/lean/W108Rv64RvvF32E32Sound.lean
  Formally proves RISC-V 64 RVV `SEW=32` (`e32`) `vsetvli` strip-mining soundness
  for arbitrary hardware `VLMAX >= 1`:
    1. Exact termination in `ceil(n / VLMAX)` iterations.
    2. Exact index coverage: every `0 <= i < n` visited once, zero OOB lane accesses.
    3. Strict non-contraction when `allow_approx = false` (forbids `vfmacc.vv`,
       plus constructive IEEE-754 binary32 RNE witness showing FMA divergence).
    4. Bit-exact equivalence with scalar `f32` (`fadd.s`/`fsub.s`/`fmul.s`)
       and Vector-Length-Agnostic (VLA) invariance across any `VLMAX1, VLMAX2 >= 1`.
  Pure Lean 4 core + `Init` (zero external imports, zero trust escapes).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W108Rv64RvvF32E32Sound.lean
-/
namespace ZedVerify.W108Rv64RvvF32E32Sound

/-! ## Section 1: IEEE-754 Binary32 (`f32`) Model & Non-Contraction Separation -/
abbrev F32Bits := UInt32
/-- Abstract bit-exact IEEE-754 binary32 ALU (no associativity or FMA-contraction assumptions). -/
structure F32Alu where
  fadd : F32Bits → F32Bits → F32Bits
  fsub : F32Bits → F32Bits → F32Bits
  fmul : F32Bits → F32Bits → F32Bits
  ffma : F32Bits → F32Bits → F32Bits → F32Bits
structure Dyadic where
  mant : Int
  exp  : Int
  deriving DecidableEq, Repr
def Dyadic.add (x y : Dyadic) : Dyadic :=
  if x.exp ≤ y.exp then ⟨x.mant + y.mant * Int.ofNat (2 ^ (y.exp - x.exp).toNat), x.exp⟩
  else ⟨x.mant * Int.ofNat (2 ^ (x.exp - y.exp).toNat) + y.mant, y.exp⟩
def Dyadic.mul (x y : Dyadic) : Dyadic := ⟨x.mant * y.mant, x.exp + y.exp⟩
inductive F32Val where
  | zero (neg : Bool) | inf (neg : Bool) | nan | finite (neg : Bool) (d : Dyadic)
  deriving DecidableEq, Repr
def posZero32   : F32Bits := 0x00000000
def negZero32   : F32Bits := 0x80000000
def posInf32    : F32Bits := 0x7f800000
def negInf32    : F32Bits := 0xff800000
def canonQNaN32 : F32Bits := 0x7fc00000
def encodeZero32 (neg : Bool) : F32Bits := if neg then negZero32 else posZero32
def encodeInf32  (neg : Bool) : F32Bits := if neg then negInf32 else posInf32
def decodeF32 (b : F32Bits) : F32Val :=
  let neg := (b >>> 31) != 0; let exp := ((b >>> 23) &&& 0xff).toNat; let frac := (b &&& 0x7fffff).toNat
  if exp == 255 then if frac == 0 then .inf neg else .nan
  else if exp == 0 then
    if frac == 0 then .zero neg
    else .finite neg ⟨if neg then -(Int.ofNat frac) else Int.ofNat frac, -149⟩
  else
    let sig := (2 ^ 23) + frac
    .finite neg ⟨if neg then -(Int.ofNat sig) else Int.ofNat sig, Int.ofNat exp - 150⟩
def packF32 (neg : Bool) (sig : Nat) (exp : Int) : F32Bits :=
  if sig == 0 then encodeZero32 neg
  else if exp > 104 then encodeInf32 neg
  else
    let sbit : F32Bits := if neg then ((1 : F32Bits) <<< 31) else 0
    if exp == -149 && sig < 2 ^ 23 then sbit ||| UInt32.ofNat sig
    else sbit ||| (UInt32.ofNat (exp + 150).toNat <<< 23) ||| UInt32.ofNat (sig - 2 ^ 23)
def roundShiftRNE (m k : Nat) : Nat :=
  if k == 0 then m
  else
    let q := m / (2 ^ k); let r := m % (2 ^ k); let half := 2 ^ (k - 1)
    if r > half then q + 1 else if r < half then q else if q % 2 == 1 then q + 1 else q
def roundDyadic32RNE (d : Dyadic) (zeroSign : Bool := false) : F32Bits :=
  if d.mant == 0 then encodeZero32 zeroSign
  else
    let neg := d.mant < 0; let m := d.mant.natAbs
    let targetExp : Int := max (d.exp + Int.ofNat (Nat.log2 m) - 23) (-149)
    let (rSig, fExp) : Nat × Int :=
      if d.exp ≥ targetExp then (m * (2 ^ (d.exp - targetExp).toNat), targetExp)
      else
        let rs := roundShiftRNE m (targetExp - d.exp).toNat
        if rs == 2 ^ 24 then (2 ^ 23, targetExp + 1) else (rs, targetExp)
    packF32 neg rSig fExp
def ieee32Add (a b : F32Bits) : F32Bits :=
  match decodeF32 a, decodeF32 b with
  | .nan, _ | _, .nan => canonQNaN32
  | .inf sa, .inf sb => if sa == sb then encodeInf32 sa else canonQNaN32
  | .inf sa, _ => encodeInf32 sa
  | _, .inf sb => encodeInf32 sb
  | .zero sa, .zero sb => encodeZero32 (sa && sb)
  | .zero _, .finite _ _ => b
  | .finite _ _, .zero _ => a
  | .finite _ da, .finite _ db => roundDyadic32RNE (Dyadic.add da db) false
def ieee32Sub (a b : F32Bits) : F32Bits := ieee32Add a (b ^^^ 0x80000000)
def ieee32Mul (a b : F32Bits) : F32Bits :=
  match decodeF32 a, decodeF32 b with
  | .nan, _ | _, .nan | .inf _, .zero _ | .zero _, .inf _ => canonQNaN32
  | .inf sa, .inf sb | .inf sa, .finite sb _ | .finite sa _, .inf sb => encodeInf32 (sa != sb)
  | .zero sa, .zero sb | .zero sa, .finite sb _ | .finite sa _, .zero sb => encodeZero32 (sa != sb)
  | .finite sa da, .finite sb db => roundDyadic32RNE (Dyadic.mul da db) (sa != sb)
/-- Single-rounding IEEE-754 binary32 fused multiply-add `round(a * b + c)`. -/
def ieee32Fma (a b c : F32Bits) : F32Bits :=
  match decodeF32 a, decodeF32 b, decodeF32 c with
  | .nan, _, _ | _, .nan, _ | _, _, .nan => canonQNaN32
  | .inf _, .zero _, _ | .zero _, .inf _, _ => canonQNaN32
  | .inf sa, .inf sb, .inf sc | .inf sa, .finite sb _, .inf sc
  | .finite sa _, .inf sb, .inf sc => if (sa != sb) == sc then encodeInf32 sc else canonQNaN32
  | .inf sa, .inf sb, _ | .inf sa, .finite sb _, _ | .finite sa _, .inf sb, _ => encodeInf32 (sa != sb)
  | _, _, .inf sc => encodeInf32 sc
  | .zero sa, .zero sb, .zero sc | .zero sa, .finite sb _, .zero sc
  | .finite sa _, .zero sb, .zero sc => encodeZero32 ((sa != sb) && sc)
  | .zero _, _, .finite _ _ | _, .zero _, .finite _ _ => c
  | .finite sa da, .finite sb db, .zero sc =>
      let prod := Dyadic.mul da db
      if prod.mant == 0 then encodeZero32 ((sa != sb) && sc) else roundDyadic32RNE prod (sa != sb)
  | .finite _ da, .finite _ db, .finite _ dc =>
      roundDyadic32RNE (Dyadic.add (Dyadic.mul da db) dc) false
def concreteF32Alu : F32Alu :=
  { fadd := ieee32Add, fsub := ieee32Sub, fmul := ieee32Mul, ffma := ieee32Fma }
/-- Binary32 catastrophic cancellation witness: `a = b = 1 + 2^-23`, `c = -(1 + 2^-22)`.
    Unfused `round(round(a*b) + c) = +0.0`, while FMA `round(a*b + c) = 2^-46`. -/
def witnessA32 : F32Bits := 0x3f800001
def witnessB32 : F32Bits := 0x3f800001
def witnessC32 : F32Bits := 0xbf800002
def twoPowNeg46Bits : F32Bits := 0x28800000
theorem concrete_f32_unfused_witness :
    concreteF32Alu.fadd (concreteF32Alu.fmul witnessA32 witnessB32) witnessC32 = posZero32 := by decide
theorem concrete_f32_fma_witness :
    concreteF32Alu.ffma witnessA32 witnessB32 witnessC32 = twoPowNeg46Bits := by decide
theorem concrete_f32_fma_diverges_from_unfused :
    concreteF32Alu.ffma witnessA32 witnessB32 witnessC32 ≠
      concreteF32Alu.fadd (concreteF32Alu.fmul witnessA32 witnessB32) witnessC32 := by decide

/-! ## Section 2: RVV `SEW=32` Config, `vsetvli`, & Exact `ceil(n / VLMAX)` Termination -/
inductive Lmul where | m1 | m2 | m4 | m8 deriving DecidableEq, Repr
def Lmul.factor : Lmul → Nat | .m1 => 1 | .m2 => 2 | .m4 => 4 | .m8 => 8
structure RvvE32Config where
  vlen  : Nat
  lmul  : Lmul
  hvlen : vlen ≥ 32
def RvvE32Config.sew (_ : RvvE32Config) : Nat := 32
def RvvE32Config.vlmax (cfg : RvvE32Config) : Nat := (cfg.vlen / 32) * cfg.lmul.factor
theorem RvvE32Config.vlmax_pos (cfg : RvvE32Config) : 1 ≤ cfg.vlmax := by
  unfold RvvE32Config.vlmax
  have h1 : 1 ≤ cfg.vlen / 32 := by have := cfg.hvlen; omega
  have h2 : 1 ≤ cfg.lmul.factor := by cases cfg.lmul <;> decide
  exact Nat.mul_le_mul h1 h2
/-- Canonical RVV `vsetvli` rule: `vl = min(avl, VLMAX)`. -/
def vsetvli (avl vlmax : Nat) : Nat := min avl vlmax
theorem vsetvli_zero (vlmax : Nat) : vsetvli 0 vlmax = 0 := by simp [vsetvli]
theorem vsetvli_le_avl (avl vlmax : Nat) : vsetvli avl vlmax ≤ avl := Nat.min_le_left _ _
theorem vsetvli_le_vlmax (avl vlmax : Nat) : vsetvli avl vlmax ≤ vlmax := Nat.min_le_right _ _
theorem vsetvli_pos {avl vlmax : Nat} (ha : 0 < avl) (hv : 1 ≤ vlmax) : 1 ≤ vsetvli avl vlmax := by
  unfold vsetvli; omega
/-- Exact integer ceiling division `ceil(n / d)` for `d >= 1`. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d
theorem ceilDiv_zero {d : Nat} (hd : 1 ≤ d) : ceilDiv 0 d = 0 := by
  unfold ceilDiv; exact Nat.div_eq_of_lt (by omega)
theorem ceilDiv_le_one {n d : Nat} (hn : 0 < n) (hle : n ≤ d) : ceilDiv n d = 1 := by
  unfold ceilDiv
  have h1 : n + d - 1 = d + (n - 1) := by omega
  rw [h1, Nat.add_div_left _ (by omega : 0 < d)]
  have h2 : (n - 1) / d = 0 := Nat.div_eq_of_lt (by omega); omega
theorem ceilDiv_step {n d : Nat} (hgt : d < n) (hd : 1 ≤ d) :
    ceilDiv n d = 1 + ceilDiv (n - d) d := by
  unfold ceilDiv
  have h1 : n + d - 1 = (n - d + d - 1) + d := by omega
  rw [h1, Nat.add_div_right _ (by omega : 0 < d)]; omega
/-- Remaining element count after `k` `vsetvli` strip-mining iterations. -/
def remAfter (n vlmax : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => let r := remAfter n vlmax k; r - vsetvli r vlmax
/-- Exact number of `vsetvli` strip-mining iterations until `rem = 0`. -/
def stripIters (rem vlmax : Nat) (hvl : 1 ≤ vlmax) : Nat :=
  if h : rem = 0 then 0 else 1 + stripIters (rem - vsetvli rem vlmax) vlmax hvl
termination_by rem
decreasing_by
  have hp : 1 ≤ vsetvli rem vlmax := vsetvli_pos (Nat.pos_of_ne_zero h) hvl; omega
theorem stripIters_eq_ceilDiv (n vlmax : Nat) (hvl : 1 ≤ vlmax) :
    stripIters n vlmax hvl = ceilDiv n vlmax := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold stripIters; split
    · rename_i h0; subst h0; exact (ceilDiv_zero hvl).symm
    · rename_i hne
      have hpos : 0 < n := Nat.pos_of_ne_zero hne
      by_cases hle : n ≤ vlmax
      · have hv : vsetvli n vlmax = n := by unfold vsetvli; omega
        rw [hv, Nat.sub_self]
        have h0 : stripIters 0 vlmax hvl = 0 := by unfold stripIters; simp
        rw [h0, ceilDiv_le_one hpos hle]
      · have hgt : vlmax < n := by omega
        have hv : vsetvli n vlmax = vlmax := by unfold vsetvli; omega
        rw [hv, ih (n - vlmax) (by omega), ceilDiv_step hgt hvl]
theorem remAfter_eq_sub_mul (n vlmax k : Nat) : remAfter n vlmax k = n - k * vlmax := by
  induction k with
  | zero => simp [remAfter]
  | succ k ih => simp only [remAfter, ih, vsetvli]; rw [Nat.succ_mul]; omega
/-- Exact termination theorem: `remAfter n vlmax k = 0 ↔ k >= ceil(n / vlmax)`. -/
theorem strip_terminates_at_ceilDiv (n vlmax k : Nat) (hvl : 1 ≤ vlmax) :
    remAfter n vlmax k = 0 ↔ ceilDiv n vlmax ≤ k := by
  rw [remAfter_eq_sub_mul]; unfold ceilDiv; constructor
  · intro h
    have hle : n ≤ k * vlmax := by omega
    have hlt : n + vlmax - 1 < (k + 1) * vlmax := by rw [Nat.succ_mul]; omega
    have hdiv : (n + vlmax - 1) / vlmax < k + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
    omega
  · intro h
    by_cases hn : n = 0
    · subst hn; simp
    · have h1 : n + vlmax - 1 < ((n + vlmax - 1) / vlmax + 1) * vlmax := by
        have hmod := Nat.div_add_mod (n + vlmax - 1) vlmax
        have hlt := Nat.mod_lt (n + vlmax - 1) (by omega : 0 < vlmax)
        rw [Nat.succ_mul, Nat.mul_comm]; omega
      have hle2 : ((n + vlmax - 1) / vlmax) * vlmax ≤ k * vlmax := Nat.mul_le_mul_right vlmax h
      have hsub : n ≤ ((n + vlmax - 1) / vlmax) * vlmax := by rw [Nat.succ_mul] at h1; omega
      omega

/-! ## Section 3: Exact Index Coverage & Zero Out-of-Bounds Lane Accesses -/
def stripLaneIndices (base vl : Nat) : List Nat := (List.range vl).map (base + ·)
/-- Full ordered trace of element indices accessed across all `vsetvli` strip iterations. -/
def visitedIndices (base rem vlmax : Nat) (hvl : 1 ≤ vlmax) : List Nat :=
  if _h : rem = 0 then []
  else
    let vl := vsetvli rem vlmax
    stripLaneIndices base vl ++ visitedIndices (base + vl) (rem - vl) vlmax hvl
termination_by rem
decreasing_by
  have hp : 1 ≤ vsetvli rem vlmax := vsetvli_pos (Nat.pos_of_ne_zero _h) hvl; omega
private theorem map_range_add (base a b : Nat) :
    (List.range a).map (base + ·) ++ (List.range b).map (base + a + ·) =
      (List.range (a + b)).map (base + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, ← List.append_assoc, ih]
    rw [Nat.add_succ, List.range_succ, List.map_append]; simp [Nat.add_assoc]
theorem visitedIndices_eq_range (base rem vlmax : Nat) (hvl : 1 ≤ vlmax) :
    visitedIndices base rem vlmax hvl = (List.range rem).map (base + ·) := by
  induction rem using Nat.strongRecOn generalizing base with
  | ind rem ih =>
    unfold visitedIndices; split
    · rename_i h0; subst h0; rfl
    · rename_i hne
      have hp : 1 ≤ vsetvli rem vlmax := vsetvli_pos (Nat.pos_of_ne_zero hne) hvl
      have hle : vsetvli rem vlmax ≤ rem := vsetvli_le_avl rem vlmax
      dsimp only [stripLaneIndices]
      rw [ih (rem - vsetvli rem vlmax) (by omega) (base + vsetvli rem vlmax)]
      rw [map_range_add, Nat.add_sub_cancel' hle]
theorem visitedIndices_zero_eq_range (n vlmax : Nat) (hvl : 1 ≤ vlmax) :
    visitedIndices 0 n vlmax hvl = List.range n := by
  rw [visitedIndices_eq_range]
  have h : (fun x : Nat => 0 + x) = id := funext Nat.zero_add
  rw [h, List.map_id]
/-- Every active lane `l < vl` is strictly within both hardware `VLMAX` and array bound `n`. -/
theorem active_lane_in_bounds {base rem vlmax n l : Nat}
    (hinv : base + rem = n) (hl : l < vsetvli rem vlmax) : l < vlmax ∧ base + l < n := by
  have h1 := vsetvli_le_vlmax rem vlmax; have h2 := vsetvli_le_avl rem vlmax; omega
/-- Every visited index is strictly in bounds `[0, n)`. -/
theorem visitedIndices_all_in_bounds (n vlmax : Nat) (hvl : 1 ≤ vlmax) :
    ∀ idx ∈ visitedIndices 0 n vlmax hvl, idx < n := by
  rw [visitedIndices_zero_eq_range]; intro idx hmem; exact List.mem_range.mp hmem
private theorem list_range_count_lt (n i : Nat) (hi : i < n) : (List.range n).count i = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.count_append]
    by_cases heq : i = n
    · subst heq; have hnot : i ∉ List.range i := by simp [List.mem_range]
      rw [List.count_eq_zero.mpr hnot]; simp
    · have hlt : i < n := by omega
      have hne : n ≠ i := by omega
      rw [ih hlt]; simp [hne]
private theorem list_range_count_ge (n i : Nat) (hi : n ≤ i) : (List.range n).count i = 0 := by
  apply List.count_eq_zero.mpr; intro hmem; have := List.mem_range.mp hmem; omega
/-- Every index `0 <= i < n` is visited exactly once, and no out-of-bounds index is visited. -/
theorem visitedIndices_exact_once (n vlmax : Nat) (hvl : 1 ≤ vlmax) :
    (∀ i, i < n → (visitedIndices 0 n vlmax hvl).count i = 1) ∧
    (∀ i, n ≤ i → (visitedIndices 0 n vlmax hvl).count i = 0) := by
  rw [visitedIndices_zero_eq_range]
  exact ⟨fun i hi => list_range_count_lt n i hi, fun i hi => list_range_count_ge n i hi⟩

/-! ## Section 4: RVV `e32` Instruction-Stream Machine & Non-Contraction Gate -/
abbrev Mem32 := Nat → F32Bits
def Mem32.write (m : Mem32) (idx : Nat) (v : F32Bits) : Mem32 := fun i => if i = idx then v else m i
inductive BufId where | bufA | bufB | bufC deriving DecidableEq, Repr
inductive RvvE32Op where | fadd | fsub | fmul | mulAdd deriving DecidableEq, Repr
inductive RvvE32Inst where
  | vsetvliE32 (avl vlmax : Nat)
  | vle32      (dst : Fin 4) (src : BufId) (base : Nat)
  | vfaddVv    (dst s1 s2 : Fin 4)
  | vfsubVv    (dst s1 s2 : Fin 4)
  | vfmulVv    (dst s1 s2 : Fin 4)
  | vfmaccVv   (dst s1 s2 : Fin 4)
  | vse32      (src : Fin 4) (base : Nat)
  deriving DecidableEq, Repr
/-- Strict non-contracting instruction predicate: forbids `vfmacc.vv` FMA contraction. -/
def isNonContractInst : RvvE32Inst → Prop | .vfmaccVv _ _ _ => False | _ => True
def noFmaContract : List RvvE32Inst → Prop
  | [] => True | inst :: rest => isNonContractInst inst ∧ noFmaContract rest
theorem noFmaContract_append {p1 p2 : List RvvE32Inst}
    (h1 : noFmaContract p1) (h2 : noFmaContract p2) : noFmaContract (p1 ++ p2) := by
  induction p1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩
structure RvvMachine where
  vl   : Nat
  bufA : Mem32
  bufB : Mem32
  bufC : Mem32
  out  : Mem32
  vreg : Fin 4 → Nat → F32Bits
def initRvvMachine (a b c out : Mem32) : RvvMachine :=
  { vl := 0, bufA := a, bufB := b, bufC := c, out := out, vreg := fun _ _ => posZero32 }
def readBuf32 (st : RvvMachine) : BufId → Mem32
  | .bufA => st.bufA | .bufB => st.bufB | .bufC => st.bufC
def setVreg (regs : Fin 4 → Nat → F32Bits) (r : Fin 4) (v : Nat → F32Bits) :
    Fin 4 → Nat → F32Bits := fun k => if k = r then v else regs k
/-- Active-lane-only `vle32.v`: loads `src[base + l]` for `l < vl`, zeroes tail `l >= vl`. -/
def loadVle32 (m : Mem32) (base vl : Nat) : Nat → F32Bits :=
  fun l => if l < vl then m (base + l) else posZero32
/-- Active-lane-only `vse32.v`: writes ONLY `base <= i < base + vl`; leaves all other `i` intact. -/
def storeVse32 (m : Mem32) (base vl : Nat) (v : Nat → F32Bits) : Mem32 :=
  fun i => if base ≤ i ∧ i < base + vl then v (i - base) else m i
def execRvvInst (alu : F32Alu) (st : RvvMachine) : RvvE32Inst → RvvMachine
  | .vsetvliE32 avl vlmax => { st with vl := vsetvli avl vlmax }
  | .vle32 dst src base =>
      { st with vreg := setVreg st.vreg dst (loadVle32 (readBuf32 st src) base st.vl) }
  | .vfaddVv dst s1 s2 => { st with vreg := setVreg st.vreg dst (fun l =>
      if l < st.vl then alu.fadd (st.vreg s1 l) (st.vreg s2 l) else posZero32) }
  | .vfsubVv dst s1 s2 => { st with vreg := setVreg st.vreg dst (fun l =>
      if l < st.vl then alu.fsub (st.vreg s1 l) (st.vreg s2 l) else posZero32) }
  | .vfmulVv dst s1 s2 => { st with vreg := setVreg st.vreg dst (fun l =>
      if l < st.vl then alu.fmul (st.vreg s1 l) (st.vreg s2 l) else posZero32) }
  | .vfmaccVv dst s1 s2 => { st with vreg := setVreg st.vreg dst (fun l =>
      if l < st.vl then alu.ffma (st.vreg s1 l) (st.vreg s2 l) (st.vreg dst l) else posZero32) }
  | .vse32 src base => { st with out := storeVse32 st.out base st.vl (st.vreg src) }
def execRvvProg (alu : F32Alu) (st : RvvMachine) : List RvvE32Inst → RvvMachine
  | [] => st | inst :: rest => execRvvProg alu (execRvvInst alu st inst) rest
theorem execRvvProg_append (alu : F32Alu) (st : RvvMachine) (p1 p2 : List RvvE32Inst) :
    execRvvProg alu st (p1 ++ p2) = execRvvProg alu (execRvvProg alu st p1) p2 := by
  induction p1 generalizing st with | nil => rfl | cons inst rest ih => exact ih (execRvvInst alu st inst)
/-- Emit one RVV `SEW=32` strip-mining body. When `allow_approx = false`, `.mulAdd` lowers
    strictly to unfused `vfmul.vv` + `vfadd.vv` (never `vfmacc.vv`). -/
def lowerStripInsts (allow_approx : Bool) (op : RvvE32Op) (base rem vlmax : Nat) : List RvvE32Inst :=
  match op with
  | .fadd => [.vsetvliE32 rem vlmax, .vle32 0 .bufA base, .vle32 1 .bufB base, .vfaddVv 3 0 1, .vse32 3 base]
  | .fsub => [.vsetvliE32 rem vlmax, .vle32 0 .bufA base, .vle32 1 .bufB base, .vfsubVv 3 0 1, .vse32 3 base]
  | .fmul => [.vsetvliE32 rem vlmax, .vle32 0 .bufA base, .vle32 1 .bufB base, .vfmulVv 3 0 1, .vse32 3 base]
  | .mulAdd =>
      if allow_approx then
        [.vsetvliE32 rem vlmax, .vle32 0 .bufA base, .vle32 1 .bufB base,
         .vle32 2 .bufC base, .vfmaccVv 2 0 1, .vse32 2 base]
      else
        [.vsetvliE32 rem vlmax, .vle32 0 .bufA base, .vle32 1 .bufB base,
         .vle32 2 .bufC base, .vfmulVv 3 0 1, .vfaddVv 3 3 2, .vse32 3 base]
def lowerRvvE32Loop (allow_approx : Bool) (op : RvvE32Op)
    (base rem vlmax : Nat) (hvl : 1 ≤ vlmax) : List RvvE32Inst :=
  if _h : rem = 0 then []
  else
    let vl := vsetvli rem vlmax
    lowerStripInsts allow_approx op base rem vlmax ++
      lowerRvvE32Loop allow_approx op (base + vl) (rem - vl) vlmax hvl
termination_by rem
decreasing_by
  have hp : 1 ≤ vsetvli rem vlmax := vsetvli_pos (Nat.pos_of_ne_zero _h) hvl; omega
theorem lowerStripInsts_noFmaContract (op : RvvE32Op) (base rem vlmax : Nat) :
    noFmaContract (lowerStripInsts false op base rem vlmax) := by
  cases op <;> simp [lowerStripInsts, noFmaContract, isNonContractInst]
/-- Strict non-contraction theorem: `allow_approx = false` emits zero `vfmacc.vv` instructions. -/
theorem lowerRvvE32Loop_noFmaContract (op : RvvE32Op) (base rem vlmax : Nat) (hvl : 1 ≤ vlmax) :
    noFmaContract (lowerRvvE32Loop false op base rem vlmax hvl) := by
  induction rem using Nat.strongRecOn generalizing base with
  | ind rem ih =>
    unfold lowerRvvE32Loop; split
    · trivial
    · rename_i hne
      have hp : 1 ≤ vsetvli rem vlmax := vsetvli_pos (Nat.pos_of_ne_zero hne) hvl
      exact noFmaContract_append (lowerStripInsts_noFmaContract op base rem vlmax)
        (ih (rem - vsetvli rem vlmax) (by omega) (base + vsetvli rem vlmax))

/-! ## Section 5: Scalar `f32` Equivalence, Frame Safety & VLA Invariance -/
def evalScalarOp (alu : F32Alu) (op : RvvE32Op) (a b c : F32Bits) : F32Bits :=
  match op with
  | .fadd => alu.fadd a b | .fsub => alu.fsub a b
  | .fmul => alu.fmul a b | .mulAdd => alu.fadd (alu.fmul a b) c
def scalarF32Loop (alu : F32Alu) (op : RvvE32Op) (a b c out : Mem32) : Nat → Nat → Mem32
  | _, 0 => out
  | base, k + 1 =>
    scalarF32Loop alu op a b c
      (out.write base (evalScalarOp alu op (a base) (b base) (c base))) (base + 1) k
theorem scalarF32Loop_eval (alu : F32Alu) (op : RvvE32Op) (a b c out : Mem32) (base k i : Nat) :
    scalarF32Loop alu op a b c out base k i =
      if base ≤ i ∧ i < base + k then evalScalarOp alu op (a i) (b i) (c i) else out i := by
  induction k generalizing base out with
  | zero => simp only [scalarF32Loop]; split <;> first | omega | rfl
  | succ k ih =>
    simp only [scalarF32Loop]; rw [ih _ (base + 1)]
    by_cases h1 : base + 1 ≤ i ∧ i < base + 1 + k
    · have h2 : base ≤ i ∧ i < base + (k + 1) := by omega
      simp [h1, h2]
    · by_cases heq : i = base
      · subst heq; have h2 : i ≤ i ∧ i < i + (k + 1) := by omega
        simp [h1, h2, Mem32.write]
      · have h2 : ¬ (base ≤ i ∧ i < base + (k + 1)) := by omega
        simp [h1, h2, Mem32.write, heq]
theorem scalarF32Loop_split (alu : F32Alu) (op : RvvE32Op) (a b c out : Mem32) (base k1 k2 : Nat) :
    scalarF32Loop alu op a b c out base (k1 + k2) =
      scalarF32Loop alu op a b c (scalarF32Loop alu op a b c out base k1) (base + k1) k2 := by
  funext i; rw [scalarF32Loop_eval, scalarF32Loop_eval, scalarF32Loop_eval]
  by_cases h2 : base + k1 ≤ i ∧ i < base + k1 + k2
  · have h12 : base ≤ i ∧ i < base + (k1 + k2) := by omega
    simp [h2, h12]
  · by_cases h1 : base ≤ i ∧ i < base + k1
    · have h12 : base ≤ i ∧ i < base + (k1 + k2) := by omega
      simp [h2, h1, h12]
    · have h12 : ¬ (base ≤ i ∧ i < base + (k1 + k2)) := by omega
      simp [h2, h1, h12]
/-- Single strip-mining step with `allow_approx = false` matches `vl` scalar `f32` steps. -/
theorem strip_step_eq_scalar (alu : F32Alu) (op : RvvE32Op) (st : RvvMachine) (base rem vlmax : Nat) :
    let st' := execRvvProg alu st (lowerStripInsts false op base rem vlmax)
    st'.bufA = st.bufA ∧ st'.bufB = st.bufB ∧ st'.bufC = st.bufC ∧
    st'.out = scalarF32Loop alu op st.bufA st.bufB st.bufC st.out base (vsetvli rem vlmax) := by
  cases op <;> (
    refine ⟨rfl, rfl, rfl, ?_⟩; funext i; rw [scalarF32Loop_eval]
    by_cases h : base ≤ i ∧ i < base + vsetvli rem vlmax
    · have hlt : i - base < vsetvli rem vlmax := by omega
      have hadd : base + (i - base) = i := by omega
      simp [lowerStripInsts, execRvvProg, execRvvInst, readBuf32, setVreg,
            loadVle32, storeVse32, evalScalarOp, h, hlt, hadd]
    · simp [lowerStripInsts, execRvvProg, execRvvInst, storeVse32, h])
/-- Inductive whole-loop equivalence for arbitrary `base`, `rem`, and `VLMAX >= 1`. -/
theorem rvv_e32_loop_matches_scalar_aux (alu : F32Alu) (op : RvvE32Op) (st : RvvMachine)
    (base rem vlmax : Nat) (hvl : 1 ≤ vlmax) :
    (execRvvProg alu st (lowerRvvE32Loop false op base rem vlmax hvl)).out =
      scalarF32Loop alu op st.bufA st.bufB st.bufC st.out base rem := by
  induction rem using Nat.strongRecOn generalizing st base with
  | ind rem ih =>
    unfold lowerRvvE32Loop; split
    · rename_i h0; subst h0; rfl
    · rename_i hne
      have hp : 1 ≤ vsetvli rem vlmax := vsetvli_pos (Nat.pos_of_ne_zero hne) hvl
      have hle : vsetvli rem vlmax ≤ rem := vsetvli_le_avl rem vlmax
      rw [execRvvProg_append]
      rcases strip_step_eq_scalar alu op st base rem vlmax with ⟨hA, hB, hC, hOut⟩
      rw [ih (rem - vsetvli rem vlmax) (by omega) _ (base + vsetvli rem vlmax)]
      rw [hA, hB, hC, hOut, ← scalarF32Loop_split, Nat.add_sub_cancel' hle]
/-- Whole-loop bit-exact equivalence between RVV `e32` (`allow_approx = false`) and scalar `f32`. -/
theorem rvv_e32_loop_matches_scalar_f32 (alu : F32Alu) (op : RvvE32Op) (a b c out : Mem32)
    (n vlmax : Nat) (hvl : 1 ≤ vlmax) :
    (execRvvProg alu (initRvvMachine a b c out)
      (lowerRvvE32Loop false op 0 n vlmax hvl)).out = scalarF32Loop alu op a b c out 0 n :=
  rvv_e32_loop_matches_scalar_aux alu op (initRvvMachine a b c out) 0 n vlmax hvl
/-- Out-of-bounds frame preservation: no index `i >= n` is ever modified by the RVV loop. -/
theorem rvv_e32_loop_frame_preserved (alu : F32Alu) (op : RvvE32Op) (a b c out : Mem32)
    (n vlmax i : Nat) (hvl : 1 ≤ vlmax) (hi : n ≤ i) :
    (execRvvProg alu (initRvvMachine a b c out)
      (lowerRvvE32Loop false op 0 n vlmax hvl)).out i = out i := by
  rw [rvv_e32_loop_matches_scalar_f32, scalarF32Loop_eval]; split <;> first | omega | rfl
/-- Vector-Length-Agnostic (VLA) invariance across any two `VLMAX1, VLMAX2 >= 1`. -/
theorem rvv_e32_vla_invariance (alu : F32Alu) (op : RvvE32Op) (a b c out : Mem32)
    (n vlmax1 vlmax2 : Nat) (hv1 : 1 ≤ vlmax1) (hv2 : 1 ≤ vlmax2) :
    (execRvvProg alu (initRvvMachine a b c out) (lowerRvvE32Loop false op 0 n vlmax1 hv1)).out =
    (execRvvProg alu (initRvvMachine a b c out) (lowerRvvE32Loop false op 0 n vlmax2 hv2)).out := by
  rw [rvv_e32_loop_matches_scalar_f32, rvv_e32_loop_matches_scalar_f32]
/-- Negative control: `allow_approx = true` emits `vfmacc.vv` and diverges from scalar `f32`. -/
theorem allow_approx_true_violates_noncontract_and_diverges (vlmax : Nat) (hvl : 1 ≤ vlmax) :
    ¬ noFmaContract (lowerRvvE32Loop true .mulAdd 0 1 vlmax hvl) ∧
    (execRvvProg concreteF32Alu
      (initRvvMachine (fun _ => witnessA32) (fun _ => witnessB32)
        (fun _ => witnessC32) (fun _ => posZero32))
      (lowerRvvE32Loop true .mulAdd 0 1 vlmax hvl)).out 0 ≠
    scalarF32Loop concreteF32Alu .mulAdd
      (fun _ => witnessA32) (fun _ => witnessB32) (fun _ => witnessC32) (fun _ => posZero32) 0 1 0 := by
  have hv : vsetvli 1 vlmax = 1 := by unfold vsetvli; omega
  have hloop : lowerRvvE32Loop true .mulAdd 0 1 vlmax hvl = lowerStripInsts true .mulAdd 0 1 vlmax := by
    unfold lowerRvvE32Loop; simp [hv]; unfold lowerRvvE32Loop; simp
  rw [hloop]; constructor
  · simp [lowerStripInsts, noFmaContract, isNonContractInst]
  · simp [lowerStripInsts, execRvvProg, execRvvInst, initRvvMachine, readBuf32, setVreg,
          loadVle32, storeVse32, scalarF32Loop, evalScalarOp, Mem32.write, hv]
    exact concrete_f32_fma_diverges_from_unfused
/-- Master Theorem: Combined RISC-V 64 RVV `SEW=32` (`e32`) Soundness for arbitrary `VLMAX >= 1`. -/
theorem w108_rv64_rvv_f32_e32_sound (alu : F32Alu) (op : RvvE32Op) (a b c out : Mem32)
    (n vlmax : Nat) (hvl : 1 ≤ vlmax) :
    stripIters n vlmax hvl = ceilDiv n vlmax ∧
    (∀ k, remAfter n vlmax k = 0 ↔ ceilDiv n vlmax ≤ k) ∧
    (∀ idx ∈ visitedIndices 0 n vlmax hvl, idx < n) ∧
    (∀ i, i < n → (visitedIndices 0 n vlmax hvl).count i = 1) ∧
    (∀ i, n ≤ i → (visitedIndices 0 n vlmax hvl).count i = 0) ∧
    noFmaContract (lowerRvvE32Loop false op 0 n vlmax hvl) ∧
    (execRvvProg alu (initRvvMachine a b c out)
      (lowerRvvE32Loop false op 0 n vlmax hvl)).out = scalarF32Loop alu op a b c out 0 n ∧
    (∀ i, n ≤ i →
      (execRvvProg alu (initRvvMachine a b c out)
        (lowerRvvE32Loop false op 0 n vlmax hvl)).out i = out i) :=
  ⟨stripIters_eq_ceilDiv n vlmax hvl, fun k => strip_terminates_at_ceilDiv n vlmax k hvl,
   visitedIndices_all_in_bounds n vlmax hvl, (visitedIndices_exact_once n vlmax hvl).1,
   (visitedIndices_exact_once n vlmax hvl).2, lowerRvvE32Loop_noFmaContract op 0 n vlmax hvl,
   rvv_e32_loop_matches_scalar_f32 alu op a b c out n vlmax hvl,
   fun i hi => rvv_e32_loop_frame_preserved alu op a b c out n vlmax i hvl hi⟩

end ZedVerify.W108Rv64RvvF32E32Sound
