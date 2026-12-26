/-
  Wave 70 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexB12GpuComputedOffsetAlignmentSound.lean

  CODEX_AUDIT B12 — GPU Address Provenance & Computed-Offset Byte-Alignment
  Modulus Tracking (`base + offset + disp`):
  Mirrors `zed/backend/gpu_full/zir_to_gpu_align.zed` and
  `zed/backend/gpu_full/zir_to_gpu_helpers.zed`, formalizing:
    1. GPU global/shared memory-space buffer provenance (`scalar`, `ptr space id`,
       `invalid`) across pointer arithmetic (`+`, `-`), `select`, and `phi` joins
    2. Exact mod-8 residue-set abstract domain (`BitVec 8` over `Z / 8Z`) with
       exact binary transfers (`add`, `sub`, `mul`, `and`, `or`, `xor`), unary
       negation, shift-left (including fail-closed out-of-range shift guard
       `0 <= sh <= 63`), and join (`|||`)
    3. Concrete big-step operational semantics (`EvalRel`) over 64-bit machine
       words (`BitVec 64`) and 8-byte global/shared memory access semantics
       (`execMemAccess8`) with alignment fault detection
    4. End-to-end soundness: requiring valid buffer provenance and
       `alignAccessIs8b (analyzeAlign (base + offset)) disp = true` guarantees
       `(addr + disp).toNat % 8 = 0`, eliminates all unaligned 8-byte global and
       shared memory faults, and preserves exact PTX-byte / SPIR-V-`u64`-index
       word correspondence (`(eff / 8) * 8 = eff`)
    5. Positive witnesses (including compensating non-8-aligned offset + disp)
       and 5 negative-control counterexample theorems proving each precondition
       is necessary

  Verify (zero-trust, zero warnings):
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB12GpuComputedOffsetAlignmentSound.lean
-/

namespace ZedVerify.CodexB12GpuComputedOffsetAlignmentSound

/-! ## Section 1: 64-Bit Machine Words, GPU Memory Spaces, and Address Provenance -/

/-- 64-bit GPU integer / byte-address word (`u64` / `i64` in PTX and SPIR-V). -/
abbrev Word64 := BitVec 64

/-- GPU address spaces supporting 8-byte aligned loads and stores. -/
inductive MemSpace where
  | global
  | shared
  deriving DecidableEq, Repr

/-- Exact 8-byte alignment predicate on a 64-bit byte address. -/
def Aligned8 (w : Word64) : Prop := w.toNat % 8 = 0

/-- Buffer-pointer provenance lattice (`scalar`, unique `ptr space bufId`, or `invalid`). -/
inductive Prov where
  | scalar
  | ptr (space : MemSpace) (bufId : Nat)
  | invalid
  deriving DecidableEq, Repr

/-- Provenance transfer for `lhs + rhs`: at most one operand may carry buffer provenance. -/
def provAdd (p1 p2 : Prov) : Prov :=
  match p1, p2 with
  | .scalar, .scalar => .scalar
  | .ptr s id, .scalar => .ptr s id
  | .scalar, .ptr s id => .ptr s id
  | _, _ => .invalid

/-- Provenance transfer for `lhs - rhs`: subtracting a buffer pointer is rejected. -/
def provSub (p1 p2 : Prov) : Prov :=
  match p1, p2 with
  | .scalar, .scalar => .scalar
  | .ptr s id, .scalar => .ptr s id
  | _, _ => .invalid

/-- Provenance transfer for pure scalar ops (`mul`, bitwise, `neg`, shifts). -/
def provScalarBin (p1 p2 : Prov) : Prov :=
  match p1, p2 with
  | .scalar, .scalar => .scalar
  | _, _ => .invalid

def provScalarUnary (p : Prov) : Prov :=
  match p with
  | .scalar => .scalar
  | _ => .invalid

/-- Provenance join across `select` arms or `phi` edges: both sides must agree identically. -/
def provJoin (p1 p2 : Prov) : Prov :=
  match p1, p2 with
  | .scalar, .scalar => .scalar
  | .ptr s1 id1, .ptr s2 id2 =>
      if s1 = s2 ∧ id1 = id2 then .ptr s1 id1 else .invalid
  | _, _ => .invalid

/-- Provenance transfer for `select(cond, t, f)`: condition must be scalar and arms must agree. -/
def provSelect (pc pt pf : Prov) : Prov :=
  match pc with
  | .scalar => provJoin pt pf
  | _ => .invalid

/-! ## Section 2: Exact Mod-8 Residue-Set Abstract Domain (`BitVec 8` over `Z / 8Z`) -/

/-- Exact 8-bit residue mask: bit `r` (`0 <= r < 8`) is `1` iff residue `r (mod 8)` is possible. -/
abbrev AlignMask := BitVec 8

/-- Mod-8 residue of a 64-bit word. -/
def mod8 (w : Word64) : Fin 8 := ⟨w.toNat % 8, Nat.mod_lt _ (by decide)⟩

/-- Bit membership in an 8-bit residue mask. -/
def inMask (m : AlignMask) (r : Fin 8) : Bool := m.getLsbD r.val

/-- Singleton residue mask `{r}`. -/
def singletonMask (r : Fin 8) : AlignMask := (1#8) <<< r.val

/-- Exact 8-byte aligned singleton mask `{0}` (`0x01`). -/
def aligned0Mask : AlignMask := 1#8

/-- Top residue mask `{0..7}` (`0xFF`, unknown alignment). -/
def topMask : AlignMask := 0xFF#8

/-- Concretization relation: concrete 64-bit word `w` is covered by abstract residue mask `m`. -/
def Concretizes (m : AlignMask) (w : Word64) : Prop := inMask m (mod8 w) = true

/-- Binary arithmetic/bitwise operations tracked over `Z / 8Z`. -/
inductive BinOp where
  | add | sub | mul | bitAnd | bitOr | bitXor
  deriving DecidableEq, Repr

/-- Exact residue-level binary operation on `Fin 8`. -/
def fin8Bin (op : BinOp) (r1 r2 : Fin 8) : Fin 8 :=
  match op with
  | .add    => ⟨(r1.val + r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .sub    => ⟨(r1.val + (8 - r2.val)) % 8, Nat.mod_lt _ (by decide)⟩
  | .mul    => ⟨(r1.val * r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .bitAnd => ⟨(r1.val &&& r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .bitOr  => ⟨(r1.val ||| r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .bitXor => ⟨(r1.val ^^^ r2.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Concrete 64-bit binary operation matching Low-ZIR semantics. -/
def word64Bin (op : BinOp) (a b : Word64) : Word64 :=
  match op with
  | .add    => a + b
  | .sub    => a - b
  | .mul    => a * b
  | .bitAnd => a &&& b
  | .bitOr  => a ||| b
  | .bitXor => a ^^^ b

/-- Build an 8-bit residue mask directly from a Boolean predicate on `Fin 8`. -/
def bitIf (b : Bool) (k : Nat) : AlignMask := if b then (1#8) <<< k else 0#8

def mkMask (p : Fin 8 → Bool) : AlignMask :=
  bitIf (p ⟨0, by decide⟩) 0 ||| bitIf (p ⟨1, by decide⟩) 1 |||
  bitIf (p ⟨2, by decide⟩) 2 ||| bitIf (p ⟨3, by decide⟩) 3 |||
  bitIf (p ⟨4, by decide⟩) 4 ||| bitIf (p ⟨5, by decide⟩) 5 |||
  bitIf (p ⟨6, by decide⟩) 6 ||| bitIf (p ⟨7, by decide⟩) 7

/-- Exact `Z / 8Z` binary residue-mask transfer (mirrors `align_mask_bin` in `zir_to_gpu_align.zed`). -/
def alignBinOp (op : BinOp) (ma mb : AlignMask) : AlignMask :=
  mkMask fun r =>
    (List.finRange 8).any fun r1 =>
      inMask ma r1 && (List.finRange 8).any fun r2 =>
        inMask mb r2 && decide (fin8Bin op r1 r2 = r)

/-- Exact unary negation transfer (`0 - x mod 8`). -/
def alignNeg (m : AlignMask) : AlignMask := alignBinOp .sub aligned0Mask m

/-- Exact constant shift-left transfer with fail-closed out-of-range guard (`0 <= sh <= 63`). -/
def alignShlConst (m : AlignMask) (sh : Int) : AlignMask :=
  if sh < 0 || sh > 63 then topMask
  else if sh == 0 then m
  else if sh == 1 then alignBinOp .mul m (singletonMask ⟨2, by decide⟩)
  else if sh == 2 then alignBinOp .mul m (singletonMask ⟨4, by decide⟩)
  else if m == 0#8 then 0#8 else aligned0Mask

/-- Sound dynamic shift-left transfer (union over `sh = 0, 1, 2, >= 3`). -/
def alignShlDyn (m : AlignMask) : AlignMask :=
  if m == 0#8 then 0#8
  else m ||| alignBinOp .mul m (singletonMask ⟨2, by decide⟩)
         ||| alignBinOp .mul m (singletonMask ⟨4, by decide⟩)
         ||| aligned0Mask

/-- Lattice join of two residue masks. -/
def alignJoin (m1 m2 : AlignMask) : AlignMask := m1 ||| m2

/-! ## Section 3: Modular Arithmetic & Transfer Function Soundness Lemmas -/

private theorem inMask_top : ∀ r : Fin 8, inMask topMask r = true := by decide

private theorem inMask_singleton_self : ∀ r : Fin 8, inMask (singletonMask r) r = true := by decide

private theorem inMask_aligned0_iff : ∀ r : Fin 8, inMask aligned0Mask r = true ↔ r.val = 0 := by
  decide

private theorem inMask_or (m1 m2 : AlignMask) (r : Fin 8) :
    inMask (m1 ||| m2) r = (inMask m1 r || inMask m2 r) := by
  simp [inMask]

private theorem bitIf_getLsbD (b : Bool) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    (bitIf b k).getLsbD j = (b && decide (k = j)) := by
  cases b
  · simp [bitIf]
  · simp only [bitIf, ↓reduceIte, Bool.true_and]
    have h : ∀ (a c : Fin 8), ((1#8) <<< a.val).getLsbD c.val = decide (a.val = c.val) := by
      decide
    exact h ⟨k, hk⟩ ⟨j, hj⟩

private theorem inMask_mkMask (p : Fin 8 → Bool) (r : Fin 8) :
    inMask (mkMask p) r = p r := by
  rcases r with ⟨v, hv⟩
  unfold inMask mkMask
  simp only [BitVec.getLsbD_or]
  rw [bitIf_getLsbD _ 0 v (by decide) hv, bitIf_getLsbD _ 1 v (by decide) hv,
      bitIf_getLsbD _ 2 v (by decide) hv, bitIf_getLsbD _ 3 v (by decide) hv,
      bitIf_getLsbD _ 4 v (by decide) hv, bitIf_getLsbD _ 5 v (by decide) hv,
      bitIf_getLsbD _ 6 v (by decide) hv, bitIf_getLsbD _ 7 v (by decide) hv]
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem word64_add_mod8 (a b : Word64) :
    mod8 (a + b) = fin8Bin .add (mod8 a) (mod8 b) := by
  apply Fin.ext
  change (a + b).toNat % 8 = (a.toNat % 8 + b.toNat % 8) % 8
  rw [BitVec.toNat_add]
  have hpow : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hpow, Nat.add_mod]

private theorem word64_sub_mod8 (a b : Word64) :
    mod8 (a - b) = fin8Bin .sub (mod8 a) (mod8 b) := by
  apply Fin.ext
  change (a - b).toNat % 8 = (a.toNat % 8 + (8 - b.toNat % 8)) % 8
  rw [BitVec.toNat_sub]
  have hpow : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hpow]
  have hb : b.toNat < 2 ^ 64 := b.isLt
  omega

private theorem word64_mul_mod8 (a b : Word64) :
    mod8 (a * b) = fin8Bin .mul (mod8 a) (mod8 b) := by
  apply Fin.ext
  change (a * b).toNat % 8 = (a.toNat % 8 * (b.toNat % 8)) % 8
  rw [BitVec.toNat_mul]
  have hpow : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hpow, Nat.mul_mod]

private theorem nat_and_mod8 (x y : Nat) : (x &&& y) % 8 = ((x % 8) &&& (y % 8)) % 8 := by
  have h8 : (8 : Nat) = 2 ^ 3 := by decide
  rw [h8, Nat.and_mod_two_pow]
  exact (Nat.mod_eq_of_lt (Nat.and_lt_two_pow (x % 2 ^ 3) (Nat.mod_lt y (by decide)))).symm

private theorem nat_or_mod8 (x y : Nat) : (x ||| y) % 8 = ((x % 8) ||| (y % 8)) % 8 := by
  have h8 : (8 : Nat) = 2 ^ 3 := by decide
  rw [h8, Nat.or_mod_two_pow]
  exact (Nat.mod_eq_of_lt
    (Nat.or_lt_two_pow (Nat.mod_lt x (by decide)) (Nat.mod_lt y (by decide)))).symm

private theorem nat_xor_mod8 (x y : Nat) : (x ^^^ y) % 8 = ((x % 8) ^^^ (y % 8)) % 8 := by
  have h8 : (8 : Nat) = 2 ^ 3 := by decide
  rw [h8, Nat.xor_mod_two_pow]
  exact (Nat.mod_eq_of_lt
    (Nat.xor_lt_two_pow (Nat.mod_lt x (by decide)) (Nat.mod_lt y (by decide)))).symm

private theorem word64Bin_mod8 (op : BinOp) (a b : Word64) :
    mod8 (word64Bin op a b) = fin8Bin op (mod8 a) (mod8 b) := by
  cases op with
  | add => exact word64_add_mod8 a b
  | sub => exact word64_sub_mod8 a b
  | mul => exact word64_mul_mod8 a b
  | bitAnd =>
      apply Fin.ext
      change (a &&& b).toNat % 8 = (a.toNat % 8 &&& b.toNat % 8) % 8
      rw [BitVec.toNat_and]
      exact nat_and_mod8 a.toNat b.toNat
  | bitOr =>
      apply Fin.ext
      change (a ||| b).toNat % 8 = (a.toNat % 8 ||| b.toNat % 8) % 8
      rw [BitVec.toNat_or]
      exact nat_or_mod8 a.toNat b.toNat
  | bitXor =>
      apply Fin.ext
      change (a ^^^ b).toNat % 8 = (a.toNat % 8 ^^^ b.toNat % 8) % 8
      rw [BitVec.toNat_xor]
      exact nat_xor_mod8 a.toNat b.toNat

/-- Soundness of `alignBinOp` over all 64-bit binary operations. -/
theorem alignBinOp_sound (op : BinOp) {ma mb : AlignMask} {a b : Word64}
    (ha : Concretizes ma a) (hb : Concretizes mb b) :
    Concretizes (alignBinOp op ma mb) (word64Bin op a b) := by
  unfold Concretizes alignBinOp
  rw [inMask_mkMask, List.any_eq_true]
  refine ⟨mod8 a, List.mem_finRange (mod8 a), ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨mod8 b, List.mem_finRange (mod8 b), ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨hb, ?_⟩
  rw [decide_eq_true_eq]
  exact (word64Bin_mod8 op a b).symm

/-- Soundness of unary negation (`-a = 0 - a`). -/
theorem alignNeg_sound {m : AlignMask} {a : Word64} (ha : Concretizes m a) :
    Concretizes (alignNeg m) (-a) := by
  have hzero : Concretizes aligned0Mask (0#64) := by unfold Concretizes; decide
  have hneg : (-a : Word64) = word64Bin .sub (0#64) a := by simp [word64Bin]
  rw [hneg]
  exact alignBinOp_sound .sub hzero ha

private theorem word64_shl_mod8_eq (a : Word64) (k : Nat) :
    (a <<< k).toNat % 8 = (a.toNat * 2 ^ k) % 8 := by
  rw [BitVec.toNat_shiftLeft]
  have hpow : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hpow, Nat.shiftLeft_eq]

private theorem word64_shl_ge3_mod8 (a : Word64) {k : Nat} (hk : 3 ≤ k) :
    (a <<< k).toNat % 8 = 0 := by
  rw [word64_shl_mod8_eq]
  have hdvd : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_left (2 ^ k) a.toNat))

private theorem concretizes_ne_zero {m : AlignMask} {a : Word64} (ha : Concretizes m a) :
    m ≠ 0#8 := by
  intro hzero
  subst hzero
  simp [Concretizes, inMask] at ha

private theorem shl1_mul_sound {m : AlignMask} {a : Word64} (ha : Concretizes m a) :
    Concretizes (alignBinOp .mul m (singletonMask ⟨2, by decide⟩)) (a <<< 1) := by
  have h2 : Concretizes (singletonMask ⟨2, by decide⟩) (2#64) := by unfold Concretizes; decide
  have hmul := alignBinOp_sound .mul ha h2
  have heq : mod8 (a <<< 1) = mod8 (word64Bin .mul a (2#64)) := by
    apply Fin.ext
    change (a <<< 1).toNat % 8 = (a * 2#64).toNat % 8
    rw [word64_shl_mod8_eq, BitVec.toNat_mul]
    have hpow : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hpow]; rfl
  simpa [Concretizes, heq] using hmul

private theorem shl2_mul_sound {m : AlignMask} {a : Word64} (ha : Concretizes m a) :
    Concretizes (alignBinOp .mul m (singletonMask ⟨4, by decide⟩)) (a <<< 2) := by
  have h4 : Concretizes (singletonMask ⟨4, by decide⟩) (4#64) := by unfold Concretizes; decide
  have hmul := alignBinOp_sound .mul ha h4
  have heq : mod8 (a <<< 2) = mod8 (word64Bin .mul a (4#64)) := by
    apply Fin.ext
    change (a <<< 2).toNat % 8 = (a * 4#64).toNat % 8
    rw [word64_shl_mod8_eq, BitVec.toNat_mul]
    have hpow : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hpow]; rfl
  simpa [Concretizes, heq] using hmul

/-- Soundness of constant shift-left (`alignShlConst`) for arbitrary signed shift `sh : Int`. -/
theorem alignShlConst_sound {m : AlignMask} {a : Word64} (ha : Concretizes m a) (sh : Int) :
    Concretizes (alignShlConst m sh) (a <<< sh.toNat) := by
  unfold alignShlConst
  by_cases hoob : sh < 0 ∨ sh > 63
  · have hcond : (decide (sh < 0) || decide (sh > 63)) = true := by
      rcases hoob with h | h <;> simp [h]
    simp only [hcond, ↓reduceIte]
    exact inMask_top _
  · have hge0 : 0 ≤ sh := by omega
    have hle63 : sh ≤ 63 := by omega
    have hcond : (decide (sh < 0) || decide (sh > 63)) = false := by
      simp [Int.not_lt.mpr hge0, Int.not_lt.mpr hle63]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : sh = 0
    · subst h0; simpa using ha
    · have h0b : (sh == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : sh = 1
      · subst h1; simpa using shl1_mul_sound ha
      · have h1b : (sh == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : sh = 2
        · subst h2; simpa using shl2_mul_sound ha
        · have h2b : (sh == 2) = false := beq_false_of_ne h2
          simp only [h2b, Bool.false_eq_true, ↓reduceIte]
          have hne0 : (m == 0#8) = false := beq_false_of_ne (concretizes_ne_zero ha)
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          have hge3 : 3 ≤ sh.toNat := by omega
          unfold Concretizes
          rw [inMask_aligned0_iff]
          exact word64_shl_ge3_mod8 a hge3

/-- Soundness of dynamic shift-left (`alignShlDyn`) for any 64-bit shift count `sh`. -/
theorem alignShlDyn_sound {m : AlignMask} {a sh : Word64} (ha : Concretizes m a) :
    Concretizes (alignShlDyn m) (a <<< (sh.toNat % 64)) := by
  unfold alignShlDyn
  have hne0 : (m == 0#8) = false := beq_false_of_ne (concretizes_ne_zero ha)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  unfold Concretizes
  simp only [inMask_or, Bool.or_eq_true]
  by_cases h0 : sh.toNat % 64 = 0
  · left; left; left; simpa [h0, Concretizes] using ha
  · by_cases h1 : sh.toNat % 64 = 1
    · left; left; right; rw [h1]; exact shl1_mul_sound ha
    · by_cases h2 : sh.toNat % 64 = 2
      · left; right; rw [h2]; exact shl2_mul_sound ha
      · right
        have hk3 : 3 ≤ sh.toNat % 64 := by omega
        rw [inMask_aligned0_iff]
        exact word64_shl_ge3_mod8 a hk3

/-- Soundness of residue-mask join (`alignJoin`). -/
theorem alignJoin_sound_left {m1 m2 : AlignMask} {w : Word64} (h : Concretizes m1 w) :
    Concretizes (alignJoin m1 m2) w := by
  unfold Concretizes alignJoin; rw [inMask_or, h]; rfl

theorem alignJoin_sound_right {m1 m2 : AlignMask} {w : Word64} (h : Concretizes m2 w) :
    Concretizes (alignJoin m1 m2) w := by
  unfold Concretizes alignJoin; rw [inMask_or, h, Bool.or_true]

/-! ## Section 4: Computed-Offset Address Expressions, Operational Semantics & Static Gate -/

/-- Low-ZIR GPU address / computed-offset expression AST (`base + offset`). -/
inductive AddrExpr where
  | basePtr (space : MemSpace) (bufId : Nat)
  | scalarParam (idx : Nat)
  | constI64 (imm : Word64)
  | bin (op : BinOp) (lhs rhs : AddrExpr)
  | neg (x : AddrExpr)
  | shlConst (x : AddrExpr) (sh : Int)
  | shlDyn (x sh : AddrExpr)
  | select (cond tArm fArm : AddrExpr)
  | phiJoin (arm1 arm2 : AddrExpr)
  deriving DecidableEq, Repr

/-- Concrete GPU runtime environment providing buffer base addresses and scalar parameters. -/
structure GpuEnv where
  baseAddr  : MemSpace → Nat → Word64
  scalarVal : Nat → Word64

/-- Runtime ABI contract: every global and shared buffer base pointer is 8-byte aligned. -/
def WellAlignedBases (env : GpuEnv) : Prop :=
  ∀ (space : MemSpace) (bufId : Nat), Aligned8 (env.baseAddr space bufId)

/-- Big-step operational evaluation relation (covering all `select` and `phiJoin` paths). -/
inductive EvalRel (env : GpuEnv) : AddrExpr → Word64 → Prop where
  | basePtr (space : MemSpace) (bufId : Nat) :
      EvalRel env (.basePtr space bufId) (env.baseAddr space bufId)
  | scalarParam (idx : Nat) :
      EvalRel env (.scalarParam idx) (env.scalarVal idx)
  | constI64 (imm : Word64) :
      EvalRel env (.constI64 imm) imm
  | bin {op : BinOp} {e1 e2 : AddrExpr} {v1 v2 : Word64}
      (h1 : EvalRel env e1 v1) (h2 : EvalRel env e2 v2) :
      EvalRel env (.bin op e1 e2) (word64Bin op v1 v2)
  | neg {e : AddrExpr} {v : Word64} (h : EvalRel env e v) :
      EvalRel env (.neg e) (-v)
  | shlConst {e : AddrExpr} {v : Word64} (sh : Int) (h : EvalRel env e v) :
      EvalRel env (.shlConst e sh) (v <<< sh.toNat)
  | shlDyn {e esh : AddrExpr} {v vsh : Word64}
      (h : EvalRel env e v) (hsh : EvalRel env esh vsh) :
      EvalRel env (.shlDyn e esh) (v <<< (vsh.toNat % 64))
  | selectTrue {ec et ef : AddrExpr} {vc vt : Word64}
      (hc : EvalRel env ec vc) (ht : EvalRel env et vt) (hcond : vc ≠ 0#64) :
      EvalRel env (.select ec et ef) vt
  | selectFalse {ec et ef : AddrExpr} {vc vf : Word64}
      (hc : EvalRel env ec vc) (hf : EvalRel env ef vf) (hcond : vc = 0#64) :
      EvalRel env (.select ec et ef) vf
  | phiLeft {e1 e2 : AddrExpr} {v : Word64} (h : EvalRel env e1 v) :
      EvalRel env (.phiJoin e1 e2) v
  | phiRight {e1 e2 : AddrExpr} {v : Word64} (h : EvalRel env e2 v) :
      EvalRel env (.phiJoin e1 e2) v

/-- Static buffer provenance analyzer. -/
def analyzeProv : AddrExpr → Prov
  | .basePtr s id      => .ptr s id
  | .scalarParam _     => .scalar
  | .constI64 _        => .scalar
  | .bin .add l r      => provAdd (analyzeProv l) (analyzeProv r)
  | .bin .sub l r      => provSub (analyzeProv l) (analyzeProv r)
  | .bin _ l r         => provScalarBin (analyzeProv l) (analyzeProv r)
  | .neg x             => provScalarUnary (analyzeProv x)
  | .shlConst x _      => provScalarUnary (analyzeProv x)
  | .shlDyn x sh       => provScalarBin (analyzeProv x) (analyzeProv sh)
  | .select c t f      => provSelect (analyzeProv c) (analyzeProv t) (analyzeProv f)
  | .phiJoin a b       => provJoin (analyzeProv a) (analyzeProv b)

/-- Static mod-8 residue-mask analyzer. -/
def analyzeAlign : AddrExpr → AlignMask
  | .basePtr _ _       => aligned0Mask
  | .scalarParam _     => topMask
  | .constI64 imm      => singletonMask (mod8 imm)
  | .bin op l r        => alignBinOp op (analyzeAlign l) (analyzeAlign r)
  | .neg x             => alignNeg (analyzeAlign x)
  | .shlConst x sh     => alignShlConst (analyzeAlign x) sh
  | .shlDyn x _        => alignShlDyn (analyzeAlign x)
  | .select _ t f      => alignJoin (analyzeAlign t) (analyzeAlign f)
  | .phiJoin a b       => alignJoin (analyzeAlign a) (analyzeAlign b)

/-- Static 8-byte access gate: `(base + offset) + disp` has singleton mod-8 residue `{0}`. -/
def alignAccessIs8b (m : AlignMask) (disp : Word64) : Bool :=
  alignBinOp .add m (singletonMask (mod8 disp)) == aligned0Mask

/-- Combined CODEX B12 static acceptance gate for an 8-byte global/shared memory access. -/
def StaticGateOk (addrExpr : AddrExpr) (disp : Word64) (space : MemSpace) (bufId : Nat) : Prop :=
  analyzeProv addrExpr = .ptr space bufId ∧ alignAccessIs8b (analyzeAlign addrExpr) disp = true

/-- Concrete operational outcome of an 8-byte global/shared GPU memory access. -/
inductive AccessOutcome where
  | ok (space : MemSpace) (bufId : Nat) (effAddr : Word64) (wordIdx : Nat)
  | faultUnaligned (effAddr : Word64)
  deriving DecidableEq, Repr

/-- Hardware 8-byte memory access semantics: faults iff `effAddr % 8 ≠ 0`. -/
def execMemAccess8 (space : MemSpace) (bufId : Nat) (effAddr : Word64) : AccessOutcome :=
  if effAddr.toNat % 8 = 0 then
    .ok space bufId effAddr (effAddr.toNat / 8)
  else
    .faultUnaligned effAddr

/-! ## Section 5: Core Soundness Theorems -/

/-- Environments agreeing on all scalars (and optionally on a single target buffer `(space, bufId)`). -/
def AgreeScalars (env1 env2 : GpuEnv) : Prop :=
  ∀ idx, env1.scalarVal idx = env2.scalarVal idx

def AgreeOnTarget (space : MemSpace) (bufId : Nat) (env1 env2 : GpuEnv) : Prop :=
  AgreeScalars env1 env2 ∧ env1.baseAddr space bufId = env2.baseAddr space bufId

/-- Theorem 0a (Scalar Provenance Non-Interference): Any expression with `analyzeProv e = .scalar`
    evaluates identically regardless of all GPU buffer base addresses. -/
theorem analyzeProv_scalar_indep {env1 env2 : GpuEnv} (hSc : AgreeScalars env1 env2)
    {e : AddrExpr} {w : Word64} (hp : analyzeProv e = .scalar) (he : EvalRel env1 e w) :
    EvalRel env2 e w := by
  induction he with
  | basePtr _ _ => cases hp
  | scalarParam idx => rw [hSc idx]; exact .scalarParam idx
  | constI64 imm => exact .constI64 imm
  | @bin op e1 e2 _ _ _ _ ih1 ih2 =>
      cases op <;> simp [analyzeProv, provAdd, provSub, provScalarBin] at hp
      all_goals
        cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;>
          simp [h1, h2] at hp
        exact .bin (ih1 h1) (ih2 h2)
  | @neg e1 _ _ ih =>
      simp [analyzeProv, provScalarUnary] at hp
      cases h1 : analyzeProv e1 <;> simp [h1] at hp
      exact .neg (ih h1)
  | @shlConst e1 _ sh _ ih =>
      simp [analyzeProv, provScalarUnary] at hp
      cases h1 : analyzeProv e1 <;> simp [h1] at hp
      exact .shlConst sh (ih h1)
  | @shlDyn e1 e2 _ _ _ _ ih1 ih2 =>
      simp [analyzeProv, provScalarBin] at hp
      cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      exact .shlDyn (ih1 h1) (ih2 h2)
  | @selectTrue ec et ef _ _ _ _ hcond ihc iht =>
      simp [analyzeProv, provSelect, provJoin] at hp
      cases hc : analyzeProv ec <;> cases ht : analyzeProv et <;> cases hf : analyzeProv ef <;>
        simp [hc, ht, hf] at hp
      · exact .selectTrue (ihc hc) (iht ht) hcond
      · split at hp <;> simp at hp
  | @selectFalse ec et ef _ _ _ _ hcond ihc ihf =>
      simp [analyzeProv, provSelect, provJoin] at hp
      cases hc : analyzeProv ec <;> cases ht : analyzeProv et <;> cases hf : analyzeProv ef <;>
        simp [hc, ht, hf] at hp
      · exact .selectFalse (ihc hc) (ihf hf) hcond
      · split at hp <;> simp at hp
  | @phiLeft e1 e2 _ _ ih =>
      simp [analyzeProv, provJoin] at hp
      cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      · exact .phiLeft (ih h1)
      · split at hp <;> simp at hp
  | @phiRight e1 e2 _ _ ih =>
      simp [analyzeProv, provJoin] at hp
      cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      · exact .phiRight (ih h2)
      · split at hp <;> simp at hp

/-- Theorem 0b (Pointer Provenance Buffer Isolation): Any expression with
    `analyzeProv e = .ptr space bufId` depends strictly on `(space, bufId)` and scalars,
    and is completely invariant to every other global/shared buffer base address. -/
theorem analyzeProv_ptr_isolation {space : MemSpace} {bufId : Nat} {env1 env2 : GpuEnv}
    (hAg : AgreeOnTarget space bufId env1 env2) {e : AddrExpr} {w : Word64}
    (hp : analyzeProv e = .ptr space bufId) (he : EvalRel env1 e w) :
    EvalRel env2 e w := by
  induction he with
  | basePtr s id =>
      simp [analyzeProv] at hp
      rcases hp with ⟨rfl, rfl⟩
      rw [hAg.2]
      exact .basePtr s id
  | scalarParam _ => cases hp
  | constI64 _ => cases hp
  | @bin op e1 e2 _ _ he1 he2 ih1 ih2 =>
      cases op <;> simp [analyzeProv, provAdd, provSub, provScalarBin] at hp
      · cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
        · rcases hp with ⟨rfl, rfl⟩
          exact .bin (analyzeProv_scalar_indep hAg.1 h1 he1) (ih2 h2)
        · rcases hp with ⟨rfl, rfl⟩
          exact .bin (ih1 h1) (analyzeProv_scalar_indep hAg.1 h2 he2)
      · cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
        rcases hp with ⟨rfl, rfl⟩
        exact .bin (ih1 h1) (analyzeProv_scalar_indep hAg.1 h2 he2)
      · cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      · cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      · cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      · cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
  | @neg e1 _ _ _ =>
      simp [analyzeProv, provScalarUnary] at hp
      cases h1 : analyzeProv e1 <;> simp [h1] at hp
  | @shlConst e1 _ _ _ _ =>
      simp [analyzeProv, provScalarUnary] at hp
      cases h1 : analyzeProv e1 <;> simp [h1] at hp
  | @shlDyn e1 e2 _ _ _ _ _ _ =>
      simp [analyzeProv, provScalarBin] at hp
      cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
  | @selectTrue ec et ef _ _ hec _ hcond _ iht =>
      simp [analyzeProv, provSelect, provJoin] at hp
      cases hc : analyzeProv ec <;> cases ht : analyzeProv et <;> cases hf : analyzeProv ef <;>
        simp [hc, ht, hf] at hp
      split at hp <;> simp at hp
      rcases hp with ⟨rfl, rfl⟩
      exact .selectTrue (analyzeProv_scalar_indep hAg.1 hc hec) (iht ht) hcond
  | @selectFalse ec et ef _ _ hec _ hcond _ ihf =>
      simp [analyzeProv, provSelect, provJoin] at hp
      cases hc : analyzeProv ec <;> cases ht : analyzeProv et <;> cases hf : analyzeProv ef <;>
        simp [hc, ht, hf] at hp
      split at hp
      · rename_i heq
        simp at hp
        rcases heq with ⟨rfl, rfl⟩
        rcases hp with ⟨rfl, rfl⟩
        exact .selectFalse (analyzeProv_scalar_indep hAg.1 hc hec) (ihf hf) hcond
      · simp at hp
  | @phiLeft e1 e2 _ _ ih =>
      simp [analyzeProv, provJoin] at hp
      cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      split at hp <;> simp at hp
      rcases hp with ⟨rfl, rfl⟩
      exact .phiLeft (ih h1)
  | @phiRight e1 e2 _ _ ih =>
      simp [analyzeProv, provJoin] at hp
      cases h1 : analyzeProv e1 <;> cases h2 : analyzeProv e2 <;> simp [h1, h2] at hp
      split at hp
      · rename_i heq
        simp at hp
        rcases heq with ⟨rfl, rfl⟩
        rcases hp with ⟨rfl, rfl⟩
        exact .phiRight (ih h2)
      · simp at hp

/-- Theorem 1: Abstract residue-mask analysis is sound for every runtime evaluation path. -/
theorem analyzeAlign_sound {env : GpuEnv} (hbases : WellAlignedBases env)
    {e : AddrExpr} {w : Word64} (heval : EvalRel env e w) :
    Concretizes (analyzeAlign e) w := by
  induction heval with
  | basePtr space bufId =>
      unfold analyzeAlign Concretizes
      rw [inMask_aligned0_iff]
      exact hbases space bufId
  | scalarParam _ => exact inMask_top _
  | constI64 imm => exact inMask_singleton_self (mod8 imm)
  | bin _ _ ih1 ih2 => exact alignBinOp_sound _ ih1 ih2
  | neg _ ih => exact alignNeg_sound ih
  | shlConst sh _ ih => exact alignShlConst_sound ih sh
  | shlDyn _ _ ih _ => exact alignShlDyn_sound ih
  | selectTrue _ _ _ _ iht => exact alignJoin_sound_left iht
  | selectFalse _ _ _ _ ihf => exact alignJoin_sound_right ihf
  | phiLeft _ ih => exact alignJoin_sound_left ih
  | phiRight _ ih => exact alignJoin_sound_right ih

/-- Theorem 2: Passing `alignAccessIs8b m disp` forces `(addr + disp).toNat % 8 = 0`. -/
theorem alignAccessIs8b_elim_unaligned {m : AlignMask} {addr disp : Word64}
    (hc : Concretizes m addr) (hgate : alignAccessIs8b m disp = true) :
    Aligned8 (addr + disp) := by
  have hdisp : Concretizes (singletonMask (mod8 disp)) disp :=
    inMask_singleton_self (mod8 disp)
  have hsum : Concretizes (alignBinOp .add m (singletonMask (mod8 disp))) (addr + disp) :=
    alignBinOp_sound .add hc hdisp
  have heq : alignBinOp .add m (singletonMask (mod8 disp)) = aligned0Mask := by
    simpa [alignAccessIs8b] using hgate
  rw [heq] at hsum
  exact (inMask_aligned0_iff (mod8 (addr + disp))).mp hsum

/-- Theorem 3 (Main End-to-End Soundness): Any computed `base + offset` expression and
    displacement `disp` accepted by `StaticGateOk` is guaranteed 8-byte aligned on every
    runtime path, never faults in `execMemAccess8`, and satisfies exact PTX-byte / SPIR-V
    `u64`-index correspondence `(eff / 8) * 8 = eff`. -/
theorem computed_offset_alignment_sound {env : GpuEnv} (hbases : WellAlignedBases env)
    {e : AddrExpr} {disp addr : Word64} {space : MemSpace} {bufId : Nat}
    (hgate : StaticGateOk e disp space bufId) (heval : EvalRel env e addr) :
    Aligned8 (addr + disp) ∧
    execMemAccess8 space bufId (addr + disp) =
      .ok space bufId (addr + disp) ((addr + disp).toNat / 8) ∧
    ((addr + disp).toNat / 8) * 8 = (addr + disp).toNat := by
  have hconc : Concretizes (analyzeAlign e) addr := analyzeAlign_sound hbases heval
  have halign : Aligned8 (addr + disp) := alignAccessIs8b_elim_unaligned hconc hgate.2
  refine ⟨halign, ?_, ?_⟩
  · unfold execMemAccess8
    simp [Aligned8] at halign
    simp [halign]
  · unfold Aligned8 at halign
    omega

/-- Corollary 4: Explicit `base + (idx <<< 3) + disp` with 8-byte-aligned displacement
    always passes `StaticGateOk` and executes fault-free in global or shared memory. -/
theorem base_shl3_offset_disp_sound {env : GpuEnv} (hbases : WellAlignedBases env)
    (space : MemSpace) (bufId idx : Nat) (disp : Word64) (hdisp : Aligned8 disp) :
    let e := AddrExpr.bin .add (.basePtr space bufId) (.shlConst (.scalarParam idx) 3)
    StaticGateOk e disp space bufId ∧
    ∀ addr, EvalRel env e addr →
      execMemAccess8 space bufId (addr + disp) =
        .ok space bufId (addr + disp) ((addr + disp).toNat / 8) := by
  intro e
  have hmod0 : mod8 disp = ⟨0, by decide⟩ := Fin.ext hdisp
  have hgate : StaticGateOk e disp space bufId := by
    refine ⟨rfl, ?_⟩
    simp only [e, alignAccessIs8b, analyzeAlign, hmod0]
    decide
  refine ⟨hgate, fun addr heval => (computed_offset_alignment_sound hbases hgate heval).2.1⟩

/-- Corollary 5: Compensating non-8-aligned intermediate offset (`+4`) and displacement (`+4`)
    on a shared buffer cancels mod 8 (`(base + (idx <<< 3 + 4)) + 4`), passes `StaticGateOk`,
    and is proven fault-free. -/
theorem compensating_offset_disp_sound {env : GpuEnv} (hbases : WellAlignedBases env)
    (bufId idx : Nat) :
    let off := AddrExpr.bin .add (.shlConst (.scalarParam idx) 3) (.constI64 4#64)
    let e := AddrExpr.bin .add (.basePtr .shared bufId) off
    StaticGateOk e 4#64 .shared bufId ∧
    ∀ addr, EvalRel env e addr → Aligned8 (addr + 4#64) := by
  intro off e
  have hgate : StaticGateOk e 4#64 .shared bufId := by
    refine ⟨rfl, ?_⟩
    simp only [e, off, alignAccessIs8b, analyzeAlign]
    decide
  exact ⟨hgate, fun addr heval => (computed_offset_alignment_sound hbases hgate heval).1⟩

/-! ## Section 6: Negative-Control Counterexample Theorems (Precondition Necessity) -/

/-- Canonical 8-byte aligned GPU environment for counterexample witnesses. -/
private def sampleEnv : GpuEnv :=
  { baseAddr  := fun _ id => BitVec.ofNat 64 (0x1000 + id * 64)
  , scalarVal := fun _ => 1#64 }

/-- Negative Control 1: 4-byte-strided offset `base + (idx <<< 2) + 0` is rejected by
    `alignAccessIs8b` and concretely faults with `faultUnaligned` when `idx = 1`. -/
theorem nc_unaligned_computed_offset_traps :
    let e := AddrExpr.bin .add (.basePtr .global 0) (.shlConst (.scalarParam 0) 2)
    alignAccessIs8b (analyzeAlign e) 0#64 = false ∧
    ∃ addr, EvalRel sampleEnv e addr ∧
      execMemAccess8 .global 0 (addr + 0#64) = .faultUnaligned (addr + 0#64) := by
  intro e
  refine ⟨by decide, 0x1004#64, ?_, by decide⟩
  have h1 : EvalRel sampleEnv (.basePtr .global 0) 0x1000#64 := .basePtr .global 0
  have h2 : EvalRel sampleEnv (.shlConst (.scalarParam 0) 2) 4#64 := .shlConst 2 (.scalarParam 0)
  exact .bin h1 h2

/-- Negative Control 2: Even with an 8-byte-aligned base address, an unaligned displacement
    `disp = 4` is rejected by `alignAccessIs8b` and concretely faults at runtime. -/
theorem nc_unaligned_disp_traps :
    let e := AddrExpr.basePtr .shared 0
    alignAccessIs8b (analyzeAlign e) 4#64 = false ∧
    ∃ addr, EvalRel sampleEnv e addr ∧
      execMemAccess8 .shared 0 (addr + 4#64) = .faultUnaligned (addr + 4#64) := by
  intro e
  refine ⟨by decide, 0x1000#64, .basePtr .shared 0, by decide⟩

/-- Negative Control 3: Dropping `WellAlignedBases env` breaks soundness — `base + 0 + 0`
    passes `StaticGateOk`, yet an unaligned base address `0x1002` faults at runtime. -/
theorem nc_unaligned_base_breaks_soundness :
    let badEnv : GpuEnv := { baseAddr := fun _ _ => 0x1002#64, scalarVal := fun _ => 0#64 }
    let e := AddrExpr.basePtr .global 0
    StaticGateOk e 0#64 .global 0 ∧
    ¬ WellAlignedBases badEnv ∧
    ∃ addr, EvalRel badEnv e addr ∧
      execMemAccess8 .global 0 (addr + 0#64) = .faultUnaligned (addr + 0#64) := by
  intro badEnv e
  refine ⟨⟨rfl, by decide⟩, ?_, 0x1002#64, .basePtr .global 0, by decide⟩
  intro hwell
  have h0 := hwell .global 0
  simp [Aligned8, badEnv] at h0

/-- Negative Control 4: Out-of-range constant shift (`sh = 64` or `sh = -1`, matching
    CODEX B12 `ef2a4335`) widens fail-closed to `topMask` and is rejected by `alignAccessIs8b`. -/
theorem nc_oob_shift_rejected_fail_closed :
    let ePos := AddrExpr.bin .add (.basePtr .global 0) (.shlConst (.scalarParam 0) 64)
    let eNeg := AddrExpr.bin .add (.basePtr .global 0) (.shlConst (.scalarParam 0) (-1))
    analyzeAlign (.shlConst (.scalarParam 0) 64) = topMask ∧
    analyzeAlign (.shlConst (.scalarParam 0) (-1)) = topMask ∧
    alignAccessIs8b (analyzeAlign ePos) 0#64 = false ∧
    alignAccessIs8b (analyzeAlign eNeg) 0#64 = false := by
  decide

/-- Negative Control 5: Mixing distinct buffer provenances (`global 0` + `shared 1`, or
    `select` between them) yields `Prov.invalid` and fails `StaticGateOk` even when
    alignment masks are `{0}`. -/
theorem nc_mixed_provenance_rejected :
    let eAdd := AddrExpr.bin .add (.basePtr .global 0) (.basePtr .shared 1)
    let eSel := AddrExpr.select (.scalarParam 0) (.basePtr .global 0) (.basePtr .shared 1)
    analyzeProv eAdd = .invalid ∧
    analyzeProv eSel = .invalid ∧
    alignAccessIs8b (analyzeAlign eAdd) 0#64 = true ∧
    alignAccessIs8b (analyzeAlign eSel) 0#64 = true ∧
    (∀ s id, ¬ StaticGateOk eAdd 0#64 s id) ∧
    (∀ s id, ¬ StaticGateOk eSel 0#64 s id) := by
  refine ⟨rfl, rfl, by decide, by decide, ?_, ?_⟩
  · intro s id h
    have hprov : Prov.invalid = Prov.ptr s id := h.1
    cases hprov
  · intro s id h
    have hprov : Prov.invalid = Prov.ptr s id := h.1
    cases hprov

end ZedVerify.CodexB12GpuComputedOffsetAlignmentSound
