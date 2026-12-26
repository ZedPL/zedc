/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptBitfieldAndShiftMaskElimSound.lean
  Redundant Bitfield, Shift, and Mask Elimination Soundness:
  Proves bit-exact preservation across all bitvectors `BitVec w` (parametric in bit-width `w`)
  for compiler bitfield/mask/shift peephole and SSA-dataflow optimizations:
    1. Low-bit mask model (`lowMask`), active bit-width bound (`FitsUnsigned`), and
       known-zero bitmask predicate (`KnownZeroMask`) with exact `toNat` characterization
    2. Core parametric bit-exact rewrite theorems:
       - Chained mask folding (`(x &&& m1) &&& m2 = x &&& (m1 &&& m2)`)
       - Subsumed outer mask elimination (`m1 &&& m2 = m1 → (x &&& m1) &&& m2 = x &&& m1`)
       - Known-zero redundant mask elimination (`x &&& ~~~m = 0#w → x &&& m = x`)
       - Width-bounded low-mask elimination (`FitsUnsigned n x → n ≤ m → x &&& lowMask w m = x`)
       - Shift round-trip exact identity (`k ≤ w → (x <<< k) >>> k = x &&& lowMask w (w - k)`)
       - Shift round-trip elimination (`FitsUnsigned n x → n + k ≤ w → (x <<< k) >>> k = x`)
       - Zero-extension elision (`FitsUnsigned m x → m ≤ n → zextTrunc w n x = x`)
       - Chained zero-extension fusion (`zextTrunc w n2 (zextTrunc w n1 x) = zextTrunc w (min n1 n2) x`)
       - Bitfield right-shift + redundant mask elimination
    3. Sound abstract domain (`BitFact w`) tracking `knownZero` and `maxWidth` with
       verified transfer functions for `const`, `band`, `bor`, `bxor`, `shl`, `ushr`,
       `zext`, and `join`
    4. Concrete expression & straight-line SSA IR, bottom-up optimization pass (`optExpr`,
       `optProg`), and end-to-end semantic equivalence (`optExpr_sound`, `optProg_sound`)
    5. Concrete 64-bit optimization witness + 5 negative-control counterexamples proving
       every precondition is strictly necessary.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/OptBitfieldAndShiftMaskElimSound.lean
-/

namespace ZedVerify.OptBitfieldAndShiftMaskElimSound

/-! ## Section 1: Parametric Bitvector Masks, Width Bounds, and Zero-Extension -/
/-- Bitmask with the lowest `n` bits set to `1` and all higher bits set to `0`. -/
def lowMask (w n : Nat) : BitVec w := BitVec.ofNat w (2 ^ n - 1)
/-- Truncate a `w`-bit value to `n` bits and zero-extend back to `w` bits. -/
def zextTrunc (w n : Nat) (x : BitVec w) : BitVec w := BitVec.setWidth w (BitVec.setWidth n x)
/-- Every bit at index `i ≥ n` in `x` is zero. -/
def FitsUnsigned {w : Nat} (n : Nat) (x : BitVec w) : Prop :=
  ∀ (i : Nat) (hi : i < w), n ≤ i → x[i] = false
/-- Every bit set in `kz` is guaranteed to be zero in `x`. -/
def KnownZeroMask {w : Nat} (kz : BitVec w) (x : BitVec w) : Prop :=
  x &&& kz = 0#w
private theorem getLsbD_of_le {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))
theorem getElem_lowMask (w n i : Nat) (hi : i < w) :
    (lowMask w n)[i] = decide (i < n) := by
  unfold lowMask
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp [hi, Nat.testBit_two_pow_sub_one]
theorem getElem_zextTrunc {w : Nat} (n : Nat) (x : BitVec w) (i : Nat) (hi : i < w) :
    (zextTrunc w n x)[i] = (decide (i < n) && x[i]) := by
  unfold zextTrunc
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  by_cases hlt : i < n
  · simp [hlt, BitVec.getLsbD_eq_getElem hi]
  · simp [hlt]
theorem fitsUnsigned_mono {w : Nat} {n m : Nat} {x : BitVec w}
    (hnm : n ≤ m) (hx : FitsUnsigned n x) : FitsUnsigned m x :=
  fun i hi hmi => hx i hi (Nat.le_trans hnm hmi)
theorem fitsUnsigned_full {w : Nat} (x : BitVec w) : FitsUnsigned w x :=
  fun _ hi hwi => by omega
theorem fitsUnsigned_zero {w : Nat} (n : Nat) : FitsUnsigned n (0#w) :=
  fun _ _ _ => by simp
theorem fitsUnsigned_of_toNat_lt {w : Nat} {n : Nat} {x : BitVec w}
    (hlt : x.toNat < 2 ^ n) : FitsUnsigned n x := by
  intro i hi hni
  rw [BitVec.getElem_eq_testBit_toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hni))
theorem toNat_lt_of_fitsUnsigned {w : Nat} {n : Nat} {x : BitVec w}
    (hx : FitsUnsigned n x) : x.toNat < 2 ^ n := by
  by_cases hnw : w ≤ n
  · exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hnw)
  · have hmod : x.toNat % 2 ^ n = x.toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hin : i < n
      · simp [hin]
      · simp only [hin, decide_false, Bool.false_and]
        by_cases hiw : i < w
        · have hbit := hx i hiw (by omega)
          rw [BitVec.getElem_eq_testBit_toNat] at hbit; exact hbit.symm
        · exact (Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos n)
theorem fitsUnsigned_iff_toNat_lt {w : Nat} (n : Nat) (x : BitVec w) :
    FitsUnsigned n x ↔ x.toNat < 2 ^ n :=
  ⟨toNat_lt_of_fitsUnsigned, fitsUnsigned_of_toNat_lt⟩
theorem knownZeroMask_getElem {w : Nat} {kz x : BitVec w}
    (hkz : KnownZeroMask kz x) {i : Nat} (hi : i < w) (hset : kz[i] = true) :
    x[i] = false := by
  have h := congrArg (fun v : BitVec w => v[i]) hkz
  simp only [BitVec.getElem_and, BitVec.getElem_zero, hset, Bool.and_true] at h
  exact h
theorem knownZeroMask_of_forall {w : Nat} {kz x : BitVec w}
    (h : ∀ (i : Nat) (hi : i < w), kz[i] = true → x[i] = false) :
    KnownZeroMask kz x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  cases hkz : kz[i]
  · simp
  · simp [h i hi hkz]

/-! ## Section 2: Core Bit-Exact Mask, Shift, and Zero-Extension Elimination Theorems -/
/-- 1. Chained constant mask folding: `(x & m1) & m2 = x & (m1 & m2)`. -/
theorem and_mask_fold {w : Nat} (x m1 m2 : BitVec w) :
    (x &&& m1) &&& m2 = x &&& (m1 &&& m2) := BitVec.and_assoc x m1 m2
/-- 2. Redundant outer mask elimination when `m1` is a submask of `m2` (`m1 & m2 = m1`). -/
theorem and_mask_elim_of_submask {w : Nat} (x m1 m2 : BitVec w) (hsub : m1 &&& m2 = m1) :
    (x &&& m1) &&& m2 = x &&& m1 := by
  rw [BitVec.and_assoc, hsub]
/-- 3. Redundant mask elimination when every bit cleared by `m` is known-zero in `x`. -/
theorem and_mask_elim_of_knownZero {w : Nat} (x m : BitVec w)
    (hkz : KnownZeroMask (~~~m) x) : x &&& m = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and]
  cases hm : m[i]
  · have hnot : (~~~m)[i] = true := by rw [BitVec.getElem_not, hm]; rfl
    simp [knownZeroMask_getElem hkz hi hnot]
  · simp
/-- Known-zero coverage monotonicity: if `~~~m` is covered by `kz`, mask `m` is redundant. -/
theorem and_mask_elim_of_covered_knownZero {w : Nat} (x m kz : BitVec w)
    (hkz : KnownZeroMask kz x) (hcov : ~~~m &&& kz = ~~~m) : x &&& m = x := by
  apply and_mask_elim_of_knownZero
  apply knownZeroMask_of_forall; intro i hi hnot
  have hc := congrArg (fun v : BitVec w => v[i]) hcov
  rw [BitVec.getElem_and, hnot, Bool.true_and] at hc
  exact knownZeroMask_getElem hkz hi hc
/-- 4. Redundant low-bit mask elimination under known bit-width `FitsUnsigned n x`. -/
theorem and_lowMask_elim_of_fits {w : Nat} {n m : Nat} (x : BitVec w)
    (hx : FitsUnsigned n x) (hnm : n ≤ m) : x &&& lowMask w m = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and, getElem_lowMask w m i hi]
  by_cases him : i < m
  · simp [him]
  · simp [him, hx i hi (by omega)]
/-- General mask elimination from `FitsUnsigned n x` when `lowMask w n` is a submask of `m`. -/
theorem and_mask_elim_of_fits_submask {w : Nat} {n : Nat} (x m : BitVec w)
    (hx : FitsUnsigned n x) (hsub : lowMask w n &&& ~~~m = 0#w) : x &&& m = x := by
  apply and_mask_elim_of_knownZero
  apply knownZeroMask_of_forall; intro i hi hnot
  by_cases hin : i < n
  · have h := congrArg (fun v : BitVec w => v[i]) hsub
    rw [BitVec.getElem_and, getElem_lowMask w n i hi, BitVec.getElem_zero] at h
    simp [hin, hnot] at h
  · exact hx i hi (by omega)
/-- 5a. Exact shift round-trip identity: `(x <<< k) >>> k = x &&& lowMask w (w - k)` for `k ≤ w`. -/
theorem shl_ushr_eq_and_lowMask {w : Nat} (x : BitVec w) (k : Nat) (hkw : k ≤ w) :
    (x <<< k) >>> k = x &&& lowMask w (w - k) := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_ushiftRight, BitVec.getElem_and, getElem_lowMask w (w - k) i hi]
  by_cases hik : i < w - k
  · have hki : k + i < w := by omega
    rw [BitVec.getLsbD_eq_getElem hki, BitVec.getElem_shiftLeft hki]
    have hnot : ¬ (k + i < k) := by omega
    have hsub : k + i - k = i := by omega
    simp [hik, hnot, hsub]
  · rw [getLsbD_of_le _ (by omega)]; simp [hik]
/-- 5b. Shift round-trip elimination: `(x <<< k) >>> k = x` when `FitsUnsigned n x` and `n + k ≤ w`. -/
theorem shl_ushr_elim_of_fits {w : Nat} {n k : Nat} (x : BitVec w)
    (hx : FitsUnsigned n x) (hbound : n + k ≤ w) : (x <<< k) >>> k = x := by
  rw [shl_ushr_eq_and_lowMask x k (by omega)]
  exact and_lowMask_elim_of_fits x hx (by omega)
/-- 6a. Exact equivalence between `zextTrunc w n x` and `x &&& lowMask w n`. -/
theorem zextTrunc_eq_and_lowMask {w : Nat} (n : Nat) (x : BitVec w) :
    zextTrunc w n x = x &&& lowMask w n := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [getElem_zextTrunc n x i hi, BitVec.getElem_and, getElem_lowMask w n i hi, Bool.and_comm]
/-- 6b. Zero-extension elision: `zextTrunc w n x = x` when `FitsUnsigned m x` and `m ≤ n`. -/
theorem zextTrunc_elim_of_fits {w : Nat} {m n : Nat} (x : BitVec w)
    (hx : FitsUnsigned m x) (hmn : m ≤ n) : zextTrunc w n x = x := by
  rw [zextTrunc_eq_and_lowMask]; exact and_lowMask_elim_of_fits x hx hmn
/-- 6c. Zero-extension elision via known-zero high bits. -/
theorem zextTrunc_elim_of_knownZero {w : Nat} (n : Nat) (x kz : BitVec w)
    (hkz : KnownZeroMask kz x) (hcov : ~~~lowMask w n &&& kz = ~~~lowMask w n) :
    zextTrunc w n x = x := by
  rw [zextTrunc_eq_and_lowMask]
  exact and_mask_elim_of_covered_knownZero x (lowMask w n) kz hkz hcov
/-- 6d. Chained zero-extension fusion: `zextTrunc w n2 (zextTrunc w n1 x) = zextTrunc w (min n1 n2) x`. -/
theorem zextTrunc_fuse {w : Nat} (n1 n2 : Nat) (x : BitVec w) :
    zextTrunc w n2 (zextTrunc w n1 x) = zextTrunc w (min n1 n2) x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [getElem_zextTrunc n2, getElem_zextTrunc n1, getElem_zextTrunc (min n1 n2)]
  by_cases h1 : i < n1 <;> by_cases h2 : i < n2 <;> simp [h1, h2, Nat.lt_min]
/-- 7. Bitfield right-shift preserves narrowed width: `FitsUnsigned n x → FitsUnsigned (n - k) (x >>> k)`. -/
theorem fitsUnsigned_ushr {w : Nat} {n k : Nat} {x : BitVec w}
    (hx : FitsUnsigned n x) : FitsUnsigned (n - k) (x >>> k) := by
  intro i hi hge
  rw [BitVec.getElem_ushiftRight]
  by_cases hki : k + i < w
  · rw [BitVec.getLsbD_eq_getElem hki]; exact hx (k + i) hki (by omega)
  · exact getLsbD_of_le x (by omega)
/-- 7b. Redundant mask after bitfield right-shift: `(x >>> k) &&& lowMask w m = x >>> k`
    when `FitsUnsigned n x` and `n - k ≤ m`. -/
theorem ushr_and_lowMask_elim {w : Nat} {n k m : Nat} (x : BitVec w)
    (hx : FitsUnsigned n x) (hbound : n - k ≤ m) :
    (x >>> k) &&& lowMask w m = x >>> k :=
  and_lowMask_elim_of_fits (x >>> k) (fitsUnsigned_ushr hx) hbound

/-! ## Section 3: Abstract Bit-Width & Known-Zero Domain (`BitFact w`) -/
structure BitFact (w : Nat) where
  knownZero : BitVec w
  maxWidth  : Nat
deriving DecidableEq, Repr
def BitFact.top (w : Nat) : BitFact w := ⟨0#w, w⟩
def BitFact.satisfies {w : Nat} (f : BitFact w) (x : BitVec w) : Prop :=
  KnownZeroMask f.knownZero x ∧ FitsUnsigned f.maxWidth x
theorem BitFact.top_satisfies {w : Nat} (x : BitVec w) : (BitFact.top w).satisfies x :=
  ⟨by simp [BitFact.top, KnownZeroMask], fitsUnsigned_full x⟩
def BitFact.ofConst {w : Nat} (c : BitVec w) : BitFact w :=
  ⟨~~~c, if c = 0#w then 0 else w⟩
def BitFact.band {w : Nat} (f1 f2 : BitFact w) : BitFact w :=
  ⟨f1.knownZero ||| f2.knownZero, min f1.maxWidth f2.maxWidth⟩
def BitFact.bor {w : Nat} (f1 f2 : BitFact w) : BitFact w :=
  ⟨f1.knownZero &&& f2.knownZero, max f1.maxWidth f2.maxWidth⟩
def BitFact.bxor {w : Nat} (f1 f2 : BitFact w) : BitFact w :=
  ⟨f1.knownZero &&& f2.knownZero, max f1.maxWidth f2.maxWidth⟩
def BitFact.shl {w : Nat} (f : BitFact w) (k : Nat) : BitFact w :=
  ⟨(f.knownZero <<< k) ||| lowMask w k, min w (f.maxWidth + k)⟩
def BitFact.ushr {w : Nat} (f : BitFact w) (k : Nat) : BitFact w :=
  ⟨(f.knownZero >>> k) ||| ~~~lowMask w (w - k), f.maxWidth - k⟩
def BitFact.zext {w : Nat} (f : BitFact w) (n : Nat) : BitFact w :=
  ⟨f.knownZero ||| ~~~lowMask w n, min f.maxWidth n⟩
def BitFact.join {w : Nat} (f1 f2 : BitFact w) : BitFact w :=
  ⟨f1.knownZero &&& f2.knownZero, max f1.maxWidth f2.maxWidth⟩
theorem BitFact.ofConst_sound {w : Nat} (c : BitVec w) : (BitFact.ofConst c).satisfies c := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hnot
    simp only [BitFact.ofConst, BitVec.getElem_not] at hnot
    cases hc : c[i] <;> simp [hc] at hnot ⊢
  · unfold BitFact.ofConst
    split
    · next hz => subst hz; exact fitsUnsigned_zero 0
    · exact fitsUnsigned_full c
theorem BitFact.band_sound {w : Nat} {f1 f2 : BitFact w} {x y : BitVec w}
    (hx : f1.satisfies x) (hy : f2.satisfies y) :
    (BitFact.band f1 f2).satisfies (x &&& y) := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hor
    rw [BitVec.getElem_and]
    rw [BitFact.band, BitVec.getElem_or] at hor
    cases h1 : f1.knownZero[i]
    · simp [h1] at hor; rw [knownZeroMask_getElem hy.1 hi hor, Bool.and_false]
    · rw [knownZeroMask_getElem hx.1 hi h1, Bool.false_and]
  · intro i hi hge
    rw [BitVec.getElem_and]
    by_cases h1 : f1.maxWidth ≤ i
    · rw [hx.2 i hi h1, Bool.false_and]
    · simp only [BitFact.band] at hge
      rw [hy.2 i hi (by omega), Bool.and_false]
theorem BitFact.bor_sound {w : Nat} {f1 f2 : BitFact w} {x y : BitVec w}
    (hx : f1.satisfies x) (hy : f2.satisfies y) :
    (BitFact.bor f1 f2).satisfies (x ||| y) := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hand
    rw [BitVec.getElem_or]; rw [BitFact.bor, BitVec.getElem_and] at hand
    have ⟨h1, h2⟩ : f1.knownZero[i] = true ∧ f2.knownZero[i] = true := by
      cases hk1 : f1.knownZero[i] <;> cases hk2 : f2.knownZero[i] <;> simp_all
    rw [knownZeroMask_getElem hx.1 hi h1, knownZeroMask_getElem hy.1 hi h2]; rfl
  · intro i hi hge; simp only [BitFact.bor] at hge
    rw [BitVec.getElem_or, hx.2 i hi (by omega), hy.2 i hi (by omega)]; rfl
theorem BitFact.bxor_sound {w : Nat} {f1 f2 : BitFact w} {x y : BitVec w}
    (hx : f1.satisfies x) (hy : f2.satisfies y) :
    (BitFact.bxor f1 f2).satisfies (x ^^^ y) := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hand
    rw [BitVec.getElem_xor]; rw [BitFact.bxor, BitVec.getElem_and] at hand
    have ⟨h1, h2⟩ : f1.knownZero[i] = true ∧ f2.knownZero[i] = true := by
      cases hk1 : f1.knownZero[i] <;> cases hk2 : f2.knownZero[i] <;> simp_all
    rw [knownZeroMask_getElem hx.1 hi h1, knownZeroMask_getElem hy.1 hi h2]; rfl
  · intro i hi hge; simp only [BitFact.bxor] at hge
    rw [BitVec.getElem_xor, hx.2 i hi (by omega), hy.2 i hi (by omega)]; rfl
theorem BitFact.shl_sound {w : Nat} {f : BitFact w} {x : BitVec w} (k : Nat)
    (hx : f.satisfies x) : (BitFact.shl f k).satisfies (x <<< k) := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hor
    rw [BitVec.getElem_shiftLeft hi]
    rw [BitFact.shl, BitVec.getElem_or, BitVec.getElem_shiftLeft hi, getElem_lowMask w k i hi] at hor
    by_cases hik : i < k
    · simp [hik]
    · simp only [hik, decide_false, Bool.not_false, Bool.true_and, Bool.or_false] at hor ⊢
      exact knownZeroMask_getElem hx.1 (by omega) hor
  · intro i hi hge; simp only [BitFact.shl] at hge
    rw [BitVec.getElem_shiftLeft hi]
    by_cases hik : i < k
    · simp [hik]
    · simp only [hik, decide_false, Bool.not_false, Bool.true_and]
      exact hx.2 (i - k) (by omega) (by omega)
theorem BitFact.ushr_sound {w : Nat} {f : BitFact w} {x : BitVec w} (k : Nat)
    (hx : f.satisfies x) : (BitFact.ushr f k).satisfies (x >>> k) := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hor
    rw [BitVec.getElem_ushiftRight]
    rw [BitFact.ushr, BitVec.getElem_or, BitVec.getElem_ushiftRight,
        BitVec.getElem_not, getElem_lowMask w (w - k) i hi] at hor
    by_cases hki : k + i < w
    · have hik : i < w - k := by omega
      simp only [hik, decide_true, Bool.not_true, Bool.or_false] at hor
      rw [BitVec.getLsbD_eq_getElem hki] at hor ⊢
      exact knownZeroMask_getElem hx.1 hki hor
    · exact getLsbD_of_le x (by omega)
  · exact fitsUnsigned_ushr hx.2
theorem BitFact.zext_sound {w : Nat} {f : BitFact w} {x : BitVec w} (n : Nat)
    (hx : f.satisfies x) : (BitFact.zext f n).satisfies (zextTrunc w n x) := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hor
    rw [getElem_zextTrunc n x i hi]
    rw [BitFact.zext, BitVec.getElem_or, BitVec.getElem_not, getElem_lowMask w n i hi] at hor
    by_cases hin : i < n
    · simp only [hin, decide_true, Bool.not_true, Bool.or_false, Bool.true_and] at hor ⊢
      exact knownZeroMask_getElem hx.1 hi hor
    · simp [hin]
  · intro i hi hge; simp only [BitFact.zext] at hge
    rw [getElem_zextTrunc n x i hi]
    by_cases hin : i < n
    · simp only [hin, decide_true, Bool.true_and]; exact hx.2 i hi (by omega)
    · simp [hin]
theorem BitFact.join_sound_left {w : Nat} {f1 f2 : BitFact w} {x : BitVec w}
    (hx : f1.satisfies x) : (BitFact.join f1 f2).satisfies x := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hand
    rw [BitFact.join, BitVec.getElem_and] at hand
    have h1 : f1.knownZero[i] = true := by cases hk : f1.knownZero[i] <;> simp_all
    exact knownZeroMask_getElem hx.1 hi h1
  · exact fitsUnsigned_mono (Nat.le_max_left _ _) hx.2
theorem BitFact.join_sound_right {w : Nat} {f1 f2 : BitFact w} {y : BitVec w}
    (hy : f2.satisfies y) : (BitFact.join f1 f2).satisfies y := by
  constructor
  · apply knownZeroMask_of_forall; intro i hi hand
    rw [BitFact.join, BitVec.getElem_and] at hand
    have h2 : f2.knownZero[i] = true := by cases hk : f2.knownZero[i] <;> simp_all
    exact knownZeroMask_getElem hy.1 hi h2
  · exact fitsUnsigned_mono (Nat.le_max_right _ _) hy.2

/-! ## Section 4: Bitfield/Shift/Mask IR, Optimization Pass, and Soundness -/
abbrev Reg := Nat
inductive Expr (w : Nat) where
  | var   (r : Reg) | const (c : BitVec w)
  | band  (a b : Expr w) | bor (a b : Expr w) | bxor (a b : Expr w)
  | shl   (a : Expr w) (k : Nat) | ushr (a : Expr w) (k : Nat) | zext (a : Expr w) (n : Nat)
deriving DecidableEq, Repr
def evalExpr {w : Nat} (env : Reg → BitVec w) : Expr w → BitVec w
  | .var r    => env r
  | .const c  => c
  | .band a b => evalExpr env a &&& evalExpr env b
  | .bor a b  => evalExpr env a ||| evalExpr env b
  | .bxor a b => evalExpr env a ^^^ evalExpr env b
  | .shl a k  => evalExpr env a <<< k
  | .ushr a k => evalExpr env a >>> k
  | .zext a n => zextTrunc w n (evalExpr env a)
def analyzeExpr {w : Nat} (aenv : Reg → BitFact w) : Expr w → BitFact w
  | .var r    => aenv r
  | .const c  => BitFact.ofConst c
  | .band a b => BitFact.band (analyzeExpr aenv a) (analyzeExpr aenv b)
  | .bor a b  => BitFact.bor (analyzeExpr aenv a) (analyzeExpr aenv b)
  | .bxor a b => BitFact.bxor (analyzeExpr aenv a) (analyzeExpr aenv b)
  | .shl a k  => BitFact.shl (analyzeExpr aenv a) k
  | .ushr a k => BitFact.ushr (analyzeExpr aenv a) k
  | .zext a n => BitFact.zext (analyzeExpr aenv a) n
def EnvSatisfies {w : Nat} (aenv : Reg → BitFact w) (env : Reg → BitVec w) : Prop :=
  ∀ r : Reg, (aenv r).satisfies (env r)
theorem analyzeExpr_sound {w : Nat} (aenv : Reg → BitFact w) (env : Reg → BitVec w)
    (hsat : EnvSatisfies aenv env) :
    ∀ e : Expr w, (analyzeExpr aenv e).satisfies (evalExpr env e)
  | .var r    => hsat r
  | .const c  => BitFact.ofConst_sound c
  | .band a b => BitFact.band_sound (analyzeExpr_sound aenv env hsat a) (analyzeExpr_sound aenv env hsat b)
  | .bor a b  => BitFact.bor_sound  (analyzeExpr_sound aenv env hsat a) (analyzeExpr_sound aenv env hsat b)
  | .bxor a b => BitFact.bxor_sound (analyzeExpr_sound aenv env hsat a) (analyzeExpr_sound aenv env hsat b)
  | .shl a k  => BitFact.shl_sound k (analyzeExpr_sound aenv env hsat a)
  | .ushr a k => BitFact.ushr_sound k (analyzeExpr_sound aenv env hsat a)
  | .zext a n => BitFact.zext_sound n (analyzeExpr_sound aenv env hsat a)
/-- Decidable check: does `f` prove that masking by `m` is a no-op? -/
def maskIsRedundant {w : Nat} (f : BitFact w) (m : BitVec w) : Bool :=
  (~~~m &&& f.knownZero == ~~~m) || (lowMask w f.maxWidth &&& ~~~m == 0#w)
theorem maskIsRedundant_sound {w : Nat} {f : BitFact w} {x m : BitVec w}
    (hsat : f.satisfies x) (hred : maskIsRedundant f m = true) : x &&& m = x := by
  unfold maskIsRedundant at hred
  simp only [Bool.or_eq_true, beq_iff_eq] at hred
  rcases hred with hkz | hfit
  · exact and_mask_elim_of_covered_knownZero x m f.knownZero hsat.1 hkz
  · exact and_mask_elim_of_fits_submask x m hsat.2 hfit
/-- Local constant-mask simplification: folds chained masks and eliminates redundant masks. -/
def simplifyAndMask {w : Nat} (aenv : Reg → BitFact w) (x : Expr w) (m : BitVec w) : Expr w :=
  match x with
  | .band y (.const m1) =>
      let mCombined := m1 &&& m
      if maskIsRedundant (analyzeExpr aenv y) mCombined then y
      else if m1 &&& m == m1 then .band y (.const m1)
      else .band y (.const mCombined)
  | _ =>
      if maskIsRedundant (analyzeExpr aenv x) m then x
      else .band x (.const m)
/-- Local zero-extension simplification: fuses chained extensions and elides redundant ones. -/
def simplifyZext {w : Nat} (aenv : Reg → BitFact w) (x : Expr w) (n : Nat) : Expr w :=
  match x with
  | .zext inner n1 =>
      let nMin := min n1 n
      let fin := analyzeExpr aenv inner
      if decide (fin.maxWidth ≤ nMin) || maskIsRedundant fin (lowMask w nMin) then inner
      else .zext inner nMin
  | _ =>
      let fx := analyzeExpr aenv x
      if decide (fx.maxWidth ≤ n) || maskIsRedundant fx (lowMask w n) then x
      else .zext x n
/-- Bottom-up redundant mask, shift-pair, and zero-extension elimination pass. -/
def optExpr {w : Nat} (aenv : Reg → BitFact w) : Expr w → Expr w
  | .var r    => .var r
  | .const c  => .const c
  | .band a b =>
      let a' := optExpr aenv a
      let b' := optExpr aenv b
      match b' with
      | .const m => simplifyAndMask aenv a' m
      | _ => .band a' b'
  | .bor a b  => .bor (optExpr aenv a) (optExpr aenv b)
  | .bxor a b => .bxor (optExpr aenv a) (optExpr aenv b)
  | .shl a k  => .shl (optExpr aenv a) k
  | .ushr a k =>
      let a' := optExpr aenv a
      match a' with
      | .shl inner k1 =>
          if k1 == k && decide ((analyzeExpr aenv inner).maxWidth + k ≤ w) then inner
          else .ushr a' k
      | _ => .ushr a' k
  | .zext a n => simplifyZext aenv (optExpr aenv a) n
theorem simplifyAndMask_sound {w : Nat} (aenv : Reg → BitFact w) (env : Reg → BitVec w)
    (hsat : EnvSatisfies aenv env) (x : Expr w) (m : BitVec w) :
    evalExpr env (simplifyAndMask aenv x m) = evalExpr env x &&& m := by
  unfold simplifyAndMask
  split
  · next y m1 =>
      simp only [evalExpr]
      rw [and_mask_fold]
      split
      · next hred => exact (maskIsRedundant_sound (analyzeExpr_sound aenv env hsat y) hred).symm
      · split
        · next hsub => simp only [evalExpr]; rw [beq_iff_eq.mp hsub]
        · rfl
  · split
    · next hred => exact (maskIsRedundant_sound (analyzeExpr_sound aenv env hsat x) hred).symm
    · rfl
theorem simplifyZext_sound {w : Nat} (aenv : Reg → BitFact w) (env : Reg → BitVec w)
    (hsat : EnvSatisfies aenv env) (x : Expr w) (n : Nat) :
    evalExpr env (simplifyZext aenv x n) = zextTrunc w n (evalExpr env x) := by
  unfold simplifyZext
  split
  · next inner n1 =>
      simp only [evalExpr]; rw [zextTrunc_fuse]
      split
      · next hcond =>
          have hfin := analyzeExpr_sound aenv env hsat inner
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with hle | hred
          · exact (zextTrunc_elim_of_fits _ hfin.2 hle).symm
          · rw [zextTrunc_eq_and_lowMask]; exact (maskIsRedundant_sound hfin hred).symm
      · rfl
  · dsimp only; split
    · next hcond =>
        have hfx := analyzeExpr_sound aenv env hsat x
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with hle | hred
        · exact (zextTrunc_elim_of_fits _ hfx.2 hle).symm
        · rw [zextTrunc_eq_and_lowMask]; exact (maskIsRedundant_sound hfx hred).symm
    · rfl
/-- Main expression soundness theorem: `optExpr` preserves bit-exact semantics for all inputs. -/
theorem optExpr_sound {w : Nat} (aenv : Reg → BitFact w) (env : Reg → BitVec w)
    (hsat : EnvSatisfies aenv env) :
    ∀ e : Expr w, evalExpr env (optExpr aenv e) = evalExpr env e
  | .var _ => rfl
  | .const _ => rfl
  | .band a b => by
      have iha := optExpr_sound aenv env hsat a
      have ihb := optExpr_sound aenv env hsat b
      simp only [optExpr]
      cases hb : optExpr aenv b with
      | const m =>
          rw [simplifyAndMask_sound aenv env hsat (optExpr aenv a) m]
          simp only [evalExpr]; rw [iha, ← ihb, hb]; rfl
      | var _ | band _ _ | bor _ _ | bxor _ _ | shl _ _ | ushr _ _ | zext _ _ =>
          simp only [evalExpr]; rw [iha, ← ihb, hb]; rfl
  | .bor a b => by
      simp only [optExpr, evalExpr, optExpr_sound aenv env hsat a, optExpr_sound aenv env hsat b]
  | .bxor a b => by
      simp only [optExpr, evalExpr, optExpr_sound aenv env hsat a, optExpr_sound aenv env hsat b]
  | .shl a k => by
      simp only [optExpr, evalExpr, optExpr_sound aenv env hsat a]
  | .ushr a k => by
      have iha := optExpr_sound aenv env hsat a
      simp only [optExpr]
      cases ha : optExpr aenv a with
      | shl inner k1 =>
          simp only []
          split
          · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rcases hcond with ⟨hk, hbound⟩
              have hfin := (analyzeExpr_sound aenv env hsat inner).2
              simp only [evalExpr]; rw [← iha, ha]; simp only [evalExpr, hk]
              exact (shl_ushr_elim_of_fits (evalExpr env inner) hfin hbound).symm
          · simp only [evalExpr]; rw [← iha, ha]; rfl
      | var _ | const _ | band _ _ | bor _ _ | bxor _ _ | ushr _ _ | zext _ _ =>
          simp only [evalExpr]; rw [← iha, ha]; rfl
  | .zext a n => by
      simp only [optExpr]
      rw [simplifyZext_sound aenv env hsat (optExpr aenv a) n, optExpr_sound aenv env hsat a]; rfl

/-! ## Section 5: Straight-Line SSA Program Lifting and Whole-Program Soundness -/
abbrev SsaProg (w : Nat) := List (Reg × Expr w)
def updateEnv {α : Type} (env : Reg → α) (r : Reg) (v : α) : Reg → α :=
  fun k => if k == r then v else env k
def evalProg {w : Nat} (env : Reg → BitVec w) : SsaProg w → (Reg → BitVec w)
  | [] => env
  | (r, e) :: rest => evalProg (updateEnv env r (evalExpr env e)) rest
def optProg {w : Nat} (aenv : Reg → BitFact w) : SsaProg w → SsaProg w
  | [] => []
  | (r, e) :: rest =>
      (r, optExpr aenv e) :: optProg (updateEnv aenv r (analyzeExpr aenv e)) rest
theorem envSatisfies_update {w : Nat} {aenv : Reg → BitFact w} {env : Reg → BitVec w}
    (hsat : EnvSatisfies aenv env) (r : Reg) {f : BitFact w} {v : BitVec w}
    (hfv : f.satisfies v) :
    EnvSatisfies (updateEnv aenv r f) (updateEnv env r v) := by
  intro k; unfold updateEnv
  by_cases hkr : (k == r) = true
  · simp [hkr, hfv]
  · simp [hkr, hsat k]
/-- Whole-program SSA soundness: every register has bit-exact identical value after `optProg`. -/
theorem optProg_sound {w : Nat} :
    ∀ (prog : SsaProg w) (aenv : Reg → BitFact w) (env : Reg → BitVec w),
      EnvSatisfies aenv env →
      evalProg env (optProg aenv prog) = evalProg env prog
  | [], _, _, _ => rfl
  | (r, e) :: rest, aenv, env, hsat => by
      simp only [optProg, evalProg]
      rw [optExpr_sound aenv env hsat e]
      exact optProg_sound rest (updateEnv aenv r (analyzeExpr aenv e))
        (updateEnv env r (evalExpr env e))
        (envSatisfies_update hsat r (analyzeExpr_sound aenv env hsat e))

/-! ## Section 6: Positive Witness & Negative-Control Counterexamples -/
/-- Witness: 64-bit chained mask + shift round-trip + zero-extension all eliminate cleanly
    for a known 16-bit input (`r0` has `maxWidth = 16`). -/
def witnessAenv : Reg → BitFact 64 :=
  fun r => if r == 0 then ⟨~~~lowMask 64 16, 16⟩ else BitFact.top 64
def witnessProg : SsaProg 64 :=
  [ (1, .band (.band (.var 0) (.const (lowMask 64 16))) (.const (lowMask 64 32)))
  , (2, .ushr (.shl (.var 1) 48) 48)
  , (3, .zext (.var 2) 24)
  ]
theorem witness_opt_fires :
    optProg witnessAenv witnessProg = [ (1, .var 0), (2, .var 1), (3, .var 2) ] := by
  decide
theorem witness_semantic_equiv (env : Reg → BitVec 64) (hsat : EnvSatisfies witnessAenv env) :
    evalProg env (optProg witnessAenv witnessProg) = evalProg env witnessProg :=
  optProg_sound witnessProg witnessAenv env hsat
/-- Negative Control 1: without mask subsumption (`m1 & m2 = m1`), dropping `m2` is unsound. -/
theorem neg_ctrl_mask_subsumption_required :
    ¬ (∀ (x : BitVec 64), (x &&& 0xFF#64) &&& 0x0F#64 = x &&& 0xFF#64) := by
  intro h; have hbad := h 0xFF#64; revert hbad; decide
/-- Negative Control 2: when `activeWidth + k = 57 + 8 = 65 > 64`, `(x <<< 8) >>> 8` loses bit 56. -/
theorem neg_ctrl_shl_ushr_width_bound_required :
    ¬ (∀ (x : BitVec 64), FitsUnsigned 57 x → (x <<< 8) >>> 8 = x) := by
  intro h
  have hfit : FitsUnsigned 57 (1#64 <<< 56) := by rw [fitsUnsigned_iff_toNat_lt]; decide
  have hbad := h (1#64 <<< 56) hfit; revert hbad; decide
/-- Negative Control 3: when `activeWidth = 17 > 16`, eliding `zextTrunc 64 16` corrupts bit 16. -/
theorem neg_ctrl_zext_width_bound_required :
    ¬ (∀ (x : BitVec 64), FitsUnsigned 17 x → zextTrunc 64 16 x = x) := by
  intro h
  have hfit : FitsUnsigned 17 (1#64 <<< 16) := by rw [fitsUnsigned_iff_toNat_lt]; decide
  have hbad := h (1#64 <<< 16) hfit; revert hbad; decide
/-- Negative Control 4: without knowing bit 0 is zero, eliminating `x &&& 0xFE#64` is unsound. -/
theorem neg_ctrl_known_zero_required :
    ¬ (∀ (x : BitVec 64), x &&& 0xFE#64 = x) := by
  intro h; have hbad := h 1#64; revert hbad; decide
/-- Negative Control 5: `(x >>> 4) <<< 4` clears low bits even for narrow values (`FitsUnsigned 8 x`). -/
theorem neg_ctrl_shift_direction_required :
    ¬ (∀ (x : BitVec 64), FitsUnsigned 8 x → (x >>> 4) <<< 4 = x) := by
  intro h
  have hfit : FitsUnsigned 8 0x1F#64 := by rw [fitsUnsigned_iff_toNat_lt]; decide
  have hbad := h 0x1F#64 hfit; revert hbad; decide

end ZedVerify.OptBitfieldAndShiftMaskElimSound
