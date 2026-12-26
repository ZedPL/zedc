/-
  Wave 96 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w96_lean_07_k7_exdc_lut6_sound`)
  Repository: ZedPL/zedc  |  Module: verify/lean/zed_k7_exdc_lut6_sound.lean
  Soundness of External Don't-Care (EXDC) Kintex-7 LUT6 minimization under ZIR
  interval & congruence invariants: if `f_min` agrees with `f_orig` on the care set
  `on_mask ∪ off_mask` (complement of `dc_mask`), then for every reachable 6-bit input `x`
  satisfying the ZIR interval/congruence invariant, `evalLut6 f_min x = evalLut6 f_orig x`.
  Standalone Lean 4 (`Init` only). Zero Mathlib, zero `sorry`/`admit`/`axiom`/warnings.
-/

namespace ZedK7ExdcLut6Sound

/-! === 1. ZIR Interval & Congruence Abstract Domain === -/
/-- Closed integer interval `[lo, hi]` representing ZIR range facts. -/
structure ZirInterval where
  lo : Int
  hi : Int
def ZirInterval.mem (x : Int) (iv : ZirInterval) : Prop := iv.lo ≤ x ∧ x ≤ iv.hi
def ZirInterval.memB (x : Int) (iv : ZirInterval) : Bool := decide (iv.lo ≤ x) && decide (x ≤ iv.hi)
theorem ZirInterval.memB_eq_true (x : Int) (iv : ZirInterval) : iv.memB x = true ↔ iv.mem x := by
  simp [ZirInterval.memB, ZirInterval.mem]
def ZirInterval.meet (a b : ZirInterval) : ZirInterval := { lo := max a.lo b.lo, hi := min a.hi b.hi }
theorem ZirInterval.mem_meet (x : Int) (a b : ZirInterval) :
    (a.meet b).mem x ↔ a.mem x ∧ b.mem x := by
  simp only [ZirInterval.meet, ZirInterval.mem]; omega
/-- ZIR modular congruence `x ≡ rem (mod modulus)` (`modulus = 0` denotes singleton `{rem}`). -/
structure ZirCongruence where
  rem : Int
  modulus : Nat
def ZirCongruence.mem (x : Int) (c : ZirCongruence) : Prop :=
  if c.modulus = 0 then x = c.rem else (x - c.rem) % (c.modulus : Int) = 0
def ZirCongruence.memB (x : Int) (c : ZirCongruence) : Bool :=
  if c.modulus = 0 then decide (x = c.rem) else decide ((x - c.rem) % (c.modulus : Int) = 0)
theorem ZirCongruence.memB_eq_true (x : Int) (c : ZirCongruence) : c.memB x = true ↔ c.mem x := by
  unfold ZirCongruence.memB ZirCongruence.mem; split <;> simp
def ZirCongruence.top : ZirCongruence := { rem := 0, modulus := 1 }
theorem ZirCongruence.mem_top (x : Int) : ZirCongruence.top.mem x := by
  simp [ZirCongruence.top, ZirCongruence.mem]
/-- Reduced product of ZIR interval and congruence invariants. -/
structure ZirDomain where
  interval : ZirInterval
  congruence : ZirCongruence
def ZirDomain.mem (x : Int) (d : ZirDomain) : Prop := d.interval.mem x ∧ d.congruence.mem x
def ZirDomain.memB (x : Int) (d : ZirDomain) : Bool := d.interval.memB x && d.congruence.memB x
theorem ZirDomain.memB_eq_true (x : Int) (d : ZirDomain) : d.memB x = true ↔ d.mem x := by
  simp [ZirDomain.memB, ZirDomain.mem, ZirInterval.memB_eq_true, ZirCongruence.memB_eq_true]
def ZirDomain.Refines (d_sub d_sup : ZirDomain) : Prop := ∀ v : Int, d_sub.mem v → d_sup.mem v

/-! === 2. Kintex-7 LUT6 Semantics & Pin Operations === -/
def evalLut6 (tt : BitVec 64) (x : BitVec 6) : Bool := tt.getLsbD x.toNat
def decodeU6 (x : BitVec 6) : Int := (x.toNat : Int)
def decodeS6 (x : BitVec 6) : Int := x.toInt
def pinVal (x : BitVec 6) (k : Fin 6) : Bool := x.getLsbD k.val
def flipPin (x : BitVec 6) (k : Fin 6) : BitVec 6 := x ^^^ (1#6 <<< k.val)
theorem flipPin_involutive (x : BitVec 6) (k : Fin 6) : flipPin (flipPin x k) k = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp [flipPin, BitVec.getLsbD_xor]
theorem flipPin_comm (x : BitVec 6) (j k : Fin 6) :
    flipPin (flipPin x j) k = flipPin (flipPin x k) j := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [flipPin, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases (1#6 <<< j.val).getLsbD i <;> cases (1#6 <<< k.val).getLsbD i <;> rfl
theorem pinVal_flipPin (x : BitVec 6) (k : Fin 6) : pinVal (flipPin x k) k = !(pinVal x k) := by
  unfold pinVal flipPin; rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]; simp [k.isLt]
private theorem ofNat6_toNat_lt {i : Nat} (hi : i < 64) : (BitVec.ofNat 6 i).toNat = i := by
  simp [Nat.mod_eq_of_lt hi]

/-! === 3. EXDC Specification (`on_mask`, `off_mask`, `dc_mask`) & Care Set === -/
/-- Incompletely-Specified Function (ISF) for a 6-input LUT6. -/
structure ExdcSpec where
  on_mask  : BitVec 64
  off_mask : BitVec 64
  dc_mask  : BitVec 64
/-- Care set mask: `on_mask ∪ off_mask`. -/
def ExdcSpec.care_mask (s : ExdcSpec) : BitVec 64 := s.on_mask ||| s.off_mask
/-- Pairwise disjointness and total 64-minterm coverage of `(on_mask, off_mask, dc_mask)`. -/
structure ExdcSpec.WellFormed (s : ExdcSpec) : Prop where
  on_off_disjoint : (s.on_mask &&& s.off_mask) = 0#64
  on_dc_disjoint  : (s.on_mask &&& s.dc_mask) = 0#64
  off_dc_disjoint : (s.off_mask &&& s.dc_mask) = 0#64
  partition_cover : (s.on_mask ||| s.off_mask ||| s.dc_mask) = ~~~(0#64)
/-- For any well-formed EXDC spec, the care set `on_mask ∪ off_mask` equals `¬dc_mask`. -/
theorem ExdcSpec.care_mask_eq_compl_dc (s : ExdcSpec) (hwf : s.WellFormed) :
    s.care_mask = ~~~s.dc_mask := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun bv => bv.getLsbD i) hwf.on_dc_disjoint
  have h2 := congrArg (fun bv => bv.getLsbD i) hwf.off_dc_disjoint
  have h3 := congrArg (fun bv => bv.getLsbD i) hwf.partition_cover
  simp only [ExdcSpec.care_mask, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
             BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h1 h2 h3 ⊢
  revert h1 h2 h3
  cases s.on_mask.getLsbD i <;> cases s.off_mask.getLsbD i <;> cases s.dc_mask.getLsbD i <;> simp
theorem ExdcSpec.care_bit_iff_not_dc (s : ExdcSpec) (hwf : s.WellFormed) (x : BitVec 6) :
    s.care_mask.getLsbD x.toNat = true ↔ s.dc_mask.getLsbD x.toNat = false := by
  rw [s.care_mask_eq_compl_dc hwf, BitVec.getLsbD_not]; simp [x.isLt]
def exdcSpecOf (f_orig dc_mask : BitVec 64) : ExdcSpec :=
  { on_mask := f_orig &&& ~~~dc_mask, off_mask := (~~~f_orig) &&& ~~~dc_mask, dc_mask := dc_mask }
theorem exdcSpecOf_wellFormed (f_orig dc_mask : BitVec 64) :
    (exdcSpecOf f_orig dc_mask).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [exdcSpecOf, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
               BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] <;>
    cases f_orig.getLsbD i <;> cases dc_mask.getLsbD i <;> rfl
theorem exdcSpecOf_care_mask (f_orig dc_mask : BitVec 64) :
    (exdcSpecOf f_orig dc_mask).care_mask = ~~~dc_mask :=
  (exdcSpecOf f_orig dc_mask).care_mask_eq_compl_dc (exdcSpecOf_wellFormed f_orig dc_mask)
def maskOfPredAux (p : BitVec 6 → Bool) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 =>
    let rest := maskOfPredAux p n
    if p (BitVec.ofNat 6 n) then rest ||| (1#64 <<< n) else rest
private theorem getLsbD_maskOfPredAux (p : BitVec 6 → Bool) (n i : Nat) (hi : i < 64) :
    (maskOfPredAux p n).getLsbD i = if i < n then p (BitVec.ofNat 6 i) else false := by
  induction n with
  | zero => simp [maskOfPredAux]
  | succ k ih =>
    unfold maskOfPredAux
    by_cases hpk : p (BitVec.ofNat 6 k) = true
    · simp only [hpk, ite_true, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, hi,
                 decide_true, Bool.true_and]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : i = k
        · subst heq; simp [hpk]
        · have hlt' : ¬(i < k + 1) := by omega
          have hsub : i - k ≠ 0 := by omega
          simp [hlt, hlt', BitVec.getLsbD_one, hsub]
    · simp only [hpk, Bool.false_eq_true, ite_false, ih]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : i = k
        · subst heq; simp [Bool.eq_false_iff.mpr hpk]
        · have hlt' : ¬(i < k + 1) := by omega
          simp [hlt, hlt']
def careMaskOfPred (p : BitVec 6 → Bool) : BitVec 64 := maskOfPredAux p 64
def dcMaskOfPred (p : BitVec 6 → Bool) : BitVec 64 := ~~~(careMaskOfPred p)
theorem getLsbD_careMaskOfPred (p : BitVec 6 → Bool) (x : BitVec 6) :
    (careMaskOfPred p).getLsbD x.toNat = p x := by
  unfold careMaskOfPred; rw [getLsbD_maskOfPredAux p 64 x.toNat x.isLt]; simp [x.isLt]
theorem getLsbD_dcMaskOfPred (p : BitVec 6 → Bool) (x : BitVec 6) :
    (dcMaskOfPred p).getLsbD x.toNat = !p x := by
  unfold dcMaskOfPred; rw [BitVec.getLsbD_not, getLsbD_careMaskOfPred]; simp [x.isLt]
def careMaskOfU6 (d : ZirDomain) : BitVec 64 := careMaskOfPred (fun x => d.memB (decodeU6 x))
def dcMaskOfU6   (d : ZirDomain) : BitVec 64 := dcMaskOfPred   (fun x => d.memB (decodeU6 x))
def careMaskOfS6 (d : ZirDomain) : BitVec 64 := careMaskOfPred (fun x => d.memB (decodeS6 x))
def dcMaskOfS6   (d : ZirDomain) : BitVec 64 := dcMaskOfPred   (fun x => d.memB (decodeS6 x))
def DcSoundFor (dc_mask : BitVec 64) (P : BitVec 6 → Prop) : Prop :=
  ∀ x : BitVec 6, P x → dc_mask.getLsbD x.toNat = false
theorem dcMaskOfU6_sound (d : ZirDomain) :
    DcSoundFor (dcMaskOfU6 d) (fun x => d.mem (decodeU6 x)) := by
  intro x hx; unfold dcMaskOfU6; rw [getLsbD_dcMaskOfPred]
  simp [(d.memB_eq_true (decodeU6 x)).mpr hx]
theorem dcMaskOfS6_sound (d : ZirDomain) :
    DcSoundFor (dcMaskOfS6 d) (fun x => d.mem (decodeS6 x)) := by
  intro x hx; unfold dcMaskOfS6; rw [getLsbD_dcMaskOfPred]
  simp [(d.memB_eq_true (decodeS6 x)).mpr hx]

/-! === 4. Care-Set Agreement & Master EXDC LUT6 Soundness Theorems === -/
def AgreesOnCare (care_mask f_min f_orig : BitVec 64) : Prop :=
  ∀ x : BitVec 6, care_mask.getLsbD x.toNat = true → evalLut6 f_min x = evalLut6 f_orig x
theorem agreesOnCare_refl (care f : BitVec 64) : AgreesOnCare care f f := fun _ _ => rfl
theorem agreesOnCare_symm {care f g : BitVec 64} (h : AgreesOnCare care f g) :
    AgreesOnCare care g f := fun x hx => (h x hx).symm
theorem agreesOnCare_trans {care f g h : BitVec 64}
    (h1 : AgreesOnCare care f g) (h2 : AgreesOnCare care g h) :
    AgreesOnCare care f h := fun x hx => (h1 x hx).trans (h2 x hx)
theorem agreesOnCare_iff_mask_eq (care f_min f_orig : BitVec 64) :
    AgreesOnCare care f_min f_orig ↔ (f_min &&& care) = (f_orig &&& care) := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    cases hc : care.getLsbD i
    · simp
    · have hx := ofNat6_toNat_lt hi
      have hmin := h (BitVec.ofNat 6 i) (by rw [hx]; exact hc)
      unfold evalLut6 at hmin; rw [hx] at hmin; simp [hmin]
  · intro h x hx; unfold evalLut6
    have hbit := congrArg (fun bv => bv.getLsbD x.toNat) h
    simp only [BitVec.getLsbD_and, hx, Bool.and_true] at hbit; exact hbit
theorem agreesOnCare_iff_xor_zero (care f_min f_orig : BitVec 64) :
    AgreesOnCare care f_min f_orig ↔ ((f_min ^^^ f_orig) &&& care) = 0#64 := by
  rw [agreesOnCare_iff_mask_eq]; constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := congrArg (fun bv => bv.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb ⊢
    revert hb; cases f_min.getLsbD i <;> cases f_orig.getLsbD i <;> cases care.getLsbD i <;> simp
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := congrArg (fun bv => bv.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb ⊢
    revert hb; cases f_min.getLsbD i <;> cases f_orig.getLsbD i <;> cases care.getLsbD i <;> simp
/-- ISF bracket characterization: agreement on `on_mask ∪ off_mask` iff
    `on_mask ⊆ f_min` and `f_min ∩ off_mask = ∅`. -/
theorem agreesOnCare_iff_isf_bracket (f_orig dc_mask f_min : BitVec 64) :
    let s := exdcSpecOf f_orig dc_mask
    AgreesOnCare s.care_mask f_min f_orig ↔
      ((s.on_mask &&& ~~~f_min) = 0#64 ∧ (s.off_mask &&& f_min) = 0#64) := by
  dsimp only; rw [agreesOnCare_iff_mask_eq, exdcSpecOf_care_mask]; unfold exdcSpecOf; dsimp only
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun bv => bv.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
                 hi, decide_true, Bool.true_and] at hb ⊢
      revert hb; cases f_min.getLsbD i <;> cases f_orig.getLsbD i <;> cases dc_mask.getLsbD i <;> simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun bv => bv.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
                 hi, decide_true, Bool.true_and] at hb ⊢
      revert hb; cases f_min.getLsbD i <;> cases f_orig.getLsbD i <;> cases dc_mask.getLsbD i <;> simp
  · rintro ⟨h1, h2⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 := congrArg (fun bv => bv.getLsbD i) h1
    have hb2 := congrArg (fun bv => bv.getLsbD i) h2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and] at hb1 hb2 ⊢
    revert hb1 hb2; cases f_min.getLsbD i <;> cases f_orig.getLsbD i <;> cases dc_mask.getLsbD i <;> simp
/-- **Master EXDC Soundness Theorem**:
    If `f_min` agrees with `f_orig` on `on_mask ∪ off_mask` (complement of `dc_mask`),
    then `evalLut6 f_min x = evalLut6 f_orig x` for every reachable input `x`. -/
theorem exdc_lut6_sound (s : ExdcSpec) (P : BitVec 6 → Prop) (f_min f_orig : BitVec 64)
    (hwf : s.WellFormed) (hdc : DcSoundFor s.dc_mask P)
    (hagree : AgreesOnCare s.care_mask f_min f_orig) :
    ∀ x : BitVec 6, P x → evalLut6 f_min x = evalLut6 f_orig x := by
  intro x hx
  exact hagree x ((s.care_bit_iff_not_dc hwf x).mpr (hdc x hx))
/-- **ZIR Unsigned Interval/Congruence Master Soundness Theorem**. -/
theorem exdc_lut6_sound_zir_u6 (d : ZirDomain) (f_min f_orig : BitVec 64)
    (hagree : AgreesOnCare (exdcSpecOf f_orig (dcMaskOfU6 d)).care_mask f_min f_orig) :
    ∀ x : BitVec 6, d.mem (decodeU6 x) → evalLut6 f_min x = evalLut6 f_orig x :=
  exdc_lut6_sound (exdcSpecOf f_orig (dcMaskOfU6 d)) (fun x => d.mem (decodeU6 x)) f_min f_orig
    (exdcSpecOf_wellFormed f_orig (dcMaskOfU6 d)) (dcMaskOfU6_sound d) hagree
/-- **ZIR Signed Interval/Congruence Master Soundness Theorem**. -/
theorem exdc_lut6_sound_zir_s6 (d : ZirDomain) (f_min f_orig : BitVec 64)
    (hagree : AgreesOnCare (exdcSpecOf f_orig (dcMaskOfS6 d)).care_mask f_min f_orig) :
    ∀ x : BitVec 6, d.mem (decodeS6 x) → evalLut6 f_min x = evalLut6 f_orig x :=
  exdc_lut6_sound (exdcSpecOf f_orig (dcMaskOfS6 d)) (fun x => d.mem (decodeS6 x)) f_min f_orig
    (exdcSpecOf_wellFormed f_orig (dcMaskOfS6 d)) (dcMaskOfS6_sound d) hagree
/-- Domain-refinement monotonicity: soundness under `d_sup` transfers to any tighter `d_sub`. -/
theorem exdc_sound_of_refine {d_sub d_sup : ZirDomain} {f_min f_orig : BitVec 64}
    (href : d_sub.Refines d_sup)
    (hagree : AgreesOnCare (exdcSpecOf f_orig (dcMaskOfU6 d_sup)).care_mask f_min f_orig) :
    ∀ x : BitVec 6, d_sub.mem (decodeU6 x) → evalLut6 f_min x = evalLut6 f_orig x :=
  fun x hx => exdc_lut6_sound_zir_u6 d_sup f_min f_orig hagree x (href (decodeU6 x) hx)

/-! === 5. Verified EXDC Minimization Passes (Const Fold & Pin Elimination) === -/
def canFoldConst0 (s : ExdcSpec) : Bool := s.on_mask == 0#64
def canFoldConst1 (s : ExdcSpec) : Bool := s.off_mask == 0#64
theorem foldConst0_sound (f_orig dc : BitVec 64)
    (h : canFoldConst0 (exdcSpecOf f_orig dc) = true) :
    AgreesOnCare (exdcSpecOf f_orig dc).care_mask 0#64 f_orig := by
  rw [agreesOnCare_iff_mask_eq, exdcSpecOf_care_mask]
  unfold canFoldConst0 exdcSpecOf at h; simp only [beq_iff_eq] at h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun bv => bv.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and] at hb ⊢
  revert hb; cases f_orig.getLsbD i <;> cases dc.getLsbD i <;> simp
theorem foldConst1_sound (f_orig dc : BitVec 64)
    (h : canFoldConst1 (exdcSpecOf f_orig dc) = true) :
    AgreesOnCare (exdcSpecOf f_orig dc).care_mask (~~~0#64) f_orig := by
  rw [agreesOnCare_iff_mask_eq, exdcSpecOf_care_mask]
  unfold canFoldConst1 exdcSpecOf at h; simp only [beq_iff_eq] at h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun bv => bv.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and] at hb ⊢
  revert hb; cases f_orig.getLsbD i <;> cases dc.getLsbD i <;> simp
def IndepOfPin (tt : BitVec 64) (k : Fin 6) : Prop :=
  ∀ x : BitVec 6, evalLut6 tt (flipPin x k) = evalLut6 tt x
def swapPinMask (m : BitVec 64) (k : Fin 6) : BitVec 64 :=
  careMaskOfPred (fun x => m.getLsbD (flipPin x k).toNat)
theorem getLsbD_swapPinMask (m : BitVec 64) (k : Fin 6) (x : BitVec 6) :
    (swapPinMask m k).getLsbD x.toNat = m.getLsbD (flipPin x k).toNat :=
  getLsbD_careMaskOfPred _ x
def canElimPin (care tt : BitVec 64) (k : Fin 6) : Bool :=
  ((tt ^^^ swapPinMask tt k) &&& (care &&& swapPinMask care k)) == 0#64
def elimPin (care tt : BitVec 64) (k : Fin 6) : BitVec 64 :=
  (tt &&& care) ||| swapPinMask (tt &&& care) k
theorem elimPin_indep (care tt : BitVec 64) (k : Fin 6) :
    IndepOfPin (elimPin care tt k) k := by
  intro x; unfold elimPin evalLut6
  simp only [BitVec.getLsbD_or, getLsbD_swapPinMask, flipPin_involutive]
  exact Bool.or_comm _ _
theorem elimPin_agreesOnCare (care tt : BitVec 64) (k : Fin 6)
    (hcan : canElimPin care tt k = true) :
    AgreesOnCare care (elimPin care tt k) tt := by
  intro x hx; unfold canElimPin at hcan; simp only [beq_iff_eq] at hcan
  have hzero := congrArg (fun bv => bv.getLsbD x.toNat) hcan
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
             getLsbD_swapPinMask, hx, Bool.true_and] at hzero
  unfold elimPin evalLut6
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_swapPinMask, hx, Bool.and_true]
  cases hc2 : care.getLsbD (flipPin x k).toNat
  · simp
  · rw [hc2, Bool.and_true] at hzero
    revert hzero; cases tt.getLsbD x.toNat <;> cases tt.getLsbD (flipPin x k).toNat <;> simp
/-- Care symmetrization preserves previously eliminated pins across sequential pin elimination. -/
theorem elimPin_preserves_indep (care tt : BitVec 64) (j k : Fin 6)
    (htt : IndepOfPin tt j) (hcare : IndepOfPin care j) :
    IndepOfPin (elimPin care tt k) j := by
  intro x; unfold elimPin evalLut6
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_swapPinMask]
  have h1 : tt.getLsbD (flipPin x j).toNat = tt.getLsbD x.toNat := htt x
  have h2 : care.getLsbD (flipPin x j).toNat = care.getLsbD x.toNat := hcare x
  have h3 : tt.getLsbD (flipPin (flipPin x j) k).toNat = tt.getLsbD (flipPin x k).toNat := by
    rw [flipPin_comm]; exact htt (flipPin x k)
  have h4 : care.getLsbD (flipPin (flipPin x j) k).toNat = care.getLsbD (flipPin x k).toNat := by
    rw [flipPin_comm]; exact hcare (flipPin x k)
  rw [h1, h2, h3, h4]
def symCare (care : BitVec 64) (k : Fin 6) : BitVec 64 := care ||| swapPinMask care k
theorem symCare_covers (care : BitVec 64) (k : Fin 6) (x : BitVec 6)
    (hx : care.getLsbD x.toNat = true) : (symCare care k).getLsbD x.toNat = true := by
  unfold symCare; simp [BitVec.getLsbD_or, hx]
def elimStep (state : BitVec 64 × BitVec 64) (k : Fin 6) : BitVec 64 × BitVec 64 :=
  if canElimPin state.1 state.2 k then (symCare state.1 k, elimPin state.1 state.2 k) else state
theorem elimStep_sound (state : BitVec 64 × BitVec 64) (k : Fin 6) :
    AgreesOnCare state.1 (elimStep state k).2 state.2 ∧
    (∀ x : BitVec 6, state.1.getLsbD x.toNat = true → (elimStep state k).1.getLsbD x.toNat = true) := by
  unfold elimStep; split
  · rename_i hcan
    exact ⟨elimPin_agreesOnCare state.1 state.2 k hcan, fun x hx => symCare_covers state.1 k x hx⟩
  · exact ⟨agreesOnCare_refl state.1 state.2, fun _ hx => hx⟩
def elimSteps : List (Fin 6) → BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64
  | [], st => st
  | k :: ks, st => elimSteps ks (elimStep st k)
theorem elimSteps_sound (ks : List (Fin 6)) (st : BitVec 64 × BitVec 64) :
    AgreesOnCare st.1 (elimSteps ks st).2 st.2 ∧
    (∀ x : BitVec 6, st.1.getLsbD x.toNat = true → (elimSteps ks st).1.getLsbD x.toNat = true) := by
  induction ks generalizing st with
  | nil => exact ⟨agreesOnCare_refl st.1 st.2, fun _ hx => hx⟩
  | cons k ks ih =>
    have ⟨a1, c1⟩ := elimStep_sound st k
    have ⟨a2, c2⟩ := ih (elimStep st k)
    exact ⟨fun x hx => (a2 x (c1 x hx)).trans (a1 x hx), fun x hx => c2 x (c1 x hx)⟩
def allPins6 : List (Fin 6) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
/-- Full 6-pin iterative EXDC LUT6 minimizer (const-0/1 fold + pins `I0..I5` elimination). -/
def minimizeExdcLut6 (care f_orig : BitVec 64) : BitVec 64 :=
  if canFoldConst0 (exdcSpecOf f_orig (~~~care)) then 0#64
  else if canFoldConst1 (exdcSpecOf f_orig (~~~care)) then ~~~0#64
  else (elimSteps allPins6 (care, f_orig)).2
private theorem not_not_bv64 (m : BitVec 64) : ~~~(~~~m) = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem minimizeExdcLut6_agreesOnCare (care f_orig : BitVec 64) :
    AgreesOnCare care (minimizeExdcLut6 care f_orig) f_orig := by
  unfold minimizeExdcLut6
  have hcare : (exdcSpecOf f_orig (~~~care)).care_mask = care := by
    rw [exdcSpecOf_care_mask, not_not_bv64]
  split
  · rename_i h0; have ha := foldConst0_sound f_orig (~~~care) h0; rwa [hcare] at ha
  · split
    · rename_i h1; have ha := foldConst1_sound f_orig (~~~care) h1; rwa [hcare] at ha
    · exact (elimSteps_sound allPins6 (care, f_orig)).1
/-- **End-to-End Minimizer Soundness (Unsigned ZIR Interval & Congruence)**. -/
theorem minimizeExdcLut6_zir_u6_sound (d : ZirDomain) (f_orig : BitVec 64) :
    ∀ x : BitVec 6, d.mem (decodeU6 x) →
      evalLut6 (minimizeExdcLut6 (careMaskOfU6 d) f_orig) x = evalLut6 f_orig x := by
  apply exdc_lut6_sound_zir_u6 d (minimizeExdcLut6 (careMaskOfU6 d) f_orig) f_orig
  rw [exdcSpecOf_care_mask, dcMaskOfU6, dcMaskOfPred, not_not_bv64]
  exact minimizeExdcLut6_agreesOnCare (careMaskOfU6 d) f_orig
/-- **End-to-End Minimizer Soundness (Signed ZIR Interval & Congruence)**. -/
theorem minimizeExdcLut6_zir_s6_sound (d : ZirDomain) (f_orig : BitVec 64) :
    ∀ x : BitVec 6, d.mem (decodeS6 x) →
      evalLut6 (minimizeExdcLut6 (careMaskOfS6 d) f_orig) x = evalLut6 f_orig x := by
  apply exdc_lut6_sound_zir_s6 d (minimizeExdcLut6 (careMaskOfS6 d) f_orig) f_orig
  rw [exdcSpecOf_care_mask, dcMaskOfS6, dcMaskOfPred, not_not_bv64]
  exact minimizeExdcLut6_agreesOnCare (careMaskOfS6 d) f_orig

/-! === 6. Kernel-Verified Witness & Negative-Control Counterexample === -/
/-- Concrete ZIR witness: `x ∈ [0, 5] ∧ x ≡ 0 (mod 2)` (`{0, 2, 4}`) collapses `f_orig`
    to a pin-0-independent LUT6 while preserving exact outputs on all reachable inputs. -/
theorem witness_interval_congruence_min :
    let d : ZirDomain := { interval := { lo := 0, hi := 5 }, congruence := { rem := 0, modulus := 2 } }
    let f_orig : BitVec 64 := 0x0000000000000014#64
    let f_min := minimizeExdcLut6 (careMaskOfU6 d) f_orig
    IndepOfPin f_min ⟨0, by decide⟩ ∧
    (∀ x : BitVec 6, d.mem (decodeU6 x) → evalLut6 f_min x = evalLut6 f_orig x) := by
  refine ⟨?_, minimizeExdcLut6_zir_u6_sound _ _⟩
  intro x; revert x; decide
/-- Negative-control counterexample: violating care-set agreement on a single reachable input
    breaks observational equivalence under ZIR domain `[0, 5]`. -/
theorem negative_control_care_violation :
    let d : ZirDomain := { interval := { lo := 0, hi := 5 }, congruence := ZirCongruence.top }
    let f_orig : BitVec 64 := 0x0000000000000004#64
    let f_bad  : BitVec 64 := 0x0000000000000000#64
    ∃ x : BitVec 6, d.mem (decodeU6 x) ∧ evalLut6 f_bad x ≠ evalLut6 f_orig x := by
  refine ⟨2#6, ?_, by decide⟩
  simp [ZirDomain.mem, ZirInterval.mem, ZirCongruence.top, ZirCongruence.mem, decodeU6]

end ZedK7ExdcLut6Sound
