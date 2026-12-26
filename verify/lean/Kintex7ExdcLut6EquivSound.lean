/-
  Wave 94 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w94_lean_06_k7_exdc_lut6_equiv`)
  Repository: ZedPL/zedc
  Module: verify/lean/Kintex7ExdcLut6EquivSound.lean

  ZIR Refined-Domain (`IntInterval` / `Congruence`) EXDC Don't-Care Kintex-7 LUT6
  Truth-Table Minimization & Observational Equivalence Soundness:

  Formalizes and machine-proves end-to-end soundness of External Don't-Care (EXDC)
  minimization for Xilinx Kintex-7 6-input Lookup Tables (`LUT6`, 64-bit `INIT`)
  driven by ZIR's refined integer abstract domain (`IntInterval` × `Congruence`):

    1. ZIR `IntInterval` Abstract Domain:
         - Closed integer intervals `[lo, hi]`, membership `mem` / decidable `memB`,
           empty intervals, subset refinement, lattice `meet` / `join`, and sound
           transfer functions (`const`, `neg`, `add`, `sub`, `scaleNat`).
    2. ZIR `Congruence` Abstract Domain (Granger Lattice):
         - Modular congruences `x ≡ rem (mod modulus)` with `modulus = 0` encoding
           exact singletons `{rem}` and `modulus = 1` encoding `⊤` (`ℤ`).
         - Soundness of `top`, `const`, `even`/`odd`, `pow2Aligned`, `addSameMod`,
           `neg`, `scaleNat`, `shiftLeft`, and divisor coarsening (`divides_coarsen_sound`).
    3. Reduced Product `RefinedDomain` (`IntInterval` × `Congruence`):
         - Conjunction semantics `mem x d := d.interval.mem x ∧ d.congruence.mem x`.
         - Lattice `meetInterval` soundness, domain refinement monotonicity, and
           unsigned/signed 6-bit & packed 2×3-bit input codecs.
    4. Kintex-7 `LUT6` Semantics & EXDC Care-Mask Extraction:
         - 64-bit `INIT` (`BitVec 64`) evaluation `evalLut6`, LSB-first pin indexing
           `pinVal` (`I0`..`I5`), and pin-flip involution `flipPin`.
         - Sound synthesis of 64-bit `careMask` and `exdcMask = ~~~careMask` from any
           decidable ZIR refined-domain predicate (`careMaskOfPred`,
           `careMaskOfUnsigned`, `careMaskOfSigned`, `careMaskOfPair3`).
         - Congruence-to-Pin-Fixing theorem: `pow2Aligned k r` forces low `k` LUT6
           input pins to constant bits of `r`.
    5. Observational Equivalence & Incompletely-Specified Function (ISF) Algebra:
         - `ObsEquivOn care orig opt`: exact agreement on all in-domain inputs.
         - Bitwise mask equivalence: `ObsEquivOn care orig opt ↔ (opt &&& care) = (orig &&& care)`.
         - XOR-annihilation equivalence: `ObsEquivOn care orig opt ↔ ((opt ^^^ orig) &&& care) = 0#64`.
         - Brayton/Espresso/ABC ISF bracket characterization: `onSet ⊆ opt ⊆ onSet ∪ dcSet`.
         - Equivalence relation laws (refl, symm, trans) and domain-refinement
           monotonicity (`obsEquivOn_mono`, `obsEquivOn_unsigned_refine`).
    6. O(1) Bit-Parallel EXDC LUT6 Minimization & Support Reduction:
         - EXDC constant-0 and constant-1 folding (`canFoldConst0`, `canFoldConst1`).
         - Pin-independence predicate `IndepOfPin` and Kintex-7 fracturable `LUT5` /
           `LUT6_2` (`INIT[63:32] = INIT[31:0]`) eligibility theorem.
         - O(1) bit-parallel cofactor swap (`swapPinMask`) and EXDC cofactor-merge
           pin elimination (`canElimPin`, `elimPin`) with proofs of:
             * `elimPin_obsEquiv`: `ObsEquivOn care orig (elimPin care orig k)`
             * `elimPin_indep`: `IndepOfPin (elimPin care orig k) k`
             * `elimPin_preserves_other_indep`: care-symmetrized elimination preserves
               independence of all previously eliminated pins!
         - Completeness of congruence low-pin elimination and interval high-pin elimination.
         - Full iterative minimizer `minimizeExdcLut6` with master end-to-end soundness
           theorems (`minimizeExdcLut6_sound`, `minimizeExdcLut6_indep_all`,
           `minimizeExdcLut6_unsigned_domain_sound`, `minimizeExdcLut6_signed_domain_sound`,
           `minimizeExdcLut6_pair3_domain_sound`).
    7. Combinational LUT6 Network Lifting:
         - Compositional observational equivalence for a 2-stage Kintex-7 LUT6 network
           where stage-2 inputs are driven by stage-1 LUT6 outputs and ZIR-refined
           primary inputs (`lut6Network2_exdc_min_sound`).
    8. Concrete Kernel-Verified Witnesses & 5 Negative-Control Counterexamples:
         - Executable witnesses for interval narrowing, congruence pin-elimination,
           reduced-product constant folding, and 2×3-bit operand EXDC.
         - Five sharp negative-control refutations proving EXDC soundness boundaries.

  Zero external imports. Zero `sorry`, `admit`, `axiom`, `unsafe`, `partial`,
  `implemented_by`, or `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Kintex7ExdcLut6EquivSound

/-! =========================================================================
    SECTION 1: ZIR `IntInterval` ABSTRACT DOMAIN
    ========================================================================= -/

/-- Closed integer interval `[lo, hi]` used by ZIR range analysis.
    When `hi < lo`, the interval represents the empty set `⊥`. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace IntInterval

/-- Semantic concretization of an `IntInterval`. -/
def mem (x : Int) (iv : IntInterval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Decidable Boolean membership test for `IntInterval`. -/
def memB (x : Int) (iv : IntInterval) : Bool :=
  decide (iv.lo ≤ x ∧ x ≤ iv.hi)

theorem memB_eq_true_iff (x : Int) (iv : IntInterval) :
    iv.memB x = true ↔ iv.mem x := by
  simp [memB, mem]

theorem memB_eq_false_iff (x : Int) (iv : IntInterval) :
    iv.memB x = false ↔ ¬ iv.mem x := by
  simp [memB, mem]

/-- Empty interval predicate (`⊥`). -/
def isEmpty (iv : IntInterval) : Prop :=
  iv.hi < iv.lo

theorem isEmpty_no_mem (iv : IntInterval) (h : iv.isEmpty) (x : Int) :
    ¬ iv.mem x := by
  intro ⟨hlo, hhi⟩
  unfold isEmpty at h
  omega

/-- Exact singleton interval `[c, c]`. -/
def const (c : Int) : IntInterval :=
  { lo := c, hi := c }

theorem mem_const_iff (x c : Int) :
    (const c).mem x ↔ x = c := by
  simp only [mem, const]
  omega

/-- Interval intersection (`meet`, `⊓`). -/
def meet (a b : IntInterval) : IntInterval :=
  { lo := max a.lo b.lo, hi := min a.hi b.hi }

theorem mem_meet_iff (x : Int) (a b : IntInterval) :
    (meet a b).mem x ↔ a.mem x ∧ b.mem x := by
  simp only [mem, meet]
  omega

/-- Interval hull (`join`, `⊔`). -/
def join (a b : IntInterval) : IntInterval :=
  { lo := min a.lo b.lo, hi := max a.hi b.hi }

theorem mem_join_left (x : Int) (a b : IntInterval) (h : a.mem x) :
    (join a b).mem x := by
  simp only [mem, join] at h ⊢
  omega

theorem mem_join_right (x : Int) (a b : IntInterval) (h : b.mem x) :
    (join a b).mem x := by
  simp only [mem, join] at h ⊢
  omega

/-- Syntactic interval inclusion `a ⊑ b`. -/
def subInterval (a b : IntInterval) : Prop :=
  b.lo ≤ a.lo ∧ a.hi ≤ b.hi

theorem subInterval_sound (a b : IntInterval) (h : subInterval a b)
    (x : Int) (hx : a.mem x) : b.mem x := by
  simp only [subInterval, mem] at h hx ⊢
  omega

/-- Sound abstract negation on `IntInterval`. -/
def neg (a : IntInterval) : IntInterval :=
  { lo := -a.hi, hi := -a.lo }

theorem neg_sound (a : IntInterval) (x : Int) (hx : a.mem x) :
    (neg a).mem (-x) := by
  simp only [mem, neg] at hx ⊢
  omega

/-- Sound abstract addition on `IntInterval`. -/
def add (a b : IntInterval) : IntInterval :=
  { lo := a.lo + b.lo, hi := a.hi + b.hi }

theorem add_sound (a b : IntInterval) (x y : Int) (hx : a.mem x) (hy : b.mem y) :
    (add a b).mem (x + y) := by
  simp only [mem, add] at hx hy ⊢
  omega

/-- Sound abstract subtraction on `IntInterval`. -/
def sub (a b : IntInterval) : IntInterval :=
  { lo := a.lo - b.hi, hi := a.hi - b.lo }

theorem sub_sound (a b : IntInterval) (x y : Int) (hx : a.mem x) (hy : b.mem y) :
    (sub a b).mem (x - y) := by
  simp only [mem, sub] at hx hy ⊢
  omega

/-- Sound abstract scaling by a non-negative constant `k ≥ 0`. -/
def scaleNat (k : Nat) (a : IntInterval) : IntInterval :=
  { lo := (k : Int) * a.lo, hi := (k : Int) * a.hi }

theorem scaleNat_sound (k : Nat) (a : IntInterval) (x : Int) (hx : a.mem x) :
    (scaleNat k a).mem ((k : Int) * x) := by
  simp only [mem, scaleNat] at hx ⊢
  have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  exact ⟨Int.mul_le_mul_of_nonneg_left hx.1 hk, Int.mul_le_mul_of_nonneg_left hx.2 hk⟩

/-- Unsigned `w`-bit integer range `[0, 2^w - 1]`. -/
def unsignedBits (w : Nat) : IntInterval :=
  { lo := 0, hi := ((2 ^ w : Nat) : Int) - 1 }

/-- Signed `w`-bit two's-complement range `[-2^(w-1), 2^(w-1) - 1]` for `w ≥ 1`. -/
def signedBits (w : Nat) : IntInterval :=
  if w = 0 then const 0
  else { lo := -((2 ^ (w - 1) : Nat) : Int), hi := ((2 ^ (w - 1) : Nat) : Int) - 1 }

end IntInterval

/-! =========================================================================
    SECTION 2: ZIR `Congruence` ABSTRACT DOMAIN (GRANGER LATTICE)
    ========================================================================= -/

/-- ZIR modular congruence domain `x ≡ rem (mod modulus)`.
    Following Granger's congruence lattice:
      * `modulus = 0` denotes the exact singleton `{rem}` (`x = rem`).
      * `modulus = 1` denotes `⊤` (all integers `ℤ`).
      * `modulus = m > 0` denotes `{x ∈ ℤ | x % m = rem % m}`. -/
structure Congruence where
  modulus : Nat
  rem     : Int
  deriving DecidableEq, Repr

namespace Congruence

/-- Semantic concretization of a `Congruence`. -/
def mem (x : Int) (c : Congruence) : Prop :=
  if c.modulus = 0 then x = c.rem
  else x % (c.modulus : Int) = c.rem % (c.modulus : Int)

/-- Decidable Boolean membership test for `Congruence`. -/
def memB (x : Int) (c : Congruence) : Bool :=
  if c.modulus == 0 then x == c.rem
  else x % (c.modulus : Int) == c.rem % (c.modulus : Int)

theorem memB_eq_true_iff (x : Int) (c : Congruence) :
    c.memB x = true ↔ c.mem x := by
  unfold memB mem
  by_cases hm : c.modulus = 0
  · simp [hm]
  · simp [hm]

theorem memB_eq_false_iff (x : Int) (c : Congruence) :
    c.memB x = false ↔ ¬ c.mem x := by
  rw [← Bool.not_eq_true, memB_eq_true_iff]

/-- Helper: `a % m = b % m ↔ m ∣ (a - b)` for integer Euclidean remainder. -/
theorem emod_eq_iff_dvd_sub (a b m : Int) :
    a % m = b % m ↔ m ∣ (a - b) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

/-- Top element `⊤`: all integers. -/
def top : Congruence :=
  { modulus := 1, rem := 0 }

theorem mem_top (x : Int) : top.mem x := by
  simp [mem, top]

/-- Exact singleton constant `{k}`. -/
def const (k : Int) : Congruence :=
  { modulus := 0, rem := k }

theorem mem_const_iff (x k : Int) : (const k).mem x ↔ x = k := by
  simp [mem, const]

/-- Even integers `x ≡ 0 (mod 2)`. -/
def even : Congruence :=
  { modulus := 2, rem := 0 }

/-- Odd integers `x ≡ 1 (mod 2)`. -/
def odd : Congruence :=
  { modulus := 2, rem := 1 }

/-- Power-of-two aligned congruence `x ≡ r (mod 2^k)` fixing the low `k` bits. -/
def pow2Aligned (k : Nat) (r : Int) : Congruence :=
  { modulus := 2 ^ k, rem := r }

/-- Sound abstract addition for two congruences sharing the same modulus `m`. -/
def addSameMod (m : Nat) (r1 r2 : Int) : Congruence :=
  { modulus := m, rem := r1 + r2 }

theorem addSameMod_sound (m : Nat) (r1 r2 x y : Int)
    (hx : (Congruence.mk m r1).mem x)
    (hy : (Congruence.mk m r2).mem y) :
    (addSameMod m r1 r2).mem (x + y) := by
  simp only [mem, addSameMod] at hx hy ⊢
  by_cases hm : m = 0
  · simp [hm] at hx hy ⊢
    omega
  · simp [hm] at hx hy ⊢
    rw [Int.add_emod, hx, hy, ← Int.add_emod]

/-- Sound abstract negation on `Congruence`. -/
def neg (c : Congruence) : Congruence :=
  { modulus := c.modulus, rem := -c.rem }

theorem neg_sound (c : Congruence) (x : Int) (hx : c.mem x) :
    (neg c).mem (-x) := by
  simp only [mem, neg] at hx ⊢
  by_cases hm : c.modulus = 0
  · simp [hm] at hx ⊢
    omega
  · simp [hm] at hx ⊢
    rw [emod_eq_iff_dvd_sub] at hx ⊢
    rcases hx with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have hmul : (c.modulus : Int) * (-q) = -((c.modulus : Int) * q) := Int.mul_neg _ _
    omega

/-- Sound abstract scaling by a natural constant `k`. -/
def scaleNat (k : Nat) (c : Congruence) : Congruence :=
  { modulus := k * c.modulus, rem := (k : Int) * c.rem }

theorem scaleNat_sound (k : Nat) (c : Congruence) (x : Int) (hx : c.mem x) :
    (scaleNat k c).mem ((k : Int) * x) := by
  simp only [mem, scaleNat] at hx ⊢
  by_cases hkm : k * c.modulus = 0
  · simp [hkm]
    rcases Nat.mul_eq_zero.mp hkm with hk | hm
    · subst hk; simp
    · simp [hm] at hx; rw [hx]
  · have hm : c.modulus ≠ 0 := by
      intro h; apply hkm; simp [h]
    simp [hkm]
    simp [hm] at hx
    rw [emod_eq_iff_dvd_sub] at hx ⊢
    rcases hx with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc
      (k : Int) * x - (k : Int) * c.rem
          = (k : Int) * (x - c.rem) := (Int.mul_sub _ _ _).symm
      _ = (k : Int) * ((c.modulus : Int) * q) := by rw [hq]
      _ = ((k : Int) * (c.modulus : Int)) * q := (Int.mul_assoc _ _ _).symm
      _ = (((k * c.modulus : Nat) : Int)) * q := by rw [Int.natCast_mul]

/-- Sound left-shift by `s` bits: `x ↦ x * 2^s`. -/
def shiftLeft (s : Nat) (c : Congruence) : Congruence :=
  scaleNat (2 ^ s) c

theorem shiftLeft_sound (s : Nat) (c : Congruence) (x : Int) (hx : c.mem x) :
    (shiftLeft s c).mem (((2 ^ s : Nat) : Int) * x) :=
  scaleNat_sound (2 ^ s) c x hx

/-- Divisor coarsening: if `d > 0` divides `c.modulus`, then `c.mem x` implies
    `x ≡ c.rem (mod d)`. -/
theorem divides_coarsen_sound (c : Congruence) (d : Nat) (hd : d > 0)
    (hdiv : d ∣ c.modulus) (x : Int) (hx : c.mem x) :
    (Congruence.mk d c.rem).mem x := by
  simp only [mem] at hx ⊢
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  simp [hd0]
  by_cases hm : c.modulus = 0
  · simp [hm] at hx
    rw [hx]
  · simp [hm] at hx
    rw [emod_eq_iff_dvd_sub] at hx ⊢
    rcases hdiv with ⟨q1, hq1⟩
    rcases hx with ⟨q2, hq2⟩
    refine ⟨(q1 : Int) * q2, ?_⟩
    have hq1_int : (c.modulus : Int) = (d : Int) * (q1 : Int) := by
      rw [hq1, Int.natCast_mul]
    rw [hq2, hq1_int, Int.mul_assoc]

end Congruence

/-! =========================================================================
    SECTION 3: REDUCED PRODUCT `RefinedDomain` (`IntInterval` × `Congruence`)
    ========================================================================= -/

/-- ZIR refined integer domain combining closed interval bounds (`IntInterval`)
    and modular congruence (`Congruence`). -/
structure RefinedDomain where
  interval   : IntInterval
  congruence : Congruence
  deriving DecidableEq, Repr

namespace RefinedDomain

/-- Semantic concretization of a `RefinedDomain`. -/
def mem (x : Int) (d : RefinedDomain) : Prop :=
  d.interval.mem x ∧ d.congruence.mem x

/-- Decidable Boolean membership test for `RefinedDomain`. -/
def memB (x : Int) (d : RefinedDomain) : Bool :=
  d.interval.memB x && d.congruence.memB x

theorem memB_eq_true_iff (x : Int) (d : RefinedDomain) :
    d.memB x = true ↔ d.mem x := by
  simp [memB, mem, IntInterval.memB_eq_true_iff, Congruence.memB_eq_true_iff]

theorem memB_eq_false_iff (x : Int) (d : RefinedDomain) :
    d.memB x = false ↔ ¬ d.mem x := by
  rw [← Bool.not_eq_true, memB_eq_true_iff]

/-- Semantic domain refinement: every value in `a` is also in `b`. -/
def Refines (a b : RefinedDomain) : Prop :=
  ∀ x : Int, a.mem x → b.mem x

/-- Top 6-bit unsigned domain `[0, 63]` with `Congruence.top`. -/
def topUnsigned6 : RefinedDomain :=
  { interval := IntInterval.unsignedBits 6, congruence := Congruence.top }

/-- Top 6-bit signed domain `[-32, 31]` with `Congruence.top`. -/
def topSigned6 : RefinedDomain :=
  { interval := IntInterval.signedBits 6, congruence := Congruence.top }

/-- Tighten a `RefinedDomain` with an additional `IntInterval` constraint. -/
def meetInterval (d : RefinedDomain) (iv : IntInterval) : RefinedDomain :=
  { interval := d.interval.meet iv, congruence := d.congruence }

theorem mem_meetInterval_iff (x : Int) (d : RefinedDomain) (iv : IntInterval) :
    (d.meetInterval iv).mem x ↔ d.mem x ∧ iv.mem x := by
  simp only [mem, meetInterval, IntInterval.mem_meet_iff]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
  · intro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem meetInterval_refines (d : RefinedDomain) (iv : IntInterval) :
    Refines (d.meetInterval iv) d := by
  intro x hx
  exact ((mem_meetInterval_iff x d iv).mp hx).1

/-- Soundness of adding two refined domains with a shared congruence modulus. -/
def addSameMod (a b : RefinedDomain) : RefinedDomain :=
  { interval := a.interval.add b.interval
    congruence := Congruence.addSameMod a.congruence.modulus a.congruence.rem b.congruence.rem }

theorem addSameMod_sound (a b : RefinedDomain)
    (hmod : a.congruence.modulus = b.congruence.modulus)
    (x y : Int) (hx : a.mem x) (hy : b.mem y) :
    (addSameMod a b).mem (x + y) := by
  constructor
  · exact IntInterval.add_sound a.interval b.interval x y hx.1 hy.1
  · have hy' : (Congruence.mk a.congruence.modulus b.congruence.rem).mem y := by
      rw [hmod]; exact hy.2
    exact Congruence.addSameMod_sound a.congruence.modulus a.congruence.rem b.congruence.rem x y hx.2 hy'

end RefinedDomain

/-! =========================================================================
    SECTION 4: KINTEX-7 LUT6 SEMANTICS, PIN INDEXING, & EXDC CARE MASKS
    ========================================================================= -/

/-- Construct a `BitVec n` from a bit-index function `Fin n → Bool` (LSB-first). -/
def bitVecOfFn : (n : Nat) → (Fin n → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f =>
    BitVec.concat (bitVecOfFn n (fun i => f ⟨i.val + 1, by omega⟩)) (f ⟨0, by omega⟩)

/-- Exact bit-readout law for `bitVecOfFn`. -/
theorem getLsbD_bitVecOfFn (n : Nat) (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bitVecOfFn n f).getLsbD i = f ⟨i, hi⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [bitVecOfFn]
    cases i with
    | zero =>
      simp
    | succ j =>
      simp only [BitVec.getLsbD_concat, Nat.add_one_ne_zero, ↓reduceIte]
      exact ih (fun idx => f ⟨idx.val + 1, by omega⟩) j (by omega)

/-- Value of LUT6 input pin `k : Fin 6` (`I0`..`I5`) for 6-bit address `idx : Fin 64`.
    Uses Xilinx UG474 LSB-first pin indexing: `I0` has weight 1, ..., `I5` has weight 32. -/
def pinVal (idx : Fin 64) (k : Fin 6) : Bool :=
  ((idx.val >>> k.val) &&& 1) == 1

/-- Bitmask `2^k` in `Nat` for pin `k : Fin 6`. -/
def pinBit (k : Fin 6) : Nat :=
  1 <<< k.val

theorem pinBit_lt_64 (k : Fin 6) : pinBit k < 64 := by
  have hall : ∀ x : Fin 6, pinBit x < 64 := by decide
  exact hall k

/-- Flip pin `k : Fin 6` in 6-bit LUT6 address `idx : Fin 64`. -/
def flipPin (idx : Fin 64) (k : Fin 6) : Fin 64 :=
  ⟨idx.val ^^^ pinBit k, by
    have h1 : idx.val < 2 ^ 6 := idx.isLt
    have h2 : pinBit k < 2 ^ 6 := pinBit_lt_64 k
    exact Nat.xor_lt_two_pow h1 h2⟩

/-- `flipPin` is an involution: flipping pin `k` twice returns `idx`. -/
theorem flipPin_involutive (idx : Fin 64) (k : Fin 6) :
    flipPin (flipPin idx k) k = idx := by
  ext
  simp [flipPin, Nat.xor_assoc, Nat.xor_self]

/-- `flipPin` commutes across distinct or identical pins. -/
theorem flipPin_comm (idx : Fin 64) (k1 k2 : Fin 6) :
    flipPin (flipPin idx k1) k2 = flipPin (flipPin idx k2) k1 := by
  ext
  simp only [flipPin, Nat.xor_assoc]
  rw [Nat.xor_comm (pinBit k1) (pinBit k2)]

/-- `flipPin` strictly negates pin `k`. -/
theorem pinVal_flipPin_self (idx : Fin 64) (k : Fin 6) :
    pinVal (flipPin idx k) k = !(pinVal idx k) := by
  have hall : ∀ (a : Fin 64) (b : Fin 6), pinVal (flipPin a b) b = !(pinVal a b) := by decide
  exact hall idx k

/-- `flipPin` leaves every other pin `j ≠ k` unchanged. -/
theorem pinVal_flipPin_other (idx : Fin 64) (k j : Fin 6) (h : j ≠ k) :
    pinVal (flipPin idx k) j = pinVal idx j := by
  have hall : ∀ (a : Fin 64) (b c : Fin 6), c ≠ b → pinVal (flipPin a b) c = pinVal a c := by
    decide
  exact hall idx k j h

/-- Unsigned 6-bit integer decoding `Fin 64 → Int` (`0..63`). -/
def toUnsigned6 (idx : Fin 64) : Int :=
  (idx.val : Int)

/-- Signed 6-bit two's-complement decoding `Fin 64 → Int` (`-32..31`). -/
def toSigned6 (idx : Fin 64) : Int :=
  if idx.val < 32 then (idx.val : Int) else (idx.val : Int) - 64

theorem toUnsigned6_in_top (idx : Fin 64) :
    RefinedDomain.topUnsigned6.mem (toUnsigned6 idx) := by
  constructor
  · simp only [IntInterval.mem, RefinedDomain.topUnsigned6, IntInterval.unsignedBits, toUnsigned6]
    have h := idx.isLt
    omega
  · exact Congruence.mem_top _

theorem toSigned6_in_top (idx : Fin 64) :
    RefinedDomain.topSigned6.mem (toSigned6 idx) := by
  constructor
  · simp only [IntInterval.mem, RefinedDomain.topSigned6, IntInterval.signedBits, toSigned6]
    have h := idx.isLt
    change -32 ≤ (if idx.val < 32 then (idx.val : Int) else (idx.val : Int) - 64) ∧
           (if idx.val < 32 then (idx.val : Int) else (idx.val : Int) - 64) ≤ 31
    split <;> omega
  · exact Congruence.mem_top _

/-- Pack two 3-bit unsigned operands `(a, b) : Fin 8 × Fin 8` into a 6-bit LUT6 address
    (`I0..I2 = a`, `I3..I5 = b`). -/
def packPair3 (a b : Fin 8) : Fin 64 :=
  ⟨a.val + 8 * b.val, by omega⟩

/-- Extract low 3-bit operand `a` from a packed 6-bit LUT6 address. -/
def unpackPair3Lo (idx : Fin 64) : Fin 8 :=
  ⟨idx.val % 8, Nat.mod_lt _ (by omega)⟩

/-- Extract high 3-bit operand `b` from a packed 6-bit LUT6 address. -/
def unpackPair3Hi (idx : Fin 64) : Fin 8 :=
  ⟨idx.val / 8, by omega⟩

theorem unpack_packPair3 (a b : Fin 8) :
    unpackPair3Lo (packPair3 a b) = a ∧ unpackPair3Hi (packPair3 a b) = b := by
  constructor
  · ext; simp only [packPair3, unpackPair3Lo]; omega
  · ext; simp only [packPair3, unpackPair3Hi]; omega

theorem pack_unpackPair3 (idx : Fin 64) :
    packPair3 (unpackPair3Lo idx) (unpackPair3Hi idx) = idx := by
  ext
  simp only [packPair3, unpackPair3Lo, unpackPair3Hi]
  omega

/-- Kintex-7 `LUT6` evaluation: returns bit `idx` of 64-bit `INIT` (`BitVec 64`). -/
def evalLut6 (init : BitVec 64) (idx : Fin 64) : Bool :=
  init.getLsbD idx.val

/-- Truth-table extensionality for `BitVec 64` via `evalLut6`. -/
theorem lut6_ext (a b : BitVec 64)
    (h : ∀ idx : Fin 64, evalLut6 a idx = evalLut6 b idx) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

/-- Synthesize a 64-bit `BitVec 64` from any Boolean function `f : Fin 64 → Bool`. -/
def synthLut6 (f : Fin 64 → Bool) : BitVec 64 :=
  bitVecOfFn 64 f

theorem evalLut6_synthLut6 (f : Fin 64 → Bool) (idx : Fin 64) :
    evalLut6 (synthLut6 f) idx = f idx :=
  getLsbD_bitVecOfFn 64 f idx.val idx.isLt

theorem synthLut6_evalLut6 (init : BitVec 64) :
    synthLut6 (evalLut6 init) = init := by
  apply lut6_ext
  intro idx
  exact evalLut6_synthLut6 (evalLut6 init) idx

/-- Synthesize a 64-bit care mask from any decidable domain predicate `P : Fin 64 → Bool`. -/
def careMaskOfPred (P : Fin 64 → Bool) : BitVec 64 :=
  synthLut6 P

/-- Complementary EXDC (External Don't-Care) mask: bit `i` is `true` iff input `i`
    is unreachable (outside the ZIR refined domain). -/
def exdcMaskOfCare (care : BitVec 64) : BitVec 64 :=
  ~~~care

theorem careMaskOfPred_getLsbD (P : Fin 64 → Bool) (idx : Fin 64) :
    (careMaskOfPred P).getLsbD idx.val = P idx :=
  evalLut6_synthLut6 P idx

theorem exdcMaskOfCare_getLsbD (care : BitVec 64) (idx : Fin 64) :
    (exdcMaskOfCare care).getLsbD idx.val = !(care.getLsbD idx.val) := by
  simp [exdcMaskOfCare, idx.isLt]

/-- Care mask for a single 6-bit unsigned input constrained by ZIR `RefinedDomain`. -/
def careMaskOfUnsigned (d : RefinedDomain) : BitVec 64 :=
  careMaskOfPred (fun idx => d.memB (toUnsigned6 idx))

theorem careMaskOfUnsigned_iff (d : RefinedDomain) (idx : Fin 64) :
    (careMaskOfUnsigned d).getLsbD idx.val = true ↔ d.mem (toUnsigned6 idx) := by
  rw [careMaskOfUnsigned, careMaskOfPred_getLsbD, RefinedDomain.memB_eq_true_iff]

/-- Care mask for a single 6-bit signed two's-complement input constrained by `RefinedDomain`. -/
def careMaskOfSigned (d : RefinedDomain) : BitVec 64 :=
  careMaskOfPred (fun idx => d.memB (toSigned6 idx))

theorem careMaskOfSigned_iff (d : RefinedDomain) (idx : Fin 64) :
    (careMaskOfSigned d).getLsbD idx.val = true ↔ d.mem (toSigned6 idx) := by
  rw [careMaskOfSigned, careMaskOfPred_getLsbD, RefinedDomain.memB_eq_true_iff]

/-- Care mask for two 3-bit unsigned operands `(a, b)` packed into a 6-input LUT6,
    each constrained by its own ZIR `RefinedDomain`. -/
def careMaskOfPair3 (da db : RefinedDomain) : BitVec 64 :=
  careMaskOfPred (fun idx =>
    da.memB (unpackPair3Lo idx).val && db.memB (unpackPair3Hi idx).val)

theorem careMaskOfPair3_iff (da db : RefinedDomain) (idx : Fin 64) :
    (careMaskOfPair3 da db).getLsbD idx.val = true ↔
      da.mem (unpackPair3Lo idx).val ∧ db.mem (unpackPair3Hi idx).val := by
  rw [careMaskOfPair3, careMaskOfPred_getLsbD, Bool.and_eq_true,
      RefinedDomain.memB_eq_true_iff, RefinedDomain.memB_eq_true_iff]

/-- Helper: `((n >>> j) &&& 1 == 1) = Nat.testBit n j`. -/
theorem shr_and_one_eq_testBit (n j : Nat) :
    (((n >>> j) &&& 1) == 1) = Nat.testBit n j := by
  simp only [Nat.testBit, Nat.and_one_is_mod]
  have hlt : (n >>> j) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n >>> j) % 2 with
  | zero => simp [h]
  | succ m =>
    cases m with
    | zero => simp [h]
    | succ m' => omega

/-- **Congruence-to-Pin-Fixing Theorem**:
    If an unsigned 6-bit input `idx : Fin 64` satisfies `Congruence.pow2Aligned k r`
    (with `r : Nat`), then every low input pin `j < k` is uniquely fixed to bit `j` of `r`.
    Consequently, flipping pin `j` produces an out-of-domain (EXDC) input! -/
theorem congruence_pow2_fixes_low_pins (k : Nat) (r : Nat) (idx : Fin 64) (j : Fin 6)
    (hjk : j.val < k)
    (hmem : (Congruence.pow2Aligned k (r : Int)).mem (toUnsigned6 idx)) :
    pinVal idx j = (((r >>> j.val) &&& 1) == 1) := by
  unfold Congruence.mem Congruence.pow2Aligned toUnsigned6 at hmem
  have hpow_ne : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  simp only [hpow_ne, ↓reduceIte] at hmem
  have hnat : idx.val % 2 ^ k = r % 2 ^ k := by
    exact_mod_cast hmem
  have hbit_eq : Nat.testBit idx.val j.val = Nat.testBit r j.val := by
    have h1 := Nat.testBit_mod_two_pow idx.val k j.val
    have h2 := Nat.testBit_mod_two_pow r k j.val
    simp only [hjk, decide_true, Bool.true_and] at h1 h2
    rw [← h1, ← h2, hnat]
  unfold pinVal
  rw [shr_and_one_eq_testBit, shr_and_one_eq_testBit, hbit_eq]

/-- Corollary: Under `Congruence.pow2Aligned k r`, for any `j < k`, if `idx` is in-domain
    then `flipPin idx j` is strictly out-of-domain (an EXDC don't-care!). -/
theorem congruence_pow2_flip_is_exdc (k : Nat) (r : Nat) (idx : Fin 64) (j : Fin 6)
    (hjk : j.val < k)
    (hmem : (Congruence.pow2Aligned k (r : Int)).mem (toUnsigned6 idx)) :
    ¬ (Congruence.pow2Aligned k (r : Int)).mem (toUnsigned6 (flipPin idx j)) := by
  intro hflip
  have h1 := congruence_pow2_fixes_low_pins k r idx j hjk hmem
  have h2 := congruence_pow2_fixes_low_pins k r (flipPin idx j) j hjk hflip
  rw [pinVal_flipPin_self] at h2
  rw [h1] at h2
  cases ((r >>> j.val) &&& 1 == 1) <;> simp at h2

/-! =========================================================================
    SECTION 5: OBSERVATIONAL EQUIVALENCE & ISF BRACKET ALGEBRA
    ========================================================================= -/

/-- Observational equivalence of two Kintex-7 LUT6 truth tables `orig` and `opt`
    on every input inside `care` (the ZIR refined domain). -/
def ObsEquivOn (care orig opt : BitVec 64) : Prop :=
  ∀ idx : Fin 64, care.getLsbD idx.val = true → evalLut6 opt idx = evalLut6 orig idx

theorem obsEquivOn_refl (care orig : BitVec 64) :
    ObsEquivOn care orig orig := by
  intro _ _; rfl

theorem obsEquivOn_symm {care a b : BitVec 64} (h : ObsEquivOn care a b) :
    ObsEquivOn care b a := by
  intro idx hc
  exact (h idx hc).symm

theorem obsEquivOn_trans {care a b c : BitVec 64}
    (hab : ObsEquivOn care a b) (hbc : ObsEquivOn care b c) :
    ObsEquivOn care a c := by
  intro idx hc
  rw [hbc idx hc, hab idx hc]

/-- **Care-Mask Subset / Monotonicity Theorem**:
    If `care₂` is a subset of `care₁` (i.e. a tighter ZIR domain refinement),
    then observational equivalence on `care₁` implies observational equivalence on `care₂`. -/
theorem obsEquivOn_mono {care1 care2 orig opt : BitVec 64}
    (hsub : ∀ idx : Fin 64, care2.getLsbD idx.val = true → care1.getLsbD idx.val = true)
    (heq : ObsEquivOn care1 orig opt) :
    ObsEquivOn care2 orig opt := by
  intro idx hc2
  exact heq idx (hsub idx hc2)

/-- **Domain Refinement Monotonicity**:
    If ZIR domain `d2` refines `d1`, any LUT6 optimization sound for `d1` is sound for `d2`. -/
theorem obsEquivOn_unsigned_refine {d1 d2 : RefinedDomain} {orig opt : BitVec 64}
    (href : RefinedDomain.Refines d2 d1)
    (heq : ObsEquivOn (careMaskOfUnsigned d1) orig opt) :
    ObsEquivOn (careMaskOfUnsigned d2) orig opt := by
  apply obsEquivOn_mono _ heq
  intro idx h2
  rw [careMaskOfUnsigned_iff] at h2 ⊢
  exact href (toUnsigned6 idx) h2

/-- **Bitwise Mask Characterization**:
    `ObsEquivOn care orig opt` holds iff `opt` and `orig` agree after masking with `care`. -/
theorem obsEquivOn_iff_and_eq (care orig opt : BitVec 64) :
    ObsEquivOn care orig opt ↔ (opt &&& care) = (orig &&& care) := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    cases hc : care.getLsbD i
    · simp
    · simp only [Bool.and_true]
      exact h ⟨i, hi⟩ hc
  · intro h idx hc
    have hi := congrArg (fun v => v.getLsbD idx.val) h
    simp only [BitVec.getLsbD_and, hc, Bool.and_true] at hi
    exact hi

/-- **XOR-Annihilation Characterization**:
    `ObsEquivOn care orig opt` holds iff every differing bit `(opt ^^^ orig)` lies
    strictly inside the EXDC don't-care set (disjoint from `care`). -/
theorem obsEquivOn_iff_xor_and_zero (care orig opt : BitVec 64) :
    ObsEquivOn care orig opt ↔ ((opt ^^^ orig) &&& care) = 0#64 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases hc : care.getLsbD i
    · simp
    · have heq := h ⟨i, hi⟩ hc
      unfold evalLut6 at heq
      simp [heq]
  · intro h idx hc
    have hi := congrArg (fun v => v.getLsbD idx.val) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hc, Bool.and_true] at hi
    unfold evalLut6
    cases h1 : opt.getLsbD idx.val <;> cases h2 : orig.getLsbD idx.val <;> simp_all

/-- **Brayton/Espresso/ABC Incompletely-Specified Function (ISF) Bracket Theorem**:
    Let `onSet = orig &&& care` (the ON-set) and `onOrDc = orig ||| ~~~care` (ON-set ∪ DC-set).
    Then `opt` is observationally equivalent to `orig` on `care` iff
    `onSet ⊆ opt ⊆ onSet ∪ dcSet` bitwise. -/
theorem obsEquivOn_iff_isf_bracket (care orig opt : BitVec 64) :
    ObsEquivOn care orig opt ↔
      (((orig &&& care) &&& opt) = (orig &&& care) ∧
       (opt &&& (~~~(orig ||| exdcMaskOfCare care))) = 0#64) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      cases hc : care.getLsbD i
      · simp
      · have heq := h ⟨i, hi⟩ hc
        unfold evalLut6 at heq
        cases ho : orig.getLsbD i <;> simp [heq, ho]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [exdcMaskOfCare, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
                 BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases hc : care.getLsbD i
      · simp
      · have heq := h ⟨i, hi⟩ hc
        unfold evalLut6 at heq
        cases ho : orig.getLsbD i <;> simp [heq, ho]
  · intro ⟨hlo, hhi⟩ idx hc
    have h1 := congrArg (fun v => v.getLsbD idx.val) hlo
    have h2 := congrArg (fun v => v.getLsbD idx.val) hhi
    simp only [exdcMaskOfCare, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
               BitVec.getLsbD_zero, idx.isLt, decide_true, Bool.true_and, hc, Bool.and_true] at h1 h2
    unfold evalLut6
    cases ho : orig.getLsbD idx.val <;> cases hp : opt.getLsbD idx.val <;> simp_all

/-! =========================================================================
    SECTION 6: O(1) BIT-PARALLEL EXDC CONSTANT FOLDING & SUPPORT REDUCTION
    ========================================================================= -/

/-- Exact all-zeros 64-bit LUT6 INIT (constant `0`, requires 0 LUTs). -/
def lutConst0 : BitVec 64 := 0#64

/-- Exact all-ones 64-bit LUT6 INIT (constant `1`, requires 0 LUTs). -/
def lutConst1 : BitVec 64 := ~~~0#64

/-- Predicate: `orig` is constant `0` on all in-domain inputs (`care`). -/
def canFoldConst0 (care orig : BitVec 64) : Bool :=
  (orig &&& care) == 0#64

/-- Predicate: `orig` is constant `1` on all in-domain inputs (`care`). -/
def canFoldConst1 (care orig : BitVec 64) : Bool :=
  ((~~~orig) &&& care) == 0#64

theorem canFoldConst0_sound (care orig : BitVec 64)
    (h : canFoldConst0 care orig = true) :
    ObsEquivOn care orig lutConst0 := by
  rw [obsEquivOn_iff_and_eq]
  unfold canFoldConst0 at h
  simp only [beq_iff_eq] at h
  simp [lutConst0, h]

theorem canFoldConst1_sound (care orig : BitVec 64)
    (h : canFoldConst1 care orig = true) :
    ObsEquivOn care orig lutConst1 := by
  unfold canFoldConst1 at h
  simp only [beq_iff_eq] at h
  intro idx hc
  have hi := congrArg (fun v => v.getLsbD idx.val) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             idx.isLt, decide_true, Bool.true_and, hc, Bool.and_true] at hi
  unfold evalLut6 lutConst1
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_zero, idx.isLt, decide_true, Bool.true_and]
  cases ho : orig.getLsbD idx.val <;> simp_all

/-- Truth table `tt` is semantically independent of input pin `k : Fin 6`.
    When `IndepOfPin tt k` holds, pin `k` can be disconnected from the LUT6! -/
def IndepOfPin (tt : BitVec 64) (k : Fin 6) : Prop :=
  ∀ idx : Fin 64, evalLut6 tt (flipPin idx k) = evalLut6 tt idx

theorem lutConst0_indep_all (k : Fin 6) : IndepOfPin lutConst0 k := by
  intro idx
  simp [evalLut6, lutConst0]

theorem lutConst1_indep_all (k : Fin 6) : IndepOfPin lutConst1 k := by
  intro idx
  unfold evalLut6 lutConst1
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_zero, idx.isLt, (flipPin idx k).isLt,
             decide_true, Bool.true_and]

/-- Helper: flipping pin `I5` on `lo < 32` yields `lo + 32`. -/
theorem flipPin_I5_lo (lo : Fin 32) :
    (flipPin ⟨lo.val, by omega⟩ ⟨5, by decide⟩).val = lo.val + 32 := by
  have hall : ∀ x : Fin 32, (flipPin ⟨x.val, by omega⟩ ⟨5, by decide⟩).val = x.val + 32 := by
    decide
  exact hall lo

/-- Helper: flipping pin `I5` on `idx ≥ 32` yields `idx - 32`. -/
theorem flipPin_I5_hi (idx : Fin 64) (hge : idx.val ≥ 32) :
    (flipPin idx ⟨5, by decide⟩).val = idx.val - 32 := by
  have hall : ∀ x : Fin 64, x.val ≥ 32 → (flipPin x ⟨5, by decide⟩).val = x.val - 32 := by
    decide
  exact hall idx hge

/-- **Kintex-7 Fracturable `LUT5` / `LUT6_2` Eligibility Theorem**:
    In Xilinx Kintex-7 SLICEL architecture (UG474), a 6-input `LUT6` truth table is
    packable as a 5-input `LUT5` (or one half of a dual-output `LUT6_2` O5/O6 BEL)
    iff its upper 32-bit half `INIT[63:32]` equals its lower 32-bit half `INIT[31:0]`,
    which holds iff `IndepOfPin tt ⟨5, _⟩`. -/
theorem lut5_fracturable_iff_indep_I5 (tt : BitVec 64) :
    IndepOfPin tt ⟨5, by decide⟩ ↔
      ∀ lo : Fin 32, tt.getLsbD (lo.val + 32) = tt.getLsbD lo.val := by
  constructor
  · intro h lo
    have := h ⟨lo.val, by omega⟩
    unfold evalLut6 at this
    rw [flipPin_I5_lo lo] at this
    exact this
  · intro h idx
    unfold evalLut6
    by_cases hlt : idx.val < 32
    · have hfx := flipPin_I5_lo ⟨idx.val, hlt⟩
      change tt.getLsbD (flipPin ⟨idx.val, idx.isLt⟩ ⟨5, by decide⟩).val = tt.getLsbD idx.val
      rw [hfx]
      exact h ⟨idx.val, hlt⟩
    · have hge : idx.val ≥ 32 := by omega
      have hsub : idx.val - 32 < 32 := by omega
      rw [flipPin_I5_hi idx hge]
      have h32 := h ⟨idx.val - 32, hsub⟩
      have heq : idx.val - 32 + 32 = idx.val := by omega
      rw [heq] at h32
      exact h32.symm

/-- Constant 64-bit cofactor-0 mask for pin `k` (bits where pin `k` is `0`). -/
def pinMask0 (k : Fin 6) : BitVec 64 :=
  match k.val with
  | 0 => 0x5555555555555555#64
  | 1 => 0x3333333333333333#64
  | 2 => 0x0F0F0F0F0F0F0F0F#64
  | 3 => 0x00FF00FF00FF00FF#64
  | 4 => 0x0000FFFF0000FFFF#64
  | _ => 0x00000000FFFFFFFF#64

/-- Constant 64-bit cofactor-1 mask for pin `k` (bits where pin `k` is `1`). -/
def pinMask1 (k : Fin 6) : BitVec 64 :=
  ~~~(pinMask0 k)

theorem pinMask0_getLsbD (k : Fin 6) (idx : Fin 64) :
    (pinMask0 k).getLsbD idx.val = !(pinVal idx k) := by
  have hall : ∀ (a : Fin 6) (b : Fin 64), (pinMask0 a).getLsbD b.val = !(pinVal b a) := by
    decide
  exact hall k idx

theorem pinMask1_getLsbD (k : Fin 6) (idx : Fin 64) :
    (pinMask1 k).getLsbD idx.val = pinVal idx k := by
  have hall : ∀ (a : Fin 6) (b : Fin 64), (pinMask1 a).getLsbD b.val = pinVal b a := by
    decide
  exact hall k idx

/-- **O(1) Bit-Parallel Cofactor Swap (`swapPinMask`)**:
    Swaps the `k=0` and `k=1` cofactors of a 64-bit truth table or care mask in O(1)
    bitwise operations: `((v &&& M0) <<< 2^k) ||| ((v &&& M1) >>> 2^k)`. -/
def swapPinMask (v : BitVec 64) (k : Fin 6) : BitVec 64 :=
  ((v &&& pinMask0 k) <<< (pinBit k)) ||| ((v &&& pinMask1 k) >>> (pinBit k))

/-- Helper arithmetic for bit-parallel cofactor swap:
    when pin `k` of `idx` is `0`, `flipPin idx k = idx + pinBit k`;
    when pin `k` of `idx` is `1`, `flipPin idx k = idx - pinBit k`. -/
theorem flipPin_val_when_zero (idx : Fin 64) (k : Fin 6) (h : pinVal idx k = false) :
    (flipPin idx k).val = idx.val + pinBit k := by
  have hall : ∀ (a : Fin 64) (b : Fin 6), pinVal a b = false → (flipPin a b).val = a.val + pinBit b := by
    decide
  exact hall idx k h

theorem flipPin_val_when_one (idx : Fin 64) (k : Fin 6) (h : pinVal idx k = true) :
    (flipPin idx k).val = idx.val - pinBit k ∧ pinBit k ≤ idx.val := by
  have hall : ∀ (a : Fin 64) (b : Fin 6), pinVal a b = true →
      (flipPin a b).val = a.val - pinBit b ∧ pinBit b ≤ a.val := by
    decide
  exact hall idx k h

theorem evalLut6_swapPinMask (v : BitVec 64) (k : Fin 6) (idx : Fin 64) :
    evalLut6 (swapPinMask v k) idx = evalLut6 v (flipPin idx k) := by
  unfold evalLut6 swapPinMask
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_and, idx.isLt, decide_true, Bool.true_and]
  cases hp : pinVal idx k
  · -- pin k is 0: flipPin idx k = pinBit k + idx
    have hadd : (flipPin idx k).val = pinBit k + idx.val := by
      rw [flipPin_val_when_zero idx k hp, Nat.add_comm]
    have hpm1 : (pinMask1 k).getLsbD (pinBit k + idx.val) = true := by
      have h1 := pinMask1_getLsbD k (flipPin idx k)
      rw [pinVal_flipPin_self, hp] at h1
      rw [← hadd]
      exact h1
    have hleft : (!decide (idx.val < pinBit k) && (v.getLsbD (idx.val - pinBit k) &&
                  (pinMask0 k).getLsbD (idx.val - pinBit k))) = false := by
      by_cases hlt : idx.val < pinBit k
      · simp [hlt]
      · have hpm0 : (pinMask0 k).getLsbD (idx.val - pinBit k) = false := by
          have hall : ∀ (a : Fin 64) (b : Fin 6), pinVal a b = false → ¬ (a.val < pinBit b) →
              (pinMask0 b).getLsbD (a.val - pinBit b) = false := by decide
          exact hall idx k hp hlt
        simp [hpm0]
    rw [hleft, Bool.false_or, hpm1, Bool.and_true, hadd]
  · -- pin k is 1: flipPin idx k = idx - pinBit k and ¬ (idx < pinBit k)
    have ⟨hsub, hge⟩ := flipPin_val_when_one idx k hp
    have hnlt : ¬ (idx.val < pinBit k) := Nat.not_lt.mpr hge
    have hpm0 : (pinMask0 k).getLsbD (idx.val - pinBit k) = true := by
      have h0 := pinMask0_getLsbD k (flipPin idx k)
      rw [pinVal_flipPin_self, hp] at h0
      rw [← hsub]
      exact h0
    have hpm1 : (pinMask1 k).getLsbD (pinBit k + idx.val) = false := by
      have hall : ∀ (a : Fin 64) (b : Fin 6), pinVal a b = true →
          (pinMask1 b).getLsbD (pinBit b + a.val) = false := by decide
      exact hall idx k hp
    rw [hpm1, Bool.and_false, Bool.or_false, hpm0, Bool.and_true, decide_eq_false hnlt,
        Bool.not_false, Bool.true_and, hsub]

/-- A care mask `care` is symmetric in pin `k` iff `idx ∈ care ↔ flipPin idx k ∈ care`. -/
def CareSymmetric (care : BitVec 64) (k : Fin 6) : Prop :=
  ∀ idx : Fin 64, care.getLsbD (flipPin idx k).val = care.getLsbD idx.val

/-- **Pin-Elimination Compatibility Check (`canElimPin`)**:
    Pin `k` can be soundly eliminated from `orig` under `care` iff there is no
    pair `(idx, flipPin idx k)` where both inputs are in `care` and `orig` assigns
    them conflicting Boolean outputs! -/
def canElimPin (care orig : BitVec 64) (k : Fin 6) : Bool :=
  (((orig ^^^ swapPinMask orig k) &&& care) &&& swapPinMask care k) == 0#64

theorem canElimPin_iff (care orig : BitVec 64) (k : Fin 6) :
    canElimPin care orig k = true ↔
      ∀ idx : Fin 64,
        care.getLsbD idx.val = true →
        care.getLsbD (flipPin idx k).val = true →
        evalLut6 orig idx = evalLut6 orig (flipPin idx k) := by
  unfold canElimPin
  simp only [beq_iff_eq]
  constructor
  · intro h idx hc1 hc2
    have hi := congrArg (fun v => v.getLsbD idx.val) h
    have hs1 : (swapPinMask orig k).getLsbD idx.val = evalLut6 orig (flipPin idx k) :=
      evalLut6_swapPinMask orig k idx
    have hs2 : (swapPinMask care k).getLsbD idx.val = care.getLsbD (flipPin idx k).val :=
      evalLut6_swapPinMask care k idx
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
               hs1, hs2, hc1, hc2, Bool.and_true] at hi
    unfold evalLut6 at *
    cases h1 : orig.getLsbD idx.val <;> cases h2 : orig.getLsbD (flipPin idx k).val <;> simp_all
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let idx : Fin 64 := ⟨i, hi⟩
    have hs1 : (swapPinMask orig k).getLsbD i = evalLut6 orig (flipPin idx k) :=
      evalLut6_swapPinMask orig k idx
    have hs2 : (swapPinMask care k).getLsbD i = care.getLsbD (flipPin idx k).val :=
      evalLut6_swapPinMask care k idx
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hs1, hs2]
    cases hc1 : care.getLsbD i
    · simp
    · cases hc2 : care.getLsbD (flipPin idx k).val
      · simp
      · have heq : orig.getLsbD i = evalLut6 orig (flipPin idx k) := h idx hc1 hc2
        rw [heq]
        simp

/-- **O(1) Bit-Parallel EXDC Cofactor-Merge Pin Elimination Operator (`elimPin`)**:
    Merges the `k=0` and `k=1` cofactors of `orig` using `care` in O(1) bitwise ops:
      `onSet := orig &&& care`
      `onSet ||| ((~~~care) &&& swapPinMask onSet k)`
    Bitwise semantics:
      * if `idx ∈ care`, keeps `orig[idx]`
      * else if `flipPin idx k ∈ care`, copies `orig[flipPin idx k]`
      * else `false` (don't-care). -/
def elimPin (care orig : BitVec 64) (k : Fin 6) : BitVec 64 :=
  let onSet := orig &&& care
  onSet ||| ((~~~care) &&& swapPinMask onSet k)

theorem evalLut6_elimPin (care orig : BitVec 64) (k : Fin 6) (idx : Fin 64) :
    evalLut6 (elimPin care orig k) idx =
      if care.getLsbD idx.val then evalLut6 orig idx
      else if care.getLsbD (flipPin idx k).val then evalLut6 orig (flipPin idx k)
      else false := by
  unfold evalLut6 elimPin
  have hsw : (swapPinMask (orig &&& care) k).getLsbD idx.val =
             (orig.getLsbD (flipPin idx k).val && care.getLsbD (flipPin idx k).val) := by
    have := evalLut6_swapPinMask (orig &&& care) k idx
    unfold evalLut6 at this
    rw [this, BitVec.getLsbD_and]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             idx.isLt, decide_true, Bool.true_and, hsw]
  cases hc1 : care.getLsbD idx.val <;> cases hc2 : care.getLsbD (flipPin idx k).val <;> simp

/-- **Symmetrized Care Mask (`symmetrizeCare`)**:
    Widens `care` to `care ||| swapPinMask care k`, recording that the merged
    cofactors must stay consistent across pin `k` during subsequent pin eliminations. -/
def symmetrizeCare (care : BitVec 64) (k : Fin 6) : BitVec 64 :=
  care ||| swapPinMask care k

theorem care_sub_symmetrizeCare (care : BitVec 64) (k : Fin 6) (idx : Fin 64) :
    care.getLsbD idx.val = true → (symmetrizeCare care k).getLsbD idx.val = true := by
  intro h
  simp [symmetrizeCare, h]

theorem symmetrizeCare_symm (care : BitVec 64) (k : Fin 6) :
    CareSymmetric (symmetrizeCare care k) k := by
  intro idx
  simp only [symmetrizeCare, BitVec.getLsbD_or]
  have h1 : (swapPinMask care k).getLsbD (flipPin idx k).val = care.getLsbD idx.val := by
    have := evalLut6_swapPinMask care k (flipPin idx k)
    rw [flipPin_involutive] at this
    exact this
  have h2 : (swapPinMask care k).getLsbD idx.val = care.getLsbD (flipPin idx k).val :=
    evalLut6_swapPinMask care k idx
  rw [h1, h2, Bool.or_comm]

theorem symmetrizeCare_preserves_other_symm (care : BitVec 64) (k p : Fin 6)
    (hsym : CareSymmetric care p) :
    CareSymmetric (symmetrizeCare care k) p := by
  intro idx
  simp only [symmetrizeCare, BitVec.getLsbD_or]
  have h1 : care.getLsbD (flipPin idx p).val = care.getLsbD idx.val := hsym idx
  have h2 : (swapPinMask care k).getLsbD (flipPin idx p).val =
            (swapPinMask care k).getLsbD idx.val := by
    change evalLut6 (swapPinMask care k) (flipPin idx p) = evalLut6 (swapPinMask care k) idx
    rw [evalLut6_swapPinMask, evalLut6_swapPinMask, flipPin_comm]
    exact hsym (flipPin idx k)
  rw [h1, h2]

/-- **Single-Pin EXDC Elimination Observational Equivalence Theorem**:
    `elimPin care orig k` is ALWAYS observationally equivalent to `orig` on `care`! -/
theorem elimPin_obsEquiv (care orig : BitVec 64) (k : Fin 6) :
    ObsEquivOn care orig (elimPin care orig k) := by
  intro idx hc
  rw [evalLut6_elimPin]
  simp [hc]

/-- **Single-Pin EXDC Elimination Independence Theorem**:
    Whenever `canElimPin care orig k = true`, `elimPin care orig k` is strictly
    independent of pin `k`! -/
theorem elimPin_indep (care orig : BitVec 64) (k : Fin 6)
    (hcan : canElimPin care orig k = true) :
    IndepOfPin (elimPin care orig k) k := by
  have hcompat := (canElimPin_iff care orig k).mp hcan
  intro idx
  rw [evalLut6_elimPin, evalLut6_elimPin, flipPin_involutive]
  cases hc1 : care.getLsbD idx.val <;> cases hc2 : care.getLsbD (flipPin idx k).val
  · simp
  · simp
  · simp
  · simp
    exact (hcompat idx hc1 hc2).symm

/-- **Multi-Pin Preservation Theorem**:
    If `orig` is already independent of pin `p` and `care` is symmetric in pin `p`,
    then eliminating ANY other pin `k` via `elimPin care orig k` preserves
    independence of pin `p`! -/
theorem elimPin_preserves_other_indep (care orig : BitVec 64) (k p : Fin 6)
    (hsym : CareSymmetric care p)
    (hind : IndepOfPin orig p) :
    IndepOfPin (elimPin care orig k) p := by
  intro idx
  rw [evalLut6_elimPin, evalLut6_elimPin]
  have hc1 : care.getLsbD (flipPin idx p).val = care.getLsbD idx.val := hsym idx
  have hc2 : care.getLsbD (flipPin (flipPin idx p) k).val =
             care.getLsbD (flipPin idx k).val := by
    rw [flipPin_comm]
    exact hsym (flipPin idx k)
  have ho1 : evalLut6 orig (flipPin idx p) = evalLut6 orig idx := hind idx
  have ho2 : evalLut6 orig (flipPin (flipPin idx p) k) =
             evalLut6 orig (flipPin idx k) := by
    rw [flipPin_comm]
    exact hind (flipPin idx k)
  rw [hc1, hc2, ho1, ho2]

/-- **Congruence-Driven Pin Elimination Completeness Theorem**:
    Under `Congruence.pow2Aligned m r` (with `r : Nat`), EVERY low pin `j < m`
    automatically satisfies `canElimPin` (for ANY original truth table `orig`!),
    because `idx` and `flipPin idx j` can never both be in-domain! -/
theorem congruence_pow2_canElimPin (m r : Nat) (iv : IntInterval)
    (orig : BitVec 64) (j : Fin 6) (hjm : j.val < m) :
    canElimPin (careMaskOfUnsigned { interval := iv, congruence := Congruence.pow2Aligned m (r : Int) })
      orig j = true := by
  rw [canElimPin_iff]
  intro idx hc1 hc2
  rw [careMaskOfUnsigned_iff] at hc1 hc2
  exact absurd hc2.2 (congruence_pow2_flip_is_exdc m r idx j hjm hc1.2)

/-- **Interval-Driven High-Pin Elimination Completeness Theorem**:
    If `iv.hi < 2^k` (for `k ≤ 6`), then EVERY high pin `j ≥ k` is fixed to `0`
    on all in-domain unsigned 6-bit inputs, so `canElimPin` holds unconditionally
    for EVERY high pin `j ≥ k` and ANY truth table `orig`! -/
theorem interval_upper_bound_fixes_high_pin (iv : IntInterval) (c : Congruence)
    (k : Nat) (idx : Fin 64) (j : Fin 6) (hjk : k ≤ j.val)
    (hhi : iv.hi < ((2 ^ k : Nat) : Int))
    (hmem : (RefinedDomain.mk iv c).mem (toUnsigned6 idx)) :
    pinVal idx j = false := by
  have h1 : (idx.val : Int) ≤ iv.hi := hmem.1.2
  have hlt : idx.val < 2 ^ k := by omega
  have hle : 2 ^ k ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) hjk
  have hltj : idx.val < 2 ^ j.val := Nat.lt_of_lt_of_le hlt hle
  unfold pinVal
  have hdiv : idx.val >>> j.val = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hltj
  simp [hdiv]

theorem interval_upper_bound_canElimPin (iv : IntInterval) (c : Congruence)
    (k : Nat) (orig : BitVec 64) (j : Fin 6) (hjk : k ≤ j.val)
    (hhi : iv.hi < ((2 ^ k : Nat) : Int)) :
    canElimPin (careMaskOfUnsigned { interval := iv, congruence := c }) orig j = true := by
  rw [canElimPin_iff]
  intro idx hc1 hc2
  rw [careMaskOfUnsigned_iff] at hc1 hc2
  have h1 := interval_upper_bound_fixes_high_pin iv c k idx j hjk hhi hc1
  have h2 := interval_upper_bound_fixes_high_pin iv c k (flipPin idx j) j hjk hhi hc2
  rw [pinVal_flipPin_self, h1] at h2
  simp at h2

/-! =========================================================================
    SECTION 7: FULL ITERATIVE EXDC LUT6 MINIMIZER & MASTER SOUNDNESS THEOREMS
    ========================================================================= -/

/-- Result of EXDC LUT6 minimization: minimized 64-bit `INIT`, symmetrized final
    care mask, and the certified list of eliminated (independent) input pins. -/
structure ExdcMinResult where
  optInit    : BitVec 64
  finalCare  : BitVec 64
  elimPins   : List (Fin 6)
  deriving DecidableEq, Repr

/-- Number of remaining active LUT6 pins after minimization (`6 - elimPins.length`,
    clamped at 0). -/
def ExdcMinResult.activeInputs (r : ExdcMinResult) : Nat :=
  6 - r.elimPins.length

/-- Greedy iterative pin-elimination pass over a pin priority list `pins`
    (typically `[I5, I4, I3, I2, I1, I0]` so high pins drop first, unlocking
    Kintex-7 `LUT5`/`LUT6_2` packing immediately!). -/
def elimPinsLoop (care tt : BitVec 64) (elim : List (Fin 6)) : List (Fin 6) → ExdcMinResult
  | [] => { optInit := tt, finalCare := care, elimPins := elim }
  | k :: ks =>
    if canElimPin care tt k then
      elimPinsLoop (symmetrizeCare care k) (elimPin care tt k) (k :: elim) ks
    else
      elimPinsLoop care tt elim ks

/-- Canonical Kintex-7 pin-elimination order: `I5` down to `I0`. -/
def kintex7PinOrder : List (Fin 6) :=
  [⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]

/-- Full EXDC LUT6 truth-table minimizer:
    1. If constant `0` on `care`, fold to `lutConst0` (0 LUTs, all 6 pins eliminated).
    2. Else if constant `1` on `care`, fold to `lutConst1` (0 LUTs, all 6 pins eliminated).
    3. Else run greedy cofactor-merge pin elimination in Kintex-7 priority order `I5..I0`. -/
def minimizeExdcLut6 (care orig : BitVec 64) : ExdcMinResult :=
  if canFoldConst0 care orig then
    { optInit := lutConst0, finalCare := care, elimPins := kintex7PinOrder }
  else if canFoldConst1 care orig then
    { optInit := lutConst1, finalCare := care, elimPins := kintex7PinOrder }
  else
    elimPinsLoop care orig [] kintex7PinOrder

/-- Loop invariant for `elimPinsLoop`:
    1. `ObsEquivOn care tt res.optInit`
    2. `∀ p ∈ res.elimPins, IndepOfPin res.optInit p ∧ CareSymmetric res.finalCare p`
    3. `∀ idx, care.getLsbD idx.val = true → res.finalCare.getLsbD idx.val = true` -/
theorem elimPinsLoop_invariant (care tt : BitVec 64) (elim : List (Fin 6)) (pins : List (Fin 6))
    (hinv : ∀ p ∈ elim, IndepOfPin tt p ∧ CareSymmetric care p) :
    let res := elimPinsLoop care tt elim pins
    ObsEquivOn care tt res.optInit ∧
    (∀ p ∈ res.elimPins, IndepOfPin res.optInit p ∧ CareSymmetric res.finalCare p) ∧
    (∀ idx : Fin 64, care.getLsbD idx.val = true → res.finalCare.getLsbD idx.val = true) := by
  induction pins generalizing care tt elim with
  | nil =>
    refine ⟨obsEquivOn_refl care tt, hinv, fun _ h => h⟩
  | cons k ks ih =>
    simp only [elimPinsLoop]
    split
    · rename_i hcan
      have hinv' : ∀ p ∈ (k :: elim),
          IndepOfPin (elimPin care tt k) p ∧ CareSymmetric (symmetrizeCare care k) p := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨elimPin_indep care tt p hcan, symmetrizeCare_symm care p⟩
        · have ⟨hind_p, hsym_p⟩ := hinv p hmem
          exact ⟨elimPin_preserves_other_indep care tt k p hsym_p hind_p,
                 symmetrizeCare_preserves_other_symm care k p hsym_p⟩
      have ⟨heq_rec, hinv_rec, hsub_rec⟩ :=
        ih (symmetrizeCare care k) (elimPin care tt k) (k :: elim) hinv'
      refine ⟨?_, hinv_rec, ?_⟩
      · have h1 : ObsEquivOn care tt (elimPin care tt k) := elimPin_obsEquiv care tt k
        have h2 : ObsEquivOn care (elimPin care tt k)
            (elimPinsLoop (symmetrizeCare care k) (elimPin care tt k) (k :: elim) ks).optInit :=
          obsEquivOn_mono (fun idx hc => care_sub_symmetrizeCare care k idx hc) heq_rec
        exact obsEquivOn_trans h1 h2
      · intro idx hc
        exact hsub_rec idx (care_sub_symmetrizeCare care k idx hc)
    · exact ih care tt elim hinv

/-- **MASTER THEOREM 1 — End-to-End EXDC LUT6 Observational Equivalence**:
    For ANY care mask `care` and ANY original 64-bit Kintex-7 LUT6 truth table `orig`,
    `minimizeExdcLut6 care orig` produces a minimized truth table `optInit` that is
    observationally equivalent to `orig` on EVERY in-domain input! -/
theorem minimizeExdcLut6_sound (care orig : BitVec 64) :
    ObsEquivOn care orig (minimizeExdcLut6 care orig).optInit := by
  unfold minimizeExdcLut6
  split
  · rename_i h0
    exact canFoldConst0_sound care orig h0
  · split
    · rename_i h1
      exact canFoldConst1_sound care orig h1
    · exact (elimPinsLoop_invariant care orig [] kintex7PinOrder (by simp)).1

/-- **MASTER THEOREM 2 — Certified Pin-Independence of Minimized LUT6**:
    Every pin `p` reported in `(minimizeExdcLut6 care orig).elimPins` is provably
    dead (semantically independent) in `optInit`, justifying physical disconnection
    or Kintex-7 `LUT5`/`LUT6_2` packing! -/
theorem minimizeExdcLut6_indep_all (care orig : BitVec 64) :
    ∀ p ∈ (minimizeExdcLut6 care orig).elimPins,
      IndepOfPin (minimizeExdcLut6 care orig).optInit p := by
  unfold minimizeExdcLut6
  split
  · intro p _
    exact lutConst0_indep_all p
  · split
    · intro p _
      exact lutConst1_indep_all p
    · intro p hp
      exact ((elimPinsLoop_invariant care orig [] kintex7PinOrder (by simp)).2.1 p hp).1

/-- **MASTER THEOREM 3 — ZIR Unsigned `RefinedDomain` End-to-End Soundness**:
    For every 6-bit unsigned input `idx : Fin 64` satisfying ZIR's `RefinedDomain`
    (`IntInterval` ∧ `Congruence`), the EXDC-minimized LUT6 evaluates to the exact
    same Boolean output as `orig`. -/
theorem minimizeExdcLut6_unsigned_domain_sound (d : RefinedDomain) (orig : BitVec 64) :
    ∀ idx : Fin 64, d.mem (toUnsigned6 idx) →
      evalLut6 (minimizeExdcLut6 (careMaskOfUnsigned d) orig).optInit idx =
      evalLut6 orig idx := by
  intro idx hmem
  have hc : (careMaskOfUnsigned d).getLsbD idx.val = true :=
    (careMaskOfUnsigned_iff d idx).mpr hmem
  exact minimizeExdcLut6_sound (careMaskOfUnsigned d) orig idx hc

/-- **MASTER THEOREM 4 — ZIR Signed `RefinedDomain` End-to-End Soundness**:
    For every 6-bit signed two's-complement input `idx : Fin 64` satisfying `d`,
    the EXDC-minimized LUT6 evaluates identically to `orig`. -/
theorem minimizeExdcLut6_signed_domain_sound (d : RefinedDomain) (orig : BitVec 64) :
    ∀ idx : Fin 64, d.mem (toSigned6 idx) →
      evalLut6 (minimizeExdcLut6 (careMaskOfSigned d) orig).optInit idx =
      evalLut6 orig idx := by
  intro idx hmem
  have hc : (careMaskOfSigned d).getLsbD idx.val = true :=
    (careMaskOfSigned_iff d idx).mpr hmem
  exact minimizeExdcLut6_sound (careMaskOfSigned d) orig idx hc

/-- **MASTER THEOREM 5 — ZIR 2-Operand `Pair3` End-to-End Soundness**:
    For every pair of 3-bit unsigned operands `(a, b) : Fin 8 × Fin 8` satisfying
    `da.mem a` and `db.mem b`, the EXDC-minimized LUT6 evaluates identically to `orig`. -/
theorem minimizeExdcLut6_pair3_domain_sound (da db : RefinedDomain) (orig : BitVec 64) :
    ∀ a b : Fin 8, da.mem (a.val : Int) → db.mem (b.val : Int) →
      evalLut6 (minimizeExdcLut6 (careMaskOfPair3 da db) orig).optInit (packPair3 a b) =
      evalLut6 orig (packPair3 a b) := by
  intro a b ha hb
  have hc : (careMaskOfPair3 da db).getLsbD (packPair3 a b).val = true := by
    rw [careMaskOfPair3_iff]
    have ⟨hlo, hhi⟩ := unpack_packPair3 a b
    rw [hlo, hhi]
    exact ⟨ha, hb⟩
  exact minimizeExdcLut6_sound (careMaskOfPair3 da db) orig (packPair3 a b) hc

/-! =========================================================================
    SECTION 8: COMPOSITIONAL COMBINATIONAL LUT6 NETWORK LIFTING
    ========================================================================= -/

/-- A 2-stage combinational Kintex-7 LUT6 network:
    * Stage 1 consists of 6 parallel LUT6 cells (`stage1 : Fin 6 → BitVec 64`)
      consuming the 6-bit primary input `x : Fin 64`.
    * Stage 2 is a root LUT6 cell (`stage2 : BitVec 64`) consuming the 6-bit
      vector produced by Stage 1. -/
structure Lut6Network2 where
  stage1 : Fin 6 → BitVec 64
  stage2 : BitVec 64

/-- Assemble 6 Boolean bits `f : Fin 6 → Bool` into a 6-bit LUT6 address `Fin 64`. -/
def pack6Bits (f : Fin 6 → Bool) : Fin 64 :=
  ⟨(if f ⟨0, by decide⟩ then 1 else 0) +
   (if f ⟨1, by decide⟩ then 2 else 0) +
   (if f ⟨2, by decide⟩ then 4 else 0) +
   (if f ⟨3, by decide⟩ then 8 else 0) +
   (if f ⟨4, by decide⟩ then 16 else 0) +
   (if f ⟨5, by decide⟩ then 32 else 0), by
    split <;> split <;> split <;> split <;> split <;> split <;> omega⟩

/-- Evaluate a 2-stage LUT6 network on primary input `x : Fin 64`. -/
def evalLut6Network2 (net : Lut6Network2) (x : Fin 64) : Bool :=
  let mid : Fin 64 := pack6Bits (fun i => evalLut6 (net.stage1 i) x)
  evalLut6 net.stage2 mid

/-- **Compositional EXDC Minimization Lifting Theorem**:
    Given:
      * A primary-input care mask `care1` (from ZIR's `RefinedDomain`),
      * A stage-2 care mask `care2` that soundly over-approximates all intermediate
        6-bit vectors reachable from `care1` through `net.stage1`,
    minimizing EVERY LUT6 in both stages locally with `minimizeExdcLut6` preserves
    exact end-to-end observational equivalence of the entire 2-stage network on
    every in-domain primary input! -/
theorem lut6Network2_exdc_min_sound
    (net : Lut6Network2) (care1 care2 : BitVec 64)
    (hreach : ∀ x : Fin 64, care1.getLsbD x.val = true →
      care2.getLsbD (pack6Bits (fun i => evalLut6 (net.stage1 i) x)).val = true) :
    let optNet : Lut6Network2 :=
      { stage1 := fun i => (minimizeExdcLut6 care1 (net.stage1 i)).optInit
        stage2 := (minimizeExdcLut6 care2 net.stage2).optInit }
    ∀ x : Fin 64, care1.getLsbD x.val = true →
      evalLut6Network2 optNet x = evalLut6Network2 net x := by
  intro optNet x hx
  unfold evalLut6Network2
  have hmid :
      pack6Bits (fun i => evalLut6 (optNet.stage1 i) x) =
      pack6Bits (fun i => evalLut6 (net.stage1 i) x) := by
    congr 1
    funext i
    exact minimizeExdcLut6_sound care1 (net.stage1 i) x hx
  rw [hmid]
  exact minimizeExdcLut6_sound care2 net.stage2
    (pack6Bits (fun i => evalLut6 (net.stage1 i) x)) (hreach x hx)

/-! =========================================================================
    SECTION 9: CONCRETE KERNEL-VERIFIED WITNESSES
    ========================================================================= -/

/-- Witness 1 (`IntInterval` `[0, 15]`):
    Original truth table depends on all 6 bits (`I0 ⊕ I1 ⊕ I2 ⊕ I3 ⊕ (I4 ∧ I5)`),
    but on `[0, 15]` both `I4 = 0` and `I5 = 0`, so `minimizeExdcLut6` eliminates
    pins `I5` and `I4` (`LUT6 → LUT4`, fracturable `LUT5`-eligible!). -/
def witness1Domain : RefinedDomain :=
  { interval := { lo := 0, hi := 15 }, congruence := Congruence.top }

/-- Closed-form 64-bit `INIT` for `I0 ⊕ I1 ⊕ I2 ⊕ I3 ⊕ (I4 ∧ I5)`:
    * `I0..I3` parity on 16-bit lane is `0x6996`.
    * When `I4 ∧ I5 = 0` (lanes 0,1,2): `0x6996`; when `I4 ∧ I5 = 1` (lane 3): `~0x6996 = 0x9669`. -/
def witness1Orig : BitVec 64 := 0x9669699669966996#64

/-- Care mask for `IntInterval [0, 15]` is `0x000000000000FFFF#64`. -/
theorem witness1_care_eq :
    careMaskOfUnsigned witness1Domain = 0x000000000000FFFF#64 := by
  apply lut6_ext
  intro idx
  change (careMaskOfUnsigned witness1Domain).getLsbD idx.val =
         (0x000000000000FFFF#64).getLsbD idx.val
  rw [careMaskOfUnsigned, careMaskOfPred_getLsbD]
  have hall : ∀ x : Fin 64, witness1Domain.memB (toUnsigned6 x) =
      (0x000000000000FFFF#64).getLsbD x.val := by decide
  exact hall idx

theorem witness1_eliminates_I5_and_I4 :
    let res := minimizeExdcLut6 0x000000000000FFFF#64 witness1Orig
    res.optInit = 0x6996699669966996#64 ∧
    (⟨5, by decide⟩ : Fin 6) ∈ res.elimPins ∧
    (⟨4, by decide⟩ : Fin 6) ∈ res.elimPins ∧
    res.activeInputs ≤ 4 := by
  decide

/-- Witness 2 (`Congruence` `x ≡ 0 (mod 4)`):
    Original truth table computes `I0 ∨ (I1 ∧ I2) ∨ (I2 ⊕ I3 ⊕ I4 ⊕ I5)`.
    Under `Congruence.pow2Aligned 2 0` (`x % 4 = 0`), pins `I0` and `I1` are
    both fixed to `0`, so `minimizeExdcLut6` eliminates `I1` and `I0` (`LUT6 → LUT4`)! -/
def witness2Domain : RefinedDomain :=
  { interval := IntInterval.unsignedBits 6, congruence := Congruence.pow2Aligned 2 0 }

/-- Care mask for `x ≡ 0 (mod 4)` on `[0, 63]` is `0x1111111111111111#64`. -/
theorem witness2_care_eq :
    careMaskOfUnsigned witness2Domain = 0x1111111111111111#64 := by
  apply lut6_ext
  intro idx
  change (careMaskOfUnsigned witness2Domain).getLsbD idx.val =
         (0x1111111111111111#64).getLsbD idx.val
  rw [careMaskOfUnsigned, careMaskOfPred_getLsbD]
  have hall : ∀ x : Fin 64, witness2Domain.memB (toUnsigned6 x) =
      (0x1111111111111111#64).getLsbD x.val := by decide
  exact hall idx

/-- Closed-form 64-bit `INIT` for `I0 ∨ (I1 ∧ I2) ∨ (I2 ⊕ I3 ⊕ I4 ⊕ I5)`. -/
def witness2Orig : BitVec 64 :=
  (pinMask1 ⟨0, by decide⟩) |||
  ((pinMask1 ⟨1, by decide⟩) &&& (pinMask1 ⟨2, by decide⟩)) |||
  ((pinMask1 ⟨2, by decide⟩) ^^^ (pinMask1 ⟨3, by decide⟩) ^^^
   (pinMask1 ⟨4, by decide⟩) ^^^ (pinMask1 ⟨5, by decide⟩))

theorem witness2_eliminates_I1_and_I0 :
    let res := minimizeExdcLut6 0x1111111111111111#64 witness2Orig
    (⟨1, by decide⟩ : Fin 6) ∈ res.elimPins ∧
    (⟨0, by decide⟩ : Fin 6) ∈ res.elimPins ∧
    res.activeInputs ≤ 4 := by
  decide

/-- Witness 3 (Reduced Product `IntInterval [4, 14]` ∧ `Congruence.even`):
    Original truth table checks `(x % 2 == 0) && (x >= 4) && (x < 16)` (which is
    `0x0000000000005550#64`), which is ALWAYS `true` inside `[4, 14] ∧ even` —
    so `minimizeExdcLut6` folds it completely to `lutConst1` (0 LUTs, 0 active inputs)! -/
def witness3Domain : RefinedDomain :=
  { interval := { lo := 4, hi := 14 }, congruence := Congruence.even }

def witness3Orig : BitVec 64 := 0x0000000000005550#64

theorem witness3_care_eq :
    careMaskOfUnsigned witness3Domain = 0x0000000000005550#64 := by
  apply lut6_ext
  intro idx
  change (careMaskOfUnsigned witness3Domain).getLsbD idx.val =
         (0x0000000000005550#64).getLsbD idx.val
  rw [careMaskOfUnsigned, careMaskOfPred_getLsbD]
  have hall : ∀ x : Fin 64, witness3Domain.memB (toUnsigned6 x) =
      (0x0000000000005550#64).getLsbD x.val := by decide
  exact hall idx

theorem witness3_folds_to_const1 :
    let res := minimizeExdcLut6 0x0000000000005550#64 witness3Orig
    res.optInit = lutConst1 ∧ res.activeInputs = 0 := by
  decide

/-- Witness 4 (2-Operand `Pair3` `[0, 3] × [0, 3]`):
    3-bit addition overflow predicate `a + b ≥ 4` uses all 6 pins on `[0..7] × [0..7]`,
    but when ZIR refines both operands to `[0, 3]`, pins `I2` (`a[2]`) and `I5` (`b[2]`)
    are both eliminated (`LUT6 → LUT4`)! -/
def witness4DomA : RefinedDomain :=
  { interval := { lo := 0, hi := 3 }, congruence := Congruence.top }

def witness4DomB : RefinedDomain :=
  { interval := { lo := 0, hi := 3 }, congruence := Congruence.top }

/-- Care mask for `(a, b) ∈ [0, 3] × [0, 3]` packed into `a + 8*b`: `0x000000000F0F0F0F#64`. -/
theorem witness4_care_eq :
    careMaskOfPair3 witness4DomA witness4DomB = 0x000000000F0F0F0F#64 := by
  apply lut6_ext
  intro idx
  change (careMaskOfPair3 witness4DomA witness4DomB).getLsbD idx.val =
         (0x000000000F0F0F0F#64).getLsbD idx.val
  rw [careMaskOfPair3, careMaskOfPred_getLsbD]
  have hall : ∀ x : Fin 64,
      (witness4DomA.memB (unpackPair3Lo x).val && witness4DomB.memB (unpackPair3Hi x).val) =
      (0x000000000F0F0F0F#64).getLsbD x.val := by decide
  exact hall idx

/-- Closed-form 64-bit `INIT` for `a + b ≥ 4` on `(a, b) ∈ [0..7] × [0..7]`:
    row `b=0`: `0xF0`, `b=1`: `0xF8`, `b=2`: `0xFC`, `b=3`: `0xFE`, `b≥4`: `0xFF`. -/
def witness4Orig : BitVec 64 := 0xFFFFFFFFFEFCF8F0#64

theorem witness4_orig_eq_spec :
    ∀ idx : Fin 64, evalLut6 witness4Orig idx =
      decide ((unpackPair3Lo idx).val + (unpackPair3Hi idx).val ≥ 4) := by
  decide

theorem witness4_pair3_eliminates_I5_and_I2 :
    let res := minimizeExdcLut6 0x000000000F0F0F0F#64 witness4Orig
    (⟨5, by decide⟩ : Fin 6) ∈ res.elimPins ∧
    (⟨2, by decide⟩ : Fin 6) ∈ res.elimPins ∧
    res.activeInputs ≤ 4 := by
  decide

/-! =========================================================================
    SECTION 10: NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS
    ========================================================================= -/

/-- **Negative Control 1 — Non-Vacuity (Out-of-Domain EXDC Exploitation)**:
    On out-of-domain input `idx = 48` (where `I4 = 1, I5 = 1`, outside `[0, 15]`),
    the EXDC-minimized truth table `witness1` genuinely differs from `witness1Orig`,
    confirming that EXDC minimization alters don't-care minterms rather than being
    a trivial identity pass. -/
theorem neg_out_of_domain_exdc_differs :
    let res := minimizeExdcLut6 (careMaskOfUnsigned witness1Domain) witness1Orig
    evalLut6 res.optInit ⟨48, by decide⟩ ≠ evalLut6 witness1Orig ⟨48, by decide⟩ := by
  rw [witness1_care_eq]
  decide

/-- **Negative Control 2 — Unsoundly Narrow Interval Corrupts Runtime Output**:
    If the compiler falsely assumes `x ∈ [0, 15]` when actual runtime input `x = 48`
    occurs, the minimized LUT6 produces a corrupted output on `x = 48`. -/
theorem neg_unsound_narrow_interval_corrupts :
    ∃ (orig : BitVec 64) (x : Fin 64),
      ¬ witness1Domain.mem (toUnsigned6 x) ∧
      evalLut6 (minimizeExdcLut6 (careMaskOfUnsigned witness1Domain) orig).optInit x ≠
      evalLut6 orig x := by
  refine ⟨witness1Orig, ⟨48, by decide⟩, ?_, neg_out_of_domain_exdc_differs⟩
  rw [← RefinedDomain.memB_eq_false_iff]
  decide

/-- **Negative Control 3 — Unsound Parity Congruence Corrupts Odd Input**:
    If the compiler falsely assumes `x ≡ 0 (mod 2)` (`Congruence.even`) on a LUT6
    computing `I0` (parity bit, `pinMask1 0`), EXDC folds it to `lutConst0`,
    corrupting odd input `x = 1`. -/
theorem neg_unsound_congruence_parity_corrupts :
    let evenCare : BitVec 64 := pinMask0 ⟨0, by decide⟩
    let parityLut : BitVec 64 := pinMask1 ⟨0, by decide⟩
    let opt := (minimizeExdcLut6 evenCare parityLut).optInit
    opt = lutConst0 ∧ evalLut6 opt ⟨1, by decide⟩ ≠ evalLut6 parityLut ⟨1, by decide⟩ := by
  decide

/-- **Negative Control 4 — Eliminating a Conflicting Pin Breaks Pin-Independence**:
    When `canElimPin care orig k = false` (two in-domain inputs differing only in pin `k`
    have opposite outputs), `elimPin care orig k` is NOT independent of pin `k`! -/
theorem neg_elim_conflicting_pin_not_indep :
    let care := ~~~0#64
    let orig := pinMask1 ⟨0, by decide⟩
    canElimPin care orig ⟨0, by decide⟩ = false ∧
    ¬ IndepOfPin (elimPin care orig ⟨0, by decide⟩) ⟨0, by decide⟩ := by
  constructor
  · decide
  · intro hind
    have h := hind ⟨0, by decide⟩
    revert h
    decide

/-- **Negative Control 5 — Omitting Care Symmetrization Breaks Multi-Pin Independence**:
    Suppose `care = {0, 3}` (`0x0000000000000009#64`) and `orig = {3}` (`0x0000000000000008#64`).
    * Step 1: Eliminate pin `I0` (`0` and `1` do not conflict; `2` and `3` do not conflict),
      producing `t1` with `t1(0) = t1(1) = false` and `t1(2) = t1(3) = true` (`IndepOfPin t1 I0`).
    * Step 2 (UNSOUND — skipping `symmetrizeCare`): On the UN-symmetrized `care = {0, 3}`,
      `canElimPin care t1 I1 = true` (since `0` and `2` aren't both in `care`, nor `1` and `3`!).
      Applying `elimPin care t1 I1` gives `t2(0) = false, t2(1) = true`, which RE-INTRODUCES
      dependence on `I0` (`¬ IndepOfPin t2 I0`)!
    * Whereas WITH `symmetrizeCare care I0 = {0, 1, 2, 3}`, `canElimPin` rightly returns `false`! -/
theorem neg_skipping_symmetrizeCare_breaks_prior_indep :
    let care : BitVec 64 := 0x0000000000000009#64
    let orig : BitVec 64 := 0x0000000000000008#64
    let t1 := elimPin care orig ⟨0, by decide⟩
    let t2_unsound := elimPin care t1 ⟨1, by decide⟩
    canElimPin care orig ⟨0, by decide⟩ = true ∧
    canElimPin care t1 ⟨1, by decide⟩ = true ∧
    canElimPin (symmetrizeCare care ⟨0, by decide⟩) t1 ⟨1, by decide⟩ = false ∧
    ¬ IndepOfPin t2_unsound ⟨0, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro hind
  have h := hind ⟨0, by decide⟩
  revert h
  decide

end ZedVerify.Kintex7ExdcLut6EquivSound
