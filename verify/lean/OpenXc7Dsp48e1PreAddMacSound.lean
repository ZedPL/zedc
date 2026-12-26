/-
  Wave 89 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w89_lean_14_fpga_dsp48_mac`)
  Repository: ZedPL/zedc
  Module: verify/lean/OpenXc7Dsp48e1PreAddMacSound.lean

  OpenXC7 / Xilinx Kintex-7 `DSP48E1` (UG479) 25×18 Pre-Adder + Multiply-Accumulate
  `(D ± A) * B + C` Pipelined Datapath Soundness & Overflow Saturation Bounds.

  Models and proves (pure Lean 4 core / `Init` only — zero external imports):
    1. Signed two's-complement bit-width bounds (`InSignedRange`), exact wraparound
       (`wrapSigned`), and hardware saturation (`satSigned`) for the DSP48E1 datapath
       widths: 25-bit `A`/`D`/`AD`, 18-bit `B`, 43-bit `M`, and 48-bit `C`/`P`.
    2. Pre-adder (`D + A` / `D - A`) 24-bit guard-bit overflow-freedom and exactness,
       plus 25×18 signed multiplier exact `[-2^41, 2^41]` range and 43/48-bit exactness.
    3. 48-bit post-adder / accumulator (`M + C` and multi-tap `∑ (D_i ± A_i) * B_i`)
       saturation bounds, monotonicity, idempotence, overflow-flag soundness, and tight
       63-tap full-scale accumulation overflow-freedom (`63 * 2^41 ≤ 2^47 - 1`).
    4. Cycle-accurate 4-stage pipelined DSP48E1 datapath (`A1/D/B1/C1 -> AD/B2/C2 ->
       M/C3 -> P`) with synchronous active-high reset (`rst`), clock-enable stall (`ce`),
       exact 4-cycle latency equivalence, stall transparency, and multi-tap streaming
       accumulation soundness.
    5. Six concrete negative-control refutation theorems (`¬ ...`) proving buggy or
       unbounded variants fail (25-bit pre-adder overflow, wrap sign-flip, 64-tap
       tight-bound breach, unaligned C-register pipeline, ignored `ce` stall, and
       out-of-range 19-bit B input).
    6. Eight executable `rfl`/`decide` hardware test-vector witnesses.
    7. Master soundness theorem audited with `#print axioms` (zero `sorry`, zero `admit`,
       zero `axiom`, zero `unsafe`, zero `implemented_by`, zero `native_decide`).
-/

namespace ZedVerify.OpenXc7Dsp48e1PreAddMacSound

/-! ============================================================================
    PART 1: DSP48E1 ARCHITECTURAL BIT-WIDTHS & TWO'S-COMPLEMENT ARITHMETIC
    ============================================================================ -/

/-- DSP48E1 A/D/pre-adder signed width (25 bits, UG479). -/
def W_A : Nat := 25

/-- DSP48E1 D-port signed width (25 bits, UG479). -/
def W_D : Nat := 25

/-- DSP48E1 pre-adder output AD signed width (25 bits, UG479). -/
def W_AD : Nat := 25

/-- DSP48E1 B-port signed width (18 bits, UG479). -/
def W_B : Nat := 18

/-- DSP48E1 25×18 multiplier output M signed width (43 bits, UG479). -/
def W_M : Nat := 43

/-- DSP48E1 C-port signed width (48 bits, UG479). -/
def W_C : Nat := 48

/-- DSP48E1 P-port ALU/accumulator signed width (48 bits, UG479). -/
def W_P : Nat := 48

/-- Minimum representable `w`-bit two's-complement signed integer `-2^(w - 1)`. -/
def sMin (w : Nat) : Int := -((2 ^ (w - 1) : Nat) : Int)

/-- Maximum representable `w`-bit two's-complement signed integer `2^(w - 1) - 1`. -/
def sMax (w : Nat) : Int := ((2 ^ (w - 1) : Nat) : Int) - 1

/-- Two's-complement modulus `2^w`. -/
def sMod (w : Nat) : Int := ((2 ^ w : Nat) : Int)

/-- Half-modulus `2^(w - 1)`. -/
def sHalf (w : Nat) : Int := ((2 ^ (w - 1) : Nat) : Int)

/-- Predicate asserting `x` lies in the representable `w`-bit signed range. -/
def InSignedRange (w : Nat) (x : Int) : Prop :=
  sMin w ≤ x ∧ x ≤ sMax w

/-- Executable boolean range checker for `w`-bit signed integers. -/
def inSignedRangeBool (w : Nat) (x : Int) : Bool :=
  decide (sMin w ≤ x ∧ x ≤ sMax w)

/-- Exact `w`-bit two's-complement wraparound into `[sMin w, sMax w]`. -/
def wrapSigned (w : Nat) (x : Int) : Int :=
  ((x + sHalf w) % sMod w) - sHalf w

/-- Exact `w`-bit signed hardware saturation clamping to `[sMin w, sMax w]`. -/
def satSigned (w : Nat) (x : Int) : Int :=
  if x < sMin w then sMin w
  else if x > sMax w then sMax w
  else x

/-- Hardware overflow-detect flag for `w`-bit signed arithmetic. -/
def overflowFlag (w : Nat) (x : Int) : Bool :=
  decide (x < sMin w ∨ x > sMax w)

theorem sHalf_pos (w : Nat) : (0 : Int) < sHalf w := by
  unfold sHalf
  have h : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  omega

theorem sMod_eq_two_mul_sHalf {w : Nat} (hw : 1 ≤ w) : sMod w = 2 * sHalf w := by
  unfold sMod sHalf
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    match w, hw with
    | k + 1, _ => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  omega

theorem sMin_le_sMax (w : Nat) : sMin w ≤ sMax w := by
  have h := sHalf_pos w
  unfold sMin sMax sHalf at *
  omega

theorem inSignedRangeBool_eq_true_iff (w : Nat) (x : Int) :
    inSignedRangeBool w x = true ↔ InSignedRange w x := by
  unfold inSignedRangeBool InSignedRange
  simp

theorem wrapSigned_inRange {w : Nat} (hw : 1 ≤ w) (x : Int) :
    InSignedRange w (wrapSigned w x) := by
  unfold InSignedRange wrapSigned sMin sMax
  have hmod : sMod w = 2 * sHalf w := sMod_eq_two_mul_sHalf hw
  have hh : (0 : Int) < sHalf w := sHalf_pos w
  have hm_pos : (0 : Int) < sMod w := by omega
  have hlo : (0 : Int) ≤ (x + sHalf w) % sMod w := Int.emod_nonneg _ (by omega)
  have hhi : (x + sHalf w) % sMod w < sMod w := Int.emod_lt_of_pos _ hm_pos
  unfold sHalf at *
  omega

theorem wrapSigned_eq_self_of_inRange {w : Nat} (hw : 1 ≤ w) {x : Int}
    (hx : InSignedRange w x) : wrapSigned w x = x := by
  unfold wrapSigned
  have hmod : sMod w = 2 * sHalf w := sMod_eq_two_mul_sHalf hw
  have hlo : (0 : Int) ≤ x + sHalf w := by
    unfold InSignedRange sMin sHalf at *
    omega
  have hhi : x + sHalf w < sMod w := by
    unfold InSignedRange sMax sHalf at *
    omega
  rw [Int.emod_eq_of_lt hlo hhi]
  omega

theorem satSigned_inRange (w : Nat) (x : Int) :
    InSignedRange w (satSigned w x) := by
  have hle : sMin w ≤ sMax w := sMin_le_sMax w
  unfold InSignedRange satSigned
  split
  · omega
  · split <;> omega

theorem satSigned_eq_self_of_inRange {w : Nat} {x : Int}
    (hx : InSignedRange w x) : satSigned w x = x := by
  unfold InSignedRange at hx
  unfold satSigned
  split
  · omega
  · split <;> omega

theorem satSigned_eq_wrapSigned_of_inRange {w : Nat} (hw : 1 ≤ w) {x : Int}
    (hx : InSignedRange w x) : satSigned w x = wrapSigned w x := by
  rw [satSigned_eq_self_of_inRange hx, wrapSigned_eq_self_of_inRange hw hx]

theorem satSigned_monotone (w : Nat) {x y : Int} (hxy : x ≤ y) :
    satSigned w x ≤ satSigned w y := by
  have hle : sMin w ≤ sMax w := sMin_le_sMax w
  unfold satSigned
  split <;> split <;> first | omega | (split <;> omega)

theorem satSigned_idempotent (w : Nat) (x : Int) :
    satSigned w (satSigned w x) = satSigned w x :=
  satSigned_eq_self_of_inRange (satSigned_inRange w x)

theorem satSigned_clamps_high {w : Nat} {x : Int} (hx : sMax w < x) :
    satSigned w x = sMax w := by
  have hle : sMin w ≤ sMax w := sMin_le_sMax w
  unfold satSigned
  have h1 : ¬(x < sMin w) := by omega
  have h2 : x > sMax w := by omega
  simp [h1, h2]

theorem satSigned_clamps_low {w : Nat} {x : Int} (hx : x < sMin w) :
    satSigned w x = sMin w := by
  unfold satSigned
  simp [hx]

theorem overflowFlag_eq_true_iff_not_inRange (w : Nat) (x : Int) :
    overflowFlag w x = true ↔ ¬ InSignedRange w x := by
  unfold overflowFlag InSignedRange
  simp only [decide_eq_true_eq]
  omega

theorem overflowFlag_eq_true_iff_sat_ne (w : Nat) (x : Int) :
    overflowFlag w x = true ↔ satSigned w x ≠ x := by
  have hle : sMin w ≤ sMax w := sMin_le_sMax w
  unfold overflowFlag satSigned
  simp only [decide_eq_true_eq]
  split
  · constructor <;> intro _ <;> omega
  · split
    · constructor <;> intro _ <;> omega
    · constructor <;> intro h <;> omega

/-! ============================================================================
    PART 2: 25-BIT PRE-ADDER (D ± A) & 25×18 MULTIPLIER SOUNDNESS BOUNDS
    ============================================================================ -/

/-- DSP48E1 pre-adder operation mode (`INMODE[3]`): `D + A` or `D - A`. -/
inductive PreAddMode where
  | add : PreAddMode
  | sub : PreAddMode
  deriving DecidableEq, Repr

/-- Exact mathematical pre-adder output. -/
def preAddExact (mode : PreAddMode) (d a : Int) : Int :=
  match mode with
  | .add => d + a
  | .sub => d - a

/-- 25-bit wrapping hardware pre-adder output. -/
def preAddWrap (mode : PreAddMode) (d a : Int) : Int :=
  wrapSigned W_AD (preAddExact mode d a)

/-- 25-bit saturating hardware pre-adder output. -/
def preAddSat (mode : PreAddMode) (d a : Int) : Int :=
  satSigned W_AD (preAddExact mode d a)

/-- Guard-bit theorem: any two 24-bit signed inputs `(d, a)` never overflow the
    25-bit DSP48E1 pre-adder in either `D + A` or `D - A` mode. -/
theorem preAdd_noOverflow_of_24bit (mode : PreAddMode) {d a : Int}
    (hd : InSignedRange 24 d) (ha : InSignedRange 24 a) :
    InSignedRange W_AD (preAddExact mode d a) := by
  unfold InSignedRange sMin sMax W_AD at *
  cases mode <;> simp only [preAddExact] <;> omega

theorem preAddWrap_eq_exact_of_24bit (mode : PreAddMode) {d a : Int}
    (hd : InSignedRange 24 d) (ha : InSignedRange 24 a) :
    preAddWrap mode d a = preAddExact mode d a :=
  wrapSigned_eq_self_of_inRange (by decide : 1 ≤ W_AD) (preAdd_noOverflow_of_24bit mode hd ha)

theorem preAddSat_eq_exact_of_24bit (mode : PreAddMode) {d a : Int}
    (hd : InSignedRange 24 d) (ha : InSignedRange 24 a) :
    preAddSat mode d a = preAddExact mode d a :=
  satSigned_eq_self_of_inRange (preAdd_noOverflow_of_24bit mode hd ha)

/-- Tight magnitude bound on any 25×18 signed product:
    `ad ∈ [-2^24, 2^24 - 1]` and `b ∈ [-2^17, 2^17 - 1]` imply `|ad * b| ≤ 2^41`. -/
theorem mul25x18_abs_le_pow41 {ad b : Int}
    (had : InSignedRange W_AD ad) (hb : InSignedRange W_B b) :
    -((2 ^ 41 : Nat) : Int) ≤ ad * b ∧ ad * b ≤ ((2 ^ 41 : Nat) : Int) := by
  unfold InSignedRange sMin sMax W_AD at had
  unfold InSignedRange sMin sMax W_B at hb
  have had_lo : -(16777216 : Int) ≤ ad := had.1
  have had_hi : ad ≤ (16777215 : Int) := had.2
  have hb_lo : -(131072 : Int) ≤ b := hb.1
  have hb_hi : b ≤ (131071 : Int) := hb.2
  have h41 : ((2 ^ 41 : Nat) : Int) = 2199023255552 := by decide
  rw [h41]
  by_cases hbn : 0 ≤ b
  · have h1 : -(16777216 : Int) * b ≤ ad * b := Int.mul_le_mul_of_nonneg_right had_lo hbn
    have h2 : ad * b ≤ (16777215 : Int) * b := Int.mul_le_mul_of_nonneg_right had_hi hbn
    have h3 : -(2199023255552 : Int) ≤ -(16777216 : Int) * b := by omega
    have h4 : (16777215 : Int) * b ≤ (2199023255552 : Int) := by omega
    omega
  · have hbn' : 0 ≤ -b := by omega
    have h1 : -(16777216 : Int) * (-b) ≤ ad * (-b) := Int.mul_le_mul_of_nonneg_right had_lo hbn'
    have h2 : ad * (-b) ≤ (16777215 : Int) * (-b) := Int.mul_le_mul_of_nonneg_right had_hi hbn'
    have hneg : ad * (-b) = -(ad * b) := Int.mul_neg ad b
    have h3 : -(16777216 : Int) * (-b) = 16777216 * b := by omega
    have h4 : (16777215 : Int) * (-b) = -(16777215 * b) := by omega
    omega

/-- Any 25×18 signed product fits strictly inside the 43-bit `M` register. -/
theorem mul25x18_inRange43 {ad b : Int}
    (had : InSignedRange W_AD ad) (hb : InSignedRange W_B b) :
    InSignedRange W_M (ad * b) := by
  have h := mul25x18_abs_le_pow41 had hb
  unfold InSignedRange sMin sMax W_M
  omega

/-- Any 25×18 signed product fits inside the 48-bit `P` accumulator with 5+ guard bits. -/
theorem mul25x18_inRange48 {ad b : Int}
    (had : InSignedRange W_AD ad) (hb : InSignedRange W_B b) :
    InSignedRange W_P (ad * b) := by
  have h := mul25x18_abs_le_pow41 had hb
  unfold InSignedRange sMin sMax W_P
  omega

theorem mul25x18_wrap43_eq_exact {ad b : Int}
    (had : InSignedRange W_AD ad) (hb : InSignedRange W_B b) :
    wrapSigned W_M (ad * b) = ad * b :=
  wrapSigned_eq_self_of_inRange (by decide : 1 ≤ W_M) (mul25x18_inRange43 had hb)

theorem mul25x18_wrap48_eq_exact {ad b : Int}
    (had : InSignedRange W_AD ad) (hb : InSignedRange W_B b) :
    wrapSigned W_P (ad * b) = ad * b :=
  wrapSigned_eq_self_of_inRange (by decide : 1 ≤ W_P) (mul25x18_inRange48 had hb)

/-! ============================================================================
    PART 3: 48-BIT POST-ADDER / MAC SATURATION & 63-TAP HEADROOM BOUNDS
    ============================================================================ -/

/-- Exact combinational MAC specification `(D ± A) * B + C`. -/
def macCombExact (mode : PreAddMode) (d a b c : Int) : Int :=
  preAddExact mode d a * b + c

/-- Wrapping hardware combinational MAC (25-bit wrap pre-add, 48-bit wrap post-add). -/
def macCombWrap (mode : PreAddMode) (d a b c : Int) : Int :=
  wrapSigned W_P (preAddWrap mode d a * b + c)

/-- Saturating hardware combinational MAC (25-bit sat pre-add, 48-bit sat post-add). -/
def macCombSat (mode : PreAddMode) (d a b c : Int) : Int :=
  satSigned W_P (preAddSat mode d a * b + c)

/-- Safe headroom predicate for the 48-bit `C` addend: leaves `2^41` headroom on
    both ends of `[-2^47, 2^47 - 1]` so adding any 25×18 product never overflows. -/
def SafeHeadroomC (c : Int) : Prop :=
  sMin W_P + ((2 ^ 41 : Nat) : Int) ≤ c ∧ c ≤ sMax W_P - ((2 ^ 41 : Nat) : Int)

theorem macCombExact_inRange48_of_headroom (mode : PreAddMode) {d a b c : Int}
    (hd : InSignedRange 24 d) (ha : InSignedRange 24 a)
    (hb : InSignedRange W_B b) (hc : SafeHeadroomC c) :
    InSignedRange W_P (macCombExact mode d a b c) := by
  have had : InSignedRange W_AD (preAddExact mode d a) := preAdd_noOverflow_of_24bit mode hd ha
  have hm := mul25x18_abs_le_pow41 had hb
  unfold macCombExact InSignedRange SafeHeadroomC at *
  omega

theorem macCombWrap_eq_exact_of_headroom (mode : PreAddMode) {d a b c : Int}
    (hd : InSignedRange 24 d) (ha : InSignedRange 24 a)
    (hb : InSignedRange W_B b) (hc : SafeHeadroomC c) :
    macCombWrap mode d a b c = macCombExact mode d a b c := by
  unfold macCombWrap
  rw [preAddWrap_eq_exact_of_24bit mode hd ha]
  exact wrapSigned_eq_self_of_inRange (by decide : 1 ≤ W_P)
    (macCombExact_inRange48_of_headroom mode hd ha hb hc)

theorem macCombSat_eq_exact_of_headroom (mode : PreAddMode) {d a b c : Int}
    (hd : InSignedRange 24 d) (ha : InSignedRange 24 a)
    (hb : InSignedRange W_B b) (hc : SafeHeadroomC c) :
    macCombSat mode d a b c = macCombExact mode d a b c := by
  unfold macCombSat
  rw [preAddSat_eq_exact_of_24bit mode hd ha]
  exact satSigned_eq_self_of_inRange
    (macCombExact_inRange48_of_headroom mode hd ha hb hc)

theorem macCombSat_always_inRange48 (mode : PreAddMode) (d a b c : Int) :
    InSignedRange W_P (macCombSat mode d a b c) :=
  satSigned_inRange W_P _

/-- Single MAC tap record `(mode, d, a, b)`. -/
structure MacTap where
  mode : PreAddMode
  d    : Int
  a    : Int
  b    : Int
  deriving DecidableEq, Repr

/-- Valid tap predicate: 24-bit `d`, 24-bit `a` (pre-adder guard bit), 18-bit `b`. -/
def ValidTap (t : MacTap) : Prop :=
  InSignedRange 24 t.d ∧ InSignedRange 24 t.a ∧ InSignedRange W_B t.b

/-- Exact mathematical sum of `(d_i ± a_i) * b_i` over a list of taps. -/
def macAccumExact (init : Int) : List MacTap → Int
  | []      => init
  | t :: ts => macAccumExact (init + preAddExact t.mode t.d t.a * t.b) ts

/-- Saturating 48-bit hardware MAC accumulation over a list of taps. -/
def macAccumSat (init : Int) : List MacTap → Int
  | []      => init
  | t :: ts => macAccumSat (satSigned W_P (init + preAddSat t.mode t.d t.a * t.b)) ts

/-- Wrapping 48-bit hardware MAC accumulation over a list of taps. -/
def macAccumWrap (init : Int) : List MacTap → Int
  | []      => init
  | t :: ts => macAccumWrap (wrapSigned W_P (init + preAddWrap t.mode t.d t.a * t.b)) ts

/-- Tight linear magnitude growth bound for `macAccumExact`:
    each valid tap changes the accumulator by at most `2^41`. -/
theorem macAccumExact_bound (init : Int) (ts : List MacTap)
    (hvalid : ∀ t ∈ ts, ValidTap t) :
    init - (ts.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ macAccumExact init ts ∧
    macAccumExact init ts ≤ init + (ts.length : Int) * ((2 ^ 41 : Nat) : Int) := by
  induction ts generalizing init with
  | nil =>
    simp [macAccumExact]
  | cons t rest ih =>
    have ht : ValidTap t := hvalid t (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, ValidTap u := fun u hu => hvalid u (List.mem_cons_of_mem _ hu)
    have had : InSignedRange W_AD (preAddExact t.mode t.d t.a) :=
      preAdd_noOverflow_of_24bit t.mode ht.1 ht.2.1
    have hm := mul25x18_abs_le_pow41 had ht.2.2
    have hih := ih (init + preAddExact t.mode t.d t.a * t.b) hrest
    simp only [macAccumExact, List.length_cons]
    have hlen : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hlen]
    have hdist : ((rest.length : Int) + 1) * ((2 ^ 41 : Nat) : Int) =
        (rest.length : Int) * ((2 ^ 41 : Nat) : Int) + ((2 ^ 41 : Nat) : Int) := by
      omega
    omega

/-- Auxiliary invariant: if `|init| + ts.length * 2^41 ≤ 63 * 2^41`, then
    saturating accumulation equals exact accumulation at every step. -/
private theorem macAccumSat_eq_exact_aux (init : Int) (ts : List MacTap)
    (hvalid : ∀ t ∈ ts, ValidTap t)
    (hlo : -((63 - ts.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) ≤ init)
    (hhi : init ≤ ((63 - ts.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int))
    (hlen : ts.length ≤ 63) :
    macAccumSat init ts = macAccumExact init ts := by
  induction ts generalizing init with
  | nil =>
    rfl
  | cons t rest ih =>
    have ht : ValidTap t := hvalid t (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, ValidTap u := fun u hu => hvalid u (List.mem_cons_of_mem _ hu)
    have hpre : preAddSat t.mode t.d t.a = preAddExact t.mode t.d t.a :=
      preAddSat_eq_exact_of_24bit t.mode ht.1 ht.2.1
    have had : InSignedRange W_AD (preAddExact t.mode t.d t.a) :=
      preAdd_noOverflow_of_24bit t.mode ht.1 ht.2.1
    have hm := mul25x18_abs_le_pow41 had ht.2.2
    have hrest_le : rest.length ≤ 63 := by simp at hlen; omega
    have hstep_in : InSignedRange W_P (init + preAddExact t.mode t.d t.a * t.b) := by
      unfold InSignedRange sMin sMax W_P
      have h63 : ((63 - rest.length : Nat) : Int) ≤ 63 := by omega
      have hmul_hi : ((63 - rest.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) ≤
          63 * ((2 ^ 41 : Nat) : Int) := Int.mul_le_mul_of_nonneg_right h63 (by decide)
      simp only [List.length_cons] at hlo hhi hlen
      have hEq : ((63 - rest.length : Nat) : Int) = ((63 - (rest.length + 1) : Nat) : Int) + 1 := by
        omega
      have hnext_lo : -((63 - rest.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) ≤
          init + preAddExact t.mode t.d t.a * t.b := by rw [hEq]; omega
      have hnext_hi : init + preAddExact t.mode t.d t.a * t.b ≤
          ((63 - rest.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) := by rw [hEq]; omega
      omega
    have hsat : satSigned W_P (init + preAddSat t.mode t.d t.a * t.b) =
        init + preAddExact t.mode t.d t.a * t.b := by
      rw [hpre]
      exact satSigned_eq_self_of_inRange hstep_in
    simp only [macAccumSat, macAccumExact]
    rw [hsat]
    apply ih _ hrest _ _ hrest_le
    · simp only [List.length_cons] at hlo hlen
      have hEq : ((63 - rest.length : Nat) : Int) = ((63 - (rest.length + 1) : Nat) : Int) + 1 := by
        omega
      rw [hEq]; omega
    · simp only [List.length_cons] at hhi hlen
      have hEq : ((63 - rest.length : Nat) : Int) = ((63 - (rest.length + 1) : Nat) : Int) + 1 := by
        omega
      rw [hEq]; omega

/-- Auxiliary invariant for wrapping 48-bit accumulation up to 63 taps. -/
private theorem macAccumWrap_eq_exact_aux (init : Int) (ts : List MacTap)
    (hvalid : ∀ t ∈ ts, ValidTap t)
    (hlo : -((63 - ts.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) ≤ init)
    (hhi : init ≤ ((63 - ts.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int))
    (hlen : ts.length ≤ 63) :
    macAccumWrap init ts = macAccumExact init ts := by
  induction ts generalizing init with
  | nil =>
    rfl
  | cons t rest ih =>
    have ht : ValidTap t := hvalid t (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, ValidTap u := fun u hu => hvalid u (List.mem_cons_of_mem _ hu)
    have hpre : preAddWrap t.mode t.d t.a = preAddExact t.mode t.d t.a :=
      preAddWrap_eq_exact_of_24bit t.mode ht.1 ht.2.1
    have had : InSignedRange W_AD (preAddExact t.mode t.d t.a) :=
      preAdd_noOverflow_of_24bit t.mode ht.1 ht.2.1
    have hm := mul25x18_abs_le_pow41 had ht.2.2
    have hrest_le : rest.length ≤ 63 := by simp at hlen; omega
    have hstep_in : InSignedRange W_P (init + preAddExact t.mode t.d t.a * t.b) := by
      unfold InSignedRange sMin sMax W_P
      have h63 : ((63 - rest.length : Nat) : Int) ≤ 63 := by omega
      have hmul_hi : ((63 - rest.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) ≤
          63 * ((2 ^ 41 : Nat) : Int) := Int.mul_le_mul_of_nonneg_right h63 (by decide)
      simp only [List.length_cons] at hlo hhi hlen
      have hEq : ((63 - rest.length : Nat) : Int) = ((63 - (rest.length + 1) : Nat) : Int) + 1 := by
        omega
      have hnext_lo : -((63 - rest.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) ≤
          init + preAddExact t.mode t.d t.a * t.b := by rw [hEq]; omega
      have hnext_hi : init + preAddExact t.mode t.d t.a * t.b ≤
          ((63 - rest.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) := by rw [hEq]; omega
      omega
    have hwrap : wrapSigned W_P (init + preAddWrap t.mode t.d t.a * t.b) =
        init + preAddExact t.mode t.d t.a * t.b := by
      rw [hpre]
      exact wrapSigned_eq_self_of_inRange (by decide : 1 ≤ W_P) hstep_in
    simp only [macAccumWrap, macAccumExact]
    rw [hwrap]
    apply ih _ hrest _ _ hrest_le
    · simp only [List.length_cons] at hlo hlen
      have hEq : ((63 - rest.length : Nat) : Int) = ((63 - (rest.length + 1) : Nat) : Int) + 1 := by
        omega
      rw [hEq]; omega
    · simp only [List.length_cons] at hhi hlen
      have hEq : ((63 - rest.length : Nat) : Int) = ((63 - (rest.length + 1) : Nat) : Int) + 1 := by
        omega
      rw [hEq]; omega

/-- 63-Tap Full-Scale Overflow-Freedom Theorem:
    Any sequence of `≤ 63` valid DSP48E1 pre-add MAC taps starting from `0` stays
    strictly within 48-bit signed bounds (`63 * 2^41 = 138,538,465,099,776 < 2^47 - 1`). -/
theorem macAccum_63_taps_noOverflow (ts : List MacTap)
    (hvalid : ∀ t ∈ ts, ValidTap t) (hlen : ts.length ≤ 63) :
    InSignedRange W_P (macAccumExact 0 ts) := by
  have hb := macAccumExact_bound 0 ts hvalid
  have hle : (ts.length : Int) ≤ 63 := Int.ofNat_le.mpr hlen
  have hmul : (ts.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ 63 * ((2 ^ 41 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right hle (by decide)
  unfold InSignedRange sMin sMax W_P
  omega

/-- 63-Tap Saturating Accumulation Exactness Theorem. -/
theorem macAccum_63_taps_sat_eq_exact (ts : List MacTap)
    (hvalid : ∀ t ∈ ts, ValidTap t) (hlen : ts.length ≤ 63) :
    macAccumSat 0 ts = macAccumExact 0 ts := by
  apply macAccumSat_eq_exact_aux 0 ts hvalid _ _ hlen
  · have hnn : (0 : Int) ≤ ((63 - ts.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (by decide)
    omega
  · exact Int.mul_nonneg (Int.natCast_nonneg _) (by decide)

/-- 63-Tap Wrapping Accumulation Exactness Theorem. -/
theorem macAccum_63_taps_wrap_eq_exact (ts : List MacTap)
    (hvalid : ∀ t ∈ ts, ValidTap t) (hlen : ts.length ≤ 63) :
    macAccumWrap 0 ts = macAccumExact 0 ts := by
  apply macAccumWrap_eq_exact_aux 0 ts hvalid _ _ hlen
  · have hnn : (0 : Int) ≤ ((63 - ts.length : Nat) : Int) * ((2 ^ 41 : Nat) : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (by decide)
    omega
  · exact Int.mul_nonneg (Int.natCast_nonneg _) (by decide)

/-! ============================================================================
    PART 4: 4-STAGE PIPELINED DSP48E1 DATAPATH (A1/D/B1 -> AD/B2 -> M -> P)
    ============================================================================ -/

/-- DSP48E1 Z-mux post-adder mode: add external `C` register or accumulate `P`. -/
inductive PostAddMode where
  | addC : PostAddMode
  | accP : PostAddMode
  deriving DecidableEq, Repr

/-- Per-cycle DSP48E1 input bundle. -/
structure DspInput where
  rst      : Bool
  ce       : Bool
  preMode  : PreAddMode
  postMode : PostAddMode
  d        : Int
  a        : Int
  b        : Int
  c        : Int
  deriving DecidableEq, Repr

/-- 4-stage DSP48E1 pipeline register state (UG479 fully pipelined timing closure):
    - Stage 1: `dReg`, `a1Reg`, `b1Reg`, `c1Reg`, `pre1Reg`, `post1Reg`
    - Stage 2: `adReg`, `b2Reg`, `c2Reg`, `post2Reg`
    - Stage 3: `mReg`, `c3Reg`, `post3Reg`
    - Stage 4: `pReg` -/
structure DspState where
  dReg     : Int
  a1Reg    : Int
  b1Reg    : Int
  c1Reg    : Int
  pre1Reg  : PreAddMode
  post1Reg : PostAddMode
  adReg    : Int
  b2Reg    : Int
  c2Reg    : Int
  post2Reg : PostAddMode
  mReg     : Int
  c3Reg    : Int
  post3Reg : PostAddMode
  pReg     : Int
  deriving DecidableEq, Repr

/-- Synchronous reset state: all datapath registers cleared to `0`. -/
def DspState.zero : DspState :=
  { dReg     := 0
    a1Reg    := 0
    b1Reg    := 0
    c1Reg    := 0
    pre1Reg  := .add
    post1Reg := .addC
    adReg    := 0
    b2Reg    := 0
    c2Reg    := 0
    post2Reg := .addC
    mReg     := 0
    c3Reg    := 0
    post3Reg := .addC
    pReg     := 0 }

/-- Arithmetic policy parameterized over pre-adder and 48-bit post-adder functions. -/
structure ArithPolicy where
  preAdd  : PreAddMode → Int → Int → Int
  postAdd : Int → Int → Int

/-- Ideal exact unbounded integer arithmetic policy. -/
def policyExact : ArithPolicy :=
  { preAdd  := preAddExact
    postAdd := fun m z => m + z }

/-- Hardware two's-complement wrapping arithmetic policy (25-bit AD, 48-bit P). -/
def policyWrap : ArithPolicy :=
  { preAdd  := preAddWrap
    postAdd := fun m z => wrapSigned W_P (m + z) }

/-- Hardware saturating arithmetic policy (25-bit AD, 48-bit P). -/
def policySat : ArithPolicy :=
  { preAdd  := preAddSat
    postAdd := fun m z => satSigned W_P (m + z) }

/-- Single clock-edge transition of the 4-stage DSP48E1 pipeline under `pol`.
    Synchronous `rst` takes priority over `ce`; when `rst = false` and `ce = false`,
    all registers hold their values (AXI-Stream backpressure stall). -/
def dspStep (pol : ArithPolicy) (s : DspState) (inp : DspInput) : DspState :=
  if inp.rst then
    DspState.zero
  else if !inp.ce then
    s
  else
    let zVal := match s.post3Reg with
      | .addC => s.c3Reg
      | .accP => s.pReg
    { dReg     := inp.d
      a1Reg    := inp.a
      b1Reg    := inp.b
      c1Reg    := inp.c
      pre1Reg  := inp.preMode
      post1Reg := inp.postMode
      adReg    := pol.preAdd s.pre1Reg s.dReg s.a1Reg
      b2Reg    := s.b1Reg
      c2Reg    := s.c1Reg
      post2Reg := s.post1Reg
      mReg     := s.adReg * s.b2Reg
      c3Reg    := s.c2Reg
      post3Reg := s.post2Reg
      pReg     := pol.postAdd s.mReg zVal }

/-- Multi-cycle execution of a sequence of per-cycle inputs. -/
def runPipe (pol : ArithPolicy) (s : DspState) : List DspInput → DspState
  | []        => s
  | inp :: xs => runPipe pol (dspStep pol s inp) xs

/-- Filter out pure backpressure stall cycles (`rst = false ∧ ce = false`). -/
def dropStalls : List DspInput → List DspInput
  | []        => []
  | inp :: xs =>
    if !inp.rst && !inp.ce then dropStalls xs
    else inp :: dropStalls xs

theorem dspStep_rst_clears (pol : ArithPolicy) (s : DspState) (inp : DspInput)
    (hrst : inp.rst = true) :
    dspStep pol s inp = DspState.zero := by
  unfold dspStep
  simp [hrst]

theorem dspStep_stall_invariant (pol : ArithPolicy) (s : DspState) (inp : DspInput)
    (hrst : inp.rst = false) (hce : inp.ce = false) :
    dspStep pol s inp = s := by
  unfold dspStep
  simp [hrst, hce]

theorem runPipe_append (pol : ArithPolicy) (s : DspState) (xs ys : List DspInput) :
    runPipe pol s (xs ++ ys) = runPipe pol (runPipe pol s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih => exact ih (dspStep pol s x)

/-- AXI-Stream Stall Transparency Theorem:
    Inserting any number of backpressure stall cycles (`rst = false, ce = false`)
    anywhere in an input stream produces the exact same final pipeline state. -/
theorem runPipe_dropStalls (pol : ArithPolicy) (s : DspState) (xs : List DspInput) :
    runPipe pol s (dropStalls xs) = runPipe pol s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    unfold dropStalls
    by_cases hstall : (!x.rst && !x.ce) = true
    · simp [hstall]
      have hrst : x.rst = false := by cases hx : x.rst <;> simp [hx] at hstall; rfl
      have hce : x.ce = false := by cases hc : x.ce <;> simp [hrst, hc] at hstall; rfl
      simp only [runPipe]
      rw [dspStep_stall_invariant pol s x hrst hce]
      exact ih s
    · simp [hstall]
      exact ih (dspStep pol s x)

/-- 4-Stage Pipeline Latency Soundness (Exact Policy):
    Feeding an active `addC` sample `x0` followed by 3 active cycles produces
    `pReg = (x0.d ± x0.a) * x0.b + x0.c` on cycle 4, independent of prior state `s`
    and independent of the subsequent 3 samples `x1, x2, x3`. -/
theorem dspPipe_4cycle_latency_exact (s : DspState) (x0 x1 x2 x3 : DspInput)
    (hr0 : x0.rst = false) (hc0 : x0.ce = true) (hm0 : x0.postMode = .addC)
    (hr1 : x1.rst = false) (hc1 : x1.ce = true)
    (hr2 : x2.rst = false) (hc2 : x2.ce = true)
    (hr3 : x3.rst = false) (hc3 : x3.ce = true) :
    (runPipe policyExact s [x0, x1, x2, x3]).pReg =
      macCombExact x0.preMode x0.d x0.a x0.b x0.c := by
  simp [runPipe, dspStep, policyExact, macCombExact,
        hr0, hc0, hm0, hr1, hc1, hr2, hc2, hr3, hc3]

/-- 4-Stage Pipeline Latency Soundness (Saturating Policy under Headroom Bounds). -/
theorem dspPipe_4cycle_latency_sat_eq_exact (s : DspState) (x0 x1 x2 x3 : DspInput)
    (hr0 : x0.rst = false) (hc0 : x0.ce = true) (hm0 : x0.postMode = .addC)
    (hr1 : x1.rst = false) (hc1 : x1.ce = true)
    (hr2 : x2.rst = false) (hc2 : x2.ce = true)
    (hr3 : x3.rst = false) (hc3 : x3.ce = true)
    (hd : InSignedRange 24 x0.d) (ha : InSignedRange 24 x0.a)
    (hb : InSignedRange W_B x0.b) (hc : SafeHeadroomC x0.c) :
    (runPipe policySat s [x0, x1, x2, x3]).pReg =
      macCombExact x0.preMode x0.d x0.a x0.b x0.c := by
  have hsat : (runPipe policySat s [x0, x1, x2, x3]).pReg =
      macCombSat x0.preMode x0.d x0.a x0.b x0.c := by
    simp [runPipe, dspStep, policySat, macCombSat,
          hr0, hc0, hm0, hr1, hc1, hr2, hc2, hr3, hc3]
  rw [hsat]
  exact macCombSat_eq_exact_of_headroom x0.preMode hd ha hb hc

/-- 4-Stage Pipeline Latency Soundness (Wrapping Policy under Headroom Bounds). -/
theorem dspPipe_4cycle_latency_wrap_eq_exact (s : DspState) (x0 x1 x2 x3 : DspInput)
    (hr0 : x0.rst = false) (hc0 : x0.ce = true) (hm0 : x0.postMode = .addC)
    (hr1 : x1.rst = false) (hc1 : x1.ce = true)
    (hr2 : x2.rst = false) (hc2 : x2.ce = true)
    (hr3 : x3.rst = false) (hc3 : x3.ce = true)
    (hd : InSignedRange 24 x0.d) (ha : InSignedRange 24 x0.a)
    (hb : InSignedRange W_B x0.b) (hc : SafeHeadroomC x0.c) :
    (runPipe policyWrap s [x0, x1, x2, x3]).pReg =
      macCombExact x0.preMode x0.d x0.a x0.b x0.c := by
  have hwrap : (runPipe policyWrap s [x0, x1, x2, x3]).pReg =
      macCombWrap x0.preMode x0.d x0.a x0.b x0.c := by
    simp [runPipe, dspStep, policyWrap, macCombWrap,
          hr0, hc0, hm0, hr1, hc1, hr2, hc2, hr3, hc3]
  rw [hwrap]
  exact macCombWrap_eq_exact_of_headroom x0.preMode hd ha hb hc

/-- Pipeline Output Range Invariant for `policySat`:
    `adReg` stays in 25-bit signed range and `pReg` stays in 48-bit signed range. -/
def SatPipeInvariant (s : DspState) : Prop :=
  InSignedRange W_AD s.adReg ∧ InSignedRange W_P s.pReg

theorem satPipeInvariant_zero : SatPipeInvariant DspState.zero := by
  simp [SatPipeInvariant, DspState.zero, InSignedRange, sMin, sMax, W_AD, W_P]

theorem dspStep_sat_preserves_invariant (s : DspState) (inp : DspInput)
    (hs : SatPipeInvariant s) :
    SatPipeInvariant (dspStep policySat s inp) := by
  unfold dspStep
  by_cases hrst : inp.rst = true
  · simp [hrst]
    exact satPipeInvariant_zero
  · simp [hrst]
    by_cases hce : inp.ce = false
    · simp [hce]
      exact hs
    · simp [hce]
      unfold SatPipeInvariant policySat preAddSat
      exact ⟨satSigned_inRange W_AD _, satSigned_inRange W_P _⟩

theorem runPipe_sat_preserves_invariant (s : DspState) (xs : List DspInput)
    (hs : SatPipeInvariant s) :
    SatPipeInvariant (runPipe policySat s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x rest ih =>
    exact ih (dspStep policySat s x) (dspStep_sat_preserves_invariant s x hs)

/-- Helper: convert a `MacTap` into an active accumulate-mode `DspInput`. -/
def tapToAccInput (t : MacTap) : DspInput :=
  { rst      := false
    ce       := true
    preMode  := t.mode
    postMode := .accP
    d        := t.d
    a        := t.a
    b        := t.b
    c        := 0 }

/-- Zero-valued active flush cycle in accumulate mode (adds `0` to `pReg`). -/
def accFlushInput : DspInput :=
  { rst      := false
    ce       := true
    preMode  := .add
    postMode := .accP
    d        := 0
    a        := 0
    b        := 0
    c        := 0 }

/-- Streaming Accumulate Pipeline Equivalence (Exact Policy):
    Feeding `ts.map tapToAccInput ++ [accFlushInput, accFlushInput, accFlushInput]`
    from a clean zero state computes `macAccumExact 0 ts`. -/
private theorem runPipe_acc_step_exact (s : DspState) (ts : List MacTap)
    (hp1 : s.post1Reg = .accP) (hp2 : s.post2Reg = .accP) (hp3 : s.post3Reg = .accP) :
    (runPipe policyExact s (ts.map tapToAccInput ++ [accFlushInput, accFlushInput, accFlushInput])).pReg =
      macAccumExact (s.pReg + s.mReg + s.adReg * s.b2Reg + preAddExact s.pre1Reg s.dReg s.a1Reg * s.b1Reg) ts := by
  induction ts generalizing s with
  | nil =>
    simp [runPipe, dspStep, policyExact, accFlushInput, macAccumExact, hp1, hp2, hp3]
    omega
  | cons t rest ih =>
    simp only [List.map_cons, List.cons_append, runPipe]
    let s1 := dspStep policyExact s (tapToAccInput t)
    have hp1' : s1.post1Reg = .accP := by
      simp [s1, dspStep, tapToAccInput]
    have hp2' : s1.post2Reg = .accP := by
      simp [s1, dspStep, tapToAccInput, hp1]
    have hp3' : s1.post3Reg = .accP := by
      simp [s1, dspStep, tapToAccInput, hp2]
    have hih := ih s1 hp1' hp2' hp3'
    rw [hih]
    simp [s1, dspStep, policyExact, tapToAccInput, macAccumExact, hp3]
    congr 1
    omega

/-- Initial state ready for streaming accumulate mode (all data regs 0, postMode = accP). -/
def DspState.zeroAcc : DspState :=
  { DspState.zero with post1Reg := .accP, post2Reg := .accP, post3Reg := .accP }

theorem dspPipe_accum_stream_exact (ts : List MacTap) :
    (runPipe policyExact DspState.zeroAcc
      (ts.map tapToAccInput ++ [accFlushInput, accFlushInput, accFlushInput])).pReg =
      macAccumExact 0 ts := by
  have h := runPipe_acc_step_exact DspState.zeroAcc ts rfl rfl rfl
  rw [h]
  simp [DspState.zeroAcc, DspState.zero, preAddExact]

/-! ============================================================================
    PART 5: CONCRETE NEGATIVE-CONTROL REFUTATION THEOREMS (¬ ...)
    ============================================================================ -/

/-- Negative Control 1 (25-Bit Pre-Adder Overflow Refutation):
    Without the 24-bit guard bit, full 25-bit inputs `D = sMax 25`, `A = 1`
    overflow the 25-bit wrapping pre-adder (`wrapSigned 25 (2^24) = -2^24 ≠ 2^24`). -/
theorem neg_ctrl_preadd_25bit_overflows :
    ¬ (preAddWrap .add (sMax W_D) 1 = preAddExact .add (sMax W_D) 1) := by
  decide

/-- Negative Control 2 (48-Bit Wrap Sign-Flip Refutation):
    Wrapping on positive 48-bit overflow (`sMax 48 + 1`) flips the sign to `-2^47 < 0`,
    refuting sign preservation for wrapping arithmetic (whereas `satSigned` stays `sMax 48 > 0`). -/
theorem neg_ctrl_wrap48_overflow_flips_sign :
    ¬ ((0 : Int) ≤ wrapSigned W_P (sMax W_P + 1)) := by
  decide

/-- Negative Control 3 (Tightness of 63-Tap Bound — 64 Taps Overflow 48 Bits):
    Accumulating 64 full-scale 25×18 products `(-2^24) * (-2^17) = +2^41` produces
    `64 * 2^41 = 2^47 > sMax 48 = 2^47 - 1`, refuting 48-bit overflow-freedom at `k = 64`. -/
theorem neg_ctrl_64_taps_overflows_48bit :
    ¬ InSignedRange W_P (64 * ((2 ^ 41 : Nat) : Int)) := by
  unfold InSignedRange sMin sMax W_P
  omega

/-- Buggy DSP48E1 step that omits `c2Reg`/`c3Reg` alignment (uses live `inp.c` in stage 4). -/
def buggyUnalignedCStep (s : DspState) (inp : DspInput) : DspState :=
  if inp.rst then
    DspState.zero
  else if !inp.ce then
    s
  else
    { dReg     := inp.d
      a1Reg    := inp.a
      b1Reg    := inp.b
      c1Reg    := inp.c
      pre1Reg  := inp.preMode
      post1Reg := inp.postMode
      adReg    := preAddExact s.pre1Reg s.dReg s.a1Reg
      b2Reg    := s.b1Reg
      c2Reg    := s.c1Reg
      post2Reg := s.post1Reg
      mReg     := s.adReg * s.b2Reg
      c3Reg    := s.c2Reg
      post3Reg := s.post2Reg
      pReg     := s.mReg + inp.c }

/-- Negative Control 4 (Unaligned C-Register Pipeline Refutation):
    Omitting the 3-stage `C` pipeline delay causes cycle-0's `C = 1000` to be lost and
    replaced by cycle-3's `C = 7`, refuting 4-cycle MAC equivalence. -/
theorem neg_ctrl_unaligned_c_pipeline_fails :
    let x0 : DspInput := ⟨false, true, .add, .addC, 10, 5, 2, 1000⟩
    let x1 : DspInput := ⟨false, true, .add, .addC, 0, 0, 0, 0⟩
    let x2 : DspInput := ⟨false, true, .add, .addC, 0, 0, 0, 0⟩
    let x3 : DspInput := ⟨false, true, .add, .addC, 0, 0, 0, 7⟩
    let s4 := buggyUnalignedCStep (buggyUnalignedCStep (buggyUnalignedCStep
                (buggyUnalignedCStep DspState.zero x0) x1) x2) x3
    ¬ (s4.pReg = macCombExact .add 10 5 2 1000) := by
  decide

/-- Buggy DSP48E1 step that ignores `ce = false` during AXI-Stream backpressure. -/
def buggyIgnoreCeStep (s : DspState) (inp : DspInput) : DspState :=
  if inp.rst then
    DspState.zero
  else
    { s with dReg := inp.d, a1Reg := inp.a, b1Reg := inp.b, c1Reg := inp.c }

/-- Negative Control 5 (Ignored Clock-Enable Backpressure Refutation):
    A pipeline that ignores `ce = false` overwrites input registers during a stall,
    refuting stall invariance. -/
theorem neg_ctrl_ignored_ce_corrupts_state :
    let stallInp : DspInput := ⟨false, false, .add, .addC, 42, 99, 7, 123⟩
    ¬ (buggyIgnoreCeStep DspState.zero stallInp = DspState.zero) := by
  decide

/-- Negative Control 6 (19-Bit B-Port Width Breach Refutation):
    Feeding `b = 2^17` (one above `sMax 18`) wraps to `-2^17` in the 18-bit B port,
    refuting exactness. -/
theorem neg_ctrl_19bit_b_wraps_incorrectly :
    ¬ (wrapSigned W_B ((2 ^ 17 : Nat) : Int) = ((2 ^ 17 : Nat) : Int)) := by
  decide

/-! ============================================================================
    PART 6: EXECUTABLE HARDWARE TEST-VECTOR WITNESSES (`rfl` / `decide`)
    ============================================================================ -/

/-- Witness 1: 4-stage saturating pipeline computes `(100 + 25) * 40 + 1000 = 6000`. -/
theorem witness_4stage_preadd_mac_positive :
    let x0 : DspInput := ⟨false, true, .add, .addC, 100, 25, 40, 1000⟩
    let nop : DspInput := ⟨false, true, .add, .addC, 0, 0, 0, 0⟩
    (runPipe policySat DspState.zero [x0, nop, nop, nop]).pReg = 6000 := by
  rfl

/-- Witness 2: 4-stage pipeline in pre-subtract mode computes `(50 - 200) * (-30) + (-500) = 4000`. -/
theorem witness_4stage_presub_mac_negative :
    let x0 : DspInput := ⟨false, true, .sub, .addC, 50, 200, -30, -500⟩
    let nop : DspInput := ⟨false, true, .add, .addC, 0, 0, 0, 0⟩
    (runPipe policySat DspState.zero [x0, nop, nop, nop]).pReg = 4000 := by
  rfl

/-- Witness 3: Positive 48-bit overflow clamps cleanly to `sMax 48` and raises overflow flag. -/
theorem witness_sat_clamp_high_and_flag :
    macCombSat .add 10 5 2 (sMax W_P) = sMax W_P ∧
    overflowFlag W_P (macCombExact .add 10 5 2 (sMax W_P)) = true := by
  decide

/-- Witness 4: Negative 48-bit underflow clamps cleanly to `sMin 48` and raises overflow flag. -/
theorem witness_sat_clamp_low_and_flag :
    macCombSat .add (-10) (-5) 2 (sMin W_P) = sMin W_P ∧
    overflowFlag W_P (macCombExact .add (-10) (-5) 2 (sMin W_P)) = true := by
  decide

/-- Witness 5: Interleaving 2 AXI-Stream stall cycles (`ce = false`) inside the 4-stage
    pipeline preserves the exact `(100 + 25) * 40 + 1000 = 6000` result. -/
theorem witness_4stage_pipeline_with_stalls :
    let x0    : DspInput := ⟨false, true,  .add, .addC, 100, 25, 40, 1000⟩
    let nop   : DspInput := ⟨false, true,  .add, .addC, 0, 0, 0, 0⟩
    let stall : DspInput := ⟨false, false, .add, .addC, 999, 888, 777, 666⟩
    (runPipe policySat DspState.zero [x0, stall, nop, stall, nop, nop]).pReg = 6000 := by
  rfl

/-- Witness 6: 3-tap symmetric FIR filter accumulation through 4-stage pipeline:
    `(10+20)*3 + (5+15)*(-2) + (100-40)*5 = 90 - 40 + 300 = 350`. -/
theorem witness_3tap_fir_accum_pipeline :
    let taps : List MacTap :=
      [ ⟨.add, 10, 20, 3⟩
      , ⟨.add, 5, 15, -2⟩
      , ⟨.sub, 100, 40, 5⟩ ]
    (runPipe policySat DspState.zeroAcc
      (taps.map tapToAccInput ++ [accFlushInput, accFlushInput, accFlushInput])).pReg = 350 := by
  rfl

/-- Witness 7: Synchronous reset (`rst = true`) clears state even when `ce = false`. -/
theorem witness_sync_reset_priority :
    let dirty : DspState := { DspState.zero with pReg := 123456, adReg := -77, mReg := 888 }
    let rstInp : DspInput := ⟨true, false, .add, .addC, 1, 2, 3, 4⟩
    dspStep policySat dirty rstInp = DspState.zero := by
  rfl

/-- Witness 8: 63 full-scale 25×18 taps fit strictly below `sMax 48`. -/
theorem witness_63_taps_headroom_exact :
    63 * ((2 ^ 41 : Nat) : Int) ≤ sMax W_P := by
  decide

/-! ============================================================================
    PART 7: MASTER SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- Master Soundness Theorem for Wave 89 (`w89_lean_14_fpga_dsp48_mac`):
    Unifies:
      (1) 25-bit pre-adder 24-bit guard-bit overflow freedom & exactness;
      (2) 25×18 signed multiplier `[-2^41, 2^41]` bound & 43/48-bit exactness;
      (3) 48-bit MAC saturation range, monotonicity, headroom exactness, and
          overflow-flag iff-saturation-differs equivalence;
      (4) Tight 63-tap full-scale accumulation overflow-freedom and exactness
          under both saturating and wrapping 48-bit hardware policies;
      (5) 4-stage DSP48E1 pipeline synchronous reset, stall invariance, stall
          transparency, invariant preservation, 4-cycle exact latency, and
          streaming multi-tap accumulation equivalence. -/
theorem openxc7_dsp48e1_preadd_mac_master_soundness :
    (∀ (mode : PreAddMode) (d a : Int),
        InSignedRange 24 d → InSignedRange 24 a →
        InSignedRange W_AD (preAddExact mode d a) ∧
        preAddWrap mode d a = preAddExact mode d a ∧
        preAddSat mode d a = preAddExact mode d a) ∧
    (∀ (ad b : Int),
        InSignedRange W_AD ad → InSignedRange W_B b →
        InSignedRange W_M (ad * b) ∧
        wrapSigned W_M (ad * b) = ad * b ∧
        wrapSigned W_P (ad * b) = ad * b) ∧
    (∀ (mode : PreAddMode) (d a b c : Int),
        InSignedRange W_P (macCombSat mode d a b c) ∧
        (overflowFlag W_P (macCombExact mode d a b c) = true ↔
          satSigned W_P (macCombExact mode d a b c) ≠ macCombExact mode d a b c)) ∧
    (∀ (ts : List MacTap),
        (∀ t ∈ ts, ValidTap t) → ts.length ≤ 63 →
        InSignedRange W_P (macAccumExact 0 ts) ∧
        macAccumSat 0 ts = macAccumExact 0 ts ∧
        macAccumWrap 0 ts = macAccumExact 0 ts) ∧
    (∀ (pol : ArithPolicy) (s : DspState) (xs : List DspInput),
        runPipe pol s (dropStalls xs) = runPipe pol s xs) ∧
    (∀ (s : DspState) (x0 x1 x2 x3 : DspInput),
        x0.rst = false → x0.ce = true → x0.postMode = .addC →
        x1.rst = false → x1.ce = true →
        x2.rst = false → x2.ce = true →
        x3.rst = false → x3.ce = true →
        InSignedRange 24 x0.d → InSignedRange 24 x0.a →
        InSignedRange W_B x0.b → SafeHeadroomC x0.c →
        (runPipe policySat s [x0, x1, x2, x3]).pReg =
          macCombExact x0.preMode x0.d x0.a x0.b x0.c ∧
        (runPipe policyWrap s [x0, x1, x2, x3]).pReg =
          macCombExact x0.preMode x0.d x0.a x0.b x0.c) ∧
    (∀ (ts : List MacTap),
        (runPipe policyExact DspState.zeroAcc
          (ts.map tapToAccInput ++ [accFlushInput, accFlushInput, accFlushInput])).pReg =
          macAccumExact 0 ts) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mode d a hd ha
    exact ⟨preAdd_noOverflow_of_24bit mode hd ha,
           preAddWrap_eq_exact_of_24bit mode hd ha,
           preAddSat_eq_exact_of_24bit mode hd ha⟩
  · intro ad b had hb
    exact ⟨mul25x18_inRange43 had hb,
           mul25x18_wrap43_eq_exact had hb,
           mul25x18_wrap48_eq_exact had hb⟩
  · intro mode d a b c
    exact ⟨macCombSat_always_inRange48 mode d a b c,
           overflowFlag_eq_true_iff_sat_ne W_P (macCombExact mode d a b c)⟩
  · intro ts hvalid hlen
    exact ⟨macAccum_63_taps_noOverflow ts hvalid hlen,
           macAccum_63_taps_sat_eq_exact ts hvalid hlen,
           macAccum_63_taps_wrap_eq_exact ts hvalid hlen⟩
  · exact runPipe_dropStalls
  · intro s x0 x1 x2 x3 hr0 hc0 hm0 hr1 hc1 hr2 hc2 hr3 hc3 hd ha hb hc
    exact ⟨dspPipe_4cycle_latency_sat_eq_exact s x0 x1 x2 x3
             hr0 hc0 hm0 hr1 hc1 hr2 hc2 hr3 hc3 hd ha hb hc,
           dspPipe_4cycle_latency_wrap_eq_exact s x0 x1 x2 x3
             hr0 hc0 hm0 hr1 hc1 hr2 hc2 hr3 hc3 hd ha hb hc⟩
  · exact dspPipe_accum_stream_exact

end ZedVerify.OpenXc7Dsp48e1PreAddMacSound

#print axioms ZedVerify.OpenXc7Dsp48e1PreAddMacSound.openxc7_dsp48e1_preadd_mac_master_soundness
#print axioms ZedVerify.OpenXc7Dsp48e1PreAddMacSound.neg_ctrl_preadd_25bit_overflows
#print axioms ZedVerify.OpenXc7Dsp48e1PreAddMacSound.neg_ctrl_64_taps_overflows_48bit
#print axioms ZedVerify.OpenXc7Dsp48e1PreAddMacSound.neg_ctrl_unaligned_c_pipeline_fails
