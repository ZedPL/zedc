/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BackendRv64GcvVectorWidthSound.lean
  RV64GCV Vector Width (`vsetvli`) Strip-Mining Loop Lowering Soundness:
  Formalizes RV64GCV `vsetvli` strip-mining loop lowering for arbitrary
  hardware `VLEN >= 128`, proving:
    1. Hardware geometry (`VLEN >= 128`, `SEW`, `LMUL`, `VLMAX`) and positivity
       of `VLMAX >= 2` for every legal RV64GCV `vtype` (`LMUL >= SEW / 64`)
    2. RVV 1.0 §6.2 `vsetvli` architectural policy specification (`ValidVsetvl`)
       covering both greedy maximal-VL and split-tail balanced-VL hardware
    3. Strict progress (`vl > 0`, `avl - vl < avl`), exact termination,
       exact closed-form greedy trip count `ceil(avl / vlmax)`, and exact
       total-lane conservation (`sum vl = avl`)
    4. Bit-exact 64-bit memory equivalence between RV64GCV strip-mined vector
       loops and scalar element loops under no-alias framing, plus VLEN- and
       policy-independence across all compliant hardware implementations
    5. Concrete positive witnesses and 4 negative-control counterexamples
       proving each precondition is necessary
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BackendRv64GcvVectorWidthSound.lean
-/

namespace ZedVerify.BackendRv64GcvVectorWidthSound

/-! ## Section 1: RV64GCV Hardware Geometry (`VLEN >= 128`, `SEW`, `LMUL`, `VLMAX`) -/
inductive Sew where | e8 | e16 | e32 | e64 deriving DecidableEq, Repr
def Sew.bits : Sew → Nat
  | .e8 => 8 | .e16 => 16 | .e32 => 32 | .e64 => 64
def Sew.bytes : Sew → Nat
  | .e8 => 1 | .e16 => 2 | .e32 => 4 | .e64 => 8
inductive Lmul where | mf8 | mf4 | mf2 | m1 | m2 | m4 | m8 deriving DecidableEq, Repr
def Lmul.num : Lmul → Nat
  | .mf8 => 1 | .mf4 => 1 | .mf2 => 1
  | .m1  => 1 | .m2  => 2 | .m4  => 4 | .m8 => 8
def Lmul.den : Lmul → Nat
  | .mf8 => 8 | .mf4 => 4 | .mf2 => 2
  | .m1  => 1 | .m2  => 1 | .m4  => 1 | .m8 => 1
structure Vtype where
  sew  : Sew
  lmul : Lmul
  ta   : Bool
  ma   : Bool
  deriving DecidableEq, Repr

/-- RV64GCV mandates `VLEN >= 128` bits (with `ELEN = 64`). -/
def ValidVlen (vlen : Nat) : Prop := 128 ≤ vlen ∧ vlen % 64 = 0

/-- RVV 1.0 legality for `ELEN = 64`: `LMUL >= SEW / ELEN` (`SEW * den <= 64 * num`). -/
def LegalVtype (vt : Vtype) : Prop := vt.sew.bits * vt.lmul.den ≤ 64 * vt.lmul.num

/-- Hardware maximum vector length `VLMAX = (VLEN * LMUL) / SEW`. -/
def vlmax (vlen : Nat) (vt : Vtype) : Nat :=
  (vlen * vt.lmul.num) / (vt.sew.bits * vt.lmul.den)
theorem sew_bits_pos (s : Sew) : 0 < s.bits := by cases s <;> decide
theorem lmul_den_pos (l : Lmul) : 0 < l.den := by cases l <;> decide
theorem lmul_num_pos (l : Lmul) : 0 < l.num := by cases l <;> decide

/-- For any RV64GCV hardware with `VLEN >= 128` and any legal `vtype`, `VLMAX >= 2`. -/
theorem vlmax_ge_two {vlen : Nat} {vt : Vtype}
    (hvlen : 128 ≤ vlen) (hvt : LegalVtype vt) : 2 ≤ vlmax vlen vt := by
  unfold vlmax LegalVtype at *
  have hden_pos : 0 < vt.sew.bits * vt.lmul.den :=
    Nat.mul_pos (sew_bits_pos vt.sew) (lmul_den_pos vt.lmul)
  have h1 : 2 * (vt.sew.bits * vt.lmul.den) ≤ 2 * (64 * vt.lmul.num) :=
    Nat.mul_le_mul_left 2 hvt
  have h2 : 128 * vt.lmul.num ≤ vlen * vt.lmul.num :=
    Nat.mul_le_mul_right vt.lmul.num hvlen
  exact (Nat.le_div_iff_mul_le hden_pos).2 (by omega)
theorem vlmax_pos {vlen : Nat} {vt : Vtype}
    (hvlen : 128 ≤ vlen) (hvt : LegalVtype vt) : 0 < vlmax vlen vt := by
  have h := vlmax_ge_two hvlen hvt; omega
theorem integer_lmul_legal (s : Sew) (l : Lmul) (hl : l.den = 1) (ta ma : Bool) :
    LegalVtype ⟨s, l, ta, ma⟩ := by
  unfold LegalVtype; cases s <;> cases l <;> simp_all [Sew.bits, Lmul.num, Lmul.den]
theorem vlmax_mono_vlen {v1 v2 : Nat} (vt : Vtype) (hle : v1 ≤ v2) :
    vlmax v1 vt ≤ vlmax v2 vt :=
  Nat.div_le_div_right (Nat.mul_le_mul_right vt.lmul.num hle)

/-! ## Section 2: RVV 1.0 `vsetvli` Architectural Specification -/

/-- Architectural RVV 1.0 §6.2 specification for `vsetvli` choosing `vl` from `avl`. -/
structure ValidVsetvl (vmax : Nat) (chooseVl : Nat → Nat) : Prop where
  zero_eq   : chooseVl 0 = 0
  small_eq  : ∀ avl, 0 < avl → avl ≤ vmax → chooseVl avl = avl
  large_eq  : ∀ avl, 2 * vmax ≤ avl → chooseVl avl = vmax
  mid_bound : ∀ avl, vmax < avl → avl < 2 * vmax →
                (avl + 1) / 2 ≤ chooseVl avl ∧ chooseVl avl ≤ vmax

/-- Canonical maximal-VL hardware policy: `vl = min(avl, VLMAX)`. -/
def greedyVsetvl (vmax avl : Nat) : Nat := min avl vmax

/-- Canonical split-tail hardware policy: splits `(VLMAX, 2*VLMAX)` into balanced halves. -/
def balancedVsetvl (vmax avl : Nat) : Nat :=
  if avl ≤ vmax then avl else if avl < 2 * vmax then (avl + 1) / 2 else vmax
theorem greedyVsetvl_valid (vmax : Nat) : ValidVsetvl vmax (greedyVsetvl vmax) where
  zero_eq   := by simp [greedyVsetvl]
  small_eq  := fun avl _ hle => by simp [greedyVsetvl, Nat.min_eq_left hle]
  large_eq  := fun avl hge => by
    have : vmax ≤ avl := by omega
    simp [greedyVsetvl, Nat.min_eq_right this]
  mid_bound := fun avl hgt hlt => by
    have hle : vmax ≤ avl := by omega
    simp [greedyVsetvl, Nat.min_eq_right hle]; omega
theorem balancedVsetvl_valid (vmax : Nat) : ValidVsetvl vmax (balancedVsetvl vmax) where
  zero_eq   := by simp [balancedVsetvl]
  small_eq  := fun avl _ hle => by simp [balancedVsetvl, hle]
  large_eq  := fun avl hge => by
    by_cases hv : vmax = 0
    · subst hv; simp [balancedVsetvl]
    · have h1 : ¬ (avl ≤ vmax) := by omega
      have h2 : ¬ (avl < 2 * vmax) := by omega
      simp [balancedVsetvl, h1, h2]
  mid_bound := fun avl hgt hlt => by
    have h1 : ¬ (avl ≤ vmax) := by omega
    simp [balancedVsetvl, h1, hlt]; omega
theorem vsetvl_pos {vmax : Nat} {chooseVl : Nat → Nat}
    (hval : ValidVsetvl vmax chooseVl) (hvmax : 0 < vmax) {avl : Nat} (havl : 0 < avl) :
    0 < chooseVl avl := by
  by_cases h1 : avl ≤ vmax
  · rw [hval.small_eq avl havl h1]; exact havl
  · by_cases h2 : avl < 2 * vmax
    · have hb := (hval.mid_bound avl (by omega) h2).1; omega
    · rw [hval.large_eq avl (by omega)]; exact hvmax
theorem vsetvl_le_avl {vmax : Nat} {chooseVl : Nat → Nat}
    (hval : ValidVsetvl vmax chooseVl) (avl : Nat) : chooseVl avl ≤ avl := by
  by_cases h0 : avl = 0
  · subst h0; rw [hval.zero_eq]; omega
  · by_cases h1 : avl ≤ vmax
    · rw [hval.small_eq avl (by omega) h1]; omega
    · by_cases h2 : avl < 2 * vmax
      · have hb := (hval.mid_bound avl (by omega) h2).2; omega
      · rw [hval.large_eq avl (by omega)]; omega
theorem vsetvl_le_vlmax {vmax : Nat} {chooseVl : Nat → Nat}
    (hval : ValidVsetvl vmax chooseVl) (avl : Nat) : chooseVl avl ≤ vmax := by
  by_cases h0 : avl = 0
  · subst h0; rw [hval.zero_eq]; omega
  · by_cases h1 : avl ≤ vmax
    · rw [hval.small_eq avl (by omega) h1]; exact h1
    · by_cases h2 : avl < 2 * vmax
      · exact (hval.mid_bound avl (by omega) h2).2
      · rw [hval.large_eq avl (by omega)]; omega
theorem vsetvl_avl_strict_decrease {vmax : Nat} {chooseVl : Nat → Nat}
    (hval : ValidVsetvl vmax chooseVl) (hvmax : 0 < vmax) {avl : Nat} (havl : 0 < avl) :
    avl - chooseVl avl < avl := by
  have hpos := vsetvl_pos hval hvmax (avl := avl) havl; omega

/-! ## Section 3: Strip-Mining Loop Trip-Count & Termination -/
structure StripTrace where
  rem   : Nat
  done  : Nat
  trips : Nat
  deriving DecidableEq, Repr
def runStripTrace (chooseVl : Nat → Nat) : Nat → StripTrace → StripTrace
  | 0, st => st
  | fuel + 1, st =>
      if st.rem = 0 then st
      else
        let vl := chooseVl st.rem
        runStripTrace chooseVl fuel ⟨st.rem - vl, st.done + vl, st.trips + 1⟩

/-- Exact termination and lane conservation for any RVV 1.0 compliant `vsetvli`. -/
theorem runStripTrace_terminates {vmax : Nat} {chooseVl : Nat → Nat}
    (hval : ValidVsetvl vmax chooseVl) (hvmax : 0 < vmax) :
    ∀ (fuel rem done trips : Nat), rem ≤ fuel →
      (runStripTrace chooseVl fuel ⟨rem, done, trips⟩).rem = 0 ∧
      (runStripTrace chooseVl fuel ⟨rem, done, trips⟩).done = done + rem ∧
      (runStripTrace chooseVl fuel ⟨rem, done, trips⟩).trips ≤ trips + rem := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem done trips hle
    have hrem : rem = 0 := by omega
    subst hrem; simp [runStripTrace]
  | succ f ih =>
    intro rem done trips hle
    by_cases h0 : rem = 0
    · subst h0; simp [runStripTrace]
    · have hpos := vsetvl_pos hval hvmax (avl := rem) (by omega)
      have hle_rem := vsetvl_le_avl hval rem
      have hrec := ih (rem - chooseVl rem) (done + chooseVl rem) (trips + 1) (by omega)
      simp only [runStripTrace, h0, ↓reduceIte]
      exact ⟨hrec.1, by omega, by omega⟩

/-- Exact closed-form trip count for greedy maximal-VL strip-mining:
    `trips = ceil(avl / vlmax) = (avl + vlmax - 1) / vlmax`. -/
theorem greedy_exact_trip_count {vmax : Nat} (hvmax : 0 < vmax) :
    ∀ (fuel rem done trips : Nat), rem ≤ fuel →
      (runStripTrace (greedyVsetvl vmax) fuel ⟨rem, done, trips⟩).trips =
        trips + (rem + vmax - 1) / vmax := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem done trips hle
    have hrem : rem = 0 := by omega
    subst hrem
    have hdiv : (vmax - 1) / vmax = 0 := Nat.div_eq_of_lt (by omega)
    simp [runStripTrace, hdiv]
  | succ f ih =>
    intro rem done trips hle
    by_cases h0 : rem = 0
    · subst h0
      have hdiv : (vmax - 1) / vmax = 0 := Nat.div_eq_of_lt (by omega)
      simp [runStripTrace, hdiv]
    · simp only [runStripTrace, h0, ↓reduceIte]
      by_cases hsmall : rem ≤ vmax
      · have hvl : greedyVsetvl vmax rem = rem := by simp [greedyVsetvl, Nat.min_eq_left hsmall]
        rw [hvl, Nat.sub_self]
        have hrec := ih 0 (done + rem) (trips + 1) (by omega)
        have hdiv0 : (0 + vmax - 1) / vmax = 0 := Nat.div_eq_of_lt (by omega)
        have hdiv1 : (rem + vmax - 1) / vmax = 1 := by
          have hge1 : 1 ≤ (rem + vmax - 1) / vmax := (Nat.le_div_iff_mul_le hvmax).2 (by omega)
          have hlt2 : (rem + vmax - 1) / vmax < 2 := (Nat.div_lt_iff_lt_mul hvmax).2 (by omega)
          omega
        rw [hrec, hdiv0, hdiv1]
      · have hvl : greedyVsetvl vmax rem = vmax := by
          simp [greedyVsetvl, Nat.min_eq_right (show vmax ≤ rem by omega)]
        rw [hvl]
        have hrec := ih (rem - vmax) (done + vmax) (trips + 1) (by omega)
        have hdiv_step : (rem + vmax - 1) / vmax = ((rem - vmax) + vmax - 1) / vmax + 1 := by
          have heq : rem + vmax - 1 = ((rem - vmax) + vmax - 1) + vmax := by omega
          rw [heq, Nat.add_div_right _ hvmax]
        rw [hrec, hdiv_step]; omega

/-! ## Section 4: Bit-Exact 64-Bit Operational Semantics (Scalar vs. RV64GCV Vector) -/
abbrev Mem := Nat → UInt64
structure VecKernel where
  dst  : Nat
  srcA : Nat
  srcB : Nat
  op   : UInt64 → UInt64 → UInt64
def DisjointRange (b1 b2 n : Nat) : Prop := b1 + n ≤ b2 ∨ b2 + n ≤ b1
def NoAlias (k : VecKernel) (n : Nat) : Prop :=
  DisjointRange k.dst k.srcA n ∧ DisjointRange k.dst k.srcB n
def writeAddr (mem : Mem) (addr : Nat) (v : UInt64) : Mem :=
  fun a => if a = addr then v else mem a

/-- Reference scalar loop: executes `rem` sequential element iterations starting at `idx`. -/
def execScalarLoop (k : VecKernel) : Nat → Nat → Mem → Mem
  | _, 0, mem => mem
  | idx, rem + 1, mem =>
      let v := k.op (mem (k.srcA + idx)) (mem (k.srcB + idx))
      execScalarLoop k (idx + 1) rem (writeAddr mem (k.dst + idx) v)

/-- Single RV64GCV vector strip (`vle64.v`, `vop.vv`, `vse64.v`) of active length `vl`:
    reads all `vl` active lanes from pre-chunk memory in parallel and writes only
    `[k.dst + idx, k.dst + idx + vl)`, leaving all other addresses untouched. -/
def execVectorChunk (k : VecKernel) (idx vl : Nat) (mem : Mem) : Mem :=
  fun a =>
    if k.dst + idx ≤ a ∧ a < k.dst + idx + vl then
      let lane := a - (k.dst + idx)
      k.op (mem (k.srcA + idx + lane)) (mem (k.srcB + idx + lane))
    else mem a

/-- Lowered RV64GCV `vsetvli` strip-mining loop with explicit fuel. -/
def execVectorLoop (chooseVl : Nat → Nat) (k : VecKernel) : Nat → Nat → Nat → Mem → Mem
  | 0, _, _, mem => mem
  | fuel + 1, idx, rem, mem =>
      if rem = 0 then mem
      else
        let vl := chooseVl rem
        execVectorLoop chooseVl k fuel (idx + vl) (rem - vl) (execVectorChunk k idx vl mem)
private theorem ite_of_true {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]
private theorem ite_of_false {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]
private theorem disjoint_addr_ne {b1 b2 n i j : Nat}
    (hd : DisjointRange b1 b2 n) (hi : i < n) (hj : j < n) : b1 + i ≠ b2 + j := by
  rcases hd with h | h <;> omega

/-- Exact closed-form specification of the scalar loop under `NoAlias`. -/
theorem execScalarLoop_spec (k : VecKernel) (n : Nat) (hno : NoAlias k n) :
    ∀ (rem idx : Nat) (mem : Mem) (a : Nat), idx + rem ≤ n →
      execScalarLoop k idx rem mem a =
        if k.dst + idx ≤ a ∧ a < k.dst + idx + rem then
          let lane := a - (k.dst + idx)
          k.op (mem (k.srcA + idx + lane)) (mem (k.srcB + idx + lane))
        else mem a := by
  intro rem
  induction rem with
  | zero =>
    intro idx mem a _
    simp only [execScalarLoop, Nat.add_zero]; rw [ite_of_false (by omega)]
  | succ r ih =>
    intro idx mem a hbound
    simp only [execScalarLoop]; rw [ih (idx + 1) _ a (by omega)]
    by_cases htail : k.dst + (idx + 1) ≤ a ∧ a < k.dst + (idx + 1) + r
    · have hfull : k.dst + idx ≤ a ∧ a < k.dst + idx + (r + 1) := by omega
      rw [ite_of_true htail, ite_of_true hfull]
      have hneA : k.srcA + (idx + 1) + (a - (k.dst + (idx + 1))) ≠ k.dst + idx := by
        have := disjoint_addr_ne hno.1 (i := idx) (j := idx + 1 + (a - (k.dst + (idx + 1))))
          (by omega) (by omega); omega
      have hneB : k.srcB + (idx + 1) + (a - (k.dst + (idx + 1))) ≠ k.dst + idx := by
        have := disjoint_addr_ne hno.2 (i := idx) (j := idx + 1 + (a - (k.dst + (idx + 1))))
          (by omega) (by omega); omega
      simp only [writeAddr, ite_of_false hneA, ite_of_false hneB]
      have hA : k.srcA + (idx + 1) + (a - (k.dst + (idx + 1))) = k.srcA + idx + (a - (k.dst + idx)) := by omega
      have hB : k.srcB + (idx + 1) + (a - (k.dst + (idx + 1))) = k.srcB + idx + (a - (k.dst + idx)) := by omega
      rw [hA, hB]
    · rw [ite_of_false htail]
      by_cases hhead : a = k.dst + idx
      · have hfull : k.dst + idx ≤ a ∧ a < k.dst + idx + (r + 1) := by omega
        rw [ite_of_true hfull]; simp only [writeAddr, ite_of_true hhead]
        have hlane : a - (k.dst + idx) = 0 := by omega
        simp [hlane]
      · have hnotfull : ¬ (k.dst + idx ≤ a ∧ a < k.dst + idx + (r + 1)) := by omega
        rw [ite_of_false hnotfull]; simp only [writeAddr, ite_of_false hhead]

/-- Exact closed-form specification of the RV64GCV strip-mining loop under `NoAlias`
    for ANY RVV 1.0 compliant `vsetvli` policy whenever `fuel >= rem`. -/
theorem execVectorLoop_spec {vmax : Nat} {chooseVl : Nat → Nat}
    (hval : ValidVsetvl vmax chooseVl) (hvmax : 0 < vmax)
    (k : VecKernel) (n : Nat) (hno : NoAlias k n) :
    ∀ (fuel idx rem : Nat) (mem : Mem) (a : Nat), rem ≤ fuel → idx + rem ≤ n →
      execVectorLoop chooseVl k fuel idx rem mem a =
        if k.dst + idx ≤ a ∧ a < k.dst + idx + rem then
          let lane := a - (k.dst + idx)
          k.op (mem (k.srcA + idx + lane)) (mem (k.srcB + idx + lane))
        else mem a := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx rem mem a hfuel _
    have hrem : rem = 0 := by omega
    subst hrem; simp only [execVectorLoop, Nat.add_zero]; rw [ite_of_false (by omega)]
  | succ f ih =>
    intro idx rem mem a hfuel hbound
    by_cases h0 : rem = 0
    · subst h0; simp only [execVectorLoop, ↓reduceIte, Nat.add_zero]; rw [ite_of_false (by omega)]
    · simp only [execVectorLoop, h0, ↓reduceIte]
      have hvl_pos : 0 < chooseVl rem := vsetvl_pos hval hvmax (avl := rem) (by omega)
      have hvl_le : chooseVl rem ≤ rem := vsetvl_le_avl hval rem
      rw [ih (idx + chooseVl rem) (rem - chooseVl rem) (execVectorChunk k idx (chooseVl rem) mem)
          a (by omega) (by omega)]
      by_cases htail : k.dst + (idx + chooseVl rem) ≤ a ∧
                       a < k.dst + (idx + chooseVl rem) + (rem - chooseVl rem)
      · have hfull : k.dst + idx ≤ a ∧ a < k.dst + idx + rem := by omega
        rw [ite_of_true htail, ite_of_true hfull]
        have hnotA : ¬ (k.dst + idx ≤ k.srcA + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) ∧
                        k.srcA + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) <
                          k.dst + idx + chooseVl rem) := by
          intro ⟨hlo, hhi⟩
          have h1 := disjoint_addr_ne hno.1
            (i := k.srcA + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) - k.dst)
            (j := idx + chooseVl rem + (a - (k.dst + (idx + chooseVl rem)))) (by omega) (by omega)
          omega
        have hnotB : ¬ (k.dst + idx ≤ k.srcB + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) ∧
                        k.srcB + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) <
                          k.dst + idx + chooseVl rem) := by
          intro ⟨hlo, hhi⟩
          have h1 := disjoint_addr_ne hno.2
            (i := k.srcB + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) - k.dst)
            (j := idx + chooseVl rem + (a - (k.dst + (idx + chooseVl rem)))) (by omega) (by omega)
          omega
        simp only [execVectorChunk, ite_of_false hnotA, ite_of_false hnotB]
        have hA : k.srcA + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) =
                  k.srcA + idx + (a - (k.dst + idx)) := by omega
        have hB : k.srcB + (idx + chooseVl rem) + (a - (k.dst + (idx + chooseVl rem))) =
                  k.srcB + idx + (a - (k.dst + idx)) := by omega
        rw [hA, hB]
      · rw [ite_of_false htail]
        by_cases hcur : k.dst + idx ≤ a ∧ a < k.dst + idx + chooseVl rem
        · have hfull : k.dst + idx ≤ a ∧ a < k.dst + idx + rem := by omega
          rw [ite_of_true hfull]; simp only [execVectorChunk, ite_of_true hcur]
        · have hnotfull : ¬ (k.dst + idx ≤ a ∧ a < k.dst + idx + rem) := by omega
          rw [ite_of_false hnotfull]; simp only [execVectorChunk, ite_of_false hcur]

/-- Main Soundness Theorem: For ANY RV64GCV hardware with `VLEN >= 128`, ANY legal
    `vtype`, ANY RVV 1.0 compliant `vsetvli` policy, ANY element count `n`, and ANY
    non-aliasing kernel `k`: exact termination, bit-exact memory equivalence with
    scalar execution, and strict frame preservation outside `[k.dst, k.dst + n)`. -/
theorem rv64gcv_strip_mine_bit_exact_equiv
    {vlen : Nat} {vt : Vtype} {chooseVl : Nat → Nat}
    (hvlen : 128 ≤ vlen) (hvt : LegalVtype vt)
    (hval : ValidVsetvl (vlmax vlen vt) chooseVl)
    (k : VecKernel) (n : Nat) (hno : NoAlias k n) (mem : Mem) :
    (runStripTrace chooseVl n ⟨n, 0, 0⟩).rem = 0 ∧
    (runStripTrace chooseVl n ⟨n, 0, 0⟩).done = n ∧
    (runStripTrace chooseVl n ⟨n, 0, 0⟩).trips ≤ n ∧
    (∀ a, execVectorLoop chooseVl k n 0 n mem a = execScalarLoop k 0 n mem a) ∧
    (∀ a, (a < k.dst ∨ k.dst + n ≤ a) → execVectorLoop chooseVl k n 0 n mem a = mem a) := by
  have hvpos := vlmax_pos hvlen hvt
  have hterm := runStripTrace_terminates hval hvpos n n 0 0 (Nat.le_refl n)
  refine ⟨hterm.1, by simpa using hterm.2.1, by simpa using hterm.2.2, ?_, ?_⟩
  · intro a
    rw [execVectorLoop_spec hval hvpos k n hno n 0 n mem a (Nat.le_refl n) (by omega)]
    rw [execScalarLoop_spec k n hno n 0 mem a (by omega)]
  · intro a hout
    rw [execVectorLoop_spec hval hvpos k n hno n 0 n mem a (Nat.le_refl n) (by omega)]
    rw [ite_of_false (by omega)]

/-- Corollary (VLEN- and Policy-Independence): Any two compliant RV64GCV targets
    (`VLEN1, VLEN2 >= 128`, legal `vtype`s, RVV 1.0 `vsetvli` policies) produce
    bit-for-bit identical final memory on every non-aliasing loop. -/
theorem rv64gcv_vlen_and_policy_independent
    {vlen1 vlen2 : Nat} {vt1 vt2 : Vtype} {pol1 pol2 : Nat → Nat}
    (hv1 : 128 ≤ vlen1) (hvt1 : LegalVtype vt1) (hval1 : ValidVsetvl (vlmax vlen1 vt1) pol1)
    (hv2 : 128 ≤ vlen2) (hvt2 : LegalVtype vt2) (hval2 : ValidVsetvl (vlmax vlen2 vt2) pol2)
    (k : VecKernel) (n : Nat) (hno : NoAlias k n) (mem : Mem) (a : Nat) :
    execVectorLoop pol1 k n 0 n mem a = execVectorLoop pol2 k n 0 n mem a := by
  have h1 := (rv64gcv_strip_mine_bit_exact_equiv hv1 hvt1 hval1 k n hno mem).2.2.2.1 a
  have h2 := (rv64gcv_strip_mine_bit_exact_equiv hv2 hvt2 hval2 k n hno mem).2.2.2.1 a
  rw [h1, h2]

/-! ## Section 5: Positive Witnesses & Fail-Closed Negative Controls -/
def addKernel : VecKernel := ⟨100, 0, 50, fun x y => x + y⟩
def sampleMem : Mem := fun a =>
  if a < 50 then UInt64.ofNat (a * 3 + 7)
  else if a < 100 then UInt64.ofNat ((a - 50) * 5 + 11) else 0
theorem witness_pos1_vlen128_e64_m1 :
    let vmax := vlmax 128 ⟨.e64, .m1, true, true⟩
    let tr := runStripTrace (greedyVsetvl vmax) 5 ⟨5, 0, 0⟩
    vmax = 2 ∧ tr = ⟨0, 5, 3⟩ ∧
    (execVectorLoop (greedyVsetvl vmax) addKernel 5 0 5 sampleMem 100 =
     execScalarLoop addKernel 0 5 sampleMem 100) ∧
    (execVectorLoop (greedyVsetvl vmax) addKernel 5 0 5 sampleMem 104 =
     execScalarLoop addKernel 0 5 sampleMem 104) ∧
    (execVectorLoop (greedyVsetvl vmax) addKernel 5 0 5 sampleMem 105 = 0) := by decide
theorem witness_pos2_vlen256_greedy_vs_balanced :
    let vmax := vlmax 256 ⟨.e64, .m2, true, true⟩
    let trG := runStripTrace (greedyVsetvl vmax) 11 ⟨11, 0, 0⟩
    let trB := runStripTrace (balancedVsetvl vmax) 11 ⟨11, 0, 0⟩
    vmax = 8 ∧ trG = ⟨0, 11, 2⟩ ∧ trB = ⟨0, 11, 2⟩ ∧
    (execVectorLoop (greedyVsetvl vmax) addKernel 11 0 11 sampleMem 109 =
     execVectorLoop (balancedVsetvl vmax) addKernel 11 0 11 sampleMem 109) := by decide
theorem witness_pos3_fractional_lmul :
    vlmax 512 ⟨.e32, .mf2, true, true⟩ = 8 := by decide

/-- Negative Control 1: `VLEN = 32 < 128` yields `VLMAX = 0`, stalling strip-mining. -/
theorem neg_control1_small_vlen_vlmax_zero :
    let vmax := vlmax 32 ⟨.e64, .m1, true, true⟩
    vmax = 0 ∧ greedyVsetvl vmax 5 = 0 ∧
    (runStripTrace (greedyVsetvl vmax) 10 ⟨5, 0, 0⟩).rem = 5 := by decide

/-- Negative Control 2: Illegal `LMUL = mf4` with `SEW = 64` at `VLEN = 128` yields `VLMAX = 0`. -/
theorem neg_control2_illegal_vtype_vlmax_zero :
    let vt : Vtype := ⟨.e64, .mf4, true, true⟩
    ¬ LegalVtype vt ∧ vlmax 128 vt = 0 ∧
    (runStripTrace (greedyVsetvl (vlmax 128 vt)) 10 ⟨5, 0, 0⟩).rem = 5 := by
  refine ⟨by simp [LegalVtype, Sew.bits, Lmul.num, Lmul.den], by decide, by decide⟩

/-- Negative Control 3: A broken `vsetvli` returning `0` on `avl > 0` never terminates. -/
theorem neg_control3_zero_vl_never_terminates (fuel : Nat) (avl : Nat) (havl : 0 < avl) :
    (runStripTrace (fun _ => 0) fuel ⟨avl, 0, 0⟩).rem = avl := by
  have hgen : ∀ f done trips, (runStripTrace (fun _ => 0) f ⟨avl, done, trips⟩).rem = avl := by
    intro f
    induction f with
    | zero => intro _ _; rfl
    | succ f' ih =>
      intro done trips
      have h0 : avl ≠ 0 := by omega
      simp only [runStripTrace, h0, ↓reduceIte, Nat.sub_zero]
      exact ih (done + 0) (trips + 1)
  exact hgen fuel 0 0

/-- Negative Control 4: Violating `NoAlias` (`dst = 1, srcA = 0`) causes bit-level divergence
    between scalar (`22`) and RV64GCV `VLEN=128, SEW=64, LMUL=m1` (`8`) at address `2`. -/
def aliasKernel : VecKernel := ⟨1, 0, 10, fun x y => x + y⟩
def aliasMem : Mem := fun a =>
  if a = 0 then 10 else if a = 1 then 1 else if a = 10 then 5 else if a = 11 then 7 else 0
theorem neg_control4_aliasing_diverges :
    let vmax := vlmax 128 ⟨.e64, .m1, true, true⟩
    execScalarLoop aliasKernel 0 2 aliasMem 2 = 22 ∧
    execVectorLoop (greedyVsetvl vmax) aliasKernel 2 0 2 aliasMem 2 = 8 ∧
    execVectorLoop (greedyVsetvl vmax) aliasKernel 2 0 2 aliasMem 2 ≠
      execScalarLoop aliasKernel 0 2 aliasMem 2 := by decide

end ZedVerify.BackendRv64GcvVectorWidthSound
