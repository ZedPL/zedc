/-
  Wave 65 — Zero-Trust Soundness of FTLC A8 Bounded `0 <= x < 2*c` Div/Mod-to-Select Lowering
  and FlagFlow BigInt-Tag-Bit Elision (`verify/lean/FtlcA8DivModSelectAndFlagFlowSound.lean`).
  Proves: (1) `Int` (`ediv`/`emod`/`tdiv`/`tmod`) and `BitVec 64` (`sdiv`/`srem`/`udiv`/`umod`)
  select lowering for `0 <= x < 2*c` (`c > 0`); (2) FlagFlow `TagFact` + live `CpuFlags`/`FlagFact`
  BigInt-tag-bit (`0x5A454442`) guard elision and `@cryptosafe` identity over inductive Low-ZIR
  blocks; (3) executable counterexample refutations (`decide`/`rfl`) and `#guard_msgs` axiom audit.
  Aligned with `ir_opt_v11_cmov_ifconv_and_div.zed`, `ump_elide.zed`, `x64_v11_inline_rc_farr_helpers.zed`.
  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`.
-/
namespace ZedFtlcA8

/-! ## 1. Bounded `0 <= x < 2*c` Division & Modulo-to-Select (`Int` & `BitVec 64`) -/
abbrev Word := BitVec 64
abbrev Reg := Nat
def selectDiv (x c : Int) : Int := if x < c then 0 else 1
def selectMod (x c : Int) : Int := if x < c then x else x - c
def selectDiv64 (x c : Word) : Word := if x.toInt < c.toInt then 0#64 else 1#64
def selectMod64 (x c : Word) : Word := if x.toInt < c.toInt then x else x - c
private theorem word_toNat_eq_toInt {w : Word} (h0 : 0 ≤ w.toInt) : (w.toNat : Int) = w.toInt := by
  have hlt := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at h0 ⊢
  split at h0; · next h => simp [h]
  · omega
private theorem word_toInt_sub_nonneg {x c : Word} (hc : 0 < c.toInt) (hle : c.toInt ≤ x.toInt) :
    (x - c).toInt = x.toInt - c.toInt := by
  have hx := word_toNat_eq_toInt (by omega : 0 ≤ x.toInt)
  have hc' := word_toNat_eq_toInt (by omega : 0 ≤ c.toInt)
  have hxlt : x.toInt < 2 ^ 63 := BitVec.toInt_lt
  have hsub : (x - c).toNat = x.toNat - c.toNat := by rw [BitVec.toNat_sub]; omega
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem bounded_ediv_eq_select (x c : Int) (hc : 0 < c) (hx0 : 0 ≤ x) (hx2 : x < 2 * c) :
    x / c = selectDiv x c := by
  unfold selectDiv; split
  · next hlt => exact Int.ediv_eq_zero_of_lt hx0 hlt
  · next hge =>
    have hdm := Int.mul_ediv_add_emod x c; have hml := Int.emod_lt_of_pos x hc
    have hm0 := Int.emod_nonneg x (by omega : c ≠ 0)
    have hq1 : x / c < 2 := by
      by_cases h2 : x / c < 2; · exact h2
      · have := Int.mul_le_mul_of_nonneg_left (by omega : (2 : Int) ≤ x / c) (by omega : 0 ≤ c)
        omega
    have hq0 : 0 < x / c := by
      by_cases h0 : 0 < x / c; · exact h0
      · have := Int.mul_le_mul_of_nonneg_left (by omega : x / c ≤ 0) (by omega : 0 ≤ c); omega
    omega
theorem bounded_emod_eq_select (x c : Int) (hc : 0 < c) (hx0 : 0 ≤ x) (hx2 : x < 2 * c) :
    x % c = selectMod x c := by
  have hdiv := bounded_ediv_eq_select x c hc hx0 hx2; have hdm := Int.mul_ediv_add_emod x c
  unfold selectDiv at hdiv; unfold selectMod; split at hdiv
  · next hlt => simp only [hlt, ↓reduceIte]; rw [hdiv, Int.mul_zero, Int.zero_add] at hdm; exact hdm
  · next hge => simp only [hge, ↓reduceIte]; rw [hdiv, Int.mul_one] at hdm; omega
theorem bounded_tdiv_eq_select (x c : Int) (hc : 0 < c) (hx0 : 0 ≤ x) (hx2 : x < 2 * c) :
    Int.tdiv x c = selectDiv x c := by
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]; exact bounded_ediv_eq_select x c hc hx0 hx2
theorem bounded_tmod_eq_select (x c : Int) (hc : 0 < c) (hx0 : 0 ≤ x) (hx2 : x < 2 * c) :
    Int.tmod x c = selectMod x c := by
  rw [Int.tmod_eq_emod_of_nonneg hx0]; exact bounded_emod_eq_select x c hc hx0 hx2
theorem bounded_divmod_reconstruct (x c : Int) (_hc : 0 < c) (hx0 : 0 ≤ x) (hx2 : x < 2 * c) :
    selectDiv x c * c + selectMod x c = x ∧ 0 ≤ selectMod x c ∧ selectMod x c < c := by
  unfold selectDiv selectMod; split <;> omega
theorem bounded_sdiv64_eq_select (x c : Word)
    (hc : 0 < c.toInt) (hx0 : 0 ≤ x.toInt) (hx2 : x.toInt < 2 * c.toInt) :
    BitVec.sdiv x c = selectDiv64 x c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, bounded_tdiv_eq_select x.toInt c.toInt hc hx0 hx2]
  unfold selectDiv selectDiv64; split <;> decide
theorem bounded_srem64_eq_select (x c : Word)
    (hc : 0 < c.toInt) (hx0 : 0 ≤ x.toInt) (hx2 : x.toInt < 2 * c.toInt) :
    BitVec.srem x c = selectMod64 x c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, bounded_tmod_eq_select x.toInt c.toInt hc hx0 hx2]
  unfold selectMod selectMod64; split; · rfl
  · next hge => exact (word_toInt_sub_nonneg hc (by omega)).symm
theorem bounded_udiv64_eq_select (x c : Word)
    (hc : 0 < c.toInt) (hx0 : 0 ≤ x.toInt) (hx2 : x.toInt < 2 * c.toInt) :
    x / c = selectDiv64 x c := by
  apply BitVec.eq_of_toNat_eq
  have hx := word_toNat_eq_toInt hx0; have hc' := word_toNat_eq_toInt (by omega : 0 ≤ c.toInt)
  rw [BitVec.toNat_udiv]; unfold selectDiv64; split
  · next hlt => exact Nat.div_eq_of_lt (by omega)
  · next hge =>
    have h1 : (1#64).toNat = 1 := rfl
    rw [h1, Nat.div_eq_sub_div (by omega) (by omega), Nat.div_eq_of_lt (by omega)]
theorem bounded_umod64_eq_select (x c : Word)
    (hc : 0 < c.toInt) (hx0 : 0 ≤ x.toInt) (hx2 : x.toInt < 2 * c.toInt) :
    x % c = selectMod64 x c := by
  apply BitVec.eq_of_toNat_eq
  have hx := word_toNat_eq_toInt hx0; have hc' := word_toNat_eq_toInt (by omega : 0 ≤ c.toInt)
  rw [BitVec.toNat_umod]; unfold selectMod64; split
  · next hlt => exact Nat.mod_eq_of_lt (by omega)
  · next hge =>
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub]
    have := x.isLt; omega

/-! ## 2. FlagFlow Abstract Domain & BigInt-Tag-Bit Elision -/
def BI_TAG_HI32_SHIFT : Nat := 32
def BI_TAG_HI32 : Word := BitVec.ofNat 64 1514488898
def isBigIntWord (w : Word) : Bool := (w >>> BI_TAG_HI32_SHIFT) == BI_TAG_HI32
theorem small_range_nonBigInt (w : Word) (h0 : 0 ≤ w.toInt) (hhi : w.toInt < 2 ^ 32) :
    isBigIntWord w = false := by
  unfold isBigIntWord BI_TAG_HI32_SHIFT BI_TAG_HI32
  have hw := word_toNat_eq_toInt h0; have hwlt : w.toNat < 2 ^ 32 := by omega
  have hshift : (w >>> 32).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hwlt
  apply beq_false_of_ne; intro heq
  have hval := congrArg BitVec.toNat heq; rw [hshift] at hval; simp at hval
structure CpuFlags where
  zf : Bool
  cf : Bool
  deriving DecidableEq, Repr
inductive TagFact where | unknown | nonBigInt | knownRange (lo hi : Int)
  deriving DecidableEq, Repr
def TagFact.models : TagFact → Word → Prop
  | .unknown, _ => True
  | .nonBigInt, w => isBigIntWord w = false
  | .knownRange lo hi, w => lo ≤ w.toInt ∧ w.toInt ≤ hi ∧ isBigIntWord w = false
def TagFact.isNonBigInt : TagFact → Bool
  | .unknown => false | .nonBigInt => true | .knownRange _ _ => true
theorem TagFact.isNonBigInt_sound (f : TagFact) (w : Word)
    (hm : f.models w) (h : f.isNonBigInt = true) : isBigIntWord w = false := by
  cases f <;> simp_all [isNonBigInt, models]
def TagFact.fitsDivModSelect (f : TagFact) (c : Word) : Bool :=
  match f with
  | .knownRange lo hi => decide (0 < c.toInt ∧ 0 ≤ lo ∧ hi < 2 * c.toInt)
  | _ => false
theorem TagFact.fitsDivModSelect_sound (f : TagFact) (w c : Word)
    (hm : f.models w) (h : f.fitsDivModSelect c = true) :
    0 < c.toInt ∧ 0 ≤ w.toInt ∧ w.toInt < 2 * c.toInt := by
  cases f with
  | unknown | nonBigInt => simp [fitsDivModSelect] at h
  | knownRange _ _ =>
    simp [fitsDivModSelect] at h; rcases hm with ⟨hlo, hhi, _⟩
    exact ⟨h.1, Int.le_trans h.2.1 hlo, Int.lt_of_le_of_lt hhi h.2.2⟩
inductive FlagFact where | none | testedNonBigInt (r : Reg) deriving DecidableEq, Repr
def FlagFact.models : FlagFact → (Reg → Word) → CpuFlags → Prop
  | .none, _, _ => True
  | .testedNonBigInt r, env, fl => isBigIntWord (env r) = false ∧ fl.zf = false
structure FlagFlowState where
  facts : Reg → TagFact
  flags : FlagFact
def FlagFlowState.models (st : FlagFlowState) (env : Reg → Word) (fl : CpuFlags) : Prop :=
  (∀ r, (st.facts r).models (env r)) ∧ st.flags.models env fl
def updateReg {α : Type} (f : Reg → α) (r : Reg) (v : α) : Reg → α :=
  fun r' => if r' = r then v else f r'

/-! ## 3. Inductive Low-ZIR Block Semantics, FTLC A8 Pass & Master Soundness -/
inductive IrInstr where
  | mov (dst src : Reg) | const64 (dst : Reg) (imm : Word)
  | sdivConst (dst src : Reg) (c : Word) | sremConst (dst src : Reg) (c : Word)
  | selectDivConst (dst src : Reg) (c : Word) | selectModConst (dst src : Reg) (c : Word)
  | checkBigInt (src : Reg) | clobberFlags (dst src : Reg) (imm : Word) | nop
  deriving DecidableEq, Repr
inductive ExecOutcome where
  | ok (env : Reg → Word) (fl : CpuFlags) | slowPath (r : Reg) | trapDiv
def ExecOutcome.regEq : ExecOutcome → ExecOutcome → Prop
  | .ok e1 _, .ok e2 _ => ∀ r, e1 r = e2 r
  | .slowPath r1, .slowPath r2 => r1 = r2
  | .trapDiv, .trapDiv => True
  | _, _ => False
theorem ExecOutcome.regEq_refl (o : ExecOutcome) : o.regEq o := by cases o <;> simp [regEq]
def evalInstr (ins : IrInstr) (env : Reg → Word) (fl : CpuFlags) : ExecOutcome :=
  match ins with
  | .mov dst src => .ok (updateReg env dst (env src)) fl
  | .const64 dst imm => .ok (updateReg env dst imm) fl
  | .sdivConst dst src c =>
    if c == 0#64 || (env src == BitVec.intMin 64 && c == BitVec.allOnes 64) then .trapDiv
    else .ok (updateReg env dst (BitVec.sdiv (env src) c)) ⟨false, false⟩
  | .sremConst dst src c =>
    if c == 0#64 || (env src == BitVec.intMin 64 && c == BitVec.allOnes 64) then .trapDiv
    else .ok (updateReg env dst (BitVec.srem (env src) c)) ⟨false, false⟩
  | .selectDivConst dst src c => .ok (updateReg env dst (selectDiv64 (env src) c)) ⟨false, false⟩
  | .selectModConst dst src c => .ok (updateReg env dst (selectMod64 (env src) c)) ⟨false, false⟩
  | .checkBigInt src => if isBigIntWord (env src) then .slowPath src else .ok env ⟨false, fl.cf⟩
  | .clobberFlags dst src imm => .ok (updateReg env dst (env src ^^^ imm)) ⟨true, true⟩
  | .nop => .ok env fl
def evalBlock (blk : List IrInstr) (env : Reg → Word) (fl : CpuFlags) : ExecOutcome :=
  match blk with
  | [] => .ok env fl
  | ins :: rest =>
    match evalInstr ins env fl with
    | .ok env' fl' => evalBlock rest env' fl'
    | .slowPath r => .slowPath r | .trapDiv => .trapDiv
def invalidateFlagFor (ff : FlagFact) (dst : Reg) : FlagFact :=
  match ff with
  | .testedNonBigInt r => if r = dst then .none else .testedNonBigInt r
  | .none => .none
def constTagFact (imm : Word) : TagFact :=
  if isBigIntWord imm then .unknown else .knownRange imm.toInt imm.toInt
def remTagFact (f : TagFact) (c : Word) : TagFact :=
  if f.fitsDivModSelect c && decide (c.toInt - 1 < 2 ^ 32) then .knownRange 0 (c.toInt - 1)
  else .unknown
def stepFlow (st : FlagFlowState) (ins : IrInstr) : FlagFlowState :=
  match ins with
  | .mov dst src => ⟨updateReg st.facts dst (st.facts src), invalidateFlagFor st.flags dst⟩
  | .const64 dst imm => ⟨updateReg st.facts dst (constTagFact imm), invalidateFlagFor st.flags dst⟩
  | .sdivConst dst src c =>
    ⟨updateReg st.facts dst (if (st.facts src).fitsDivModSelect c then .knownRange 0 1 else .unknown),
     .none⟩
  | .sremConst dst src c => ⟨updateReg st.facts dst (remTagFact (st.facts src) c), .none⟩
  | .selectDivConst dst _ _ => ⟨updateReg st.facts dst (.knownRange 0 1), .none⟩
  | .selectModConst dst src c => ⟨updateReg st.facts dst (remTagFact (st.facts src) c), .none⟩
  | .checkBigInt src =>
    ⟨updateReg st.facts src (if (st.facts src).isNonBigInt then st.facts src else .nonBigInt),
     .testedNonBigInt src⟩
  | .clobberFlags dst _ _ => ⟨updateReg st.facts dst .unknown, .none⟩
  | .nop => st
def canElideBigIntCheck (st : FlagFlowState) (src : Reg) : Bool :=
  (st.facts src).isNonBigInt || (st.flags == .testedNonBigInt src)
theorem canElideBigIntCheck_sound (st : FlagFlowState) (src : Reg)
    (env : Reg → Word) (fl : CpuFlags) (hm : st.models env fl)
    (he : canElideBigIntCheck st src = true) : isBigIntWord (env src) = false := by
  unfold canElideBigIntCheck at he; simp only [Bool.or_eq_true] at he
  cases he with
  | inl htag => exact TagFact.isNonBigInt_sound _ _ (hm.1 src) htag
  | inr hflag =>
    have hfeq : st.flags = .testedNonBigInt src := beq_iff_eq.mp hflag
    have hfm := hm.2; rw [hfeq] at hfm; exact hfm.1
def rewriteInstrA8 (st : FlagFlowState) (ins : IrInstr) : IrInstr :=
  match ins with
  | .sdivConst dst src c =>
    if (st.facts src).fitsDivModSelect c then .selectDivConst dst src c else ins
  | .sremConst dst src c =>
    if (st.facts src).fitsDivModSelect c then .selectModConst dst src c else ins
  | .checkBigInt src => if canElideBigIntCheck st src then .nop else ins
  | _ => ins
def ftlcA8PassAux (st : FlagFlowState) : List IrInstr → List IrInstr
  | [] => []
  | ins :: rest => rewriteInstrA8 st ins :: ftlcA8PassAux (stepFlow st ins) rest
def ftlcA8Pass (cryptoSafe : Bool) (st : FlagFlowState) (blk : List IrInstr) : List IrInstr :=
  if cryptoSafe then blk else ftlcA8PassAux st blk

private theorem invalidateFlag_sound {ff : FlagFact} {env : Reg → Word} {fl : CpuFlags}
    (hm : ff.models env fl) (dst : Reg) (v : Word) :
    (invalidateFlagFor ff dst).models (updateReg env dst v) fl := by
  cases ff with
  | none => trivial
  | testedNonBigInt r =>
    unfold invalidateFlagFor; by_cases h : r = dst
    · simp [h, FlagFact.models]
    · simp only [h, ↓reduceIte, FlagFact.models, updateReg]; exact hm
private theorem selectMod64_models {x c : Word}
    (hb : 0 < c.toInt ∧ 0 ≤ x.toInt ∧ x.toInt < 2 * c.toInt) (hsm : c.toInt - 1 < 2 ^ 32) :
    (TagFact.knownRange 0 (c.toInt - 1)).models (selectMod64 x c) := by
  have hmod : (selectMod64 x c).toInt = selectMod x.toInt c.toInt := by
    unfold selectMod64 selectMod; split; · rfl
    · next hge => exact word_toInt_sub_nonneg hb.1 (by omega)
  have hrec := bounded_divmod_reconstruct x.toInt c.toInt hb.1 hb.2.1 hb.2.2
  have hlo : 0 ≤ (selectMod64 x c).toInt := by omega
  exact ⟨hlo, by omega, small_range_nonBigInt _ hlo (by omega)⟩
private theorem evalBlock_flag_indep (blk : List IrInstr) (env : Reg → Word) (f1 f2 : CpuFlags) :
    (evalBlock blk env f1).regEq (evalBlock blk env f2) := by
  induction blk generalizing env f1 f2 with
  | nil => exact fun _ => rfl
  | cons ins rest ih =>
    cases ins <;> simp only [evalBlock, evalInstr] <;> try (exact ih _ _ _)
    · rename_i dst src c; cases (c == 0#64 || (env src == BitVec.intMin 64 && c == BitVec.allOnes 64))
      · exact ih _ _ _
      · exact ExecOutcome.regEq_refl _
    · rename_i dst src c; cases (c == 0#64 || (env src == BitVec.intMin 64 && c == BitVec.allOnes 64))
      · exact ih _ _ _
      · exact ExecOutcome.regEq_refl _
    · rename_i src; cases isBigIntWord (env src)
      · exact ih _ _ _
      · exact ExecOutcome.regEq_refl _
theorem evalBlock_congr (blk : List IrInstr) (e1 e2 : Reg → Word) (f1 f2 : CpuFlags)
    (he : ∀ r, e1 r = e2 r) : (evalBlock blk e1 f1).regEq (evalBlock blk e2 f2) := by
  have hfun : e1 = e2 := funext he; subst hfun; exact evalBlock_flag_indep blk e1 f1 f2
private theorem updateFacts_models {facts : Reg → TagFact} {env : Reg → Word}
    (hm : ∀ r, (facts r).models (env r)) {dst : Reg} {f : TagFact} {v : Word} (hv : f.models v) :
    ∀ r, (updateReg facts dst f r).models (updateReg env dst v r) := by
  intro r; unfold updateReg; by_cases h : r = dst <;> simp [h, hv, hm]

theorem stepFlow_sound (st : FlagFlowState) (ins : IrInstr)
    (env env' : Reg → Word) (fl fl' : CpuFlags)
    (hm : st.models env fl) (heval : evalInstr ins env fl = .ok env' fl') :
    (stepFlow st ins).models env' fl' := by
  cases ins with
  | mov dst src =>
    simp only [evalInstr, ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
    exact ⟨updateFacts_models hm.1 (hm.1 src), invalidateFlag_sound hm.2 dst _⟩
  | const64 dst imm =>
    simp only [evalInstr, ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
    refine ⟨updateFacts_models hm.1 ?_, invalidateFlag_sound hm.2 dst _⟩
    unfold constTagFact; split; · trivial
    · next hnb => exact ⟨Int.le_refl _, Int.le_refl _, Bool.eq_false_iff.mpr hnb⟩
  | sdivConst dst src c =>
    simp only [evalInstr] at heval; split at heval; · cases heval
    · simp only [ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
      refine ⟨updateFacts_models hm.1 ?_, trivial⟩
      split; · next hfit =>
        have hb := TagFact.fitsDivModSelect_sound _ _ _ (hm.1 src) hfit
        rw [bounded_sdiv64_eq_select _ _ hb.1 hb.2.1 hb.2.2]
        unfold selectDiv64; split <;> exact ⟨by decide, by decide, by decide⟩
      · trivial
  | sremConst dst src c =>
    simp only [evalInstr] at heval; split at heval; · cases heval
    · simp only [ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
      refine ⟨updateFacts_models hm.1 ?_, trivial⟩
      unfold remTagFact; split; · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        have hb := TagFact.fitsDivModSelect_sound _ _ _ (hm.1 src) hcond.1
        rw [bounded_srem64_eq_select _ _ hb.1 hb.2.1 hb.2.2]
        exact selectMod64_models hb (of_decide_eq_true hcond.2)
      · trivial
  | selectDivConst dst _ _ =>
    simp only [evalInstr, ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
    refine ⟨updateFacts_models hm.1 ?_, trivial⟩
    unfold selectDiv64; split <;> exact ⟨by decide, by decide, by decide⟩
  | selectModConst dst src c =>
    simp only [evalInstr, ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
    refine ⟨updateFacts_models hm.1 ?_, trivial⟩
    unfold remTagFact; split; · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      exact selectMod64_models (TagFact.fitsDivModSelect_sound _ _ _ (hm.1 src) hcond.1)
        (of_decide_eq_true hcond.2)
    · trivial
  | checkBigInt src =>
    simp only [evalInstr] at heval; split at heval; · cases heval
    · next hnb =>
      simp only [ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
      have hf := Bool.eq_false_iff.mpr hnb; refine ⟨fun r => ?_, ⟨hf, rfl⟩⟩
      unfold stepFlow updateReg; simp only; by_cases h : r = src
      · subst h; simp only [↓reduceIte]; split; · exact hm.1 r
        · exact hf
      · simp [h, hm.1]
  | clobberFlags dst _ _ =>
    simp only [evalInstr, ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
    exact ⟨updateFacts_models hm.1 trivial, trivial⟩
  | nop =>
    simp only [evalInstr, ExecOutcome.ok.injEq] at heval; rcases heval with ⟨rfl, rfl⟩; exact hm

private theorem div_no_trap_of_pos {c : Word} (hc : 0 < c.toInt) :
    (c == 0#64) = false ∧ (c == BitVec.allOnes 64) = false := by
  refine ⟨beq_false_of_ne (fun h => by rw [h] at hc; simp at hc), beq_false_of_ne (fun h => ?_)⟩
  have hm1 : c.toInt = -1 := by rw [h]; decide
  omega

theorem rewriteInstrA8_sound (st : FlagFlowState) (ins : IrInstr)
    (env : Reg → Word) (fl : CpuFlags) (hm : st.models env fl) :
    (evalInstr ins env fl).regEq (evalInstr (rewriteInstrA8 st ins) env fl) := by
  cases ins with
  | sdivConst dst src c =>
    simp only [rewriteInstrA8]; split; · next hfit =>
      have hb := TagFact.fitsDivModSelect_sound _ _ _ (hm.1 src) hfit
      have ⟨h0, hm1⟩ := div_no_trap_of_pos hb.1
      simp only [evalInstr, h0, hm1, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ExecOutcome.regEq]
      intro r; rw [bounded_sdiv64_eq_select _ _ hb.1 hb.2.1 hb.2.2]
    · exact ExecOutcome.regEq_refl _
  | sremConst dst src c =>
    simp only [rewriteInstrA8]; split; · next hfit =>
      have hb := TagFact.fitsDivModSelect_sound _ _ _ (hm.1 src) hfit
      have ⟨h0, hm1⟩ := div_no_trap_of_pos hb.1
      simp only [evalInstr, h0, hm1, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ExecOutcome.regEq]
      intro r; rw [bounded_srem64_eq_select _ _ hb.1 hb.2.1 hb.2.2]
    · exact ExecOutcome.regEq_refl _
  | checkBigInt src =>
    simp only [rewriteInstrA8]; split; · next hel =>
      have hnb := canElideBigIntCheck_sound st src env fl hm hel
      simp only [evalInstr, hnb, Bool.false_eq_true, ↓reduceIte, ExecOutcome.regEq]; intro _; trivial
    · exact ExecOutcome.regEq_refl _
  | mov _ _ | const64 _ _ | selectDivConst _ _ _ | selectModConst _ _ _
  | clobberFlags _ _ _ | nop => exact ExecOutcome.regEq_refl _

theorem ftlcA8Pass_sound (st : FlagFlowState) (blk : List IrInstr)
    (env : Reg → Word) (fl : CpuFlags) (hm : st.models env fl) :
    (evalBlock blk env fl).regEq (evalBlock (ftlcA8Pass false st blk) env fl) := by
  simp only [ftlcA8Pass, Bool.false_eq_true, ↓reduceIte]
  induction blk generalizing st env fl with
  | nil => exact fun _ => rfl
  | cons ins rest ih =>
    simp only [ftlcA8PassAux, evalBlock]
    have hstep := rewriteInstrA8_sound st ins env fl hm
    cases ho : evalInstr ins env fl <;> cases hr : evalInstr (rewriteInstrA8 st ins) env fl <;>
    simp only [ho, hr, ExecOutcome.regEq] at hstep ⊢
    · rename_i e1 f1 e2 f2
      have h1 := ih (stepFlow st ins) e1 f1 (stepFlow_sound st ins env e1 fl f1 hm ho)
      have h2 := evalBlock_congr (ftlcA8PassAux (stepFlow st ins) rest) e1 e2 f1 f2 hstep
      cases hb1 : evalBlock rest e1 f1 <;>
      cases hb2 : evalBlock (ftlcA8PassAux (stepFlow st ins) rest) e1 f1 <;>
      cases hb3 : evalBlock (ftlcA8PassAux (stepFlow st ins) rest) e2 f2 <;>
      simp [ExecOutcome.regEq, hb1, hb2, hb3] at h1 h2 ⊢
      · intro r; rw [h1 r, h2 r]
      · exact h1.trans h2
    · exact hstep
theorem ftlcA8Pass_cryptosafe_identity (st : FlagFlowState) (blk : List IrInstr) :
    ftlcA8Pass true st blk = blk := rfl

/-! ## 4. Executable Counterexample Refutations & Positive Witnesses -/
theorem ce_div_upper_bound_violated : Int.tdiv 10 5 ≠ selectDiv 10 5 := by decide
theorem ce_mod_upper_bound_violated : Int.tmod 10 5 ≠ selectMod 10 5 := by decide
theorem ce_div_negative_x_violated : Int.tdiv (-6) 5 ≠ selectDiv (-6) 5 := by decide
theorem ce_div_negative_divisor_violated : Int.tdiv 3 (-5) ≠ selectDiv 3 (-5) := by decide
theorem ce_div_zero_trap_mismatch :
    ¬ (evalInstr (.sdivConst 1 0 0#64) (fun _ => 0#64) ⟨false, false⟩).regEq
      (evalInstr (.selectDivConst 1 0 0#64) (fun _ => 0#64) ⟨false, false⟩) := by
  simp [evalInstr, ExecOutcome.regEq]
theorem ce_bigint_elision_unsound_without_fact :
    let tagged : Word := BI_TAG_HI32 <<< BI_TAG_HI32_SHIFT
    ¬ (evalInstr (.checkBigInt 0) (fun _ => tagged) ⟨false, false⟩).regEq
      (evalInstr .nop (fun _ => tagged) ⟨false, false⟩) := by
  simp [evalInstr, isBigIntWord, BI_TAG_HI32, BI_TAG_HI32_SHIFT, ExecOutcome.regEq]
theorem ce_flag_clobber_invalidates_tag :
    let tagged : Word := BI_TAG_HI32 <<< BI_TAG_HI32_SHIFT
    let st0 : FlagFlowState := ⟨fun _ => .nonBigInt, .testedNonBigInt 0⟩
    canElideBigIntCheck (stepFlow st0 (.clobberFlags 0 0 tagged)) 0 = false := by decide
theorem witness_ftlcA8_pass_and_cryptosafe :
    let st0 : FlagFlowState := ⟨fun _ => .unknown, .none⟩
    let blk : List IrInstr :=
      [.const64 0 9#64, .checkBigInt 0, .sdivConst 1 0 5#64, .sremConst 2 0 5#64, .checkBigInt 2]
    ftlcA8Pass false st0 blk =
      [.const64 0 9#64, .nop, .selectDivConst 1 0 5#64, .selectModConst 2 0 5#64, .nop] ∧
    ftlcA8Pass true st0 blk = blk := by decide

/-! ## 5. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/--
info: 'ZedFtlcA8.bounded_tdiv_eq_select' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms bounded_tdiv_eq_select
/--
info: 'ZedFtlcA8.bounded_sdiv64_eq_select' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bounded_sdiv64_eq_select
/--
info: 'ZedFtlcA8.bounded_srem64_eq_select' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bounded_srem64_eq_select
/--
info: 'ZedFtlcA8.small_range_nonBigInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms small_range_nonBigInt
/--
info: 'ZedFtlcA8.ftlcA8Pass_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ftlcA8Pass_sound
/--
info: 'ZedFtlcA8.ftlcA8Pass_cryptosafe_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ftlcA8Pass_cryptosafe_identity
end ZedFtlcA8
