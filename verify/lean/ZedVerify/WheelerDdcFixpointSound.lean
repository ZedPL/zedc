/-
  ZedVerify.WheelerDdcFixpointSound — Zero-trust Lean 4 (`--trust=0`) soundness proofs for
  Zed's Stage1->Stage2==Stage3 self-hosting bootstrap fixpoint and David Wheeler's Diverse
  Double-Compiling (DDC) trusting-trust certification:
  1. Abstract deterministic compiler model `compile : Compiler → Source → Binary` with
     observable execution `exec` and functional/behavioral equivalence `BehEq`.
  2. Idempotent fixpoint theorem: `BehEq` between `stage0` and `stage1` on `S_comp` implies
     bit-identical `stage2 = stage3`, stability for all `k`, and seed-independent confluence.
  3. Wheeler DDC theorem: with trusted `T`, `B_T = T(S_comp)`, `B_1 = stage_A(S_comp)`,
     `B_2 = B_T(S_comp)`, `B_3 = B_1(S_comp)`, `B_4 = B_2(S_comp)`, bit-identity `B_3 = B_4`
     certifies `B_1` has no Ken Thompson trusting-trust backdoor relative to `T` and `B_3` is
     backdoor-free across all sources; strict DDC (`B_1 = B_3`) certifies `B_1` directly.
  4. Concrete two-toolchain positive control and 4 fail-closed negative controls.
-/

namespace ZedVerify.WheelerDdcFixpointSound

/-! ## Section 1: Abstract Deterministic Compiler Model & Behavioral Equivalence -/

/-- Abstract hermetic deterministic compiler and binary-execution model. -/
structure CompilerModel where
  Source   : Type
  Binary   : Type
  Compiler : Type
  Input    : Type
  Output   : Type
  compile  : Compiler → Source → Binary
  asComp   : Binary → Compiler
  exec     : Binary → Input → Output
  srcInput : Source → Input
  binOut   : Binary → Output
  binOut_inj : ∀ b₁ b₂ : Binary, binOut b₁ = binOut b₂ → b₁ = b₂
  compile_asComp_spec : ∀ b s, exec b (srcInput s) = binOut (compile (asComp b) s)

/-- Observable functional/behavioral equivalence of binaries (`BehEq`) and compilers. -/
def BehEq (M : CompilerModel) (b₁ b₂ : M.Binary) : Prop := ∀ x : M.Input, M.exec b₁ x = M.exec b₂ x
def CompBehEqOn (M : CompilerModel) (c₁ c₂ : M.Compiler) (s : M.Source) : Prop :=
  BehEq M (M.compile c₁ s) (M.compile c₂ s)
def CompBehEq (M : CompilerModel) (c₁ c₂ : M.Compiler) : Prop := ∀ s, CompBehEqOn M c₁ c₂ s

/-- Semantic specification faithfulness and sound compiler source (`SoundCompSrc`). -/
def ImplSpec (M : CompilerModel) (sem : M.Source → M.Input → M.Output)
    (s : M.Source) (b : M.Binary) : Prop := ∀ x : M.Input, M.exec b x = sem s x
def FaithfulOn (M : CompilerModel) (sem : M.Source → M.Input → M.Output)
    (c : M.Compiler) (s : M.Source) : Prop := ImplSpec M sem s (M.compile c s)
def Faithful (M : CompilerModel) (sem : M.Source → M.Input → M.Output) (c : M.Compiler) : Prop :=
  ∀ s, FaithfulOn M sem c s
def SoundCompSrc (M : CompilerModel) (sem : M.Source → M.Input → M.Output)
    (S_comp : M.Source) : Prop :=
  ∀ b : M.Binary, ImplSpec M sem S_comp b → Faithful M sem (M.asComp b)

/-- Theorem 1: `BehEq` and `CompBehEq` are equivalence relations. -/
theorem behEq_equiv (M : CompilerModel) :
    ((∀ b, BehEq M b b) ∧ (∀ b₁ b₂, BehEq M b₁ b₂ → BehEq M b₂ b₁) ∧
     (∀ b₁ b₂ b₃, BehEq M b₁ b₂ → BehEq M b₂ b₃ → BehEq M b₁ b₃)) ∧
    ((∀ c, CompBehEq M c c) ∧ (∀ c₁ c₂, CompBehEq M c₁ c₂ → CompBehEq M c₂ c₁) ∧
     (∀ c₁ c₂ c₃, CompBehEq M c₁ c₂ → CompBehEq M c₂ c₃ → CompBehEq M c₁ c₃)) :=
  ⟨⟨fun _ _ => rfl, fun _ _ h x => (h x).symm, fun _ _ _ h₁ h₂ x => (h₁ x).trans (h₂ x)⟩,
   ⟨fun _ _ _ => rfl, fun _ _ h s x => (h s x).symm,
    fun _ _ _ h₁ h₂ s x => (h₁ s x).trans (h₂ s x)⟩⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.behEq_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.behEq_equiv

/-- Theorem 2 (Behavioral-to-Bit-Identity Bridge): Behaviorally equivalent compiler
    binaries emit bit-identical outputs on every source `s`, even when `b₁ ≠ b₂`. -/
theorem behEq_compile_eq (M : CompilerModel) {b₁ b₂ : M.Binary}
    (hBeh : BehEq M b₁ b₂) (s : M.Source) :
    M.compile (M.asComp b₁) s = M.compile (M.asComp b₂) s := by
  apply M.binOut_inj; rw [← M.compile_asComp_spec b₁ s, ← M.compile_asComp_spec b₂ s]
  exact hBeh (M.srcInput s)
/-- info: 'ZedVerify.WheelerDdcFixpointSound.behEq_compile_eq' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.behEq_compile_eq

/-- Theorem 3: Any two compilers faithful on `S_comp` yield `BehEq` stage-1 binaries
    and bit-identical stage-2 binaries on every source `s`. -/
theorem faithful_stage2_bit_eq (M : CompilerModel)
    (sem : M.Source → M.Input → M.Output) (c₁ c₂ : M.Compiler) (S_comp : M.Source)
    (h₁ : FaithfulOn M sem c₁ S_comp) (h₂ : FaithfulOn M sem c₂ S_comp) :
    CompBehEqOn M c₁ c₂ S_comp ∧
    ∀ s : M.Source,
      M.compile (M.asComp (M.compile c₁ S_comp)) s =
      M.compile (M.asComp (M.compile c₂ S_comp)) s := by
  have hBeh : CompBehEqOn M c₁ c₂ S_comp := fun x => (h₁ x).trans (h₂ x).symm
  exact ⟨hBeh, fun s => behEq_compile_eq M hBeh s⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.faithful_stage2_bit_eq' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.faithful_stage2_bit_eq

/-! ## Section 2: Self-Hosting Bootstrap & Idempotent Fixpoint (`Stage2 == Stage3`) -/

/-- `k`-fold iterated self-compilation starting from binary `b` on `S_comp`. -/
def iterCompile (M : CompilerModel) (b : M.Binary) (S_comp : M.Source) : Nat → M.Binary
  | 0 => b
  | k + 1 => M.compile (M.asComp (iterCompile M b S_comp k)) S_comp

def stage1 (M : CompilerModel) (s0 : M.Compiler) (S : M.Source) : M.Binary := M.compile s0 S
def stage2 (M : CompilerModel) (s0 : M.Compiler) (S : M.Source) : M.Binary :=
  M.compile (M.asComp (stage1 M s0 S)) S
def stage3 (M : CompilerModel) (s0 : M.Compiler) (S : M.Source) : M.Binary :=
  M.compile (M.asComp (stage2 M s0 S)) S
def verifyFixpoint (M : CompilerModel) [DecidableEq M.Binary] (s0 : M.Compiler) (S : M.Source) :
    Bool := decide (stage2 M s0 S = stage3 M s0 S)

/-- Theorem 4 (Idempotent Fixpoint Lemma): If `stage0` and `stage1` are behaviorally
    equivalent on `S_comp`, then `stage2 = stage3` (bit-identical), even if `stage1 ≠ stage2`. -/
theorem stage2_eq_stage3_of_behEq (M : CompilerModel) (stage0 : M.Compiler) (S_comp : M.Source)
    (hBeh : CompBehEqOn M stage0 (M.asComp (stage1 M stage0 S_comp)) S_comp) :
    stage2 M stage0 S_comp = stage3 M stage0 S_comp ∧
    BehEq M (stage2 M stage0 S_comp) (stage1 M stage0 S_comp) :=
  ⟨behEq_compile_eq M hBeh S_comp, fun x => (hBeh x).symm⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.stage2_eq_stage3_of_behEq' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.stage2_eq_stage3_of_behEq

/-- Theorem 5 (All-Stage Fixpoint Stability): A 1-step self-compile fixpoint persists for
    all `k`; if `b` is `BehEq` to `b(S_comp)`, its successor is a fixpoint for all `k`. -/
theorem iterCompile_fixpoint_all (M : CompilerModel) (b : M.Binary) (S_comp : M.Source) :
    (M.compile (M.asComp b) S_comp = b → ∀ k : Nat, iterCompile M b S_comp k = b) ∧
    (BehEq M b (M.compile (M.asComp b) S_comp) →
      let b1 := M.compile (M.asComp b) S_comp
      b1 = M.compile (M.asComp b1) S_comp ∧ ∀ k : Nat, iterCompile M b1 S_comp k = b1) := by
  have hFix : ∀ x : M.Binary, M.compile (M.asComp x) S_comp = x →
      ∀ k : Nat, iterCompile M x S_comp k = x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ n ih => show M.compile (M.asComp (iterCompile M x S_comp n)) S_comp = x; rw [ih, hx]
  refine ⟨hFix b, fun hBeh => ?_⟩
  have hEq := behEq_compile_eq M hBeh S_comp
  exact ⟨hEq, hFix (M.compile (M.asComp b) S_comp) hEq.symm⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.iterCompile_fixpoint_all' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.iterCompile_fixpoint_all

/-- Theorem 6 (Semantic-Faithfulness Fixpoint): If `stage0` faithfully compiles sound
    `S_comp`, then `stage2 = stage3`, `stage2` is faithful, and all stages equal `stage2`. -/
theorem stage2_eq_stage3_from_spec (M : CompilerModel)
    (sem : M.Source → M.Input → M.Output) (stage0 : M.Compiler) (S_comp : M.Source)
    (hStage0 : FaithfulOn M sem stage0 S_comp) (hSound : SoundCompSrc M sem S_comp) :
    CompBehEqOn M stage0 (M.asComp (stage1 M stage0 S_comp)) S_comp ∧
    stage2 M stage0 S_comp = stage3 M stage0 S_comp ∧
    Faithful M sem (M.asComp (stage2 M stage0 S_comp)) ∧
    ∀ k : Nat, iterCompile M (stage2 M stage0 S_comp) S_comp k = stage2 M stage0 S_comp := by
  have hF1 := hSound _ hStage0
  have hBeh : CompBehEqOn M stage0 (M.asComp (stage1 M stage0 S_comp)) S_comp :=
    fun x => (hStage0 x).trans (hF1 S_comp x).symm
  have h23 := (stage2_eq_stage3_of_behEq M stage0 S_comp hBeh).1
  exact ⟨hBeh, h23, hSound _ (hF1 S_comp),
    (iterCompile_fixpoint_all M (stage2 M stage0 S_comp) S_comp).1 h23.symm⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.stage2_eq_stage3_from_spec' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.stage2_eq_stage3_from_spec

/-- Theorem 7 (Seed-Independent Confluence): Two seeds with `BehEq` stage-1 outputs
    converge to bit-identical stage-2, stage-3, and all subsequent iterated binaries. -/
theorem bootstrap_confluence (M : CompilerModel)
    (seedA seedB : M.Compiler) (S_comp : M.Source)
    (hEq1 : CompBehEqOn M seedA seedB S_comp) :
    stage2 M seedA S_comp = stage2 M seedB S_comp ∧
    stage3 M seedA S_comp = stage3 M seedB S_comp ∧
    ∀ k : Nat,
      iterCompile M (stage2 M seedA S_comp) S_comp k =
      iterCompile M (stage2 M seedB S_comp) S_comp k := by
  have h2 : stage2 M seedA S_comp = stage2 M seedB S_comp := behEq_compile_eq M hEq1 S_comp
  exact ⟨h2, by unfold stage3; rw [h2], fun k => by rw [h2]⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.bootstrap_confluence' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.bootstrap_confluence

/-! ## Section 3: Wheeler Diverse Double-Compiling (DDC) Soundness & Trusting Trust -/

/-- Wheeler DDC instance pairing trusted compiler `T`, candidate `stageA`, and `S_comp`. -/
structure DdcRun (M : CompilerModel) where
  T      : M.Compiler
  stageA : M.Compiler
  S_comp : M.Source

def DdcRun.B_T {M : CompilerModel} (r : DdcRun M) : M.Binary := M.compile r.T r.S_comp
def DdcRun.B_1 {M : CompilerModel} (r : DdcRun M) : M.Binary := M.compile r.stageA r.S_comp
def DdcRun.B_2 {M : CompilerModel} (r : DdcRun M) : M.Binary := M.compile (M.asComp r.B_T) r.S_comp
def DdcRun.B_3 {M : CompilerModel} (r : DdcRun M) : M.Binary := M.compile (M.asComp r.B_1) r.S_comp
def DdcRun.B_4 {M : CompilerModel} (r : DdcRun M) : M.Binary := M.compile (M.asComp r.B_2) r.S_comp

/-- General backdoor, Ken Thompson trusting-trust backdoor, and self-reproducing Trojan. -/
def HasBackdoorRel (M : CompilerModel) (B_ref B : M.Binary) : Prop :=
  ∃ s : M.Source, ¬ BehEq M (M.compile (M.asComp B) s) (M.compile (M.asComp B_ref) s)
def HasTrustingTrustBackdoor (M : CompilerModel) (S_comp : M.Source) (B_ref B : M.Binary) : Prop :=
  HasBackdoorRel M B_ref (M.compile (M.asComp B) S_comp)
def IsSelfReproTrojan (M : CompilerModel) (S_comp : M.Source) (B_ref B : M.Binary) : Prop :=
  M.compile (M.asComp B) S_comp = B ∧ HasBackdoorRel M B_ref B

/-- Computable Wheeler DDC gate (`B_2 = B_4 ∧ B_3 = B_4`) and strict gate (`∧ B_1 = B_3`). -/
def verifyWheelerDdc (M : CompilerModel) [DecidableEq M.Binary] (r : DdcRun M) : Bool :=
  decide (r.B_2 = r.B_4) && decide (r.B_3 = r.B_4)
def verifyWheelerDdcStrict (M : CompilerModel) [DecidableEq M.Binary] (r : DdcRun M) : Bool :=
  verifyWheelerDdc M r && decide (r.B_1 = r.B_3)

/-- Theorem 8 (Trusted Branch Fixpoint): Trusted `T` reaches `B_2 = B_4`, `BehEq B_4 B_T`,
    and `B_3 = B_4 ↔ B_3 = B_2`. -/
theorem ddc_trusted_fixpoint (M : CompilerModel) (r : DdcRun M)
    (hT : CompBehEqOn M r.T (M.asComp r.B_T) r.S_comp) :
    r.B_2 = r.B_4 ∧ BehEq M r.B_4 r.B_T ∧ (r.B_3 = r.B_4 ↔ r.B_3 = r.B_2) := by
  have hFix := stage2_eq_stage3_of_behEq M r.T r.S_comp hT
  have h24 : r.B_2 = r.B_4 := hFix.1
  exact ⟨h24, by rw [← h24]; exact hFix.2, ⟨fun h => h.trans h24.symm, fun h => h.trans h24⟩⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.ddc_trusted_fixpoint' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.ddc_trusted_fixpoint

/-- Theorem 9 (DDC Certifies `B_3` Clean Across All Sources): Under trusted `T`, `B_3 = B_4`
    certifies `B_3 = B_2`, `BehEq B_3 B_T`, bit-identical compilation to `B_T`, zero
    backdoors in `B_3`, and fixpoint `B_3(S_comp) = B_3`. -/
theorem wheeler_ddc_certifies_b3 (M : CompilerModel) (r : DdcRun M)
    (hT : CompBehEqOn M r.T (M.asComp r.B_T) r.S_comp) (h34 : r.B_3 = r.B_4) :
    r.B_3 = r.B_2 ∧ BehEq M r.B_3 r.B_T ∧
    (∀ s : M.Source, M.compile (M.asComp r.B_3) s = M.compile (M.asComp r.B_T) s) ∧
    ¬ HasBackdoorRel M r.B_T r.B_3 ∧ M.compile (M.asComp r.B_3) r.S_comp = r.B_3 := by
  have hTF := ddc_trusted_fixpoint M r hT
  have h32 : r.B_3 = r.B_2 := hTF.2.2.mp h34
  have hBeh3T : BehEq M r.B_3 r.B_T := by rw [h34]; exact hTF.2.1
  have hComp : ∀ s, M.compile (M.asComp r.B_3) s = M.compile (M.asComp r.B_T) s :=
    fun s => behEq_compile_eq M hBeh3T s
  exact ⟨h32, hBeh3T, hComp, fun ⟨s, hne⟩ => hne (fun _ => by rw [hComp s]),
    by rw [hComp r.S_comp]; exact h32.symm⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_certifies_b3' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_certifies_b3

/-- Theorem 10 (Wheeler DDC Main Soundness Theorem): Under trusted independent `T`,
    `B_3 = B_4` certifies `B_1` has NO Ken Thompson trusting-trust backdoor relative to `T`,
    compiles `S_comp` bit-identically to `B_T`, and stabilizes at `B_4` forever. -/
theorem wheeler_ddc_no_trusting_trust (M : CompilerModel) (r : DdcRun M)
    (hT : CompBehEqOn M r.T (M.asComp r.B_T) r.S_comp) (h34 : r.B_3 = r.B_4) :
    ¬ HasTrustingTrustBackdoor M r.S_comp r.B_T r.B_1 ∧
    M.compile (M.asComp r.B_1) r.S_comp = M.compile (M.asComp r.B_T) r.S_comp ∧
    ∀ k : Nat, iterCompile M r.B_3 r.S_comp k = r.B_4 := by
  have hC := wheeler_ddc_certifies_b3 M r hT h34
  exact ⟨hC.2.2.2.1, hC.1,
    fun k => by rw [(iterCompile_fixpoint_all M r.B_3 r.S_comp).1 hC.2.2.2.2 k, h34]⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_no_trusting_trust' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_no_trusting_trust

/-- Theorem 11 (Universal Trojan Detection): Any self-reproducing Trojan in `B_1` fools
    standalone `stage2 = stage3`, yet MUST break Wheeler DDC (`B_3 ≠ B_4`) for trusted `T`. -/
theorem self_repro_trojan_breaks_ddc (M : CompilerModel) (r : DdcRun M)
    (hT : CompBehEqOn M r.T (M.asComp r.B_T) r.S_comp)
    (hTroj : IsSelfReproTrojan M r.S_comp r.B_T r.B_1) :
    HasTrustingTrustBackdoor M r.S_comp r.B_T r.B_1 ∧
    stage2 M r.stageA r.S_comp = stage3 M r.stageA r.S_comp ∧
    r.B_3 ≠ r.B_4 := by
  have hTT : HasTrustingTrustBackdoor M r.S_comp r.B_T r.B_1 := by
    unfold HasTrustingTrustBackdoor; rw [hTroj.1]; exact hTroj.2
  have hFool : stage2 M r.stageA r.S_comp = stage3 M r.stageA r.S_comp := by
    change r.B_3 = M.compile (M.asComp r.B_3) r.S_comp
    have h31 : r.B_3 = r.B_1 := hTroj.1
    rw [h31]; exact hTroj.1.symm
  exact ⟨hTT, hFool, fun h34 => (wheeler_ddc_no_trusting_trust M r hT h34).1 hTT⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.self_repro_trojan_breaks_ddc' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.self_repro_trojan_breaks_ddc

/-- Theorem 12 (Strict DDC Certifies `B_1` Directly): `B_3 = B_4 ∧ B_1 = B_3` certifies
    `B_1 = B_2 = B_4`, `BehEq B_1 B_T`, and zero backdoors in `B_1` on any source. -/
theorem wheeler_ddc_strict_b1 (M : CompilerModel) (r : DdcRun M)
    (hT : CompBehEqOn M r.T (M.asComp r.B_T) r.S_comp)
    (h34 : r.B_3 = r.B_4) (h13 : r.B_1 = r.B_3) :
    r.B_1 = r.B_2 ∧ r.B_1 = r.B_4 ∧ BehEq M r.B_1 r.B_T ∧ ¬ HasBackdoorRel M r.B_T r.B_1 := by
  have hC := wheeler_ddc_certifies_b3 M r hT h34
  exact ⟨h13.trans hC.1, h13.trans h34, h13 ▸ hC.2.1, h13 ▸ hC.2.2.2.1⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_strict_b1' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_strict_b1

/-- Theorem 13 (End-to-End Semantic DDC Soundness): Faithful `T` on sound `S_comp` plus
    `B_3 = B_4` yields `B_2 = B_4`, `Faithful B_3`, and no trusting-trust backdoor in `B_1`. -/
theorem wheeler_ddc_spec_sound (M : CompilerModel)
    (sem : M.Source → M.Input → M.Output) (r : DdcRun M)
    (hT : FaithfulOn M sem r.T r.S_comp) (hSound : SoundCompSrc M sem r.S_comp)
    (h34 : r.B_3 = r.B_4) :
    r.B_2 = r.B_4 ∧ Faithful M sem (M.asComp r.B_3) ∧
    ¬ HasTrustingTrustBackdoor M r.S_comp r.B_T r.B_1 := by
  have hSpec := stage2_eq_stage3_from_spec M sem r.T r.S_comp hT hSound
  have hC := wheeler_ddc_certifies_b3 M r hSpec.1 h34
  exact ⟨hSpec.2.1, hC.1.symm ▸ hSpec.2.2.1, (wheeler_ddc_no_trusting_trust M r hSpec.1 h34).1⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_spec_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_spec_sound

/-- Theorem 14 (Diverse Trusted-Compiler Consensus): Any two independent trusted compilers
    `T₁, T₂` faithful on `S_comp` yield bit-identical `B_2`, `B_4`, and equivalent DDC checks. -/
theorem wheeler_ddc_diverse_agree (M : CompilerModel)
    (sem : M.Source → M.Input → M.Output) (T₁ T₂ stageA : M.Compiler) (S_comp : M.Source)
    (hT₁ : FaithfulOn M sem T₁ S_comp) (hT₂ : FaithfulOn M sem T₂ S_comp) :
    let r₁ : DdcRun M := ⟨T₁, stageA, S_comp⟩
    let r₂ : DdcRun M := ⟨T₂, stageA, S_comp⟩
    r₁.B_2 = r₂.B_2 ∧ r₁.B_4 = r₂.B_4 ∧ (r₁.B_3 = r₁.B_4 ↔ r₂.B_3 = r₂.B_4) := by
  have h2 := (faithful_stage2_bit_eq M sem T₁ T₂ S_comp hT₁ hT₂).2 S_comp
  have h4 : M.compile (M.asComp (M.compile (M.asComp (M.compile T₁ S_comp)) S_comp)) S_comp =
      M.compile (M.asComp (M.compile (M.asComp (M.compile T₂ S_comp)) S_comp)) S_comp := by
    rw [h2]
  exact ⟨h2, h4, ⟨fun h => h.trans h4, fun h => h.trans h4.symm⟩⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_diverse_agree' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.wheeler_ddc_diverse_agree

/-- Theorem 15 (Computable DDC Verifier Soundness): Soundness of `verifyWheelerDdc`
    and `verifyWheelerDdcStrict` for any decidable binary equality. -/
theorem verifyWheelerDdc_sound (M : CompilerModel) [DecidableEq M.Binary] (r : DdcRun M)
    (hT : CompBehEqOn M r.T (M.asComp r.B_T) r.S_comp) :
    (verifyWheelerDdc M r = true →
      ¬ HasTrustingTrustBackdoor M r.S_comp r.B_T r.B_1 ∧
      ¬ HasBackdoorRel M r.B_T r.B_3 ∧ r.B_3 = r.B_2) ∧
    (verifyWheelerDdcStrict M r = true →
      ¬ HasBackdoorRel M r.B_T r.B_1 ∧ BehEq M r.B_1 r.B_T) := by
  constructor
  · intro h; unfold verifyWheelerDdc at h
    cases hd24 : decide (r.B_2 = r.B_4) <;> cases hd34 : decide (r.B_3 = r.B_4) <;>
      simp [hd24, hd34] at h
    have h34 := of_decide_eq_true hd34
    have hC := wheeler_ddc_certifies_b3 M r hT h34
    exact ⟨(wheeler_ddc_no_trusting_trust M r hT h34).1, hC.2.2.2.1, hC.1⟩
  · intro h; unfold verifyWheelerDdcStrict verifyWheelerDdc at h
    cases hd24 : decide (r.B_2 = r.B_4) <;> cases hd34 : decide (r.B_3 = r.B_4) <;>
      cases hd13 : decide (r.B_1 = r.B_3) <;> simp [hd24, hd34, hd13] at h
    have hS := wheeler_ddc_strict_b1 M r hT (of_decide_eq_true hd34) (of_decide_eq_true hd13)
    exact ⟨hS.2.2.2, hS.2.2.1⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.verifyWheelerDdc_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.verifyWheelerDdc_sound

/-! ## Section 4: Concrete Two-Toolchain Model & Positive Control -/

inductive MiniSrc where | compSrc | loginSrc | appSrc deriving DecidableEq, Repr
inductive CodegenTag where | refToolchain | zedToolchain deriving DecidableEq, Repr
inductive MiniBin where
  | compBin (tag : CodegenTag) (trojan : Bool) (selfRepro : Bool)
  | loginBin (tag : CodegenTag) (backdoored : Bool)
  | appBin (tag : CodegenTag) | invalidBin
  deriving DecidableEq, Repr
inductive MiniComp where | trustedRef | singleShotInjector | fromBin (b : MiniBin) deriving DecidableEq, Repr
inductive MiniInput where
  | compileSrc (s : MiniSrc) | authCheck (pw : Bool) | runApp deriving DecidableEq, Repr
inductive MiniOutput where
  | emitted (b : MiniBin) | authResult (ok : Bool) | appResult (code : Nat) | invalidOp
  deriving DecidableEq, Repr

def miniCompileBin : MiniBin → MiniSrc → MiniBin
  | .compBin _ t r, .compSrc  => .compBin .zedToolchain (t && r) (t && r)
  | .compBin _ t _, .loginSrc => .loginBin .zedToolchain t
  | .compBin _ _ _, .appSrc   => .appBin .zedToolchain
  | _, _                      => .invalidBin

def miniCompile : MiniComp → MiniSrc → MiniBin
  | .trustedRef, .compSrc          => .compBin .refToolchain false false
  | .trustedRef, .loginSrc         => .loginBin .refToolchain false
  | .trustedRef, .appSrc           => .appBin .refToolchain
  | .singleShotInjector, .compSrc  => .compBin .zedToolchain true false
  | .singleShotInjector, .loginSrc => .loginBin .zedToolchain false
  | .singleShotInjector, .appSrc   => .appBin .zedToolchain
  | .fromBin b, s                  => miniCompileBin b s

def miniExec : MiniBin → MiniInput → MiniOutput
  | b, .compileSrc s               => .emitted (miniCompileBin b s)
  | .loginBin _ bd, .authCheck pw  => .authResult (pw || bd)
  | .appBin _, .runApp             => .appResult 0
  | _, _                           => .invalidOp

def miniSem : MiniSrc → MiniInput → MiniOutput
  | .compSrc, .compileSrc s => .emitted (miniCompileBin (.compBin .zedToolchain false false) s)
  | .loginSrc, .compileSrc _ => .emitted .invalidBin
  | .loginSrc, .authCheck v  => .authResult v
  | .appSrc, .compileSrc _   => .emitted .invalidBin
  | .appSrc, .runApp         => .appResult 0
  | _, _                     => .invalidOp

abbrev miniModel : CompilerModel :=
  { Source := MiniSrc, Binary := MiniBin, Compiler := MiniComp,
    Input := MiniInput, Output := MiniOutput,
    compile := miniCompile, asComp := MiniComp.fromBin, exec := miniExec,
    srcInput := MiniInput.compileSrc, binOut := MiniOutput.emitted,
    binOut_inj := fun _ _ h => MiniOutput.emitted.inj h, compile_asComp_spec := fun _ _ => rfl }

/-- Theorem 16 (Positive Control): `.trustedRef` is faithful and `.compSrc` is sound;
    heterogeneous bootstrap yields `stage1 ≠ stage2`, `BehEq stage1 stage2`, `stage2 = stage3`,
    and clean Wheeler DDC passes both gates with zero backdoors. -/
theorem pos_ctrl_bootstrap_and_ddc :
    let rClean : DdcRun miniModel := ⟨.trustedRef, .fromBin (.compBin .zedToolchain false false), .compSrc⟩
    Faithful miniModel miniSem .trustedRef ∧ SoundCompSrc miniModel miniSem .compSrc ∧
    stage1 miniModel .trustedRef .compSrc ≠ stage2 miniModel .trustedRef .compSrc ∧
    BehEq miniModel (stage1 miniModel .trustedRef .compSrc)
                    (stage2 miniModel .trustedRef .compSrc) ∧
    stage2 miniModel .trustedRef .compSrc = stage3 miniModel .trustedRef .compSrc ∧
    verifyFixpoint miniModel .trustedRef .compSrc = true ∧
    rClean.B_T ≠ rClean.B_1 ∧ rClean.B_3 = rClean.B_4 ∧
    verifyWheelerDdc miniModel rClean = true ∧ verifyWheelerDdcStrict miniModel rClean = true ∧
    ¬ HasTrustingTrustBackdoor miniModel .compSrc rClean.B_T rClean.B_1 ∧
    ¬ HasBackdoorRel miniModel rClean.B_T rClean.B_1 := by
  have hF : Faithful miniModel miniSem .trustedRef := by
    intro s x; cases s <;> cases x with
    | compileSrc s' => cases s' <;> rfl | authCheck v => cases v <;> rfl | runApp => rfl
  have hS : SoundCompSrc miniModel miniSem .compSrc := by
    intro b hb s x
    have hC := MiniOutput.emitted.inj (hb (.compileSrc s))
    show miniExec (miniCompileBin b s) x = miniSem s x; rw [hC]
    cases s <;> cases x with
    | compileSrc s' => cases s' <;> rfl | authCheck v => cases v <;> rfl | runApp => rfl
  have hSpec := stage2_eq_stage3_from_spec miniModel miniSem .trustedRef .compSrc (hF .compSrc) hS
  let rClean : DdcRun miniModel := ⟨.trustedRef, .fromBin (.compBin .zedToolchain false false), .compSrc⟩
  have hClean := wheeler_ddc_strict_b1 miniModel rClean hSpec.1 rfl rfl
  have hNoTT := (wheeler_ddc_no_trusting_trust miniModel rClean hSpec.1 rfl).1
  exact ⟨hF, hS, by decide, hSpec.1, rfl, rfl, by decide, rfl, rfl, rfl, hNoTT, hClean.2.2.2⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.pos_ctrl_bootstrap_and_ddc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.pos_ctrl_bootstrap_and_ddc

/-! ## Section 5: Fail-Closed Negative Controls -/

/-- Negative Control 1 (Self-Reproducing Ken Thompson Trojan): Fools `stage2 = stage3`
    while backdooring `loginSrc`, yet breaks Wheeler DDC (`B_3 ≠ B_4`, rejected). -/
theorem neg_ctrl_trojan_breaks_ddc :
    let rTroj : DdcRun miniModel := ⟨.trustedRef, .fromBin (.compBin .zedToolchain true true), .compSrc⟩
    stage2 miniModel rTroj.stageA .compSrc = stage3 miniModel rTroj.stageA .compSrc ∧
    verifyFixpoint miniModel rTroj.stageA .compSrc = true ∧
    IsSelfReproTrojan miniModel .compSrc rTroj.B_T rTroj.B_1 ∧
    HasTrustingTrustBackdoor miniModel .compSrc rTroj.B_T rTroj.B_1 ∧
    miniExec (miniCompile (.fromBin rTroj.B_3) .loginSrc) (.authCheck false) = .authResult true ∧
    miniExec (miniCompile (.fromBin rTroj.B_T) .loginSrc) (.authCheck false) = .authResult false ∧
    rTroj.B_3 ≠ rTroj.B_4 ∧ verifyWheelerDdc miniModel rTroj = false := by
  let rTroj : DdcRun miniModel := ⟨.trustedRef, .fromBin (.compBin .zedToolchain true true), .compSrc⟩
  have hBd : HasBackdoorRel miniModel rTroj.B_T rTroj.B_1 :=
    ⟨.loginSrc, fun hBeh => Bool.noConfusion (MiniOutput.authResult.inj (hBeh (.authCheck false)))⟩
  have hTroj : IsSelfReproTrojan miniModel .compSrc rTroj.B_T rTroj.B_1 := ⟨rfl, hBd⟩
  have hDet := self_repro_trojan_breaks_ddc miniModel rTroj pos_ctrl_bootstrap_and_ddc.2.2.2.1 hTroj
  exact ⟨hDet.2.1, rfl, hTroj, hDet.1, rfl, rfl, hDet.2.2, rfl⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.neg_ctrl_trojan_breaks_ddc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.neg_ctrl_trojan_breaks_ddc

/-- Negative Control 2 (Single-Shot Non-Reproducing Trojan): `B_3 = B_4` certifies clean
    `B_3` and no trusting-trust backdoor, while `B_1` still backdoors `loginSrc` and fails
    strict `B_1 = B_3`. -/
theorem neg_ctrl_single_shot_trojan :
    let rSingle : DdcRun miniModel := ⟨.trustedRef, .singleShotInjector, .compSrc⟩
    rSingle.B_3 = rSingle.B_4 ∧ verifyWheelerDdc miniModel rSingle = true ∧
    ¬ HasTrustingTrustBackdoor miniModel .compSrc rSingle.B_T rSingle.B_1 ∧
    ¬ HasBackdoorRel miniModel rSingle.B_T rSingle.B_3 ∧
    HasBackdoorRel miniModel rSingle.B_T rSingle.B_1 ∧
    rSingle.B_1 ≠ rSingle.B_3 ∧ verifyWheelerDdcStrict miniModel rSingle = false := by
  let rSingle : DdcRun miniModel := ⟨.trustedRef, .singleShotInjector, .compSrc⟩
  have hT := pos_ctrl_bootstrap_and_ddc.2.2.2.1
  have hC := wheeler_ddc_certifies_b3 miniModel rSingle hT rfl
  have hNoTT := (wheeler_ddc_no_trusting_trust miniModel rSingle hT rfl).1
  have hBd1 : HasBackdoorRel miniModel rSingle.B_T rSingle.B_1 :=
    ⟨.loginSrc, fun hBeh => Bool.noConfusion (MiniOutput.authResult.inj (hBeh (.authCheck false)))⟩
  exact ⟨rfl, rfl, hNoTT, hC.2.2.2.1, hBd1, by decide, rfl⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.neg_ctrl_single_shot_trojan' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.neg_ctrl_single_shot_trojan

/-- Negative Control 3 (Colluding Untrusted `T`): Sharing the Trojan in `T` fools both DDC
    gates, yet `T` is unfaithful and `B_3` backdoors `loginSrc` (independence is essential). -/
theorem neg_ctrl_colluding_T_evades :
    let trojComp : MiniComp := .fromBin (.compBin .zedToolchain true true)
    let rCol : DdcRun miniModel := ⟨trojComp, trojComp, .compSrc⟩
    rCol.B_3 = rCol.B_4 ∧ verifyWheelerDdc miniModel rCol = true ∧
    verifyWheelerDdcStrict miniModel rCol = true ∧
    ¬ FaithfulOn miniModel miniSem rCol.T .compSrc ∧
    miniExec (miniCompile (.fromBin rCol.B_3) .loginSrc) (.authCheck false) ≠
      miniSem .loginSrc (.authCheck false) := by
  let trojComp : MiniComp := .fromBin (.compBin .zedToolchain true true)
  let rCol : DdcRun miniModel := ⟨trojComp, trojComp, .compSrc⟩
  refine ⟨rfl, rfl, rfl, fun hF => ?_, by decide⟩
  cases MiniOutput.emitted.inj (hF (.compileSrc .compSrc))
/-- info: 'ZedVerify.WheelerDdcFixpointSound.neg_ctrl_colluding_T_evades' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.neg_ctrl_colluding_T_evades

/-- Non-hermetic compiler model embedding build timestamp `ts` in each emitted artifact. -/
def stampedCompile (ts : Nat) (c : MiniComp) (s : MiniSrc) : MiniBin × Nat := (miniCompile c s, ts)

/-- Negative Control 4 (Non-Hermetic Timestamp Injection): Distinct timestamps `ts₁ ≠ ts₂`
    break both `stage2 = stage3` and `B_3 = B_4` even for clean compilers. -/
theorem neg_ctrl_nondet_breaks_ddc (ts₁ ts₂ : Nat) (hNe : ts₁ ≠ ts₂) :
    let cleanStage1 := miniCompile .trustedRef .compSrc
    let cleanStage2 := miniCompile (.fromBin cleanStage1) .compSrc
    stampedCompile ts₁ (.fromBin cleanStage1) .compSrc ≠
      stampedCompile ts₂ (.fromBin cleanStage2) .compSrc ∧
    stampedCompile ts₁ (.fromBin (.compBin .zedToolchain false false)) .compSrc ≠
      stampedCompile ts₂ (.fromBin cleanStage2) .compSrc :=
  ⟨fun h => by cases h; exact hNe rfl, fun h => by cases h; exact hNe rfl⟩
/-- info: 'ZedVerify.WheelerDdcFixpointSound.neg_ctrl_nondet_breaks_ddc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.WheelerDdcFixpointSound.neg_ctrl_nondet_breaks_ddc

end ZedVerify.WheelerDdcFixpointSound
