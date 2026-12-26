/-
  Wave 74 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptSevenPassPipelineWireMonotoneSound.lean

  `IrFuncSummary` Feature-Bitmask Gating Soundness for Wiring the 7
  Beyond-Perceus / SROA / Stack-Promote / Multi-Reg-Return Passes into `ir_opt_pipeline`:
  Formalizes Zed's single-scan `O(n)` `IrFuncSummary` feature bitmask, the 7-pass
  wiring gate specifications (`beyondPerceus`, `sroaFipUnbox`, `sroaRecordUnbox`,
  `zeroAliasSroa`, `sroaStackAgg`, `escapeStackPromote`, `multivalRegRet`),
  `ir_validate` fail-closed rollback, and verbatim `@cryptosafe` preservation:
    1. Gate Monotonicity:
       - Upward monotonicity in `IrFuncSummary` feature bitmasks and op counts
         (adding non-`@cryptosafe` features/instructions can never disable an
         enabled gate — zero false negatives under feature over-approximation).
       - Contravariant/covariant monotonicity in `(reqAll, reqAny)` gate masks.
    2. `ir_validate` Fail-Closed Rollback:
       - Any candidate IR failing `irValidate` is deterministically rolled back
         to the pre-pass valid `IrFunc` and cached `IrFuncSummary`, preserving
         `irValidate = true` across arbitrary (even adversarial) pass implementations.
    3. `@cryptosafe` Preservation:
       - Every `@cryptosafe` function sets `HAS_CRYPTOSAFE` in `IrFuncSummary`,
         forcing `gateShouldRun = false` for all 7 passes and guaranteeing
         verbatim identity (`out.func = f`, `passesRun = 0`, `passesSkipped = 7`).
    4. Summary-Cache Sync & Gated-vs-Ungated Parity:
       - Recomputing `IrFuncSummary` on every committed mutation keeps the cached
         summary synchronized with the live `IrFunc`, yielding exact bit-for-bit
         parity between the gated and ungated validated 7-pass pipelines whenever
         each pass respects its gate specification.

  Structure:
    - Section 1: 22-bit `IR_SUM` Feature Bitmask Algebra & `IrFuncSummary` Gate Logic.
    - Section 2: Concrete Low-ZIR Function Model, Single-Scan Summarizer, and
                 Decidable `irValidate` Structural Checker.
    - Section 3: The 7 Wired Passes, Gate Specifications, and Gate Monotonicity Theorems.
    - Section 4: `ir_validate` Fail-Closed Rollback, Summary Synchronization, and
                 7-Pass Pipeline Composition & Parity Theorems.
    - Section 5: Verbatim `@cryptosafe` Preservation Theorems.
    - Section 6: Master Soundness Theorem, Positive End-to-End Witnesses, and
                 4 Constructive Negative-Control Counterexample Theorems.
    - Section 7: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptSevenPassPipelineWireMonotoneSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptSevenPassPipelineWireMonotoneSound.lean
-/

namespace ZedVerify.OptSevenPassPipelineWireMonotoneSound

/-! ## Section 1: 22-bit `IR_SUM` Feature Bitmask Algebra & `IrFuncSummary` Gate Logic -/

/-- 22-bit feature bitmask matching `IR_SUM` in `zed/selfhost/stage1_driver/ir_opt_summary.zed`. -/
abbrev FeatMask := BitVec 22

def bitMultiBlk     : FeatMask := 1#22 <<< 0
def bitBackedge     : FeatMask := 1#22 <<< 1
def bitFloat        : FeatMask := 1#22 <<< 2
def bitDivMod       : FeatMask := 1#22 <<< 3
def bitCall         : FeatMask := 1#22 <<< 4
def bitExtCall      : FeatMask := 1#22 <<< 5
def bitRcCall       : FeatMask := 1#22 <<< 6
def bitArrCall      : FeatMask := 1#22 <<< 7
def bitMapSetCall   : FeatMask := 1#22 <<< 8
def bitLoadStore    : FeatMask := 1#22 <<< 9
def bitSelectCmp    : FeatMask := 1#22 <<< 10
def bitBlockParam   : FeatMask := 1#22 <<< 11
def bitCryptosafe   : FeatMask := 1#22 <<< 12
def bitIndirectCall : FeatMask := 1#22 <<< 13
def bitStrBytesCall : FeatMask := 1#22 <<< 14
def bitBoxCall      : FeatMask := 1#22 <<< 15
def bitStore        : FeatMask := 1#22 <<< 16
def bitTailCall     : FeatMask := 1#22 <<< 17
def bitGe3Blk       : FeatMask := 1#22 <<< 18
def bitF64Ext       : FeatMask := 1#22 <<< 19
def bitSliceCall    : FeatMask := 1#22 <<< 20
def bitRcPairCall   : FeatMask := 1#22 <<< 21

/-- Bitwise subset order on feature masks: every bit set in `a` is set in `b`. -/
def maskSub (a b : FeatMask) : Prop :=
  (a &&& b) = a

/-- Decidable Boolean check for `maskSub`. -/
def maskSubB (a b : FeatMask) : Bool :=
  (a &&& b) == a

theorem maskSub_iff_getLsbD (a b : FeatMask) :
    maskSub a b ↔ ∀ i : Nat, i < 22 → a.getLsbD i = true → b.getLsbD i = true := by
  unfold maskSub
  constructor
  · intro h i hi ha
    have hget := congrArg (fun x => x.getLsbD i) h
    simp [BitVec.getLsbD_and, ha] at hget
    exact hget
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    cases ha : a.getLsbD i
    · simp
    · simp [h i hi ha]

theorem maskSub_refl (a : FeatMask) : maskSub a a := by
  rw [maskSub_iff_getLsbD]
  intro _ _ h
  exact h

theorem maskSub_trans {a b c : FeatMask} (hab : maskSub a b) (hbc : maskSub b c) :
    maskSub a c := by
  rw [maskSub_iff_getLsbD] at hab hbc ⊢
  intro i hi ha
  exact hbc i hi (hab i hi ha)

theorem maskSub_zero_left (a : FeatMask) : maskSub 0#22 a := by
  rw [maskSub_iff_getLsbD]
  intro i _ h
  simp at h

theorem maskSub_or_left (a b : FeatMask) : maskSub a (a ||| b) := by
  rw [maskSub_iff_getLsbD]
  intro i _ ha
  simp [BitVec.getLsbD_or, ha]

theorem maskSub_or_right (a b : FeatMask) : maskSub b (a ||| b) := by
  rw [maskSub_iff_getLsbD]
  intro i _ hb
  simp [BitVec.getLsbD_or, hb]

theorem maskSub_or_mono {a b c d : FeatMask} (hac : maskSub a c) (hbd : maskSub b d) :
    maskSub (a ||| b) (c ||| d) := by
  rw [maskSub_iff_getLsbD] at hac hbd ⊢
  intro i hi h
  rw [BitVec.getLsbD_or] at h ⊢
  cases ha : a.getLsbD i
  · simp [ha] at h
    simp [hbd i hi h]
  · simp [hac i hi ha]

theorem mask_ne_zero_iff_exists_bit (m : FeatMask) :
    m ≠ 0#22 ↔ ∃ i : Nat, i < 22 ∧ m.getLsbD i = true := by
  constructor
  · intro hne
    exact Classical.byContradiction fun hnone => by
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_zero]
      cases hm : m.getLsbD i
      · rfl
      · exfalso
        exact hnone ⟨i, hi, hm⟩
  · rintro ⟨i, _, hi⟩ heq
    have hget := congrArg (fun x => x.getLsbD i) heq
    simp [hi] at hget

/-- Single-scan `O(n)` Low-ZIR function summary matching `IrFuncSummary` in `ir_opt_summary.zed`. -/
structure IrFuncSummary where
  flags : FeatMask
  numOps : Nat
  numBlocks : Nat
  deriving DecidableEq, Repr

/-- Returns `true` iff any bit in `bit` is set in `s.flags`. -/
def summaryHas (s : IrFuncSummary) (bit : FeatMask) : Bool :=
  (s.flags &&& bit) != 0#22

/-- Returns `true` iff all bits in `mask` are set in `s.flags`. -/
def summaryHasAll (s : IrFuncSummary) (mask : FeatMask) : Bool :=
  (s.flags &&& mask) == mask

/-- Returns `true` iff any bit in `mask` is set in `s.flags`. -/
def summaryHasAny (s : IrFuncSummary) (mask : FeatMask) : Bool :=
  (s.flags &&& mask) != 0#22

/-- Feature gate requirement pair `(reqAll, reqAny)` for a per-function pipeline pass. -/
structure GateReq where
  reqAll : FeatMask
  reqAny : FeatMask
  deriving DecidableEq, Repr

/--
  Evaluates whether a per-function pass requiring `reqAll` (AND) and `reqAny` (OR)
  should run on `s`. Directly models `gate_should_run` in `ir_opt_summary.zed`:
    `!summary_has(s, HAS_CRYPTOSAFE) && s.num_ops > 0
      && (req_all == 0 || summary_has_all(s, req_all))
      && (req_any == 0 || summary_has_any(s, req_any))`
-/
def gateShouldRun (s : IrFuncSummary) (req : GateReq) : Bool :=
  (!summaryHas s bitCryptosafe) &&
  decide (s.numOps > 0) &&
  (req.reqAll == 0#22 || summaryHasAll s req.reqAll) &&
  (req.reqAny == 0#22 || summaryHasAny s req.reqAny)

theorem summaryHasAll_iff_maskSub (s : IrFuncSummary) (mask : FeatMask) :
    summaryHasAll s mask = true ↔ maskSub mask s.flags := by
  unfold summaryHasAll maskSub
  rw [beq_iff_eq, BitVec.and_comm]

theorem summaryHasAny_iff_exists_bit (s : IrFuncSummary) (mask : FeatMask) :
    summaryHasAny s mask = true ↔
      ∃ i : Nat, i < 22 ∧ s.flags.getLsbD i = true ∧ mask.getLsbD i = true := by
  unfold summaryHasAny
  rw [bne_iff_ne, mask_ne_zero_iff_exists_bit]
  constructor
  · rintro ⟨i, hi, hbit⟩
    rw [BitVec.getLsbD_and, Bool.and_eq_true] at hbit
    exact ⟨i, hi, hbit.1, hbit.2⟩
  · rintro ⟨i, hi, hs, hm⟩
    exact ⟨i, hi, by rw [BitVec.getLsbD_and, hs, hm]; rfl⟩

theorem summaryHasAll_monotone_flags {s1 s2 : IrFuncSummary} {mask : FeatMask}
    (hsub : maskSub s1.flags s2.flags) (hall : summaryHasAll s1 mask = true) :
    summaryHasAll s2 mask = true := by
  rw [summaryHasAll_iff_maskSub] at hall ⊢
  exact maskSub_trans hall hsub

theorem summaryHasAny_monotone_flags {s1 s2 : IrFuncSummary} {mask : FeatMask}
    (hsub : maskSub s1.flags s2.flags) (hany : summaryHasAny s1 mask = true) :
    summaryHasAny s2 mask = true := by
  rw [summaryHasAny_iff_exists_bit] at hany ⊢
  rcases hany with ⟨i, hi, hs1, hm⟩
  rw [maskSub_iff_getLsbD] at hsub
  exact ⟨i, hi, hsub i hi hs1, hm⟩

theorem summaryHasAll_antitone_req {s : IrFuncSummary} {m1 m2 : FeatMask}
    (hsub : maskSub m1 m2) (hall : summaryHasAll s m2 = true) :
    summaryHasAll s m1 = true := by
  rw [summaryHasAll_iff_maskSub] at hall ⊢
  exact maskSub_trans hsub hall

theorem summaryHasAny_monotone_req {s : IrFuncSummary} {m1 m2 : FeatMask}
    (hsub : maskSub m1 m2) (hany : summaryHasAny s m1 = true) :
    summaryHasAny s m2 = true := by
  rw [summaryHasAny_iff_exists_bit] at hany ⊢
  rcases hany with ⟨i, hi, hs, hm1⟩
  rw [maskSub_iff_getLsbD] at hsub
  exact ⟨i, hi, hs, hsub i hi hm1⟩

/--
  Core Gate Monotonicity Theorem (Upward Monotonicity in `IrFuncSummary`):
  If `s1.flags ⊆ s2.flags`, `s1.numOps ≤ s2.numOps`, and `s2` is not `@cryptosafe`,
  then any gate enabled on `s1` remains enabled on `s2`.
-/
theorem gateShouldRun_monotone_summary {s1 s2 : IrFuncSummary} (req : GateReq)
    (hflags : maskSub s1.flags s2.flags)
    (hops : s1.numOps ≤ s2.numOps)
    (hnc : summaryHas s2 bitCryptosafe = false)
    (hrun : gateShouldRun s1 req = true) :
    gateShouldRun s2 req = true := by
  unfold gateShouldRun at hrun ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrun ⊢
  rcases hrun with ⟨⟨⟨_, hpos1⟩, hall1⟩, hany1⟩
  refine ⟨⟨⟨hnc, Nat.lt_of_lt_of_le hpos1 hops⟩, ?_⟩, ?_⟩
  · cases hall1 with
    | inl hz => exact Or.inl hz
    | inr ha => exact Or.inr (summaryHasAll_monotone_flags hflags ha)
  · cases hany1 with
    | inl hz => exact Or.inl hz
    | inr ha => exact Or.inr (summaryHasAny_monotone_flags hflags ha)

/--
  Gate Antitonicity in `reqAll`:
  Weakening `reqAll` (`req'.reqAll ⊆ req.reqAll`) while holding `reqAny` fixed
  can only enable more runs (never falsely skip).
-/
theorem gateShouldRun_antitone_reqAll {s : IrFuncSummary} {req req' : GateReq}
    (hsub : maskSub req'.reqAll req.reqAll)
    (hanyEq : req'.reqAny = req.reqAny)
    (hrun : gateShouldRun s req = true) :
    gateShouldRun s req' = true := by
  unfold gateShouldRun at hrun ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrun ⊢
  rcases hrun with ⟨⟨⟨hnc, hpos⟩, hall⟩, hany⟩
  refine ⟨⟨⟨hnc, hpos⟩, ?_⟩, by rw [hanyEq]; exact hany⟩
  cases hall with
  | inl hz =>
      have hzeq : req.reqAll = 0#22 := beq_iff_eq.mp hz
      rw [hzeq] at hsub
      have hreq'z : req'.reqAll = 0#22 := by
        unfold maskSub at hsub
        simpa using hsub.symm
      exact Or.inl (beq_iff_eq.mpr hreq'z)
  | inr ha =>
      exact Or.inr (summaryHasAll_antitone_req hsub ha)

/--
  Gate Monotonicity in `reqAny`:
  Broadening a non-zero `reqAny` (`req.reqAny ⊆ req'.reqAny`) while holding `reqAll` fixed
  can only enable more runs (never falsely skip).
-/
theorem gateShouldRun_monotone_reqAny {s : IrFuncSummary} {req req' : GateReq}
    (hallEq : req'.reqAll = req.reqAll)
    (hsub : maskSub req.reqAny req'.reqAny)
    (hnz : req.reqAny ≠ 0#22)
    (hrun : gateShouldRun s req = true) :
    gateShouldRun s req' = true := by
  unfold gateShouldRun at hrun ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrun ⊢
  rcases hrun with ⟨⟨⟨hnc, hpos⟩, hall⟩, hany⟩
  refine ⟨⟨⟨hnc, hpos⟩, by rw [hallEq]; exact hall⟩, ?_⟩
  cases hany with
  | inl hz =>
      exact absurd (beq_iff_eq.mp hz) hnz
  | inr ha =>
      exact Or.inr (summaryHasAny_monotone_req hsub ha)

/--
  `@cryptosafe` Gate Kill-Switch:
  Whenever `bitCryptosafe` is set in `s.flags`, `gateShouldRun` returns `false`
  unconditionally for every gate requirement `(reqAll, reqAny)`.
-/
theorem gateShouldRun_cryptosafe_false (s : IrFuncSummary) (req : GateReq)
    (hcs : summaryHas s bitCryptosafe = true) :
    gateShouldRun s req = false := by
  unfold gateShouldRun
  simp [hcs]

/-! ## Section 2: Concrete Low-ZIR Function Model, Single-Scan Summarizer & `irValidate` -/

/-- Concrete Low-ZIR instruction subset covering scalar, RC/box, SROA, call, and CFG ops. -/
inductive IrOp where
  | constI64 (val : Int)
  | addI64 (lhs rhs : Nat)
  | faddF64 (lhs rhs : Nat)
  | divI64 (lhs rhs : Nat)
  | selectCmp (cond tVal fVal : Nat)
  | blockParam
  | loadField (base : Nat) (fieldIdx : Nat)
  | storeField (base : Nat) (fieldIdx : Nat) (val : Nat)
  | boxAlloc (words : Nat)
  | stackAlloc (words : Nat)
  | rcDup (src : Nat)
  | rcDrop (src : Nat)
  | callDirect (callee : Nat) (arg : Nat)
  | callWordMultiRet (callee : Nat) (arg : Nat)
  | callIndirect (fnPtr : Nat)
  | tailCall (callee : Nat)
  | jmp (targetBlk : Nat) (isBackedge : Bool)
  | ret (val : Nat)
  | retWord (lo hi : Nat)
  | invalidOp
  deriving DecidableEq, Repr

/-- Feature bitmask contributed by one instruction, mirroring `op_feature_bits` in `ir_opt_summary.zed`. -/
def opFeatureBits : IrOp → FeatMask
  | .constI64 _           => 0#22
  | .addI64 _ _           => 0#22
  | .faddF64 _ _          => bitFloat
  | .divI64 _ _           => bitDivMod
  | .selectCmp _ _ _      => bitSelectCmp
  | .blockParam           => bitBlockParam
  | .loadField _ _        => bitLoadStore
  | .storeField _ _ _     => bitLoadStore ||| bitStore
  | .boxAlloc _           => bitCall ||| bitExtCall ||| bitBoxCall ||| bitRcCall
  | .stackAlloc _         => bitLoadStore
  | .rcDup _              => bitCall ||| bitExtCall ||| bitRcCall ||| bitRcPairCall
  | .rcDrop _             => bitCall ||| bitExtCall ||| bitRcCall ||| bitRcPairCall
  | .callDirect _ _       => bitCall
  | .callWordMultiRet _ _ => bitCall
  | .callIndirect _       => bitCall ||| bitIndirectCall
  | .tailCall _           => bitCall ||| bitTailCall
  | .jmp _ true           => bitBackedge
  | .jmp _ false          => 0#22
  | .ret _                => 0#22
  | .retWord _ _          => 0#22
  | .invalidOp            => 0#22

theorem opFeatureBits_no_cryptosafe (op : IrOp) :
    (opFeatureBits op &&& bitCryptosafe) = 0#22 := by
  cases op with
  | jmp _ b => cases b <;> (dsimp [opFeatureBits]; decide)
  | _ => dsimp [opFeatureBits]; decide

/-- Concrete Low-ZIR function representation for pipeline verification. -/
structure IrFunc where
  cryptosafe : Bool
  numBlocks : Nat
  ops : List IrOp
  deriving DecidableEq, Repr

/-- Header-level feature bits derived from `cryptosafe` and `numBlocks`. -/
def headerFeatureBits (f : IrFunc) : FeatMask :=
  (if f.cryptosafe then bitCryptosafe else 0#22) |||
  (if f.numBlocks > 1 then bitMultiBlk else 0#22) |||
  (if f.numBlocks ≥ 3 then bitGe3Blk else 0#22)

/-- Single-scan bitwise-OR accumulation of `opFeatureBits` over an instruction list. -/
def scanOpsFlags : List IrOp → FeatMask
  | [] => 0#22
  | op :: rest => opFeatureBits op ||| scanOpsFlags rest

/-- Single-scan `O(n)` function summarizer matching `ir_summarize_func_fast`. -/
def summarizeFunc (f : IrFunc) : IrFuncSummary :=
  { flags := headerFeatureBits f ||| scanOpsFlags f.ops
    numOps := f.ops.length
    numBlocks := f.numBlocks }

theorem scanOpsFlags_no_cryptosafe (ops : List IrOp) :
    (scanOpsFlags ops &&& bitCryptosafe) = 0#22 := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      unfold scanOpsFlags
      rw [BitVec.and_or_distrib_right, opFeatureBits_no_cryptosafe op, ih]
      rfl

theorem scanOpsFlags_append (xs ys : List IrOp) :
    scanOpsFlags (xs ++ ys) = scanOpsFlags xs ||| scanOpsFlags ys := by
  induction xs with
  | nil => simp [scanOpsFlags]
  | cons x rest ih =>
      simp [scanOpsFlags, ih, BitVec.or_assoc]

theorem opFeatureBits_sub_scanOpsFlags {op : IrOp} {ops : List IrOp} (hmem : op ∈ ops) :
    maskSub (opFeatureBits op) (scanOpsFlags ops) := by
  induction ops with
  | nil => cases hmem
  | cons x rest ih =>
      simp only [List.mem_cons] at hmem
      unfold scanOpsFlags
      cases hmem with
      | inl heq =>
          subst heq
          exact maskSub_or_left (opFeatureBits op) (scanOpsFlags rest)
      | inr htail =>
          exact maskSub_trans (ih htail) (maskSub_or_right (opFeatureBits x) (scanOpsFlags rest))

theorem scanOpsFlags_monotone_subset {xs ys : List IrOp}
    (hsub : ∀ op, op ∈ xs → op ∈ ys) :
    maskSub (scanOpsFlags xs) (scanOpsFlags ys) := by
  induction xs with
  | nil =>
      exact maskSub_zero_left (scanOpsFlags ys)
  | cons x rest ih =>
      change maskSub (opFeatureBits x ||| scanOpsFlags rest) (scanOpsFlags ys)
      have hx : maskSub (opFeatureBits x) (scanOpsFlags ys) :=
        opFeatureBits_sub_scanOpsFlags (hsub x (List.mem_cons_self ..))
      have hrest : maskSub (scanOpsFlags rest) (scanOpsFlags ys) :=
        ih (fun op hop => hsub op (List.mem_cons_of_mem x hop))
      have hor := maskSub_or_mono hx hrest
      have hidem : (scanOpsFlags ys ||| scanOpsFlags ys) = scanOpsFlags ys := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp
      rw [hidem] at hor
      exact hor

theorem headerFeatureBits_cryptosafe_bit (f : IrFunc) :
    (headerFeatureBits f &&& bitCryptosafe) =
      if f.cryptosafe then bitCryptosafe else 0#22 := by
  unfold headerFeatureBits
  cases f.cryptosafe <;> cases h1 : decide (f.numBlocks > 1) <;> cases h3 : decide (f.numBlocks ≥ 3)
  all_goals
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h3
    simp [h1, h3]
    try rfl

/-- Exact correspondence: `HAS_CRYPTOSAFE` is set in `summarizeFunc f` iff `f.cryptosafe = true`. -/
theorem summarizeFunc_cryptosafe_iff (f : IrFunc) :
    summaryHas (summarizeFunc f) bitCryptosafe = f.cryptosafe := by
  unfold summaryHas summarizeFunc
  rw [BitVec.and_or_distrib_right, headerFeatureBits_cryptosafe_bit f, scanOpsFlags_no_cryptosafe]
  cases f.cryptosafe <;> rfl

theorem headerFeatureBits_monotone_blocks {f1 f2 : IrFunc}
    (hcs : f1.cryptosafe = false)
    (hblk : f1.numBlocks ≤ f2.numBlocks) :
    maskSub (headerFeatureBits f1) (headerFeatureBits f2) := by
  rw [maskSub_iff_getLsbD]
  intro i hi h1
  unfold headerFeatureBits at h1 ⊢
  simp only [hcs, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or] at h1
  have hlt1 : f1.numBlocks > 1 → f2.numBlocks > 1 := fun h => Nat.lt_of_lt_of_le h hblk
  have hge3 : f1.numBlocks ≥ 3 → f2.numBlocks ≥ 3 := fun h => Nat.le_trans h hblk
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at h1 ⊢
  rw [BitVec.getLsbD_or, Bool.or_eq_true]
  cases h1 with
  | inl hm =>
      by_cases hgt : f1.numBlocks > 1
      · simp only [hlt1 hgt, ↓reduceIte]
        simp only [hgt, ↓reduceIte] at hm
        exact Or.inl (Or.inr hm)
      · simp [hgt] at hm
  | inr hg =>
      by_cases h3 : f1.numBlocks ≥ 3
      · simp only [hge3 h3, ↓reduceIte]
        simp only [h3, ↓reduceIte] at hg
        exact Or.inr hg
      · simp [h3] at hg

/--
  Single-instruction structural validity check for `irValidate`:
  checks SSA def-before-use (`operand < idx`), valid jump target (`target < numBlocks`),
  and rejects `.invalidOp`.
-/
def validateOpAt (numBlocks : Nat) (idx : Nat) : IrOp → Bool
  | .constI64 _             => true
  | .addI64 lhs rhs         => decide (lhs < idx ∧ rhs < idx)
  | .faddF64 lhs rhs        => decide (lhs < idx ∧ rhs < idx)
  | .divI64 lhs rhs         => decide (lhs < idx ∧ rhs < idx)
  | .selectCmp c t e        => decide (c < idx ∧ t < idx ∧ e < idx)
  | .blockParam             => true
  | .loadField b _          => decide (b < idx)
  | .storeField b _ v       => decide (b < idx ∧ v < idx)
  | .boxAlloc w             => decide (w > 0)
  | .stackAlloc w           => decide (w > 0)
  | .rcDup src              => decide (src < idx)
  | .rcDrop src             => decide (src < idx)
  | .callDirect _ arg       => decide (arg < idx)
  | .callWordMultiRet _ arg => decide (arg < idx)
  | .callIndirect ptr       => decide (ptr < idx)
  | .tailCall _             => true
  | .jmp tgt _              => decide (tgt < numBlocks)
  | .ret v                  => decide (v < idx)
  | .retWord lo hi          => decide (lo < idx ∧ hi < idx)
  | .invalidOp              => false

/-- Helper checking all ops starting at SSA index `idx`. -/
def validateOpsFrom (numBlocks : Nat) : Nat → List IrOp → Bool
  | _, [] => true
  | idx, op :: rest => validateOpAt numBlocks idx op && validateOpsFrom numBlocks (idx + 1) rest

/-- Concrete decidable structural IR validator modeling `ir_validate` in `ir_validate.zed`. -/
def irValidate (f : IrFunc) : Bool :=
  decide (f.numBlocks > 0) && validateOpsFrom f.numBlocks 0 f.ops

/-! ## Section 3: The 7 Wired Passes, Gate Specs & Gate Monotonicity Theorems -/

/--
  The 7 Beyond-Perceus / SROA / Stack-Promote / Multi-Reg-Return passes
  wired into `ir_opt_pipeline`.
-/
inductive WiredPassId where
  | beyondPerceus      -- `ir_opt_v11_beyond_perceus`
  | sroaFipUnbox       -- `ir_opt_v11_sroa_fip_unbox`
  | sroaRecordUnbox    -- `ir_opt_v12_sroa_record_unbox`
  | zeroAliasSroa      -- `ir_opt_zero_alias_sroa`
  | sroaStackAgg       -- `ir_opt_sroa_stack_agg`
  | escapeStackPromote -- `ir_opt_v13_escape_stack_promote`
  | multivalRegRet     -- `ir_opt_multival_reg_ret`
  deriving DecidableEq, Repr

/-- Exact `IrFuncSummary` feature-bitmask gate specification for each of the 7 wired passes. -/
def passGateSpec : WiredPassId → GateReq
  | .beyondPerceus =>
      { reqAll := 0#22
        reqAny := bitRcCall ||| bitRcPairCall ||| bitBoxCall }
  | .sroaFipUnbox =>
      { reqAll := 0#22
        reqAny := bitBoxCall ||| bitRcPairCall }
  | .sroaRecordUnbox =>
      { reqAll := bitBoxCall
        reqAny := bitLoadStore ||| bitRcPairCall }
  | .zeroAliasSroa =>
      { reqAll := bitBoxCall
        reqAny := bitLoadStore }
  | .sroaStackAgg =>
      { reqAll := bitBoxCall
        reqAny := 0#22 }
  | .escapeStackPromote =>
      { reqAll := 0#22
        reqAny := bitBoxCall ||| bitRcCall }
  | .multivalRegRet =>
      { reqAll := 0#22
        reqAny := bitCall ||| bitBoxCall }

/-- Fixed pipeline wiring order for the 7 passes in `ir_opt_pipeline`. -/
def sevenPassOrder : List WiredPassId :=
  [ .beyondPerceus
  , .sroaFipUnbox
  , .sroaRecordUnbox
  , .zeroAliasSroa
  , .sroaStackAgg
  , .escapeStackPromote
  , .multivalRegRet ]

theorem sevenPassOrder_length : sevenPassOrder.length = 7 := rfl

/--
  Gate Monotonicity Across All 7 Wired Passes (Summary Level):
  For every `pid : WiredPassId`, if `s1.flags ⊆ s2.flags`, `s1.numOps ≤ s2.numOps`,
  and `s2` is not `@cryptosafe`, then `pid` being gated-on for `s1` implies it is
  gated-on for `s2`.
-/
theorem sevenPass_gate_monotone_summary (pid : WiredPassId) {s1 s2 : IrFuncSummary}
    (hflags : maskSub s1.flags s2.flags)
    (hops : s1.numOps ≤ s2.numOps)
    (hnc : summaryHas s2 bitCryptosafe = false)
    (hrun : gateShouldRun s1 (passGateSpec pid) = true) :
    gateShouldRun s2 (passGateSpec pid) = true :=
  gateShouldRun_monotone_summary (passGateSpec pid) hflags hops hnc hrun

/--
  Gate Monotonicity Across All 7 Wired Passes (Function / IR Level):
  If `f1` and `f2` are non-`@cryptosafe`, `f1.numBlocks ≤ f2.numBlocks`,
  every instruction in `f1.ops` appears in `f2.ops`, and `f1.ops.length ≤ f2.ops.length`,
  then any of the 7 wired passes enabled on `f1` is also enabled on `f2`.
-/
theorem sevenPass_gate_monotone_ir (pid : WiredPassId) {f1 f2 : IrFunc}
    (hnc1 : f1.cryptosafe = false)
    (hnc2 : f2.cryptosafe = false)
    (hblk : f1.numBlocks ≤ f2.numBlocks)
    (hsub : ∀ op, op ∈ f1.ops → op ∈ f2.ops)
    (hlen : f1.ops.length ≤ f2.ops.length)
    (hrun : gateShouldRun (summarizeFunc f1) (passGateSpec pid) = true) :
    gateShouldRun (summarizeFunc f2) (passGateSpec pid) = true := by
  apply sevenPass_gate_monotone_summary pid (s1 := summarizeFunc f1) (s2 := summarizeFunc f2)
  · exact maskSub_or_mono
      (headerFeatureBits_monotone_blocks hnc1 hblk)
      (scanOpsFlags_monotone_subset hsub)
  · exact hlen
  · rw [summarizeFunc_cryptosafe_iff f2, hnc2]
  · exact hrun

/--
  Gate Refinement Hierarchy Between SROA Passes:
  Whenever `zeroAliasSroa` is gated-on (`reqAll = bitBoxCall, reqAny = bitLoadStore`),
  both `sroaRecordUnbox` and `sroaStackAgg` are guaranteed to be gated-on too.
-/
theorem zeroAliasSroa_implies_sroaRecordUnbox (s : IrFuncSummary)
    (h : gateShouldRun s (passGateSpec .zeroAliasSroa) = true) :
    gateShouldRun s (passGateSpec .sroaRecordUnbox) = true := by
  apply gateShouldRun_monotone_reqAny (req := passGateSpec .zeroAliasSroa)
  · rfl
  · exact maskSub_or_left bitLoadStore bitRcPairCall
  · decide
  · exact h

theorem zeroAliasSroa_implies_sroaStackAgg (s : IrFuncSummary)
    (h : gateShouldRun s (passGateSpec .zeroAliasSroa) = true) :
    gateShouldRun s (passGateSpec .sroaStackAgg) = true := by
  unfold gateShouldRun passGateSpec at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨hnc, hpos⟩, hall⟩, _⟩
  exact ⟨⟨⟨hnc, hpos⟩, hall⟩, Or.inl rfl⟩

/-! ## Section 4: `ir_validate` Fail-Closed Rollback, Summary Sync & Pipeline Parity -/

/-- Single fail-closed validated pass wrapper: rolls back to `f` iff `irValidate (p f) = false`. -/
def runValidatedPass (p : IrFunc → IrFunc) (f : IrFunc) : IrFunc :=
  let cand := p f
  if irValidate cand then cand else f

theorem runValidatedPass_preserves_valid (p : IrFunc → IrFunc) (f : IrFunc)
    (hval : irValidate f = true) :
    irValidate (runValidatedPass p f) = true := by
  unfold runValidatedPass
  cases hc : irValidate (p f)
  · simp [hc, hval]
  · simp [hc]

theorem runValidatedPass_rollback_on_invalid (p : IrFunc → IrFunc) (f : IrFunc)
    (hinv : irValidate (p f) = false) :
    runValidatedPass p f = f := by
  unfold runValidatedPass
  simp [hinv]

/-- Pipeline execution counters matching `GateStats` plus rollback count. -/
structure PipelineStats where
  passesRun : Nat
  passesSkipped : Nat
  rollbacks : Nat
  summaryRecomputes : Nat
  summaryReuses : Nat
  deriving DecidableEq, Repr

def PipelineStats.zero : PipelineStats :=
  { passesRun := 0
    passesSkipped := 0
    rollbacks := 0
    summaryRecomputes := 0
    summaryReuses := 0 }

/-- State threaded across the 7-pass gated, fail-closed pipeline. -/
structure PipeState where
  func : IrFunc
  summary : IrFuncSummary
  stats : PipelineStats
  deriving DecidableEq, Repr

def PipeState.init (f : IrFunc) : PipeState :=
  { func := f
    summary := summarizeFunc f
    stats := { PipelineStats.zero with summaryRecomputes := 1 } }

/--
  Executes one gated, fail-closed pipeline step:
    1. Evaluates `gateShouldRun st.summary (passGateSpec pid)`.
    2. If `false`: skips pass, preserves `st.func` and `st.summary` verbatim.
    3. If `true`: runs `cand := impl pid st.func`, validates via `irValidate cand`:
       - Invalid (`false`): rolls back to `st.func` and `st.summary` (`rollbacks + 1`).
       - Valid (`true`) and unchanged (`cand == st.func`): keeps `st.summary` (`summaryReuses + 1`).
       - Valid (`true`) and mutated: commits `cand` and recomputes `summarizeFunc cand`.
-/
def runGatedValidatedStep (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId) : PipeState :=
  if gateShouldRun st.summary (passGateSpec pid) then
    let cand := impl pid st.func
    if irValidate cand then
      if cand == st.func then
        { func := st.func
          summary := st.summary
          stats := { st.stats with
            passesRun := st.stats.passesRun + 1
            summaryReuses := st.stats.summaryReuses + 1 } }
      else
        { func := cand
          summary := summarizeFunc cand
          stats := { st.stats with
            passesRun := st.stats.passesRun + 1
            summaryRecomputes := st.stats.summaryRecomputes + 1 } }
    else
      { func := st.func
        summary := st.summary
        stats := { st.stats with
          passesRun := st.stats.passesRun + 1
          rollbacks := st.stats.rollbacks + 1
          summaryReuses := st.stats.summaryReuses + 1 } }
  else
    { func := st.func
      summary := st.summary
      stats := { st.stats with
        passesSkipped := st.stats.passesSkipped + 1
        summaryReuses := st.stats.summaryReuses + 1 } }

/-- Runs a list of wired passes sequentially through `runGatedValidatedStep`. -/
def runGatedValidatedList (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (passes : List WiredPassId) : PipeState :=
  passes.foldl (runGatedValidatedStep impl) st

/-- Full 7-pass gated, fail-closed pipeline entry point. -/
def runSevenPassPipeline (impl : WiredPassId → IrFunc → IrFunc) (f : IrFunc) : PipeState :=
  runGatedValidatedList impl (PipeState.init f) sevenPassOrder

/-- Reference ungated validated pipeline (runs every pass with `irValidate` rollback, no gates). -/
def runUngatedValidatedList (impl : WiredPassId → IrFunc → IrFunc)
    (f : IrFunc) (passes : List WiredPassId) : IrFunc :=
  passes.foldl (fun cur pid => runValidatedPass (impl pid) cur) f

def runUngatedValidatedPipeline (impl : WiredPassId → IrFunc → IrFunc) (f : IrFunc) : IrFunc :=
  runUngatedValidatedList impl f sevenPassOrder

theorem gatedValidatedStep_preserves_valid (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId)
    (hval : irValidate st.func = true) :
    irValidate (runGatedValidatedStep impl st pid).func = true := by
  unfold runGatedValidatedStep
  cases hgate : gateShouldRun st.summary (passGateSpec pid)
  · simp [hval]
  · simp only [↓reduceIte]
    cases hc : irValidate (impl pid st.func)
    · simp [hval]
    · simp only [↓reduceIte]
      cases heq : (impl pid st.func == st.func)
      · simp [hc]
      · simp [hval]

theorem gatedValidatedStep_preserves_summary_sync (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId)
    (hsync : st.summary = summarizeFunc st.func) :
    (runGatedValidatedStep impl st pid).summary =
      summarizeFunc (runGatedValidatedStep impl st pid).func := by
  unfold runGatedValidatedStep
  cases hgate : gateShouldRun st.summary (passGateSpec pid)
  · simp [hsync]
  · simp only [↓reduceIte]
    cases hc : irValidate (impl pid st.func)
    · simp [hsync]
    · simp only [↓reduceIte]
      cases heq : (impl pid st.func == st.func)
      · simp
      · simp [hsync]

theorem gatedValidatedStep_rollback_on_invalid (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId)
    (hinv : irValidate (impl pid st.func) = false) :
    (runGatedValidatedStep impl st pid).func = st.func ∧
    (runGatedValidatedStep impl st pid).summary = st.summary := by
  unfold runGatedValidatedStep
  cases hgate : gateShouldRun st.summary (passGateSpec pid)
  · simp
  · simp [hinv]

theorem gatedValidatedList_preserves_valid (impl : WiredPassId → IrFunc → IrFunc)
    (passes : List WiredPassId) (st : PipeState)
    (hval : irValidate st.func = true) :
    irValidate (runGatedValidatedList impl st passes).func = true := by
  induction passes generalizing st with
  | nil => exact hval
  | cons pid rest ih =>
      unfold runGatedValidatedList
      simp only [List.foldl_cons]
      exact ih (runGatedValidatedStep impl st pid)
        (gatedValidatedStep_preserves_valid impl st pid hval)

theorem gatedValidatedList_preserves_summary_sync (impl : WiredPassId → IrFunc → IrFunc)
    (passes : List WiredPassId) (st : PipeState)
    (hsync : st.summary = summarizeFunc st.func) :
    (runGatedValidatedList impl st passes).summary =
      summarizeFunc (runGatedValidatedList impl st passes).func := by
  induction passes generalizing st with
  | nil => exact hsync
  | cons pid rest ih =>
      unfold runGatedValidatedList
      simp only [List.foldl_cons]
      exact ih (runGatedValidatedStep impl st pid)
        (gatedValidatedStep_preserves_summary_sync impl st pid hsync)

/--
  Fail-Closed Rollback Invariant Across the Entire 7-Pass Pipeline:
  Starting from any valid `IrFunc`, the 7-pass pipeline ALWAYS produces a valid `IrFunc`,
  regardless of how `impl` behaves (even if any or all passes emit corrupt IR).
-/
theorem sevenPassPipeline_preserves_valid (impl : WiredPassId → IrFunc → IrFunc)
    (f : IrFunc) (hval : irValidate f = true) :
    irValidate (runSevenPassPipeline impl f).func = true :=
  gatedValidatedList_preserves_valid impl sevenPassOrder (PipeState.init f) hval

/--
  Summary-Cache Synchronization Across the Entire 7-Pass Pipeline:
  The final cached `IrFuncSummary` always equals `summarizeFunc` of the final `IrFunc`.
-/
theorem sevenPassPipeline_summary_sync (impl : WiredPassId → IrFunc → IrFunc) (f : IrFunc) :
    (runSevenPassPipeline impl f).summary =
      summarizeFunc (runSevenPassPipeline impl f).func :=
  gatedValidatedList_preserves_summary_sync impl sevenPassOrder (PipeState.init f) rfl

/--
  Gate Soundness Contract for a Pass Implementation:
  A pass `p` respects gate requirement `req` if it is a no-op (`p f = f`) whenever
  `gateShouldRun (summarizeFunc f) req = false`.
-/
def PassRespectsGate (p : IrFunc → IrFunc) (req : GateReq) : Prop :=
  ∀ f : IrFunc, gateShouldRun (summarizeFunc f) req = false → p f = f

theorem gatedValidatedStep_eq_ungated_of_respectsGate (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId)
    (hsync : st.summary = summarizeFunc st.func)
    (hresp : PassRespectsGate (impl pid) (passGateSpec pid)) :
    (runGatedValidatedStep impl st pid).func = runValidatedPass (impl pid) st.func := by
  unfold runGatedValidatedStep runValidatedPass
  rw [hsync]
  cases hgate : gateShouldRun (summarizeFunc st.func) (passGateSpec pid)
  · have hnoop : impl pid st.func = st.func := hresp st.func hgate
    simp [hnoop]
  · simp only [↓reduceIte]
    cases hc : irValidate (impl pid st.func)
    · simp
    · simp only [↓reduceIte]
      cases heq : (impl pid st.func == st.func)
      · rfl
      · exact (beq_iff_eq.mp heq).symm

theorem gatedValidatedList_eq_ungated_of_respectsGate (impl : WiredPassId → IrFunc → IrFunc)
    (passes : List WiredPassId) (st : PipeState)
    (hsync : st.summary = summarizeFunc st.func)
    (hresp : ∀ pid, PassRespectsGate (impl pid) (passGateSpec pid)) :
    (runGatedValidatedList impl st passes).func =
      runUngatedValidatedList impl st.func passes := by
  induction passes generalizing st with
  | nil => rfl
  | cons pid rest ih =>
      unfold runGatedValidatedList runUngatedValidatedList
      simp only [List.foldl_cons]
      have hstep := gatedValidatedStep_eq_ungated_of_respectsGate impl st pid hsync (hresp pid)
      have hsync' := gatedValidatedStep_preserves_summary_sync impl st pid hsync
      have hrec := ih (runGatedValidatedStep impl st pid) hsync'
      rw [hstep] at hrec
      exact hrec

/--
  Exact Gated-vs-Ungated Pipeline Parity Theorem:
  When all 7 passes respect their `passGateSpec` contracts, the gated 7-pass pipeline
  produces the exact same `IrFunc` as the ungated validated 7-pass pipeline (zero drift).
-/
theorem sevenPassPipeline_gated_ungated_parity (impl : WiredPassId → IrFunc → IrFunc)
    (f : IrFunc)
    (hresp : ∀ pid, PassRespectsGate (impl pid) (passGateSpec pid)) :
    (runSevenPassPipeline impl f).func = runUngatedValidatedPipeline impl f :=
  gatedValidatedList_eq_ungated_of_respectsGate impl sevenPassOrder (PipeState.init f) rfl hresp

/-! ## Section 5: Verbatim `@cryptosafe` Preservation Theorems -/

theorem gatedValidatedStep_cryptosafe_verbatim (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId)
    (hsync : st.summary = summarizeFunc st.func)
    (hcs : st.func.cryptosafe = true) :
    (runGatedValidatedStep impl st pid).func = st.func ∧
    (runGatedValidatedStep impl st pid).summary = st.summary ∧
    (runGatedValidatedStep impl st pid).stats.passesRun = st.stats.passesRun ∧
    (runGatedValidatedStep impl st pid).stats.passesSkipped = st.stats.passesSkipped + 1 ∧
    (runGatedValidatedStep impl st pid).stats.rollbacks = st.stats.rollbacks := by
  have hhas : summaryHas st.summary bitCryptosafe = true := by
    rw [hsync, summarizeFunc_cryptosafe_iff, hcs]
  have hgate : gateShouldRun st.summary (passGateSpec pid) = false :=
    gateShouldRun_cryptosafe_false st.summary (passGateSpec pid) hhas
  unfold runGatedValidatedStep
  simp [hgate]

theorem gatedValidatedList_cryptosafe_verbatim (impl : WiredPassId → IrFunc → IrFunc)
    (passes : List WiredPassId) (st : PipeState)
    (hsync : st.summary = summarizeFunc st.func)
    (hcs : st.func.cryptosafe = true) :
    (runGatedValidatedList impl st passes).func = st.func ∧
    (runGatedValidatedList impl st passes).stats.passesRun = st.stats.passesRun ∧
    (runGatedValidatedList impl st passes).stats.passesSkipped =
      st.stats.passesSkipped + passes.length ∧
    (runGatedValidatedList impl st passes).stats.rollbacks = st.stats.rollbacks := by
  induction passes generalizing st with
  | nil =>
      simp [runGatedValidatedList]
  | cons pid rest ih =>
      unfold runGatedValidatedList
      simp only [List.foldl_cons, List.length_cons]
      have hst := gatedValidatedStep_cryptosafe_verbatim impl st pid hsync hcs
      rcases hst with ⟨hfn, hsum, hrun, hskip, hrb⟩
      have hsync' : (runGatedValidatedStep impl st pid).summary =
          summarizeFunc (runGatedValidatedStep impl st pid).func := by
        rw [hsum, hfn, hsync]
      have hcs' : (runGatedValidatedStep impl st pid).func.cryptosafe = true := by
        rw [hfn]; exact hcs
      have hrec := ih (runGatedValidatedStep impl st pid) hsync' hcs'
      unfold runGatedValidatedList at hrec
      rcases hrec with ⟨hfn2, hrun2, hskip2, hrb2⟩
      refine ⟨by rw [hfn2, hfn], by rw [hrun2, hrun], ?_, by rw [hrb2, hrb]⟩
      rw [hskip2, hskip]
      omega

/--
  Verbatim `@cryptosafe` Preservation Across All 7 Wired Passes:
  For ANY `@cryptosafe` function `f` and ANY pass implementation `impl` (even adversarial),
  the 7-pass pipeline preserves `f` verbatim with 0 passes run, 7 passes skipped, and 0 rollbacks.
-/
theorem sevenPassPipeline_cryptosafe_verbatim (impl : WiredPassId → IrFunc → IrFunc)
    (f : IrFunc) (hcs : f.cryptosafe = true) :
    (runSevenPassPipeline impl f).func = f ∧
    (runSevenPassPipeline impl f).stats.passesRun = 0 ∧
    (runSevenPassPipeline impl f).stats.passesSkipped = 7 ∧
    (runSevenPassPipeline impl f).stats.rollbacks = 0 := by
  have h := gatedValidatedList_cryptosafe_verbatim impl sevenPassOrder (PipeState.init f) rfl hcs
  simpa [runSevenPassPipeline, PipeState.init, PipelineStats.zero, sevenPassOrder_length] using h

/-! ## Section 6: Master Soundness Theorem, Positive Witnesses & Negative Controls -/

/--
  Master Soundness Theorem for Wiring the 7 Beyond-Perceus / SROA / Stack-Promote /
  Multi-Reg-Return Passes into `ir_opt_pipeline`:
  Combines:
    1. Gate monotonicity across all 7 passes,
    2. `ir_validate` fail-closed invariant preservation across the full pipeline,
    3. Cached `IrFuncSummary` synchronization after all 7 passes,
    4. Verbatim `@cryptosafe` preservation (`out.func = f`, `0` runs, `7` skips),
    5. Exact gated-vs-ungated pipeline parity when passes respect their gates.
-/
theorem master_seven_pass_pipeline_wire_monotone_sound
    (impl : WiredPassId → IrFunc → IrFunc) (f : IrFunc)
    (hval : irValidate f = true) :
    (∀ pid s1 s2, maskSub s1.flags s2.flags → s1.numOps ≤ s2.numOps →
      summaryHas s2 bitCryptosafe = false →
      gateShouldRun s1 (passGateSpec pid) = true →
      gateShouldRun s2 (passGateSpec pid) = true) ∧
    irValidate (runSevenPassPipeline impl f).func = true ∧
    (runSevenPassPipeline impl f).summary = summarizeFunc (runSevenPassPipeline impl f).func ∧
    (f.cryptosafe = true →
      (runSevenPassPipeline impl f).func = f ∧
      (runSevenPassPipeline impl f).stats.passesRun = 0 ∧
      (runSevenPassPipeline impl f).stats.passesSkipped = 7) ∧
    ((∀ pid, PassRespectsGate (impl pid) (passGateSpec pid)) →
      (runSevenPassPipeline impl f).func = runUngatedValidatedPipeline impl f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pid s1 s2 hfl hops hnc hrun
    exact sevenPass_gate_monotone_summary pid hfl hops hnc hrun
  · exact sevenPassPipeline_preserves_valid impl f hval
  · exact sevenPassPipeline_summary_sync impl f
  · intro hcs
    have h := sevenPassPipeline_cryptosafe_verbatim impl f hcs
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro hresp
    exact sevenPassPipeline_gated_ungated_parity impl f hresp

/-! ### Concrete Positive Witnesses & Negative-Control Counterexamples -/

/-- Concrete valid pure-scalar function (no RC, no box, no calls). -/
def pureScalarFn : IrFunc :=
  { cryptosafe := false
    numBlocks := 1
    ops := [ .constI64 10, .constI64 32, .addI64 0 1, .ret 2 ] }

/-- Concrete valid function containing box allocation, RC pair, field load, and direct call. -/
def boxRcCallFn : IrFunc :=
  { cryptosafe := false
    numBlocks := 1
    ops := [ .constI64 7, .boxAlloc 2, .loadField 1 0, .rcDup 1, .rcDrop 1, .callDirect 3 0, .ret 5 ] }

/-- Concrete valid `@cryptosafe` function with the exact same ops as `boxRcCallFn`. -/
def cryptosafeBoxRcFn : IrFunc :=
  { boxRcCallFn with cryptosafe := true }

/-- Hostile mutating pass that attempts to replace any function body with a constant 0. -/
def hostileMutateImpl : WiredPassId → IrFunc → IrFunc :=
  fun _ f => { f with ops := [ .constI64 0, .ret 0 ] }

/-- Corrupting pass on `sroaStackAgg` that emits `.invalidOp` (violates `irValidate`). -/
def corruptOnStackAggImpl : WiredPassId → IrFunc → IrFunc
  | .sroaStackAgg, f => { f with ops := [ .invalidOp ] }
  | _, f             => f

/-- Positive Witness 1: Pure scalar function skips all 7 wired passes with zero overhead. -/
theorem pos1_pure_scalar_fn_skips_all_seven_passes :
    let out := runSevenPassPipeline hostileMutateImpl pureScalarFn
    irValidate pureScalarFn = true ∧
    out.func = pureScalarFn ∧
    out.stats.passesRun = 0 ∧
    out.stats.passesSkipped = 7 ∧
    out.stats.rollbacks = 0 := by decide

/-- Positive Witness 2: Non-`@cryptosafe` box+RC+call function enables all 7 wired passes. -/
theorem pos2_box_rc_call_fn_enables_all_seven_passes :
    let s := summarizeFunc boxRcCallFn
    irValidate boxRcCallFn = true ∧
    sevenPassOrder.all (fun pid => gateShouldRun s (passGateSpec pid)) = true := by decide

/-- Positive Witness 3: `@cryptosafe` function is preserved verbatim even under `hostileMutateImpl`. -/
theorem pos3_cryptosafe_fn_preserved_verbatim_under_hostile_impl :
    let out := runSevenPassPipeline hostileMutateImpl cryptosafeBoxRcFn
    irValidate cryptosafeBoxRcFn = true ∧
    out.func = cryptosafeBoxRcFn ∧
    out.stats.passesRun = 0 ∧
    out.stats.passesSkipped = 7 ∧
    out.stats.rollbacks = 0 := by decide

/-- Positive Witness 4: Corrupt candidate IR from `sroaStackAgg` is caught and rolled back cleanly. -/
theorem pos4_corrupt_pass_rolled_back_by_ir_validate :
    let out := runSevenPassPipeline corruptOnStackAggImpl boxRcCallFn
    irValidate boxRcCallFn = true ∧
    irValidate (corruptOnStackAggImpl .sroaStackAgg boxRcCallFn) = false ∧
    irValidate out.func = true ∧
    out.func = boxRcCallFn ∧
    out.stats.rollbacks = 1 := by decide

/-! ### Negative-Control Counterexamples (Proving No Safety Guard Can Be Weakened) -/

/-- Broken gate that omits the `!summaryHas s bitCryptosafe` check. -/
def gateShouldRunNoCryptosafe (s : IrFuncSummary) (req : GateReq) : Bool :=
  decide (s.numOps > 0) &&
  (req.reqAll == 0#22 || summaryHasAll s req.reqAll) &&
  (req.reqAny == 0#22 || summaryHasAny s req.reqAny)

/-- Broken pipeline step that omits the `irValidate` rollback check. -/
def runGatedStepNoValidate (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId) : PipeState :=
  if gateShouldRun st.summary (passGateSpec pid) then
    let cand := impl pid st.func
    { func := cand
      summary := summarizeFunc cand
      stats := { st.stats with passesRun := st.stats.passesRun + 1 } }
  else
    { st with stats := { st.stats with passesSkipped := st.stats.passesSkipped + 1 } }

/-- Broken pipeline step that mutates `func` without recomputing `summary` (stale summary cache). -/
def runGatedStepStaleSummary (impl : WiredPassId → IrFunc → IrFunc)
    (st : PipeState) (pid : WiredPassId) : PipeState :=
  if gateShouldRun st.summary (passGateSpec pid) then
    let cand := impl pid st.func
    if irValidate cand then
      { func := cand
        summary := st.summary  -- BUG: stale summary not recomputed!
        stats := { st.stats with passesRun := st.stats.passesRun + 1 } }
    else
      { st with stats := { st.stats with rollbacks := st.stats.rollbacks + 1 } }
  else
    { st with stats := { st.stats with passesSkipped := st.stats.passesSkipped + 1 } }

/--
  CE1 (`@cryptosafe` Guard):
  Removing `!summaryHas s bitCryptosafe` from `gateShouldRun` causes `beyondPerceus`
  to fire on `cryptosafeBoxRcFn` (while the sound gate returns `false`), allowing
  `hostileMutateImpl` to mutate a `@cryptosafe` function.
-/
theorem ce1_dropping_cryptosafe_guard_mutates_secret_fn :
    let s := summarizeFunc cryptosafeBoxRcFn
    gateShouldRun s (passGateSpec .beyondPerceus) = false ∧
    gateShouldRunNoCryptosafe s (passGateSpec .beyondPerceus) = true ∧
    hostileMutateImpl .beyondPerceus cryptosafeBoxRcFn ≠ cryptosafeBoxRcFn := by decide

/--
  CE2 (`ir_validate` Fail-Closed Rollback Guard):
  Removing the `irValidate` rollback check allows `corruptOnStackAggImpl` to commit
  invalid IR (`irValidate = false`) from a valid input, whereas the sound pipeline
  rolls back and preserves `irValidate = true`.
-/
theorem ce2_dropping_ir_validate_rollback_leaks_invalid_ir :
    let unval := sevenPassOrder.foldl (runGatedStepNoValidate corruptOnStackAggImpl)
                   (PipeState.init boxRcCallFn)
    let sound := runSevenPassPipeline corruptOnStackAggImpl boxRcCallFn
    irValidate boxRcCallFn = true ∧
    irValidate unval.func = false ∧
    irValidate sound.func = true := by decide

/--
  CE3 (Summary Recompute / Cache Sync Guard):
  Suppose `beyondPerceus` introduces a `boxAlloc` into a function that previously had
  only `rcDup`/`rcDrop` (no `boxAlloc`), and `sroaStackAgg` transforms `boxAlloc` into
  `stackAlloc`. If the pipeline fails to recompute `IrFuncSummary` after `beyondPerceus`,
  the stale summary causes `sroaStackAgg` to be falsely skipped, diverging from both the
  sound gated pipeline and the ungated pipeline.
-/
def rcOnlyFn : IrFunc :=
  { cryptosafe := false
    numBlocks := 1
    ops := [ .constI64 1, .rcDup 0, .rcDrop 0, .ret 0 ] }

def boxIntroduceThenPromoteImpl : WiredPassId → IrFunc → IrFunc
  | .beyondPerceus, f =>
      if f.ops.any (fun op => match op with | .rcDup _ => true | _ => false) then
        { f with ops := [ .constI64 1, .boxAlloc 2, .ret 0 ] }
      else f
  | .sroaStackAgg, f =>
      if f.ops.any (fun op => match op with | .boxAlloc _ => true | _ => false) then
        { f with ops := [ .constI64 1, .stackAlloc 2, .ret 0 ] }
      else f
  | _, f => f

theorem ce3_stale_summary_causes_false_skip_drift :
    let stale := sevenPassOrder.foldl (runGatedStepStaleSummary boxIntroduceThenPromoteImpl)
                   (PipeState.init rcOnlyFn)
    let sound := runSevenPassPipeline boxIntroduceThenPromoteImpl rcOnlyFn
    let ungated := runUngatedValidatedPipeline boxIntroduceThenPromoteImpl rcOnlyFn
    irValidate rcOnlyFn = true ∧
    sound.func = ungated ∧
    stale.func ≠ ungated ∧
    stale.summary ≠ summarizeFunc stale.func := by decide

/--
  CE4 (Over-Restrictive `reqAll` Guard):
  Adding an unrequired bit (`bitFloat`) to `sroaStackAgg`'s `reqAll` mask breaks gate
  soundness: `boxRcCallFn` has no float ops so the over-restricted gate skips `sroaStackAgg`,
  causing drift relative to the ungated pass `boxIntroduceThenPromoteImpl .sroaStackAgg`.
-/
theorem ce4_over_restrictive_reqAll_breaks_gate_soundness :
    let badReq : GateReq := { reqAll := bitBoxCall ||| bitFloat, reqAny := 0#22 }
    let s := summarizeFunc boxRcCallFn
    gateShouldRun s (passGateSpec .sroaStackAgg) = true ∧
    gateShouldRun s badReq = false ∧
    boxIntroduceThenPromoteImpl .sroaStackAgg boxRcCallFn ≠ boxRcCallFn := by decide

/-! ## Section 7: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.gateShouldRun_monotone_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gateShouldRun_monotone_summary

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.sevenPass_gate_monotone_ir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sevenPass_gate_monotone_ir

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.sevenPassPipeline_preserves_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sevenPassPipeline_preserves_valid

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.sevenPassPipeline_cryptosafe_verbatim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sevenPassPipeline_cryptosafe_verbatim

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.sevenPassPipeline_gated_ungated_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sevenPassPipeline_gated_ungated_parity

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.master_seven_pass_pipeline_wire_monotone_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_seven_pass_pipeline_wire_monotone_sound

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.ce1_dropping_cryptosafe_guard_mutates_secret_fn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce1_dropping_cryptosafe_guard_mutates_secret_fn

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.ce2_dropping_ir_validate_rollback_leaks_invalid_ir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce2_dropping_ir_validate_rollback_leaks_invalid_ir

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.ce3_stale_summary_causes_false_skip_drift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce3_stale_summary_causes_false_skip_drift

/--
info: 'ZedVerify.OptSevenPassPipelineWireMonotoneSound.ce4_over_restrictive_reqAll_breaks_gate_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce4_over_restrictive_reqAll_breaks_gate_soundness

end ZedVerify.OptSevenPassPipelineWireMonotoneSound
