/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Sequential Multi-Pass Low-ZIR Optimization Pipeline Composition (`ir_opt_pipeline.zed`),
  Fail-Closed `ir_validate` Rollback Monotonicity, & `@cryptosafe` Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptPipelineComposeSound.lean

  Complete zero-trust formal proofs covering sequential Low-ZIR pipeline composition,
  fail-closed validation rollback, workspace-level 11-stage `ir_opt_pipeline.zed`
  instantiation, and explicit negative-control counterexample theorems:

    Part 1 — Fail-Closed Rollback (`if valid(cand) then cand else prev`) & Guarded Pass
      - Positive:
          * `rollback_accepts_valid_cand`
          * `rollback_rejects_invalid_cand`
          * `rollback_preserves_valid`
          * `rollback_monotonic_validity`
          * `rollback_never_introduces_invalid`
          * `rollback_preserves_semantics`
          * `guardedPass_preserves_valid`
          * `guardedPass_cryptosafe_identity`
          * `guardedPass_preserves_semantics`
          * `guardedPass_is_passSound`

    Part 2 — Finite Sequential Multi-Pass Pipeline Composition (`P_m ∘ ... ∘ P_1`)
      - Positive:
          * `pipeline_append_compose`
          * `pipeline_compose_preserves_valid`
          * `pipeline_compose_preserves_semantics`
          * `pipeline_compose_cryptosafe_identity`
          * `pipeline_compose_sound`
          * `raw_pipeline_guarded_sound`
          * `rollback_pipeline_never_introduces_invalid`

    Part 3 — Workspace-Level & 11-Stage `ir_opt_pipeline.zed` Instantiation
      - Positive:
          * `workspace_stages_eq_map_pipeline`
          * `workspace_pipeline_sound`
          * `wave_o3_11stage_pipeline_sound`

    Part 4 — Concrete Low-ZIR Dominance & `@cryptosafe` Branch-Oblivious Model
             with Explicit Negative Controls
      - Negative Controls:
          * `neg_unvalidated_pass_breaks_dominance`
          * `neg_unvalidated_pass_caught_by_rollback`
          * `neg_non_cryptosafe_gated_pass_leaks_secret_branch`
          * `neg_cryptosafe_gate_prevents_secret_leak`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptPipelineComposeSound.lean
-/

namespace ZedVerify.OptPipelineComposeSound

/-! ============================================================================
    Part 1: Abstract Low-ZIR Specification, Fail-Closed Rollback, & Guarded Pass
    ============================================================================ -/

/-- Abstract specification of a Low-ZIR function representation `Fn`:
    - `valid`      : fail-closed structural & dominance validator (`ir_validate(fn) is [int]`)
    - `cryptosafe` : `@cryptosafe` constant-time / branch-oblivious attribute (`fn.cryptosafe`)
    - `eval`       : exact operational semantics mapping a function and input to its result. -/
structure IrSpec (Fn Input Val : Type) where
  valid : Fn → Bool
  cryptosafe : Fn → Bool
  eval : Fn → Input → Val

/-- Fail-closed rollback combinator used by every Low-ZIR optimization stage:
    `if valid(cand) then cand else prev`. -/
def failClosedRollback {Fn : Type} (valid : Fn → Bool) (prev cand : Fn) : Fn :=
  if valid cand = true then cand else prev

/-- Guarded Low-ZIR optimization pass combinator matching `ir_opt_*.zed`:
    1. If `fn.cryptosafe` is true, skip the pass and return `fn` verbatim.
    2. Otherwise run `raw fn` and commit fail-closed via `failClosedRollback`. -/
def guardedPass {Fn : Type} (valid cryptosafe : Fn → Bool) (raw : Fn → Fn) (fn : Fn) : Fn :=
  if cryptosafe fn = true then fn
  else failClosedRollback valid fn (raw fn)

/-- Soundness contract for an individual Low-ZIR optimization pass `P : Fn → Fn`:
    1. `preserves_valid`: maps valid IR to valid IR.
    2. `preserves_semantics`: preserves exact semantics on all valid inputs.
    3. `cryptosafe_identity`: leaves every `@cryptosafe` function verbatim (`P fn = fn`). -/
structure PassSound {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (P : Fn → Fn) : Prop where
  preserves_valid :
    ∀ fn, spec.valid fn = true → spec.valid (P fn) = true
  preserves_semantics :
    ∀ fn, spec.valid fn = true → ∀ inp, spec.eval (P fn) inp = spec.eval fn inp
  cryptosafe_identity :
    ∀ fn, spec.cryptosafe fn = true → P fn = fn

/-- `ir_validate`-gated semantic preservation hypothesis for an unguarded raw pass `raw`:
    whenever `fn` is valid and non-`@cryptosafe`, and `ir_validate` accepts `raw fn`,
    `raw fn` has the exact same semantics as `fn` on all inputs. -/
def ValidGatedRawSound {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (raw : Fn → Fn) : Prop :=
  ∀ fn, spec.valid fn = true → spec.cryptosafe fn = false →
    spec.valid (raw fn) = true → ∀ inp, spec.eval (raw fn) inp = spec.eval fn inp

/-- **Theorem 1a (`rollback_accepts_valid_cand`)**:
    When the candidate passes `ir_validate`, fail-closed rollback commits `cand`. -/
theorem rollback_accepts_valid_cand {Fn : Type}
    (valid : Fn → Bool) (prev cand : Fn)
    (hCand : valid cand = true) :
    failClosedRollback valid prev cand = cand := by
  unfold failClosedRollback
  simp [hCand]

/-- **Theorem 1b (`rollback_rejects_invalid_cand`)**:
    When the candidate fails `ir_validate`, fail-closed rollback reverts to `prev`. -/
theorem rollback_rejects_invalid_cand {Fn : Type}
    (valid : Fn → Bool) (prev cand : Fn)
    (hCand : valid cand = false) :
    failClosedRollback valid prev cand = prev := by
  unfold failClosedRollback
  simp [hCand]

/-- **Theorem 1c (`rollback_preserves_valid`)**:
    If `prev` is valid, then `failClosedRollback valid prev cand` is always valid,
    regardless of whether `cand` is valid or malformed. -/
theorem rollback_preserves_valid {Fn : Type}
    (valid : Fn → Bool) (prev cand : Fn)
    (hPrev : valid prev = true) :
    valid (failClosedRollback valid prev cand) = true := by
  unfold failClosedRollback
  cases hCand : valid cand with
  | true => simp [hCand]
  | false => simp [hPrev]

/-- Boolean order on validity (`false ≤ false`, `false ≤ true`, `true ≤ true`). -/
def validLe (a b : Bool) : Prop :=
  a = true → b = true

/-- **Theorem 1d (`rollback_monotonic_validity`)**:
    Fail-closed rollback is monotonic in validity: `valid prev ≤ valid (rollback prev cand)`.
    Validity can never decrease (valid → valid, invalid → invalid or valid). -/
theorem rollback_monotonic_validity {Fn : Type}
    (valid : Fn → Bool) (prev cand : Fn) :
    validLe (valid prev) (valid (failClosedRollback valid prev cand)) := by
  intro hPrev
  exact rollback_preserves_valid valid prev cand hPrev

/-- **Theorem 1e (`rollback_never_introduces_invalid`)**:
    Fail-closed rollback can never introduce invalid IR from valid IR. -/
theorem rollback_never_introduces_invalid {Fn : Type}
    (valid : Fn → Bool) (prev cand : Fn)
    (hPrev : valid prev = true) :
    valid (failClosedRollback valid prev cand) ≠ false := by
  have h := rollback_preserves_valid valid prev cand hPrev
  rw [h]
  decide

/-- **Theorem 1f (`rollback_preserves_semantics`)**:
    If `cand` preserves semantics whenever `prev` and `cand` are both valid, then
    `failClosedRollback valid prev cand` unconditionally preserves semantics on valid `prev`. -/
theorem rollback_preserves_semantics {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (prev cand : Fn)
    (hSem : spec.valid cand = true → ∀ inp, spec.eval cand inp = spec.eval prev inp) :
    ∀ inp, spec.eval (failClosedRollback spec.valid prev cand) inp = spec.eval prev inp := by
  intro inp
  unfold failClosedRollback
  cases hCand : spec.valid cand with
  | true =>
    simp
    exact hSem hCand inp
  | false =>
    simp

/-- **Theorem 1g (`guardedPass_preserves_valid`)**:
    A guarded pass preserves validity on all valid inputs. -/
theorem guardedPass_preserves_valid {Fn : Type}
    (valid cryptosafe : Fn → Bool) (raw : Fn → Fn) (fn : Fn)
    (hValid : valid fn = true) :
    valid (guardedPass valid cryptosafe raw fn) = true := by
  unfold guardedPass
  cases hCrypto : cryptosafe fn with
  | true => simp [hValid]
  | false =>
    simp
    exact rollback_preserves_valid valid fn (raw fn) hValid

/-- **Theorem 1h (`guardedPass_cryptosafe_identity`)**:
    A guarded pass leaves every `@cryptosafe` function verbatim (`guardedPass ... fn = fn`). -/
theorem guardedPass_cryptosafe_identity {Fn : Type}
    (valid cryptosafe : Fn → Bool) (raw : Fn → Fn) (fn : Fn)
    (hCrypto : cryptosafe fn = true) :
    guardedPass valid cryptosafe raw fn = fn := by
  unfold guardedPass
  simp [hCrypto]

/-- **Theorem 1i (`guardedPass_preserves_semantics`)**:
    If a raw pass satisfies `ir_validate`-gated semantic preservation, then its
    guarded wrapper preserves exact semantics on all valid inputs. -/
theorem guardedPass_preserves_semantics {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (raw : Fn → Fn)
    (hRaw : ValidGatedRawSound spec raw)
    (fn : Fn) (hValid : spec.valid fn = true) :
    ∀ inp, spec.eval (guardedPass spec.valid spec.cryptosafe raw fn) inp = spec.eval fn inp := by
  intro inp
  unfold guardedPass
  cases hCrypto : spec.cryptosafe fn with
  | true => simp
  | false =>
    simp
    exact rollback_preserves_semantics spec fn (raw fn) (hRaw fn hValid hCrypto) inp

/-- **Theorem 1j (`guardedPass_is_passSound`)**:
    Any raw pass satisfying `ValidGatedRawSound` becomes a fully `PassSound` pass
    when wrapped with `@cryptosafe` bypass + fail-closed `ir_validate` rollback. -/
theorem guardedPass_is_passSound {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (raw : Fn → Fn)
    (hRaw : ValidGatedRawSound spec raw) :
    PassSound spec (guardedPass spec.valid spec.cryptosafe raw) where
  preserves_valid := fun fn hV => guardedPass_preserves_valid spec.valid spec.cryptosafe raw fn hV
  preserves_semantics := fun fn hV => guardedPass_preserves_semantics spec raw hRaw fn hV
  cryptosafe_identity := fun fn hC => guardedPass_cryptosafe_identity spec.valid spec.cryptosafe raw fn hC

/-! ============================================================================
    Part 2: Finite Sequential Multi-Pass Pipeline Composition (`P_m ∘ ... ∘ P_1`)
    ============================================================================ -/

/-- Executes a finite sequential pipeline `[P_1, P_2, ..., P_m]` left-to-right:
    `runPipeline [P_1, P_2, ..., P_m] fn = P_m (... (P_2 (P_1 fn)))`. -/
def runPipeline {Fn : Type} : List (Fn → Fn) → Fn → Fn
  | [], fn => fn
  | p :: ps, fn => runPipeline ps (p fn)

/-- **Theorem 2a (`pipeline_append_compose`)**:
    Running the concatenation of two finite sub-pipelines equals running the first
    sub-pipeline followed by the second (`(Q_n ∘ ... ∘ Q_1) ∘ (P_m ∘ ... ∘ P_1)`). -/
theorem pipeline_append_compose {Fn : Type}
    (p1 p2 : List (Fn → Fn)) (fn : Fn) :
    runPipeline (p1 ++ p2) fn = runPipeline p2 (runPipeline p1 fn) := by
  induction p1 generalizing fn with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, runPipeline]
    exact ih (p fn)

/-- **Theorem 2b (`pipeline_compose_preserves_valid`)**:
    If every pass `P_k` in a finite sequential pipeline satisfies `PassSound`,
    then `P_m ∘ ... ∘ P_1` preserves `ir_validate` validity on all valid inputs. -/
theorem pipeline_compose_preserves_valid {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (passes : List (Fn → Fn))
    (hAll : ∀ p, p ∈ passes → PassSound spec p)
    (fn : Fn) (hValid : spec.valid fn = true) :
    spec.valid (runPipeline passes fn) = true := by
  induction passes generalizing fn with
  | nil => exact hValid
  | cons p ps ih =>
    have hp : PassSound spec p := hAll p (List.Mem.head ps)
    have hps : ∀ q, q ∈ ps → PassSound spec q :=
      fun q hq => hAll q (List.Mem.tail p hq)
    exact ih hps (p fn) (hp.preserves_valid fn hValid)

/-- **Theorem 2c (`pipeline_compose_preserves_semantics`)**:
    If every pass `P_k` in a finite sequential pipeline satisfies `PassSound`,
    then `P_m ∘ ... ∘ P_1` preserves exact operational semantics on all valid inputs. -/
theorem pipeline_compose_preserves_semantics {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (passes : List (Fn → Fn))
    (hAll : ∀ p, p ∈ passes → PassSound spec p)
    (fn : Fn) (hValid : spec.valid fn = true) :
    ∀ inp, spec.eval (runPipeline passes fn) inp = spec.eval fn inp := by
  induction passes generalizing fn with
  | nil =>
    intro inp
    rfl
  | cons p ps ih =>
    intro inp
    have hp : PassSound spec p := hAll p (List.Mem.head ps)
    have hps : ∀ q, q ∈ ps → PassSound spec q :=
      fun q hq => hAll q (List.Mem.tail p hq)
    have hValid1 : spec.valid (p fn) = true := hp.preserves_valid fn hValid
    have hTail : spec.eval (runPipeline ps (p fn)) inp = spec.eval (p fn) inp :=
      ih hps (p fn) hValid1 inp
    have hHead : spec.eval (p fn) inp = spec.eval fn inp :=
      hp.preserves_semantics fn hValid inp
    exact Eq.trans hTail hHead

/-- **Theorem 2d (`pipeline_compose_cryptosafe_identity`)**:
    If every pass `P_k` in a finite sequential pipeline preserves `@cryptosafe`
    functions verbatim (`fn.cryptosafe → P_k fn = fn`), then `P_m ∘ ... ∘ P_1`
    preserves every `@cryptosafe` function verbatim. -/
theorem pipeline_compose_cryptosafe_identity {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (passes : List (Fn → Fn))
    (hAll : ∀ p, p ∈ passes → PassSound spec p)
    (fn : Fn) (hCrypto : spec.cryptosafe fn = true) :
    runPipeline passes fn = fn := by
  induction passes generalizing fn with
  | nil => rfl
  | cons p ps ih =>
    have hp : PassSound spec p := hAll p (List.Mem.head ps)
    have hps : ∀ q, q ∈ ps → PassSound spec q :=
      fun q hq => hAll q (List.Mem.tail p hq)
    have hEq : p fn = fn := hp.cryptosafe_identity fn hCrypto
    simp only [runPipeline, hEq]
    exact ih hps fn hCrypto

/-- **Theorem 2e (`pipeline_compose_sound`)**:
    Master composition theorem: ANY finite sequential pipeline `P_m ∘ ... ∘ P_1`
    of `PassSound` passes is itself `PassSound` (preserves validity, preserves exact
    semantics on all valid inputs, and preserves `@cryptosafe` functions verbatim). -/
theorem pipeline_compose_sound {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (passes : List (Fn → Fn))
    (hAll : ∀ p, p ∈ passes → PassSound spec p) :
    PassSound spec (runPipeline passes) where
  preserves_valid := pipeline_compose_preserves_valid spec passes hAll
  preserves_semantics := pipeline_compose_preserves_semantics spec passes hAll
  cryptosafe_identity := pipeline_compose_cryptosafe_identity spec passes hAll

/-- **Theorem 2f (`raw_pipeline_guarded_sound`)**:
    Given ANY finite list of raw passes `raws` where each `r ∈ raws` satisfies
    `ValidGatedRawSound spec r`, wrapping every stage with `guardedPass` produces
    a `PassSound` sequential pipeline. -/
theorem raw_pipeline_guarded_sound {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (raws : List (Fn → Fn))
    (hAllRaw : ∀ r, r ∈ raws → ValidGatedRawSound spec r) :
    PassSound spec (runPipeline (raws.map (guardedPass spec.valid spec.cryptosafe))) := by
  apply pipeline_compose_sound
  intro p hp
  have ⟨r, hrMem, hrEq⟩ := List.mem_map.mp hp
  rw [← hrEq]
  exact guardedPass_is_passSound spec r (hAllRaw r hrMem)

/-- **Theorem 2g (`rollback_pipeline_never_introduces_invalid`)**:
    Even for an arbitrary finite sequence of untrusted/buggy raw passes `raws`,
    gating every stage with `failClosedRollback` guarantees validity monotonicity
    end-to-end: valid input IR can NEVER become invalid IR. -/
theorem rollback_pipeline_never_introduces_invalid {Fn : Type}
    (valid : Fn → Bool) (raws : List (Fn → Fn))
    (fn : Fn) (hValid : valid fn = true) :
    valid (runPipeline (raws.map (fun r prev => failClosedRollback valid prev (r prev))) fn) = true := by
  induction raws generalizing fn with
  | nil => exact hValid
  | cons r rs ih =>
    simp only [List.map_cons, runPipeline]
    exact ih (failClosedRollback valid fn (r fn)) (rollback_preserves_valid valid fn (r fn) hValid)

/-! ============================================================================
    Part 3: Workspace-Level & 11-Stage `ir_opt_pipeline.zed` Instantiation
    ============================================================================ -/

/-- Workspace-level stage execution matching `ir_opt_pipeline.zed`:
    applies stage 1 across all functions in the workspace, then stage 2, ..., then stage m. -/
def runWorkspaceStages {Fn : Type} : List (Fn → Fn) → List Fn → List Fn
  | [], ws => ws
  | p :: ps, ws => runWorkspaceStages ps (ws.map p)

/-- **Theorem 3a (`workspace_stages_eq_map_pipeline`)**:
    Applying each per-function stage across the workspace sequentially is extensionally
    equal to running the composed pipeline on each function in the workspace. -/
theorem workspace_stages_eq_map_pipeline {Fn : Type}
    (passes : List (Fn → Fn)) (ws : List Fn) :
    runWorkspaceStages passes ws = ws.map (runPipeline passes) := by
  induction passes generalizing ws with
  | nil =>
    simp [runWorkspaceStages, runPipeline]
  | cons p ps ih =>
    simp only [runWorkspaceStages]
    rw [ih (ws.map p)]
    rw [List.map_map]
    rfl

/-- **Theorem 3b (`workspace_pipeline_sound`)**:
    For any finite list of `PassSound` passes and any workspace `ws`, the workspace
    pipeline preserves length, maps every valid function to a valid semantically
    equivalent function, and preserves every `@cryptosafe` function verbatim. -/
theorem workspace_pipeline_sound {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (passes : List (Fn → Fn))
    (hAll : ∀ p, p ∈ passes → PassSound spec p)
    (ws : List Fn) :
    (runWorkspaceStages passes ws).length = ws.length ∧
    ∀ fn, fn ∈ ws →
      (spec.valid fn = true →
        spec.valid (runPipeline passes fn) = true ∧
        ∀ inp, spec.eval (runPipeline passes fn) inp = spec.eval fn inp) ∧
      (spec.cryptosafe fn = true →
        runPipeline passes fn = fn) := by
  have hPipe := pipeline_compose_sound spec passes hAll
  constructor
  · rw [workspace_stages_eq_map_pipeline, List.length_map]
  · intro fn _
    constructor
    · intro hV
      exact ⟨hPipe.preserves_valid fn hV, hPipe.preserves_semantics fn hV⟩
    · intro hC
      exact hPipe.cryptosafe_identity fn hC

/-- Explicit 11-stage `ir_opt_pipeline.zed` (`optimize_workspace_full`) stage record:
    1. `s1_rc_borrow`     : `rc_borrow_analyze_workspace`
    2. `s2_inline_rc`     : `optimize_workspace_irs`
    3. `s3_cfg_simplify1` : `optimize_cfg_simplify_workspace`
    4. `s4_escape_sroa`   : `optimize_escape_sroa_workspace`
    5. `s5_int_checks`    : `optimize_int_checks_workspace`
    6. `s6_arr_licm`      : `optimize_arr_licm_workspace`
    7. `s7_f64_mem`       : `optimize_f64_mem_workspace`
    8. `s8_licm_scalar`   : `optimize_licm_scalar_workspace`
    9. `s9_gvn_cse`       : `optimize_gvn_cse_workspace`
    10. `s10_loop_tco`    : `optimize_loop_tco_workspace`
    11. `s11_cfg_simplify2`: `optimize_cfg_simplify_workspace` -/
structure WaveO3Pipeline (Fn : Type) where
  s1_rc_borrow : Fn → Fn
  s2_inline_rc : Fn → Fn
  s3_cfg_simplify1 : Fn → Fn
  s4_escape_sroa : Fn → Fn
  s5_int_checks : Fn → Fn
  s6_arr_licm : Fn → Fn
  s7_f64_mem : Fn → Fn
  s8_licm_scalar : Fn → Fn
  s9_gvn_cse : Fn → Fn
  s10_loop_tco : Fn → Fn
  s11_cfg_simplify2 : Fn → Fn

/-- Ordered 11-stage pass list for `WaveO3Pipeline`. -/
def WaveO3Pipeline.toList {Fn : Type} (pipe : WaveO3Pipeline Fn) : List (Fn → Fn) :=
  [ pipe.s1_rc_borrow
  , pipe.s2_inline_rc
  , pipe.s3_cfg_simplify1
  , pipe.s4_escape_sroa
  , pipe.s5_int_checks
  , pipe.s6_arr_licm
  , pipe.s7_f64_mem
  , pipe.s8_licm_scalar
  , pipe.s9_gvn_cse
  , pipe.s10_loop_tco
  , pipe.s11_cfg_simplify2 ]

/-- **Theorem 3c (`wave_o3_11stage_pipeline_sound`)**:
    Instantiation of `pipeline_compose_sound` to the 11-stage Wave O3 pipeline in
    `zed/selfhost/stage1_driver/ir_opt_pipeline.zed`. If each of the 11 stages is
    `PassSound`, the full 11-stage composition is `PassSound`. -/
theorem wave_o3_11stage_pipeline_sound {Fn Input Val : Type}
    (spec : IrSpec Fn Input Val) (pipe : WaveO3Pipeline Fn)
    (h1 : PassSound spec pipe.s1_rc_borrow)
    (h2 : PassSound spec pipe.s2_inline_rc)
    (h3 : PassSound spec pipe.s3_cfg_simplify1)
    (h4 : PassSound spec pipe.s4_escape_sroa)
    (h5 : PassSound spec pipe.s5_int_checks)
    (h6 : PassSound spec pipe.s6_arr_licm)
    (h7 : PassSound spec pipe.s7_f64_mem)
    (h8 : PassSound spec pipe.s8_licm_scalar)
    (h9 : PassSound spec pipe.s9_gvn_cse)
    (h10 : PassSound spec pipe.s10_loop_tco)
    (h11 : PassSound spec pipe.s11_cfg_simplify2) :
    PassSound spec (runPipeline pipe.toList) := by
  apply pipeline_compose_sound
  intro p hp
  simp only [WaveO3Pipeline.toList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

/-! ============================================================================
    Part 4: Concrete Low-ZIR Dominance & `@cryptosafe` Model + 2 Negative Controls
    ============================================================================ -/

/-- Minimal diamond-CFG dominance relation matching a 4-block Low-ZIR function:
    - Block 0 (entry) dominates all blocks `{0, 1, 2, 3}`.
    - Every block dominates itself (`b == b`).
    - Sibling branch blocks `1` and `2` do NOT dominate each other (`diamondDom 1 2 = false`). -/
def diamondDom (defBlk useBlk : Nat) : Bool :=
  defBlk == 0 || defBlk == useBlk

/-- Concrete Low-ZIR function model capturing:
    - `cryptosafe`     : `@cryptosafe` attribute (`fn.cryptosafe`)
    - `defBlock`       : defining block of SSA value `v`
    - `useBlock`       : using block of SSA value `v`
    - `branchOnSecret` : whether control flow branches on a `#secret` bit
    - `secretVal`      : functional output when secret bit is true
    - `publicVal`      : functional output when secret bit is false -/
structure MiniIrFunc where
  cryptosafe : Bool
  defBlock : Nat
  useBlock : Nat
  branchOnSecret : Bool
  secretVal : Int
  publicVal : Int
  deriving DecidableEq, Repr

/-- Concrete `ir_validate` model (`zed/backend/x64_full/ir_validate.zed`):
    1. SSA dominance: `defBlock` must dominate `useBlock` (`diamondDom defBlock useBlock = true`).
    2. `@cryptosafe` DOIT / branch-obliviousness: if `cryptosafe = true`,
       the function must NOT branch on `#secret` (`branchOnSecret = false`). -/
def miniIrValidate (fn : MiniIrFunc) : Bool :=
  diamondDom fn.defBlock fn.useBlock && (!fn.cryptosafe || !fn.branchOnSecret)

/-- Functional result on a secret boolean input `s`. -/
def miniIrResult (fn : MiniIrFunc) (s : Bool) : Int :=
  if s then fn.secretVal else fn.publicVal

/-- Observable program-counter / branch trace on secret boolean input `s`:
    - Branchless (`branchOnSecret = false`): constant PC trace `0` for all `s`.
    - Secret branch (`branchOnSecret = true`): PC trace diverges (`1` vs `2`), leaking `s`. -/
def miniIrPcTrace (fn : MiniIrFunc) (s : Bool) : Nat :=
  if fn.branchOnSecret then (if s then 1 else 2) else 0

/-- Full observable semantics (functional result paired with branch PC trace). -/
def miniIrSpec : IrSpec MiniIrFunc Bool (Int × Nat) where
  valid := miniIrValidate
  cryptosafe := MiniIrFunc.cryptosafe
  eval := fun fn s => (miniIrResult fn s, miniIrPcTrace fn s)

/-- Witness valid function: SSA value defined in entry block `0`, used in block `2`. -/
def witnessValidDomFn : MiniIrFunc where
  cryptosafe := false
  defBlock := 0
  useBlock := 2
  branchOnSecret := false
  secretVal := 42
  publicVal := 7

/-- Buggy unvalidated pass that sinks the SSA definition from entry block `0`
    into sibling branch block `1`, breaking dominance over `useBlock = 2`. -/
def buggyUnvalidatedSinkPass (fn : MiniIrFunc) : MiniIrFunc :=
  { fn with defBlock := 1 }

/-- **Negative Control 1 (`neg_unvalidated_pass_breaks_dominance`)**:
    Without `ir_validate` rollback, a buggy pass (`buggyUnvalidatedSinkPass`)
    takes a valid Low-ZIR function (`diamondDom 0 2 = true`) and produces invalid IR
    whose SSA definition in block `1` fails to dominate its use in block `2`
    (`diamondDom 1 2 = false`, `miniIrValidate = false`). -/
theorem neg_unvalidated_pass_breaks_dominance :
    ∃ fn : MiniIrFunc,
      miniIrValidate fn = true ∧
      diamondDom (buggyUnvalidatedSinkPass fn).defBlock (buggyUnvalidatedSinkPass fn).useBlock = false ∧
      miniIrValidate (buggyUnvalidatedSinkPass fn) = false := by
  exact ⟨witnessValidDomFn, by decide, by decide, by decide⟩

/-- **Fail-Closed Contrast 1 (`neg_unvalidated_pass_caught_by_rollback`)**:
    Wrapping the exact same buggy pass with `failClosedRollback miniIrValidate`
    rejects the dominance-breaking candidate, keeps `witnessValidDomFn` verbatim,
    and preserves `miniIrValidate = true`. -/
theorem neg_unvalidated_pass_caught_by_rollback :
    failClosedRollback miniIrValidate witnessValidDomFn (buggyUnvalidatedSinkPass witnessValidDomFn) =
      witnessValidDomFn ∧
    miniIrValidate
      (failClosedRollback miniIrValidate witnessValidDomFn (buggyUnvalidatedSinkPass witnessValidDomFn)) =
      true := by
  decide

/-- Witness valid `@cryptosafe` constant-time function (branchless select: `branchOnSecret = false`). -/
def witnessCryptosafeFn : MiniIrFunc where
  cryptosafe := true
  defBlock := 0
  useBlock := 2
  branchOnSecret := false
  secretVal := 100
  publicVal := 200

/-- Buggy non-`@cryptosafe`-gated pass (e.g., speculative branch insertion) that
    preserves functional output (`secretVal`/`publicVal`) and dominance, but turns
    a branchless `@cryptosafe` function into a secret-branching function. -/
def ungatedSecretBranchPass (fn : MiniIrFunc) : MiniIrFunc :=
  { fn with branchOnSecret := true }

/-- **Negative Control 2 (`neg_non_cryptosafe_gated_pass_leaks_secret_branch`)**:
    Without the `@cryptosafe` identity gate (`fn.cryptosafe → P fn = fn`), an
    optimization pass (`ungatedSecretBranchPass`) that preserves functional return
    values still breaks `@cryptosafe` verbatim identity, violates `ir_validate`,
    and introduces a secret-dependent branch that leaks the secret bit via PC trace
    (`miniIrPcTrace out false ≠ miniIrPcTrace out true`). -/
theorem neg_non_cryptosafe_gated_pass_leaks_secret_branch :
    ∃ fn : MiniIrFunc,
      fn.cryptosafe = true ∧
      miniIrValidate fn = true ∧
      miniIrPcTrace fn false = miniIrPcTrace fn true ∧
      (∀ s, miniIrResult (ungatedSecretBranchPass fn) s = miniIrResult fn s) ∧
      ungatedSecretBranchPass fn ≠ fn ∧
      miniIrPcTrace (ungatedSecretBranchPass fn) false ≠
        miniIrPcTrace (ungatedSecretBranchPass fn) true ∧
      miniIrValidate (ungatedSecretBranchPass fn) = false := by
  refine ⟨witnessCryptosafeFn, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro s
  cases s <;> decide

/-- **Fail-Closed Contrast 2 (`neg_cryptosafe_gate_prevents_secret_leak`)**:
    Wrapping the exact same pass with `guardedPass miniIrValidate MiniIrFunc.cryptosafe`
    skips `witnessCryptosafeFn` verbatim and preserves branch-obliviousness
    (`miniIrPcTrace out false = miniIrPcTrace out true`). -/
theorem neg_cryptosafe_gate_prevents_secret_leak :
    guardedPass miniIrValidate MiniIrFunc.cryptosafe ungatedSecretBranchPass witnessCryptosafeFn =
      witnessCryptosafeFn ∧
    miniIrPcTrace
      (guardedPass miniIrValidate MiniIrFunc.cryptosafe ungatedSecretBranchPass witnessCryptosafeFn)
      false =
    miniIrPcTrace
      (guardedPass miniIrValidate MiniIrFunc.cryptosafe ungatedSecretBranchPass witnessCryptosafeFn)
      true := by
  decide

/-! ============================================================================
    Part 5: Zero-Trust Axiom Verification (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.OptPipelineComposeSound.rollback_accepts_valid_cand' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.rollback_accepts_valid_cand

/--
info: 'ZedVerify.OptPipelineComposeSound.rollback_rejects_invalid_cand' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.rollback_rejects_invalid_cand

/--
info: 'ZedVerify.OptPipelineComposeSound.rollback_preserves_valid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.rollback_preserves_valid

/--
info: 'ZedVerify.OptPipelineComposeSound.rollback_monotonic_validity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.rollback_monotonic_validity

/--
info: 'ZedVerify.OptPipelineComposeSound.rollback_never_introduces_invalid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.rollback_never_introduces_invalid

/--
info: 'ZedVerify.OptPipelineComposeSound.rollback_preserves_semantics' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.rollback_preserves_semantics

/--
info: 'ZedVerify.OptPipelineComposeSound.guardedPass_preserves_valid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.guardedPass_preserves_valid

/--
info: 'ZedVerify.OptPipelineComposeSound.guardedPass_cryptosafe_identity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.guardedPass_cryptosafe_identity

/--
info: 'ZedVerify.OptPipelineComposeSound.guardedPass_preserves_semantics' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.guardedPass_preserves_semantics

/--
info: 'ZedVerify.OptPipelineComposeSound.guardedPass_is_passSound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.guardedPass_is_passSound

/--
info: 'ZedVerify.OptPipelineComposeSound.pipeline_append_compose' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.pipeline_append_compose

/--
info: 'ZedVerify.OptPipelineComposeSound.pipeline_compose_preserves_valid' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.pipeline_compose_preserves_valid

/--
info: 'ZedVerify.OptPipelineComposeSound.pipeline_compose_preserves_semantics' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.pipeline_compose_preserves_semantics

/--
info: 'ZedVerify.OptPipelineComposeSound.pipeline_compose_cryptosafe_identity' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.pipeline_compose_cryptosafe_identity

/--
info: 'ZedVerify.OptPipelineComposeSound.pipeline_compose_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.pipeline_compose_sound

/--
info: 'ZedVerify.OptPipelineComposeSound.raw_pipeline_guarded_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.raw_pipeline_guarded_sound

/--
info: 'ZedVerify.OptPipelineComposeSound.rollback_pipeline_never_introduces_invalid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.rollback_pipeline_never_introduces_invalid

/--
info: 'ZedVerify.OptPipelineComposeSound.workspace_stages_eq_map_pipeline' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.workspace_stages_eq_map_pipeline

/--
info: 'ZedVerify.OptPipelineComposeSound.workspace_pipeline_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.workspace_pipeline_sound

/--
info: 'ZedVerify.OptPipelineComposeSound.wave_o3_11stage_pipeline_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.wave_o3_11stage_pipeline_sound

/--
info: 'ZedVerify.OptPipelineComposeSound.neg_unvalidated_pass_breaks_dominance' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.neg_unvalidated_pass_breaks_dominance

/--
info: 'ZedVerify.OptPipelineComposeSound.neg_unvalidated_pass_caught_by_rollback' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.neg_unvalidated_pass_caught_by_rollback

/--
info: 'ZedVerify.OptPipelineComposeSound.neg_non_cryptosafe_gated_pass_leaks_secret_branch' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.neg_non_cryptosafe_gated_pass_leaks_secret_branch

/--
info: 'ZedVerify.OptPipelineComposeSound.neg_cryptosafe_gate_prevents_secret_leak' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.OptPipelineComposeSound.neg_cryptosafe_gate_prevents_secret_leak

end ZedVerify.OptPipelineComposeSound
