/-
  Wave O10 — Formal Zero-Trust Lean 4.36.0 Soundness Proofs:
  .zprof PGO Cold-Block Outlining, Hot/Cold Basic-Block Reordering,
  & Caller-Saved Register Shrink-Wrapping under SysV AMD64 ABI
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PgoColdLayoutSound.lean

  Standalone, zero-import, zero-trust (`--trust=0 -DwarningAsError=true`)
  formal soundness proofs (`Init` only; zero `sorry`, zero `admit`, zero
  custom axioms, zero `native_decide`) covering four pillars plus eight
  fail-closed negative-control counterexamples:

    Part 1 — .zprof Profile Validation & Hot/Cold Basic-Block Reordering
             (models `zed/backend/x64_full/pgo_layout.zed`)
      - Positive:
          * `pgo_layout_step_bisim`
          * `pgo_layout_multistep_bisim`
          * `pgo_identity_layout_valid`
          * `pgo_zprof_fallback_preserves_semantics`
          * `pgo_hot_cold_partition_exact`
      - Negative Controls:
          * `neg_unpinned_entry_diverges`
          * `neg_elided_nonadjacent_jmp_diverges`
          * `neg_uninverted_cc_true_fallthrough_diverges`

    Part 2 — Fixed-Frame Caller-Saved Register Shrink-Wrapping Around Cold Calls
             (models `emit_cold_regs`, `cold_save_disp`, `lower_preserving_cold_call`
              in `zed/backend/x64_full/x64_cold_stubs.zed`)
      - Positive:
          * `cold_save_disp_injective`
          * `cold_save_slots_disjoint_from_frame_header`
          * `cold_shrink_wrap_preserves_rsp_align16`
          * `cold_shrink_wrap_preserves_sysv_abi`
          * `cold_shrink_wrap_call_word_preserves_returns`
      - Negative Controls:
          * `neg_missing_skip_clobbers_return_reg`
          * `neg_cold_save_below_rsp_corrupted_by_callee`
          * `neg_odd_push_wrap_breaks_sysv_align16`

    Part 3 — Out-of-Line Cold-Block Outlining & Fixup Namespace Disjointness
             (models `ColdStub`, `emit_one_cold_stub`, `append_cold_and_resolve`
              in `zed/backend/x64_full/x64_cold_stubs.zed`)
      - Positive:
          * `cold_outline_fast_path_exact_equiv`
          * `cold_outline_slow_path_exact_equiv`
          * `cold_outline_checked_cmp_br_preserves_flags_and_target`
          * `fixup_target_encoding_disjoint`
      - Negative Controls:
          * `neg_flag_clobber_during_stub_restore_misbranches`
          * `neg_fixup_namespace_collision_corrupts_target`

    Part 4 — End-to-End Composed SysV AMD64 PGO Cold-Layout Pipeline Soundness
      - Positive:
          * `sysv_framed_entry_to_cold_call_align16`
          * `pgo_cold_layout_pipeline_sysv_abi_sound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PgoColdLayoutSound.lean
-/

namespace ZedVerify.PgoColdLayoutSound

/-! ============================================================================
    Shared SysV AMD64 Machine Model & Helper Maps
    ============================================================================ -/

/-- Register identifier (GPR `0..15`, XMM `0..15`).
    SysV AMD64 GPR encoding:
      0=rax, 1=rcx, 2=rdx, 3=rbx, 4=rsp, 5=rbp, 6=rsi, 7=rdi,
      8=r8, 9=r9, 10=r10, 11=r11, 12=r12, 13=r13, 14=r14, 15=r15. -/
abbrev RegId := Nat

/-- Basic block identifier `0..numBlocks-1` (block `0` is function entry). -/
abbrev BlockId := Nat

/-- Physical position index in a laid-out function. -/
abbrev PhysPos := Nat

/-- Pointwise update on a `Nat → Int` register file. -/
def updateReg (f : RegId → Int) (r : RegId) (v : Int) : RegId → Int :=
  fun k => if k == r then v else f k

/-- Pointwise update on byte-addressed stack memory `Int → Int`. -/
def writeStack (m : Int → Int) (addr val : Int) : Int → Int :=
  fun a => if a == addr then val else m a

theorem updateReg_eq (f : RegId → Int) (r : RegId) (v : Int) :
    updateReg f r v r = v := by
  simp [updateReg]

theorem updateReg_ne (f : RegId → Int) (r k : RegId) (v : Int) (h : k ≠ r) :
    updateReg f r v k = f k := by
  simp [updateReg, beq_false_of_ne h]

theorem writeStack_eq (m : Int → Int) (a v : Int) :
    writeStack m a v a = v := by
  simp [writeStack]

theorem writeStack_ne (m : Int → Int) (a b v : Int) (h : b ≠ a) :
    writeStack m a v b = m b := by
  simp [writeStack, beq_false_of_ne h]

/-- Full SysV AMD64 architectural state modeled for PGO layout, cold outlining,
    and register shrink-wrapping verification:
    - `rsp`   : 64-bit stack pointer (byte address)
    - `rbp`   : 64-bit frame pointer (byte address)
    - `gpr`   : general-purpose registers `0..15`
    - `xmm`   : SSE/AVX floating-point registers `xmm0..xmm15`
    - `zf`    : zero flag (`true` iff last `test`/`cmp` produced zero)
    - `stack` : byte-addressed 8-byte stack slots -/
structure X64State where
  rsp   : Int
  rbp   : Int
  gpr   : RegId → Int
  xmm   : RegId → Int
  zf    : Bool
  stack : Int → Int

/-- SysV AMD64 callee-saved GPRs (`rbx=3, r12=12, r13=13, r14=14, r15=15`). -/
def sysvCalleeSavedGprs : List RegId := [3, 12, 13, 14, 15]

/-- SysV AMD64 caller-saved GPRs (`rax, rcx, rdx, rsi, rdi, r8, r9, r10, r11`). -/
def sysvCallerSavedGprs : List RegId := [0, 1, 2, 6, 7, 8, 9, 10, 11]

/-- SysV AMD64 return-value GPRs (`rax=0`, `rdx=2`). -/
def regRax : RegId := 0
def regRdx : RegId := 2

/-! ============================================================================
    Part 1: .zprof Profile Validation & Hot/Cold Basic-Block Reordering
            (models `zed/backend/x64_full/pgo_layout.zed`)
    ============================================================================ -/

/-- CFG basic-block terminator (`IR[#ret]`, `IR[#jmp]`, `IR[#br_if]`). -/
inductive BlockTerm where
  | ret
  | jmp (tgt : BlockId)
  | brIf (condReg : RegId) (tTgt fTgt : BlockId)

/-- Basic block consisting of a deterministic body transformation on `X64State`
    followed by a CFG terminator. -/
structure CfgBlock where
  body : X64State → X64State
  term : BlockTerm

/-- Intra-function CFG with `numBlocks` blocks (`0` is the pinned entry block). -/
structure CfgFunc where
  numBlocks : Nat
  blocks    : BlockId → CfgBlock

/-- Well-formedness: every terminator target of every block `< numBlocks`
    stays strictly within `0..<numBlocks`. -/
def CfgFunc.Wf (cfg : CfgFunc) : Prop :=
  0 < cfg.numBlocks ∧
  ∀ b, b < cfg.numBlocks →
    match (cfg.blocks b).term with
    | .ret => True
    | .jmp t => t < cfg.numBlocks
    | .brIf _ t f => t < cfg.numBlocks ∧ f < cfg.numBlocks

/-- Execution outcome of a CFG or lowered linear program under fuel `k`. -/
inductive ExecResult where
  | returned (st : X64State)
  | outOfFuel (st : X64State)

/-- Reference CFG big-step interpreter with fuel `k`. -/
def execCfg : Nat → CfgFunc → BlockId → X64State → ExecResult
  | 0, _, _, st => .outOfFuel st
  | k + 1, cfg, b, st =>
    let blk := cfg.blocks b
    let st1 := blk.body st
    match blk.term with
    | .ret => .returned st1
    | .jmp t => execCfg k cfg t st1
    | .brIf r t f =>
      if st1.gpr r != 0 then execCfg k cfg t st1
      else execCfg k cfg f st1

/-- Lowered linear-layout terminator matching `fast_emit_jcc_pair` in
    `zed/backend/x64_full/x64_cold_stubs.zed` (fallthrough elision + inverted `jcc`). -/
inductive LinearTerm where
  | ret
  | fallthrough
  | jmpRel (tgtPos : PhysPos)
  | jccNeFallthrough (condReg : RegId) (tPos : PhysPos)
  | jccEqFallthrough (condReg : RegId) (fPos : PhysPos)
  | jccNeThenJmp (condReg : RegId) (tPos fPos : PhysPos)

/-- A laid-out physical block at position `p`. -/
structure LinearBlock where
  body : X64State → X64State
  term : LinearTerm

/-- Lowered linear function indexed by physical position `0..<numBlocks`. -/
structure LinearFunc where
  numBlocks : Nat
  phys      : PhysPos → LinearBlock

/-- Operational semantics of a lowered linear function with implicit `p + 1`
    fallthrough edges and explicit relative jumps. -/
def execLinear : Nat → LinearFunc → PhysPos → X64State → ExecResult
  | 0, _, _, st => .outOfFuel st
  | k + 1, lf, p, st =>
    let blk := lf.phys p
    let st1 := blk.body st
    match blk.term with
    | .ret => .returned st1
    | .fallthrough => execLinear k lf (p + 1) st1
    | .jmpRel t => execLinear k lf t st1
    | .jccNeFallthrough r t =>
      if st1.gpr r != 0 then execLinear k lf t st1
      else execLinear k lf (p + 1) st1
    | .jccEqFallthrough r f =>
      if st1.gpr r == 0 then execLinear k lf f st1
      else execLinear k lf (p + 1) st1
    | .jccNeThenJmp r t f =>
      if st1.gpr r != 0 then execLinear k lf t st1
      else execLinear k lf f st1

/-- Hot/cold basic-block layout permutation mirroring `PgoBlockLayout` in
    `zed/backend/x64_full/pgo_layout.zed`. -/
structure LayoutPerm where
  order     : PhysPos → BlockId
  posOf     : BlockId → PhysPos
  coldSplit : Nat

/-- Verified bijection invariant matching `pgo_verify_layout_perm(order, n, true)`
    and `pgo_invert_perm(order, n)` in `zed/backend/x64_full/pgo_layout.zed`. -/
structure ValidLayout (n : Nat) (L : LayoutPerm) : Prop where
  posBound  : ∀ b, b < n → L.posOf b < n
  ordBound  : ∀ p, p < n → L.order p < n
  leftInv   : ∀ b, b < n → L.order (L.posOf b) = b
  rightInv  : ∀ p, p < n → L.posOf (L.order p) = p
  entryPin  : 0 < n → L.order 0 = 0 ∧ L.posOf 0 = 0
  splitLe   : L.coldSplit ≤ n

/-- Lowers a CFG terminator at physical position `p` using `L.posOf`, applying
    fallthrough elision and branch-condition inversion when a successor is
    placed at `p + 1`. -/
def lowerTerm (L : LayoutPerm) (p : PhysPos) : BlockTerm → LinearTerm
  | .ret => .ret
  | .jmp t =>
    let tp := L.posOf t
    if tp == p + 1 then .fallthrough else .jmpRel tp
  | .brIf r t f =>
    let tp := L.posOf t
    let fp := L.posOf f
    if fp == p + 1 then .jccNeFallthrough r tp
    else if tp == p + 1 then .jccEqFallthrough r fp
    else .jccNeThenJmp r tp fp

/-- Lowers an entire `CfgFunc` according to hot/cold layout `L`. -/
def lowerLayout (cfg : CfgFunc) (L : LayoutPerm) : LinearFunc :=
  { numBlocks := cfg.numBlocks
  , phys := fun p =>
      let b := L.order p
      let blk := cfg.blocks b
      { body := blk.body, term := lowerTerm L p blk.term } }

/-- **Theorem 1a (`pgo_layout_step_bisim`)**:
    For any well-formed CFG and verified hot/cold layout permutation `L`,
    lowering the terminator of block `b < cfg.numBlocks` at physical position
    `p = L.posOf b` dispatches to the exact physical position `L.posOf b'` of
    the reference CFG successor `b'` (across `ret`, fallthrough `jmp`, explicit
    `jmp`, normal fallthrough `brIf`, inverted-condition fallthrough `brIf`,
    and non-adjacent `brIf`). -/
theorem pgo_layout_step_bisim
    (cfg : CfgFunc) (L : LayoutPerm) (hValid : ValidLayout cfg.numBlocks L)
    (b : BlockId) (hb : b < cfg.numBlocks) (st : X64State) (k : Nat) :
    let lf := lowerLayout cfg L
    let p := L.posOf b
    let blk := cfg.blocks b
    let st1 := blk.body st
    execLinear (k + 1) lf p st =
      match blk.term with
      | .ret => .returned st1
      | .jmp t => execLinear k lf (L.posOf t) st1
      | .brIf r t f =>
        if st1.gpr r != 0 then execLinear k lf (L.posOf t) st1
        else execLinear k lf (L.posOf f) st1 := by
  intro lf p blk st1
  have hOrd : L.order p = b := hValid.leftInv b hb
  dsimp only [execLinear, lf, lowerLayout, blk, st1]
  simp only [hOrd]
  cases hTerm : (cfg.blocks b).term with
  | ret =>
    rfl
  | jmp t =>
    dsimp only [lowerTerm]
    by_cases hAdj : L.posOf t = p + 1
    · simp [hAdj]
    · have hBeq : (L.posOf t == p + 1) = false := beq_false_of_ne hAdj
      simp [hBeq]
  | brIf r t f =>
    dsimp only [lowerTerm]
    by_cases hF : L.posOf f = p + 1
    · simp only [hF, beq_self_eq_true, ↓reduceIte]
    · have hFBeq : (L.posOf f == p + 1) = false := beq_false_of_ne hF
      simp only [hFBeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hT : L.posOf t = p + 1
      · simp only [hT, beq_self_eq_true, ↓reduceIte]
        by_cases hEq0 : ((cfg.blocks b).body st).gpr r = 0
        · simp [hEq0]
        · have hBeq0 : (((cfg.blocks b).body st).gpr r == 0) = false := beq_false_of_ne hEq0
          have hBne0 : (((cfg.blocks b).body st).gpr r != 0) = true := by
            simp [bne, hBeq0]
          simp [hBeq0, hBne0]
      · have hTBeq : (L.posOf t == p + 1) = false := beq_false_of_ne hT
        simp only [hTBeq, Bool.false_eq_true, ↓reduceIte]

/-- General multi-step simulation starting from any valid block `b < cfg.numBlocks`. -/
theorem pgo_layout_multistep_bisim_from
    (cfg : CfgFunc) (hWf : cfg.Wf) (L : LayoutPerm) (hValid : ValidLayout cfg.numBlocks L)
    (k : Nat) :
    ∀ (b : BlockId), b < cfg.numBlocks → ∀ (st : X64State),
      execLinear k (lowerLayout cfg L) (L.posOf b) st = execCfg k cfg b st := by
  induction k with
  | zero =>
    intro b _ st
    rfl
  | succ k ih =>
    intro b hb st
    rw [pgo_layout_step_bisim cfg L hValid b hb st k]
    dsimp only [execCfg]
    have hBlkWf := hWf.2 b hb
    cases hTerm : (cfg.blocks b).term with
    | ret =>
      rfl
    | jmp t =>
      rw [hTerm] at hBlkWf
      exact ih t hBlkWf ((cfg.blocks b).body st)
    | brIf r t f =>
      rw [hTerm] at hBlkWf
      by_cases hCond : ((cfg.blocks b).body st).gpr r != 0
      · simp only [hCond, ↓reduceIte]
        exact ih t hBlkWf.1 ((cfg.blocks b).body st)
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact ih f hBlkWf.2 ((cfg.blocks b).body st)

/-- **Theorem 1b (`pgo_layout_multistep_bisim`)**:
    Starting from function entry (block `0`, pinned at physical position `0`),
    executing the PGO-reordered hot/cold linear code for ANY fuel `k` yields
    the **exact same `ExecResult` and `X64State`** as executing the original CFG! -/
theorem pgo_layout_multistep_bisim
    (cfg : CfgFunc) (hWf : cfg.Wf) (L : LayoutPerm) (hValid : ValidLayout cfg.numBlocks L)
    (k : Nat) (st : X64State) :
    execLinear k (lowerLayout cfg L) 0 st = execCfg k cfg 0 st := by
  have hPin := (hValid.entryPin hWf.1).2
  have h := pgo_layout_multistep_bisim_from cfg hWf L hValid k 0 hWf.1 st
  rwa [hPin] at h

/-- Canonical identity layout `[0, 1, ..., n - 1]` with `coldSplit = n`
    (matching `fallback_block_layout` in `zed/backend/x64_full/pgo_layout.zed`). -/
def identityLayout (n : Nat) : LayoutPerm :=
  { order := fun p => p, posOf := fun b => b, coldSplit := n }

/-- **Theorem 1c (`pgo_identity_layout_valid`)**:
    The fallback identity layout is always a valid bijection pinning entry block `0`. -/
theorem pgo_identity_layout_valid (n : Nat) :
    ValidLayout n (identityLayout n) :=
  { posBound := fun _ hb => hb
  , ordBound := fun _ hp => hp
  , leftInv := fun _ _ => rfl
  , rightInv := fun _ _ => rfl
  , entryPin := fun _ => ⟨rfl, rfl⟩
  , splitLe := Nat.le_refl n }

/-- Untrusted `.zprof` ingestion status matching `PgoStatus` in `pgo_layout.zed`. -/
inductive PgoStatus where
  | applied
  | fallbackEmpty
  | fallbackBadMagic
  | fallbackBadVersion
  | fallbackStaleFingerprint
  | fallbackMalformed
  deriving DecidableEq, Repr

/-- `.zprof` profile header & structural validation metadata. -/
structure ZprofMeta where
  magic       : Nat
  version     : Nat
  cfgFp       : Nat
  expectedFp  : Nat
  countsValid : Bool
  hasNonZero  : Bool
  numBlocks   : Nat
  deriving DecidableEq, Repr

/-- Wire constants matching `PGO_K[#magic]` and `PGO_K[#version]` in `pgo_layout.zed`. -/
def zprofMagic : Nat := 1515210575
def zprofVersion : Nat := 1

/-- Fail-closed `.zprof` validator mirroring `pgo_validate_graph_profile`. -/
def validateZprof (m : ZprofMeta) : PgoStatus :=
  if m.magic != zprofMagic then .fallbackBadMagic
  else if m.version != zprofVersion then .fallbackBadVersion
  else if m.expectedFp != 0 && m.cfgFp != m.expectedFp then .fallbackStaleFingerprint
  else if !m.countsValid then .fallbackMalformed
  else if !m.hasNonZero || m.numBlocks ≤ 1 then .fallbackEmpty
  else .applied

/-- Fail-closed layout selector: uses `candidate` only when `.zprof` validates
    as `#applied` and `permOk = true`, otherwise falls back to `identityLayout`. -/
def selectPgoLayout (m : ZprofMeta) (candidate : LayoutPerm) (permOk : Bool) : LayoutPerm :=
  if validateZprof m == .applied && permOk then candidate
  else identityLayout m.numBlocks

/-- **Theorem 1d (`pgo_zprof_fallback_preserves_semantics`)**:
    For ANY untrusted `.zprof` profile `m` and ANY candidate layout `candidate`:
    if `permOk = true` implies `ValidLayout cfg.numBlocks candidate`, then
    `selectPgoLayout` ALWAYS preserves exact CFG execution semantics —
    including on corrupt magic, wrong version, stale fingerprint, malformed
    counts, empty profile, or failed TCB permutation check! -/
theorem pgo_zprof_fallback_preserves_semantics
    (cfg : CfgFunc) (hWf : cfg.Wf) (m : ZprofMeta) (hBlocks : m.numBlocks = cfg.numBlocks)
    (candidate : LayoutPerm) (permOk : Bool)
    (hTcb : permOk = true → ValidLayout cfg.numBlocks candidate)
    (k : Nat) (st : X64State) :
    execLinear k (lowerLayout cfg (selectPgoLayout m candidate permOk)) 0 st =
      execCfg k cfg 0 st := by
  unfold selectPgoLayout
  by_cases hUse : (validateZprof m == .applied && permOk) = true
  · simp only [hUse, ↓reduceIte]
    have hPerm : permOk = true := by
      cases permOk <;> simp_all
    exact pgo_layout_multistep_bisim cfg hWf candidate (hTcb hPerm) k st
  · simp only [hUse, Bool.false_eq_true, ↓reduceIte, hBlocks]
    exact pgo_layout_multistep_bisim cfg hWf (identityLayout cfg.numBlocks)
      (pgo_identity_layout_valid cfg.numBlocks) k st

/-- **Theorem 1e (`pgo_hot_cold_partition_exact`)**:
    Under any `ValidLayout n L` with `0 < L.coldSplit`, every block `b < n` is
    placed in strictly one of the hot prefix (`L.posOf b < L.coldSplit`) or the
    cold suffix (`L.coldSplit ≤ L.posOf b < n`), and entry block `0` always
    resides in the hot prefix. -/
theorem pgo_hot_cold_partition_exact
    (n : Nat) (L : LayoutPerm) (hValid : ValidLayout n L) (hHotNonEmpty : 0 < L.coldSplit) :
    (0 < n → L.posOf 0 < L.coldSplit) ∧
    (∀ b, b < n →
      (L.posOf b < L.coldSplit ∧ ¬(L.coldSplit ≤ L.posOf b)) ∨
      (L.coldSplit ≤ L.posOf b ∧ L.posOf b < n ∧ ¬(L.posOf b < L.coldSplit))) := by
  constructor
  · intro hn
    rw [(hValid.entryPin hn).2]
    exact hHotNonEmpty
  · intro b hb
    have hLt := hValid.posBound b hb
    by_cases hHot : L.posOf b < L.coldSplit
    · left; exact ⟨hHot, Nat.not_le_of_lt hHot⟩
    · right; exact ⟨Nat.le_of_not_lt hHot, hLt, hHot⟩

/-! --- Part 1 Negative Controls --- -/

private def mkTestState (r0Val : Int) : X64State :=
  { rsp := 4096
  , rbp := 4160
  , gpr := updateReg (fun _ => 0) 0 r0Val
  , xmm := fun _ => 0
  , zf := false
  , stack := fun _ => 0 }

/-- **Negative Control 1a (`neg_unpinned_entry_diverges`)**:
    Swapping block `0` (returns `rax = 10`) and block `1` (returns `rax = 99`)
    without pinning entry block `0` at physical position `0` causes execution
    from physical position `0` to return `99 ≠ 10`! -/
theorem neg_unpinned_entry_diverges :
    let cfg : CfgFunc :=
      { numBlocks := 2
      , blocks := fun b =>
          if b == 0 then { body := fun s => { s with gpr := updateReg s.gpr 0 10 }, term := .ret }
          else { body := fun s => { s with gpr := updateReg s.gpr 0 99 }, term := .ret } }
    let badL : LayoutPerm :=
      { order := fun p => if p == 0 then 1 else 0
      , posOf := fun b => if b == 0 then 1 else 0
      , coldSplit := 2 }
    let st0 := mkTestState 0
    ∃ sOrig sBad,
      execCfg 2 cfg 0 st0 = .returned sOrig ∧
      execLinear 2 (lowerLayout cfg badL) 0 st0 = .returned sBad ∧
      sOrig.gpr 0 = 10 ∧
      sBad.gpr 0 = 99 ∧
      sBad.gpr 0 ≠ sOrig.gpr 0 := by
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩ <;> decide

/-- **Negative Control 1b (`neg_elided_nonadjacent_jmp_diverges`)**:
    In a 3-block CFG where block `0` jumps to block `2` (returning `42`) and
    block `1` is a cold block returning `7`, if a buggy layout places blocks
    as `[0, 1, 2]` (so `posOf 2 = 2 ≠ 0 + 1`) yet elides the explicit `jmpRel 2`
    as `.fallthrough`, execution falls through into block `1` and returns `7 ≠ 42`! -/
theorem neg_elided_nonadjacent_jmp_diverges :
    let cfg : CfgFunc :=
      { numBlocks := 3
      , blocks := fun b =>
          if b == 0 then { body := id, term := .jmp 2 }
          else if b == 1 then { body := fun s => { s with gpr := updateReg s.gpr 0 7 }, term := .ret }
          else { body := fun s => { s with gpr := updateReg s.gpr 0 42 }, term := .ret } }
    let buggyLf : LinearFunc :=
      { numBlocks := 3
      , phys := fun p =>
          if p == 0 then { body := id, term := .fallthrough }
          else if p == 1 then { body := fun s => { s with gpr := updateReg s.gpr 0 7 }, term := .ret }
          else { body := fun s => { s with gpr := updateReg s.gpr 0 42 }, term := .ret } }
    let st0 := mkTestState 0
    ∃ sOrig sBuggy,
      execCfg 4 cfg 0 st0 = .returned sOrig ∧
      execLinear 4 buggyLf 0 st0 = .returned sBuggy ∧
      sOrig.gpr 0 = 42 ∧
      sBuggy.gpr 0 = 7 ∧
      sBuggy.gpr 0 ≠ sOrig.gpr 0 := by
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩ <;> decide

/-- **Negative Control 1c (`neg_uninverted_cc_true_fallthrough_diverges`)**:
    When `brIf r0 t=1 f=2` lays out the true target `t=1` at fallthrough `p + 1 = 1`
    and outlines the false target `f=2` to `p = 2`, emitting `jccNeFallthrough r0 2`
    WITHOUT inverting `jcc_ne` to `jcc_eq` branches to the cold block `2` when
    `r0 = 1 ≠ 0`, returning `-1 ≠ 100`! -/
theorem neg_uninverted_cc_true_fallthrough_diverges :
    let cfg : CfgFunc :=
      { numBlocks := 3
      , blocks := fun b =>
          if b == 0 then { body := id, term := .brIf 0 1 2 }
          else if b == 1 then { body := fun s => { s with gpr := updateReg s.gpr 0 100 }, term := .ret }
          else { body := fun s => { s with gpr := updateReg s.gpr 0 (-1) }, term := .ret } }
    let buggyLf : LinearFunc :=
      { numBlocks := 3
      , phys := fun p =>
          if p == 0 then { body := id, term := .jccNeFallthrough 0 2 }
          else if p == 1 then { body := fun s => { s with gpr := updateReg s.gpr 0 100 }, term := .ret }
          else { body := fun s => { s with gpr := updateReg s.gpr 0 (-1) }, term := .ret } }
    let st0 := mkTestState 1
    ∃ sOrig sBuggy,
      execCfg 4 cfg 0 st0 = .returned sOrig ∧
      execLinear 4 buggyLf 0 st0 = .returned sBuggy ∧
      sOrig.gpr 0 = 100 ∧
      sBuggy.gpr 0 = -1 ∧
      sBuggy.gpr 0 ≠ sOrig.gpr 0 := by
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩ <;> decide

/-! ============================================================================
    Part 2: Fixed-Frame Caller-Saved Register Shrink-Wrapping Around Cold Calls
            (models `emit_cold_regs`, `cold_save_disp`, `lower_preserving_cold_call`
             in `zed/backend/x64_full/x64_cold_stubs.zed`)
    ============================================================================ -/

/-- Fixed-frame metadata matching `RegAllocPlan` fields used by `cold_save_disp`
    and `cold_save_fits` in `zed/backend/x64_full/x64_cold_stubs.zed`. -/
structure ColdFrameLayout where
  calleeCount : Nat
  spillSlots  : Nat
  saveGprs    : List RegId
  saveXmms    : List RegId

/-- Exact `rbp` byte displacement for cold-save slot `slotIdx`:
    `cold_save_disp(ra, slot_idx) = -8 * (callee_count + spill_slots + slot_idx + 1)`. -/
def coldSaveDisp (fl : ColdFrameLayout) (slotIdx : Nat) : Int :=
  -8 * ((fl.calleeCount + fl.spillSlots + slotIdx + 1 : Nat) : Int)

/-- Byte address of cold-save slot `slotIdx` in a fixed frame rooted at `rbp`. -/
def coldSaveAddr (fl : ColdFrameLayout) (rbp : Int) (slotIdx : Nat) : Int :=
  rbp + coldSaveDisp fl slotIdx

/-- Frame-header boundary: all saved-`rbp`, callee-saved, and spill slots lie at
    addresses `≥ frameHeaderFloor fl rbp`, while all cold-save slots lie strictly
    below it. -/
def frameHeaderFloor (fl : ColdFrameLayout) (rbp : Int) : Int :=
  rbp - 8 * ((fl.calleeCount + fl.spillSlots : Nat) : Int)

/-- Frame-fit predicate matching `cold_save_fits(fn, ra)`:
    all `saveGprs.length + saveXmms.length` cold-save slots fit strictly inside
    `[rsp, frameHeaderFloor fl rbp)`. -/
def ColdFrameLayout.Fits (fl : ColdFrameLayout) (rsp rbp : Int) : Prop :=
  rsp ≤ rbp - 8 * ((fl.calleeCount + fl.spillSlots + fl.saveGprs.length + fl.saveXmms.length : Nat) : Int)

/-- **Theorem 2a (`cold_save_disp_injective`)**:
    Distinct cold-save slot indices map to distinct byte addresses. -/
theorem cold_save_disp_injective (fl : ColdFrameLayout) (rbp : Int) (i j : Nat)
    (hNe : i ≠ j) :
    coldSaveAddr fl rbp i ≠ coldSaveAddr fl rbp j := by
  simp only [coldSaveAddr, coldSaveDisp]
  omega

/-- **Theorem 2b (`cold_save_slots_disjoint_from_frame_header`)**:
    Every cold-save slot `k < saveGprs.length + saveXmms.length` lies strictly
    inside `[rsp, frameHeaderFloor fl rbp)`, so cold-call register saves can
    NEVER overwrite saved `rbp`, callee-saved slots, regular spill slots, or
    any address `< rsp` owned by the callee! -/
theorem cold_save_slots_disjoint_from_frame_header
    (fl : ColdFrameLayout) (rsp rbp : Int) (hFits : fl.Fits rsp rbp)
    (k : Nat) (hk : k < fl.saveGprs.length + fl.saveXmms.length) :
    rsp ≤ coldSaveAddr fl rbp k ∧ coldSaveAddr fl rbp k < frameHeaderFloor fl rbp := by
  simp only [ColdFrameLayout.Fits, coldSaveAddr, coldSaveDisp, frameHeaderFloor] at hFits ⊢
  constructor <;> omega

/-- Saves a list of GPRs starting at slot index `idx` into `[rbp + coldSaveDisp fl (idx + offset)]`. -/
def saveGprList (fl : ColdFrameLayout) : Nat → List RegId → X64State → X64State
  | _, [], st => st
  | idx, r :: rs, st =>
    let addr := coldSaveAddr fl st.rbp idx
    let st1 := { st with stack := writeStack st.stack addr (st.gpr r) }
    saveGprList fl (idx + 1) rs st1

/-- Restores a list of GPRs starting at slot index `idx` from `[rbp + coldSaveDisp fl (idx + offset)]`,
    skipping optional return-value destination registers `skip1` / `skip2`
    (matching `emit_cold_regs` in `x64_cold_stubs.zed`). Note: `mov` loads do NOT modify `zf`! -/
def restoreGprList (fl : ColdFrameLayout) (skip1 skip2 : Option RegId) :
    Nat → List RegId → X64State → X64State
  | _, [], st => st
  | idx, r :: rs, st =>
    let st1 :=
      if some r == skip1 || some r == skip2 then st
      else { st with gpr := updateReg st.gpr r (st.stack (coldSaveAddr fl st.rbp idx)) }
    restoreGprList fl skip1 skip2 (idx + 1) rs st1

/-- Saves a list of XMM registers starting at slot index `idx`. -/
def saveXmmList (fl : ColdFrameLayout) : Nat → List RegId → X64State → X64State
  | _, [], st => st
  | idx, x :: xs, st =>
    let addr := coldSaveAddr fl st.rbp idx
    let st1 := { st with stack := writeStack st.stack addr (st.xmm x) }
    saveXmmList fl (idx + 1) xs st1

/-- Restores a list of XMM registers starting at slot index `idx` (`movsd` does NOT modify `zf`). -/
def restoreXmmList (fl : ColdFrameLayout) : Nat → List RegId → X64State → X64State
  | _, [], st => st
  | idx, x :: xs, st =>
    let st1 := { st with xmm := updateReg st.xmm x (st.stack (coldSaveAddr fl st.rbp idx)) }
    restoreXmmList fl (idx + 1) xs st1

/-- Full `emit_cold_regs(..., is_save := true)` saving `saveGprs` at slots `0..g-1`
    and `saveXmms` at slots `g..g+x-1`. -/
def emitColdSave (fl : ColdFrameLayout) (st : X64State) : X64State :=
  saveXmmList fl fl.saveGprs.length fl.saveXmms (saveGprList fl 0 fl.saveGprs st)

/-- Full `emit_cold_regs(..., is_save := false, skip1, skip2)`. -/
def emitColdRestore (fl : ColdFrameLayout) (skip1 skip2 : Option RegId) (st : X64State) : X64State :=
  restoreXmmList fl fl.saveGprs.length fl.saveXmms (restoreGprList fl skip1 skip2 0 fl.saveGprs st)

/-! --- Structural Lemmas for `saveGprList` / `restoreGprList` / `saveXmmList` / `restoreXmmList` --- -/

private theorem saveGprList_meta (fl : ColdFrameLayout) (rs : List RegId) :
    ∀ (idx : Nat) (st : X64State),
      (saveGprList fl idx rs st).rsp = st.rsp ∧
      (saveGprList fl idx rs st).rbp = st.rbp ∧
      (saveGprList fl idx rs st).gpr = st.gpr ∧
      (saveGprList fl idx rs st).xmm = st.xmm ∧
      (saveGprList fl idx rs st).zf = st.zf := by
  induction rs with
  | nil => intro idx st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
    intro idx st
    exact ih (idx + 1) { st with stack := writeStack st.stack (coldSaveAddr fl st.rbp idx) (st.gpr r) }

private theorem saveXmmList_meta (fl : ColdFrameLayout) (xs : List RegId) :
    ∀ (idx : Nat) (st : X64State),
      (saveXmmList fl idx xs st).rsp = st.rsp ∧
      (saveXmmList fl idx xs st).rbp = st.rbp ∧
      (saveXmmList fl idx xs st).gpr = st.gpr ∧
      (saveXmmList fl idx xs st).xmm = st.xmm ∧
      (saveXmmList fl idx xs st).zf = st.zf := by
  induction xs with
  | nil => intro idx st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro idx st
    exact ih (idx + 1) { st with stack := writeStack st.stack (coldSaveAddr fl st.rbp idx) (st.xmm x) }

private theorem restoreGprList_meta (fl : ColdFrameLayout) (s1 s2 : Option RegId) (rs : List RegId) :
    ∀ (idx : Nat) (st : X64State),
      (restoreGprList fl s1 s2 idx rs st).rsp = st.rsp ∧
      (restoreGprList fl s1 s2 idx rs st).rbp = st.rbp ∧
      (restoreGprList fl s1 s2 idx rs st).xmm = st.xmm ∧
      (restoreGprList fl s1 s2 idx rs st).zf = st.zf ∧
      (restoreGprList fl s1 s2 idx rs st).stack = st.stack := by
  induction rs with
  | nil => intro idx st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
    intro idx st
    dsimp only [restoreGprList]
    split
    · exact ih (idx + 1) st
    · exact ih (idx + 1) _

private theorem restoreXmmList_meta (fl : ColdFrameLayout) (xs : List RegId) :
    ∀ (idx : Nat) (st : X64State),
      (restoreXmmList fl idx xs st).rsp = st.rsp ∧
      (restoreXmmList fl idx xs st).rbp = st.rbp ∧
      (restoreXmmList fl idx xs st).gpr = st.gpr ∧
      (restoreXmmList fl idx xs st).zf = st.zf ∧
      (restoreXmmList fl idx xs st).stack = st.stack := by
  induction xs with
  | nil => intro idx st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro idx st
    exact ih (idx + 1) _

private theorem saveGprList_stack_outside (fl : ColdFrameLayout) (rs : List RegId) :
    ∀ (idx : Nat) (st : X64State) (a : Int),
      (∀ k, idx ≤ k → k < idx + rs.length → a ≠ coldSaveAddr fl st.rbp k) →
      (saveGprList fl idx rs st).stack a = st.stack a := by
  induction rs with
  | nil => intro _ _ _ _; rfl
  | cons r rs ih =>
    intro idx st a hOut
    dsimp only [saveGprList]
    have hRest := ih (idx + 1)
      { st with stack := writeStack st.stack (coldSaveAddr fl st.rbp idx) (st.gpr r) }
      a (fun k hk1 hk2 => hOut k (by omega) (by simp only [List.length_cons]; omega))
    rw [hRest]
    exact writeStack_ne st.stack (coldSaveAddr fl st.rbp idx) a (st.gpr r)
      (hOut idx (Nat.le_refl idx) (by simp only [List.length_cons]; omega))

private theorem saveXmmList_stack_outside (fl : ColdFrameLayout) (xs : List RegId) :
    ∀ (idx : Nat) (st : X64State) (a : Int),
      (∀ k, idx ≤ k → k < idx + xs.length → a ≠ coldSaveAddr fl st.rbp k) →
      (saveXmmList fl idx xs st).stack a = st.stack a := by
  induction xs with
  | nil => intro _ _ _ _; rfl
  | cons x xs ih =>
    intro idx st a hOut
    dsimp only [saveXmmList]
    have hRest := ih (idx + 1)
      { st with stack := writeStack st.stack (coldSaveAddr fl st.rbp idx) (st.xmm x) }
      a (fun k hk1 hk2 => hOut k (by omega) (by simp only [List.length_cons]; omega))
    rw [hRest]
    exact writeStack_ne st.stack (coldSaveAddr fl st.rbp idx) a (st.xmm x)
      (hOut idx (Nat.le_refl idx) (by simp only [List.length_cons]; omega))

private theorem saveGprList_slot_value (fl : ColdFrameLayout) (rs : List RegId) :
    ∀ (idx offset : Nat) (st : X64State) (hLt : offset < rs.length),
      (saveGprList fl idx rs st).stack (coldSaveAddr fl st.rbp (idx + offset)) =
        st.gpr (rs.get ⟨offset, hLt⟩) := by
  induction rs with
  | nil => intro _ _ _ hLt; exact nomatch hLt
  | cons r rs ih =>
    intro idx offset st hLt
    cases offset with
    | zero =>
      dsimp only [saveGprList, List.get]
      simp only [Nat.add_zero]
      rw [saveGprList_stack_outside fl rs (idx + 1) _ (coldSaveAddr fl st.rbp idx)]
      · exact writeStack_eq st.stack (coldSaveAddr fl st.rbp idx) (st.gpr r)
      · intro k hk1 _
        exact cold_save_disp_injective fl st.rbp idx k (by omega)
    | succ m =>
      dsimp only [saveGprList, List.get]
      have hLt' : m < rs.length := Nat.lt_of_succ_lt_succ hLt
      have hIdx : idx + (m + 1) = (idx + 1) + m := by omega
      rw [hIdx]
      exact ih (idx + 1) m _ hLt'

private theorem saveXmmList_slot_value (fl : ColdFrameLayout) (xs : List RegId) :
    ∀ (idx offset : Nat) (st : X64State) (hLt : offset < xs.length),
      (saveXmmList fl idx xs st).stack (coldSaveAddr fl st.rbp (idx + offset)) =
        st.xmm (xs.get ⟨offset, hLt⟩) := by
  induction xs with
  | nil => intro _ _ _ hLt; exact nomatch hLt
  | cons x xs ih =>
    intro idx offset st hLt
    cases offset with
    | zero =>
      dsimp only [saveXmmList, List.get]
      simp only [Nat.add_zero]
      rw [saveXmmList_stack_outside fl xs (idx + 1) _ (coldSaveAddr fl st.rbp idx)]
      · exact writeStack_eq st.stack (coldSaveAddr fl st.rbp idx) (st.xmm x)
      · intro k hk1 _
        exact cold_save_disp_injective fl st.rbp idx k (by omega)
    | succ m =>
      dsimp only [saveXmmList, List.get]
      have hLt' : m < xs.length := Nat.lt_of_succ_lt_succ hLt
      have hIdx : idx + (m + 1) = (idx + 1) + m := by omega
      rw [hIdx]
      exact ih (idx + 1) m _ hLt'

private theorem restoreGprList_nonmem (fl : ColdFrameLayout) (s1 s2 : Option RegId) (rs : List RegId) :
    ∀ (idx : Nat) (st : X64State) (q : RegId),
      q ∉ rs → (restoreGprList fl s1 s2 idx rs st).gpr q = st.gpr q := by
  induction rs with
  | nil => intro _ _ _ _; rfl
  | cons r rs ih =>
    intro idx st q hNotMem
    have hNe : q ≠ r := fun h => hNotMem (by simp [h])
    have hNotRs : q ∉ rs := fun h => hNotMem (by simp [h])
    dsimp only [restoreGprList]
    split
    · exact ih (idx + 1) st q hNotRs
    · rw [ih (idx + 1) _ q hNotRs]
      exact updateReg_ne st.gpr r q _ hNe

private theorem restoreGprList_skipped (fl : ColdFrameLayout) (s1 s2 : Option RegId) (rs : List RegId) :
    ∀ (idx : Nat) (st : X64State) (q : RegId),
      (some q = s1 ∨ some q = s2) → (restoreGprList fl s1 s2 idx rs st).gpr q = st.gpr q := by
  induction rs with
  | nil => intro _ _ _ _; rfl
  | cons r rs ih =>
    intro idx st q hSkip
    dsimp only [restoreGprList]
    by_cases hEq : q = r
    · subst hEq
      have hCond : (some q == s1 || some q == s2) = true := by
        rcases hSkip with h1 | h2
        · simp [h1]
        · simp [h2]
      simp only [hCond, ↓reduceIte]
      exact ih (idx + 1) st q hSkip
    · split
      · exact ih (idx + 1) st q hSkip
      · rw [ih (idx + 1) _ q hSkip]
        exact updateReg_ne st.gpr r q _ hEq

private theorem restoreGprList_restores (fl : ColdFrameLayout) (s1 s2 : Option RegId) (rs : List RegId) :
    ∀ (idx : Nat) (st0 stMid : X64State),
      rs.Nodup →
      stMid.rbp = st0.rbp →
      (∀ offset (hLt : offset < rs.length),
        stMid.stack (coldSaveAddr fl st0.rbp (idx + offset)) = st0.gpr (rs.get ⟨offset, hLt⟩)) →
      ∀ q, q ∈ rs → some q ≠ s1 → some q ≠ s2 →
        (restoreGprList fl s1 s2 idx rs stMid).gpr q = st0.gpr q := by
  induction rs with
  | nil => intro _ _ _ _ _ _ _ hMem; exact nomatch hMem
  | cons r rs ih =>
    intro idx st0 stMid hNodup hRbp hSlots q hMem hNs1 hNs2
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotInRs, hNodupRs⟩
    dsimp only [restoreGprList]
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      have hCond : (some q == s1 || some q == s2) = false := by
        simp [beq_false_of_ne hNs1, beq_false_of_ne hNs2]
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      rw [restoreGprList_nonmem fl s1 s2 rs (idx + 1) _ q hNotInRs]
      dsimp only
      rw [updateReg_eq, hRbp]
      have h0 := hSlots 0 (by simp)
      simpa using h0
    | inr hInRs =>
      have hSlots' : ∀ offset (hLt : offset < rs.length),
          stMid.stack (coldSaveAddr fl st0.rbp ((idx + 1) + offset)) =
            st0.gpr (rs.get ⟨offset, hLt⟩) := by
        intro offset hLt
        have h := hSlots (offset + 1) (Nat.succ_lt_succ hLt)
        have hIdx : idx + (offset + 1) = (idx + 1) + offset := by omega
        rw [← hIdx]
        exact h
      split
      · exact ih (idx + 1) st0 stMid hNodupRs hRbp hSlots' q hInRs hNs1 hNs2
      · exact ih (idx + 1) st0 { stMid with gpr := updateReg stMid.gpr r (stMid.stack (coldSaveAddr fl stMid.rbp idx)) } hNodupRs hRbp hSlots' q hInRs hNs1 hNs2

private theorem restoreXmmList_nonmem (fl : ColdFrameLayout) (xs : List RegId) :
    ∀ (idx : Nat) (st : X64State) (q : RegId),
      q ∉ xs → (restoreXmmList fl idx xs st).xmm q = st.xmm q := by
  induction xs with
  | nil => intro _ _ _ _; rfl
  | cons x xs ih =>
    intro idx st q hNotMem
    have hNe : q ≠ x := fun h => hNotMem (by simp [h])
    have hNotXs : q ∉ xs := fun h => hNotMem (by simp [h])
    dsimp only [restoreXmmList]
    rw [ih (idx + 1) _ q hNotXs]
    exact updateReg_ne st.xmm x q _ hNe

private theorem restoreXmmList_restores (fl : ColdFrameLayout) (xs : List RegId) :
    ∀ (idx : Nat) (st0 stMid : X64State),
      xs.Nodup →
      stMid.rbp = st0.rbp →
      (∀ offset (hLt : offset < xs.length),
        stMid.stack (coldSaveAddr fl st0.rbp (idx + offset)) = st0.xmm (xs.get ⟨offset, hLt⟩)) →
      ∀ q, q ∈ xs →
        (restoreXmmList fl idx xs stMid).xmm q = st0.xmm q := by
  induction xs with
  | nil => intro _ _ _ _ _ _ _ hMem; exact nomatch hMem
  | cons x xs ih =>
    intro idx st0 stMid hNodup hRbp hSlots q hMem
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotInXs, hNodupXs⟩
    dsimp only [restoreXmmList]
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      rw [restoreXmmList_nonmem fl xs (idx + 1) _ q hNotInXs]
      dsimp only
      rw [updateReg_eq, hRbp]
      have h0 := hSlots 0 (by simp)
      simpa using h0
    | inr hInXs =>
      have hSlots' : ∀ offset (hLt : offset < xs.length),
          stMid.stack (coldSaveAddr fl st0.rbp ((idx + 1) + offset)) =
            st0.xmm (xs.get ⟨offset, hLt⟩) := by
        intro offset hLt
        have h := hSlots (offset + 1) (Nat.succ_lt_succ hLt)
        have hIdx : idx + (offset + 1) = (idx + 1) + offset := by omega
        rw [← hIdx]
        exact h
      exact ih (idx + 1) st0 { stMid with xmm := updateReg stMid.xmm x (stMid.stack (coldSaveAddr fl stMid.rbp idx)) } hNodupXs hRbp hSlots' q hInXs

/-- SysV AMD64 callee contract: a conforming callee may arbitrarily clobber
    all caller-saved GPRs, all XMM registers, flags, and stack memory strictly
    below `stIn.rsp`, while preserving `rsp`, `rbp`, all SysV callee-saved GPRs,
    and all caller stack memory at addresses `≥ stIn.rsp`. -/
structure SysVCalleeContract (f : X64State → X64State) : Prop where
  preservesRsp        : ∀ st, (f st).rsp = st.rsp
  preservesRbp        : ∀ st, (f st).rbp = st.rbp
  preservesCalleeGprs : ∀ st r, r ∈ sysvCalleeSavedGprs → (f st).gpr r = st.gpr r
  preservesCallerStk  : ∀ st a, st.rsp ≤ a → (f st).stack a = st.stack a

/-- Argument-marshaling contract (`marshal_call_args` / `emit_par_copy_pair`):
    may only write argument/scratch caller-saved GPRs and XMMs; preserves `rsp`,
    `rbp`, all SysV callee-saved GPRs, and the entire caller stack `≥ rsp`. -/
abbrev MarshalContract := SysVCalleeContract

/-- Optional return-value store step after a cold call:
    - `none` : void cold call (e.g., `rc_drop` / `int_rc_guard`)
    - `one dst` : single-register return (`mov dst, rax`)
    - `word dstLo dstHi` : 128-bit `IR_CALL_WORD` return (`mov dstLo, rax; mov dstHi, rdx`) -/
inductive ColdRetStore where
  | void
  | one (dst : RegId)
  | word (dstLo dstHi : RegId)

def applyColdRetStore (ret : ColdRetStore) (st : X64State) : X64State :=
  match ret with
  | .void => st
  | .one dst => { st with gpr := updateReg st.gpr dst (st.gpr regRax) }
  | .word dstLo dstHi =>
    let lo := st.gpr regRax
    let hi := st.gpr regRdx
    { st with gpr := updateReg (updateReg st.gpr dstLo lo) dstHi hi }

def ColdRetStore.skip1 : ColdRetStore → Option RegId
  | .void => none
  | .one d => some d
  | .word d _ => some d

def ColdRetStore.skip2 : ColdRetStore → Option RegId
  | .void => none
  | .one _ => none
  | .word _ d => some d

/-- Complete shrink-wrapped cold call sequence matching `lower_preserving_cold_call`
    in `zed/backend/x64_full/x64_cold_stubs.zed`:
    1. `emitColdSave` (fixed-frame `rbp`-relative stores of live caller-saved GPRs & XMMs)
    2. `marshal` (SysV argument marshaling)
    3. `callee` (SysV `call_rel32`)
    4. `applyColdRetStore` (store `rax` / `rdx` to destination reg(s))
    5. `emitColdRestore` (restore saved GPRs skipping return dsts, plus saved XMMs) -/
def execColdWrappedCall
    (fl : ColdFrameLayout)
    (marshal callee : X64State → X64State)
    (ret : ColdRetStore)
    (st : X64State) : X64State :=
  let st1 := emitColdSave fl st
  let st2 := marshal st1
  let st3 := callee st2
  let st4 := applyColdRetStore ret st3
  emitColdRestore fl ret.skip1 ret.skip2 st4

/-- **Theorem 2c (`cold_shrink_wrap_preserves_rsp_align16`)**:
    Because fixed-frame `rbp`-relative shrink-wrapping never adjusts `rsp`,
    a 16-byte-aligned caller stack (`st.rsp % 16 = 0`) remains 16-byte-aligned
    at the cold `call` site AND identical (`stOut.rsp = st.rsp`, `stOut.rbp = st.rbp`)
    after the shrink-wrapped cold call returns! -/
theorem cold_shrink_wrap_preserves_rsp_align16
    (fl : ColdFrameLayout) (marshal callee : X64State → X64State) (ret : ColdRetStore)
    (hMarshal : MarshalContract marshal) (hCallee : SysVCalleeContract callee)
    (st : X64State) (hAlign : st.rsp % 16 = 0) :
    let stAtCall := marshal (emitColdSave fl st)
    let stOut := execColdWrappedCall fl marshal callee ret st
    stAtCall.rsp = st.rsp ∧
    stAtCall.rsp % 16 = 0 ∧
    stOut.rsp = st.rsp ∧
    stOut.rbp = st.rbp := by
  have hSvG := saveGprList_meta fl fl.saveGprs 0 st
  have hSvX := saveXmmList_meta fl fl.saveXmms fl.saveGprs.length (saveGprList fl 0 fl.saveGprs st)
  have hSvRsp : (emitColdSave fl st).rsp = st.rsp := by
    dsimp only [emitColdSave]; rw [hSvX.1, hSvG.1]
  have hSvRbp : (emitColdSave fl st).rbp = st.rbp := by
    dsimp only [emitColdSave]; rw [hSvX.2.1, hSvG.2.1]
  have hCallRsp : (marshal (emitColdSave fl st)).rsp = st.rsp := by
    rw [hMarshal.preservesRsp, hSvRsp]
  have hCallRbp : (marshal (emitColdSave fl st)).rbp = st.rbp := by
    rw [hMarshal.preservesRbp, hSvRbp]
  have hRetRsp : (applyColdRetStore ret (callee (marshal (emitColdSave fl st)))).rsp = st.rsp := by
    cases ret <;> simp [applyColdRetStore, hCallee.preservesRsp, hCallRsp]
  have hRetRbp : (applyColdRetStore ret (callee (marshal (emitColdSave fl st)))).rbp = st.rbp := by
    cases ret <;> simp [applyColdRetStore, hCallee.preservesRbp, hCallRbp]
  refine ⟨hCallRsp, ?_, ?_, ?_⟩
  · rw [hCallRsp]; exact hAlign
  · dsimp only [execColdWrappedCall, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).1,
        (restoreGprList_meta fl ret.skip1 ret.skip2 fl.saveGprs 0 _).1, hRetRsp]
  · dsimp only [execColdWrappedCall, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).2.1,
        (restoreGprList_meta fl ret.skip1 ret.skip2 fl.saveGprs 0 _).2.1, hRetRbp]

/-- **Theorem 2d (`cold_shrink_wrap_preserves_sysv_abi`)**:
    Master shrink-wrapping soundness theorem! Under:
    1. distinct saved GPRs (`fl.saveGprs.Nodup`) and XMMs (`fl.saveXmms.Nodup`),
    2. frame-fit invariant `fl.Fits st.rsp st.rbp`,
    3. conforming SysV argument marshaling `hMarshal` and callee `hCallee`, and
    4. return destination registers not aliasing any SysV callee-saved register:
    executing `execColdWrappedCall fl marshal callee ret st` guarantees:
    - exact preservation of `rsp` and `rbp`,
    - exact preservation of EVERY SysV callee-saved GPR (`rbx, r12, r13, r14, r15`),
    - exact restoration of EVERY saved caller-saved GPR `r ∈ fl.saveGprs` (excluding
      the return destination(s) `skip1`, `skip2`),
    - exact restoration of EVERY saved XMM register `x ∈ fl.saveXmms`, and
    - exact preservation of EVERY frame-header / spill / caller stack slot
      at any address `a ≥ frameHeaderFloor fl st.rbp`! -/
theorem cold_shrink_wrap_preserves_sysv_abi
    (fl : ColdFrameLayout) (marshal callee : X64State → X64State) (ret : ColdRetStore)
    (hGprNodup : fl.saveGprs.Nodup)
    (hXmmNodup : fl.saveXmms.Nodup)
    (hMarshal : MarshalContract marshal)
    (hCallee : SysVCalleeContract callee)
    (st : X64State)
    (hFits : fl.Fits st.rsp st.rbp)
    (hCalleeDisj : ∀ r, r ∈ sysvCalleeSavedGprs →
      some r ≠ ret.skip1 ∧ some r ≠ ret.skip2 ∧ r ∉ fl.saveGprs) :
    let stOut := execColdWrappedCall fl marshal callee ret st
    stOut.rsp = st.rsp ∧
    stOut.rbp = st.rbp ∧
    (∀ r, r ∈ sysvCalleeSavedGprs → stOut.gpr r = st.gpr r) ∧
    (∀ r, r ∈ fl.saveGprs → some r ≠ ret.skip1 → some r ≠ ret.skip2 → stOut.gpr r = st.gpr r) ∧
    (∀ x, x ∈ fl.saveXmms → stOut.xmm x = st.xmm x) ∧
    (∀ a, frameHeaderFloor fl st.rbp ≤ a → stOut.stack a = st.stack a) := by
  let st1 := emitColdSave fl st
  let st2 := marshal st1
  let st3 := callee st2
  let st4 := applyColdRetStore ret st3
  have hSvG := saveGprList_meta fl fl.saveGprs 0 st
  have hSvX := saveXmmList_meta fl fl.saveXmms fl.saveGprs.length (saveGprList fl 0 fl.saveGprs st)
  have hSt1Rsp : st1.rsp = st.rsp := by dsimp only [st1, emitColdSave]; rw [hSvX.1, hSvG.1]
  have hSt1Rbp : st1.rbp = st.rbp := by dsimp only [st1, emitColdSave]; rw [hSvX.2.1, hSvG.2.1]
  have hSt1Gpr : st1.gpr = st.gpr := by dsimp only [st1, emitColdSave]; rw [hSvX.2.2.1, hSvG.2.2.1]
  have hSt2Rsp : st2.rsp = st.rsp := by dsimp only [st2]; rw [hMarshal.preservesRsp, hSt1Rsp]
  have hSt2Rbp : st2.rbp = st.rbp := by dsimp only [st2]; rw [hMarshal.preservesRbp, hSt1Rbp]
  have hSt3Rsp : st3.rsp = st.rsp := by dsimp only [st3]; rw [hCallee.preservesRsp, hSt2Rsp]
  have hSt3Rbp : st3.rbp = st.rbp := by dsimp only [st3]; rw [hCallee.preservesRbp, hSt2Rbp]
  have hSt4Rsp : st4.rsp = st.rsp := by cases ret <;> simp [st4, applyColdRetStore, hSt3Rsp]
  have hSt4Rbp : st4.rbp = st.rbp := by cases ret <;> simp [st4, applyColdRetStore, hSt3Rbp]
  have hSt4Stack : st4.stack = st3.stack := by cases ret <;> rfl
  -- Stack preservation from st1 through marshal + callee + retStore for all a ≥ st.rsp
  have hStkPres : ∀ a, st.rsp ≤ a → st4.stack a = st1.stack a := by
    intro a ha
    rw [hSt4Stack]
    dsimp only [st3, st2]
    rw [hCallee.preservesCallerStk st2 a (by rw [hSt2Rsp]; exact ha)]
    rw [hMarshal.preservesCallerStk st1 a (by rw [hSt1Rsp]; exact ha)]
  -- GPR slot values in st4.stack match st.gpr
  have hGprSlots : ∀ offset (hLt : offset < fl.saveGprs.length),
      st4.stack (coldSaveAddr fl st.rbp (0 + offset)) = st.gpr (fl.saveGprs.get ⟨offset, hLt⟩) := by
    intro offset hLt
    have hBounds := cold_save_slots_disjoint_from_frame_header fl st.rsp st.rbp hFits offset (by omega)
    rw [Nat.zero_add, hStkPres _ hBounds.1]
    dsimp only [st1, emitColdSave]
    rw [saveXmmList_stack_outside fl fl.saveXmms fl.saveGprs.length _ (coldSaveAddr fl st.rbp offset)]
    · have hVal := saveGprList_slot_value fl fl.saveGprs 0 offset st hLt
      simpa using hVal
    · intro k hk1 _
      rw [hSvG.2.1]
      exact cold_save_disp_injective fl st.rbp offset k (by omega)
  -- XMM slot values in (restoreGprList ... st4).stack match st.xmm
  have hXmmSlots : ∀ offset (hLt : offset < fl.saveXmms.length),
      (restoreGprList fl ret.skip1 ret.skip2 0 fl.saveGprs st4).stack
        (coldSaveAddr fl st.rbp (fl.saveGprs.length + offset)) =
        st.xmm (fl.saveXmms.get ⟨offset, hLt⟩) := by
    intro offset hLt
    rw [(restoreGprList_meta fl ret.skip1 ret.skip2 fl.saveGprs 0 st4).2.2.2.2]
    have hBounds := cold_save_slots_disjoint_from_frame_header fl st.rsp st.rbp hFits
      (fl.saveGprs.length + offset) (by omega)
    rw [hStkPres _ hBounds.1]
    dsimp only [st1, emitColdSave]
    have hVal := saveXmmList_slot_value fl fl.saveXmms fl.saveGprs.length offset
      (saveGprList fl 0 fl.saveGprs st) hLt
    rw [hSvG.2.1, hSvG.2.2.2.1] at hVal
    exact hVal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- rsp
    dsimp only [execColdWrappedCall, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).1,
        (restoreGprList_meta fl ret.skip1 ret.skip2 fl.saveGprs 0 _).1, hSt4Rsp]
  · -- rbp
    dsimp only [execColdWrappedCall, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).2.1,
        (restoreGprList_meta fl ret.skip1 ret.skip2 fl.saveGprs 0 _).2.1, hSt4Rbp]
  · -- SysV callee-saved GPRs
    intro r hr
    rcases hCalleeDisj r hr with ⟨hNs1, hNs2, hNotInSave⟩
    dsimp only [execColdWrappedCall, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).2.2.1]
    rw [restoreGprList_nonmem fl ret.skip1 ret.skip2 fl.saveGprs 0 st4 r hNotInSave]
    have hSt4Gpr : st4.gpr r = st3.gpr r := by
      cases ret with
      | void => rfl
      | one d =>
        have hNe : r ≠ d := fun h => hNs1 (by simp [ColdRetStore.skip1, h])
        exact updateReg_ne st3.gpr d r _ hNe
      | word d1 d2 =>
        have hNe1 : r ≠ d1 := fun h => hNs1 (by simp [ColdRetStore.skip1, h])
        have hNe2 : r ≠ d2 := fun h => hNs2 (by simp [ColdRetStore.skip2, h])
        dsimp only [st4, applyColdRetStore]
        rw [updateReg_ne _ d2 r _ hNe2, updateReg_ne _ d1 r _ hNe1]
    rw [hSt4Gpr]
    dsimp only [st3, st2]
    rw [hCallee.preservesCalleeGprs st2 r hr, hMarshal.preservesCalleeGprs st1 r hr, hSt1Gpr]
  · -- saved caller-saved GPRs (excluding return destinations)
    intro r hr hNs1 hNs2
    dsimp only [execColdWrappedCall, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).2.2.1]
    exact restoreGprList_restores fl ret.skip1 ret.skip2 fl.saveGprs 0 st st4
      hGprNodup hSt4Rbp hGprSlots r hr hNs1 hNs2
  · -- saved XMMs
    intro x hx
    dsimp only [execColdWrappedCall, emitColdRestore]
    have hMidRbp : (restoreGprList fl ret.skip1 ret.skip2 0 fl.saveGprs st4).rbp = st.rbp := by
      rw [(restoreGprList_meta fl ret.skip1 ret.skip2 fl.saveGprs 0 st4).2.1, hSt4Rbp]
    exact restoreXmmList_restores fl fl.saveXmms fl.saveGprs.length st _
      hXmmNodup hMidRbp hXmmSlots x hx
  · -- frame-header / spill / caller stack slots untouched
    intro a ha
    dsimp only [execColdWrappedCall, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).2.2.2.2,
        (restoreGprList_meta fl ret.skip1 ret.skip2 fl.saveGprs 0 _).2.2.2.2]
    have hAboveRsp : st.rsp ≤ a := by
      simp only [ColdFrameLayout.Fits, frameHeaderFloor] at hFits ha
      omega
    rw [hStkPres a hAboveRsp]
    dsimp only [st1, emitColdSave]
    rw [saveXmmList_stack_outside fl fl.saveXmms fl.saveGprs.length _ a]
    · rw [saveGprList_stack_outside fl fl.saveGprs 0 st a]
      intro k _ hk2
      have hSlotLt := (cold_save_slots_disjoint_from_frame_header fl st.rsp st.rbp hFits k (by omega)).2
      omega
    · intro k hk1 hk2
      rw [hSvG.2.1]
      have hSlotLt := (cold_save_slots_disjoint_from_frame_header fl st.rsp st.rbp hFits k (by omega)).2
      omega

/-- **Theorem 2e (`cold_shrink_wrap_call_word_preserves_returns`)**:
    For `IR_CALL_WORD` returning `(rax, rdx)` into distinct destination registers
    `(dstLo, dstHi)` (modeled by `ColdRetStore.word dstLo dstHi`), skipping `dstLo`
    and `dstHi` during `emitColdRestore` preserves BOTH return values exactly in
    `dstLo` and `dstHi`, even when `dstLo` and `dstHi` appear in `fl.saveGprs`! -/
theorem cold_shrink_wrap_call_word_preserves_returns
    (fl : ColdFrameLayout) (marshal callee : X64State → X64State)
    (dstLo dstHi : RegId) (hNe : dstLo ≠ dstHi) (st : X64State) :
    let stCall := callee (marshal (emitColdSave fl st))
    let stOut := execColdWrappedCall fl marshal callee (.word dstLo dstHi) st
    stOut.gpr dstLo = stCall.gpr regRax ∧
    stOut.gpr dstHi = stCall.gpr regRdx := by
  intro stCall stOut
  dsimp only [stOut, execColdWrappedCall, emitColdRestore]
  rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).2.2.1]
  dsimp only [ColdRetStore.skip1, ColdRetStore.skip2]
  constructor
  · rw [restoreGprList_skipped fl (some dstLo) (some dstHi) fl.saveGprs 0 _ dstLo (Or.inl rfl)]
    dsimp only [applyColdRetStore]
    rw [updateReg_ne _ dstHi dstLo _ hNe, updateReg_eq]
  · rw [restoreGprList_skipped fl (some dstLo) (some dstHi) fl.saveGprs 0 _ dstHi (Or.inr rfl)]
    dsimp only [applyColdRetStore]
    rw [updateReg_eq]

/-! --- Part 2 Negative Controls --- -/

/-- **Negative Control 2a (`neg_missing_skip_clobbers_return_reg`)**:
    If `emitColdRestore` forgets to skip the destination register `rax = 0`
    (`skip1 = none`), restoring `saveGprs = [0, 1]` overwrites the callee's
    return value `777` with the stale pre-call value `11`! -/
theorem neg_missing_skip_clobbers_return_reg :
    let fl : ColdFrameLayout := { calleeCount := 1, spillSlots := 0, saveGprs := [0, 1], saveXmms := [] }
    let st0 : X64State :=
      { rsp := 4000, rbp := 4064
      , gpr := updateReg (updateReg (fun _ => 0) 0 11) 1 22
      , xmm := fun _ => 0, zf := false, stack := fun _ => 0 }
    let callee : X64State → X64State := fun s =>
      { s with gpr := updateReg (updateReg s.gpr 0 777) 1 999 }
    let stSaved := emitColdSave fl st0
    let stAfterCall := applyColdRetStore (.one 0) (callee stSaved)
    let stBuggy := emitColdRestore fl none none stAfterCall
    stAfterCall.gpr 0 = 777 ∧
    stBuggy.gpr 0 = 11 ∧
    stBuggy.gpr 0 ≠ 777 := by
  decide

/-- **Negative Control 2b (`neg_cold_save_below_rsp_corrupted_by_callee`)**:
    When `fl.Fits` is violated (`rsp = 4056`, `rbp = 4064`, `calleeCount = 1`,
    so cold-save slot 0 lands at `rbp - 16 = 4048 < rsp`), a conforming SysV
    callee writing its own return/frame slot at `rsp - 8 = 4048` overwrites
    the saved register value `55` with `12345`, corrupting the restored `rcx`! -/
theorem neg_cold_save_below_rsp_corrupted_by_callee :
    let fl : ColdFrameLayout := { calleeCount := 1, spillSlots := 0, saveGprs := [1], saveXmms := [] }
    let st0 : X64State :=
      { rsp := 4056, rbp := 4064
      , gpr := updateReg (fun _ => 0) 1 55
      , xmm := fun _ => 0, zf := false, stack := fun _ => 0 }
    let callee : X64State → X64State := fun s =>
      { s with gpr := updateReg s.gpr 1 0, stack := writeStack s.stack (s.rsp - 8) 12345 }
    let stBad := execColdWrappedCall fl id callee .void st0
    ¬ fl.Fits st0.rsp st0.rbp ∧
    st0.gpr 1 = 55 ∧
    stBad.gpr 1 = 12345 ∧
    stBad.gpr 1 ≠ st0.gpr 1 := by
  dsimp only [ColdFrameLayout.Fits]
  decide

/-- **Negative Control 2c (`neg_odd_push_wrap_breaks_sysv_align16`)**:
    Shrink-wrapping 1 live caller-saved register (`rcx`) with `push rcx` instead
    of a fixed-frame `rbp`-relative store shifts a 16-byte-aligned stack
    (`rsp = 4096`) to `4088` (`4088 % 16 = 8 ≠ 0`), violating SysV AMD64
    16-byte alignment at the cold `call` instruction! -/
theorem neg_odd_push_wrap_breaks_sysv_align16 :
    let rspBefore : Int := 4096
    let rspAfterOddPush : Int := rspBefore - 8
    rspBefore % 16 = 0 ∧
    rspAfterOddPush = 4088 ∧
    rspAfterOddPush % 16 = 8 ∧
    rspAfterOddPush % 16 ≠ 0 := by
  decide

/-! ============================================================================
    Part 3: Out-of-Line Cold-Block Outlining & Fixup Namespace Disjointness
            (models `ColdStub`, `emit_one_cold_stub`, `append_cold_and_resolve`
             in `zed/backend/x64_full/x64_cold_stubs.zed`)
    ============================================================================ -/

/-- Guarded fast/slow operation (e.g., inline `rc_drop` fast path vs. cold
    `s1_rc_drop` stub, or inline checked-int fast path vs. cold BigInt stub). -/
structure GuardedColdOp where
  guardSlow : X64State → Bool
  fastPath  : X64State → X64State
  fl        : ColdFrameLayout
  marshal   : X64State → X64State
  callee    : X64State → X64State
  retStore  : ColdRetStore

/-- Reference inline lowering: checks `guardSlow st`; runs `fastPath` if false,
    otherwise runs shrink-wrapped cold call inline and continues to `resumeBlk`. -/
def execInlineGuarded (op : GuardedColdOp) (resumeBlk : BlockId) (st : X64State) :
    BlockId × X64State :=
  if op.guardSlow st then
    (resumeBlk, execColdWrappedCall op.fl op.marshal op.callee op.retStore st)
  else
    (resumeBlk, op.fastPath st)

/-- Outlined cold-stub lowering:
    - Hot site checks `guardSlow st`: if false, runs `fastPath` and falls through
      to `resumeBlk` (0 cold steps); if true, branches to out-of-line `stubLbl`.
    - Cold stub executes `execColdWrappedCall` and jumps back to `resumeBlk`. -/
inductive OutlineStep where
  | hotDone (nextBlk : BlockId) (st : X64State)
  | jumpToStub (stubIdx : Nat) (st : X64State)

def execOutlinedHot (op : GuardedColdOp) (resumeBlk : BlockId) (stubIdx : Nat) (st : X64State) :
    OutlineStep :=
  if op.guardSlow st then .jumpToStub stubIdx st
  else .hotDone resumeBlk (op.fastPath st)

def execOutlinedStub (op : GuardedColdOp) (resumeBlk : BlockId) (st : X64State) :
    BlockId × X64State :=
  (resumeBlk, execColdWrappedCall op.fl op.marshal op.callee op.retStore st)

def execOutlinedFull (op : GuardedColdOp) (resumeBlk : BlockId) (stubIdx : Nat) (st : X64State) :
    BlockId × X64State :=
  match execOutlinedHot op resumeBlk stubIdx st with
  | .hotDone next st' => (next, st')
  | .jumpToStub _ st' => execOutlinedStub op resumeBlk st'

/-- **Theorem 3a (`cold_outline_fast_path_exact_equiv`)**:
    When `op.guardSlow st = false` (the hot fast path), the outlined code never
    enters the cold stub (`hotDone`) and produces the exact same `(resumeBlk, X64State)`
    as inline lowering. -/
theorem cold_outline_fast_path_exact_equiv
    (op : GuardedColdOp) (resumeBlk : BlockId) (stubIdx : Nat) (st : X64State)
    (hFast : op.guardSlow st = false) :
    execOutlinedHot op resumeBlk stubIdx st = .hotDone resumeBlk (op.fastPath st) ∧
    execOutlinedFull op resumeBlk stubIdx st = execInlineGuarded op resumeBlk st := by
  simp [execOutlinedHot, execOutlinedFull, execInlineGuarded, hFast]

/-- **Theorem 3b (`cold_outline_slow_path_exact_equiv`)**:
    When `op.guardSlow st = true` (the cold slow path), jumping to the outlined
    cold stub, running the shrink-wrapped cold call, and jumping back to
    `resumeBlk` produces the **exact same `(resumeBlk, X64State)`** as inline
    lowering! -/
theorem cold_outline_slow_path_exact_equiv
    (op : GuardedColdOp) (resumeBlk : BlockId) (stubIdx : Nat) (st : X64State)
    (hSlow : op.guardSlow st = true) :
    execOutlinedHot op resumeBlk stubIdx st = .jumpToStub stubIdx st ∧
    execOutlinedFull op resumeBlk stubIdx st = execInlineGuarded op resumeBlk st := by
  simp [execOutlinedHot, execOutlinedFull, execOutlinedStub, execInlineGuarded, hSlow]

/-- Models `FAST_K[#stub_checked_cmp_br]` in `emit_one_cold_stub` (`x64_cold_stubs.zed`):
    1. `emitColdSave`
    2. `marshal` + `callee` (BigInt comparison returning `0` or non-zero in `rax`)
    3. `test rax, rax` (sets `zf := (rax == 0)`)
    4. `emitColdRestore` (`mov`/`movsd` loads preserve `zf`!)
    5. `jne trueBlk; jmp falseBlk` (branches on `!zf`). -/
def execCheckedCmpBrStub
    (fl : ColdFrameLayout) (marshal callee : X64State → X64State)
    (trueBlk falseBlk : BlockId) (st : X64State) : BlockId × X64State :=
  let st1 := emitColdSave fl st
  let st2 := callee (marshal st1)
  let st3 := { st2 with zf := st2.gpr regRax == 0 }
  let st4 := emitColdRestore fl none none st3
  let target := if !st4.zf then trueBlk else falseBlk
  (target, st4)

/-- **Theorem 3c (`cold_outline_checked_cmp_br_preserves_flags_and_target`)**:
    Because `emitColdRestore` uses flag-preserving `mov`/`movsd` loads,
    executing `test rax, rax` BEFORE `emitColdRestore` in `stub_checked_cmp_br`
    preserves `zf` across the entire register restoration and branches to
    `trueBlk` iff `callee_rax ≠ 0` (and `falseBlk` iff `callee_rax = 0`), while
    restoring `rsp`, `rbp`, and all saved live GPRs and XMMs! -/
theorem cold_outline_checked_cmp_br_preserves_flags_and_target
    (fl : ColdFrameLayout) (marshal callee : X64State → X64State)
    (trueBlk falseBlk : BlockId)
    (hGprNodup : fl.saveGprs.Nodup) (hXmmNodup : fl.saveXmms.Nodup)
    (hMarshal : MarshalContract marshal) (hCallee : SysVCalleeContract callee)
    (st : X64State) (hFits : fl.Fits st.rsp st.rbp)
    (hCalleeDisj : ∀ r, r ∈ sysvCalleeSavedGprs → r ∉ fl.saveGprs) :
    let stCall := callee (marshal (emitColdSave fl st))
    let res := execCheckedCmpBrStub fl marshal callee trueBlk falseBlk st
    res.1 = (if stCall.gpr regRax != 0 then trueBlk else falseBlk) ∧
    res.2.rsp = st.rsp ∧
    res.2.rbp = st.rbp ∧
    (∀ r, r ∈ sysvCalleeSavedGprs → res.2.gpr r = st.gpr r) ∧
    (∀ r, r ∈ fl.saveGprs → res.2.gpr r = st.gpr r) ∧
    (∀ x, x ∈ fl.saveXmms → res.2.xmm x = st.xmm x) ∧
    (∀ a, frameHeaderFloor fl st.rbp ≤ a → res.2.stack a = st.stack a) := by
  intro stCall res
  let calleeWithTest : X64State → X64State := fun s =>
    let s' := callee s
    { s' with zf := s'.gpr regRax == 0 }
  have hCalleeTest : SysVCalleeContract calleeWithTest :=
    { preservesRsp := fun s => hCallee.preservesRsp s
    , preservesRbp := fun s => hCallee.preservesRbp s
    , preservesCalleeGprs := fun s r hr => hCallee.preservesCalleeGprs s r hr
    , preservesCallerStk := fun s a ha => hCallee.preservesCallerStk s a ha }
  have hDisj : ∀ r, r ∈ sysvCalleeSavedGprs →
      some r ≠ ColdRetStore.void.skip1 ∧ some r ≠ ColdRetStore.void.skip2 ∧ r ∉ fl.saveGprs :=
    fun r hr => ⟨by simp [ColdRetStore.skip1], by simp [ColdRetStore.skip2], hCalleeDisj r hr⟩
  have hAbi := cold_shrink_wrap_preserves_sysv_abi fl marshal calleeWithTest .void
    hGprNodup hXmmNodup hMarshal hCalleeTest st hFits hDisj
  have hStEq : res.2 = execColdWrappedCall fl marshal calleeWithTest .void st := rfl
  have hZfPres : res.2.zf = (stCall.gpr regRax == 0) := by
    dsimp only [res, execCheckedCmpBrStub, emitColdRestore]
    rw [(restoreXmmList_meta fl fl.saveXmms fl.saveGprs.length _).2.2.2.1,
        (restoreGprList_meta fl none none fl.saveGprs 0 _).2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [res, execCheckedCmpBrStub]
    change (if !res.2.zf then trueBlk else falseBlk) =
      (if stCall.gpr regRax != 0 then trueBlk else falseBlk)
    rw [hZfPres]
    simp [bne]
  · rw [hStEq]; exact hAbi.1
  · rw [hStEq]; exact hAbi.2.1
  · rw [hStEq]; exact hAbi.2.2.1
  · intro r hr
    rw [hStEq]
    exact hAbi.2.2.2.1 r hr (by simp [ColdRetStore.skip1]) (by simp [ColdRetStore.skip2])
  · rw [hStEq]; exact hAbi.2.2.2.2.1
  · rw [hStEq]; exact hAbi.2.2.2.2.2

/-! --- Target Fixup Namespace Encoding (`append_cold_and_resolve`) --- -/

/-- Decoded Pass-1 branch fixup target kind in `append_cold_and_resolve`. -/
inductive FixupTarget where
  | block (blkIdx : Nat)
  | localLbl (lblIdx : Nat)
  | coldStub (stubIdx : Nat)
  deriving DecidableEq, Repr

/-- Encodes a Pass-1 fixup target using `stubTgtBase` (matching `FAST_K[#stub_tgt_base]`):
    - block `b`       ↦ `Int.ofNat b` (`≥ 0`)
    - local label `l` ↦ `-(Int.ofNat l + 1)` (`-stubTgtBase < t < 0`)
    - cold stub `s`   ↦ `-(Int.ofNat stubTgtBase + Int.ofNat s)` (`≤ -stubTgtBase`) -/
def encodeFixupTarget (stubTgtBase : Nat) : FixupTarget → Int
  | .block b => (b : Int)
  | .localLbl l => -((l : Int) + 1)
  | .coldStub s => -((stubTgtBase : Int) + (s : Int))

/-- Decodes an encoded fixup target mirroring lines 484–486 of `x64_cold_stubs.zed`. -/
def decodeFixupTarget (stubTgtBase : Nat) (t : Int) : FixupTarget :=
  if t ≥ 0 then .block t.toNat
  else if t ≤ -(stubTgtBase : Int) then .coldStub (-(t + (stubTgtBase : Int))).toNat
  else .localLbl (-(t + 1)).toNat

/-- **Theorem 3d (`fixup_target_encoding_disjoint`)**:
    Whenever every local resume label satisfies `l + 1 < stubTgtBase` (with
    `stubTgtBase ≥ 2`), `decodeFixupTarget stubTgtBase (encodeFixupTarget stubTgtBase tgt) = tgt`
    for all three namespaces (blocks, local labels, and cold stubs) — proving
    zero target-table collisions in `append_cold_and_resolve`! -/
theorem fixup_target_encoding_disjoint
    (stubTgtBase : Nat) (tgt : FixupTarget)
    (hBound : match tgt with
      | .localLbl l => l + 1 < stubTgtBase
      | _ => 1 ≤ stubTgtBase) :
    decodeFixupTarget stubTgtBase (encodeFixupTarget stubTgtBase tgt) = tgt := by
  cases tgt with
  | block b =>
    simp only [encodeFixupTarget, decodeFixupTarget]
    have hGe : (b : Int) ≥ 0 := Int.natCast_nonneg b
    simp [hGe]
  | localLbl l =>
    simp only [encodeFixupTarget, decodeFixupTarget]
    have hNeg : ¬(-((l : Int) + 1) ≥ 0) := by omega
    have hNotStub : ¬(-((l : Int) + 1) ≤ -(stubTgtBase : Int)) := by omega
    simp only [hNeg, ↓reduceIte, hNotStub]
    have hEq : (-(-((l : Int) + 1) + 1)).toNat = l := by omega
    rw [hEq]
  | coldStub s =>
    simp only [encodeFixupTarget, decodeFixupTarget]
    have hNeg : ¬(-((stubTgtBase : Int) + (s : Int)) ≥ 0) := by omega
    have hIsStub : -((stubTgtBase : Int) + (s : Int)) ≤ -(stubTgtBase : Int) := by omega
    simp only [hNeg, ↓reduceIte, hIsStub]
    have hEq : (-(-((stubTgtBase : Int) + (s : Int)) + (stubTgtBase : Int))).toNat = s := by omega
    rw [hEq]

/-! --- Part 3 Negative Controls --- -/

/-- **Negative Control 3a (`neg_flag_clobber_during_stub_restore_misbranches`)**:
    If a buggy stub restore clears/clobbers `zf` (setting `zf := true`) after
    `test rax, rax` (when `rax = 1`, so `zf = false`), the trailing `jne trueBlk`
    misbranches to `falseBlk = 20` instead of `trueBlk = 10`! -/
theorem neg_flag_clobber_during_stub_restore_misbranches :
    let fl : ColdFrameLayout := { calleeCount := 1, spillSlots := 0, saveGprs := [1], saveXmms := [] }
    let st0 := mkTestState 0
    let callee : X64State → X64State := fun s => { s with gpr := updateReg s.gpr regRax 1 }
    let goodRes := execCheckedCmpBrStub fl id callee 10 20 st0
    let st3 := { callee (emitColdSave fl st0) with zf := (callee (emitColdSave fl st0)).gpr regRax == 0 }
    let stBuggyRestore := { emitColdRestore fl none none st3 with zf := true }
    let badTarget := if !stBuggyRestore.zf then 10 else 20
    goodRes.1 = 10 ∧
    badTarget = 20 ∧
    badTarget ≠ goodRes.1 := by
  decide

/-- **Negative Control 3b (`neg_fixup_namespace_collision_corrupts_target`)**:
    When `localLbl = 999` with `stubTgtBase = 1000` (violating `l + 1 < stubTgtBase`),
    `encodeFixupTarget 1000 (.localLbl 999) = -1000`, which `decodeFixupTarget`
    misdecodes as `.coldStub 0 ≠ .localLbl 999`! -/
theorem neg_fixup_namespace_collision_corrupts_target :
    encodeFixupTarget 1000 (.localLbl 999) = -1000 ∧
    decodeFixupTarget 1000 (encodeFixupTarget 1000 (.localLbl 999)) = .coldStub 0 ∧
    decodeFixupTarget 1000 (encodeFixupTarget 1000 (.localLbl 999)) ≠ .localLbl 999 := by
  decide

/-! ============================================================================
    Part 4: End-to-End Composed SysV AMD64 PGO Cold-Layout Pipeline Soundness
    ============================================================================ -/

/-- `push rbp; mov rbp, rsp; push calleeRegs; sub rsp, frame` on `X64State`. -/
def execPushRbp (st : X64State) : X64State :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStack st.stack rsp' st.rbp }

def execMovRbpRsp (st : X64State) : X64State :=
  { st with rbp := st.rsp }

def execPushGpr (st : X64State) (r : RegId) : X64State :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStack st.stack rsp' (st.gpr r) }

def execPopGpr (st : X64State) (r : RegId) : X64State :=
  { st with gpr := updateReg st.gpr r (st.stack st.rsp), rsp := st.rsp + 8 }

def execPopRbp (st : X64State) : X64State :=
  { st with rbp := st.stack st.rsp, rsp := st.rsp + 8 }

def execPrologue (st : X64State) (calleeRegs : List RegId) (frame : Nat) : X64State :=
  let st1 := calleeRegs.foldl execPushGpr (execMovRbpRsp (execPushRbp st))
  { st1 with rsp := st1.rsp - (frame : Int) }

def execEpilogue (st : X64State) (calleeRegs : List RegId) (frame : Nat) : X64State :=
  let st1 := { st with rsp := st.rsp + (frame : Int) }
  execPopRbp (calleeRegs.reverse.foldl execPopGpr st1)

private theorem foldl_pushGpr_rsp (rs : List RegId) :
    ∀ st : X64State, (rs.foldl execPushGpr st).rsp = st.rsp - 8 * (rs.length : Int) := by
  induction rs with
  | nil => intro st; simp
  | cons r rs ih =>
    intro st
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (execPushGpr st r)]
    simp only [execPushGpr]
    omega

private theorem foldl_pushGpr_rbp (rs : List RegId) :
    ∀ st : X64State, (rs.foldl execPushGpr st).rbp = st.rbp := by
  induction rs with
  | nil => intro st; rfl
  | cons r rs ih =>
    intro st
    simp only [List.foldl_cons]
    exact ih (execPushGpr st r)

private theorem foldl_pushGpr_stack_above (rs : List RegId) :
    ∀ (st : X64State) (a : Int), st.rsp ≤ a →
      (rs.foldl execPushGpr st).stack a = st.stack a := by
  induction rs with
  | nil => intro _ _ _; rfl
  | cons r rs ih =>
    intro st a hGe
    simp only [List.foldl_cons]
    rw [ih (execPushGpr st r) a (by simp [execPushGpr]; omega)]
    exact writeStack_ne st.stack (st.rsp - 8) a (st.gpr r) (by omega)

private theorem foldl_popGpr_stack (rs : List RegId) :
    ∀ st : X64State, (rs.foldl execPopGpr st).stack = st.stack := by
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro st
    simp only [List.foldl_cons]
    exact ih (execPopGpr st r)

private theorem push_body_pop_gpr_restores (rs : List RegId) :
    ∀ (st0 stAfter : X64State),
      rs.Nodup →
      stAfter.rsp = (rs.foldl execPushGpr st0).rsp →
      (∀ a, (rs.foldl execPushGpr st0).rsp ≤ a → a < st0.rsp →
        stAfter.stack a = (rs.foldl execPushGpr st0).stack a) →
      (rs.reverse.foldl execPopGpr stAfter).rsp = st0.rsp ∧
      (∀ r, r ∈ rs → (rs.reverse.foldl execPopGpr stAfter).gpr r = st0.gpr r) := by
  induction rs with
  | nil =>
    intro st0 stAfter _ hRsp _
    simp only [List.reverse_nil, List.foldl_nil] at hRsp ⊢
    exact ⟨hRsp, fun _ h => nomatch h⟩
  | cons r rs ih =>
    intro st0 stAfter hNodup hRsp hStk
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotInRs, hNodupRs⟩
    let st1 := execPushGpr st0 r
    have hRsp1 : stAfter.rsp = (rs.foldl execPushGpr st1).rsp := by
      simpa [List.foldl_cons, st1] using hRsp
    have hStk1 : ∀ a, (rs.foldl execPushGpr st1).rsp ≤ a → a < st1.rsp →
        stAfter.stack a = (rs.foldl execPushGpr st1).stack a := by
      intro a hLo hHi
      have hHi0 : a < st0.rsp := by simp [st1, execPushGpr] at hHi; omega
      simpa [List.foldl_cons, st1] using hStk a (by simpa [List.foldl_cons, st1] using hLo) hHi0
    have hIh := ih st1 stAfter hNodupRs hRsp1 hStk1
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hSlot : (rs.reverse.foldl execPopGpr stAfter).stack st1.rsp = st0.gpr r := by
      rw [foldl_popGpr_stack]
      have hLo : ((r :: rs).foldl execPushGpr st0).rsp ≤ st1.rsp := by
        rw [foldl_pushGpr_rsp]; simp [st1, execPushGpr]; omega
      have hHi : st1.rsp < st0.rsp := by simp [st1, execPushGpr]; omega
      rw [hStk st1.rsp hLo hHi]
      simp only [List.foldl_cons]
      rw [foldl_pushGpr_stack_above rs st1 st1.rsp (Int.le_refl _)]
      exact writeStack_eq st0.stack (st0.rsp - 8) (st0.gpr r)
    constructor
    · simp only [execPopGpr]
      rw [hIh.1]
      simp [st1, execPushGpr]
    · intro q hq
      cases List.mem_cons.mp hq with
      | inl hEq =>
        subst hEq
        simp only [execPopGpr]
        rw [updateReg_eq, hIh.1]
        exact hSlot
      | inr hInRs =>
        have hNe : q ≠ r := fun h => hNotInRs (h ▸ hInRs)
        simp only [execPopGpr]
        rw [updateReg_ne _ r q _ hNe]
        exact hIh.2 q hInRs

/-- **Theorem 4a (`sysv_framed_entry_to_cold_call_align16`)**:
    From a SysV AMD64 `call`-entry stack (`st0.rsp % 16 = 8`), executing
    `execPrologue st0 calleeRegs frame` with `(calleeRegs.length * 8 + frame) % 16 = 0`
    and `8 * (spillSlots + saveGprs.length + saveXmms.length) ≤ frame` establishes:
    1. `stPro.rsp % 16 = 0` (16-byte alignment for every cold `call`), and
    2. `fl.Fits stPro.rsp stPro.rbp` (every fixed-frame cold-save slot fits cleanly
       inside the allocated frame, disjoint from callee-saved and spill slots)! -/
theorem sysv_framed_entry_to_cold_call_align16
    (st0 : X64State) (calleeRegs : List RegId) (frame : Nat)
    (fl : ColdFrameLayout)
    (hEntryAlign : st0.rsp % 16 = 8)
    (hFrameAlign : (calleeRegs.length * 8 + frame) % 16 = 0)
    (hCalleeCnt : fl.calleeCount = calleeRegs.length)
    (hFrameCovers : 8 * (fl.spillSlots + fl.saveGprs.length + fl.saveXmms.length) ≤ frame) :
    let stPro := execPrologue st0 calleeRegs frame
    stPro.rsp % 16 = 0 ∧
    fl.Fits stPro.rsp stPro.rbp := by
  intro stPro
  have hProRsp : stPro.rsp = st0.rsp - 8 - 8 * (calleeRegs.length : Int) - (frame : Int) := by
    dsimp only [stPro, execPrologue]
    rw [foldl_pushGpr_rsp]
    simp [execMovRbpRsp, execPushRbp]
  have hProRbp : stPro.rbp = st0.rsp - 8 := by
    dsimp only [stPro, execPrologue]
    rw [foldl_pushGpr_rbp]
    simp [execMovRbpRsp, execPushRbp]
  constructor
  · rw [hProRsp]; omega
  · simp only [ColdFrameLayout.Fits, hProRsp, hProRbp, hCalleeCnt]
    omega

/-- **Theorem 4b (`pgo_cold_layout_pipeline_sysv_abi_sound`)**:
    End-to-end composed soundness theorem!
    Given a SysV AMD64 function whose fixed-frame prologue establishes
    16-byte alignment and `fl.Fits`, whose body is a well-formed CFG whose
    blocks preserve the frame invariants (`rsp`, `rbp`, and saved-register/rbp
    stack header `[rbp - 8 * calleeRegs.length, st0.rsp)` — as guaranteed for
    every shrink-wrapped cold call by Theorem 2d!), and whose blocks are
    reordered via `.zprof` PGO (`selectPgoLayout`):
    1. Executing the PGO-reordered linear body produces the **exact same
       post-body `X64State`** as executing the original CFG.
    2. Executing `execEpilogue` after the PGO-reordered body restores the
       exact caller SysV AMD64 ABI state: `rsp = st0.rsp`, `rbp = st0.rbp`,
       and `∀ r ∈ calleeRegs, gpr r = st0.gpr r`! -/
theorem pgo_cold_layout_pipeline_sysv_abi_sound
    (st0 : X64State) (calleeRegs : List RegId) (frame : Nat)
    (hNodup : calleeRegs.Nodup)
    (cfg : CfgFunc) (hWf : cfg.Wf)
    (m : ZprofMeta) (hBlocks : m.numBlocks = cfg.numBlocks)
    (candidate : LayoutPerm) (permOk : Bool)
    (hTcb : permOk = true → ValidLayout cfg.numBlocks candidate)
    (k : Nat) (stBody : X64State)
    (hExec : execCfg k cfg 0 (execPrologue st0 calleeRegs frame) = .returned stBody)
    (hBodyRsp : stBody.rsp = (execPrologue st0 calleeRegs frame).rsp)
    (hHeaderIntact : ∀ a,
      (execPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a →
      a < st0.rsp →
      stBody.stack a = (execPrologue st0 calleeRegs frame).stack a) :
    let stPro := execPrologue st0 calleeRegs frame
    let pgoLf := lowerLayout cfg (selectPgoLayout m candidate permOk)
    let stFinal := execEpilogue stBody calleeRegs frame
    execLinear k pgoLf 0 stPro = .returned stBody ∧
    stFinal.rsp = st0.rsp ∧
    stFinal.rbp = st0.rbp ∧
    (∀ r, r ∈ calleeRegs → stFinal.gpr r = st0.gpr r) := by
  intro stPro pgoLf stFinal
  have hBisim : execLinear k pgoLf 0 stPro = .returned stBody := by
    rw [pgo_zprof_fallback_preserves_semantics cfg hWf m hBlocks candidate permOk hTcb k stPro]
    exact hExec
  let stRbp := execMovRbpRsp (execPushRbp st0)
  let stAfterAdd := { stBody with rsp := stBody.rsp + (frame : Int) }
  have hAddRsp : stAfterAdd.rsp = (calleeRegs.foldl execPushGpr stRbp).rsp := by
    dsimp only [stAfterAdd, stPro, execPrologue, stRbp] at hBodyRsp ⊢
    omega
  have hAddStk : ∀ a, (calleeRegs.foldl execPushGpr stRbp).rsp ≤ a → a < stRbp.rsp →
      stAfterAdd.stack a = (calleeRegs.foldl execPushGpr stRbp).stack a := by
    intro a hLo hHi
    have hLo' : (execPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a := by
      dsimp only [execPrologue, stRbp] at hLo ⊢; omega
    have hHi' : a < st0.rsp := by
      dsimp only [stRbp, execMovRbpRsp, execPushRbp] at hHi; omega
    exact hHeaderIntact a hLo' hHi'
  have hPop := push_body_pop_gpr_restores calleeRegs stRbp stAfterAdd hNodup hAddRsp hAddStk
  have hRbpSlot : (calleeRegs.reverse.foldl execPopGpr stAfterAdd).stack stRbp.rsp = st0.rbp := by
    rw [foldl_popGpr_stack]
    have hLo : (execPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ stRbp.rsp := by
      dsimp only [execPrologue, stRbp]
      rw [foldl_pushGpr_rsp]
      omega
    have hHi : stRbp.rsp < st0.rsp := by
      simp only [stRbp, execMovRbpRsp, execPushRbp]; omega
    rw [hHeaderIntact stRbp.rsp hLo hHi]
    dsimp only [execPrologue]
    rw [foldl_pushGpr_stack_above calleeRegs stRbp stRbp.rsp (Int.le_refl _)]
    exact writeStack_eq st0.stack (st0.rsp - 8) st0.rbp
  refine ⟨hBisim, ?_, ?_, ?_⟩
  · dsimp only [stFinal, execEpilogue, execPopRbp]
    change (calleeRegs.reverse.foldl execPopGpr stAfterAdd).rsp + 8 = st0.rsp
    rw [hPop.1]
    simp [stRbp, execMovRbpRsp, execPushRbp]
  · dsimp only [stFinal, execEpilogue, execPopRbp]
    change (calleeRegs.reverse.foldl execPopGpr stAfterAdd).stack
      (calleeRegs.reverse.foldl execPopGpr stAfterAdd).rsp = st0.rbp
    rw [hPop.1]
    exact hRbpSlot
  · intro r hr
    dsimp only [stFinal, execEpilogue, execPopRbp]
    exact hPop.2 r hr

/-! ============================================================================
    Zero-Trust Axiom Verification (`#print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.PgoColdLayoutSound.pgo_layout_step_bisim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.pgo_layout_step_bisim

/--
info: 'ZedVerify.PgoColdLayoutSound.pgo_layout_multistep_bisim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.pgo_layout_multistep_bisim

/--
info: 'ZedVerify.PgoColdLayoutSound.pgo_zprof_fallback_preserves_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.pgo_zprof_fallback_preserves_semantics

/--
info: 'ZedVerify.PgoColdLayoutSound.cold_shrink_wrap_preserves_rsp_align16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.cold_shrink_wrap_preserves_rsp_align16

/--
info: 'ZedVerify.PgoColdLayoutSound.cold_shrink_wrap_preserves_sysv_abi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.cold_shrink_wrap_preserves_sysv_abi

/--
info: 'ZedVerify.PgoColdLayoutSound.cold_shrink_wrap_call_word_preserves_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.cold_shrink_wrap_call_word_preserves_returns

/--
info: 'ZedVerify.PgoColdLayoutSound.cold_outline_fast_path_exact_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.cold_outline_fast_path_exact_equiv

/--
info: 'ZedVerify.PgoColdLayoutSound.cold_outline_slow_path_exact_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.cold_outline_slow_path_exact_equiv

/--
info: 'ZedVerify.PgoColdLayoutSound.cold_outline_checked_cmp_br_preserves_flags_and_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.cold_outline_checked_cmp_br_preserves_flags_and_target

/--
info: 'ZedVerify.PgoColdLayoutSound.fixup_target_encoding_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.fixup_target_encoding_disjoint

/--
info: 'ZedVerify.PgoColdLayoutSound.sysv_framed_entry_to_cold_call_align16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.sysv_framed_entry_to_cold_call_align16

/--
info: 'ZedVerify.PgoColdLayoutSound.pgo_cold_layout_pipeline_sysv_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoColdLayoutSound.pgo_cold_layout_pipeline_sysv_abi_sound

end ZedVerify.PgoColdLayoutSound
