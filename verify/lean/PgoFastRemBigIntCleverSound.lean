/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  PGO Reducible-RPO Hot/Cold Block Layout, Lemire/Barrett Fast Integer Remainder,
  BigInt Guard Stripping on Bounded Ranges, & Clever x86-64 Branch/Rotate Lowering
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PgoFastRemBigIntCleverSound.lean

  Mirrors:
    - zed/backend/x64_full/pgo_layout.zed
    - zed/backend/x64_full/pgo_hot_cold_driver.zed
    - zed/backend/x64_full/fast_rem_bounds.zed
    - zed/backend/x64_full/clever_opt.zed
    - zed/backend/x64_full/lower_clever.zed
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed
    - zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Shared x86-64 Machine State, Reducible-RPO CFG Model, & `.zprof` Validation
    Part 2 — PGO Reducible-RPO Hot/Cold Block Layout & Branch/Fallthrough Bisimulation
    Part 3 — Lemire Direct FastMod, Barrett Reduction, Power-of-2 Fast Rem, & Bounds Folding
    Part 4 — BigInt Guard Stripping on Bounded Ranges (`safe_i62`, Intervals, & Loop IVs)
    Part 5 — Clever x86-64 Branch/Rotate Lowering (`CMOV`, `ROL`/`RORX`, BMI1, Flag-Live)
    Part 6 — `@cryptosafe` Constant-Time Non-Interference, Composed Pipeline, & Negative Controls
    Part 7 — Kernel-Checked Executable Witnesses (`decide` / `rfl`) & Zero-Trust Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PgoFastRemBigIntCleverSound.lean
-/

namespace ZedVerify.PgoFastRemBigIntCleverSound

/-! ============================================================================
    Part 1: Shared x86-64 Machine State, Reducible-RPO CFG Model, & `.zprof` Validation
    ============================================================================ -/

/-- General-purpose register identifier (`0..15`, SysV AMD64 encoding:
    0=rax, 1=rcx, 2=rdx, 3=rbx, 4=rsp, 5=rbp, 6=rsi, 7=rdi, 8..15=r8..r15). -/
abbrev RegId := Nat

/-- Basic-block identifier (`0..numBlocks-1`, with block `0` as function entry). -/
abbrev BlockId := Nat

/-- Physical position index in a linearized basic-block layout. -/
abbrev PhysPos := Nat

/-- Pointwise register-file update on 64-bit architectural registers. -/
def updateReg64 (regs : RegId → BitVec 64) (r : RegId) (v : BitVec 64) : RegId → BitVec 64 :=
  fun k => if k = r then v else regs k

theorem updateReg64_same (regs : RegId → BitVec 64) (r : RegId) (v : BitVec 64) :
    updateReg64 regs r v r = v := by
  simp [updateReg64]

theorem updateReg64_other (regs : RegId → BitVec 64) (r k : RegId) (v : BitVec 64) (h : k ≠ r) :
    updateReg64 regs r v k = regs k := by
  simp [updateReg64, h]

theorem updateReg64_overwrite (regs : RegId → BitVec 64) (r : RegId) (v1 v2 : BitVec 64) :
    updateReg64 (updateReg64 regs r v1) r v2 = updateReg64 regs r v2 := by
  funext k
  unfold updateReg64
  split <;> rfl

/-- Architectural x86-64 RFLAGS subset used by branches, `CMOV`, and rotates. -/
structure RFlags where
  zf : Bool
  cf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Standard x86-64 condition codes (`CC` in `zed/backend/x64_full/inst.zed`). -/
inductive CondCode where
  | eq   -- E / Z  (zf = true)
  | ne   -- NE / NZ (zf = false)
  | lt   -- L      (sf ≠ of)
  | ge   -- GE     (sf = of)
  | le   -- LE     (zf ∨ sf ≠ of)
  | gt   -- G      (¬zf ∧ sf = of)
  | ult  -- B / C  (cf = true)
  | uge  -- AE / NC (cf = false)
  | ule  -- BE     (cf ∨ zf)
  | ugt  -- A      (¬cf ∧ ¬zf)
  deriving DecidableEq, Repr

/-- Exact x86-64 condition-code evaluation on `RFlags`. -/
def evalCC (cc : CondCode) (fl : RFlags) : Bool :=
  match cc with
  | .eq  => fl.zf
  | .ne  => !fl.zf
  | .lt  => fl.sf != fl.of
  | .ge  => fl.sf == fl.of
  | .le  => fl.zf || (fl.sf != fl.of)
  | .gt  => (!fl.zf) && (fl.sf == fl.of)
  | .ult => fl.cf
  | .uge => !fl.cf
  | .ule => fl.cf || fl.zf
  | .ugt => (!fl.cf) && (!fl.zf)

/-- Logical negation of an x86-64 condition code (LSB XOR `1` in hardware encoding). -/
def invertCC (cc : CondCode) : CondCode :=
  match cc with
  | .eq  => .ne
  | .ne  => .eq
  | .lt  => .ge
  | .ge  => .lt
  | .le  => .gt
  | .gt  => .le
  | .ult => .uge
  | .uge => .ult
  | .ule => .ugt
  | .ugt => .ule

theorem invertCC_involutive (cc : CondCode) : invertCC (invertCC cc) = cc := by
  cases cc <;> rfl

theorem evalCC_invertCC (cc : CondCode) (fl : RFlags) :
    evalCC (invertCC cc) fl = !(evalCC cc fl) := by
  cases cc <;> cases fl with
  | mk zf cf sf of => cases zf <;> cases cf <;> cases sf <;> cases of <;> rfl

/-- Exact flags produced by x86-64 `CMP a, b` (64-bit subtraction `a - b`). -/
def cmpFlags64 (a b : BitVec 64) : RFlags :=
  let diff := a - b
  { zf := decide (a = b)
    cf := decide (a.toNat < b.toNat)
    sf := diff.msb
    of := decide (a.toInt - b.toInt ≠ diff.toInt) }

theorem cmpFlags64_eq_iff (a b : BitVec 64) :
    evalCC .eq (cmpFlags64 a b) = true ↔ a = b := by
  simp [evalCC, cmpFlags64]

theorem cmpFlags64_ult_iff (a b : BitVec 64) :
    evalCC .ult (cmpFlags64 a b) = true ↔ a.toNat < b.toNat := by
  simp [evalCC, cmpFlags64]

theorem cmpFlags64_uge_iff (a b : BitVec 64) :
    evalCC .uge (cmpFlags64 a b) = true ↔ b.toNat ≤ a.toNat := by
  simp [evalCC, cmpFlags64]

/-- Observable side-channel leakage events for `@cryptosafe` constant-time analysis. -/
inductive LeakEvent where
  | branchTaken (taken : Bool)
  | blockVisit (b : BlockId)
  | memAddr (addr : Nat)
  | trapCode (code : Nat)
  deriving DecidableEq, Repr

/-- Machine state shared across CFG and x86-64 lowering models. -/
structure MachState where
  regs  : RegId → BitVec 64
  flags : RFlags
  mem   : Nat → BitVec 64
  trace : List LeakEvent
  trapped : Option Nat

/-- Two machine states agree on architectural registers, flags, memory, and trap status. -/
def archEq (s1 s2 : MachState) : Prop :=
  (∀ r, s1.regs r = s2.regs r) ∧
  s1.flags = s2.flags ∧
  (∀ a, s1.mem a = s2.mem a) ∧
  s1.trapped = s2.trapped

theorem archEq_refl (s : MachState) : archEq s s :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, rfl⟩

theorem archEq_symm {s1 s2 : MachState} (h : archEq s1 s2) : archEq s2 s1 :=
  ⟨fun r => (h.1 r).symm, h.2.1.symm, fun a => (h.2.2.1 a).symm, h.2.2.2.symm⟩

theorem archEq_trans {s1 s2 s3 : MachState} (h12 : archEq s1 s2) (h23 : archEq s2 s3) :
    archEq s1 s3 :=
  ⟨fun r => (h12.1 r).trans (h23.1 r),
   h12.2.1.trans h23.2.1,
   fun a => (h12.2.2.1 a).trans (h23.2.2.1 a),
   h12.2.2.2.trans h23.2.2.2⟩

/-- Basic-block terminator in the abstract CFG IR. -/
inductive CfgTerm where
  | ret (retReg : RegId)
  | jmp (target : BlockId)
  | jcc (cc : CondCode) (tTarget fTarget : BlockId)
  | trap (code : Nat)
  deriving DecidableEq, Repr

/-- A single CFG basic block: straight-line state transformer plus terminator. -/
structure CfgBlock where
  body : MachState → MachState
  term : CfgTerm

/-- A CFG function with `numBlocks` blocks (`0` is entry). -/
structure CfgFunc where
  numBlocks : Nat
  entryPos  : numBlocks > 0
  blocks    : BlockId → CfgBlock
  isCryptoSafe : Bool

/-- Directed edge relation induced by block terminators. -/
def CfgEdge (fn : CfgFunc) (u v : BlockId) : Prop :=
  u < fn.numBlocks ∧ v < fn.numBlocks ∧
  match (fn.blocks u).term with
  | .ret _         => False
  | .trap _        => False
  | .jmp t         => v = t
  | .jcc _ t f     => v = t ∨ v = f

/-- Paths in a CFG from block `u` to block `v`. -/
inductive CfgPath (fn : CfgFunc) : BlockId → BlockId → Prop where
  | nil (u : BlockId) (hu : u < fn.numBlocks) : CfgPath fn u u
  | cons {u w v : BlockId} (he : CfgEdge fn u w) (hp : CfgPath fn w v) : CfgPath fn u v

/-- A path avoiding a forbidden node `d`. -/
inductive CfgPathAvoiding (fn : CfgFunc) (d : BlockId) : BlockId → BlockId → Prop where
  | nil (u : BlockId) (hu : u < fn.numBlocks) (hne : u ≠ d) : CfgPathAvoiding fn d u u
  | cons {u w v : BlockId} (hne : u ≠ d) (he : CfgEdge fn u w)
      (hp : CfgPathAvoiding fn d w v) : CfgPathAvoiding fn d u v

/-- Block `d` dominates block `n` iff every path from entry `0` to `n` visits `d`
    (equivalently, there is no path from `0` to `n` avoiding `d`). -/
def Dominates (fn : CfgFunc) (d n : BlockId) : Prop :=
  d < fn.numBlocks ∧ n < fn.numBlocks ∧ ¬ CfgPathAvoiding fn d 0 n

theorem dominates_refl (fn : CfgFunc) (u : BlockId) (hu : u < fn.numBlocks) :
    Dominates fn u u := by
  refine ⟨hu, hu, ?_⟩
  intro h
  have haux : ∀ s t, CfgPathAvoiding fn u s t → t = u → False := by
    intro s t hp
    induction hp with
    | nil w _ hne => intro hwu; exact hne hwu
    | cons _ _ _ ih => exact ih
  exact haux 0 u h rfl

theorem entry_dominates_all (fn : CfgFunc) (n : BlockId) (hn : n < fn.numBlocks) :
    Dominates fn 0 n := by
  refine ⟨fn.entryPos, hn, ?_⟩
  intro h
  cases h with
  | nil _ _ hne => exact hne rfl
  | cons hne _ _ => exact hne rfl

/-- A back-edge `(u, h)` is a CFG edge whose target `h` dominates `u`. -/
def IsBackEdge (fn : CfgFunc) (u h : BlockId) : Prop :=
  CfgEdge fn u h ∧ Dominates fn h u

/-- A reducible CFG with an explicit RPO numbering `rpo : BlockId → Nat`:
    every non-back-edge `(u, v)` goes strictly forward in RPO (`rpo u < rpo v`),
    and every edge `(u, v)` with `rpo v ≤ rpo u` is a back-edge (`Dominates fn v u`). -/
structure ReducibleRpo (fn : CfgFunc) where
  rpo : BlockId → Nat
  rpoEntry : rpo 0 = 0
  rpoInj : ∀ u v, u < fn.numBlocks → v < fn.numBlocks → rpo u = rpo v → u = v
  edgeBackIff : ∀ u v, CfgEdge fn u v → (rpo v ≤ rpo u ↔ Dominates fn v u)

theorem reducible_nonback_edge_rpo_lt {fn : CfgFunc} (R : ReducibleRpo fn)
    {u v : BlockId} (he : CfgEdge fn u v) (hnb : ¬ IsBackEdge fn u v) :
    R.rpo u < R.rpo v := by
  have hnd : ¬ Dominates fn v u := fun hd => hnb ⟨he, hd⟩
  have hnotle : ¬ R.rpo v ≤ R.rpo u := fun hle => hnd ((R.edgeBackIff u v he).mp hle)
  omega

theorem reducible_back_edge_rpo_le {fn : CfgFunc} (R : ReducibleRpo fn)
    {u h : BlockId} (hbe : IsBackEdge fn u h) :
    R.rpo h ≤ R.rpo u :=
  (R.edgeBackIff u h hbe.1).mpr hbe.2

/-- Wire constants matching `PGO_K` in `zed/backend/x64_full/pgo_layout.zed`. -/
def PGO_MAGIC : Nat := 1515210575 -- "ZPGO"
def PGO_VERSION : Nat := 1

/-- Untrusted `.zprof` block/edge profile status. -/
inductive PgoStatus where
  | applied
  | fallbackEmpty
  | fallbackBadMagic
  | fallbackBadVersion
  | fallbackStaleFingerprint
  | fallbackMalformed
  deriving DecidableEq, Repr

/-- Untrusted `.zprof` profile header + per-block execution counts. -/
structure PgoProfile where
  magic       : Nat
  version     : Nat
  fingerprint : Nat
  blockCounts : List Nat
  deriving DecidableEq, Repr

/-- Fail-closed `.zprof` profile validator matching `pgo_layout.zed`. -/
def validatePgoProfile (expectedFp numBlocks : Nat) (prof : PgoProfile) : PgoStatus :=
  if prof.blockCounts.isEmpty then .fallbackEmpty
  else if prof.magic ≠ PGO_MAGIC then .fallbackBadMagic
  else if prof.version ≠ PGO_VERSION then .fallbackBadVersion
  else if prof.fingerprint ≠ expectedFp then .fallbackStaleFingerprint
  else if prof.blockCounts.length ≠ numBlocks then .fallbackMalformed
  else .applied

theorem validatePgoProfile_applied_iff (expectedFp numBlocks : Nat) (prof : PgoProfile) :
    validatePgoProfile expectedFp numBlocks prof = .applied ↔
      (!prof.blockCounts.isEmpty) ∧
      prof.magic = PGO_MAGIC ∧
      prof.version = PGO_VERSION ∧
      prof.fingerprint = expectedFp ∧
      prof.blockCounts.length = numBlocks := by
  unfold validatePgoProfile
  by_cases h1 : prof.blockCounts.isEmpty = true
  · simp [h1]
  · by_cases h2 : prof.magic = PGO_MAGIC
    · by_cases h3 : prof.version = PGO_VERSION
      · by_cases h4 : prof.fingerprint = expectedFp
        · by_cases h5 : prof.blockCounts.length = numBlocks
          · simp [h1, h2, h3, h4, h5]
          · simp [h1, h2, h3, h4, h5]
        · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]

/-! ============================================================================
    Part 2: PGO Reducible-RPO Hot/Cold Block Layout & Branch/Fallthrough Bisimulation
    ============================================================================ -/

/-- A valid hot/cold block layout bijection on `0..numBlocks-1` with pinned entry `0`,
    a hot/cold split boundary `coldSplitIdx`, and RPO preservation on hot non-back-edges. -/
structure HotColdLayout (fn : CfgFunc) where
  order        : PhysPos → BlockId
  posOf        : BlockId → PhysPos
  coldSplitIdx : Nat
  isHot        : BlockId → Bool
  entryPinned  : order 0 = 0
  entryPosZero : posOf 0 = 0
  entryIsHot   : isHot 0 = true
  splitLeNum   : coldSplitIdx ≤ fn.numBlocks
  orderInRange : ∀ p, p < fn.numBlocks → order p < fn.numBlocks
  posInRange   : ∀ b, b < fn.numBlocks → posOf b < fn.numBlocks
  leftInv      : ∀ b, b < fn.numBlocks → order (posOf b) = b
  rightInv     : ∀ p, p < fn.numBlocks → posOf (order p) = p
  hotPartition : ∀ b, b < fn.numBlocks → (isHot b = true ↔ posOf b < coldSplitIdx)

/-- A hot/cold layout respects reducible-RPO if every hot-to-hot non-back-edge
    goes strictly forward in physical layout order. -/
def RespectsHotRpo (fn : CfgFunc) (L : HotColdLayout fn) : Prop :=
  ∀ u v, CfgEdge fn u v → L.isHot u = true → L.isHot v = true →
    ¬ IsBackEdge fn u v → L.posOf u < L.posOf v

/-- Identity layout (used on `.zprof` fallback or `@cryptosafe` cold-layout disable). -/
def identityLayout (fn : CfgFunc) : HotColdLayout fn where
  order        := fun p => p
  posOf        := fun b => b
  coldSplitIdx := fn.numBlocks
  isHot        := fun _ => true
  entryPinned  := rfl
  entryPosZero := rfl
  entryIsHot   := rfl
  splitLeNum   := Nat.le_refl _
  orderInRange := fun _ hp => hp
  posInRange   := fun _ hb => hb
  leftInv      := fun _ _ => rfl
  rightInv     := fun _ _ => rfl
  hotPartition := fun _ hb => ⟨fun _ => hb, fun _ => rfl⟩

theorem pgo_hot_cold_partition_disjoint {fn : CfgFunc} (L : HotColdLayout fn)
    {h c : BlockId} (hh : h < fn.numBlocks) (hc : c < fn.numBlocks)
    (hHot : L.isHot h = true) (hCold : L.isHot c = false) :
    L.posOf h < L.posOf c := by
  have h1 : L.posOf h < L.coldSplitIdx := (L.hotPartition h hh).mp hHot
  have h2 : ¬ L.posOf c < L.coldSplitIdx := by
    intro hlt
    have := (L.hotPartition c hc).mpr hlt
    rw [hCold] at this
    exact Bool.false_ne_true this
  exact Nat.lt_of_lt_of_le h1 (Nat.le_of_not_lt h2)

theorem pgo_layout_pos_inj {fn : CfgFunc} (L : HotColdLayout fn)
    {b1 b2 : BlockId} (h1 : b1 < fn.numBlocks) (h2 : b2 < fn.numBlocks)
    (heq : L.posOf b1 = L.posOf b2) : b1 = b2 := by
  have := congrArg L.order heq
  rw [L.leftInv b1 h1, L.leftInv b2 h2] at this
  exact this

theorem pgo_rpo_hot_dag_forward {fn : CfgFunc} (L : HotColdLayout fn)
    (hRpo : RespectsHotRpo fn L) {u v : BlockId}
    (he : CfgEdge fn u v) (hu : L.isHot u = true) (hv : L.isHot v = true)
    (hnb : ¬ IsBackEdge fn u v) :
    L.posOf u < L.posOf v :=
  hRpo u v he hu hv hnb

/-- Linearized machine terminator emitted after PGO hot/cold layout rewriting:
    supports elided fallthrough, inverted `jcc` when `tTarget` is fallthrough,
    and explicit 2-branch `jcc + jmp` when neither target is adjacent. -/
inductive LaidOutTerm where
  | ret (retReg : RegId)
  | trap (code : Nat)
  | fallthrough
  | jmpPhys (targetPos : PhysPos)
  | jccFall (cc : CondCode) (takenPos : PhysPos)
  | jccJmp  (cc : CondCode) (takenPos notTakenPos : PhysPos)
  deriving DecidableEq, Repr

/-- Layout-aware terminator rewriter:
    - `jmp t`: elides jump into `.fallthrough` iff `posOf t = curPos + 1`.
    - `jcc cc t f`:
        * if `posOf f = curPos + 1`, emits `jccFall cc (posOf t)` (falls through to `f`).
        * else if `posOf t = curPos + 1`, emits `jccFall (invertCC cc) (posOf f)` (falls through to `t`).
        * else emits `jccJmp cc (posOf t) (posOf f)`. -/
def rewriteTerm {fn : CfgFunc} (L : HotColdLayout fn) (curPos : PhysPos)
    (term : CfgTerm) : LaidOutTerm :=
  match term with
  | .ret r => .ret r
  | .trap c => .trap c
  | .jmp t =>
      let pt := L.posOf t
      if pt = curPos + 1 then .fallthrough else .jmpPhys pt
  | .jcc cc t f =>
      let pt := L.posOf t
      let pf := L.posOf f
      if pf = curPos + 1 then .jccFall cc pt
      else if pt = curPos + 1 then .jccFall (invertCC cc) pf
      else .jccJmp cc pt pf

/-- Outcome of executing a CFG or laid-out function. -/
inductive ExecOutcome where
  | returned (v : BitVec 64) (st : MachState)
  | trapped  (code : Nat) (st : MachState)
  | outOfFuel (st : MachState)

/-- Next-block resolution for an un-laid-out CFG terminator. -/
def evalCfgTerm (term : CfgTerm) (st : MachState) : Sum (Option (BitVec 64)) BlockId :=
  match term with
  | .ret r => .inl (some (st.regs r))
  | .trap _ => .inl none
  | .jmp t => .inr t
  | .jcc cc t f => if evalCC cc st.flags then .inr t else .inr f

/-- Next-physical-position resolution for a laid-out terminator at `curPos`. -/
def evalLaidOutTerm (curPos : PhysPos) (term : LaidOutTerm) (st : MachState) :
    Sum (Option (BitVec 64)) PhysPos :=
  match term with
  | .ret r => .inl (some (st.regs r))
  | .trap _ => .inl none
  | .fallthrough => .inr (curPos + 1)
  | .jmpPhys pt => .inr pt
  | .jccFall cc pt => if evalCC cc st.flags then .inr pt else .inr (curPos + 1)
  | .jccJmp cc pt pf => if evalCC cc st.flags then .inr pt else .inr pf

/-- Single-terminator exact equivalence between original CFG terminator and
    PGO layout-rewritten terminator. -/
theorem pgo_rewriteTerm_equiv {fn : CfgFunc} (L : HotColdLayout fn)
    (curPos : PhysPos) (term : CfgTerm) (st : MachState) :
    evalLaidOutTerm curPos (rewriteTerm L curPos term) st =
      match evalCfgTerm term st with
      | .inl res => .inl res
      | .inr nextBlk => .inr (L.posOf nextBlk) := by
  cases term with
  | ret r => rfl
  | trap c => rfl
  | jmp t =>
      simp only [rewriteTerm, evalCfgTerm]
      by_cases h : L.posOf t = curPos + 1
      · simp [h, evalLaidOutTerm]
      · simp [h, evalLaidOutTerm]
  | jcc cc t f =>
      simp only [rewriteTerm, evalCfgTerm]
      by_cases hf : L.posOf f = curPos + 1
      · simp only [hf, ↓reduceIte, evalLaidOutTerm]
        cases evalCC cc st.flags <;> simp [hf]
      · by_cases ht : L.posOf t = curPos + 1
        · simp only [hf, ht, ↓reduceIte, evalLaidOutTerm, evalCC_invertCC]
          cases evalCC cc st.flags <;> simp [ht]
        · simp only [hf, ht, ↓reduceIte, evalLaidOutTerm]
          cases evalCC cc st.flags <;> rfl

/-- Well-formedness of CFG targets: all branch/jump targets are in `0..numBlocks-1`. -/
def CfgWellFormed (fn : CfgFunc) : Prop :=
  ∀ b, b < fn.numBlocks →
    match (fn.blocks b).term with
    | .ret _ => True
    | .trap _ => True
    | .jmp t => t < fn.numBlocks
    | .jcc _ t f => t < fn.numBlocks ∧ f < fn.numBlocks

/-- Fuel-indexed operational semantics of the original CFG. -/
def execCfg (fn : CfgFunc) : Nat → BlockId → MachState → ExecOutcome
  | 0, _, st => .outOfFuel st
  | fuel + 1, b, st =>
      let blk := fn.blocks b
      let st' := blk.body st
      match blk.term with
      | .ret r => .returned (st'.regs r) st'
      | .trap c => .trapped c { st' with trapped := some c }
      | .jmp t => execCfg fn fuel t st'
      | .jcc cc t f =>
          if evalCC cc st'.flags then execCfg fn fuel t st'
          else execCfg fn fuel f st'

/-- Fuel-indexed operational semantics of the PGO laid-out machine program. -/
def execLaidOut (fn : CfgFunc) (L : HotColdLayout fn) :
    Nat → PhysPos → MachState → ExecOutcome
  | 0, _, st => .outOfFuel st
  | fuel + 1, p, st =>
      let b := L.order p
      let blk := fn.blocks b
      let st' := blk.body st
      match rewriteTerm L p blk.term with
      | .ret r => .returned (st'.regs r) st'
      | .trap c => .trapped c { st' with trapped := some c }
      | .fallthrough => execLaidOut fn L fuel (p + 1) st'
      | .jmpPhys pt => execLaidOut fn L fuel pt st'
      | .jccFall cc pt =>
          if evalCC cc st'.flags then execLaidOut fn L fuel pt st'
          else execLaidOut fn L fuel (p + 1) st'
      | .jccJmp cc pt pf =>
          if evalCC cc st'.flags then execLaidOut fn L fuel pt st'
          else execLaidOut fn L fuel pf st'

/-- Multi-step bisimulation: executing the PGO laid-out program from `L.posOf b`
    produces the exact same `ExecOutcome` (return value, registers, flags, memory,
    trap status, and trace) as executing the original CFG from block `b`. -/
theorem pgo_layout_multistep_bisim {fn : CfgFunc} (hwf : CfgWellFormed fn)
    (L : HotColdLayout fn) (fuel : Nat) (b : BlockId) (hb : b < fn.numBlocks)
    (st : MachState) :
    execLaidOut fn L fuel (L.posOf b) st = execCfg fn fuel b st := by
  induction fuel generalizing b st with
  | zero => rfl
  | succ n ih =>
      simp only [execLaidOut, execCfg, L.leftInv b hb]
      have hterm := hwf b hb
      cases hbt : (fn.blocks b).term with
      | ret r => simp [rewriteTerm]
      | trap c => simp [rewriteTerm]
      | jmp t =>
          rw [hbt] at hterm
          simp only [rewriteTerm]
          by_cases h : L.posOf t = L.posOf b + 1
          · simp only [h, ↓reduceIte]
            rw [← h]
            exact ih t hterm ((fn.blocks b).body st)
          · simp only [h, ↓reduceIte]
            exact ih t hterm ((fn.blocks b).body st)
      | jcc cc t f =>
          rw [hbt] at hterm
          simp only [rewriteTerm]
          by_cases hf : L.posOf f = L.posOf b + 1
          · simp only [hf, ↓reduceIte]
            cases hcc : evalCC cc ((fn.blocks b).body st).flags
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← hf]
              exact ih f hterm.2 ((fn.blocks b).body st)
            · simp only [↓reduceIte]
              exact ih t hterm.1 ((fn.blocks b).body st)
          · by_cases ht : L.posOf t = L.posOf b + 1
            · simp only [hf, ht, ↓reduceIte, evalCC_invertCC]
              cases hcc : evalCC cc ((fn.blocks b).body st).flags
              · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                exact ih f hterm.2 ((fn.blocks b).body st)
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [← ht]
                exact ih t hterm.1 ((fn.blocks b).body st)
            · simp only [hf, ht, ↓reduceIte]
              cases hcc : evalCC cc ((fn.blocks b).body st).flags
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact ih f hterm.2 ((fn.blocks b).body st)
              · simp only [↓reduceIte]
                exact ih t hterm.1 ((fn.blocks b).body st)

/-- Entry-point soundness: starting at physical position `0` in the laid-out function
    is identical to starting at entry block `0` in the original CFG. -/
theorem pgo_layout_entry_sound {fn : CfgFunc} (hwf : CfgWellFormed fn)
    (L : HotColdLayout fn) (fuel : Nat) (st : MachState) :
    execLaidOut fn L fuel 0 st = execCfg fn fuel 0 st := by
  have h := pgo_layout_multistep_bisim hwf L fuel 0 fn.entryPos st
  rw [L.entryPosZero] at h
  exact h

/-- Driver-level layout selection: applies PGO layout only when `.zprof` validation
    returns `.applied` and the function is not `@cryptosafe`; otherwise falls back
    gracefully to `identityLayout`. -/
def selectPgoLayout (fn : CfgFunc) (expectedFp : Nat) (prof : PgoProfile)
    (cand : HotColdLayout fn) : HotColdLayout fn :=
  if fn.isCryptoSafe then identityLayout fn
  else if validatePgoProfile expectedFp fn.numBlocks prof = .applied then cand
  else identityLayout fn

theorem selectPgoLayout_sound {fn : CfgFunc} (hwf : CfgWellFormed fn)
    (expectedFp : Nat) (prof : PgoProfile) (cand : HotColdLayout fn)
    (fuel : Nat) (st : MachState) :
    execLaidOut fn (selectPgoLayout fn expectedFp prof cand) fuel 0 st =
      execCfg fn fuel 0 st :=
  pgo_layout_entry_sound hwf (selectPgoLayout fn expectedFp prof cand) fuel st

theorem selectPgoLayout_cryptosafe_identity (fn : CfgFunc) (expectedFp : Nat)
    (prof : PgoProfile) (cand : HotColdLayout fn) (hcs : fn.isCryptoSafe = true) :
    selectPgoLayout fn expectedFp prof cand = identityLayout fn := by
  simp [selectPgoLayout, hcs]

/-! ============================================================================
    Part 3: Lemire Direct FastMod, Barrett Reduction, Power-of-2 Fast Rem,
            & Single-Compare Unsigned Bounds Check Folding
    ============================================================================ -/

/-- Lemire 2019 ceiling magic multiplier `c = ⌈W / d⌉ = (W + d - 1) / d`. -/
def lemireMagic (W d : Nat) : Nat :=
  (W + d - 1) / d

/-- Lemire direct quotient `⌊(n * c) / W⌋`. -/
def lemireFastDiv (n c W : Nat) : Nat :=
  (n * c) / W

/-- Lemire direct remainder `⌊((n * c) mod W) * d / W⌋`. -/
def lemireFastMod (n c W d : Nat) : Nat :=
  (((n * c) % W) * d) / W

/-- Lemire divisibility test `(n * c) mod W < c`. -/
def lemireIsDivisible (n c W : Nat) : Bool :=
  decide ((n * c) % W < c)

theorem lemire_magic_bounds {W d : Nat} (hd : 0 < d) :
    W ≤ lemireMagic W d * d ∧ lemireMagic W d * d < W + d := by
  unfold lemireMagic
  have hdiv := Nat.div_add_mod (W + d - 1) d
  have hmod := Nat.mod_lt (W + d - 1) hd
  have hmul : d * ((W + d - 1) / d) = ((W + d - 1) / d) * d := Nat.mul_comm _ _
  omega

/-- General Lemire quotient exactness: when `W ≤ c * d` and `n * (c * d - W) < W`,
    `lemireFastDiv n c W = n / d`. -/
theorem lemire_fastdiv_exact {n d c W : Nat} (hd : 0 < d) (hW : 0 < W)
    (hlo : W ≤ c * d) (hhi : n * (c * d - W) < W) :
    lemireFastDiv n c W = n / d := by
  unfold lemireFastDiv
  let q := n / d
  let r := n % d
  have hqr : n = d * q + r := (Nat.div_add_mod n d).symm
  have hr : r < d := Nat.mod_lt n hd
  have hcd : c * d = W + (c * d - W) := by omega
  have hmul_eq : n * c * d = n * W + n * (c * d - W) := by
    calc n * c * d = n * (c * d) := Nat.mul_assoc n c d
      _ = n * (W + (c * d - W)) := congrArg (n * ·) hcd
      _ = n * W + n * (c * d - W) := Nat.mul_add n W (c * d - W)
  have hlower : q * W * d ≤ n * c * d := by
    have h1 : q * d ≤ n := by
      have := Nat.mul_comm d q
      omega
    calc q * W * d = q * d * W := by rw [Nat.mul_right_comm]
      _ ≤ n * W := Nat.mul_le_mul_right W h1
      _ ≤ n * W + n * (c * d - W) := Nat.le_add_right _ _
      _ = n * c * d := hmul_eq.symm
  have hlower' : q * W ≤ n * c := Nat.le_of_mul_le_mul_right hlower hd
  have hupper : n * c * d < (q + 1) * W * d := by
    have h1 : n + 1 ≤ (q + 1) * d := by
      have : (q + 1) * d = d * q + d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : n * W + W ≤ (q + 1) * d * W := by
      calc n * W + W = (n + 1) * W := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (q + 1) * d * W := Nat.mul_le_mul_right W h1
    have h3 : (q + 1) * d * W = (q + 1) * W * d := by rw [Nat.mul_right_comm]
    omega
  have hupper' : n * c < (q + 1) * W := Nat.lt_of_mul_lt_mul_right hupper
  have hle : q ≤ (n * c) / W := by
    rw [Nat.le_div_iff_mul_le hW]
    exact hlower'
  have hlt : (n * c) / W < q + 1 := by
    rw [Nat.div_lt_iff_lt_mul hW]
    exact hupper'
  omega

/-- General Lemire direct fastmod exactness: under the same magic-multiplier bounds,
    `lemireFastMod n c W d = n % d`. -/
theorem lemire_fastmod_exact {n d c W : Nat} (hd : 0 < d) (hW : 0 < W)
    (hlo : W ≤ c * d) (hhi : n * (c * d - W) < W) :
    lemireFastMod n c W d = n % d := by
  unfold lemireFastMod
  let q := n / d
  let r := n % d
  have hq : (n * c) / W = q := lemire_fastdiv_exact hd hW hlo hhi
  have hdivmod : W * q + (n * c) % W = n * c := by
    have h := Nat.div_add_mod (n * c) W
    rw [hq] at h
    exact h
  have hqr : d * q + r = n := Nat.div_add_mod n d
  have hcd : c * d = W + (c * d - W) := by omega
  have hprod : ((n * c) % W) * d = r * W + n * (c * d - W) := by
    have h1 : (W * q + (n * c) % W) * d = n * c * d := congrArg (· * d) hdivmod
    have h2 : n * c * d = n * W + n * (c * d - W) := by
      calc n * c * d = n * (c * d) := Nat.mul_assoc n c d
        _ = n * (W + (c * d - W)) := congrArg (n * ·) hcd
        _ = n * W + n * (c * d - W) := Nat.mul_add n W (c * d - W)
    have h3 : n * W = d * q * W + r * W := by
      calc n * W = (d * q + r) * W := by rw [hqr]
        _ = d * q * W + r * W := Nat.add_mul (d * q) r W
    have h4 : (W * q + (n * c) % W) * d = W * q * d + ((n * c) % W) * d :=
      Nat.add_mul (W * q) ((n * c) % W) d
    have h5 : W * q * d = d * q * W := by
      calc W * q * d = d * (W * q) := Nat.mul_comm (W * q) d
        _ = d * (q * W) := by rw [Nat.mul_comm W q]
        _ = d * q * W := (Nat.mul_assoc d q W).symm
    omega
  rw [hprod]
  have hle : r ≤ (r * W + n * (c * d - W)) / W := by
    rw [Nat.le_div_iff_mul_le hW]
    exact Nat.le_add_right _ _
  have hlt : (r * W + n * (c * d - W)) / W < r + 1 := by
    rw [Nat.div_lt_iff_lt_mul hW]
    have : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- Lemire exact divisibility predicate: for `c = ⌈W / d⌉` and `n * (c * d - W) < W`,
    `(n * c) % W < c ↔ n % d = 0`. -/
theorem lemire_is_divisible_iff {n d W : Nat} (hd : 0 < d) (hW : 0 < W)
    (hhi : n * (lemireMagic W d * d - W) < W) :
    (n * lemireMagic W d) % W < lemireMagic W d ↔ n % d = 0 := by
  let c := lemireMagic W d
  have hmb := lemire_magic_bounds (W := W) hd
  have hlo : W ≤ c * d := hmb.1
  have hup : c * d < W + d := hmb.2
  have hmod := lemire_fastmod_exact hd hW hlo hhi
  unfold lemireFastMod at hmod
  constructor
  · intro hlt
    have hle_sub : ((n * c) % W) + 1 ≤ c := hlt
    have hmul : (((n * c) % W) + 1) * d ≤ c * d := Nat.mul_le_mul_right d hle_sub
    have hexp : (((n * c) % W) + 1) * d = ((n * c) % W) * d + d := by
      rw [Nat.add_mul, Nat.one_mul]
    have hltW : ((n * c) % W) * d < W := by omega
    have hdiv0 : (((n * c) % W) * d) / W = 0 := Nat.div_eq_of_lt hltW
    omega
  · intro hdiv0
    have hqr : n = d * (n / d) := by
      have h := Nat.div_add_mod n d
      omega
    have hq : (n * c) / W = n / d := lemire_fastdiv_exact hd hW hlo hhi
    have hdm : W * (n / d) + (n * c) % W = n * c := by
      have h := Nat.div_add_mod (n * c) W
      rw [hq] at h
      exact h
    have hcd : c * d = W + (c * d - W) := by omega
    have hprod : ((n * c) % W) * d = n * (c * d - W) := by
      have h1 : (W * (n / d) + (n * c) % W) * d = n * c * d := congrArg (· * d) hdm
      have h2 : n * c * d = n * W + n * (c * d - W) := by
        calc n * c * d = n * (c * d) := Nat.mul_assoc n c d
          _ = n * (W + (c * d - W)) := congrArg (n * ·) hcd
          _ = n * W + n * (c * d - W) := Nat.mul_add n W (c * d - W)
      have h3 : W * (n / d) * d = n * W := by
        calc W * (n / d) * d = W * ((n / d) * d) := Nat.mul_assoc W (n / d) d
          _ = W * (d * (n / d)) := by rw [Nat.mul_comm (n / d) d]
          _ = W * n := by rw [← hqr]
          _ = n * W := Nat.mul_comm W n
      have h4 : (W * (n / d) + (n * c) % W) * d = W * (n / d) * d + ((n * c) % W) * d :=
        Nat.add_mul (W * (n / d)) ((n * c) % W) d
      omega
    have hhi' : n * (c * d - W) < W := hhi
    have hmul_lt : ((n * c) % W) * d < c * d := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- Full Lemire `u32` theorem: for every `1 ≤ d ≤ 2^32` and every `n < 2^32`,
    with `W = 2^64` and `c = ⌈2^64 / d⌉`, `lemireFastMod` and `lemireFastDiv`
    are exact. -/
theorem lemire_u32_exact {n d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ 32) (hn : n < 2 ^ 32) :
    let W := 2 ^ 64
    let c := lemireMagic W d
    lemireFastMod n c W d = n % d ∧ lemireFastDiv n c W = n / d := by
  intro W c
  have hd : 0 < d := by omega
  have hW : 0 < W := by decide
  have hmb := lemire_magic_bounds (W := W) hd
  have hlo : W ≤ c * d := hmb.1
  have hup : c * d < W + d := hmb.2
  have hdiff : c * d - W < d := by omega
  have hhi : n * (c * d - W) < W := by
    have h1 : n * (c * d - W) ≤ (2 ^ 32 - 1) * (d - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 ^ 32 - 1) * (d - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
    omega
  exact ⟨lemire_fastmod_exact hd hW hlo hhi, lemire_fastdiv_exact hd hW hlo hhi⟩

/-- Concrete `u32` Lemire fastmod theorems for common compiler divisors. -/
theorem lemire_u32_d3_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x5555555555555556 (2 ^ 64) 3 = n % 3 := by
  have h := (lemire_u32_exact (n := n) (d := 3) (by omega) (by decide) hn).1
  simpa [lemireMagic] using h

theorem lemire_u32_d5_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x3333333333333334 (2 ^ 64) 5 = n % 5 := by
  have h := (lemire_u32_exact (n := n) (d := 5) (by omega) (by decide) hn).1
  simpa [lemireMagic] using h

theorem lemire_u32_d7_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x2492492492492493 (2 ^ 64) 7 = n % 7 := by
  have h := (lemire_u32_exact (n := n) (d := 7) (by omega) (by decide) hn).1
  simpa [lemireMagic] using h

theorem lemire_u32_d10_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x199999999999999a (2 ^ 64) 10 = n % 10 := by
  have h := (lemire_u32_exact (n := n) (d := 10) (by omega) (by decide) hn).1
  simpa [lemireMagic] using h

theorem lemire_u32_d100_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x028f5c28f5c28f5d (2 ^ 64) 100 = n % 100 := by
  have h := (lemire_u32_exact (n := n) (d := 100) (by omega) (by decide) hn).1
  simpa [lemireMagic] using h

/-! ### Barrett Reduction Fast Integer Remainder -/

/-- Barrett reciprocal constant `μ = ⌊2^k / d⌋`. -/
def barrettMu (k d : Nat) : Nat :=
  2 ^ k / d

/-- Barrett approximate quotient `q̂ = ⌊(n * μ) / 2^k⌋`. -/
def barrettQHat (n k d : Nat) : Nat :=
  (n * barrettMu k d) / 2 ^ k

/-- Single-correction Barrett remainder (`r = n - q̂ * d; if r ≥ d then r - d else r`). -/
def barrettRem1 (n k d : Nat) : Nat :=
  let r := n - barrettQHat n k d * d
  if d ≤ r then r - d else r

/-- Two-correction Barrett remainder (for split-word / shifted-quotient estimators
    satisfying `q - 2 ≤ q̂ ≤ q`). -/
def barrettRemFromQHat (n qhat d : Nat) : Nat :=
  let r0 := n - qhat * d
  let r1 := if d ≤ r0 then r0 - d else r0
  if d ≤ r1 then r1 - d else r1

theorem barrett_qhat_le_quot {n k d : Nat} (hd : 0 < d) :
    barrettQHat n k d ≤ n / d := by
  unfold barrettQHat barrettMu
  have hW : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
  have hmu : (2 ^ k / d) * d ≤ 2 ^ k := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (2 ^ k) d
  have h1 : n * (2 ^ k / d) * d ≤ n * 2 ^ k := by
    calc n * (2 ^ k / d) * d = n * ((2 ^ k / d) * d) := Nat.mul_assoc _ _ _
      _ ≤ n * 2 ^ k := Nat.mul_le_mul_left n hmu
  have h2 : (n * (2 ^ k / d)) / 2 ^ k * d ≤ n := by
    have hdiv : ((n * (2 ^ k / d)) / 2 ^ k) * 2 ^ k ≤ n * (2 ^ k / d) := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le _ _
    have hmul : ((n * (2 ^ k / d)) / 2 ^ k) * d * 2 ^ k ≤ n * 2 ^ k := by
      calc ((n * (2 ^ k / d)) / 2 ^ k) * d * 2 ^ k
          = ((n * (2 ^ k / d)) / 2 ^ k) * 2 ^ k * d := by rw [Nat.mul_right_comm]
        _ ≤ n * (2 ^ k / d) * d := Nat.mul_le_mul_right d hdiv
        _ ≤ n * 2 ^ k := h1
    exact Nat.le_of_mul_le_mul_right hmul hW
  rw [Nat.le_div_iff_mul_le hd]
  exact h2

theorem barrett_quot_le_qhat_plus_one {n k d : Nat} (hd : 0 < d) (hn : n < 2 ^ k) :
    n / d ≤ barrettQHat n k d + 1 := by
  unfold barrettQHat barrettMu
  have hW : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
  by_cases hq0 : n / d = 0
  · rw [hq0]; exact Nat.zero_le _
  · have hq1 : 1 ≤ n / d := Nat.pos_of_ne_zero hq0
    have hmu_lo : 2 ^ k < (2 ^ k / d) * d + d := by
      have hdm := Nat.div_add_mod (2 ^ k) d
      have hml := Nat.mod_lt (2 ^ k) hd
      have hcm := Nat.mul_comm d (2 ^ k / d)
      omega
    have hnd_lt : n * d < 2 ^ k * d := Nat.mul_lt_mul_of_pos_right hn hd
    have hqn : (n / d) * d ≤ n := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le n d
    have hn_pos : 0 < n := by
      have h1 : 1 * 1 ≤ (n / d) * d := Nat.mul_le_mul hq1 (by omega)
      omega
    let q := n / d
    have hkey : (q - 1) * 2 ^ k * d < n * (2 ^ k / d) * d := by
      have h1 : n * 2 ^ k < n * ((2 ^ k / d) * d + d) :=
        Nat.mul_lt_mul_of_pos_left hmu_lo hn_pos
      have h2 : n * ((2 ^ k / d) * d + d) = n * (2 ^ k / d) * d + n * d := by
        rw [Nat.mul_add, Nat.mul_assoc]
      have h3 : (q - 1) * 2 ^ k * d + 2 ^ k * d = q * d * 2 ^ k := by
        calc (q - 1) * 2 ^ k * d + 2 ^ k * d
            = ((q - 1) + 1) * (2 ^ k * d) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          _ = q * (2 ^ k * d) := by rw [Nat.sub_add_cancel hq1]
          _ = q * d * 2 ^ k := by rw [Nat.mul_comm (2 ^ k) d, ← Nat.mul_assoc]
      have h4 : q * d * 2 ^ k ≤ n * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hqn
      omega
    have hkey' : (q - 1) * 2 ^ k < n * (2 ^ k / d) := Nat.lt_of_mul_lt_mul_right hkey
    have hdiv_ge : q - 1 ≤ (n * (2 ^ k / d)) / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le hW]
      exact Nat.le_of_lt hkey'
    omega

/-- Exactness of single-correction Barrett reduction for all `n < 2^k` and `d > 0`. -/
theorem barrett_rem1_exact {n k d : Nat} (hd : 0 < d) (hn : n < 2 ^ k) :
    barrettRem1 n k d = n % d := by
  unfold barrettRem1
  have hle := barrett_qhat_le_quot (n := n) (k := k) hd
  have hge := barrett_quot_le_qhat_plus_one hd hn
  have hqr : (n / d) * d + n % d = n := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod n d
  have hr : n % d < d := Nat.mod_lt n hd
  have hcases : barrettQHat n k d = n / d ∨ barrettQHat n k d + 1 = n / d := by omega
  rcases hcases with h1 | h2
  · dsimp only
    rw [h1]
    have hsub : n - (n / d) * d = n % d := by omega
    rw [hsub]
    simp [Nat.not_le_of_lt hr]
  · dsimp only
    rw [← h2, Nat.add_mul, Nat.one_mul] at hqr
    have hsub : n - barrettQHat n k d * d = n % d + d := by omega
    rw [hsub]
    simp

/-- Exactness of two-correction Barrett reduction for any quotient approximation `qhat`
    satisfying `n / d ≤ qhat + 2` and `qhat ≤ n / d`. -/
theorem barrett_remFromQHat_exact {n qhat d : Nat} (hd : 0 < d)
    (hle : qhat ≤ n / d) (hge : n / d ≤ qhat + 2) :
    barrettRemFromQHat n qhat d = n % d := by
  unfold barrettRemFromQHat
  have hqr : (n / d) * d + n % d = n := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod n d
  have hr : n % d < d := Nat.mod_lt n hd
  have hcases : qhat = n / d ∨ qhat + 1 = n / d ∨ qhat + 2 = n / d := by omega
  rcases hcases with h0 | h1 | h2
  · dsimp only
    rw [h0]
    have hsub : n - (n / d) * d = n % d := by omega
    rw [hsub]
    simp [Nat.not_le_of_lt hr]
  · dsimp only
    rw [← h1, Nat.add_mul, Nat.one_mul] at hqr
    have hsub : n - qhat * d = n % d + d := by omega
    rw [hsub]
    simp [Nat.not_le_of_lt hr]
  · dsimp only
    rw [← h2, Nat.add_mul] at hqr
    have hsub : n - qhat * d = n % d + 2 * d := by omega
    have hge1 : d ≤ n % d + 2 * d := by omega
    have hstep1 : n % d + 2 * d - d = n % d + d := by omega
    rw [hsub]
    simp [hge1, hstep1]

/-- Concrete 32-bit Barrett reduction theorem (`k = 32`, `n < 2^32`, `d ≥ 1`). -/
theorem barrett_u32_rem_exact {n d : Nat} (hd : 0 < d) (hn : n < 2 ^ 32) :
    barrettRem1 n 32 d = n % d :=
  barrett_rem1_exact hd hn

/-! ### Runtime Power-of-2 Dynamic Unsigned Remainder Fast Path (`fast_rem_bounds.zed`) -/

/-- Runtime power-of-2 test `(d ≠ 0) && ((d &&& (d - 1)) = 0)`. -/
def isPow2U64 (d : BitVec 64) : Bool :=
  decide (d ≠ 0#64) && decide ((d &&& (d - 1#64)) = 0#64)

/-- Dynamic unsigned remainder with runtime power-of-2 fast path:
    `if (d != 0 && (d & (d - 1)) == 0) then (n & (d - 1)) else (n % d)`. -/
def dynUremFastPath (n d : BitVec 64) : BitVec 64 :=
  if isPow2U64 d then n &&& (d - 1#64) else n % d

theorem nat_pow2_and_sub_one (k : Nat) : 2 ^ k &&& (2 ^ k - 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ihk =>
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases i with
      | zero =>
          simp [Nat.testBit_zero, Nat.pow_succ]
      | succ i =>
          have h1 : (2 ^ (k + 1)).testBit (i + 1) = (2 ^ k).testBit i := by
            rw [Nat.testBit_succ, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
          have h2 : (2 ^ (k + 1) - 1).testBit (i + 1) = (2 ^ k - 1).testBit i := by
            rw [Nat.testBit_succ]
            have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
              rw [Nat.pow_succ]; omega
            rw [hdiv]
          rw [h1, h2]
          have hprev := congrArg (fun x => x.testBit i) ihk
          rw [Nat.testBit_and, Nat.zero_testBit] at hprev
          exact hprev

/-- Natural-number helper: for `d > 0`, `d &&& (d - 1) = 0` iff `d` is a power of 2. -/
theorem nat_land_sub_one_eq_zero_iff_pow2 :
    ∀ d : Nat, 0 < d → (d &&& (d - 1) = 0 ↔ ∃ k, d = 2 ^ k) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    constructor
    · intro hand
      by_cases h1 : d = 1
      · exact ⟨0, h1⟩
      · have hodd_or_even : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases hodd_or_even with heven | hodd
        · have hd2 : 0 < d / 2 := by omega
          have hlt : d / 2 < d := by omega
          have hsub_div : (d - 1) / 2 = d / 2 - 1 := by omega
          have hdiv_and : (d / 2) &&& (d / 2 - 1) = 0 := by
            have h := congrArg (· / 2) hand
            rw [Nat.and_div_two_pow (n := 1)] at h
            simpa [hsub_div] using h
          obtain ⟨k, hk⟩ := (ih (d / 2) hlt hd2).mp hdiv_and
          refine ⟨k + 1, ?_⟩
          rw [Nat.pow_succ, ← hk]
          omega
        · have hd2 : 0 < d / 2 := by omega
          have hsub_div : (d - 1) / 2 = d / 2 := by omega
          have h := congrArg (· / 2) hand
          rw [Nat.and_div_two_pow (n := 1)] at h
          simp [hsub_div, Nat.and_self] at h
          omega
    · rintro ⟨k, rfl⟩
      exact nat_pow2_and_sub_one k

theorem bv64_pow2_urem_eq_and_mask (n d : BitVec 64) (hp : isPow2U64 d = true) :
    n &&& (d - 1#64) = n % d := by
  unfold isPow2U64 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hne, hand⟩ := hp
  have hd_pos : 0 < d.toNat := by
    apply Nat.pos_of_ne_zero
    intro h0
    apply hne
    apply BitVec.eq_of_toNat_eq
    exact h0
  have hsub_nat : (d - 1#64).toNat = d.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have hlt := d.isLt
    have : (1#64).toNat = 1 := rfl
    rw [this]
    omega
  have hnat_and : d.toNat &&& (d.toNat - 1) = 0 := by
    have h := congrArg BitVec.toNat hand
    rw [BitVec.toNat_and, hsub_nat] at h
    exact h
  obtain ⟨k, hk⟩ := (nat_land_sub_one_eq_zero_iff_pow2 d.toNat hd_pos).mp hnat_and
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_umod, hsub_nat, hk]
  exact Nat.and_two_pow_sub_one_eq_mod n.toNat k

/-- Full exactness of the runtime power-of-2 dynamic unsigned remainder fast path. -/
theorem dynUremFastPath_exact (n d : BitVec 64) :
    dynUremFastPath n d = n % d := by
  unfold dynUremFastPath
  by_cases h : isPow2U64 d = true
  · simp [h, bv64_pow2_urem_eq_and_mask n d h]
  · simp [h]

/-! ### Single-Compare Signed Bounds Check Folding (`0 ≤ i ∧ i < len ↔ u64(i) < u64(len)`) -/

/-- Exact equivalence between two-comparison signed bounds check and single unsigned compare
    for 64-bit signed integers when `0 ≤ len`. -/
theorem bounds_single_compare_iff_int64 (i len : Int64) (hlen : (0 : Int64) ≤ len) :
    ((0 : Int64) ≤ i ∧ i < len) ↔ i.toUInt64 < len.toUInt64 := by
  rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, UInt64.lt_iff_toNat_lt]
  rw [Int64.le_iff_toInt_le] at hlen
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0] at hlen ⊢
  change (0 ≤ i.toBitVec.toInt ∧ i.toBitVec.toInt < len.toBitVec.toInt) ↔
    i.toBitVec.toNat < len.toBitVec.toNat
  change 0 ≤ len.toBitVec.toInt at hlen
  rw [BitVec.toInt_eq_toNat_cond] at hlen
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have hi_lt := i.toBitVec.isLt
  have hl_lt := len.toBitVec.isLt
  split at hlen
  · split <;> omega
  · omega

/-! ============================================================================
    Part 4: BigInt Guard Stripping on Bounded Ranges
            (`safe_i62`, Interval Abstract Interpretation, & Loop IV Invariants)
    ============================================================================ -/

/-- Exact 64-bit signed & `safe_i62` constants matching `ir_opt_bigint_elim_facts.zed`. -/
def I64_MIN      : Int := -(2 ^ 63 : Int)
def I64_MAX      : Int := (2 ^ 63 : Int) - 1
def SAFE_I62_MIN : Int := -(2 ^ 61 : Int)
def SAFE_I62_MAX : Int := (2 ^ 61 : Int) - 1
def U31_MAX      : Int := (2 ^ 31 : Int) - 1
def U32_MAX      : Int := (2 ^ 32 : Int) - 1
def U32_MASK64   : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)

/-- Predicate: mathematical integer `z` fits in signed 64-bit two's complement. -/
def fitsI64 (z : Int) : Prop := I64_MIN ≤ z ∧ z ≤ I64_MAX

/-- Predicate: mathematical integer `z` lies in the `safe_i62` band `[-2^61, 2^61 - 1]`. -/
def inSafeI62 (z : Int) : Prop := SAFE_I62_MIN ≤ z ∧ z ≤ SAFE_I62_MAX

/-- Decidable check for `fitsI64`. -/
def fitsI64Bool (z : Int) : Bool := decide (I64_MIN ≤ z) && decide (z ≤ I64_MAX)

theorem fitsI64Bool_eq_true_iff (z : Int) : fitsI64Bool z = true ↔ fitsI64 z := by
  simp [fitsI64Bool, fitsI64]

theorem safe_i62_implies_fits_i64 {z : Int} (h : inSafeI62 z) : fitsI64 z := by
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX at h
  unfold fitsI64 I64_MIN I64_MAX
  omega

theorem safe_i62_add_fits_i64 {a b : Int} (ha : inSafeI62 a) (hb : inSafeI62 b) :
    fitsI64 (a + b) := by
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX at ha hb
  unfold fitsI64 I64_MIN I64_MAX
  omega

theorem safe_i62_sub_fits_i64 {a b : Int} (ha : inSafeI62 a) (hb : inSafeI62 b) :
    fitsI64 (a - b) := by
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX at ha hb
  unfold fitsI64 I64_MIN I64_MAX
  omega

theorem u31_mul_fits_i64 {a b : Int}
    (ha : 0 ≤ a ∧ a ≤ U31_MAX) (hb : 0 ≤ b ∧ b ≤ U31_MAX) :
    fitsI64 (a * b) := by
  unfold U31_MAX at ha hb
  unfold fitsI64 I64_MIN I64_MAX
  have h1 : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  have h2 : a * b ≤ ((2 ^ 31 : Int) - 1) * ((2 ^ 31 : Int) - 1) := by
    have hmul1 : a * b ≤ ((2 ^ 31 : Int) - 1) * b :=
      Int.mul_le_mul_of_nonneg_right ha.2 hb.1
    have hmul2 : ((2 ^ 31 : Int) - 1) * b ≤ ((2 ^ 31 : Int) - 1) * ((2 ^ 31 : Int) - 1) :=
      Int.mul_le_mul_of_nonneg_left hb.2 (by omega)
    omega
  omega

/-- Exact two's-complement round-trip: `BitVec.ofInt 64 z` preserves `z` whenever `fitsI64 z`. -/
theorem bv64_ofInt_toInt_of_fitsI64 {z : Int} (hz : fitsI64 z) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold fitsI64 I64_MIN I64_MAX at hz
  rw [BitVec.toInt_ofInt]
  have hmod : z.bmod (2 ^ 64) = z := by
    rw [Int.bmod_eq_of_le_mul_two]
    · omega
    · omega
  exact hmod

/-- Bitmask narrowing (`x &&& 0xffffffff`) always lands in `[0, 2^32 - 1] ⊆ safe_i62`. -/
theorem bv64_and_u32_toInt_bounds (x : BitVec 64) :
    0 ≤ (x &&& U32_MASK64).toInt ∧ (x &&& U32_MASK64).toInt ≤ U32_MAX := by
  have hnat : (x &&& U32_MASK64).toNat ≤ 2 ^ 32 - 1 := by
    rw [BitVec.toNat_and]
    have hmask : U32_MASK64.toNat = 2 ^ 32 - 1 := by decide
    rw [hmask]
    exact Nat.and_le_right
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * (x &&& U32_MASK64).toNat < 2 ^ 64 := by omega
  simp only [hlt, ↓reduceIte]
  unfold U32_MAX
  omega

theorem bv64_and_u32_in_safe_i62 (x : BitVec 64) :
    inSafeI62 (x &&& U32_MASK64).toInt := by
  have h := bv64_and_u32_toInt_bounds x
  unfold U32_MAX at h
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
  omega

/-- Fast remainder output `[0, d - 1]` (from Part 3 Lemire/Barrett) for `1 ≤ d ≤ 2^61`
    always lands inside `safe_i62`, justifying downstream BigInt guard stripping! -/
theorem fastrem_output_in_safe_i62 {n d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ 61) :
    inSafeI62 ((n % d : Nat) : Int) := by
  have hlt : n % d < d := Nat.mod_lt n (by omega)
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
  omega

/-- Runtime integer value in Zed's hybrid tagged BigInt semantics:
    either an unboxed 64-bit word (`.small w`) or a heap-allocated arbitrary-precision `.bigint z`. -/
inductive RtVal where
  | small (w : BitVec 64)
  | bigint (z : Int)
  deriving DecidableEq, Repr

/-- Exact mathematical integer denoted by a runtime value. -/
def rtValToInt : RtVal → Int
  | .small w => w.toInt
  | .bigint z => z

/-- Checked constructor: keeps unboxed `.small` if `z` fits in `i64`, otherwise promotes to `.bigint`. -/
def mkChecked (z : Int) : RtVal :=
  if fitsI64Bool z then .small (BitVec.ofInt 64 z) else .bigint z

theorem mkChecked_eq_small_of_fits {z : Int} (hz : fitsI64 z) :
    mkChecked z = .small (BitVec.ofInt 64 z) := by
  unfold mkChecked
  have hb : fitsI64Bool z = true := (fitsI64Bool_eq_true_iff z).mpr hz
  simp [hb]

theorem rtValToInt_mkChecked (z : Int) : rtValToInt (mkChecked z) = z := by
  unfold mkChecked
  by_cases h : fitsI64Bool z = true
  · simp only [h, ↓reduceIte, rtValToInt]
    exact bv64_ofInt_toInt_of_fitsI64 ((fitsI64Bool_eq_true_iff z).mp h)
  · simp [h, rtValToInt]

/-- Checked BigInt arithmetic vs unchecked native 64-bit arithmetic. -/
def rtAddChecked (a b : RtVal) : RtVal := mkChecked (rtValToInt a + rtValToInt b)
def rtSubChecked (a b : RtVal) : RtVal := mkChecked (rtValToInt a - rtValToInt b)
def rtMulChecked (a b : RtVal) : RtVal := mkChecked (rtValToInt a * rtValToInt b)

def rtAddUnchecked (a b : RtVal) : RtVal :=
  match a, b with
  | .small wa, .small wb => .small (wa + wb)
  | _, _ => rtAddChecked a b

def rtSubUnchecked (a b : RtVal) : RtVal :=
  match a, b with
  | .small wa, .small wb => .small (wa - wb)
  | _, _ => rtSubChecked a b

def rtMulUnchecked (a b : RtVal) : RtVal :=
  match a, b with
  | .small wa, .small wb => .small (wa * wb)
  | _, _ => rtMulChecked a b

theorem bv64_add_eq_ofInt_of_fits (wa wb : BitVec 64) (h : fitsI64 (wa.toInt + wb.toInt)) :
    wa + wb = BitVec.ofInt 64 (wa.toInt + wb.toInt) := by
  apply BitVec.eq_of_toInt_eq
  rw [bv64_ofInt_toInt_of_fitsI64 h, BitVec.toInt_add]
  unfold fitsI64 I64_MIN I64_MAX at h
  rw [Int.bmod_eq_of_le_mul_two] <;> omega

theorem bv64_sub_eq_ofInt_of_fits (wa wb : BitVec 64) (h : fitsI64 (wa.toInt - wb.toInt)) :
    wa - wb = BitVec.ofInt 64 (wa.toInt - wb.toInt) := by
  apply BitVec.eq_of_toInt_eq
  rw [bv64_ofInt_toInt_of_fitsI64 h, BitVec.toInt_sub]
  unfold fitsI64 I64_MIN I64_MAX at h
  rw [Int.bmod_eq_of_le_mul_two] <;> omega

theorem bv64_mul_eq_ofInt_of_fits (wa wb : BitVec 64) (h : fitsI64 (wa.toInt * wb.toInt)) :
    wa * wb = BitVec.ofInt 64 (wa.toInt * wb.toInt) := by
  apply BitVec.eq_of_toInt_eq
  rw [bv64_ofInt_toInt_of_fitsI64 h, BitVec.toInt_mul]
  unfold fitsI64 I64_MIN I64_MAX at h
  rw [Int.bmod_eq_of_le_mul_two] <;> omega

theorem rtAddChecked_eq_unchecked_of_fits (wa wb : BitVec 64)
    (h : fitsI64 (wa.toInt + wb.toInt)) :
    rtAddChecked (.small wa) (.small wb) = rtAddUnchecked (.small wa) (.small wb) := by
  simp only [rtAddChecked, rtAddUnchecked, rtValToInt]
  rw [mkChecked_eq_small_of_fits h, bv64_add_eq_ofInt_of_fits wa wb h]

theorem rtSubChecked_eq_unchecked_of_fits (wa wb : BitVec 64)
    (h : fitsI64 (wa.toInt - wb.toInt)) :
    rtSubChecked (.small wa) (.small wb) = rtSubUnchecked (.small wa) (.small wb) := by
  simp only [rtSubChecked, rtSubUnchecked, rtValToInt]
  rw [mkChecked_eq_small_of_fits h, bv64_sub_eq_ofInt_of_fits wa wb h]

theorem rtMulChecked_eq_unchecked_of_fits (wa wb : BitVec 64)
    (h : fitsI64 (wa.toInt * wb.toInt)) :
    rtMulChecked (.small wa) (.small wb) = rtMulUnchecked (.small wa) (.small wb) := by
  simp only [rtMulChecked, rtMulUnchecked, rtValToInt]
  rw [mkChecked_eq_small_of_fits h, bv64_mul_eq_ofInt_of_fits wa wb h]

/-- Abstract range domain for `ir_opt_bigint_elim`:
    - `interval lo hi` means the runtime value is `.small w` with `lo ≤ w.toInt ≤ hi` and `fitsI64` for `[lo, hi]`.
    - `nonBi` means the runtime value is guaranteed `.small _` (no BigInt heap tag).
    - `top` represents any `RtVal` (possibly `.bigint`). -/
inductive AbsRange where
  | interval (lo hi : Int)
  | nonBi
  | top
  deriving DecidableEq, Repr

/-- Concretization / soundness relation `AbsSat r v`. -/
def AbsSat (r : AbsRange) (v : RtVal) : Prop :=
  match r with
  | .top => True
  | .nonBi => ∃ w : BitVec 64, v = .small w
  | .interval lo hi => ∃ w : BitVec 64, v = .small w ∧ lo ≤ w.toInt ∧ w.toInt ≤ hi

/-- Abstract transfer functions for checked integer operations. -/
def absAdd (a b : AbsRange) : AbsRange :=
  match a, b with
  | .interval lo1 hi1, .interval lo2 hi2 =>
      if fitsI64Bool (lo1 + lo2) && fitsI64Bool (hi1 + hi2) then
        .interval (lo1 + lo2) (hi1 + hi2)
      else .top
  | _, _ => .top

def absSub (a b : AbsRange) : AbsRange :=
  match a, b with
  | .interval lo1 hi1, .interval lo2 hi2 =>
      if fitsI64Bool (lo1 - hi2) && fitsI64Bool (hi1 - lo2) then
        .interval (lo1 - hi2) (hi1 - lo2)
      else .top
  | _, _ => .top

def absMulNonneg (a b : AbsRange) : AbsRange :=
  match a, b with
  | .interval lo1 hi1, .interval lo2 hi2 =>
      if decide (0 ≤ lo1) && decide (0 ≤ lo2) && fitsI64Bool (hi1 * hi2) then
        .interval (lo1 * lo2) (hi1 * hi2)
      else .top
  | _, _ => .top

theorem absAdd_sound {a b : AbsRange} {va vb : RtVal}
    (ha : AbsSat a va) (hb : AbsSat b vb) :
    AbsSat (absAdd a b) (rtAddChecked va vb) := by
  cases a with
  | top => trivial
  | nonBi => trivial
  | interval lo1 hi1 =>
    cases b with
    | top => trivial
    | nonBi => trivial
    | interval lo2 hi2 =>
      rcases ha with ⟨wa, rfl, hlo1, hhi1⟩
      rcases hb with ⟨wb, rfl, hlo2, hhi2⟩
      unfold absAdd
      by_cases hfit : (fitsI64Bool (lo1 + lo2) && fitsI64Bool (hi1 + hi2)) = true
      · simp only [hfit, ↓reduceIte]
        simp only [Bool.and_eq_true, fitsI64Bool_eq_true_iff] at hfit
        have hsum : fitsI64 (wa.toInt + wb.toInt) := by
          unfold fitsI64 at hfit ⊢; omega
        refine ⟨wa + wb, ?_, ?_, ?_⟩
        · rw [rtAddChecked_eq_unchecked_of_fits wa wb hsum]; rfl
        · rw [bv64_add_eq_ofInt_of_fits wa wb hsum, bv64_ofInt_toInt_of_fitsI64 hsum]; omega
        · rw [bv64_add_eq_ofInt_of_fits wa wb hsum, bv64_ofInt_toInt_of_fitsI64 hsum]; omega
      · simp [hfit, AbsSat]

theorem absSub_sound {a b : AbsRange} {va vb : RtVal}
    (ha : AbsSat a va) (hb : AbsSat b vb) :
    AbsSat (absSub a b) (rtSubChecked va vb) := by
  cases a with
  | top => trivial
  | nonBi => trivial
  | interval lo1 hi1 =>
    cases b with
    | top => trivial
    | nonBi => trivial
    | interval lo2 hi2 =>
      rcases ha with ⟨wa, rfl, hlo1, hhi1⟩
      rcases hb with ⟨wb, rfl, hlo2, hhi2⟩
      unfold absSub
      by_cases hfit : (fitsI64Bool (lo1 - hi2) && fitsI64Bool (hi1 - lo2)) = true
      · simp only [hfit, ↓reduceIte]
        simp only [Bool.and_eq_true, fitsI64Bool_eq_true_iff] at hfit
        have hdiff : fitsI64 (wa.toInt - wb.toInt) := by
          unfold fitsI64 at hfit ⊢; omega
        refine ⟨wa - wb, ?_, ?_, ?_⟩
        · rw [rtSubChecked_eq_unchecked_of_fits wa wb hdiff]; rfl
        · rw [bv64_sub_eq_ofInt_of_fits wa wb hdiff, bv64_ofInt_toInt_of_fitsI64 hdiff]; omega
        · rw [bv64_sub_eq_ofInt_of_fits wa wb hdiff, bv64_ofInt_toInt_of_fitsI64 hdiff]; omega
      · simp [hfit, AbsSat]

theorem absMulNonneg_sound {a b : AbsRange} {va vb : RtVal}
    (ha : AbsSat a va) (hb : AbsSat b vb) :
    AbsSat (absMulNonneg a b) (rtMulChecked va vb) := by
  cases a with
  | top => trivial
  | nonBi => trivial
  | interval lo1 hi1 =>
    cases b with
    | top => trivial
    | nonBi => trivial
    | interval lo2 hi2 =>
      rcases ha with ⟨wa, rfl, hlo1, hhi1⟩
      rcases hb with ⟨wb, rfl, hlo2, hhi2⟩
      unfold absMulNonneg
      by_cases hfit : (decide (0 ≤ lo1) && decide (0 ≤ lo2) && fitsI64Bool (hi1 * hi2)) = true
      · simp only [hfit, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, fitsI64Bool_eq_true_iff] at hfit
        obtain ⟨⟨h01, h02⟩, hhi_fit⟩ := hfit
        have hmul_lo : lo1 * lo2 ≤ wa.toInt * wb.toInt := by
          have h1 : lo1 * lo2 ≤ wa.toInt * lo2 := Int.mul_le_mul_of_nonneg_right hlo1 h02
          have h2 : wa.toInt * lo2 ≤ wa.toInt * wb.toInt :=
            Int.mul_le_mul_of_nonneg_left hlo2 (by omega)
          omega
        have hmul_hi : wa.toInt * wb.toInt ≤ hi1 * hi2 := by
          have h1 : wa.toInt * wb.toInt ≤ hi1 * wb.toInt :=
            Int.mul_le_mul_of_nonneg_right hhi1 (by omega)
          have h2 : hi1 * wb.toInt ≤ hi1 * hi2 :=
            Int.mul_le_mul_of_nonneg_left hhi2 (by omega)
          omega
        have h0prod : 0 ≤ wa.toInt * wb.toInt := Int.mul_nonneg (by omega) (by omega)
        have hprod_fit : fitsI64 (wa.toInt * wb.toInt) := by
          unfold fitsI64 I64_MIN I64_MAX at hhi_fit ⊢
          omega
        refine ⟨wa * wb, ?_, ?_, ?_⟩
        · rw [rtMulChecked_eq_unchecked_of_fits wa wb hprod_fit]; rfl
        · rw [bv64_mul_eq_ofInt_of_fits wa wb hprod_fit, bv64_ofInt_toInt_of_fitsI64 hprod_fit]
          exact hmul_lo
        · rw [bv64_mul_eq_ofInt_of_fits wa wb hprod_fit, bv64_ofInt_toInt_of_fitsI64 hprod_fit]
          exact hmul_hi
      · simp [hfit, AbsSat]

/-- Dominator branch-guard narrowing (`if x < bound` / `if x ≤ bound`) on intervals. -/
def narrowLtConst (r : AbsRange) (bound : Int) : AbsRange :=
  match r with
  | .interval lo hi => .interval lo (min hi (bound - 1))
  | other => other

theorem narrowLtConst_sound {r : AbsRange} {v : RtVal} {bound : Int}
    (hsat : AbsSat r v) (hlt : rtValToInt v < bound) :
    AbsSat (narrowLtConst r bound) v := by
  cases r with
  | top => trivial
  | nonBi => exact hsat
  | interval lo hi =>
    rcases hsat with ⟨w, rfl, hlo, hhi⟩
    refine ⟨w, rfl, hlo, ?_⟩
    simp [rtValToInt] at hlt
    omega

/-- Bounded upward loop induction-variable invariant (`ir_opt_int_range_loops.zed`):
    starting at `init ∈ [0, limit]` with step `0 < step ≤ stepCap` and guard `i < limit`,
    if `limit + stepCap ≤ SAFE_I62_MAX`, then every step `i + step` stays in `safe_i62`
    and never overflows `i64`. -/
structure BoundedUpIv where
  init    : Int
  limit   : Int
  step    : Int
  stepCap : Int
  hInitLo : 0 ≤ init
  hInitHi : init ≤ limit
  hStepLo : 0 < step
  hStepHi : step ≤ stepCap
  hBound  : limit + stepCap ≤ SAFE_I62_MAX

theorem boundedUpIv_step_in_safe_i62 (iv : BoundedUpIv) (i : Int)
    (hiLo : 0 ≤ i) (hiLt : i < iv.limit) :
    inSafeI62 (i + iv.step) ∧ fitsI64 (i + iv.step) := by
  have hsafe : inSafeI62 (i + iv.step) := by
    unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
    have := iv.hStepLo
    have := iv.hStepHi
    have := iv.hBound
    unfold SAFE_I62_MAX at this
    omega
  exact ⟨hsafe, safe_i62_implies_fits_i64 hsafe⟩

/-- Structured BigInt-IR statement with checked vs unchecked arithmetic and RC guards
    (`s1_int_dup` / `s1_int_drop`). -/
inductive BiStmt where
  | addChecked   (dst a b : RegId)
  | addUnchecked (dst a b : RegId)
  | subChecked   (dst a b : RegId)
  | subUnchecked (dst a b : RegId)
  | mulChecked   (dst a b : RegId)
  | mulUnchecked (dst a b : RegId)
  | andU32       (dst a : RegId)
  | rcGuard      (r : RegId) -- increments RC counter iff `env r` is `.bigint`
  | nop
  deriving DecidableEq, Repr

/-- Runtime state for BigInt IR execution: value map + BigInt RC event counter. -/
structure BiState where
  env     : RegId → RtVal
  rcCalls : Nat

def updateBiEnv (env : RegId → RtVal) (r : RegId) (v : RtVal) : RegId → RtVal :=
  fun k => if k = r then v else env k

/-- Single-statement operational semantics of BigInt IR. -/
def evalBiStmt (st : BiState) (s : BiStmt) : BiState :=
  match s with
  | .addChecked d a b   => { st with env := updateBiEnv st.env d (rtAddChecked (st.env a) (st.env b)) }
  | .addUnchecked d a b => { st with env := updateBiEnv st.env d (rtAddUnchecked (st.env a) (st.env b)) }
  | .subChecked d a b   => { st with env := updateBiEnv st.env d (rtSubChecked (st.env a) (st.env b)) }
  | .subUnchecked d a b => { st with env := updateBiEnv st.env d (rtSubUnchecked (st.env a) (st.env b)) }
  | .mulChecked d a b   => { st with env := updateBiEnv st.env d (rtMulChecked (st.env a) (st.env b)) }
  | .mulUnchecked d a b => { st with env := updateBiEnv st.env d (rtMulUnchecked (st.env a) (st.env b)) }
  | .andU32 d a         =>
      let v := match st.env a with
               | .small w => .small (w &&& U32_MASK64)
               | .bigint z => .small (BitVec.ofInt 64 z &&& U32_MASK64)
      { st with env := updateBiEnv st.env d v }
  | .rcGuard r          =>
      match st.env r with
      | .small _  => st
      | .bigint _ => { st with rcCalls := st.rcCalls + 1 }
  | .nop                => st

/-- Multi-statement BigInt IR program evaluation. -/
def evalBiProg (st : BiState) : List BiStmt → BiState
  | [] => st
  | s :: rest => evalBiProg (evalBiStmt st s) rest

/-- Abstract environment satisfaction. -/
def EnvSat (aenv : RegId → AbsRange) (env : RegId → RtVal) : Prop :=
  ∀ r, AbsSat (aenv r) (env r)

def updateAbsEnv (aenv : RegId → AbsRange) (r : RegId) (a : AbsRange) : RegId → AbsRange :=
  fun k => if k = r then a else aenv k

/-- Predicate: abstract range guarantees an unboxed `.small` value (safe to strip `rcGuard`). -/
def absIsNonBi : AbsRange → Bool
  | .interval _ _ => true
  | .nonBi        => true
  | .top          => false

theorem absIsNonBi_implies_small {a : AbsRange} {v : RtVal}
    (hsat : AbsSat a v) (hnb : absIsNonBi a = true) :
    ∃ w : BitVec 64, v = .small w := by
  cases a with
  | interval lo hi =>
      rcases hsat with ⟨w, hw, _, _⟩
      exact ⟨w, hw⟩
  | nonBi => exact hsat
  | top => simp [absIsNonBi] at hnb

/-- Decidable check whether `a + b` is provably overflow-free on `i64`. -/
def absAddSafe (a b : AbsRange) : Bool :=
  match a, b with
  | .interval lo1 hi1, .interval lo2 hi2 =>
      fitsI64Bool (lo1 + lo2) && fitsI64Bool (hi1 + hi2)
  | _, _ => false

def absSubSafe (a b : AbsRange) : Bool :=
  match a, b with
  | .interval lo1 hi1, .interval lo2 hi2 =>
      fitsI64Bool (lo1 - hi2) && fitsI64Bool (hi1 - lo2)
  | _, _ => false

def absMulNonnegSafe (a b : AbsRange) : Bool :=
  match a, b with
  | .interval lo1 hi1, .interval lo2 hi2 =>
      decide (0 ≤ lo1) && decide (0 ≤ lo2) && fitsI64Bool (hi1 * hi2)
  | _, _ => false

/-- Single-statement abstract transfer + BigInt guard-stripping rewrite pass
    (respecting `isCryptoSafe`: when `isCryptoSafe = true`, leaves every statement verbatim!). -/
def stripBiStmt (isCryptoSafe : Bool) (aenv : RegId → AbsRange) (s : BiStmt) :
    BiStmt × (RegId → AbsRange) :=
  let aenv' := match s with
    | .addChecked d a b   => updateAbsEnv aenv d (absAdd (aenv a) (aenv b))
    | .addUnchecked d a b => updateAbsEnv aenv d (absAdd (aenv a) (aenv b))
    | .subChecked d a b   => updateAbsEnv aenv d (absSub (aenv a) (aenv b))
    | .subUnchecked d a b => updateAbsEnv aenv d (absSub (aenv a) (aenv b))
    | .mulChecked d a b   => updateAbsEnv aenv d (absMulNonneg (aenv a) (aenv b))
    | .mulUnchecked d a b => updateAbsEnv aenv d (absMulNonneg (aenv a) (aenv b))
    | .andU32 d _         => updateAbsEnv aenv d (.interval 0 U32_MAX)
    | .rcGuard _          => aenv
    | .nop                => aenv
  let s' :=
    if isCryptoSafe then s
    else match s with
    | .addChecked d a b =>
        if absAddSafe (aenv a) (aenv b) then .addUnchecked d a b else s
    | .subChecked d a b =>
        if absSubSafe (aenv a) (aenv b) then .subUnchecked d a b else s
    | .mulChecked d a b =>
        if absMulNonnegSafe (aenv a) (aenv b) then .mulUnchecked d a b else s
    | .rcGuard r =>
        if absIsNonBi (aenv r) then .nop else s
    | other => other
  (s', aenv')

/-- Program-level BigInt guard-stripping pass. -/
def stripBiProg (isCryptoSafe : Bool) (aenv : RegId → AbsRange) :
    List BiStmt → List BiStmt
  | [] => []
  | s :: rest =>
      let (s', aenv') := stripBiStmt isCryptoSafe aenv s
      s' :: stripBiProg isCryptoSafe aenv' rest

/-- Single-statement soundness: `stripBiStmt` preserves exact runtime state (`BiState`)
    and maintains `EnvSat`. -/
theorem stripBiStmt_sound (isCryptoSafe : Bool) (aenv : RegId → AbsRange)
    (st : BiState) (s : BiStmt) (hsat : EnvSat aenv st.env) :
    let res := stripBiStmt isCryptoSafe aenv s
    evalBiStmt st res.1 = evalBiStmt st s ∧ EnvSat res.2 (evalBiStmt st s).env := by
  dsimp only [stripBiStmt]
  have hEnvPost : EnvSat (match s with
      | .addChecked d a b   => updateAbsEnv aenv d (absAdd (aenv a) (aenv b))
      | .addUnchecked d a b => updateAbsEnv aenv d (absAdd (aenv a) (aenv b))
      | .subChecked d a b   => updateAbsEnv aenv d (absSub (aenv a) (aenv b))
      | .subUnchecked d a b => updateAbsEnv aenv d (absSub (aenv a) (aenv b))
      | .mulChecked d a b   => updateAbsEnv aenv d (absMulNonneg (aenv a) (aenv b))
      | .mulUnchecked d a b => updateAbsEnv aenv d (absMulNonneg (aenv a) (aenv b))
      | .andU32 d _         => updateAbsEnv aenv d (.interval 0 U32_MAX)
      | .rcGuard _          => aenv
      | .nop                => aenv) (evalBiStmt st s).env := by
    cases s with
    | addChecked d a b =>
        intro r; simp only [evalBiStmt, updateAbsEnv, updateBiEnv]
        by_cases hr : r = d
        · subst hr; simp only [↓reduceIte]; exact absAdd_sound (hsat a) (hsat b)
        · simp only [hr, ↓reduceIte]; exact hsat r
    | addUnchecked d a b =>
        intro r; simp only [evalBiStmt, updateAbsEnv, updateBiEnv]
        by_cases hr : r = d
        · subst hr; simp only [↓reduceIte]
          cases ha : aenv a with
          | top => trivial
          | nonBi => trivial
          | interval lo1 hi1 =>
            cases hb : aenv b with
            | top => trivial
            | nonBi => trivial
            | interval lo2 hi2 =>
              have hsa := hsat a; rw [ha] at hsa
              have hsb := hsat b; rw [hb] at hsb
              rcases hsa with ⟨wa, hwa, hlo1, hhi1⟩
              rcases hsb with ⟨wb, hwb, hlo2, hhi2⟩
              unfold absAdd
              by_cases hfit : (fitsI64Bool (lo1 + lo2) && fitsI64Bool (hi1 + hi2)) = true
              · simp only [hfit, ↓reduceIte]
                simp only [Bool.and_eq_true, fitsI64Bool_eq_true_iff] at hfit
                have hsum : fitsI64 (wa.toInt + wb.toInt) := by
                  unfold fitsI64 at hfit ⊢; omega
                rw [hwa, hwb]
                refine ⟨wa + wb, rfl, ?_, ?_⟩
                · rw [bv64_add_eq_ofInt_of_fits wa wb hsum, bv64_ofInt_toInt_of_fitsI64 hsum]; omega
                · rw [bv64_add_eq_ofInt_of_fits wa wb hsum, bv64_ofInt_toInt_of_fitsI64 hsum]; omega
              · simp [hfit, AbsSat]
        · simp only [hr, ↓reduceIte]; exact hsat r
    | subChecked d a b =>
        intro r; simp only [evalBiStmt, updateAbsEnv, updateBiEnv]
        by_cases hr : r = d
        · subst hr; simp only [↓reduceIte]; exact absSub_sound (hsat a) (hsat b)
        · simp only [hr, ↓reduceIte]; exact hsat r
    | subUnchecked d a b =>
        intro r; simp only [evalBiStmt, updateAbsEnv, updateBiEnv]
        by_cases hr : r = d
        · subst hr; simp only [↓reduceIte]
          cases ha : aenv a with
          | top => trivial
          | nonBi => trivial
          | interval lo1 hi1 =>
            cases hb : aenv b with
            | top => trivial
            | nonBi => trivial
            | interval lo2 hi2 =>
              have hsa := hsat a; rw [ha] at hsa
              have hsb := hsat b; rw [hb] at hsb
              rcases hsa with ⟨wa, hwa, hlo1, hhi1⟩
              rcases hsb with ⟨wb, hwb, hlo2, hhi2⟩
              unfold absSub
              by_cases hfit : (fitsI64Bool (lo1 - hi2) && fitsI64Bool (hi1 - lo2)) = true
              · simp only [hfit, ↓reduceIte]
                simp only [Bool.and_eq_true, fitsI64Bool_eq_true_iff] at hfit
                have hdiff : fitsI64 (wa.toInt - wb.toInt) := by
                  unfold fitsI64 at hfit ⊢; omega
                rw [hwa, hwb]
                refine ⟨wa - wb, rfl, ?_, ?_⟩
                · rw [bv64_sub_eq_ofInt_of_fits wa wb hdiff, bv64_ofInt_toInt_of_fitsI64 hdiff]; omega
                · rw [bv64_sub_eq_ofInt_of_fits wa wb hdiff, bv64_ofInt_toInt_of_fitsI64 hdiff]; omega
              · simp [hfit, AbsSat]
        · simp only [hr, ↓reduceIte]; exact hsat r
    | mulChecked d a b =>
        intro r; simp only [evalBiStmt, updateAbsEnv, updateBiEnv]
        by_cases hr : r = d
        · subst hr; simp only [↓reduceIte]; exact absMulNonneg_sound (hsat a) (hsat b)
        · simp only [hr, ↓reduceIte]; exact hsat r
    | mulUnchecked d a b =>
        intro r; simp only [evalBiStmt, updateAbsEnv, updateBiEnv]
        by_cases hr : r = d
        · subst hr; simp only [↓reduceIte]
          cases ha : aenv a with
          | top => trivial
          | nonBi => trivial
          | interval lo1 hi1 =>
            cases hb : aenv b with
            | top => trivial
            | nonBi => trivial
            | interval lo2 hi2 =>
              have hsa := hsat a; rw [ha] at hsa
              have hsb := hsat b; rw [hb] at hsb
              rcases hsa with ⟨wa, hwa, hlo1, hhi1⟩
              rcases hsb with ⟨wb, hwb, hlo2, hhi2⟩
              unfold absMulNonneg
              by_cases hfit : (decide (0 ≤ lo1) && decide (0 ≤ lo2) && fitsI64Bool (hi1 * hi2)) = true
              · simp only [hfit, ↓reduceIte]
                simp only [Bool.and_eq_true, decide_eq_true_eq, fitsI64Bool_eq_true_iff] at hfit
                obtain ⟨⟨h01, h02⟩, hhi_fit⟩ := hfit
                have hmul_lo : lo1 * lo2 ≤ wa.toInt * wb.toInt := by
                  have h1 := Int.mul_le_mul_of_nonneg_right hlo1 h02
                  have h2 := Int.mul_le_mul_of_nonneg_left hlo2 (by omega : 0 ≤ wa.toInt)
                  omega
                have hmul_hi : wa.toInt * wb.toInt ≤ hi1 * hi2 := by
                  have h1 := Int.mul_le_mul_of_nonneg_right hhi1 (by omega : 0 ≤ wb.toInt)
                  have h2 := Int.mul_le_mul_of_nonneg_left hhi2 (by omega : 0 ≤ hi1)
                  omega
                have h0prod : 0 ≤ wa.toInt * wb.toInt := Int.mul_nonneg (by omega) (by omega)
                have hprod_fit : fitsI64 (wa.toInt * wb.toInt) := by
                  unfold fitsI64 I64_MIN I64_MAX at hhi_fit ⊢; omega
                rw [hwa, hwb]
                refine ⟨wa * wb, rfl, ?_, ?_⟩
                · rw [bv64_mul_eq_ofInt_of_fits wa wb hprod_fit, bv64_ofInt_toInt_of_fitsI64 hprod_fit]
                  exact hmul_lo
                · rw [bv64_mul_eq_ofInt_of_fits wa wb hprod_fit, bv64_ofInt_toInt_of_fitsI64 hprod_fit]
                  exact hmul_hi
              · simp [hfit, AbsSat]
        · simp only [hr, ↓reduceIte]; exact hsat r
    | andU32 d a =>
        intro r; simp only [evalBiStmt, updateAbsEnv, updateBiEnv]
        by_cases hr : r = d
        · subst hr; simp only [↓reduceIte]
          cases st.env a with
          | small w =>
              have hb := bv64_and_u32_toInt_bounds w
              exact ⟨w &&& U32_MASK64, rfl, hb.1, hb.2⟩
          | bigint z =>
              have hb := bv64_and_u32_toInt_bounds (BitVec.ofInt 64 z)
              exact ⟨BitVec.ofInt 64 z &&& U32_MASK64, rfl, hb.1, hb.2⟩
        · simp only [hr, ↓reduceIte]; exact hsat r
    | rcGuard r =>
        intro k; simp only [evalBiStmt]
        cases st.env r <;> exact hsat k
    | nop => exact hsat
  refine ⟨?_, hEnvPost⟩
  by_cases hcs : isCryptoSafe = true
  · simp [hcs]
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
    cases s with
    | addChecked d a b =>
        by_cases hsafe : absAddSafe (aenv a) (aenv b) = true
        · simp only [hsafe, ↓reduceIte, evalBiStmt]
          cases ha : aenv a <;> cases hb : aenv b <;> simp [absAddSafe, ha, hb] at hsafe
          rename_i lo1 hi1 lo2 hi2
          have hsa := hsat a; rw [ha] at hsa
          have hsb := hsat b; rw [hb] at hsb
          rcases hsa with ⟨wa, hwa, hlo1, hhi1⟩
          rcases hsb with ⟨wb, hwb, hlo2, hhi2⟩
          rw [fitsI64Bool_eq_true_iff, fitsI64Bool_eq_true_iff] at hsafe
          have hfit : fitsI64 (wa.toInt + wb.toInt) := by
            unfold fitsI64 at hsafe ⊢; omega
          rw [hwa, hwb, rtAddChecked_eq_unchecked_of_fits wa wb hfit]
        · simp [hsafe]
    | subChecked d a b =>
        by_cases hsafe : absSubSafe (aenv a) (aenv b) = true
        · simp only [hsafe, ↓reduceIte, evalBiStmt]
          cases ha : aenv a <;> cases hb : aenv b <;> simp [absSubSafe, ha, hb] at hsafe
          rename_i lo1 hi1 lo2 hi2
          have hsa := hsat a; rw [ha] at hsa
          have hsb := hsat b; rw [hb] at hsb
          rcases hsa with ⟨wa, hwa, hlo1, hhi1⟩
          rcases hsb with ⟨wb, hwb, hlo2, hhi2⟩
          rw [fitsI64Bool_eq_true_iff, fitsI64Bool_eq_true_iff] at hsafe
          have hfit : fitsI64 (wa.toInt - wb.toInt) := by
            unfold fitsI64 at hsafe ⊢; omega
          rw [hwa, hwb, rtSubChecked_eq_unchecked_of_fits wa wb hfit]
        · simp [hsafe]
    | mulChecked d a b =>
        by_cases hsafe : absMulNonnegSafe (aenv a) (aenv b) = true
        · simp only [hsafe, ↓reduceIte, evalBiStmt]
          cases ha : aenv a <;> cases hb : aenv b <;> simp [absMulNonnegSafe, ha, hb] at hsafe
          rename_i lo1 hi1 lo2 hi2
          have hsa := hsat a; rw [ha] at hsa
          have hsb := hsat b; rw [hb] at hsb
          rcases hsa with ⟨wa, hwa, hlo1, hhi1⟩
          rcases hsb with ⟨wb, hwb, hlo2, hhi2⟩
          rw [fitsI64Bool_eq_true_iff] at hsafe
          obtain ⟨⟨h01, h02⟩, hhi_fit⟩ := hsafe
          have hmul_hi : wa.toInt * wb.toInt ≤ hi1 * hi2 := by
            have h1 := Int.mul_le_mul_of_nonneg_right hhi1 (by omega : 0 ≤ wb.toInt)
            have h2 := Int.mul_le_mul_of_nonneg_left hhi2 (by omega : 0 ≤ hi1)
            omega
          have h0prod : 0 ≤ wa.toInt * wb.toInt := Int.mul_nonneg (by omega) (by omega)
          have hfit : fitsI64 (wa.toInt * wb.toInt) := by
            unfold fitsI64 I64_MIN I64_MAX at hhi_fit ⊢; omega
          rw [hwa, hwb, rtMulChecked_eq_unchecked_of_fits wa wb hfit]
        · simp [hsafe]
    | rcGuard r =>
        by_cases hnb : absIsNonBi (aenv r) = true
        · simp only [hnb, ↓reduceIte, evalBiStmt]
          obtain ⟨w, hw⟩ := absIsNonBi_implies_small (hsat r) hnb
          simp [hw]
        · simp [hnb]
    | addUnchecked _ _ _ => rfl
    | subUnchecked _ _ _ => rfl
    | mulUnchecked _ _ _ => rfl
    | andU32 _ _ => rfl
    | nop => rfl

/-- End-to-end soundness of `stripBiProg`: exact state equivalence across arbitrary
    straight-line BigInt IR programs. -/
theorem stripBiProg_sound (isCryptoSafe : Bool) (aenv : RegId → AbsRange)
    (prog : List BiStmt) (st : BiState) (hsat : EnvSat aenv st.env) :
    evalBiProg st (stripBiProg isCryptoSafe aenv prog) = evalBiProg st prog := by
  induction prog generalizing aenv st with
  | nil => rfl
  | cons s rest ih =>
      simp only [stripBiProg, evalBiProg]
      have hstep := stripBiStmt_sound isCryptoSafe aenv st s hsat
      rw [hstep.1]
      exact ih (stripBiStmt isCryptoSafe aenv s).2 (evalBiStmt st s) hstep.2

/-- `@cryptosafe` preservation: when `isCryptoSafe = true`, `stripBiProg` is the exact
    syntactic identity (no BigInt guards or RC checks are stripped). -/
theorem stripBiProg_cryptosafe_id (aenv : RegId → AbsRange) (prog : List BiStmt) :
    stripBiProg true aenv prog = prog := by
  induction prog generalizing aenv with
  | nil => rfl
  | cons s rest ih =>
      simp only [stripBiProg, stripBiStmt, ↓reduceIte]
      exact congrArg (s :: ·) (ih _)

/-! ============================================================================
    Part 5: Clever x86-64 Branch & Rotate Lowering
            (`ROL` / BMI2 `RORX`, 32-Bit Zero-Extension, BMI1, & `CMOVcc` If-Conversion)
    ============================================================================ -/

/-- Complementary masked shift count `(w - k % w) % w`. -/
def compShift (w k : Nat) : Nat :=
  (w - k % w) % w

/-- Masked left-rotate idiom via bitwise OR:
    `(x <<< (k % w)) ||| (x >>> ((w - k % w) % w))`. -/
def maskedRolOr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< (k % w)) ||| (x >>> compShift w k)

/-- Masked left-rotate idiom via bitwise XOR:
    `(x <<< (k % w)) ^^^ (x >>> ((w - k % w) % w))`. -/
def maskedRolXor {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< (k % w)) ^^^ (x >>> compShift w k)

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) (j : Nat) (hge : w ≤ j) :
    x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hge))

/-- Bit-exact equivalence for all positive bit widths `w > 0` and all shift counts `k`:
    the masked shift-or idiom equals `BitVec.rotateLeft x k`. -/
theorem maskedRolOr_eq_rotateLeft {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    maskedRolOr x k = BitVec.rotateLeft x k := by
  unfold maskedRolOr compShift
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_rotateLeft]
  have hkm : k % w < w := Nat.mod_lt k hw
  by_cases h0 : k % w = 0
  · simp [h0, hi]
  · have hcomp : (w - k % w) % w = w - k % w := Nat.mod_eq_of_lt (by omega)
    rw [hcomp]
    by_cases hlt : i < k % w
    · simp [hi, hlt]
    · have hsum_ge : w ≤ w - k % w + i := by omega
      have hmsb : x.getLsbD (w - k % w + i) = false := bv_getLsbD_of_ge x _ hsum_ge
      simp [hi, hlt, hmsb]

/-- Bit-exact equivalence between `BitVec.rotateLeft x k` and
    `BitVec.rotateRight x (compShift w k)` (justifying BMI2 `RORX` complement immediate). -/
theorem rotateLeft_eq_rotateRight_compShift {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    BitVec.rotateLeft x k = BitVec.rotateRight x (compShift w k) := by
  unfold compShift
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  have hkm : k % w < w := Nat.mod_lt k hw
  by_cases h0 : k % w = 0
  · simp [h0, hi]
  · have hcomp : (w - k % w) % w = w - k % w := Nat.mod_eq_of_lt (by omega)
    rw [hcomp, Nat.mod_eq_of_lt (by omega : w - k % w < w)]
    by_cases hlt : i < k % w
    · have hlt2 : i < w - (w - k % w) := by omega
      have hsub : w - k % w + i = i + (w - k % w) := by omega
      simp [hlt, hlt2, hsub]
    · have hnotlt2 : ¬ (i < w - (w - k % w)) := by omega
      have hsub : i - (w - (w - k % w)) = i - k % w := by omega
      simp [hi, hlt, hnotlt2, hsub]

/-- XOR-combiner equivalence holds for every non-zero `k % w ≠ 0` (disjoint bit supports). -/
theorem maskedRolXor_eq_rotateLeft_of_nonzero {w : Nat} (hw : 0 < w) (x : BitVec w)
    (k : Nat) (hk : k % w ≠ 0) :
    maskedRolXor x k = BitVec.rotateLeft x k := by
  rw [← maskedRolOr_eq_rotateLeft hw x k]
  unfold maskedRolXor maskedRolOr compShift
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
  have hkm : k % w < w := Nat.mod_lt k hw
  have hcomp : (w - k % w) % w = w - k % w := Nat.mod_eq_of_lt (by omega)
  rw [hcomp]
  by_cases hlt : i < k % w
  · simp [hlt]
  · have hsum_ge : w ≤ w - k % w + i := by omega
    have hmsb : x.getLsbD (w - k % w + i) = false := bv_getLsbD_of_ge x _ hsum_ge
    simp [hmsb]

/-- Exact Intel SDM Vol. 2B x86-64 architectural semantics for 64-bit `ROL r64, imm8`
    (updates `CF` and `OF` when `k % 64 ≠ 0`; preserves `ZF` and `SF`). -/
def execX64Rol64 (st : MachState) (dst src : RegId) (k : Nat) : MachState :=
  let v := BitVec.rotateLeft (st.regs src) (k % 64)
  let fl' :=
    if k % 64 = 0 then st.flags
    else { st.flags with cf := v.getLsbD 0, of := xor v.msb (v.getLsbD 0) }
  { st with regs := updateReg64 st.regs dst v, flags := fl' }

/-- Exact Intel SDM Vol. 2B x86-64 BMI2 semantics for 64-bit 3-operand `RORX dst, src, imm8`
    (rotates right by `imm % 64` and **preserves all RFLAGS**!). -/
def execX64Rorx64 (st : MachState) (dst src : RegId) (imm : Nat) : MachState :=
  let v := BitVec.rotateRight (st.regs src) (imm % 64)
  { st with regs := updateReg64 st.regs dst v }

/-- Exact Intel SDM Vol. 2B x86-64 BMI2 semantics for 32-bit `RORX r32, r32, imm8`
    with implicit 32-to-64-bit zero extension into the destination 64-bit GPR. -/
def execX64Rorx32Zext (st : MachState) (dst src : RegId) (imm : Nat) : MachState :=
  let lo32 : BitVec 32 := (st.regs src).truncate 32
  let rot32 : BitVec 32 := BitVec.rotateRight lo32 (imm % 32)
  let v64 : BitVec 64 := rot32.zeroExtend 64
  { st with regs := updateReg64 st.regs dst v64 }

theorem x64_rorx64_preserves_flags (st : MachState) (dst src : RegId) (imm : Nat) :
    (execX64Rorx64 st dst src imm).flags = st.flags := rfl

theorem x64_rorx32_preserves_flags (st : MachState) (dst src : RegId) (imm : Nat) :
    (execX64Rorx32Zext st dst src imm).flags = st.flags := rfl

theorem x64_rorx64_eq_maskedRolOr (st : MachState) (dst src : RegId) (k : Nat) :
    (execX64Rorx64 st dst src (compShift 64 k)).regs dst =
      maskedRolOr (st.regs src) k := by
  simp only [execX64Rorx64, updateReg64_same]
  have hmod : compShift 64 k % 64 = compShift 64 k := by
    unfold compShift
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  rw [hmod, ← rotateLeft_eq_rotateRight_compShift (by omega : 0 < 64),
      ← maskedRolOr_eq_rotateLeft (by omega : 0 < 64)]

theorem x64_rol64_eq_maskedRolOr (st : MachState) (dst src : RegId) (k : Nat) :
    (execX64Rol64 st dst src k).regs dst = maskedRolOr (st.regs src) k := by
  simp only [execX64Rol64, updateReg64_same]
  rw [maskedRolOr_eq_rotateLeft (by omega : 0 < 64)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateLeft]
  have hmod : (k % 64) % 64 = k % 64 := Nat.mod_mod k 64
  rw [hmod]

theorem x64_rorx32_eq_maskedRolOr32_zext (st : MachState) (dst src : RegId) (k : Nat) :
    (execX64Rorx32Zext st dst src (compShift 32 k)).regs dst =
      (maskedRolOr ((st.regs src).truncate 32) k).zeroExtend 64 := by
  simp only [execX64Rorx32Zext, updateReg64_same]
  have hmod : compShift 32 k % 32 = compShift 32 k := by
    unfold compShift
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  rw [hmod, ← rotateLeft_eq_rotateRight_compShift (by omega : 0 < 32),
      ← maskedRolOr_eq_rotateLeft (by omega : 0 < 32)]

/-- BMI1 bit-manipulation primitives (`clever_opt.zed`):
    - `blsr x = x &&& (x - 1)` (reset lowest set bit)
    - `blsi x = x &&& (-x)` (extract lowest set bit)
    - `andn a b = (~~~a) &&& b` (bitwise and-not) -/
def x64Blsr64 (x : BitVec 64) : BitVec 64 := x &&& (x - 1#64)
def x64Blsi64 (x : BitVec 64) : BitVec 64 := x &&& (-x)
def x64Andn64 (a b : BitVec 64) : BitVec 64 := (~~~a) &&& b

theorem x64_blsr_zero_and_nonzero_iff_pow2 (d : BitVec 64) :
    (d ≠ 0#64 ∧ x64Blsr64 d = 0#64) ↔ isPow2U64 d = true := by
  unfold x64Blsr64 isPow2U64
  simp

private theorem bv64_neg_eq_not_sub_one (x : BitVec 64) :
    -x = ~~~(x - 1#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_not, BitVec.toNat_sub]
  have hx := x.isLt
  have h1 : (1#64).toNat = 1 := rfl
  rw [h1]
  by_cases h0 : x.toNat = 0
  · simp [h0]
  · omega

theorem x64_blsr_or_blsi_eq_self (x : BitVec 64) :
    (x64Blsr64 x) ||| (x64Blsi64 x) = x := by
  unfold x64Blsr64 x64Blsi64
  rw [bv64_neg_eq_not_sub_one]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases (x - 1#64).getLsbD i <;> rfl

theorem x64_blsr_and_blsi_eq_zero (x : BitVec 64) :
    (x64Blsr64 x) &&& (x64Blsi64 x) = 0#64 := by
  unfold x64Blsr64 x64Blsi64
  rw [bv64_neg_eq_not_sub_one]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases (x - 1#64).getLsbD i <;> rfl

theorem x64_andn_xor_and_eq_right (a b : BitVec 64) :
    (x64Andn64 a b) ||| (a &&& b) = b := by
  unfold x64Andn64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

/-! ### Clever x86-64 Branch Lowering: CFG If-Conversion to Branchless `CMOVcc`
        & Flag-Live Scheduling with `RORX` -/

/-- Pure, trap-free straight-line register expression (mirrors `x64_op_is_pure_trap_free`
    in `zed/backend/x64_full/clever_opt.zed`: only ALU/const ops, never traps, never stores). -/
inductive PureExpr where
  | reg (r : RegId)
  | const64 (c : BitVec 64)
  | add (e1 e2 : PureExpr)
  | sub (e1 e2 : PureExpr)
  | bitAnd (e1 e2 : PureExpr)
  | bitOr  (e1 e2 : PureExpr)
  | bitXor (e1 e2 : PureExpr)
  | rotLeft (e : PureExpr) (k : Nat)
  deriving DecidableEq, Repr

/-- Total, trap-free evaluation of `PureExpr` on a register file. -/
def evalPureExpr (regs : RegId → BitVec 64) : PureExpr → BitVec 64
  | .reg r        => regs r
  | .const64 c    => c
  | .add e1 e2    => evalPureExpr regs e1 + evalPureExpr regs e2
  | .sub e1 e2    => evalPureExpr regs e1 - evalPureExpr regs e2
  | .bitAnd e1 e2 => evalPureExpr regs e1 &&& evalPureExpr regs e2
  | .bitOr e1 e2  => evalPureExpr regs e1 ||| evalPureExpr regs e2
  | .bitXor e1 e2 => evalPureExpr regs e1 ^^^ evalPureExpr regs e2
  | .rotLeft e k  => BitVec.rotateLeft (evalPureExpr regs e) (k % 64)

/-- Architectural `CMOVcc dst, src` semantics: conditionally moves `src` into `dst`
    without changing `RFlags`, memory, or control flow (zero branch leakage!). -/
def execX64Cmov64 (st : MachState) (cc : CondCode) (dst : RegId) (val : BitVec 64) : MachState :=
  let v' := if evalCC cc st.flags then val else st.regs dst
  { st with regs := updateReg64 st.regs dst v' }

/-- Branching 1-arm diamond (`if evalCC cc flags then dst := tExpr else skip`)
    with branch leakage recorded in `st.trace`. -/
def evalBranchDiamond1 (st : MachState) (cc : CondCode) (dst : RegId)
    (tExpr : PureExpr) : MachState :=
  let taken := evalCC cc st.flags
  let st' := { st with trace := st.trace ++ [LeakEvent.branchTaken taken] }
  if taken then { st' with regs := updateReg64 st'.regs dst (evalPureExpr st.regs tExpr) }
  else st'

/-- Branching 2-arm diamond (`if evalCC cc flags then dst := tExpr else dst := fExpr`). -/
def evalBranchDiamond2 (st : MachState) (cc : CondCode) (dst : RegId)
    (tExpr fExpr : PureExpr) : MachState :=
  let taken := evalCC cc st.flags
  let st' := { st with trace := st.trace ++ [LeakEvent.branchTaken taken] }
  let v := if taken then evalPureExpr st.regs tExpr else evalPureExpr st.regs fExpr
  { st' with regs := updateReg64 st'.regs dst v }

/-- Branchless `CMOVcc` lowering of a 1-arm diamond (pure, trap-free `tExpr`). -/
def lowerIfConv1 (st : MachState) (cc : CondCode) (dst : RegId)
    (tExpr : PureExpr) : MachState :=
  let tv := evalPureExpr st.regs tExpr
  execX64Cmov64 st cc dst tv

/-- Branchless `CMOVcc` lowering of a 2-arm diamond (speculatively evaluates both pure arms
    into scratch values, writes `fVal` to `dst`, then `CMOVcc dst, tVal`). -/
def lowerIfConv2 (st : MachState) (cc : CondCode) (dst : RegId)
    (tExpr fExpr : PureExpr) : MachState :=
  let tv := evalPureExpr st.regs tExpr
  let fv := evalPureExpr st.regs fExpr
  let st1 := { st with regs := updateReg64 st.regs dst fv }
  execX64Cmov64 st1 cc dst tv

/-- Architectural soundness of 1-arm CFG if-conversion to `CMOVcc`:
    produces identical registers, flags, memory, and trap status. -/
theorem if_convert_cmov_1arm_arch_sound (st : MachState) (cc : CondCode)
    (dst : RegId) (tExpr : PureExpr) :
    archEq (lowerIfConv1 st cc dst tExpr) (evalBranchDiamond1 st cc dst tExpr) := by
  unfold lowerIfConv1 evalBranchDiamond1 execX64Cmov64 archEq
  cases hcc : evalCC cc st.flags
  · refine ⟨?_, rfl, fun _ => rfl, rfl⟩
    intro r
    unfold updateReg64
    by_cases hr : r = dst
    · subst hr; simp
    · simp [hr]
  · refine ⟨?_, rfl, fun _ => rfl, rfl⟩
    intro r; simp

/-- Architectural soundness of 2-arm CFG if-conversion to `CMOVcc`. -/
theorem if_convert_cmov_2arm_arch_sound (st : MachState) (cc : CondCode)
    (dst : RegId) (tExpr fExpr : PureExpr) :
    archEq (lowerIfConv2 st cc dst tExpr fExpr) (evalBranchDiamond2 st cc dst tExpr fExpr) := by
  unfold lowerIfConv2 evalBranchDiamond2 execX64Cmov64 archEq
  cases hcc : evalCC cc st.flags
  · refine ⟨?_, rfl, fun _ => rfl, rfl⟩
    intro r
    simp only [hcc, Bool.false_eq_true, ↓reduceIte, updateReg64_same, updateReg64_overwrite]
  · refine ⟨?_, rfl, fun _ => rfl, rfl⟩
    intro r
    simp only [hcc, ↓reduceIte, updateReg64_overwrite]

/-- Flag-live scheduling theorem: inserting a BMI2 `RORX` instruction between `CMP a, b`
    and `CMOVcc` (where `rotDst ≠ dst` and `rotDst` is independent of `val`) preserves
    the exact `CMOVcc` branchless selection because `RORX` never modifies `RFlags`. -/
theorem rorx_flag_live_cmov_schedule_sound (st : MachState) (a b : BitVec 64)
    (cc : CondCode) (rotDst rotSrc cmovDst : RegId) (k : Nat) (val : BitVec 64)
    (hdisj : rotDst ≠ cmovDst) :
    let stCmp := { st with flags := cmpFlags64 a b }
    let stRorxCmov := execX64Cmov64 (execX64Rorx64 stCmp rotDst rotSrc (compShift 64 k)) cc cmovDst val
    let stCmovRorx := execX64Rorx64 (execX64Cmov64 stCmp cc cmovDst val) rotDst rotSrc (compShift 64 k)
    (rotSrc ≠ cmovDst) →
    stRorxCmov.regs cmovDst = stCmovRorx.regs cmovDst ∧
    stRorxCmov.regs rotDst  = stCmovRorx.regs rotDst ∧
    stRorxCmov.flags        = stCmovRorx.flags := by
  intro stCmp stRorxCmov stCmovRorx hsrc
  refine ⟨?_, ?_, rfl⟩
  · simp only [stRorxCmov, stCmovRorx, execX64Cmov64, execX64Rorx64,
               updateReg64_same, updateReg64_other _ _ _ _ hdisj.symm]
  · simp only [stRorxCmov, stCmovRorx, execX64Cmov64, execX64Rorx64,
               updateReg64_same, updateReg64_other _ _ _ _ hdisj,
               updateReg64_other _ _ _ _ hsrc]

/-! ============================================================================
    Part 6: `@cryptosafe` Constant-Time Non-Interference, Composed 4-Stage Pipeline
            Soundness, & Explicit Fail-Closed Negative Counterexamples
    ============================================================================ -/

/-- Low-equivalence between two machine states: identical observable trace and
    identical public registers (registers `r` with `isPublic r = true`), while
    secret registers and flags may differ arbitrarily. -/
def LowEquiv (isPublic : RegId → Bool) (s1 s2 : MachState) : Prop :=
  s1.trace = s2.trace ∧
  (∀ r, isPublic r = true → s1.regs r = s2.regs r) ∧
  s1.trapped = s2.trapped

/-- Constant-time non-interference for a state transformer `f`:
    any two low-equivalent inputs produce identical leakage traces. -/
def CtNonInterfering (isPublic : RegId → Bool) (f : MachState → MachState) : Prop :=
  ∀ s1 s2, LowEquiv isPublic s1 s2 → (f s1).trace = (f s2).trace

theorem ct_ni_rorx64 (isPublic : RegId → Bool) (dst src : RegId) (imm : Nat) :
    CtNonInterfering isPublic (fun st => execX64Rorx64 st dst src imm) := by
  intro s1 s2 hlow
  exact hlow.1

theorem ct_ni_cmov64 (isPublic : RegId → Bool) (cc : CondCode) (dst : RegId)
    (valFn : MachState → BitVec 64) :
    CtNonInterfering isPublic (fun st => execX64Cmov64 st cc dst (valFn st)) := by
  intro s1 s2 hlow
  exact hlow.1

theorem ct_ni_ifConv1 (isPublic : RegId → Bool) (cc : CondCode) (dst : RegId)
    (tExpr : PureExpr) :
    CtNonInterfering isPublic (fun st => lowerIfConv1 st cc dst tExpr) := by
  intro s1 s2 hlow
  exact hlow.1

theorem ct_ni_ifConv2 (isPublic : RegId → Bool) (cc : CondCode) (dst : RegId)
    (tExpr fExpr : PureExpr) :
    CtNonInterfering isPublic (fun st => lowerIfConv2 st cc dst tExpr fExpr) := by
  intro s1 s2 hlow
  exact hlow.1

/-- Branchless constant-time Barrett reduction step on a register:
    computes `r = n - q̂ * d` and selects `r - d` vs `r` via `CMOVge` (zero branches!). -/
def execCtBarrettU32 (st : MachState) (dst src : RegId) (d : Nat) : MachState :=
  let n := ((st.regs src).truncate 32).toNat
  let r := n - barrettQHat n 32 d * d
  let fl := cmpFlags64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 d)
  let st1 := { st with regs := updateReg64 st.regs dst (BitVec.ofNat 64 r), flags := fl }
  execX64Cmov64 st1 .uge dst (BitVec.ofNat 64 (r - d))

theorem ct_ni_barrett_u32 (isPublic : RegId → Bool) (dst src : RegId) (d : Nat) :
    CtNonInterfering isPublic (fun st => execCtBarrettU32 st dst src d) := by
  intro s1 s2 hlow
  exact hlow.1

theorem execCtBarrettU32_exact (st : MachState) (dst src : RegId) (d : Nat)
    (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 64) :
    (execCtBarrettU32 st dst src d).regs dst =
      BitVec.ofNat 64 ((((st.regs src).truncate 32).toNat) % d) := by
  unfold execCtBarrettU32 execX64Cmov64
  simp only [updateReg64_same, evalCC, cmpFlags64, BitVec.toNat_ofNat]
  have hn : ((st.regs src).truncate 32).toNat < 2 ^ 32 := ((st.regs src).truncate 32).isLt
  have hr_le : ((st.regs src).truncate 32).toNat -
      barrettQHat ((st.regs src).truncate 32).toNat 32 d * d ≤
      ((st.regs src).truncate 32).toNat := Nat.sub_le _ _
  have hr_lt64 : ((st.regs src).truncate 32).toNat -
      barrettQHat ((st.regs src).truncate 32).toNat 32 d * d < 2 ^ 64 := by omega
  have hbar := barrett_u32_rem_exact (n := ((st.regs src).truncate 32).toNat) (d := d) (by omega) hn
  unfold barrettRem1 at hbar
  rw [Nat.mod_eq_of_lt hr_lt64, Nat.mod_eq_of_lt hd2]
  by_cases hge : d ≤ ((st.regs src).truncate 32).toNat -
      barrettQHat ((st.regs src).truncate 32).toNat 32 d * d
  · have hnotlt : ¬ (((st.regs src).truncate 32).toNat -
        barrettQHat ((st.regs src).truncate 32).toNat 32 d * d < d) := by omega
    simp only [hnotlt, decide_false, Bool.not_false, ↓reduceIte]
    simp only [hge, ↓reduceIte] at hbar
    exact congrArg (BitVec.ofNat 64) hbar
  · have hlt : ((st.regs src).truncate 32).toNat -
        barrettQHat ((st.regs src).truncate 32).toNat 32 d * d < d := by omega
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hge, ↓reduceIte] at hbar
    exact congrArg (BitVec.ofNat 64) hbar

/-- Composed 4-Stage Pipeline Soundness Theorem:
    Combining:
      (1) BigInt guard stripping on bounded ranges (`stripBiProg`),
      (2) Lemire/Barrett constant-time fast remainder (`lemire_u32_exact` / `execCtBarrettU32_exact`),
      (3) Clever x86-64 branchless `CMOV` + flag-preserving `RORX` lowering (`if_convert_cmov_2arm_arch_sound`, `x64_rorx64_eq_maskedRolOr`), and
      (4) PGO reducible-RPO hot/cold block layout (`selectPgoLayout_sound`)
    preserves exact observable semantics across the entire pipeline and respects `@cryptosafe`. -/
theorem composed_four_stage_pipeline_sound
    {fn : CfgFunc} (hwf : CfgWellFormed fn)
    (expectedFp : Nat) (prof : PgoProfile) (cand : HotColdLayout fn)
    (aenv : RegId → AbsRange) (biProg : List BiStmt) (biSt : BiState)
    (hBiSat : EnvSat aenv biSt.env)
    (fuel : Nat) (mSt : MachState) (cc : CondCode) (dst src : RegId)
    (tExpr fExpr : PureExpr) (k : Nat) (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ 32) :
    -- Stage 1: BigInt guard stripping exactness
    evalBiProg biSt (stripBiProg fn.isCryptoSafe aenv biProg) = evalBiProg biSt biProg ∧
    -- Stage 2: Constant-time Barrett u32 remainder exactness
    (execCtBarrettU32 mSt dst src d).regs dst =
      BitVec.ofNat 64 ((((mSt.regs src).truncate 32).toNat) % d) ∧
    -- Stage 3: Clever x86-64 RORX + 2-arm CMOV architectural exactness
    ((execX64Rorx64 mSt dst src (compShift 64 k)).regs dst = maskedRolOr (mSt.regs src) k ∧
     archEq (lowerIfConv2 mSt cc dst tExpr fExpr) (evalBranchDiamond2 mSt cc dst tExpr fExpr)) ∧
    -- Stage 4: PGO hot/cold block layout multi-step bisimulation
    execLaidOut fn (selectPgoLayout fn expectedFp prof cand) fuel 0 mSt =
      execCfg fn fuel 0 mSt := by
  refine ⟨stripBiProg_sound fn.isCryptoSafe aenv biProg biSt hBiSat, ?_, ?_, ?_⟩
  · exact execCtBarrettU32_exact mSt dst src d hd1 (by omega)
  · exact ⟨x64_rorx64_eq_maskedRolOr mSt dst src k,
           if_convert_cmov_2arm_arch_sound mSt cc dst tExpr fExpr⟩
  · exact selectPgoLayout_sound hwf expectedFp prof cand fuel mSt

/-! ### Explicit Fail-Closed Negative Counterexample Witnesses (`¬ ...`)
        Proving that dropping ANY soundness precondition breaks correctness! -/

/-- Helper default machine state for concrete counterexamples. -/
def emptyMachState : MachState where
  regs    := fun _ => 0#64
  flags   := { zf := false, cf := false, sf := false, of := false }
  mem     := fun _ => 0#64
  trace   := []
  trapped := none

/-- Negative Control 1 (PGO): Unpinned entry (`order 0 ≠ 0`) executes the wrong entry block.
    Block `0` returns `11`, block `1` returns `22`; swapping entry to `1` returns `22 ≠ 11`. -/
theorem neg_pgo_unpinned_entry_diverges :
    let blk0 : CfgBlock := { body := fun s => { s with regs := updateReg64 s.regs 0 11#64 }, term := .ret 0 }
    let blk1 : CfgBlock := { body := fun s => { s with regs := updateReg64 s.regs 0 22#64 }, term := .ret 0 }
    let fn : CfgFunc := {
      numBlocks := 2, entryPos := by omega,
      blocks := fun b => if b = 0 then blk0 else blk1,
      isCryptoSafe := false
    }
    let origVal := match execCfg fn 2 0 emptyMachState with | .returned v _ => v | _ => 0#64
    let badOrder : PhysPos → BlockId := fun p => if p = 0 then 1 else 0
    let badVal := match execCfg fn 2 (badOrder 0) emptyMachState with | .returned v _ => v | _ => 0#64
    badVal ≠ origVal := by
  decide

/-- Negative Control 2 (PGO): Eliding `jmp target` into fallthrough when `posOf target ≠ curPos + 1`
    jumps to the wrong physical position (`curPos + 1 = 1 ≠ 2`). -/
theorem neg_pgo_elided_nonadjacent_jmp_diverges :
    evalLaidOutTerm 0 .fallthrough emptyMachState ≠ evalLaidOutTerm 0 (.jmpPhys 2) emptyMachState := by
  decide

/-- Negative Control 3 (PGO): Falling through to `tTarget` on `jcc` WITHOUT inverting `cc`
    reverses branch polarity when `evalCC .eq flags = true`. -/
theorem neg_pgo_uninverted_true_fallthrough_diverges :
    let flTrue : RFlags := { zf := true, cf := false, sf := false, of := false }
    let stTrue : MachState := { emptyMachState with flags := flTrue }
    -- True target is at physPos 1 (fallthrough), false target is at physPos 3.
    -- Wrongly keeping `.eq` instead of inverting to `.ne` jumps to 3 instead of falling through to 1!
    evalLaidOutTerm 0 (.jccFall .eq 3) stTrue ≠ evalLaidOutTerm 0 (.jccFall (invertCC .eq) 3) stTrue := by
  decide

/-- Negative Control 4 (Lemire): Using floor `⌊2^64 / 3⌋` instead of ceiling `⌈2^64 / 3⌉`
    produces the wrong remainder for `n = 3` (`2 ≠ 0`). -/
theorem neg_lemire_floor_magic_fails :
    let badMagic := (2 ^ 64) / 3
    lemireFastMod 3 badMagic (2 ^ 64) 3 ≠ 3 % 3 := by
  decide

/-- Negative Control 5 (Barrett): Omitting the conditional subtraction `if r ≥ d then r - d else r`
    leaves `r = 3 ≥ 3` instead of `3 % 3 = 0` for `k = 32, d = 3, n = 3`. -/
theorem neg_barrett_missing_correction_sub_fails :
    let n := 3
    let d := 3
    let rawR := n - barrettQHat n 32 d * d
    rawR ≠ n % d := by
  decide

/-- Negative Control 6 (Power-of-2 Fast Rem): Applying `n &&& (d - 1)` when `d = 6`
    (not a power of 2) gives `7 &&& 5 = 5 ≠ 7 % 6 = 1`. -/
theorem neg_pow2_fastrem_nonpow2_fails :
    (7#64 &&& (6#64 - 1#64)) ≠ (7#64 % 6#64) := by
  decide

/-- Negative Control 7 (BigInt): Stripping the overflow check on `I64_MAX + 1` wraps
    to `I64_MIN` instead of promoting to `.bigint (2^63)`. -/
theorem neg_bigint_strip_unbounded_add_overflows :
    let maxW : BitVec 64 := BitVec.ofInt 64 I64_MAX
    rtAddUnchecked (.small maxW) (.small 1#64) ≠ rtAddChecked (.small maxW) (.small 1#64) := by
  decide

/-- Negative Control 8 (BigInt): Stripping `rcGuard` when a register holds `.bigint`
    skips the RC call (`rcCalls = 0 ≠ 1`). -/
theorem neg_bigint_strip_rc_guard_on_bigint_diverges :
    let st : BiState := { env := fun _ => .bigint (2 ^ 64), rcCalls := 0 }
    (evalBiStmt st .nop).rcCalls ≠ (evalBiStmt st (.rcGuard 0)).rcCalls := by
  decide

/-- Negative Control 9 (Rotate): Lowering shift-XOR `(x <<< 0) ^^^ (x >>> 0)` to `rotateLeft x 0`
    fails at `k % w = 0` for any non-zero `x` (gives `0 ≠ 1`). -/
theorem neg_rotate_xor_zero_shift_fails :
    maskedRolXor (1#64) 0 ≠ BitVec.rotateLeft (1#64) 0 := by
  decide

/-- Negative Control 10 (Flag-Live Scheduling): Scheduling 2-operand `ROL` (instead of BMI2 `RORX`)
    between `CMP 0, 1` (`cf = true`) and `CMOVult` clobbers `CF` to `false` and selects the wrong value! -/
theorem neg_rol_clobbers_live_flags_breaks_cmov :
    let st0 : MachState := {
      emptyMachState with
      regs := updateReg64 (updateReg64 emptyMachState.regs 1 2#64) 2 100#64
      flags := cmpFlags64 0#64 1#64 -- cf = true!
    }
    -- `ROL r1, 1` rotates `2` (`0b10`) left by 1 to `4` (`0b100`), setting `cf = bit0(4) = false`!
    let stRolCmov := execX64Cmov64 (execX64Rol64 st0 1 1 1) .ult 2 999#64
    let stRorxCmov := execX64Cmov64 (execX64Rorx64 st0 1 1 (compShift 64 1)) .ult 2 999#64
    stRolCmov.regs 2 ≠ stRorxCmov.regs 2 := by
  decide

/-- Negative Control 11 (If-Conversion): Speculatively evaluating a trapping arm (`div 1 0`)
    when the branch condition is `false` diverges from the guarded branch (traps instead of returning `42`). -/
theorem neg_if_convert_trapping_arm_diverges :
    let condFalse : Bool := false
    let guardedOutcome : Option Nat := if condFalse then none else some 42
    let speculativeArm : Option Nat := none -- division by zero traps!
    let specOutcome : Option Nat :=
      match speculativeArm with
      | none => none
      | some v => if condFalse then some v else some 42
    specOutcome ≠ guardedOutcome := by
  decide

/-- Negative Control 12 (`@cryptosafe`): Lowering a secret-dependent condition to a
    branching diamond (`evalBranchDiamond2`) violates constant-time non-interference
    because two low-equivalent states with different secret flags emit distinct traces! -/
theorem neg_cryptosafe_secret_branch_leaks :
    let isPublic : RegId → Bool := fun r => decide (r = 0)
    let s1 : MachState := { emptyMachState with flags := { zf := true, cf := false, sf := false, of := false } }
    let s2 : MachState := { emptyMachState with flags := { zf := false, cf := false, sf := false, of := false } }
    LowEquiv isPublic s1 s2 ∧
    (evalBranchDiamond2 s1 .eq 1 (.const64 10#64) (.const64 20#64)).trace ≠
      (evalBranchDiamond2 s2 .eq 1 (.const64 10#64) (.const64 20#64)).trace := by
  refine ⟨⟨rfl, fun _ _ => rfl, rfl⟩, ?_⟩
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive & Negative Witnesses (`decide` / `rfl`)
            & Zero-Trust Axiom Audits
    ============================================================================ -/

/-- Witness 1: `.zprof` validation accepts valid profiles and rejects every malformed case. -/
theorem witness_zprof_validation :
    validatePgoProfile 42 3 { magic := PGO_MAGIC, version := PGO_VERSION, fingerprint := 42, blockCounts := [100, 90, 1] } = .applied ∧
    validatePgoProfile 42 3 { magic := PGO_MAGIC, version := PGO_VERSION, fingerprint := 42, blockCounts := [] } = .fallbackEmpty ∧
    validatePgoProfile 42 3 { magic := 0, version := PGO_VERSION, fingerprint := 42, blockCounts := [100, 90, 1] } = .fallbackBadMagic ∧
    validatePgoProfile 42 3 { magic := PGO_MAGIC, version := 99, fingerprint := 42, blockCounts := [100, 90, 1] } = .fallbackBadVersion ∧
    validatePgoProfile 42 3 { magic := PGO_MAGIC, version := PGO_VERSION, fingerprint := 7, blockCounts := [100, 90, 1] } = .fallbackStaleFingerprint ∧
    validatePgoProfile 42 3 { magic := PGO_MAGIC, version := PGO_VERSION, fingerprint := 42, blockCounts := [100, 90] } = .fallbackMalformed := by
  decide

/-- Witness 2: Lemire `u32` fastmod & fastdiv at boundary inputs (`0`, `1`, `2^32 - 1`). -/
theorem witness_lemire_boundaries :
    lemireFastMod 0 0x5555555555555556 (2 ^ 64) 3 = 0 ∧
    lemireFastMod (2 ^ 32 - 1) 0x5555555555555556 (2 ^ 64) 3 = (2 ^ 32 - 1) % 3 ∧
    lemireFastMod (2 ^ 32 - 1) 0x3333333333333334 (2 ^ 64) 5 = (2 ^ 32 - 1) % 5 ∧
    lemireFastMod (2 ^ 32 - 1) 0x2492492492492493 (2 ^ 64) 7 = (2 ^ 32 - 1) % 7 ∧
    lemireFastMod (2 ^ 32 - 1) 0x199999999999999a (2 ^ 64) 10 = (2 ^ 32 - 1) % 10 ∧
    lemireFastMod (2 ^ 32 - 1) 0x028f5c28f5c28f5d (2 ^ 64) 100 = (2 ^ 32 - 1) % 100 := by
  decide

/-- Witness 3: Barrett `u32` reduction & power-of-2 fast remainder boundary witnesses. -/
theorem witness_barrett_and_pow2_boundaries :
    barrettRem1 0 32 7 = 0 ∧
    barrettRem1 3 32 3 = 0 ∧
    barrettRem1 (2 ^ 32 - 1) 32 3 = (2 ^ 32 - 1) % 3 ∧
    barrettRem1 (2 ^ 32 - 1) 32 97 = (2 ^ 32 - 1) % 97 ∧
    barrettRem1 (2 ^ 32 - 1) 32 65521 = (2 ^ 32 - 1) % 65521 ∧
    dynUremFastPath 123456789#64 64#64 = 123456789#64 % 64#64 ∧
    dynUremFastPath 123456789#64 63#64 = 123456789#64 % 63#64 ∧
    isPow2U64 0#64 = false ∧
    isPow2U64 1#64 = true ∧
    isPow2U64 64#64 = true ∧
    isPow2U64 6#64 = false := by
  decide

/-- Witness 4: BigInt guard stripping on bounded `andU32` + `addChecked` + `rcGuard` pipeline. -/
theorem witness_bigint_strip_pipeline :
    let prog : List BiStmt := [.andU32 1 0, .andU32 2 0, .addChecked 3 1 2, .rcGuard 3]
    let stripped := stripBiProg false (fun _ => .top) prog
    stripped = [.andU32 1 0, .andU32 2 0, .addUnchecked 3 1 2, .nop] ∧
    stripBiProg true (fun _ => .top) prog = prog := by
  decide

/-- Witness 5: x86-64 `ROL`, `RORX`, 32-bit zero-extending `RORX`, BMI1 `BLSR`/`BLSI`/`ANDN`. -/
theorem witness_x64_rotate_bmi1 :
    maskedRolOr (0x0123456789abcdef#64) 13 = BitVec.rotateLeft (0x0123456789abcdef#64) 13 ∧
    BitVec.rotateLeft (0x0123456789abcdef#64) 13 = BitVec.rotateRight (0x0123456789abcdef#64) (compShift 64 13) ∧
    maskedRolXor (0x0123456789abcdef#64) 13 = BitVec.rotateLeft (0x0123456789abcdef#64) 13 ∧
    x64Blsr64 0x18#64 = 0x10#64 ∧
    x64Blsi64 0x18#64 = 0x08#64 ∧
    x64Andn64 0x0f#64 0x33#64 = 0x30#64 := by
  decide

/-- Witness 6: Branchless `CMOV` + `RORX` preserves `@cryptosafe` trace equality. -/
theorem witness_cryptosafe_branchless_trace :
    let s1 : MachState := { emptyMachState with flags := { zf := true, cf := false, sf := false, of := false } }
    let s2 : MachState := { emptyMachState with flags := { zf := false, cf := false, sf := false, of := false } }
    (lowerIfConv2 s1 .eq 1 (.const64 10#64) (.const64 20#64)).trace =
      (lowerIfConv2 s2 .eq 1 (.const64 10#64) (.const64 20#64)).trace ∧
    (lowerIfConv2 s1 .eq 1 (.const64 10#64) (.const64 20#64)).regs 1 = 10#64 ∧
    (lowerIfConv2 s2 .eq 1 (.const64 10#64) (.const64 20#64)).regs 1 = 20#64 := by
  decide

end ZedVerify.PgoFastRemBigIntCleverSound

/-! ============================================================================
    Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.pgo_layout_multistep_bisim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.pgo_layout_multistep_bisim

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.lemire_u32_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.lemire_u32_exact

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.barrett_rem1_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.barrett_rem1_exact

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.dynUremFastPath_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.dynUremFastPath_exact

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.stripBiProg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.stripBiProg_sound

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.maskedRolOr_eq_rotateLeft' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.maskedRolOr_eq_rotateLeft

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.x64_blsr_or_blsi_eq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.x64_blsr_or_blsi_eq_self

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.composed_four_stage_pipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.composed_four_stage_pipeline_sound

/--
info: 'ZedVerify.PgoFastRemBigIntCleverSound.neg_cryptosafe_secret_branch_leaks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoFastRemBigIntCleverSound.neg_cryptosafe_secret_branch_leaks
