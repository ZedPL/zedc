/-
  Zero-Trust Lean 4.36.0 Soundness Proofs:
    1. Loop-Invariant Scalar Accumulator Store Sinking & Register Promotion
       (modeling `zed/selfhost/stage1_driver/ir_opt_store_sink.zed`)
    2. Beyond-Perceus Exact-Size FIP Box Reuse & Parameter-Index Safety
       (modeling `zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed`)
    3. x86_64 Graph-Coloring Copy Coalescing Soundness
       (modeling `zed/backend/x64_full/copy_coalesce.zed`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StoreSinkFipRegCoalSound.lean

  Standalone, zero-import, zero-sorry, zero-custom-axiom formal verification covering
  all 3 passes plus 5 explicit fail-closed negative-control counterexample theorems:

    Part 1 — Loop-Invariant Scalar Accumulator Store Sinking & Register Promotion
      - Positive:
          * `body_always_stores_implies_not_rodata`
          * `store_sink_loop_sound`
      - Negative Controls:
          * `neg_store_sink_rodata_trap`
          * `neg_store_sink_partial_overlap_unsound`

    Part 2 — Beyond-Perceus Exact-Size FIP Box Reuse & Parameter-Index Safety
      - Positive:
          * `fip_reuse_semantic_equiv`
      - Negative Controls:
          * `neg_fip_wrong_param_idx_overflow`
          * `neg_fip_shared_rc2_corruption`

    Part 3 — x86_64 Graph-Coloring Copy Coalescing Soundness
      - Positive:
          * `interferes_symm`
          * `interferes_iff_exists_liveAfter`
          * `copy_coalesce_non_interfering_sound`
      - Negative Controls:
          * `neg_copy_coalesce_interfering_clobber`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StoreSinkFipRegCoalSound.lean
-/

namespace ZedVerify.StoreSinkFipRegCoalSound

/-! ============================================================================
    Part 1: Loop-Invariant Scalar Accumulator Store Sinking & Register Promotion
            (modeling `zed/selfhost/stage1_driver/ir_opt_store_sink.zed`)
    ============================================================================ -/

/-- Byte-addressed memory address. -/
abbrev Addr := Int

/-- Byte-addressed heap mapping each byte address to an integer byte value. -/
abbrev Mem := Addr → Int

/-- Scalar register file mapping virtual register IDs to integer values. -/
abbrev RegEnv := Nat → Int

/-- Functional update on a scalar register file. -/
def updateRegEnv (env : RegEnv) (r : Nat) (v : Int) : RegEnv :=
  fun r' => if r' = r then v else env r'

/-- Functional update on a single byte of memory. -/
def updateMemByte (m : Mem) (a : Addr) (b : Int) : Mem :=
  fun a' => if a' = a then b else m a'

/-- Well-formed byte memory: every address holds a canonical byte in `[0, 255]`. -/
def ValidByteMem (m : Mem) : Prop :=
  ∀ a : Addr, 0 ≤ m a ∧ m a < 256

/-- Little-endian `w`-byte load starting at byte address `addr`. -/
def readBytes (m : Mem) (addr : Addr) : Nat → Int
  | 0     => 0
  | k + 1 => m addr + 256 * readBytes m (addr + 1) k

/-- Little-endian `w`-byte store starting at byte address `addr`. -/
def writeBytes (m : Mem) (addr : Addr) : Nat → Int → Mem
  | 0, _     => m
  | k + 1, v => writeBytes (updateMemByte m addr (v % 256)) (addr + 1) k (v / 256)

/-- Predicate checking whether any byte in `[addr, addr + w)` resides in `.rodata`. -/
def regionRodata (isRodata : Addr → Bool) (addr : Addr) : Nat → Bool
  | 0     => false
  | k + 1 => isRodata addr || regionRodata isRodata (addr + 1) k

/-- Execution outcome for memory-accessing loop programs. -/
inductive MemOutcome (α : Type) where
  | ok (val : α)
  | segfaultRodata
  deriving DecidableEq, Repr

/-- Checked `w`-byte store: traps with `.segfaultRodata` if any target byte is in `.rodata`. -/
def storeChecked (isRodata : Addr → Bool) (m : Mem) (addr : Addr) (w : Nat) (v : Int) :
    MemOutcome Mem :=
  if regionRodata isRodata addr w then
    .segfaultRodata
  else
    .ok (writeBytes m addr w v)

/-! ### Byte-Level Memory Algebra -/

private theorem writeBytes_outside (m : Mem) (addr : Int) :
    ∀ (w : Nat) (v : Int) (a : Int),
      (a < addr ∨ addr + (w : Int) ≤ a) →
      writeBytes m addr w v a = m a
  | 0, _, _, _ => rfl
  | k + 1, v, a, hOut => by
      have hOut' : a < addr + 1 ∨ (addr + 1) + (k : Int) ≤ a := by omega
      have hNe : a ≠ addr := by omega
      simp only [writeBytes]
      rw [writeBytes_outside (updateMemByte m addr (v % 256)) (addr + 1) k (v / 256) a hOut']
      simp [updateMemByte, hNe]

private theorem writeBytes_valid (m : Mem) (hm : ValidByteMem m) (addr : Int) :
    ∀ (w : Nat) (v : Int), ValidByteMem (writeBytes m addr w v)
  | 0, _ => hm
  | k + 1, v => by
      have hm' : ValidByteMem (updateMemByte m addr (v % 256)) := by
        intro a
        simp only [updateMemByte]
        split
        · omega
        · exact hm a
      exact writeBytes_valid (updateMemByte m addr (v % 256)) hm' (addr + 1) k (v / 256)

private theorem readBytes_congr (m1 m2 : Mem) (addr : Int) :
    ∀ (w : Nat),
      (∀ a : Int, addr ≤ a → a < addr + (w : Int) → m1 a = m2 a) →
      readBytes m1 addr w = readBytes m2 addr w
  | 0, _ => rfl
  | k + 1, hEq => by
      simp only [readBytes]
      have h0 : m1 addr = m2 addr := hEq addr (by omega) (by omega)
      have hRest : readBytes m1 (addr + 1) k = readBytes m2 (addr + 1) k :=
        readBytes_congr m1 m2 (addr + 1) k (fun a h1 h2 => hEq a (by omega) (by omega))
      rw [h0, hRest]

private theorem readBytes_writeBytes_disjoint
    (m : Mem) (a1 a2 : Int) (w1 w2 : Nat) (v : Int)
    (hDisj : a1 + (w1 : Int) ≤ a2 ∨ a2 + (w2 : Int) ≤ a1) :
    readBytes (writeBytes m a1 w1 v) a2 w2 = readBytes m a2 w2 := by
  apply readBytes_congr
  intro a hLo hHi
  apply writeBytes_outside
  omega

private theorem int_emod_mul_pos (v m n : Int) (hm : 0 < m) (hn : 0 < n) :
    v % m + m * ((v / m) % n) = v % (m * n) := by
  have h1 : m * (v / m) + v % m = v := Int.mul_ediv_add_emod v m
  have h2 : n * ((v / m) / n) + (v / m) % n = v / m := Int.mul_ediv_add_emod (v / m) n
  have hr1_lo : 0 ≤ v % m := Int.emod_nonneg v (by omega)
  have hr1_hi : v % m < m := Int.emod_lt_of_pos v hm
  have hr2_lo : 0 ≤ (v / m) % n := Int.emod_nonneg (v / m) (by omega)
  have hr2_hi : (v / m) % n < n := Int.emod_lt_of_pos (v / m) hn
  have hSum_lo : 0 ≤ v % m + m * ((v / m) % n) := by
    have hMul : 0 ≤ m * ((v / m) % n) := Int.mul_nonneg (by omega) hr2_lo
    omega
  have hSum_hi : v % m + m * ((v / m) % n) < m * n := by
    have hStep : m * ((v / m) % n) ≤ m * (n - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hDist : m * (n - 1) = m * n - m := by
      rw [Int.mul_sub, Int.mul_one]
    omega
  have hDecomp : v = (m * n) * ((v / m) / n) + (v % m + m * ((v / m) % n)) := by
    calc v = m * (v / m) + v % m := h1.symm
      _ = m * (n * ((v / m) / n) + (v / m) % n) + v % m := by rw [h2]
      _ = m * (n * ((v / m) / n)) + m * ((v / m) % n) + v % m := by rw [Int.mul_add]
      _ = (m * n) * ((v / m) / n) + (v % m + m * ((v / m) % n)) := by
            rw [Int.mul_assoc]; omega
  conv => rhs; rw [hDecomp]
  rw [Int.mul_add_emod_self_left]
  exact (Int.emod_eq_of_lt hSum_lo hSum_hi).symm

private theorem pow_256_pos : ∀ (w : Nat), (0 : Int) < (256 : Int) ^ w
  | 0 => by decide
  | k + 1 => by
      have ih := pow_256_pos k
      rw [Int.pow_succ]
      omega

private theorem readBytes_writeBytes_same (m : Mem) (addr : Int) :
    ∀ (w : Nat) (v : Int),
      readBytes (writeBytes m addr w v) addr w = v % ((256 : Int) ^ w)
  | 0, v => by simp [readBytes]
  | k + 1, v => by
      simp only [readBytes, writeBytes]
      have hHead : writeBytes (updateMemByte m addr (v % 256)) (addr + 1) k (v / 256) addr =
          v % 256 := by
        rw [writeBytes_outside (updateMemByte m addr (v % 256)) (addr + 1) k (v / 256) addr
              (by omega)]
        simp [updateMemByte]
      rw [hHead, readBytes_writeBytes_same (updateMemByte m addr (v % 256)) (addr + 1) k (v / 256)]
      have hPowPos : (0 : Int) < (256 : Int) ^ k := pow_256_pos k
      have hMod := int_emod_mul_pos v 256 ((256 : Int) ^ k) (by omega) hPowPos
      rw [hMod]
      have hPow : (256 : Int) * (256 : Int) ^ k = (256 : Int) ^ (k + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hPow]

private theorem writeBytes_readBytes_eq_inside (m1 m2 : Mem) (addr : Int) :
    ∀ (w : Nat),
      (∀ i : Nat, i < w → 0 ≤ m1 (addr + (i : Int)) ∧ m1 (addr + (i : Int)) < 256) →
      ∀ (a : Int), addr ≤ a → a < addr + (w : Int) →
        writeBytes m2 addr w (readBytes m1 addr w) a = m1 a
  | 0, _, a, hLo, hHi => by omega
  | k + 1, hValid, a, hLo, hHi => by
      have hb0 : 0 ≤ m1 addr ∧ m1 addr < 256 := by
        have h := hValid 0 (by omega)
        simpa using h
      have hMod : (m1 addr + 256 * readBytes m1 (addr + 1) k) % 256 = m1 addr := by omega
      have hDiv : (m1 addr + 256 * readBytes m1 (addr + 1) k) / 256 =
          readBytes m1 (addr + 1) k := by omega
      simp only [readBytes, writeBytes, hMod, hDiv]
      by_cases hEq : a = addr
      · subst hEq
        rw [writeBytes_outside (updateMemByte m2 a (m1 a)) (a + 1) k
              (readBytes m1 (a + 1) k) a (by omega)]
        simp [updateMemByte]
      · have hValid' : ∀ i : Nat, i < k →
            0 ≤ m1 ((addr + 1) + (i : Int)) ∧ m1 ((addr + 1) + (i : Int)) < 256 := by
          intro i hi
          have h := hValid (i + 1) (by omega)
          have hAddr : addr + ((i + 1 : Nat) : Int) = (addr + 1) + (i : Int) := by omega
          rw [← hAddr]
          exact h
        exact writeBytes_readBytes_eq_inside m1 (updateMemByte m2 addr (m1 addr))
          (addr + 1) k hValid' a (by omega) (by omega)

private theorem regionRodata_false_of_all
    (isRodata : Addr → Bool) (addr : Int) :
    ∀ (w : Nat),
      (∀ i : Nat, i < w → isRodata (addr + (i : Int)) = false) →
      regionRodata isRodata addr w = false
  | 0, _ => rfl
  | k + 1, hAll => by
      simp only [regionRodata]
      have h0 : isRodata addr = false := by
        have h := hAll 0 (by omega)
        simpa using h
      have hRest : regionRodata isRodata (addr + 1) k = false := by
        apply regionRodata_false_of_all isRodata (addr + 1) k
        intro i hi
        have h := hAll (i + 1) (by omega)
        have hAddr : addr + ((i + 1 : Nat) : Int) = (addr + 1) + (i : Int) := by omega
        rw [← hAddr]
        exact h
      simp [h0, hRest]

/-! ### Loop IR, CFG Dominance Metadata, and Store-Sinking Transformation -/

/-- Loop-body IR instruction modeling `ir_opt_store_sink.zed`. -/
inductive LoopInst where
  | load   (dst : Nat) (addr : Addr) (width : Nat)
  | store  (addr : Addr) (width : Nat) (src : Nat)
  | alu    (dst : Nat) (fn : RegEnv → Int)
  | branch (cond : RegEnv → Bool) (thenBody elseBody : List LoopInst)
  | call   (effect : Mem → RegEnv → MemOutcome (Mem × RegEnv))
  | wipe   (addr : Addr) (width : Nat)

/-- CFG metadata for a counted loop targeted by store sinking:
    - `base`, `off`: loop-invariant accumulator address `(base, off)` (8-byte slot)
    - `headerBlk`, `storeBlk`, `exitBlk`: loop header, accumulator store block, exit block
    - `exitPreds`: CFG predecessors of `exitBlk`
    - `backedgeSrcs`: blocks containing backedges to `headerBlk`
    - `dominates`: CFG dominance predicate (`dominates a b` = block `a` dominates block `b`). -/
structure LoopCfg where
  base         : Addr
  off          : Int
  headerBlk    : Nat
  storeBlk     : Nat
  exitBlk      : Nat
  exitPreds    : List Nat
  backedgeSrcs : List Nat
  dominates    : Nat → Nat → Bool

/-- Target 8-byte accumulator byte address `base + off`. -/
def LoopCfg.slotAddr (cfg : LoopCfg) : Addr := cfg.base + cfg.off

/-- Unique single-predecessor exit block (`exitBlk` is entered solely from `headerBlk`). -/
def SinglePredExit (cfg : LoopCfg) : Prop :=
  cfg.exitPreds = [cfg.headerBlk]

/-- The store block dominates every loop backedge (and the loop has at least one backedge). -/
def StoreDominatesAllBackedges (cfg : LoopCfg) : Prop :=
  cfg.backedgeSrcs ≠ [] ∧ ∀ b ∈ cfg.backedgeSrcs, cfg.dominates cfg.storeBlk b = true

/-- Segment coherence: all `w` bytes of `(base + off)` lie in the same segment as `base`. -/
def SameSegment (isRodata : Addr → Bool) (base : Addr) (off : Int) (w : Nat) : Prop :=
  ∀ i : Nat, i < w → isRodata (base + off + (i : Int)) = isRodata base

/-- Pure expression independence from the promoted scalar accumulator register `accReg`. -/
def PureIndepOf {α : Type} (f : RegEnv → α) (accReg : Nat) : Prop :=
  ∀ e1 e2 : RegEnv, (∀ r, r ≠ accReg → e1 r = e2 r) → f e1 = f e2

/-- No `call` or `wipe` instruction occurs anywhere in a loop body. -/
def NoCallsOrWipes : List LoopInst → Prop
  | [] => True
  | .call _ :: _ => False
  | .wipe _ _ :: _ => False
  | .branch _ t e :: rest => NoCallsOrWipes t ∧ NoCallsOrWipes e ∧ NoCallsOrWipes rest
  | _ :: rest => NoCallsOrWipes rest

/-- Exact-slot or strictly non-overlapping byte-range predicate relative to `(slotAddr, 8)`. -/
def ExactOrDisjointAccess (slotAddr : Addr) (addr : Addr) (w : Nat) : Prop :=
  (addr = slotAddr ∧ w = 8) ∨
  (addr + (w : Int) ≤ slotAddr ∨ slotAddr + 8 ≤ addr)

/-- Every memory load/store in the loop body is either an exact 8-byte `(base, off)` access
    or strictly non-overlapping with `[base + off, base + off + 8)`. -/
def AllAccessesExactOrDisjoint (slotAddr : Addr) : List LoopInst → Prop
  | [] => True
  | .load _ a w :: rest => ExactOrDisjointAccess slotAddr a w ∧ AllAccessesExactOrDisjoint slotAddr rest
  | .store a w _ :: rest => ExactOrDisjointAccess slotAddr a w ∧ AllAccessesExactOrDisjoint slotAddr rest
  | .branch _ t e :: rest =>
      AllAccessesExactOrDisjoint slotAddr t ∧
      AllAccessesExactOrDisjoint slotAddr e ∧
      AllAccessesExactOrDisjoint slotAddr rest
  | _ :: rest => AllAccessesExactOrDisjoint slotAddr rest

/-- Freshness of the promoted accumulator register `accReg` in the original loop body. -/
def FreshAccReg (accReg : Nat) : List LoopInst → Prop
  | [] => True
  | .load dst _ _ :: rest => dst ≠ accReg ∧ FreshAccReg accReg rest
  | .store _ _ src :: rest => src ≠ accReg ∧ FreshAccReg accReg rest
  | .alu dst fn :: rest => dst ≠ accReg ∧ PureIndepOf fn accReg ∧ FreshAccReg accReg rest
  | .branch cond t e :: rest =>
      PureIndepOf cond accReg ∧
      FreshAccReg accReg t ∧
      FreshAccReg accReg e ∧
      FreshAccReg accReg rest
  | .call _ :: rest => FreshAccReg accReg rest
  | .wipe _ _ :: rest => FreshAccReg accReg rest

/-- Structural dominance witness inside the loop body: every path through the iteration
    executes an 8-byte store to `slotAddr` (modeling that `storeBlk` dominates all backedges). -/
def BodyAlwaysStoresSlot (slotAddr : Addr) : List LoopInst → Prop
  | [] => False
  | .store a w _ :: rest => (a = slotAddr ∧ w = 8) ∨ BodyAlwaysStoresSlot slotAddr rest
  | .branch _ t e :: rest =>
      (BodyAlwaysStoresSlot slotAddr t ∧ BodyAlwaysStoresSlot slotAddr e) ∨
      BodyAlwaysStoresSlot slotAddr rest
  | _ :: rest => BodyAlwaysStoresSlot slotAddr rest

/-- Big-step operational semantics of a loop body (structurally recursive on `List LoopInst`). -/
def execLoopBody (isRodata : Addr → Bool) :
    List LoopInst → Mem → RegEnv → MemOutcome (Mem × RegEnv)
  | [], m, env => .ok (m, env)
  | .load dst addr w :: rest, m, env =>
      execLoopBody isRodata rest m (updateRegEnv env dst (readBytes m addr w))
  | .store addr w src :: rest, m, env =>
      match storeChecked isRodata m addr w (env src) with
      | .segfaultRodata => .segfaultRodata
      | .ok m' => execLoopBody isRodata rest m' env
  | .alu dst fn :: rest, m, env =>
      execLoopBody isRodata rest m (updateRegEnv env dst (fn env))
  | .branch cond t e :: rest, m, env =>
      let brRes :=
        if cond env then
          execLoopBody isRodata t m env
        else
          execLoopBody isRodata e m env
      match brRes with
      | .segfaultRodata => .segfaultRodata
      | .ok (m', env') => execLoopBody isRodata rest m' env'
  | .call eff :: rest, m, env =>
      match eff m env with
      | .segfaultRodata => .segfaultRodata
      | .ok (m', env') => execLoopBody isRodata rest m' env'
  | .wipe addr w :: rest, m, env =>
      match storeChecked isRodata m addr w 0 with
      | .segfaultRodata => .segfaultRodata
      | .ok m' => execLoopBody isRodata rest m' env

/-- Counted loop execution: runs `body` for `trips` iterations. -/
def runCountedLoop (isRodata : Addr → Bool) (body : List LoopInst) :
    Nat → Mem → RegEnv → MemOutcome (Mem × RegEnv)
  | 0, m, env => .ok (m, env)
  | n + 1, m, env =>
      match execLoopBody isRodata body m env with
      | .segfaultRodata => .segfaultRodata
      | .ok (m', env') => runCountedLoop isRodata body n m' env'

/-- Register-promotion rewrite of a loop body for exact 8-byte slot `(slotAddr, 8)`:
    - exact-slot 8-byte loads become register reads from `accReg`
    - exact-slot 8-byte stores become register updates to `accReg` (truncated to 64 bits)
    - disjoint accesses and pure ALU ops are preserved unchanged. -/
def promoteBody (slotAddr : Addr) (accReg : Nat) : List LoopInst → List LoopInst
  | [] => []
  | .load dst addr w :: rest =>
      let inst' :=
        if addr == slotAddr && w == 8 then
          .alu dst (fun env => env accReg)
        else
          .load dst addr w
      inst' :: promoteBody slotAddr accReg rest
  | .store addr w src :: rest =>
      let inst' :=
        if addr == slotAddr && w == 8 then
          .alu accReg (fun env => (env src) % ((256 : Int) ^ 8))
        else
          .store addr w src
      inst' :: promoteBody slotAddr accReg rest
  | .alu dst fn :: rest =>
      .alu dst fn :: promoteBody slotAddr accReg rest
  | .branch cond t e :: rest =>
      .branch cond (promoteBody slotAddr accReg t) (promoteBody slotAddr accReg e) ::
        promoteBody slotAddr accReg rest
  | .call eff :: rest =>
      .call eff :: promoteBody slotAddr accReg rest
  | .wipe addr w :: rest =>
      .wipe addr w :: promoteBody slotAddr accReg rest

/-- Store-sunk + register-promoted counted loop:
    1. Preheader hoists the initial 8-byte load from `slotAddr` into `accReg`.
    2. Loop runs `trips` iterations of `promoteBody slotAddr accReg body`.
    3. Unique exit block sinks the final 8-byte store of `accReg` to `slotAddr`. -/
def runSunkLoop (isRodata : Addr → Bool) (slotAddr : Addr) (accReg : Nat)
    (body : List LoopInst) (trips : Nat) (m0 : Mem) (env0 : RegEnv) :
    MemOutcome (Mem × RegEnv) :=
  let preheaderEnv := updateRegEnv env0 accReg (readBytes m0 slotAddr 8)
  match runCountedLoop isRodata (promoteBody slotAddr accReg body) trips m0 preheaderEnv with
  | .segfaultRodata => .segfaultRodata
  | .ok (mLoop, envLoop) =>
      match storeChecked isRodata mLoop slotAddr 8 (envLoop accReg) with
      | .segfaultRodata => .segfaultRodata
      | .ok mFinal => .ok (mFinal, envLoop)

/-- Exit-predecessor-aware execution of the sunk exit block:
    entering `exitBlk` from `cfg.headerBlk` executes the promoted loop + sunk store,
    whereas entering `exitBlk` from any non-header predecessor bypasses the preheader load! -/
def runSunkLoopFromExitPred (isRodata : Addr → Bool) (cfg : LoopCfg) (accReg : Nat)
    (body : List LoopInst) (trips : Nat) (exitPred : Nat) (m0 : Mem) (env0 : RegEnv) :
    MemOutcome (Mem × RegEnv) :=
  if exitPred = cfg.headerBlk then
    runSunkLoop isRodata cfg.slotAddr accReg body trips m0 env0
  else
    match storeChecked isRodata m0 cfg.slotAddr 8 (env0 accReg) with
    | .segfaultRodata => .segfaultRodata
    | .ok mBad => .ok (mBad, env0)

/-! ### Dominance-to-Writability Lemma (Why `n ≥ 1` Differs from `n = 0`) -/

private theorem execLoopBody_alwaysStores_not_rodata
    (isRodata : Addr → Bool) (slotAddr : Addr) :
    ∀ (body : List LoopInst) (m m' : Mem) (env env' : RegEnv),
      BodyAlwaysStoresSlot slotAddr body →
      execLoopBody isRodata body m env = .ok (m', env') →
      regionRodata isRodata slotAddr 8 = false
  | [], _, _, _, _, hDom, _ => by
      simp [BodyAlwaysStoresSlot] at hDom
  | .load _ _ _ :: rest, m, m', env, env', hDom, hExec => by
      simp only [BodyAlwaysStoresSlot] at hDom
      simp only [execLoopBody] at hExec
      exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr rest m m' _ env' hDom hExec
  | .store a w src :: rest, m, m', env, env', hDom, hExec => by
      simp only [BodyAlwaysStoresSlot] at hDom
      simp only [execLoopBody, storeChecked] at hExec
      cases hRo : regionRodata isRodata a w with
      | true =>
          rw [hRo] at hExec
          simp at hExec
      | false =>
          rw [hRo] at hExec
          simp only [Bool.false_eq_true, ite_false] at hExec
          cases hDom with
          | inl hMatch =>
              rcases hMatch with ⟨rfl, rfl⟩
              exact hRo
          | inr hRest =>
              exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr rest _ m' env env'
                hRest hExec
  | .alu _ _ :: rest, m, m', env, env', hDom, hExec => by
      simp only [BodyAlwaysStoresSlot] at hDom
      simp only [execLoopBody] at hExec
      exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr rest m m' _ env' hDom hExec
  | .branch cond t e :: rest, m, m', env, env', hDom, hExec => by
      simp only [BodyAlwaysStoresSlot] at hDom
      simp only [execLoopBody] at hExec
      cases hCond : cond env with
      | true =>
          rw [hCond] at hExec
          simp only [ite_true] at hExec
          cases hBr : execLoopBody isRodata t m env with
          | segfaultRodata => rw [hBr] at hExec; contradiction
          | ok st =>
              rcases st with ⟨m1, env1⟩
              rw [hBr] at hExec
              cases hDom with
              | inl hBoth =>
                  exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr t m m1 env env1
                    hBoth.1 hBr
              | inr hRest =>
                  exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr rest m1 m' env1 env'
                    hRest hExec
      | false =>
          rw [hCond] at hExec
          simp only [Bool.false_eq_true, ite_false] at hExec
          cases hBr : execLoopBody isRodata e m env with
          | segfaultRodata => rw [hBr] at hExec; contradiction
          | ok st =>
              rcases st with ⟨m1, env1⟩
              rw [hBr] at hExec
              cases hDom with
              | inl hBoth =>
                  exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr e m m1 env env1
                    hBoth.2 hBr
              | inr hRest =>
                  exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr rest m1 m' env1 env'
                    hRest hExec
  | .call eff :: rest, m, m', env, env', hDom, hExec => by
      simp only [BodyAlwaysStoresSlot] at hDom
      simp only [execLoopBody] at hExec
      cases hEff : eff m env with
      | segfaultRodata => rw [hEff] at hExec; contradiction
      | ok st =>
          rcases st with ⟨m1, env1⟩
          rw [hEff] at hExec
          exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr rest m1 m' env1 env'
            hDom hExec
  | .wipe a w :: rest, m, m', env, env', hDom, hExec => by
      simp only [BodyAlwaysStoresSlot] at hDom
      simp only [execLoopBody] at hExec
      cases hW : storeChecked isRodata m a w 0 with
      | segfaultRodata => rw [hW] at hExec; contradiction
      | ok m1 =>
          rw [hW] at hExec
          exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr rest m1 m' env env'
            hDom hExec

/-- Theorem 1a (`body_always_stores_implies_not_rodata`):
    When the store block dominates all backedges (`BodyAlwaysStoresSlot`), any non-trapping
    execution with `trips ≥ 1` proves that the 8-byte slot `(base, off)` is not in `.rodata`.
    (For `trips = 0`, this cannot be concluded — which is why `!isRodata base` is mandatory!) -/
theorem body_always_stores_implies_not_rodata
    (isRodata : Addr → Bool) (slotAddr : Addr) (body : List LoopInst)
    (trips : Nat) (hPos : trips ≥ 1) (m0 mFinal : Mem) (env0 envFinal : RegEnv)
    (hDom : BodyAlwaysStoresSlot slotAddr body)
    (hOk : runCountedLoop isRodata body trips m0 env0 = .ok (mFinal, envFinal)) :
    regionRodata isRodata slotAddr 8 = false := by
  cases trips with
  | zero => omega
  | succ k =>
      simp only [runCountedLoop] at hOk
      cases hStep : execLoopBody isRodata body m0 env0 with
      | segfaultRodata => rw [hStep] at hOk; contradiction
      | ok st =>
          rcases st with ⟨m1, env1⟩
          exact execLoopBody_alwaysStores_not_rodata isRodata slotAddr body m0 m1 env0 env1
            hDom hStep

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.body_always_stores_implies_not_rodata' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.body_always_stores_implies_not_rodata

/-! ### Bisimulation Invariant & Main Store-Sinking Theorem -/

/-- Bisimulation between original heap-updating loop state `(mOrig, envOrig)` and
    register-promoted loop state `(mOpt, envOpt)`:
    1. Memory agrees byte-for-byte outside `[slotAddr, slotAddr + 8)`.
    2. `envOpt accReg` holds the exact 8-byte value currently stored at `slotAddr` in `mOrig`.
    3. All non-accumulator registers agree.
    4. Both heaps remain canonical byte memories (`0 ≤ byte < 256`). -/
structure SinkSim (slotAddr : Addr) (accReg : Nat)
    (mOrig mOpt : Mem) (envOrig envOpt : RegEnv) : Prop where
  memOutside : ∀ a : Int, (a < slotAddr ∨ slotAddr + 8 ≤ a) → mOrig a = mOpt a
  accEq      : envOpt accReg = readBytes mOrig slotAddr 8
  regEq      : ∀ r : Nat, r ≠ accReg → envOrig r = envOpt r
  validOrig  : ValidByteMem mOrig
  validOpt   : ValidByteMem mOpt

private theorem execLoopBody_sink_sim
    (isRodata : Addr → Bool) (slotAddr : Int) (accReg : Nat)
    (hSlotWritable : regionRodata isRodata slotAddr 8 = false) :
    ∀ (body : List LoopInst) (mOrig mOpt : Mem) (envOrig envOpt : RegEnv),
      NoCallsOrWipes body →
      AllAccessesExactOrDisjoint slotAddr body →
      FreshAccReg accReg body →
      SinkSim slotAddr accReg mOrig mOpt envOrig envOpt →
      match execLoopBody isRodata body mOrig envOrig,
            execLoopBody isRodata (promoteBody slotAddr accReg body) mOpt envOpt with
      | .segfaultRodata, .segfaultRodata => True
      | .ok (m1, e1), .ok (m2, e2) => SinkSim slotAddr accReg m1 m2 e1 e2
      | _, _ => False
  | [], mOrig, mOpt, envOrig, envOpt, _, _, _, hSim => by
      simpa [execLoopBody, promoteBody] using hSim
  | .load dst addr w :: rest, mOrig, mOpt, envOrig, envOpt, hNoCall, hAcc, hFresh, hSim => by
      simp only [NoCallsOrWipes] at hNoCall
      simp only [AllAccessesExactOrDisjoint] at hAcc
      simp only [FreshAccReg] at hFresh
      rcases hAcc with ⟨hAccHead, hAccRest⟩
      rcases hFresh with ⟨hDstNe, hFreshRest⟩
      simp only [execLoopBody, promoteBody]
      by_cases hExact : addr = slotAddr ∧ w = 8
      · rcases hExact with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ite_true, execLoopBody]
        have hSim' : SinkSim addr accReg mOrig mOpt
            (updateRegEnv envOrig dst (readBytes mOrig addr 8))
            (updateRegEnv envOpt dst (envOpt accReg)) :=
          { memOutside := hSim.memOutside
            accEq := by simp [updateRegEnv, hDstNe.symm, hSim.accEq]
            regEq := by
              intro r hr
              simp only [updateRegEnv]
              split
              · exact hSim.accEq.symm
              · exact hSim.regEq r hr
            validOrig := hSim.validOrig
            validOpt := hSim.validOpt }
        exact execLoopBody_sink_sim isRodata addr accReg hSlotWritable rest _ _ _ _
          hNoCall hAccRest hFreshRest hSim'
      · have hDisj : (addr : Int) + (w : Int) ≤ slotAddr ∨ slotAddr + 8 ≤ (addr : Int) := by
          cases hAccHead with
          | inl h => exact False.elim (hExact h)
          | inr h => exact h
        have hCondFalse : (addr == slotAddr && w == 8) = false := by
          cases h1 : (addr == slotAddr) <;> cases h2 : (w == 8)
          · rfl
          · rfl
          · rfl
          · exfalso
            exact hExact ⟨eq_of_beq h1, eq_of_beq h2⟩
        simp only [hCondFalse, Bool.false_eq_true, ite_false, execLoopBody]
        have hReadEq : readBytes mOrig addr w = readBytes mOpt addr w := by
          apply readBytes_congr
          intro a hLo hHi
          exact hSim.memOutside a (by dsimp only [Addr] at *; omega)
        have hSim' : SinkSim slotAddr accReg mOrig mOpt
            (updateRegEnv envOrig dst (readBytes mOrig addr w))
            (updateRegEnv envOpt dst (readBytes mOpt addr w)) :=
          { memOutside := hSim.memOutside
            accEq := by simp [updateRegEnv, hDstNe.symm, hSim.accEq]
            regEq := by
              intro r hr
              simp only [updateRegEnv]
              split
              · exact hReadEq
              · exact hSim.regEq r hr
            validOrig := hSim.validOrig
            validOpt := hSim.validOpt }
        exact execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable rest _ _ _ _
          hNoCall hAccRest hFreshRest hSim'
  | .store addr w src :: rest, mOrig, mOpt, envOrig, envOpt, hNoCall, hAcc, hFresh, hSim => by
      simp only [NoCallsOrWipes] at hNoCall
      simp only [AllAccessesExactOrDisjoint] at hAcc
      simp only [FreshAccReg] at hFresh
      rcases hAcc with ⟨hAccHead, hAccRest⟩
      rcases hFresh with ⟨hSrcNe, hFreshRest⟩
      have hSrcEq : envOrig src = envOpt src := hSim.regEq src hSrcNe
      simp only [execLoopBody, promoteBody]
      by_cases hExact : addr = slotAddr ∧ w = 8
      · rcases hExact with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ite_true, execLoopBody, storeChecked,
                   hSlotWritable, Bool.false_eq_true, ite_false]
        have hSim' : SinkSim addr accReg
            (writeBytes mOrig addr 8 (envOrig src)) mOpt
            envOrig (updateRegEnv envOpt accReg ((envOpt src) % ((256 : Int) ^ 8))) :=
          { memOutside := by
              intro a hOut
              rw [writeBytes_outside mOrig addr 8 (envOrig src) a hOut]
              exact hSim.memOutside a hOut
            accEq := by
              simp only [updateRegEnv, ite_true]
              rw [readBytes_writeBytes_same, hSrcEq]
            regEq := by
              intro r hr
              simp only [updateRegEnv, hr, ite_false]
              exact hSim.regEq r hr
            validOrig := writeBytes_valid mOrig hSim.validOrig addr 8 (envOrig src)
            validOpt := hSim.validOpt }
        exact execLoopBody_sink_sim isRodata addr accReg hSlotWritable rest _ _ _ _
          hNoCall hAccRest hFreshRest hSim'
      · have hDisj : (addr : Int) + (w : Int) ≤ slotAddr ∨ slotAddr + 8 ≤ (addr : Int) := by
          cases hAccHead with
          | inl h => exact False.elim (hExact h)
          | inr h => exact h
        have hCondFalse : (addr == slotAddr && w == 8) = false := by
          cases h1 : (addr == slotAddr) <;> cases h2 : (w == 8)
          · rfl
          · rfl
          · rfl
          · exfalso
            exact hExact ⟨eq_of_beq h1, eq_of_beq h2⟩
        simp only [hCondFalse, Bool.false_eq_true, ite_false, execLoopBody, storeChecked]
        cases hRo : regionRodata isRodata addr w with
        | true => simp
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hSim' : SinkSim slotAddr accReg
                (writeBytes mOrig addr w (envOrig src))
                (writeBytes mOpt addr w (envOpt src))
                envOrig envOpt :=
              { memOutside := by
                  intro a hOut
                  by_cases hIn : (addr : Int) ≤ a ∧ a < (addr : Int) + (w : Int)
                  · rw [hSrcEq]
                    have hSameInside : ∀ (mA mB : Mem) (baseA : Int) (k : Nat) (v : Int) (x : Int),
                        baseA ≤ x → x < baseA + (k : Int) →
                        writeBytes mA baseA k v x = writeBytes mB baseA k v x := by
                      intro mA mB baseA k
                      induction k generalizing mA mB baseA with
                      | zero => intro _ x h1 h2; omega
                      | succ n ih =>
                          intro v x h1 h2
                          simp only [writeBytes]
                          by_cases hx : x = baseA
                          · subst hx
                            rw [writeBytes_outside _ (x + 1) n (v / 256) x (by omega)]
                            rw [writeBytes_outside _ (x + 1) n (v / 256) x (by omega)]
                            simp [updateMemByte]
                          · exact ih (updateMemByte mA baseA (v % 256))
                              (updateMemByte mB baseA (v % 256)) (baseA + 1) (v / 256) x
                              (by omega) (by omega)
                    exact hSameInside mOrig mOpt addr w (envOpt src) a hIn.1 hIn.2
                  · have hOutW : a < (addr : Int) ∨ (addr : Int) + (w : Int) ≤ a := by
                      dsimp only [Addr] at *
                      omega
                    rw [writeBytes_outside mOrig addr w (envOrig src) a hOutW]
                    rw [writeBytes_outside mOpt addr w (envOpt src) a hOutW]
                    exact hSim.memOutside a hOut
                accEq := by
                  rw [readBytes_writeBytes_disjoint mOrig addr slotAddr w 8 (envOrig src) hDisj]
                  exact hSim.accEq
                regEq := hSim.regEq
                validOrig := writeBytes_valid mOrig hSim.validOrig addr w (envOrig src)
                validOpt := writeBytes_valid mOpt hSim.validOpt addr w (envOpt src) }
            exact execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable rest _ _ _ _
              hNoCall hAccRest hFreshRest hSim'
  | .alu dst fn :: rest, mOrig, mOpt, envOrig, envOpt, hNoCall, hAcc, hFresh, hSim => by
      simp only [NoCallsOrWipes] at hNoCall
      simp only [AllAccessesExactOrDisjoint] at hAcc
      simp only [FreshAccReg] at hFresh
      rcases hFresh with ⟨hDstNe, hIndep, hFreshRest⟩
      simp only [execLoopBody, promoteBody]
      have hFnEq : fn envOrig = fn envOpt := hIndep envOrig envOpt hSim.regEq
      have hSim' : SinkSim slotAddr accReg mOrig mOpt
          (updateRegEnv envOrig dst (fn envOrig))
          (updateRegEnv envOpt dst (fn envOpt)) :=
        { memOutside := hSim.memOutside
          accEq := by simp [updateRegEnv, hDstNe.symm, hSim.accEq]
          regEq := by
            intro r hr
            simp only [updateRegEnv]
            split
            · exact hFnEq
            · exact hSim.regEq r hr
          validOrig := hSim.validOrig
          validOpt := hSim.validOpt }
      exact execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable rest _ _ _ _
        hNoCall hAcc hFreshRest hSim'
  | .branch cond t e :: rest, mOrig, mOpt, envOrig, envOpt, hNoCall, hAcc, hFresh, hSim => by
      simp only [NoCallsOrWipes] at hNoCall
      simp only [AllAccessesExactOrDisjoint] at hAcc
      simp only [FreshAccReg] at hFresh
      rcases hNoCall with ⟨hNoT, hNoE, hNoR⟩
      rcases hAcc with ⟨hAccT, hAccE, hAccR⟩
      rcases hFresh with ⟨hCondIndep, hFreshT, hFreshE, hFreshR⟩
      have hCondEq : cond envOrig = cond envOpt := hCondIndep envOrig envOpt hSim.regEq
      simp only [execLoopBody, promoteBody, ← hCondEq]
      cases hC : cond envOrig with
      | true =>
          simp only [ite_true]
          have hBr := execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable
            t mOrig mOpt envOrig envOpt hNoT hAccT hFreshT hSim
          cases h1 : execLoopBody isRodata t mOrig envOrig with
          | segfaultRodata =>
              cases h2 : execLoopBody isRodata (promoteBody slotAddr accReg t) mOpt envOpt with
              | segfaultRodata => trivial
              | ok st2 => rw [h1, h2] at hBr; exact False.elim hBr
          | ok st1 =>
              rcases st1 with ⟨m1, e1⟩
              cases h2 : execLoopBody isRodata (promoteBody slotAddr accReg t) mOpt envOpt with
              | segfaultRodata => rw [h1, h2] at hBr; exact False.elim hBr
              | ok st2 =>
                  rcases st2 with ⟨m2, e2⟩
                  rw [h1, h2] at hBr
                  exact execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable
                    rest m1 m2 e1 e2 hNoR hAccR hFreshR hBr
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hBr := execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable
            e mOrig mOpt envOrig envOpt hNoE hAccE hFreshE hSim
          cases h1 : execLoopBody isRodata e mOrig envOrig with
          | segfaultRodata =>
              cases h2 : execLoopBody isRodata (promoteBody slotAddr accReg e) mOpt envOpt with
              | segfaultRodata => trivial
              | ok st2 => rw [h1, h2] at hBr; exact False.elim hBr
          | ok st1 =>
              rcases st1 with ⟨m1, e1⟩
              cases h2 : execLoopBody isRodata (promoteBody slotAddr accReg e) mOpt envOpt with
              | segfaultRodata => rw [h1, h2] at hBr; exact False.elim hBr
              | ok st2 =>
                  rcases st2 with ⟨m2, e2⟩
                  rw [h1, h2] at hBr
                  exact execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable
                    rest m1 m2 e1 e2 hNoR hAccR hFreshR hBr
  | .call _ :: _, _, _, _, _, hNoCall, _, _, _ => by
      simp [NoCallsOrWipes] at hNoCall
  | .wipe _ _ :: _, _, _, _, _, hNoCall, _, _, _ => by
      simp [NoCallsOrWipes] at hNoCall

private theorem runCountedLoop_sink_sim
    (isRodata : Addr → Bool) (slotAddr : Int) (accReg : Nat) (body : List LoopInst)
    (hSlotWritable : regionRodata isRodata slotAddr 8 = false)
    (hNoCall : NoCallsOrWipes body)
    (hAcc : AllAccessesExactOrDisjoint slotAddr body)
    (hFresh : FreshAccReg accReg body) :
    ∀ (trips : Nat) (mOrig mOpt : Mem) (envOrig envOpt : RegEnv),
      SinkSim slotAddr accReg mOrig mOpt envOrig envOpt →
      match runCountedLoop isRodata body trips mOrig envOrig,
            runCountedLoop isRodata (promoteBody slotAddr accReg body) trips mOpt envOpt with
      | .segfaultRodata, .segfaultRodata => True
      | .ok (m1, e1), .ok (m2, e2) => SinkSim slotAddr accReg m1 m2 e1 e2
      | _, _ => False
  | 0, _, _, _, _, hSim => by
      simpa [runCountedLoop] using hSim
  | k + 1, mOrig, mOpt, envOrig, envOpt, hSim => by
      simp only [runCountedLoop]
      have hStep := execLoopBody_sink_sim isRodata slotAddr accReg hSlotWritable
        body mOrig mOpt envOrig envOpt hNoCall hAcc hFresh hSim
      cases h1 : execLoopBody isRodata body mOrig envOrig with
      | segfaultRodata =>
          cases h2 : execLoopBody isRodata (promoteBody slotAddr accReg body) mOpt envOpt with
          | segfaultRodata => trivial
          | ok st2 => rw [h1, h2] at hStep; exact False.elim hStep
      | ok st1 =>
          rcases st1 with ⟨m1, e1⟩
          cases h2 : execLoopBody isRodata (promoteBody slotAddr accReg body) mOpt envOpt with
          | segfaultRodata => rw [h1, h2] at hStep; exact False.elim hStep
          | ok st2 =>
              rcases st2 with ⟨m2, e2⟩
              rw [h1, h2] at hStep
              exact runCountedLoop_sink_sim isRodata slotAddr accReg body
                hSlotWritable hNoCall hAcc hFresh k m1 m2 e1 e2 hStep

/-- Theorem 1 (`store_sink_loop_sound`):
    When `cfg.base` is loop-invariant, `isRodata cfg.base = false` (with segment coherence),
    all loop memory accesses are either exact 8-byte `(base, off)` or non-overlapping,
    no calls/wipes exist in the loop, the exit block has a single predecessor (`headerBlk`),
    and the store block dominates all backedges:
      1. For EVERY CFG predecessor `exitPred ∈ cfg.exitPreds` and ALL trip counts `trips : Nat`,
         hoisting the initial load to the preheader, threading the accumulator in `accReg`,
         and sinking the final store to the unique exit block produces the EXACT same outcome,
         the EXACT same final heap `mSunk = mOrig`, and identical non-accumulator registers.
      2. For zero-trip loops (`trips = 0`), the transformed loop never faults and restores
         the exact initial heap `m0`.
      3. For positive-trip non-trapping loops (`trips ≥ 1`) whose body reflects store dominance,
         the original loop executed the dominating store block without faulting on `.rodata`. -/
theorem store_sink_loop_sound
    (isRodata : Addr → Bool) (cfg : LoopCfg) (accReg : Nat)
    (body : List LoopInst) (trips : Nat) (m0 : Mem) (env0 : RegEnv)
    (hValidMem : ValidByteMem m0)
    (hNotRodata : isRodata cfg.base = false)
    (hSameSeg : SameSegment isRodata cfg.base cfg.off 8)
    (hSingleExit : SinglePredExit cfg)
    (hDomBackedges : StoreDominatesAllBackedges cfg)
    (hDomSound : (∀ b ∈ cfg.backedgeSrcs, cfg.dominates cfg.storeBlk b = true) →
      BodyAlwaysStoresSlot cfg.slotAddr body)
    (hNoCalls : NoCallsOrWipes body)
    (hAccesses : AllAccessesExactOrDisjoint cfg.slotAddr body)
    (hFresh : FreshAccReg accReg body) :
    (∀ exitPred ∈ cfg.exitPreds,
      match runCountedLoop isRodata body trips m0 env0,
            runSunkLoopFromExitPred isRodata cfg accReg body trips exitPred m0 env0 with
      | .segfaultRodata, .segfaultRodata => True
      | .ok (mOrig, eOrig), .ok (mSunk, eSunk) =>
          mSunk = mOrig ∧ (∀ r, r ≠ accReg → eSunk r = eOrig r)
      | _, _ => False) ∧
    (trips = 0 →
      runSunkLoop isRodata cfg.slotAddr accReg body 0 m0 env0 =
        .ok (m0, updateRegEnv env0 accReg (readBytes m0 cfg.slotAddr 8))) ∧
    (∀ mFin eFin, trips ≥ 1 →
      runCountedLoop isRodata body trips m0 env0 = .ok (mFin, eFin) →
      regionRodata isRodata cfg.slotAddr 8 = false) := by
  have hSlotNotRo : regionRodata isRodata cfg.slotAddr 8 = false := by
    apply regionRodata_false_of_all
    intro i hi
    have h := hSameSeg i hi
    rw [hNotRodata] at h
    exact h
  have hInitSim : SinkSim cfg.slotAddr accReg m0 m0 env0
      (updateRegEnv env0 accReg (readBytes m0 cfg.slotAddr 8)) :=
    { memOutside := fun _ _ => rfl
      accEq := by simp [updateRegEnv]
      regEq := fun r hr => by simp [updateRegEnv, hr]
      validOrig := hValidMem
      validOpt := hValidMem }
  have hBodyStores : BodyAlwaysStoresSlot cfg.slotAddr body := hDomSound hDomBackedges.2
  refine ⟨?_, ?_, ?_⟩
  · intro exitPred hPredMem
    rw [hSingleExit] at hPredMem
    have hPredEq : exitPred = cfg.headerBlk := by
      simpa using hPredMem
    simp only [runSunkLoopFromExitPred, hPredEq, ite_true, runSunkLoop]
    have hLoop := runCountedLoop_sink_sim isRodata cfg.slotAddr accReg body
      hSlotNotRo hNoCalls hAccesses hFresh trips m0 m0 env0
      (updateRegEnv env0 accReg (readBytes m0 cfg.slotAddr 8)) hInitSim
    cases h1 : runCountedLoop isRodata body trips m0 env0 with
    | segfaultRodata =>
        cases h2 : runCountedLoop isRodata (promoteBody cfg.slotAddr accReg body) trips m0
            (updateRegEnv env0 accReg (readBytes m0 cfg.slotAddr 8)) with
        | segfaultRodata => trivial
        | ok st2 => rw [h1, h2] at hLoop; exact False.elim hLoop
    | ok st1 =>
        rcases st1 with ⟨mOrig, eOrig⟩
        cases h2 : runCountedLoop isRodata (promoteBody cfg.slotAddr accReg body) trips m0
            (updateRegEnv env0 accReg (readBytes m0 cfg.slotAddr 8)) with
        | segfaultRodata => rw [h1, h2] at hLoop; exact False.elim hLoop
        | ok st2 =>
            rcases st2 with ⟨mOpt, eOpt⟩
            rw [h1, h2] at hLoop
            simp only [storeChecked, hSlotNotRo, Bool.false_eq_true, ite_false]
            constructor
            · funext a
              dsimp only [Addr] at a
              by_cases hIn : (cfg.slotAddr : Int) ≤ a ∧ a < (cfg.slotAddr : Int) + 8
              · rw [hLoop.accEq]
                exact writeBytes_readBytes_eq_inside mOrig mOpt cfg.slotAddr 8
                  (fun i _ => hLoop.validOrig (cfg.slotAddr + (i : Int))) a hIn.1 hIn.2
              · have hOut : a < (cfg.slotAddr : Int) ∨ (cfg.slotAddr : Int) + 8 ≤ a := by
                  dsimp only [Addr] at *
                  omega
                rw [writeBytes_outside mOpt cfg.slotAddr 8 (eOpt accReg) a hOut]
                exact (hLoop.memOutside a hOut).symm
            · intro r hr
              exact (hLoop.regEq r hr).symm
  · intro _
    simp only [runSunkLoop, runCountedLoop, storeChecked, hSlotNotRo, Bool.false_eq_true,
               ite_false, updateRegEnv, ite_true]
    congr 1
    congr 1
    funext a
    dsimp only [Addr] at a
    by_cases hIn : (cfg.slotAddr : Int) ≤ a ∧ a < (cfg.slotAddr : Int) + 8
    · exact writeBytes_readBytes_eq_inside m0 m0 cfg.slotAddr 8
        (fun i _ => hValidMem (cfg.slotAddr + (i : Int))) a hIn.1 hIn.2
    · have hOut : a < (cfg.slotAddr : Int) ∨ (cfg.slotAddr : Int) + 8 ≤ a := by
        dsimp only [Addr] at *
        omega
      exact writeBytes_outside m0 cfg.slotAddr 8 (readBytes m0 cfg.slotAddr 8) a hOut
  · intro mFin eFin hPos hOk
    exact body_always_stores_implies_not_rodata isRodata cfg.slotAddr body trips hPos
      m0 mFin env0 eFin hBodyStores hOk

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.store_sink_loop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.store_sink_loop_sound

/-! ### Part 1 Negative Controls -/

/-- Negative Control 1 (`neg_store_sink_rodata_trap`):
    Sinking an 8-byte store to a read-only `.rodata` address on a zero-trip loop (`trips = 0`)
    traps with `.segfaultRodata` even though the original loop never executed a single store
    and returned `.ok (m0, env0)` without faulting. -/
theorem neg_store_sink_rodata_trap :
    let rodataAddr : Addr := 4096
    let isRodata : Addr → Bool := fun a => 4096 ≤ a && a < 8192
    let m0 : Mem := fun _ => 0
    let env0 : RegEnv := fun _ => 0
    let body : List LoopInst :=
      [ .load 0 rodataAddr 8
      , .alu 0 (fun env => env 0 + 1)
      , .store rodataAddr 8 0 ]
    runCountedLoop isRodata body 0 m0 env0 = .ok (m0, env0) ∧
    runSunkLoop isRodata rodataAddr 1 body 0 m0 env0 = .segfaultRodata := by
  constructor
  · rfl
  · simp [runSunkLoop, runCountedLoop, storeChecked, regionRodata]

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.neg_store_sink_rodata_trap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.neg_store_sink_rodata_trap

/-- Negative Control 2 (`neg_store_sink_partial_overlap_unsound`):
    A half-overlapping 4-byte load at `(base, off + 4)` inside the loop observes the freshly
    stored upper 32-bit half `7` in the original loop, but observes stale memory `0` if the
    8-byte store at `(base, off)` is unsoundly sunk to the loop exit block. -/
theorem neg_store_sink_partial_overlap_unsound :
    let base : Addr := 1000
    let off  : Int  := 0
    let slot : Addr := base + off
    let isRodata : Addr → Bool := fun _ => false
    let m0 : Mem := fun _ => 0
    let env0 : RegEnv := fun _ => 0
    -- Write 8-byte value `7 * 2^32 + 5` to `(base, off)`, then load 4 bytes at `(base, off + 4)`.
    let val64 : Int := 7 * (256 ^ 4) + 5
    let body : List LoopInst :=
      [ .alu 0 (fun _ => val64)
      , .store slot 8 0
      , .load 2 (slot + 4) 4 ]
    ∃ mOrig eOrig mSunk eSunk,
      runCountedLoop isRodata body 1 m0 env0 = .ok (mOrig, eOrig) ∧
      runSunkLoop isRodata slot 1 body 1 m0 env0 = .ok (mSunk, eSunk) ∧
      eOrig 2 = 7 ∧
      eSunk 2 = 0 ∧
      eOrig 2 ≠ eSunk 2 := by
  dsimp only
  let base : Addr := 1000
  let off  : Int  := 0
  let slot : Addr := base + off
  let isRodata : Addr → Bool := fun _ => false
  let m0 : Mem := fun _ => 0
  let env0 : RegEnv := fun _ => 0
  let val64 : Int := 7 * (256 ^ 4) + 5
  let body : List LoopInst :=
    [ .alu 0 (fun _ => val64)
    , .store slot 8 0
    , .load 2 (slot + 4) 4 ]
  cases hOrig : runCountedLoop isRodata body 1 m0 env0 with
  | segfaultRodata =>
      exfalso
      simp [runCountedLoop, execLoopBody, storeChecked, regionRodata, body, isRodata] at hOrig
  | ok pOrig =>
      cases hSunk : runSunkLoop isRodata slot 1 body 1 m0 env0 with
      | segfaultRodata =>
          exfalso
          simp [runSunkLoop, runCountedLoop, promoteBody, execLoopBody,
                storeChecked, regionRodata, body, isRodata, slot, base, off] at hSunk
      | ok pSunk =>
          rcases pOrig with ⟨mOrig, eOrig⟩
          rcases pSunk with ⟨mSunk, eSunk⟩
          refine ⟨mOrig, eOrig, mSunk, eSunk, rfl, rfl, ?_, ?_, ?_⟩
          · simp [runCountedLoop, execLoopBody, storeChecked, regionRodata,
                  body, isRodata, m0, env0, slot, base, off] at hOrig
            rcases hOrig with ⟨_, rfl⟩
            decide
          · simp [runSunkLoop, runCountedLoop, promoteBody, execLoopBody,
                  storeChecked, regionRodata, body, isRodata, m0, env0, slot, base, off] at hSunk
            rcases hSunk with ⟨_, rfl⟩
            decide
          · simp [runCountedLoop, execLoopBody, storeChecked, regionRodata,
                  body, isRodata, m0, env0, slot, base, off] at hOrig
            simp [runSunkLoop, runCountedLoop, promoteBody, execLoopBody,
                  storeChecked, regionRodata, body, isRodata, m0, env0, slot, base, off] at hSunk
            rcases hOrig with ⟨_, rfl⟩
            rcases hSunk with ⟨_, rfl⟩
            decide

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.neg_store_sink_partial_overlap_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.neg_store_sink_partial_overlap_unsound

/-! ============================================================================
    Part 2: Beyond-Perceus Exact-Size FIP Box Reuse & Parameter-Index Safety
            (modeling `zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed`)
    ============================================================================ -/

/-- Heap pointer identifying a Perceus-managed box object. -/
abbrev BoxPtr := Nat

/-- Perceus heap box object with reference count, byte size, and payload array. -/
structure BoxCell where
  rc      : Nat
  size    : Nat
  payload : Array Int
  deriving DecidableEq, Repr

/-- Perceus box heap with fresh-pointer allocator cursor `nextId`. -/
structure BoxHeap where
  cells  : BoxPtr → Option BoxCell
  nextId : BoxPtr

/-- Static parameter-size table indexed by `param_idx` (as in `infer_vreg_sizes`). -/
abbrev ParamSizeTable := Array Nat

/-- Runtime parameter binding environment mapping `param_idx` to a live `BoxPtr`. -/
abbrev ParamEnv := Array BoxPtr

/-- Outcome of Perceus box heap operations. -/
inductive FipOutcome (α : Type) where
  | ok (val : α)
  | useAfterFree
  | heapOverflow
  deriving DecidableEq, Repr

/-- Well-formed Perceus box heap:
    1. Every pointer `≥ nextId` is unallocated (`none`).
    2. Every live box's payload buffer length equals its declared byte `size`. -/
def WellFormedBoxHeap (h : BoxHeap) : Prop :=
  (∀ p : Nat, p ≥ h.nextId → h.cells p = none) ∧
  (∀ p : Nat, ∀ c, h.cells p = some c → c.payload.size = c.size)

/-- Correct parameter-size table lookup indexed by `paramIdx` (NOT hardcoded `0`). -/
def lookupParamSize (paramSizes : ParamSizeTable) (paramIdx : Nat) : Option Nat :=
  paramSizes[paramIdx]?

/-- Buggy parameter-size lookup that erroneously reads index `0` regardless of `paramIdx`. -/
def buggyLookupParamSize (paramSizes : ParamSizeTable) (_paramIdx : Nat) : Option Nat :=
  paramSizes[0]?

/-- Soundness of the parameter-size table against the runtime heap and parameter bindings. -/
def ParamSizesSound (h : BoxHeap) (env : ParamEnv) (paramSizes : ParamSizeTable) : Prop :=
  ∀ idx sz p,
    lookupParamSize paramSizes idx = some sz →
    env[idx]? = some p →
    ∃ c, h.cells p = some c ∧ c.size = sz

/-- Observable payload read at `(ptr, slotIdx)`. -/
def readBoxSlot (h : BoxHeap) (p : BoxPtr) (slotIdx : Nat) : Option Int :=
  match h.cells p with
  | none   => none
  | some c => c.payload[slotIdx]?

/-- Perceus `drop(p)`: frees `p` when `rc == 1`, decrements `rc` when `rc > 1`,
    and faults with `.useAfterFree` if `p` is absent or already dead (`rc == 0`). -/
def dropBox (h : BoxHeap) (p : BoxPtr) : FipOutcome BoxHeap :=
  match h.cells p with
  | none => .useAfterFree
  | some c =>
      if c.rc = 0 then
        .useAfterFree
      else if c.rc = 1 then
        .ok { cells := fun q => if q = p then none else h.cells q
              nextId := h.nextId }
      else
        .ok { cells := fun q => if q = p then some { c with rc := c.rc - 1 } else h.cells q
              nextId := h.nextId }

/-- Fresh box allocation `alloc(sz)` initialized with `initPayload`. -/
def allocBox (h : BoxHeap) (sz : Nat) (initPayload : Array Int) :
    FipOutcome (BoxHeap × BoxPtr) :=
  if initPayload.size = sz then
    let q := h.nextId
    let h' : BoxHeap :=
      { cells := fun x =>
          if x = q then some { rc := 1, size := sz, payload := initPayload } else h.cells x
        nextId := q + 1 }
    .ok (h', q)
  else
    .heapOverflow

/-- Baseline unoptimized Perceus sequence: `drop(p); alloc(sz)`. -/
def dropThenAlloc (h : BoxHeap) (p : BoxPtr) (sz : Nat) (initPayload : Array Int) :
    FipOutcome (BoxHeap × BoxPtr) :=
  match dropBox h p with
  | .useAfterFree => .useAfterFree
  | .heapOverflow => .heapOverflow
  | .ok h1 => allocBox h1 sz initPayload

/-- Checked in-place box reuse write: verifies runtime buffer capacity before writing
    `initPayload` into `p`, returning `.heapOverflow` if `initPayload` exceeds `c.payload.size`. -/
def reuseInPlaceChecked (h : BoxHeap) (p : BoxPtr) (sz : Nat) (initPayload : Array Int) :
    FipOutcome (BoxHeap × BoxPtr) :=
  match h.cells p with
  | none => .useAfterFree
  | some c =>
      if c.rc = 0 then
        .useAfterFree
      else if initPayload.size ≤ c.payload.size ∧ initPayload.size = sz ∧ c.size = sz then
        let h' : BoxHeap :=
          { cells := fun x =>
              if x = p then some { rc := 1, size := sz, payload := initPayload } else h.cells x
            nextId := h.nextId }
        .ok (h', p)
      else
        .heapOverflow

/-- Sound conditional FIP reuse (`ir_opt_fip_reuse.zed`):
    - if `rc(p) == 1`: reuses `p` in place (`reuseInPlaceChecked`)
    - if `rc(p) > 1`: falls back to `dec(p); alloc(sz)`. -/
def fipCondReuse (h : BoxHeap) (p : BoxPtr) (sz : Nat) (initPayload : Array Int) :
    FipOutcome (BoxHeap × BoxPtr) :=
  match h.cells p with
  | none => .useAfterFree
  | some c =>
      if c.rc = 0 then
        .useAfterFree
      else if c.rc = 1 then
        reuseInPlaceChecked h p sz initPayload
      else
        let hDec : BoxHeap :=
          { cells := fun q => if q = p then some { c with rc := c.rc - 1 } else h.cells q
            nextId := h.nextId }
        allocBox hDec sz initPayload

/-- Parameter-table-driven FIP reuse site: looks up `paramIdx`'s statically known box size
    using `lookup`; if it matches `sz`, emits `fipCondReuse`, otherwise falls back to
    `dropThenAlloc`. -/
def fipReuseAtParam
    (lookup : ParamSizeTable → Nat → Option Nat)
    (paramSizes : ParamSizeTable) (env : ParamEnv) (paramIdx : Nat)
    (h : BoxHeap) (sz : Nat) (initPayload : Array Int) :
    FipOutcome (BoxHeap × BoxPtr) :=
  match env[paramIdx]? with
  | none => .useAfterFree
  | some p =>
      if lookup paramSizes paramIdx = some sz then
        fipCondReuse h p sz initPayload
      else
        dropThenAlloc h p sz initPayload

/-- Buggy FIP reuse that omits the `rc == 1` uniqueness check and unconditionally overwrites `p`
    in place (used in Negative Control 4). -/
def buggyUncheckedFipReuse (h : BoxHeap) (p : BoxPtr) (sz : Nat) (initPayload : Array Int) :
    FipOutcome (BoxHeap × BoxPtr) :=
  reuseInPlaceChecked h p sz initPayload

/-- Pointer transposition bijection swapping `a` and `b` while fixing all other pointers. -/
def swapPtr (a b x : BoxPtr) : BoxPtr :=
  if x = a then b else if x = b then a else x

private theorem swapPtr_involutive (a b x : BoxPtr) :
    swapPtr a b (swapPtr a b x) = x := by
  unfold swapPtr
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : b = x
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Bijective heap isomorphism witnessing exact semantic equivalence between `(h1, ret1)`
    (baseline `drop(p); alloc(sz)`) and `(h2, ret2)` (FIP conditional reuse), fixing every
    other live external pointer `q ≠ p` (`q < nextId0`). -/
structure HeapIso (h1 h2 : BoxHeap) (ret1 ret2 deadOwner : BoxPtr) (nextId0 : BoxPtr) where
  bij        : BoxPtr → BoxPtr
  inv        : BoxPtr → BoxPtr
  left_inv   : ∀ x, inv (bij x) = x
  right_inv  : ∀ x, bij (inv x) = x
  maps_ret   : bij ret1 = ret2
  pres_cells : ∀ x, h2.cells (bij x) = h1.cells x
  fixes_live : ∀ q : Nat, q ≠ deadOwner → q < nextId0 → bij q = q

/-- Theorem 2 (`fip_reuse_semantic_equiv`):
    Under a well-formed Perceus heap `h`, sound parameter-size table `paramSizes` indexed by
    `paramIdx`, proven exact size `lookupParamSize paramSizes paramIdx = some sz`, live owner
    `rc ≥ 1`, and initialized `sz`-byte payload:
      1. Both baseline `drop(p); alloc(sz)` and conditional FIP reuse succeed with ZERO heap
         overflow and preserve heap well-formedness.
      2. The resulting heaps `(hBase, retBase)` and `(hFip, retFip)` are related by an explicit
         bijective `HeapIso` that preserves EVERY observable payload read (for all pointers via
         `iso.bij`, for the returned box, and verbatim for every other live external pointer!).
      3. When `rc(p) == 1`, FIP reuses `p` in place with zero net heap growth (`hFip.nextId = h.nextId`).
      4. When `rc(p) > 1`, FIP falls back to `dec(p); alloc(sz)`, yielding an identical heap
         and preserving all aliased reads through `p`. -/
theorem fip_reuse_semantic_equiv
    (h : BoxHeap) (env : ParamEnv) (paramSizes : ParamSizeTable)
    (paramIdx sz : Nat) (p : Nat) (c : BoxCell) (initPayload : Array Int)
    (hwf : WellFormedBoxHeap h)
    (hParamSound : ParamSizesSound h env paramSizes)
    (hParamSz : lookupParamSize paramSizes paramIdx = some sz)
    (hEnvP : env[paramIdx]? = some p)
    (hCell : h.cells p = some c)
    (hLive : c.rc ≥ 1)
    (hInit : initPayload.size = sz) :
    ∃ hBase retBase hFip retFip,
      dropThenAlloc h p sz initPayload = .ok (hBase, retBase) ∧
      fipReuseAtParam lookupParamSize paramSizes env paramIdx h sz initPayload =
        .ok (hFip, retFip) ∧
      WellFormedBoxHeap hBase ∧
      WellFormedBoxHeap hFip ∧
      (∃ iso : HeapIso hBase hFip retBase retFip p h.nextId,
        (∀ x idx, readBoxSlot hFip (iso.bij x) idx = readBoxSlot hBase x idx) ∧
        (∀ idx, readBoxSlot hFip retFip idx = readBoxSlot hBase retBase idx) ∧
        (∀ q : Nat, ∀ idx, q ≠ p → q < h.nextId → readBoxSlot hFip q idx = readBoxSlot hBase q idx)) ∧
      (c.rc = 1 → retFip = p ∧ hFip.nextId = h.nextId) ∧
      (c.rc > 1 → hFip = hBase ∧ retFip = retBase ∧
        ∀ idx, readBoxSlot hFip p idx = readBoxSlot h p idx) := by
  have hSizeEq : c.size = sz := by
    rcases hParamSound paramIdx sz p hParamSz hEnvP with ⟨c', hc', hsz'⟩
    rw [hCell] at hc'
    cases hc'
    exact hsz'
  have hPayloadSize : c.payload.size = sz := by
    rw [hwf.2 p c hCell, hSizeEq]
  have hpLt : p < (h.nextId : Nat) := by
    by_cases hGe : p ≥ (h.nextId : Nat)
    · have hNone := hwf.1 p hGe
      rw [hCell] at hNone
      contradiction
    · omega
  have hRcNe0 : c.rc ≠ 0 := by omega
  by_cases hRc1 : c.rc = 1
  · -- Unique owner (`rc = 1`): in-place FIP reuse at `p` vs fresh alloc at `h.nextId`
    let hBase : BoxHeap :=
      { cells := fun x =>
          if x = h.nextId then some { rc := 1, size := sz, payload := initPayload }
          else if x = p then none
          else h.cells x
        nextId := h.nextId + 1 }
    let hFip : BoxHeap :=
      { cells := fun x =>
          if x = p then some { rc := 1, size := sz, payload := initPayload }
          else h.cells x
        nextId := h.nextId }
    refine ⟨hBase, h.nextId, hFip, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dropThenAlloc, dropBox, allocBox, hCell, hRc1, hInit, hBase]
    · simp [fipReuseAtParam, fipCondReuse, reuseInPlaceChecked,
            hEnvP, hParamSz, hCell, hRc1, hInit, hPayloadSize, hSizeEq, hFip]
    · constructor
      · intro q hq
        have hqGeNext1 : q ≥ (h.nextId : Nat) + 1 := hq
        have hqNeNext : q ≠ (h.nextId : Nat) := by omega
        have hqNeP : q ≠ p := by omega
        have hqGeNext : q ≥ (h.nextId : Nat) := by omega
        simp [hBase, hqNeNext, hqNeP, hwf.1 q hqGeNext]
      · intro q cq hcq
        simp only [hBase] at hcq
        split at hcq
        · cases hcq; exact hInit
        · split at hcq
          · contradiction
          · exact hwf.2 q cq hcq
    · constructor
      · intro q hq
        have hqGeNext : q ≥ (h.nextId : Nat) := hq
        have hqNeP : q ≠ p := by omega
        simp [hFip, hqNeP, hwf.1 q hqGeNext]
      · intro q cq hcq
        simp only [hFip] at hcq
        split at hcq
        · cases hcq; exact hInit
        · exact hwf.2 q cq hcq
    · let iso : HeapIso hBase hFip h.nextId p p h.nextId :=
        { bij := swapPtr h.nextId p
          inv := swapPtr h.nextId p
          left_inv := swapPtr_involutive h.nextId p
          right_inv := swapPtr_involutive h.nextId p
          maps_ret := by simp [swapPtr]
          pres_cells := by
            intro x
            unfold swapPtr
            by_cases hxNext : x = h.nextId
            · subst hxNext
              simp [hBase, hFip]
            · by_cases hxP : x = p
              · subst hxP
                have hNextNeP : (h.nextId : Nat) ≠ x := by
                  dsimp only [BoxPtr] at *
                  omega
                have hNoneNext : h.cells h.nextId = none := hwf.1 h.nextId (Nat.le_refl _)
                simp [hBase, hFip, hxNext, hNextNeP, hNoneNext]
              · simp [hBase, hFip, hxNext, hxP]
          fixes_live := by
            intro q hqNeP hqLt
            have hqLtNat : q < (h.nextId : Nat) := hqLt
            have hqNeNext : q ≠ (h.nextId : Nat) := by omega
            simp [swapPtr, hqNeNext, hqNeP] }
      refine ⟨iso, ?_, ?_, ?_⟩
      · intro x idx
        simp [readBoxSlot, iso.pres_cells x]
      · intro idx
        have hEq := iso.pres_cells h.nextId
        rw [iso.maps_ret] at hEq
        simp [readBoxSlot, hEq]
      · intro q idx hqNeP hqLt
        have hEq := iso.pres_cells q
        rw [iso.fixes_live q hqNeP hqLt] at hEq
        simp [readBoxSlot, hEq]
    · intro _
      exact ⟨rfl, rfl⟩
    · intro hGt
      omega
  · -- Shared owner (`rc > 1`): both decrement `p` and freshly allocate at `h.nextId`
    let hShared : BoxHeap :=
      { cells := fun x =>
          if x = h.nextId then some { rc := 1, size := sz, payload := initPayload }
          else if x = p then some { c with rc := c.rc - 1 }
          else h.cells x
        nextId := h.nextId + 1 }
    refine ⟨hShared, h.nextId, hShared, h.nextId, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dropThenAlloc, dropBox, allocBox, hCell, hRcNe0, hRc1, hInit, hShared]
    · simp [fipReuseAtParam, fipCondReuse, allocBox, hEnvP, hParamSz, hCell, hRcNe0, hRc1,
            hInit, hShared]
    · constructor
      · intro q hq
        have hqGeNext1 : q ≥ (h.nextId : Nat) + 1 := hq
        have hqNeNext : q ≠ (h.nextId : Nat) := by omega
        have hqNeP : q ≠ p := by omega
        have hqGeNext : q ≥ (h.nextId : Nat) := by omega
        simp [hShared, hqNeNext, hqNeP, hwf.1 q hqGeNext]
      · intro q cq hcq
        simp only [hShared] at hcq
        split at hcq
        · cases hcq; exact hInit
        · split at hcq
          · cases hcq; exact hwf.2 p c hCell
          · exact hwf.2 q cq hcq
    · constructor
      · intro q hq
        have hqGeNext1 : q ≥ (h.nextId : Nat) + 1 := hq
        have hqNeNext : q ≠ (h.nextId : Nat) := by omega
        have hqNeP : q ≠ p := by omega
        have hqGeNext : q ≥ (h.nextId : Nat) := by omega
        simp [hShared, hqNeNext, hqNeP, hwf.1 q hqGeNext]
      · intro q cq hcq
        simp only [hShared] at hcq
        split at hcq
        · cases hcq; exact hInit
        · split at hcq
          · cases hcq; exact hwf.2 p c hCell
          · exact hwf.2 q cq hcq
    · let iso : HeapIso hShared hShared h.nextId h.nextId p h.nextId :=
        { bij := fun x => x
          inv := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          maps_ret := rfl
          pres_cells := fun _ => rfl
          fixes_live := fun _ _ _ => rfl }
      refine ⟨iso, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
    · intro hEq1
      exact False.elim (hRc1 hEq1)
    · intro _
      refine ⟨rfl, rfl, ?_⟩
      intro idx
      have hpNeNext : p ≠ (h.nextId : Nat) := by omega
      simp [readBoxSlot, hShared, hpNeNext, hCell]

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.fip_reuse_semantic_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.fip_reuse_semantic_equiv

/-! ### Part 2 Negative Controls -/

/-- Negative Control 3 (`neg_fip_wrong_param_idx_overflow`):
    When `size(param0) = 32` and `size(param1) = 16`, reading `param_idx = 0` instead of
    `param_idx = 1` misinfers `size(param1) = 32` and attempts an in-place 32-byte reuse write
    into the 16-byte buffer `param1`, triggering `.heapOverflow`; whereas the correct
    `param_idx = 1` lookup sees `16 ≠ 32`, declines unsafe reuse, and succeeds cleanly. -/
theorem neg_fip_wrong_param_idx_overflow :
    let paramSizes : ParamSizeTable := #[32, 16]
    let env : ParamEnv := #[0, 1]
    let h0 : BoxHeap :=
      { cells := fun ptr =>
          if ptr = 0 then some { rc := 1, size := 32, payload := Array.replicate 32 1 }
          else if ptr = 1 then some { rc := 1, size := 16, payload := Array.replicate 16 2 }
          else none
        nextId := 2 }
    let init32 : Array Int := Array.replicate 32 42
    buggyLookupParamSize paramSizes 1 = some 32 ∧
    lookupParamSize paramSizes 1 = some 16 ∧
    fipReuseAtParam buggyLookupParamSize paramSizes env 1 h0 32 init32 = .heapOverflow ∧
    (∃ hOk ptrOk,
      fipReuseAtParam lookupParamSize paramSizes env 1 h0 32 init32 = .ok (hOk, ptrOk) ∧
      readBoxSlot hOk ptrOk 24 = some 42) := by
  dsimp only
  let paramSizes : ParamSizeTable := #[32, 16]
  let env : ParamEnv := #[0, 1]
  let h0 : BoxHeap :=
    { cells := fun ptr =>
        if ptr = 0 then some { rc := 1, size := 32, payload := Array.replicate 32 1 }
        else if ptr = 1 then some { rc := 1, size := 16, payload := Array.replicate 16 2 }
        else none
      nextId := 2 }
  let init32 : Array Int := Array.replicate 32 42
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [fipReuseAtParam, buggyLookupParamSize, fipCondReuse, reuseInPlaceChecked]
  · let hOk : BoxHeap :=
      { cells := fun x =>
          if x = 2 then some { rc := 1, size := 32, payload := init32 }
          else if x = 1 then none
          else h0.cells x
        nextId := 3 }
    refine ⟨hOk, 2, ?_, ?_⟩
    · simp [fipReuseAtParam, lookupParamSize, dropThenAlloc, dropBox, allocBox,
            h0, init32, hOk]
    · decide

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.neg_fip_wrong_param_idx_overflow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.neg_fip_wrong_param_idx_overflow

/-- Negative Control 4 (`neg_fip_shared_rc2_corruption`):
    Reusing a shared box (`rc == 2`) in place without checking uniqueness corrupts an aliased
    observer's payload from `10` to `99`, whereas sound conditional FIP reuse falls back to
    `dec(p); alloc(sz)` and leaves the aliased observer intact with `10`. -/
theorem neg_fip_shared_rc2_corruption :
    let h0 : BoxHeap :=
      { cells := fun ptr =>
          if ptr = 0 then some { rc := 2, size := 16, payload := Array.replicate 16 10 }
          else none
        nextId := 1 }
    let newPayload : Array Int := Array.replicate 16 99
    (∃ hBad pBad,
      buggyUncheckedFipReuse h0 0 16 newPayload = .ok (hBad, pBad) ∧
      readBoxSlot hBad 0 0 = some 99 ∧
      readBoxSlot hBad 0 0 ≠ readBoxSlot h0 0 0) ∧
    (∃ hGood pGood,
      fipCondReuse h0 0 16 newPayload = .ok (hGood, pGood) ∧
      readBoxSlot hGood 0 0 = some 10 ∧
      readBoxSlot hGood pGood 0 = some 99) := by
  dsimp only
  let h0 : BoxHeap :=
    { cells := fun ptr =>
        if ptr = 0 then some { rc := 2, size := 16, payload := Array.replicate 16 10 }
        else none
      nextId := 1 }
  let newPayload : Array Int := Array.replicate 16 99
  constructor
  · let hBad : BoxHeap :=
      { cells := fun x =>
          if x = 0 then some { rc := 1, size := 16, payload := newPayload }
          else h0.cells x
        nextId := 1 }
    refine ⟨hBad, 0, ?_, ?_, ?_⟩
    · simp [buggyUncheckedFipReuse, reuseInPlaceChecked, h0, newPayload, hBad]
    · decide
    · decide
  · let hGood : BoxHeap :=
      { cells := fun x =>
          if x = 1 then some { rc := 1, size := 16, payload := newPayload }
          else if x = 0 then some { rc := 1, size := 16, payload := Array.replicate 16 10 }
          else h0.cells x
        nextId := 2 }
    refine ⟨hGood, 1, ?_, ?_, ?_⟩
    · simp [fipCondReuse, allocBox, h0, newPayload, hGood]
    · decide
    · decide

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.neg_fip_shared_rc2_corruption' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.neg_fip_shared_rc2_corruption

/-! ============================================================================
    Part 3: x86_64 Graph-Coloring Copy Coalescing Soundness
            (modeling `zed/backend/x64_full/copy_coalesce.zed`)
    ============================================================================ -/

/-- Architectural / virtual register identifier. -/
abbrev Reg := Nat

/-- Register machine state `(regs : Reg → Int)`. -/
abbrev RegFile := Reg → Int

/-- Functional update on a register machine state. -/
def setReg (regs : RegFile) (r : Reg) (v : Int) : RegFile :=
  fun r' => if r' = r then v else regs r'

/-- Register-machine instruction: no-op, immediate load, register move, unary/binary ALU ops. -/
inductive RegInst where
  | nop
  | loadImm (dst : Reg) (imm : Int)
  | mov     (dst src : Reg)
  | alu1    (dst src : Reg) (op : Int → Int)
  | alu2    (dst lhs rhs : Reg) (op : Int → Int → Int)

/-- Straight-line instruction sequence for register-machine execution. -/
abbrev RegProg := List RegInst

/-- Single-instruction semantics on `(regs : Reg → Int)`. -/
def execRegInst (regs : RegFile) : RegInst → RegFile
  | .nop             => regs
  | .loadImm d k     => setReg regs d k
  | .mov d s         => setReg regs d (regs s)
  | .alu1 d s op     => setReg regs d (op (regs s))
  | .alu2 d a b op   => setReg regs d (op (regs a) (regs b))

/-- Program semantics executing instructions left-to-right. -/
def execRegProg (regs : RegFile) : RegProg → RegFile
  | []           => regs
  | inst :: rest => execRegProg (execRegInst regs inst) rest

/-- Registers read (used) by a single instruction. -/
def instUses : RegInst → List Reg
  | .nop           => []
  | .loadImm _ _   => []
  | .mov _ s       => [s]
  | .alu1 _ s _    => [s]
  | .alu2 _ a b _  => [a, b]

/-- Register defined (written) by a single instruction, if any. -/
def instDef : RegInst → Option Reg
  | .nop           => none
  | .loadImm d _   => some d
  | .mov d _       => some d
  | .alu1 d _ _    => some d
  | .alu2 d _ _ _  => some d

/-- Backward liveness transfer across one instruction:
    `liveBefore = uses(inst) ∪ (liveAfter \ def(inst))`. -/
def liveStep (inst : RegInst) (liveOut : List Reg) : List Reg :=
  let surviving := match instDef inst with
    | none   => liveOut
    | some d => liveOut.filter (fun r => r != d)
  instUses inst ++ surviving

/-- Exact backward liveness set immediately before executing `p` with exit live set `liveEnd`. -/
def liveBefore : RegProg → List Reg → List Reg
  | [], liveEnd           => liveEnd
  | inst :: rest, liveEnd => liveStep inst (liveBefore rest liveEnd)

/-- Exact liveness set immediately AFTER instruction `i` (`liveAfter(i)`). -/
def liveAfter (p : RegProg) (liveEnd : List Reg) (i : Nat) : List Reg :=
  liveBefore (p.drop (i + 1)) liveEnd

/-- Predicate recognizing an exact register copy `mov d, s`. -/
def isCopyInst (inst : RegInst) (d s : Reg) : Bool :=
  match inst with
  | .mov d' s' => d' == d && s' == s
  | _          => false

/-- Per-instruction interference check (Chaitin-Briggs move-aware rule):
    two distinct registers `(u, v)` interfere at `inst` iff one is defined by `inst` while
    the other is in `liveAfter`, EXCEPT when `inst` is the copy between them (`mov u, v` or
    `mov v, u`). -/
def instInterferes (inst : RegInst) (la : List Reg) (u v : Reg) : Bool :=
  u != v &&
  match instDef inst with
  | none   => false
  | some d =>
      (d == u && la.contains v && !isCopyInst inst u v) ||
      (d == v && la.contains u && !isCopyInst inst v u)

/-- Interference graph predicate `interferes p liveEnd u v` across all instructions in `p`. -/
def interferes : RegProg → List Reg → Reg → Reg → Bool
  | [], _, _, _           => false
  | inst :: rest, liveEnd, u, v =>
      instInterferes inst (liveBefore rest liveEnd) u v ||
      interferes rest liveEnd u v

/-- Register renaming merging `dst -> src`. -/
def renameReg (dst src r : Reg) : Reg :=
  if r == dst then src else r

/-- Instruction-level copy coalescing rewrite: renames `dst -> src` and turns redundant
    self-moves `mov r, r` into `nop`. -/
def coalesceInst (dst src : Reg) : RegInst → RegInst
  | .nop           => .nop
  | .loadImm d k   => .loadImm (renameReg dst src d) k
  | .mov d s       =>
      let d' := renameReg dst src d
      let s' := renameReg dst src s
      if d' == s' then .nop else .mov d' s'
  | .alu1 d s op   => .alu1 (renameReg dst src d) (renameReg dst src s) op
  | .alu2 d a b op => .alu2 (renameReg dst src d) (renameReg dst src a) (renameReg dst src b) op

/-- Predicate filtering out eliminated `nop` instructions after coalescing. -/
def isNonNop : RegInst → Bool
  | .nop => false
  | _    => true

/-- Program-level copy coalescing: renames `dst -> src` across `p` and eliminates all
    coalesced `mov dst, src` copies. -/
def coalesceProg (dst src : Reg) (p : RegProg) : RegProg :=
  (p.map (coalesceInst dst src)).filter isNonNop

/-! ### Interference Graph Properties (`interferes_symm`, `interferes_iff_exists_liveAfter`) -/

private theorem instInterferes_symm (inst : RegInst) (la : List Reg) (u v : Reg) :
    instInterferes inst la u v = instInterferes inst la v u := by
  unfold instInterferes
  have hNe : (u != v) = (v != u) := by
    simp only [bne]
    by_cases h : u = v
    · subst h; rfl
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  rw [hNe]
  cases instDef inst with
  | none => rfl
  | some d =>
      congr 1
      exact Bool.or_comm _ _

/-- Theorem 3a (`interferes_symm`):
    The move-aware interference graph is undirected (symmetric). -/
theorem interferes_symm (p : RegProg) (liveEnd : List Reg) (u v : Reg) :
    interferes p liveEnd u v = interferes p liveEnd v u := by
  induction p with
  | nil => rfl
  | cons inst rest ih =>
      simp only [interferes, instInterferes_symm, ih]

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.interferes_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.interferes_symm

/-- Theorem 3b (`interferes_iff_exists_liveAfter`):
    `interferes p liveEnd u v = true` holds iff there exists an instruction index `i < p.length`
    where `p[i]` interferes on `(u, v)` with respect to `liveAfter p liveEnd i`. -/
theorem interferes_iff_exists_liveAfter (p : RegProg) (liveEnd : List Reg) (u v : Reg) :
    interferes p liveEnd u v = true ↔
    ∃ (i : Nat) (hi : i < p.length),
      instInterferes p[i] (liveAfter p liveEnd i) u v = true := by
  induction p with
  | nil =>
      simp [interferes]
  | cons inst rest ih =>
      simp only [interferes, Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl hHead =>
            exact ⟨0, Nat.zero_lt_succ _, hHead⟩
        | inr hTail =>
            rcases ih.mp hTail with ⟨i, hi, hInt⟩
            exact ⟨i + 1, Nat.succ_lt_succ hi, hInt⟩
      · rintro ⟨i, hi, hInt⟩
        cases i with
        | zero =>
            exact Or.inl hInt
        | succ k =>
            exact Or.inr (ih.mpr ⟨k, Nat.lt_of_succ_lt_succ hi, hInt⟩)

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.interferes_iff_exists_liveAfter' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.interferes_iff_exists_liveAfter

/-! ### Liveness-Indexed Register Bisimulation & Main Copy-Coalescing Soundness Theorem -/

/-- Register-file bisimulation at a program point with live set `liveSet`:
    every live register `v` in `liveSet` has the same value in the original state `rOrig`
    as its coalesced image `renameReg dst src v` has in `rCoal`. -/
def LiveAgree (dst src : Reg) (liveSet : List Reg) (rOrig rCoal : RegFile) : Prop :=
  ∀ v : Reg, liveSet.contains v = true → rCoal (renameReg dst src v) = rOrig v

private theorem execRegProg_filter_nonNop (p : RegProg) :
    ∀ (regs : RegFile),
      execRegProg regs (p.filter isNonNop) = execRegProg regs p := by
  induction p with
  | nil => intro _; rfl
  | cons inst rest ih =>
      intro regs
      cases inst with
      | nop =>
          simp only [List.filter, isNonNop, execRegProg, execRegInst]
          exact ih regs
      | loadImm d k =>
          simp only [List.filter, isNonNop, execRegProg, execRegInst]
          exact ih (setReg regs d k)
      | mov d s =>
          simp only [List.filter, isNonNop, execRegProg, execRegInst]
          exact ih (setReg regs d (regs s))
      | alu1 d s op =>
          simp only [List.filter, isNonNop, execRegProg, execRegInst]
          exact ih (setReg regs d (op (regs s)))
      | alu2 d a b op =>
          simp only [List.filter, isNonNop, execRegProg, execRegInst]
          exact ih (setReg regs d (op (regs a) (regs b)))

private theorem contains_liveStep_of_use (inst : RegInst) (la : List Reg) (r : Reg)
    (hUse : (instUses inst).contains r = true) :
    (liveStep inst la).contains r = true := by
  unfold liveStep
  rw [List.contains_append, hUse]
  rfl

private theorem contains_liveStep_of_after (inst : RegInst) (la : List Reg) (r : Reg)
    (hAfter : la.contains r = true)
    (hNotDef : ∀ d, instDef inst = some d → r ≠ d) :
    (liveStep inst la).contains r = true := by
  unfold liveStep
  rw [List.contains_append]
  have hSurv : (match instDef inst with
      | none => la
      | some d => la.filter (fun x => x != d)).contains r = true := by
    cases hDef : instDef inst with
    | none => exact hAfter
    | some d =>
        have hNe : r ≠ d := hNotDef d hDef
        have hMem : r ∈ la := List.contains_iff_mem.mp hAfter
        apply List.contains_iff_mem.mpr
        apply List.mem_filter.mpr
        exact ⟨hMem, by simp [hNe]⟩
  rw [hSurv]
  exact Bool.or_true _

private theorem liveAgree_step_def_nonCopy
    (dst src : Reg) (hNe : dst ≠ src)
    (inst : RegInst) (la : List Reg)
    (d : Reg) (valOrig valCoal : Int)
    (rOrig rCoal : RegFile)
    (hDef : instDef inst = some d)
    (hVal : valCoal = valOrig)
    (hNotCopy : isCopyInst inst dst src = false ∧ isCopyInst inst src dst = false)
    (hNoInt : instInterferes inst la dst src = false)
    (hAgree : LiveAgree dst src (liveStep inst la) rOrig rCoal) :
    LiveAgree dst src la (setReg rOrig d valOrig) (setReg rCoal (renameReg dst src d) valCoal) := by
  intro v hv
  have hNeBool : (dst != src) = true := by simp [hNe]
  unfold setReg
  by_cases hvd : v = d
  · subst hvd
    simp [hVal]
  · have hLiveBefore : (liveStep inst la).contains v = true :=
      contains_liveStep_of_after inst la v hv (fun d' hd' => by
        rw [hDef] at hd'; cases hd'; exact hvd)
    have hRenNe : renameReg dst src v ≠ renameReg dst src d := by
      unfold renameReg
      by_cases hvDst : v = dst
      · by_cases hdDst : d = dst
        · exact False.elim (hvd (hvDst.trans hdDst.symm))
        · by_cases hdSrc : d = src
          · exfalso
            rw [hvDst] at hv
            rw [hdSrc] at hDef
            simp only [instInterferes, hNeBool, hDef, beq_self_eq_true, hv,
                       hNotCopy.2, Bool.not_false, Bool.and_true, Bool.or_true] at hNoInt
            contradiction
          · simp [hvDst, hdDst, Ne.symm hdSrc]
      · by_cases hdDst : d = dst
        · by_cases hvSrc : v = src
          · exfalso
            rw [hvSrc] at hv
            rw [hdDst] at hDef
            simp only [instInterferes, hNeBool, hDef, beq_self_eq_true, hv,
                       hNotCopy.1, Bool.not_false, Bool.and_true, Bool.true_or] at hNoInt
            contradiction
          · simp [hvDst, hdDst, hvSrc]
        · simp [hvDst, hdDst, hvd]
    simp only [hvd, ite_false, hRenNe]
    exact hAgree v hLiveBefore

private theorem liveAgree_step
    (dst src : Reg) (hNe : dst ≠ src)
    (inst : RegInst) (la : List Reg) (rOrig rCoal : RegFile)
    (hNoInt : instInterferes inst la dst src = false)
    (hAgree : LiveAgree dst src (liveStep inst la) rOrig rCoal) :
    LiveAgree dst src la
      (execRegInst rOrig inst)
      (execRegInst rCoal (coalesceInst dst src inst)) := by
  cases inst with
  | nop =>
      intro v hv
      exact hAgree v (contains_liveStep_of_after .nop la v hv (by intro d hd; simp [instDef] at hd))
  | loadImm d k =>
      exact liveAgree_step_def_nonCopy dst src hNe (.loadImm d k) la d k k rOrig rCoal
        rfl rfl ⟨rfl, rfl⟩ hNoInt hAgree
  | mov d s =>
      have hUseS : (liveStep (.mov d s) la).contains s = true :=
        contains_liveStep_of_use (.mov d s) la s (by simp [instUses])
      have hValEq : rCoal (renameReg dst src s) = rOrig s := hAgree s hUseS
      simp only [coalesceInst]
      by_cases hSameRen : renameReg dst src d = renameReg dst src s
      · simp only [beq_iff_eq, hSameRen, ite_true, execRegInst]
        intro v hv
        unfold setReg
        by_cases hvd : v = d
        · subst hvd
          simp only [ite_true, hSameRen]
          exact hValEq
        · simp only [hvd, ite_false]
          exact hAgree v (contains_liveStep_of_after (.mov d s) la v hv
            (fun d' hd' => by simp [instDef] at hd'; subst hd'; exact hvd))
      · have hNotCopy1 : isCopyInst (.mov d s) dst src = false := by
          unfold isCopyInst
          by_cases h1 : d = dst <;> by_cases h2 : s = src
          · subst h1; subst h2
            exfalso; apply hSameRen; simp [renameReg]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        have hNotCopy2 : isCopyInst (.mov d s) src dst = false := by
          unfold isCopyInst
          by_cases h1 : d = src <;> by_cases h2 : s = dst
          · subst h1; subst h2
            exfalso; apply hSameRen; simp [renameReg]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        have hCondFalse : (renameReg dst src d == renameReg dst src s) = false :=
          beq_false_of_ne hSameRen
        simp only [hCondFalse, Bool.false_eq_true, ite_false, execRegInst]
        exact liveAgree_step_def_nonCopy dst src hNe (.mov d s) la d (rOrig s)
          (rCoal (renameReg dst src s)) rOrig rCoal rfl hValEq ⟨hNotCopy1, hNotCopy2⟩ hNoInt hAgree
  | alu1 d s op =>
      have hUseS : (liveStep (.alu1 d s op) la).contains s = true :=
        contains_liveStep_of_use (.alu1 d s op) la s (by simp [instUses])
      have hValEq : op (rCoal (renameReg dst src s)) = op (rOrig s) :=
        congrArg op (hAgree s hUseS)
      exact liveAgree_step_def_nonCopy dst src hNe (.alu1 d s op) la d
        (op (rOrig s)) (op (rCoal (renameReg dst src s))) rOrig rCoal
        rfl hValEq ⟨rfl, rfl⟩ hNoInt hAgree
  | alu2 d a b op =>
      have hUseA : (liveStep (.alu2 d a b op) la).contains a = true :=
        contains_liveStep_of_use (.alu2 d a b op) la a (by simp [instUses])
      have hUseB : (liveStep (.alu2 d a b op) la).contains b = true :=
        contains_liveStep_of_use (.alu2 d a b op) la b (by simp [instUses])
      have hValEq : op (rCoal (renameReg dst src a)) (rCoal (renameReg dst src b)) =
          op (rOrig a) (rOrig b) := by
        rw [hAgree a hUseA, hAgree b hUseB]
      exact liveAgree_step_def_nonCopy dst src hNe (.alu2 d a b op) la d
        (op (rOrig a) (rOrig b))
        (op (rCoal (renameReg dst src a)) (rCoal (renameReg dst src b)))
        rOrig rCoal rfl hValEq ⟨rfl, rfl⟩ hNoInt hAgree

private theorem liveAgree_prog (dst src : Reg) (hNe : dst ≠ src) (liveEnd : List Reg) :
    ∀ (p : RegProg) (rOrig rCoal : RegFile),
      interferes p liveEnd dst src = false →
      LiveAgree dst src (liveBefore p liveEnd) rOrig rCoal →
      LiveAgree dst src liveEnd
        (execRegProg rOrig p)
        (execRegProg rCoal (p.map (coalesceInst dst src)))
  | [], _, _, _, hAgree => hAgree
  | inst :: rest, rOrig, rCoal, hNoInt, hAgree => by
      simp only [interferes, Bool.or_eq_false_iff] at hNoInt
      rcases hNoInt with ⟨hIntHead, hIntRest⟩
      simp only [liveBefore] at hAgree
      have hStep := liveAgree_step dst src hNe inst (liveBefore rest liveEnd)
        rOrig rCoal hIntHead hAgree
      exact liveAgree_prog dst src hNe liveEnd rest
        (execRegInst rOrig inst)
        (execRegInst rCoal (coalesceInst dst src inst))
        hIntRest hStep

/-- Theorem 3 (`copy_coalesce_non_interfering_sound`):
    Merging a copy `mov dst, src` by renaming `dst -> src` and deleting redundant self-moves
    whenever `dst` and `src` do NOT interfere (`interferes p liveEnd dst src = false`) and
    `dst` is not live-in at program entry preserves the EXACT observable register outputs for
    ALL initial register files `regs : Reg → Int`:
      1. Every observable register `r ∈ liveEnd` has identical output at `renameReg dst src r`.
      2. Whenever `dst ∉ liveEnd`, every observable register `r ∈ liveEnd` agrees verbatim at `r`. -/
theorem copy_coalesce_non_interfering_sound
    (p : RegProg) (liveEnd : List Reg) (dst src : Reg) (regs : RegFile)
    (hNe : dst ≠ src)
    (hNotLiveIn : (liveBefore p liveEnd).contains dst = false)
    (hNoInterfere : interferes p liveEnd dst src = false) :
    (∀ r, liveEnd.contains r = true →
      execRegProg regs (coalesceProg dst src p) (renameReg dst src r) =
      execRegProg regs p r) ∧
    (liveEnd.contains dst = false →
      ∀ r, liveEnd.contains r = true →
        execRegProg regs (coalesceProg dst src p) r = execRegProg regs p r) := by
  have hInitAgree : LiveAgree dst src (liveBefore p liveEnd) regs regs := by
    intro v hv
    unfold renameReg
    by_cases hEq : v = dst
    · subst hEq
      rw [hNotLiveIn] at hv
      contradiction
    · simp [hEq]
  have hFinal := liveAgree_prog dst src hNe liveEnd p regs regs hNoInterfere hInitAgree
  have hFilter : execRegProg regs (coalesceProg dst src p) =
      execRegProg regs (p.map (coalesceInst dst src)) :=
    execRegProg_filter_nonNop (p.map (coalesceInst dst src)) regs
  constructor
  · intro r hr
    rw [hFilter]
    exact hFinal r hr
  · intro hDstNotOut r hr
    have hrNeDst : r ≠ dst := by
      intro hEq
      subst hEq
      rw [hDstNotOut] at hr
      contradiction
    rw [hFilter]
    have h := hFinal r hr
    simp only [renameReg, beq_false_of_ne hrNeDst, Bool.false_eq_true, ite_false] at h
    exact h

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.copy_coalesce_non_interfering_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.copy_coalesce_non_interfering_sound

/-! ### Part 3 Negative Control -/

/-- Negative Control 5 (`neg_copy_coalesce_interfering_clobber`):
    Coalescing `mov y, x` (renaming `y -> x`) when `x` is still live after the subsequent
    redefinition `y := y + 1` violates non-interference (`interferes = true`) and clobbers `x`
    (`11` instead of `10`), corrupting downstream observable register `z` (`1111` vs `1011`). -/
theorem neg_copy_coalesce_interfering_clobber :
    let regX : Reg := 0
    let regY : Reg := 1
    let regZ : Reg := 2
    let prog : RegProg :=
      [ .mov regY regX
      , .alu1 regY regY (fun v => v + 1)
      , .alu2 regZ regX regY (fun a b => a * 100 + b) ]
    let liveEnd : List Reg := [regX, regZ]
    let initRegs : RegFile := fun r => if r = regX then 10 else 0
    -- All side conditions hold EXCEPT non-interference:
    (liveBefore prog liveEnd).contains regY = false ∧
    liveEnd.contains regY = false ∧
    -- `x` is live after `y := y + 1` (index 1), so `(y, x)` interfere:
    (liveAfter prog liveEnd 1).contains regX = true ∧
    interferes prog liveEnd regY regX = true ∧
    -- Unsound coalescing clobbers `x` (10 -> 11) and corrupts `z` (1011 -> 1111):
    execRegProg initRegs prog regX = 10 ∧
    execRegProg initRegs (coalesceProg regY regX prog) regX = 11 ∧
    execRegProg initRegs prog regZ = 1011 ∧
    execRegProg initRegs (coalesceProg regY regX prog) regZ = 1111 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/--
info: 'ZedVerify.StoreSinkFipRegCoalSound.neg_copy_coalesce_interfering_clobber' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StoreSinkFipRegCoalSound.neg_copy_coalesce_interfering_clobber

end ZedVerify.StoreSinkFipRegCoalSound
