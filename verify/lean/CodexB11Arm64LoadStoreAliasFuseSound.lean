/-
  Zero-Trust Lean 4.36 Proof: Codex B11 ARM64 Load-to-Bitcast Fusion Memory-Dependence Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexB11Arm64LoadStoreAliasFuseSound.lean
  Source Reference:
    - zed/backend/arm64_full/arm64_direct_regs_ext.zed
      (`p1_no_mem_write_between`, `match_p1_f64_mem`, `count_p1_val_uses`, `arm64_build_p1_plan`)
    - zed/backend/arm64_full/tests/p1_rea_arm64_direct_regs_fuse_ext_tests.zed
      (`test_p1_b11_no_reorder_past_store_or_call`, `test_p1_b11_extra_barriers_and_ret_pair`)

  Complete zero-trust formalization and machine-checked proofs covering:
    Part 1 — Byte-Addressed 64-Bit Little-Endian Memory Model & Disjointness Algebra
    Part 2 — ARM64 Virtual-Register IR, Observable Trace Semantics, and Pure-Step Invariance
    Part 3 — Observable Equivalence & Strict-Adjacency Load-to-Bitcast Fusion Soundness
    Part 4 — B11 Compiler Guard (`noMemHazardBetween`) & Contextual Preservation Theorems
    Part 5 — Semantic Memory-Disjointness Soundness Across Disjoint Store Chains
    Part 6 — Negative-Control Counterexample & Impossibility Theorems (B11 Unsoundness Witnesses)
    Part 7 — Computable B11 Fusion Matcher & Master Combined Soundness Theorem
    Part 8 — Kernel Foundation Verification
-/

namespace ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound

/-!
## Part 1 — Byte-Addressed 64-Bit Little-Endian Memory Model & Disjointness Algebra
-/

/-- Byte address in flat memory. -/
abbrev Addr := Nat

/-- 8-bit memory byte. -/
abbrev Byte := BitVec 8

/-- 64-bit architectural word (GPR integer or IEEE-754 `f64` bit pattern). -/
abbrev Word64 := BitVec 64

/-- Byte-addressed memory state. -/
abbrev Mem := Nat → Byte

/-- Extract byte `k` (`0..7`, little-endian) from a 64-bit word. -/
def byteAt (v : Word64) (k : Nat) : Byte :=
  BitVec.extractLsb' (8 * k) 8 v

/-- Pack 8 little-endian bytes into a 64-bit word. -/
def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : Word64 :=
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

/-- Little-endian 64-bit load from byte-addressed memory at `a`. -/
def load64 (m : Mem) (a : Nat) : Word64 :=
  pack8 (m a) (m (a + 1)) (m (a + 2)) (m (a + 3))
        (m (a + 4)) (m (a + 5)) (m (a + 6)) (m (a + 7))

/-- Little-endian 64-bit store of `v` into byte-addressed memory at `a`. -/
def store64 (m : Mem) (a : Nat) (v : Word64) : Mem :=
  fun addr =>
    if a ≤ addr ∧ addr < a + 8 then
      byteAt v (addr - a)
    else
      m addr

/-- Two 8-byte memory accesses at `a` and `b` are strictly byte-disjoint. -/
def disjoint64 (a b : Nat) : Prop :=
  a + 8 ≤ b ∨ b + 8 ≤ a

/-- Helper: `pack8` of the 8 extracted little-endian bytes reconstructs the exact 64-bit word. -/
theorem pack8_byteAt (v : Word64) :
    pack8 (byteAt v 0) (byteAt v 1) (byteAt v 2) (byteAt v 3)
          (byteAt v 4) (byteAt v 5) (byteAt v 6) (byteAt v 7) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8, byteAt, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i - 8 < 8
    · have he : 8 + (i - 8) = i := by omega
      simp [h0, h1, he]
    · by_cases h2 : i - 8 - 8 < 8
      · have he : 16 + (i - 8 - 8) = i := by omega
        simp [h0, h1, h2, he]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · have he : 24 + (i - 8 - 8 - 8) = i := by omega
          simp [h0, h1, h2, h3, he]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · have he : 32 + (i - 8 - 8 - 8 - 8) = i := by omega
            simp [h0, h1, h2, h3, h4, he]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · have he : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega
              simp [h0, h1, h2, h3, h4, h5, he]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · have he : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h0, h1, h2, h3, h4, h5, h6, he]
              · have h7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have he : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h0, h1, h2, h3, h4, h5, h6, h7, he]

/-- Theorem 1: Read-after-write at the exact same address returns the stored 64-bit word. -/
theorem load64_store64_same (m : Mem) (a : Nat) (v : Word64) :
    load64 (store64 m a v) a = v := by
  unfold load64 store64
  have h0 : a ≤ a ∧ a < a + 8 := by omega
  have h1 : a ≤ a + 1 ∧ a + 1 < a + 8 := by omega
  have h2 : a ≤ a + 2 ∧ a + 2 < a + 8 := by omega
  have h3 : a ≤ a + 3 ∧ a + 3 < a + 8 := by omega
  have h4 : a ≤ a + 4 ∧ a + 4 < a + 8 := by omega
  have h5 : a ≤ a + 5 ∧ a + 5 < a + 8 := by omega
  have h6 : a ≤ a + 6 ∧ a + 6 < a + 8 := by omega
  have h7 : a ≤ a + 7 ∧ a + 7 < a + 8 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack8_byteAt v

/-- Helper: storing at `b` leaves any byte outside `[b, b + 8)` untouched. -/
theorem store64_byte_outside (m : Mem) (b addr : Nat) (v : Word64)
    (h : addr < b ∨ b + 8 ≤ addr) :
    store64 m b v addr = m addr := by
  unfold store64
  have hn : ¬ (b ≤ addr ∧ addr < b + 8) := by omega
  simp [hn]

/-- Theorem 2: Read-after-disjoint-write leaves the loaded 64-bit word completely unchanged. -/
theorem load64_store64_disjoint (m : Mem) (a b : Nat) (v : Word64)
    (hdisj : disjoint64 a b) :
    load64 (store64 m b v) a = load64 m a := by
  unfold load64
  have o0 : a < b ∨ b + 8 ≤ a := by unfold disjoint64 at hdisj; omega
  have o1 : a + 1 < b ∨ b + 8 ≤ a + 1 := by unfold disjoint64 at hdisj; omega
  have o2 : a + 2 < b ∨ b + 8 ≤ a + 2 := by unfold disjoint64 at hdisj; omega
  have o3 : a + 3 < b ∨ b + 8 ≤ a + 3 := by unfold disjoint64 at hdisj; omega
  have o4 : a + 4 < b ∨ b + 8 ≤ a + 4 := by unfold disjoint64 at hdisj; omega
  have o5 : a + 5 < b ∨ b + 8 ≤ a + 5 := by unfold disjoint64 at hdisj; omega
  have o6 : a + 6 < b ∨ b + 8 ≤ a + 6 := by unfold disjoint64 at hdisj; omega
  have o7 : a + 7 < b ∨ b + 8 ≤ a + 7 := by unfold disjoint64 at hdisj; omega
  rw [store64_byte_outside m b a v o0,
      store64_byte_outside m b (a + 1) v o1,
      store64_byte_outside m b (a + 2) v o2,
      store64_byte_outside m b (a + 3) v o3,
      store64_byte_outside m b (a + 4) v o4,
      store64_byte_outside m b (a + 5) v o5,
      store64_byte_outside m b (a + 6) v o6,
      store64_byte_outside m b (a + 7) v o7]

/-- Theorem 3: `disjoint64` is symmetric. -/
theorem disjoint64_symm (a b : Nat) : disjoint64 a b ↔ disjoint64 b a := by
  unfold disjoint64
  constructor <;> intro h <;> omega

/-- Theorem 4: Distinct 8-byte-aligned addresses are always byte-disjoint. -/
theorem disjoint64_of_aligned_ne (a b : Nat)
    (ha : a % 8 = 0) (hb : b % 8 = 0) (hne : a ≠ b) :
    disjoint64 a b := by
  unfold disjoint64
  omega

/-- Theorem 5: Two 64-bit stores to disjoint addresses commute on memory. -/
theorem store64_comm_disjoint (m : Mem) (a b : Nat) (va vb : Word64)
    (hdisj : disjoint64 a b) :
    store64 (store64 m a va) b vb = store64 (store64 m b vb) a va := by
  funext addr
  unfold store64
  by_cases ha : a ≤ addr ∧ addr < a + 8
  · have hnb : ¬ (b ≤ addr ∧ addr < b + 8) := by
      unfold disjoint64 at hdisj
      omega
    simp [ha, hnb]
  · by_cases hb : b ≤ addr ∧ addr < b + 8
    · simp [ha, hb]
    · simp [ha, hb]

/-- Theorem 6: A second 64-bit store to the same address completely overwrites the first. -/
theorem store64_overwrite_same (m : Mem) (a : Nat) (v1 v2 : Word64) :
    store64 (store64 m a v1) a v2 = store64 m a v2 := by
  funext addr
  unfold store64
  by_cases ha : a ≤ addr ∧ addr < a + 8
  · simp [ha]
  · simp [ha]

/-- Theorem 7 (Negative Control): Partial 4-byte overlap (`b = a + 4`) corrupts a 64-bit load
    even though `a ≠ b`. -/
theorem neg_partial_overlap_alias_counterexample :
    ∃ (m : Mem) (a b : Nat) (v : Word64),
      a ≠ b ∧ load64 (store64 m b v) a ≠ load64 m a := by
  refine ⟨fun _ => 0#8, 16, 20, 0x0102030405060708#64, by decide, ?_⟩
  decide

/-!
## Part 2 — ARM64 Virtual-Register IR, Observable Trace Semantics, and Pure-Step Invariance
-/

/-- Virtual register / SSA instruction identifier. -/
abbrev Reg := Nat

/-- Observable external/synchronization event recorded in the execution trace. -/
inductive ObsEvent where
  | call (fnId : Nat) (arg : Word64)
  | barrier (kind : Nat)
  | rcOp (ptr : Word64)
  | wipe (ptr : Word64)
  deriving DecidableEq, Repr

/-- Machine state: 64-bit GPR file, 64-bit FP (`Dt`) file, byte-addressed memory, and trace. -/
structure State where
  gpr   : Reg → Word64
  fpr   : Reg → Word64
  mem   : Mem
  trace : List ObsEvent

/-- Update one GPR register. -/
def State.setGpr (st : State) (r : Reg) (v : Word64) : State :=
  { st with gpr := fun r' => if r' = r then v else st.gpr r' }

/-- Update one FP (`Dt`) register. -/
def State.setFpr (st : State) (r : Reg) (v : Word64) : State :=
  { st with fpr := fun r' => if r' = r then v else st.fpr r' }

/-- External environment semantics for foreign calls and memory barriers. -/
structure Env where
  callMem    : Nat → Word64 → Mem → Mem
  callRet    : Nat → Word64 → Mem → Word64
  barrierMem : Nat → Mem → Mem

/-- Effective address for unsigned-offset addressing `[base, #off]`. -/
def addrUoff (st : State) (base : Reg) (off : Nat) : Nat :=
  (st.gpr base).toNat + off

/-- Effective address for scaled-index addressing `[base, idx, LSL #3]`. -/
def addrLsl3 (st : State) (base idx : Reg) : Nat :=
  (st.gpr base).toNat + (st.gpr idx).toNat * 8

/-- AArch64 `LDR/STR Dt, [Xn, #uoff]` unsigned offset validity (`P1_EXT[#max_uoff] = 32760`). -/
def validF64Uoff (off : Nat) : Bool :=
  decide (off ≤ 32760 ∧ off % 8 = 0)

/-- ARM64 Low-ZIR instruction subset covering `arm64_direct_regs_ext.zed` B11 fusion and hazards. -/
inductive Inst where
  | loadOff         (dst base : Reg) (off : Nat)
  | loadIdx         (dst base idx : Reg)
  | bitcastI2F      (dst src : Reg)
  | fusedF64LoadOff (dst base : Reg) (off : Nat)
  | fusedF64LoadIdx (dst base idx : Reg)
  | storeOff        (base val : Reg) (off : Nat)
  | constI64        (dst : Reg) (imm : Word64)
  | aluAdd          (dst lhs rhs : Reg)
  | aluSub          (dst lhs rhs : Reg)
  | aluShl3         (dst src : Reg)
  | callExt         (dst : Reg) (fnId : Nat) (arg : Reg)
  | memBarrier      (kind : Nat)
  | rcOp            (ptr : Reg)
  | wipe            (ptr : Reg)
  | checkedDiv      (dst lhs rhs : Reg)
  deriving DecidableEq, Repr

/-- Exact single-step operational semantics (`none` denotes a synchronous trap). -/
def stepInst (env : Env) (st : State) : Inst → Option State
  | .loadOff dst base off =>
      some (st.setGpr dst (load64 st.mem (addrUoff st base off)))
  | .loadIdx dst base idx =>
      some (st.setGpr dst (load64 st.mem (addrLsl3 st base idx)))
  | .bitcastI2F dst src =>
      some (st.setFpr dst (st.gpr src))
  | .fusedF64LoadOff dst base off =>
      some (st.setFpr dst (load64 st.mem (addrUoff st base off)))
  | .fusedF64LoadIdx dst base idx =>
      some (st.setFpr dst (load64 st.mem (addrLsl3 st base idx)))
  | .storeOff base val off =>
      some { st with mem := store64 st.mem (addrUoff st base off) (st.gpr val) }
  | .constI64 dst imm =>
      some (st.setGpr dst imm)
  | .aluAdd dst lhs rhs =>
      some (st.setGpr dst (st.gpr lhs + st.gpr rhs))
  | .aluSub dst lhs rhs =>
      some (st.setGpr dst (st.gpr lhs - st.gpr rhs))
  | .aluShl3 dst src =>
      some (st.setGpr dst (st.gpr src <<< 3))
  | .callExt dst fnId arg =>
      let argV := st.gpr arg
      let mem' := env.callMem fnId argV st.mem
      let retV := env.callRet fnId argV st.mem
      some { (st.setGpr dst retV) with
             mem := mem'
             trace := st.trace ++ [ObsEvent.call fnId argV] }
  | .memBarrier kind =>
      some { st with
             mem := env.barrierMem kind st.mem
             trace := st.trace ++ [ObsEvent.barrier kind] }
  | .rcOp ptr =>
      let p := st.gpr ptr
      let cur := load64 st.mem p.toNat
      some { st with
             mem := store64 st.mem p.toNat (cur + 1#64)
             trace := st.trace ++ [ObsEvent.rcOp p] }
  | .wipe ptr =>
      let p := st.gpr ptr
      some { st with
             mem := store64 st.mem p.toNat 0#64
             trace := st.trace ++ [ObsEvent.wipe p] }
  | .checkedDiv dst lhs rhs =>
      if st.gpr rhs = 0#64 then
        none
      else
        some (st.setGpr dst (st.gpr lhs / st.gpr rhs))

/-- Sequential execution of an instruction list. -/
def execProg (env : Env) (st : State) : List Inst → Option State
  | [] => some st
  | i :: rest =>
      match stepInst env st i with
      | none => none
      | some st' => execProg env st' rest

/-- Theorem 8: `execProg` distributes over list concatenation. -/
theorem execProg_append (env : Env) (st : State) (p1 p2 : List Inst) :
    execProg env st (p1 ++ p2) = (execProg env st p1).bind (fun st' => execProg env st' p2) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execProg]
      cases h : stepInst env st i with
      | none => rfl
      | some st' => exact ih st'

/-- Syntactic memory-hazard classifier mirroring `p1_no_mem_write_between` in `arm64_direct_regs_ext.zed`. -/
def isMemHazard : Inst → Bool
  | .storeOff _ _ _   => true
  | .callExt _ _ _    => true
  | .memBarrier _     => true
  | .rcOp _           => true
  | .wipe _           => true
  | .checkedDiv _ _ _ => true
  | _                 => false

/-- Compiler guard: true iff no memory-writing, call, RC, wipe, barrier, or trapping instruction
    occurs in the intervening instruction list `mid`. -/
def noMemHazardBetween (mid : List Inst) : Bool :=
  mid.all (fun i => !isMemHazard i)

/-- GPRs read by a single instruction. -/
def instReadsGpr : Inst → List Reg
  | .loadOff _ base _         => [base]
  | .loadIdx _ base idx       => [base, idx]
  | .bitcastI2F _ src         => [src]
  | .fusedF64LoadOff _ base _ => [base]
  | .fusedF64LoadIdx _ base idx => [base, idx]
  | .storeOff base val _      => [base, val]
  | .constI64 _ _             => []
  | .aluAdd _ lhs rhs         => [lhs, rhs]
  | .aluSub _ lhs rhs         => [lhs, rhs]
  | .aluShl3 _ src            => [src]
  | .callExt _ _ arg          => [arg]
  | .memBarrier _             => []
  | .rcOp ptr                 => [ptr]
  | .wipe ptr                 => [ptr]
  | .checkedDiv _ lhs rhs     => [lhs, rhs]

/-- Optional GPR written by a single instruction. -/
def instWritesGpr : Inst → Option Reg
  | .loadOff dst _ _      => some dst
  | .loadIdx dst _ _      => some dst
  | .constI64 dst _       => some dst
  | .aluAdd dst _ _       => some dst
  | .aluSub dst _ _       => some dst
  | .aluShl3 dst _        => some dst
  | .callExt dst _ _      => some dst
  | .checkedDiv dst _ _   => some dst
  | _                     => none

/-- Predicate: no instruction in `prog` reads GPR `r`. -/
def noReadGpr (prog : List Inst) (r : Reg) : Prop :=
  ∀ i ∈ prog, r ∉ instReadsGpr i

/-- Predicate: no instruction in `prog` writes GPR `r`. -/
def noWriteGpr (prog : List Inst) (r : Reg) : Prop :=
  ∀ i ∈ prog, instWritesGpr i ≠ some r

/-- Theorem 9: Any single non-hazard instruction never traps and preserves `mem` and `trace`. -/
theorem noHazard_step_preserves_mem_trace (env : Env) (st : State) (i : Inst)
    (h : isMemHazard i = false) :
    ∃ st', stepInst env st i = some st' ∧ st'.mem = st.mem ∧ st'.trace = st.trace := by
  cases i <;> simp [isMemHazard] at h <;> simp [stepInst, State.setGpr, State.setFpr]

/-- Theorem 10: Any sequence passing `noMemHazardBetween` never traps and preserves `mem` and `trace`. -/
theorem noMemHazardBetween_preserves_mem_trace (env : Env) (st : State) (mid : List Inst)
    (h : noMemHazardBetween mid = true) :
    ∃ st', execProg env st mid = some st' ∧ st'.mem = st.mem ∧ st'.trace = st.trace := by
  induction mid generalizing st with
  | nil => exact ⟨st, rfl, rfl, rfl⟩
  | cons i rest ih =>
      simp only [noMemHazardBetween, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨st1, hstep, hmem1, htr1⟩ := noHazard_step_preserves_mem_trace env st i h.1
      obtain ⟨st2, hrest, hmem2, htr2⟩ := ih st1 h.2
      refine ⟨st2, ?_, hmem2.trans hmem1, htr2.trans htr1⟩
      simp [execProg, hstep, hrest]

/-- Helper: a single instruction that does not write GPR `r` preserves `gpr r`. -/
theorem stepInst_preserves_unwritten_gpr (env : Env) (st st' : State) (i : Inst) (r : Reg)
    (hstep : stepInst env st i = some st') (hnw : instWritesGpr i ≠ some r) :
    st'.gpr r = st.gpr r := by
  cases i with
  | loadOff dst base off =>
      simp [stepInst, State.setGpr] at hstep
      simp [instWritesGpr] at hnw
      subst hstep; simp [Ne.symm hnw]
  | loadIdx dst base idx =>
      simp [stepInst, State.setGpr] at hstep
      simp [instWritesGpr] at hnw
      subst hstep; simp [Ne.symm hnw]
  | bitcastI2F dst src =>
      simp [stepInst, State.setFpr] at hstep; subst hstep; rfl
  | fusedF64LoadOff dst base off =>
      simp [stepInst, State.setFpr] at hstep; subst hstep; rfl
  | fusedF64LoadIdx dst base idx =>
      simp [stepInst, State.setFpr] at hstep; subst hstep; rfl
  | storeOff base val off =>
      simp [stepInst] at hstep; subst hstep; rfl
  | constI64 dst imm =>
      simp [stepInst, State.setGpr] at hstep
      simp [instWritesGpr] at hnw
      subst hstep; simp [Ne.symm hnw]
  | aluAdd dst lhs rhs =>
      simp [stepInst, State.setGpr] at hstep
      simp [instWritesGpr] at hnw
      subst hstep; simp [Ne.symm hnw]
  | aluSub dst lhs rhs =>
      simp [stepInst, State.setGpr] at hstep
      simp [instWritesGpr] at hnw
      subst hstep; simp [Ne.symm hnw]
  | aluShl3 dst src =>
      simp [stepInst, State.setGpr] at hstep
      simp [instWritesGpr] at hnw
      subst hstep; simp [Ne.symm hnw]
  | callExt dst fnId arg =>
      simp [stepInst, State.setGpr] at hstep
      simp [instWritesGpr] at hnw
      subst hstep; simp [Ne.symm hnw]
  | memBarrier kind =>
      simp [stepInst] at hstep; subst hstep; rfl
  | rcOp ptr =>
      simp [stepInst] at hstep; subst hstep; rfl
  | wipe ptr =>
      simp [stepInst] at hstep; subst hstep; rfl
  | checkedDiv dst lhs rhs =>
      simp [stepInst] at hstep
      obtain ⟨_, hstep⟩ := hstep
      simp [instWritesGpr] at hnw
      subst hstep
      simp [State.setGpr, Ne.symm hnw]

/-- Theorem 11: Any program with `noWriteGpr prog r` preserves `gpr r` across execution. -/
theorem execProg_preserves_unwritten_gpr (env : Env) (st st' : State) (prog : List Inst) (r : Reg)
    (hexec : execProg env st prog = some st') (hnw : noWriteGpr prog r) :
    st'.gpr r = st.gpr r := by
  induction prog generalizing st with
  | nil =>
      simp [execProg] at hexec
      subst hexec; rfl
  | cons i rest ih =>
      simp [execProg] at hexec
      cases hs : stepInst env st i with
      | none => simp [hs] at hexec
      | some st1 =>
          simp [hs] at hexec
          have h1 := stepInst_preserves_unwritten_gpr env st st1 i r hs (hnw i (by simp))
          have h2 := ih st1 hexec (fun j hj => hnw j (by simp [hj]))
          exact h2.trans h1

/-!
## Part 3 — Observable Equivalence & Strict-Adjacency Load-to-Bitcast Fusion Soundness
-/

/-- Two machine states are observably equivalent modulo a dead single-use GPR `deadGpr`:
    identical memory, identical external/barrier trace, identical FP register file,
    and identical GPR values on every register `r ≠ deadGpr`. -/
structure ObsEquiv (deadGpr : Reg) (s1 s2 : State) : Prop where
  mem_eq   : s1.mem = s2.mem
  trace_eq : s1.trace = s2.trace
  fpr_eq   : s1.fpr = s2.fpr
  gpr_eq   : ∀ r : Reg, r ≠ deadGpr → s1.gpr r = s2.gpr r

/-- Lifted observable equivalence on `Option State` (traps must match identically). -/
def OptObsEquiv (deadGpr : Reg) : Option State → Option State → Prop
  | none, none => True
  | some s1, some s2 => ObsEquiv deadGpr s1 s2
  | _, _ => False

/-- Theorem 12: `ObsEquiv` is an equivalence relation. -/
theorem obsEquiv_refl (d : Reg) (s : State) : ObsEquiv d s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem obsEquiv_symm (d : Reg) {s1 s2 : State} (h : ObsEquiv d s1 s2) : ObsEquiv d s2 s1 :=
  ⟨h.mem_eq.symm, h.trace_eq.symm, h.fpr_eq.symm, fun r hr => (h.gpr_eq r hr).symm⟩

theorem obsEquiv_trans (d : Reg) {s1 s2 s3 : State}
    (h12 : ObsEquiv d s1 s2) (h23 : ObsEquiv d s2 s3) : ObsEquiv d s1 s3 :=
  ⟨h12.mem_eq.trans h23.mem_eq,
   h12.trace_eq.trans h23.trace_eq,
   h12.fpr_eq.trans h23.fpr_eq,
   fun r hr => (h12.gpr_eq r hr).trans (h23.gpr_eq r hr)⟩

/-- Helper: executing a single instruction that does not read `deadGpr` preserves `OptObsEquiv`. -/
theorem stepInst_preserves_obsEquiv (env : Env) (deadGpr : Reg) (s1 s2 : State) (i : Inst)
    (heq : ObsEquiv deadGpr s1 s2) (hnr : deadGpr ∉ instReadsGpr i) :
    OptObsEquiv deadGpr (stepInst env s1 i) (stepInst env s2 i) := by
  have hg : ∀ r, r ∈ instReadsGpr i → s1.gpr r = s2.gpr r := by
    intro r hr
    apply heq.gpr_eq r
    intro hEq
    subst hEq
    exact hnr hr
  cases i with
  | loadOff dst base off =>
      have hb : s1.gpr base = s2.gpr base := hg base (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setGpr, addrUoff, hb, heq.mem_eq]
      exact ⟨rfl, heq.trace_eq, heq.fpr_eq, fun r hr => by
        by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩
  | loadIdx dst base idx =>
      have hb : s1.gpr base = s2.gpr base := hg base (by simp [instReadsGpr])
      have hi : s1.gpr idx = s2.gpr idx := hg idx (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setGpr, addrLsl3, hb, hi, heq.mem_eq]
      exact ⟨rfl, heq.trace_eq, heq.fpr_eq, fun r hr => by
        by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩
  | bitcastI2F dst src =>
      have hs : s1.gpr src = s2.gpr src := hg src (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setFpr, hs]
      refine ⟨heq.mem_eq, heq.trace_eq, ?_, heq.gpr_eq⟩
      funext r
      by_cases hd : r = dst
      · simp [hd]
      · simp [hd, heq.fpr_eq]
  | fusedF64LoadOff dst base off =>
      have hb : s1.gpr base = s2.gpr base := hg base (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setFpr, addrUoff, hb, heq.mem_eq]
      refine ⟨rfl, heq.trace_eq, ?_, heq.gpr_eq⟩
      funext r
      by_cases hd : r = dst
      · simp [hd]
      · simp [hd, heq.fpr_eq]
  | fusedF64LoadIdx dst base idx =>
      have hb : s1.gpr base = s2.gpr base := hg base (by simp [instReadsGpr])
      have hi : s1.gpr idx = s2.gpr idx := hg idx (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setFpr, addrLsl3, hb, hi, heq.mem_eq]
      refine ⟨rfl, heq.trace_eq, ?_, heq.gpr_eq⟩
      funext r
      by_cases hd : r = dst
      · simp [hd]
      · simp [hd, heq.fpr_eq]
  | storeOff base val off =>
      have hb : s1.gpr base = s2.gpr base := hg base (by simp [instReadsGpr])
      have hv : s1.gpr val = s2.gpr val := hg val (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, addrUoff, hb, hv, heq.mem_eq]
      exact ⟨rfl, heq.trace_eq, heq.fpr_eq, heq.gpr_eq⟩
  | constI64 dst imm =>
      simp only [stepInst, OptObsEquiv, State.setGpr]
      exact ⟨heq.mem_eq, heq.trace_eq, heq.fpr_eq, fun r hr => by
        by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩
  | aluAdd dst lhs rhs =>
      have hl : s1.gpr lhs = s2.gpr lhs := hg lhs (by simp [instReadsGpr])
      have hr' : s1.gpr rhs = s2.gpr rhs := hg rhs (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setGpr, hl, hr']
      exact ⟨heq.mem_eq, heq.trace_eq, heq.fpr_eq, fun r hr => by
        by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩
  | aluSub dst lhs rhs =>
      have hl : s1.gpr lhs = s2.gpr lhs := hg lhs (by simp [instReadsGpr])
      have hr' : s1.gpr rhs = s2.gpr rhs := hg rhs (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setGpr, hl, hr']
      exact ⟨heq.mem_eq, heq.trace_eq, heq.fpr_eq, fun r hr => by
        by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩
  | aluShl3 dst src =>
      have hs : s1.gpr src = s2.gpr src := hg src (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setGpr, hs]
      exact ⟨heq.mem_eq, heq.trace_eq, heq.fpr_eq, fun r hr => by
        by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩
  | callExt dst fnId arg =>
      have ha : s1.gpr arg = s2.gpr arg := hg arg (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, State.setGpr, ha, heq.mem_eq, heq.trace_eq]
      exact ⟨rfl, rfl, heq.fpr_eq, fun r hr => by
        by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩
  | memBarrier kind =>
      simp only [stepInst, OptObsEquiv, heq.mem_eq, heq.trace_eq]
      exact ⟨rfl, rfl, heq.fpr_eq, heq.gpr_eq⟩
  | rcOp ptr =>
      have hp : s1.gpr ptr = s2.gpr ptr := hg ptr (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, hp, heq.mem_eq, heq.trace_eq]
      exact ⟨rfl, rfl, heq.fpr_eq, heq.gpr_eq⟩
  | wipe ptr =>
      have hp : s1.gpr ptr = s2.gpr ptr := hg ptr (by simp [instReadsGpr])
      simp only [stepInst, OptObsEquiv, hp, heq.mem_eq, heq.trace_eq]
      exact ⟨rfl, rfl, heq.fpr_eq, heq.gpr_eq⟩
  | checkedDiv dst lhs rhs =>
      have hl : s1.gpr lhs = s2.gpr lhs := hg lhs (by simp [instReadsGpr])
      have hr' : s1.gpr rhs = s2.gpr rhs := hg rhs (by simp [instReadsGpr])
      simp only [stepInst, hl, hr']
      split
      · simp [OptObsEquiv]
      · simp only [OptObsEquiv, State.setGpr]
        exact ⟨heq.mem_eq, heq.trace_eq, heq.fpr_eq, fun r hr => by
          by_cases hd : r = dst <;> simp [hd, heq.gpr_eq r hr]⟩

/-- Helper: any continuation `prog` with `noReadGpr prog deadGpr` preserves `OptObsEquiv`. -/
theorem execProg_preserves_obsEquiv (env : Env) (deadGpr : Reg) (s1 s2 : State) (prog : List Inst)
    (heq : ObsEquiv deadGpr s1 s2) (hnr : noReadGpr prog deadGpr) :
    OptObsEquiv deadGpr (execProg env s1 prog) (execProg env s2 prog) := by
  induction prog generalizing s1 s2 with
  | nil => exact heq
  | cons i rest ih =>
      have hstep := stepInst_preserves_obsEquiv env deadGpr s1 s2 i heq (hnr i (by simp))
      simp only [execProg]
      cases hs1 : stepInst env s1 i <;> cases hs2 : stepInst env s2 i <;>
        simp [hs1, hs2, OptObsEquiv] at hstep ⊢
      exact ih _ _ hstep (fun j hj => hnr j (by simp [hj]))

/-- Theorem 13: Strict-adjacency `loadOff` + `bitcastI2F` fusion into `fusedF64LoadOff`
    preserves exact observable semantics for all environments and states. -/
theorem adjacent_loadOff_bitcast_fuse_sound (env : Env) (st : State)
    (ldReg base fpDst : Reg) (off : Nat) :
    OptObsEquiv ldReg
      (execProg env st [.loadOff ldReg base off, .bitcastI2F fpDst ldReg])
      (execProg env st [.fusedF64LoadOff fpDst base off]) := by
  simp only [execProg, stepInst, OptObsEquiv, State.setGpr, State.setFpr, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, fun r hr => by simp [hr]⟩

/-- Theorem 14: Strict-adjacency `loadIdx` + `bitcastI2F` fusion into `fusedF64LoadIdx`
    preserves exact observable semantics for all environments and states. -/
theorem adjacent_loadIdx_bitcast_fuse_sound (env : Env) (st : State)
    (ldReg base idx fpDst : Reg) :
    OptObsEquiv ldReg
      (execProg env st [.loadIdx ldReg base idx, .bitcastI2F fpDst ldReg])
      (execProg env st [.fusedF64LoadIdx fpDst base idx]) := by
  simp only [execProg, stepInst, OptObsEquiv, State.setGpr, State.setFpr, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, fun r hr => by simp [hr]⟩

/-- Theorem 15 (Positive Control D): Adjacent `loadOff` + `bitcastI2F` BEFORE an aliasing
    `storeOff` to the exact same `(base, off)` still fuses soundly and reads the pre-store value. -/
theorem adjacent_loadOff_fuse_before_aliasing_store_sound (env : Env) (st : State)
    (ldReg base val fpDst : Reg) (off : Nat)
    (hnb : ldReg ≠ base) (hnv : ldReg ≠ val) :
    OptObsEquiv ldReg
      (execProg env st [.loadOff ldReg base off, .bitcastI2F fpDst ldReg, .storeOff base val off])
      (execProg env st [.fusedF64LoadOff fpDst base off, .storeOff base val off]) := by
  have hadj := adjacent_loadOff_bitcast_fuse_sound env st ldReg base fpDst off
  simp only [execProg, stepInst, OptObsEquiv, State.setGpr, State.setFpr, addrUoff, ↓reduceIte] at hadj ⊢
  have h1 : (if base = ldReg then load64 st.mem ((st.gpr base).toNat + off) else st.gpr base) = st.gpr base := by
    simp [Ne.symm hnb]
  have h2 : (if val = ldReg then load64 st.mem ((st.gpr base).toNat + off) else st.gpr val) = st.gpr val := by
    simp [Ne.symm hnv]
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl, fun r hr => by simp [hr]⟩

/-- Theorem 16: Scaled-address `loadOff(base + (idx << 3), 0)` + `bitcastI2F` fuses to
    `fusedF64LoadIdx(base, idx)` with identical FP result whenever `base + idx * 8 < 2^64`. -/
theorem adjacent_scaled_addr_lsl3_fuse_sound (env : Env) (st : State)
    (tmp addr ldReg base idx fpDst : Reg)
    (htb : tmp ≠ base) (hti : tmp ≠ idx) (hab : addr ≠ base) (hai : addr ≠ idx)
    (hNoWrap : (st.gpr base).toNat + (st.gpr idx).toNat * 8 < 2 ^ 64) :
    ∃ s1 s2,
      execProg env st [.aluShl3 tmp idx, .aluAdd addr base tmp,
                       .loadOff ldReg addr 0, .bitcastI2F fpDst ldReg] = some s1 ∧
      execProg env st [.aluShl3 tmp idx, .aluAdd addr base tmp,
                       .fusedF64LoadIdx fpDst base idx] = some s2 ∧
      ObsEquiv ldReg s1 s2 := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [State.setGpr, State.setFpr, addrUoff, addrLsl3, ↓reduceIte]
  have htb' : base ≠ tmp := Ne.symm htb
  have hab' : base ≠ addr := Ne.symm hab
  have hti' : idx ≠ tmp := Ne.symm hti
  have hai' : idx ≠ addr := Ne.symm hai
  have haddr : (st.gpr base + (st.gpr idx <<< 3)).toNat + 0 =
               (st.gpr base).toNat + (st.gpr idx).toNat * 8 := by
    have hidxBound : (st.gpr idx).toNat * 8 < 2 ^ 64 := by omega
    have hshl : (st.gpr idx <<< 3).toNat = (st.gpr idx).toNat * 8 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt hidxBound
    rw [Nat.add_zero, BitVec.toNat_add, hshl]
    exact Nat.mod_eq_of_lt hNoWrap
  simp only [htb', hab', hti', hai', ↓reduceIte, haddr]
  exact ⟨rfl, rfl, rfl, fun r hr => by simp [hr]⟩

/-!
## Part 4 — B11 Compiler Guard (`noMemHazardBetween`) & Contextual Preservation Theorems
-/

/-- Theorem 17: Strictly adjacent load+bitcast (`mid = []`) always satisfies `noMemHazardBetween`. -/
theorem noMemHazardBetween_nil : noMemHazardBetween [] = true := rfl

/-- Theorem 18: Deferring `loadOff` across any `noMemHazardBetween` sequence and fusing with
    `bitcastI2F` preserves exact observable state (`OptObsEquiv ldReg`). -/
theorem defer_loadOff_across_noHazard_sound (env : Env) (st : State)
    (mid : List Inst) (ldReg base fpDst : Reg) (off : Nat)
    (hNoHaz : noMemHazardBetween mid = true)
    (hNoRead : noReadGpr mid ldReg)
    (hNoWriteBase : noWriteGpr mid base)
    (hNoWriteLd : noWriteGpr mid ldReg) :
    OptObsEquiv ldReg
      (execProg env st ([.loadOff ldReg base off] ++ mid ++ [.bitcastI2F fpDst ldReg]))
      (execProg env st (mid ++ [.fusedF64LoadOff fpDst base off])) := by
  let stLoad := st.setGpr ldReg (load64 st.mem (addrUoff st base off))
  have hInitEquiv : ObsEquiv ldReg stLoad st :=
    ⟨rfl, rfl, rfl, fun r hr => by simp [stLoad, State.setGpr, hr]⟩
  obtain ⟨stMid1, hMid1, _, _⟩ := noMemHazardBetween_preserves_mem_trace env stLoad mid hNoHaz
  obtain ⟨stMid2, hMid2, hMem2, _⟩ := noMemHazardBetween_preserves_mem_trace env st mid hNoHaz
  have hMidEquiv := execProg_preserves_obsEquiv env ldReg stLoad st mid hInitEquiv hNoRead
  rw [hMid1, hMid2] at hMidEquiv
  simp only [OptObsEquiv] at hMidEquiv
  have hLdPres : stMid1.gpr ldReg = load64 st.mem (addrUoff st base off) := by
    have h := execProg_preserves_unwritten_gpr env stLoad stMid1 mid ldReg hMid1 hNoWriteLd
    simpa [stLoad, State.setGpr] using h
  have hBasePres : stMid2.gpr base = st.gpr base :=
    execProg_preserves_unwritten_gpr env st stMid2 mid base hMid2 hNoWriteBase
  have hAddrEq : addrUoff stMid2 base off = addrUoff st base off := by
    simp [addrUoff, hBasePres]
  have hValEq : stMid1.gpr ldReg = load64 stMid2.mem (addrUoff stMid2 base off) := by
    rw [hLdPres, hMem2, hAddrEq]
  rw [execProg_append, execProg_append, execProg_append]
  have hStepLoad : execProg env st [.loadOff ldReg base off] = some stLoad := rfl
  rw [hStepLoad]
  simp only [Option.bind_some, hMid1, hMid2, execProg, stepInst, OptObsEquiv, State.setFpr, hValEq]
  refine ⟨hMidEquiv.mem_eq, hMidEquiv.trace_eq, ?_, hMidEquiv.gpr_eq⟩
  funext r
  by_cases hd : r = fpDst
  · simp [hd]
  · simp [hd, hMidEquiv.fpr_eq]

/-- Theorem 19: Deferring `loadIdx` across any `noMemHazardBetween` sequence and fusing with
    `bitcastI2F` preserves exact observable state (`OptObsEquiv ldReg`). -/
theorem defer_loadIdx_across_noHazard_sound (env : Env) (st : State)
    (mid : List Inst) (ldReg base idx fpDst : Reg)
    (hNoHaz : noMemHazardBetween mid = true)
    (hNoRead : noReadGpr mid ldReg)
    (hNoWriteBase : noWriteGpr mid base)
    (hNoWriteIdx : noWriteGpr mid idx)
    (hNoWriteLd : noWriteGpr mid ldReg) :
    OptObsEquiv ldReg
      (execProg env st ([.loadIdx ldReg base idx] ++ mid ++ [.bitcastI2F fpDst ldReg]))
      (execProg env st (mid ++ [.fusedF64LoadIdx fpDst base idx])) := by
  let stLoad := st.setGpr ldReg (load64 st.mem (addrLsl3 st base idx))
  have hInitEquiv : ObsEquiv ldReg stLoad st :=
    ⟨rfl, rfl, rfl, fun r hr => by simp [stLoad, State.setGpr, hr]⟩
  obtain ⟨stMid1, hMid1, _, _⟩ := noMemHazardBetween_preserves_mem_trace env stLoad mid hNoHaz
  obtain ⟨stMid2, hMid2, hMem2, _⟩ := noMemHazardBetween_preserves_mem_trace env st mid hNoHaz
  have hMidEquiv := execProg_preserves_obsEquiv env ldReg stLoad st mid hInitEquiv hNoRead
  rw [hMid1, hMid2] at hMidEquiv
  simp only [OptObsEquiv] at hMidEquiv
  have hLdPres : stMid1.gpr ldReg = load64 st.mem (addrLsl3 st base idx) := by
    have h := execProg_preserves_unwritten_gpr env stLoad stMid1 mid ldReg hMid1 hNoWriteLd
    simpa [stLoad, State.setGpr] using h
  have hBasePres : stMid2.gpr base = st.gpr base :=
    execProg_preserves_unwritten_gpr env st stMid2 mid base hMid2 hNoWriteBase
  have hIdxPres : stMid2.gpr idx = st.gpr idx :=
    execProg_preserves_unwritten_gpr env st stMid2 mid idx hMid2 hNoWriteIdx
  have hAddrEq : addrLsl3 stMid2 base idx = addrLsl3 st base idx := by
    simp [addrLsl3, hBasePres, hIdxPres]
  have hValEq : stMid1.gpr ldReg = load64 stMid2.mem (addrLsl3 stMid2 base idx) := by
    rw [hLdPres, hMem2, hAddrEq]
  rw [execProg_append, execProg_append, execProg_append]
  have hStepLoad : execProg env st [.loadIdx ldReg base idx] = some stLoad := rfl
  rw [hStepLoad]
  simp only [Option.bind_some, hMid1, hMid2, execProg, stepInst, OptObsEquiv, State.setFpr, hValEq]
  refine ⟨hMidEquiv.mem_eq, hMidEquiv.trace_eq, ?_, hMidEquiv.gpr_eq⟩
  funext r
  by_cases hd : r = fpDst
  · simp [hd]
  · simp [hd, hMidEquiv.fpr_eq]

/-- Theorem 20 (Contextual Soundness): Under any suffix continuation `rest` that does not read
    the single-use `ldReg` (including arbitrary subsequent stores, calls, barriers, or traps),
    B11 `loadOff`+`bitcastI2F` fusion across `mid` preserves exact whole-program observable semantics. -/
theorem defer_loadOff_with_continuation_sound (env : Env) (st : State)
    (mid rest : List Inst) (ldReg base fpDst : Reg) (off : Nat)
    (hNoHaz : noMemHazardBetween mid = true)
    (hNoReadMid : noReadGpr mid ldReg)
    (hNoReadRest : noReadGpr rest ldReg)
    (hNoWriteBase : noWriteGpr mid base)
    (hNoWriteLd : noWriteGpr mid ldReg) :
    OptObsEquiv ldReg
      (execProg env st (([.loadOff ldReg base off] ++ mid ++ [.bitcastI2F fpDst ldReg]) ++ rest))
      (execProg env st ((mid ++ [.fusedF64LoadOff fpDst base off]) ++ rest)) := by
  have hPrefix := defer_loadOff_across_noHazard_sound env st mid ldReg base fpDst off
    hNoHaz hNoReadMid hNoWriteBase hNoWriteLd
  rw [execProg_append env st ([Inst.loadOff ldReg base off] ++ mid ++ [Inst.bitcastI2F fpDst ldReg]) rest,
      execProg_append env st (mid ++ [Inst.fusedF64LoadOff fpDst base off]) rest]
  generalize execProg env st ([Inst.loadOff ldReg base off] ++ mid ++ [Inst.bitcastI2F fpDst ldReg]) = r1 at hPrefix ⊢
  generalize execProg env st (mid ++ [Inst.fusedF64LoadOff fpDst base off]) = r2 at hPrefix ⊢
  cases r1 with
  | none =>
      cases r2 with
      | none => trivial
      | some _ => exact False.elim hPrefix
  | some s1 =>
      cases r2 with
      | none => exact False.elim hPrefix
      | some s2 =>
          simp only [Option.bind_some]
          exact execProg_preserves_obsEquiv env ldReg s1 s2 rest hPrefix hNoReadRest

/-!
## Part 5 — Semantic Memory-Disjointness Soundness Across Disjoint Store Chains
-/

/-- Semantic memory-disjointness invariant for an intervening sequence `mid` relative to
    a fixed target 8-byte load address `ldAddr`: every step in `mid` is either hazard-free
    or a `storeOff` whose dynamic effective address is strictly byte-disjoint from `ldAddr`. -/
inductive DisjointMid (env : Env) (ldAddr : Nat) : State → List Inst → Prop where
  | nil (st : State) : DisjointMid env ldAddr st []
  | cons_noHazard (st st' : State) (i : Inst) (rest : List Inst)
      (hNoHaz : isMemHazard i = false)
      (hStep : stepInst env st i = some st')
      (hRest : DisjointMid env ldAddr st' rest) :
      DisjointMid env ldAddr st (i :: rest)
  | cons_disjointStore (st : State) (stBase stVal : Reg) (stOff : Nat) (rest : List Inst)
      (hDisj : disjoint64 ldAddr (addrUoff st stBase stOff))
      (hRest : DisjointMid env ldAddr
        { st with mem := store64 st.mem (addrUoff st stBase stOff) (st.gpr stVal) } rest) :
      DisjointMid env ldAddr st (.storeOff stBase stVal stOff :: rest)

/-- Theorem 21: Any `DisjointMid` sequence terminates without trapping and preserves the
    exact 64-bit word at `ldAddr`. -/
theorem disjointMid_preserves_load64 (env : Env) (ldAddr : Nat) (st : State) (mid : List Inst)
    (h : DisjointMid env ldAddr st mid) :
    ∃ st', execProg env st mid = some st' ∧ load64 st'.mem ldAddr = load64 st.mem ldAddr := by
  induction h with
  | nil st => exact ⟨st, rfl, rfl⟩
  | cons_noHazard st st1 i rest hNoHaz hStep _ ih =>
      obtain ⟨st1', hStep', hMem1, _⟩ := noHazard_step_preserves_mem_trace env st i hNoHaz
      rw [hStep] at hStep'
      injection hStep' with hEq
      subst hEq
      obtain ⟨st2, hExec, hLd⟩ := ih
      refine ⟨st2, ?_, ?_⟩
      · simp [execProg, hStep, hExec]
      · rw [hLd, hMem1]
  | cons_disjointStore st stBase stVal stOff rest hDisj _ ih =>
      obtain ⟨st2, hExec, hLd⟩ := ih
      refine ⟨st2, ?_, ?_⟩
      · simp [execProg, stepInst, hExec]
      · rw [hLd]
        exact load64_store64_disjoint st.mem ldAddr (addrUoff st stBase stOff) (st.gpr stVal) hDisj

/-- Theorem 22: Deferring `loadOff` across a single byte-disjoint `storeOff` preserves exact
    observable semantics (`OptObsEquiv ldReg`). -/
theorem defer_loadOff_across_disjoint_store_sound (env : Env) (st : State)
    (ldReg base stBase stVal fpDst : Reg) (off stOff : Nat)
    (hDisj : disjoint64 (addrUoff st base off) (addrUoff st stBase stOff))
    (hnsb : ldReg ≠ stBase) (hnsv : ldReg ≠ stVal) :
    OptObsEquiv ldReg
      (execProg env st [.loadOff ldReg base off, .storeOff stBase stVal stOff, .bitcastI2F fpDst ldReg])
      (execProg env st [.storeOff stBase stVal stOff, .fusedF64LoadOff fpDst base off]) := by
  simp only [execProg, stepInst, OptObsEquiv, State.setGpr, State.setFpr, addrUoff, ↓reduceIte]
  have hsb : (if stBase = ldReg then load64 st.mem ((st.gpr base).toNat + off) else st.gpr stBase) =
             st.gpr stBase := by simp [Ne.symm hnsb]
  have hsv : (if stVal = ldReg then load64 st.mem ((st.gpr base).toNat + off) else st.gpr stVal) =
             st.gpr stVal := by simp [Ne.symm hnsv]
  rw [hsb, hsv]
  have hLd : load64 (store64 st.mem ((st.gpr stBase).toNat + stOff) (st.gpr stVal))
               ((st.gpr base).toNat + off) =
             load64 st.mem ((st.gpr base).toNat + off) :=
    load64_store64_disjoint st.mem ((st.gpr base).toNat + off)
      ((st.gpr stBase).toNat + stOff) (st.gpr stVal) hDisj
  rw [hLd]
  exact ⟨rfl, rfl, rfl, fun r hr => by simp [hr]⟩

/-- Theorem 23: Corollary for 8-byte-aligned distinct offsets on the same base pointer:
    deferring `loadOff(base, off1)` across `storeOff(base, val, off2)` is sound. -/
theorem defer_loadOff_across_aligned_distinct_store_sound (env : Env) (st : State)
    (ldReg base val fpDst : Reg) (off1 off2 : Nat)
    (hAl1 : off1 % 8 = 0) (hAl2 : off2 % 8 = 0) (hBaseAl : (st.gpr base).toNat % 8 = 0)
    (hNeOff : off1 ≠ off2)
    (hnb : ldReg ≠ base) (hnv : ldReg ≠ val) :
    OptObsEquiv ldReg
      (execProg env st [.loadOff ldReg base off1, .storeOff base val off2, .bitcastI2F fpDst ldReg])
      (execProg env st [.storeOff base val off2, .fusedF64LoadOff fpDst base off1]) := by
  have hDisj : disjoint64 (addrUoff st base off1) (addrUoff st base off2) := by
    apply disjoint64_of_aligned_ne
    · unfold addrUoff; omega
    · unfold addrUoff; omega
    · unfold addrUoff; omega
  exact defer_loadOff_across_disjoint_store_sound env st ldReg base base val fpDst off1 off2
    hDisj hnb hnv

/-- Theorem 24: General inductive soundness across an arbitrary `DisjointMid` chain of pure
    instructions and disjoint `storeOff` instructions. -/
theorem defer_loadOff_across_disjoint_chain_sound (env : Env) (st : State)
    (mid : List Inst) (ldReg base fpDst : Reg) (off : Nat)
    (hDisjMid : DisjointMid env (addrUoff st base off) st mid)
    (hNoRead : noReadGpr mid ldReg)
    (hNoWriteBase : noWriteGpr mid base)
    (hNoWriteLd : noWriteGpr mid ldReg) :
    OptObsEquiv ldReg
      (execProg env st ([.loadOff ldReg base off] ++ mid ++ [.bitcastI2F fpDst ldReg]))
      (execProg env st (mid ++ [.fusedF64LoadOff fpDst base off])) := by
  let stLoad := st.setGpr ldReg (load64 st.mem (addrUoff st base off))
  have hInitEquiv : ObsEquiv ldReg stLoad st :=
    ⟨rfl, rfl, rfl, fun r hr => by simp [stLoad, State.setGpr, hr]⟩
  obtain ⟨stMid2, hMid2, hLd2⟩ :=
    disjointMid_preserves_load64 env (addrUoff st base off) st mid hDisjMid
  have hMidEquiv := execProg_preserves_obsEquiv env ldReg stLoad st mid hInitEquiv hNoRead
  rw [hMid2] at hMidEquiv
  cases hMid1 : execProg env stLoad mid with
  | none =>
      rw [hMid1] at hMidEquiv
      exact False.elim hMidEquiv
  | some stMid1 =>
      rw [hMid1] at hMidEquiv
      simp only [OptObsEquiv] at hMidEquiv
      have hLdPres : stMid1.gpr ldReg = load64 st.mem (addrUoff st base off) := by
        have h := execProg_preserves_unwritten_gpr env stLoad stMid1 mid ldReg hMid1 hNoWriteLd
        simpa [stLoad, State.setGpr] using h
      have hBasePres : stMid2.gpr base = st.gpr base :=
        execProg_preserves_unwritten_gpr env st stMid2 mid base hMid2 hNoWriteBase
      have hAddrEq : addrUoff stMid2 base off = addrUoff st base off := by
        simp [addrUoff, hBasePres]
      have hValEq : stMid1.gpr ldReg = load64 stMid2.mem (addrUoff stMid2 base off) := by
        rw [hLdPres, hAddrEq, hLd2]
      rw [execProg_append, execProg_append, execProg_append]
      have hStepLoad : execProg env st [.loadOff ldReg base off] = some stLoad := rfl
      rw [hStepLoad]
      simp only [Option.bind_some, hMid1, hMid2, execProg, stepInst, OptObsEquiv, State.setFpr, hValEq]
      refine ⟨hMidEquiv.mem_eq, hMidEquiv.trace_eq, ?_, hMidEquiv.gpr_eq⟩
      funext r
      by_cases hd : r = fpDst
      · simp [hd]
      · simp [hd, hMidEquiv.fpr_eq]

/-- Theorem 25: The B11 syntactic guard `noMemHazardBetween` is a sound conservative
    over-approximation of semantic memory-disjointness (`DisjointMid`). -/
theorem noMemHazardBetween_implies_disjointMid (env : Env) (ldAddr : Nat)
    (st : State) (mid : List Inst)
    (hNoHaz : noMemHazardBetween mid = true) :
    DisjointMid env ldAddr st mid := by
  induction mid generalizing st with
  | nil => exact DisjointMid.nil st
  | cons i rest ih =>
      simp only [noMemHazardBetween, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hNoHaz
      obtain ⟨st1, hStep, _, _⟩ := noHazard_step_preserves_mem_trace env st i hNoHaz.1
      exact DisjointMid.cons_noHazard st st1 i rest hNoHaz.1 hStep (ih st1 hNoHaz.2)

/-!
## Part 6 — Negative-Control Counterexample & Impossibility Theorems (B11 Unsoundness Witnesses)
-/

/-- Identity environment (no external side effects). -/
def noopEnv : Env where
  callMem _ _ m := m
  callRet _ _ _ := 0#64
  barrierMem _ m := m

/-- Concrete test state with base pointer `p = 64`, `idx = 2`, `newVal = 0x99AABBCCDDEEFF00`,
    and initial memory storing `oldVal = 0x1122334455667788` at address `80` (`64 + 16`). -/
def oldVal64 : Word64 := 0x1122334455667788#64
def newVal64 : Word64 := 0x99AABBCCDDEEFF00#64

def witnessState : State where
  gpr := fun r =>
    if r = 0 then 64#64        -- base pointer `p`
    else if r = 1 then newVal64 -- stored value `v`
    else if r = 2 then 2#64    -- index `idx = 2` (`idx * 8 = 16`, so `p + idx*8 = 80`)
    else if r = 3 then 8#64    -- clobber delta
    else 0#64
  fpr := fun _ => 0#64
  mem := store64 (fun _ => 0#8) 80 oldVal64
  trace := []

/-- Theorem 26 (Negative Control A — Aliasing Store):
    Deferring `loadOff(p, 16)` across an aliasing `storeOff(p, newVal, 16)` to fuse with
    `bitcastI2F` is UNSOUND: the original reads `oldVal64` while the fused program reads `newVal64`. -/
theorem neg_defer_loadOff_across_aliasing_store_unsound :
    ∃ (env : Env) (st : State) (ldReg base val fpDst : Reg) (off : Nat),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .storeOff base val off, .bitcastI2F fpDst ldReg])
          (execProg env st [.storeOff base val off, .fusedF64LoadOff fpDst base off]) := by
  refine ⟨noopEnv, witnessState, 10, 0, 1, 20, 16, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hfp := congrFun hEq.fpr_eq 20
  have hDiff :
      (witnessState.setFpr 20 (load64 witnessState.mem (addrUoff witnessState 0 16))).fpr 20 ≠
      load64 (store64 witnessState.mem (addrUoff witnessState 0 16) (witnessState.gpr 1))
             (addrUoff witnessState 0 16) := by
    decide
  simp [State.setGpr, State.setFpr, addrUoff] at hfp
  exact hDiff (by simpa [State.setFpr, addrUoff] using hfp)

/-- Theorem 27 (Negative Control — Partial-Overlap Aliasing Store):
    Deferring `loadOff(p, 16)` across a partially overlapping `storeOff(p, newVal, 20)`
    (different address, 4-byte overlap) is UNSOUND. -/
theorem neg_defer_loadOff_across_partial_overlap_store_unsound :
    ∃ (env : Env) (st : State) (ldReg base val fpDst : Reg) (off1 off2 : Nat),
      off1 ≠ off2 ∧
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off1, .storeOff base val off2, .bitcastI2F fpDst ldReg])
          (execProg env st [.storeOff base val off2, .fusedF64LoadOff fpDst base off1]) := by
  refine ⟨noopEnv, witnessState, 10, 0, 1, 20, 16, 20, by omega, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hfp := congrFun hEq.fpr_eq 20
  have hDiff :
      load64 witnessState.mem (addrUoff witnessState 0 16) ≠
      load64 (store64 witnessState.mem (addrUoff witnessState 0 20) (witnessState.gpr 1))
             (addrUoff witnessState 0 16) := by
    decide
  simp [State.setGpr, State.setFpr, addrUoff] at hfp
  exact hDiff (by simpa [addrUoff] using hfp)

/-- Theorem 28 (Negative Control C — Indexed Load Across Computed-Address Aliasing Store):
    Deferring `loadIdx(p, idx)` across `addr = p + (idx << 3); storeOff(addr, newVal, 0)`
    is UNSOUND (matches `fn_c` in `p1_rea_arm64_direct_regs_fuse_ext_tests.zed`). -/
theorem neg_defer_loadIdx_across_aliasing_storeOff_unsound :
    ∃ (env : Env) (st : State) (ldReg base idx tmp addr val fpDst : Reg),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadIdx ldReg base idx, .aluShl3 tmp idx, .aluAdd addr base tmp,
                            .storeOff addr val 0, .bitcastI2F fpDst ldReg])
          (execProg env st [.aluShl3 tmp idx, .aluAdd addr base tmp,
                            .storeOff addr val 0, .fusedF64LoadIdx fpDst base idx]) := by
  refine ⟨noopEnv, witnessState, 10, 0, 2, 11, 12, 1, 20, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hfp := congrFun hEq.fpr_eq 20
  have hDiff : oldVal64 ≠ newVal64 := by decide
  have h1 : (execProg noopEnv witnessState
      [.loadIdx 10 0 2, .aluShl3 11 2, .aluAdd 12 0 11, .storeOff 12 1 0, .bitcastI2F 20 10]).map
      (fun s => s.fpr 20) = some oldVal64 := by decide
  have h2 : (execProg noopEnv witnessState
      [.aluShl3 11 2, .aluAdd 12 0 11, .storeOff 12 1 0, .fusedF64LoadIdx 20 0 2]).map
      (fun s => s.fpr 20) = some newVal64 := by decide
  simp only [execProg, stepInst, Option.map_some] at h1 h2
  injection h1 with h1'
  injection h2 with h2'
  rw [h1', h2'] at hfp
  exact hDiff hfp

/-- Environment where external call `fnId = 7` overwrites memory at `arg + 16` with `newVal64`. -/
def mutatingCallEnv : Env where
  callMem fnId arg m := if fnId = 7 then store64 m (arg.toNat + 16) newVal64 else m
  callRet _ _ _ := 0#64
  barrierMem _ m := m

/-- Theorem 29 (Negative Control B — Intervening External Call):
    Deferring `loadOff(p, 16)` across an external `callExt` is UNSOUND: the callee may mutate
    `p + 16`, causing the fused load to observe post-call memory instead of pre-call memory. -/
theorem neg_defer_loadOff_across_ext_call_unsound :
    ∃ (env : Env) (st : State) (ldReg base callDst fpDst : Reg) (off fnId : Nat),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .callExt callDst fnId base, .bitcastI2F fpDst ldReg])
          (execProg env st [.callExt callDst fnId base, .fusedF64LoadOff fpDst base off]) := by
  refine ⟨mutatingCallEnv, witnessState, 10, 0, 11, 20, 16, 7, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hfp := congrFun hEq.fpr_eq 20
  have h1 : (execProg mutatingCallEnv witnessState
      [.loadOff 10 0 16, .callExt 11 7 0, .bitcastI2F 20 10]).map
      (fun s => s.fpr 20) = some oldVal64 := by decide
  have h2 : (execProg mutatingCallEnv witnessState
      [.callExt 11 7 0, .fusedF64LoadOff 20 0 16]).map
      (fun s => s.fpr 20) = some newVal64 := by decide
  have hDiff : oldVal64 ≠ newVal64 := by decide
  simp only [execProg, stepInst, Option.map_some] at h1 h2
  injection h1 with h1'
  injection h2 with h2'
  rw [h1', h2'] at hfp
  exact hDiff hfp

/-- Environment where memory barrier `kind = 1` makes a concurrent store to address `80` visible. -/
def concurrentBarrierEnv : Env where
  callMem _ _ m := m
  callRet _ _ _ := 0#64
  barrierMem kind m := if kind = 1 then store64 m 80 newVal64 else m

/-- Theorem 30 (Negative Control — Intervening Memory Barrier):
    Deferring `loadOff(p, 16)` across `memBarrier` is UNSOUND: under concurrent release/acquire
    visibility, the post-barrier fused load observes `newVal64` instead of pre-barrier `oldVal64`. -/
theorem neg_defer_loadOff_across_memBarrier_unsound :
    ∃ (env : Env) (st : State) (ldReg base fpDst : Reg) (off kind : Nat),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .memBarrier kind, .bitcastI2F fpDst ldReg])
          (execProg env st [.memBarrier kind, .fusedF64LoadOff fpDst base off]) := by
  refine ⟨concurrentBarrierEnv, witnessState, 10, 0, 20, 16, 1, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hfp := congrFun hEq.fpr_eq 20
  have h1 : (execProg concurrentBarrierEnv witnessState
      [.loadOff 10 0 16, .memBarrier 1, .bitcastI2F 20 10]).map
      (fun s => s.fpr 20) = some oldVal64 := by decide
  have h2 : (execProg concurrentBarrierEnv witnessState
      [.memBarrier 1, .fusedF64LoadOff 20 0 16]).map
      (fun s => s.fpr 20) = some newVal64 := by decide
  have hDiff : oldVal64 ≠ newVal64 := by decide
  simp only [execProg, stepInst, Option.map_some] at h1 h2
  injection h1 with h1'
  injection h2 with h2'
  rw [h1', h2'] at hfp
  exact hDiff hfp

/-- State with `p = 80` for testing `wipe(p)` at offset `0`. -/
def wipeWitnessState : State where
  gpr := fun r => if r = 0 then 80#64 else 0#64
  fpr := fun _ => 0#64
  mem := store64 (fun _ => 0#8) 80 oldVal64
  trace := []

/-- Theorem 31 (Negative Control — Intervening Cryptographic Wipe):
    Deferring `loadOff(p, 0)` across `wipe(p)` is UNSOUND: original reads `oldVal64`, fused reads `0`. -/
theorem neg_defer_loadOff_across_wipe_unsound :
    ∃ (env : Env) (st : State) (ldReg base fpDst : Reg),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base 0, .wipe base, .bitcastI2F fpDst ldReg])
          (execProg env st [.wipe base, .fusedF64LoadOff fpDst base 0]) := by
  refine ⟨noopEnv, wipeWitnessState, 10, 0, 20, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hfp := congrFun hEq.fpr_eq 20
  have h1 : (execProg noopEnv wipeWitnessState
      [.loadOff 10 0 0, .wipe 0, .bitcastI2F 20 10]).map
      (fun s => s.fpr 20) = some oldVal64 := by decide
  have h2 : (execProg noopEnv wipeWitnessState
      [.wipe 0, .fusedF64LoadOff 20 0 0]).map
      (fun s => s.fpr 20) = some 0#64 := by decide
  have hDiff : oldVal64 ≠ 0#64 := by decide
  simp only [execProg, stepInst, Option.map_some] at h1 h2
  injection h1 with h1'
  injection h2 with h2'
  rw [h1', h2'] at hfp
  exact hDiff hfp

/-- Theorem 32 (Negative Control — Multi-Use Load / `uses(u0) > 1`):
    Fusing and skipping `loadOff` when `ldReg` has a second consumer (`aluAdd out ldReg other`)
    is UNSOUND: the second consumer reads the stale pre-load value `0` instead of `oldVal64`. -/
theorem neg_fuse_multi_use_load_breaks_second_consumer :
    ∃ (env : Env) (st : State) (ldReg base fpDst outReg otherReg : Reg) (off : Nat),
      outReg ≠ ldReg ∧
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .bitcastI2F fpDst ldReg,
                            .aluAdd outReg ldReg otherReg])
          (execProg env st [.fusedF64LoadOff fpDst base off,
                            .aluAdd outReg ldReg otherReg]) := by
  refine ⟨noopEnv, witnessState, 10, 0, 20, 30, 4, 16, by decide, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hg := hEq.gpr_eq 30 (by decide)
  have h1 : (execProg noopEnv witnessState
      [.loadOff 10 0 16, .bitcastI2F 20 10, .aluAdd 30 10 4]).map
      (fun s => s.gpr 30) = some oldVal64 := by decide
  have h2 : (execProg noopEnv witnessState
      [.fusedF64LoadOff 20 0 16, .aluAdd 30 10 4]).map
      (fun s => s.gpr 30) = some 0#64 := by decide
  have hDiff : oldVal64 ≠ 0#64 := by decide
  simp only [execProg, stepInst, Option.map_some] at h1 h2
  injection h1 with h1'
  injection h2 with h2'
  rw [h1', h2'] at hg
  exact hDiff hg

/-- Theorem 33 (Negative Control — Clobbered Base Pointer / `p1_val_avail` Violation):
    Deferring `loadOff(base, 16)` across a pure instruction that overwrites `base`
    (`aluAdd base base delta`) is UNSOUND even though `noMemHazardBetween` holds! -/
theorem neg_defer_loadOff_across_clobbered_base_unsound :
    ∃ (env : Env) (st : State) (ldReg base delta fpDst : Reg) (off : Nat),
      noMemHazardBetween [.aluAdd base base delta] = true ∧
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .aluAdd base base delta, .bitcastI2F fpDst ldReg])
          (execProg env st [.aluAdd base base delta, .fusedF64LoadOff fpDst base off]) := by
  refine ⟨noopEnv, witnessState, 10, 0, 3, 20, 16, rfl, ?_⟩
  intro hEq
  simp only [execProg, stepInst, OptObsEquiv] at hEq
  have hfp := congrFun hEq.fpr_eq 20
  have h1 : (execProg noopEnv witnessState
      [.loadOff 10 0 16, .aluAdd 0 0 3, .bitcastI2F 20 10]).map
      (fun s => s.fpr 20) = some oldVal64 := by decide
  have h2 : (execProg noopEnv witnessState
      [.aluAdd 0 0 3, .fusedF64LoadOff 20 0 16]).map
      (fun s => s.fpr 20) = some 0#64 := by decide
  have hDiff : oldVal64 ≠ 0#64 := by decide
  simp only [execProg, stepInst, Option.map_some] at h1 h2
  injection h1 with h1'
  injection h2 with h2'
  rw [h1', h2'] at hfp
  exact hDiff hfp

/-!
## Part 7 — Computable B11 Fusion Matcher & Master Combined Soundness Theorem
-/

/-- Computable B11 fusion eligibility check mirroring `match_p1_f64_mem` in
    `arm64_direct_regs_ext.zed`: checks same block, single use, `noMemHazardBetween`,
    offset alignment/range, and register availability across `mid`. -/
def canFuseLoadOffBitcast
    (sameBlk : Bool) (useCount : Nat) (mid : List Inst)
    (ldReg base : Reg) (off : Nat) : Bool :=
  sameBlk &&
  decide (useCount = 1) &&
  validF64Uoff off &&
  noMemHazardBetween mid &&
  decide (ldReg ≠ base) &&
  mid.all (fun i =>
    decide (ldReg ∉ instReadsGpr i) &&
    decide (instWritesGpr i ≠ some base) &&
    decide (instWritesGpr i ≠ some ldReg))

/-- Theorem 34: Whenever `canFuseLoadOffBitcast` returns `true`, the deferred fusion
    transformation is guaranteed to preserve exact observable semantics (`OptObsEquiv ldReg`). -/
theorem canFuseLoadOffBitcast_sound (env : Env) (st : State)
    (sameBlk : Bool) (useCount : Nat) (mid : List Inst)
    (ldReg base fpDst : Reg) (off : Nat)
    (hOk : canFuseLoadOffBitcast sameBlk useCount mid ldReg base off = true) :
    OptObsEquiv ldReg
      (execProg env st ([.loadOff ldReg base off] ++ mid ++ [.bitcastI2F fpDst ldReg]))
      (execProg env st (mid ++ [.fusedF64LoadOff fpDst base off])) := by
  unfold canFuseLoadOffBitcast at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hOk
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hNoHaz⟩, _⟩, hRegs⟩ := hOk
  apply defer_loadOff_across_noHazard_sound env st mid ldReg base fpDst off hNoHaz
  · intro i hi; exact (hRegs i hi).1.1
  · intro i hi; exact (hRegs i hi).1.2
  · intro i hi; exact (hRegs i hi).2

/-- Theorem 35: `canFuseLoadOffBitcast` unconditionally rejects any intervening `storeOff`,
    `callExt`, `memBarrier`, `rcOp`, `wipe`, or `checkedDiv`. -/
theorem canFuseLoadOffBitcast_rejects_hazards
    (sameBlk : Bool) (useCount : Nat) (pre suf : List Inst)
    (haz : Inst) (ldReg base : Reg) (off : Nat)
    (hHaz : isMemHazard haz = true) :
    canFuseLoadOffBitcast sameBlk useCount (pre ++ [haz] ++ suf) ldReg base off = false := by
  unfold canFuseLoadOffBitcast noMemHazardBetween
  simp [List.all_append, hHaz]

/-- Theorem 36 (Master Combined Theorem): Full Codex B11 ARM64 Load-to-Bitcast Fusion
    Memory-Dependence Soundness — uniting strict adjacency, B11 guard soundness with
    arbitrary continuations, semantic memory-disjointness across disjoint store chains,
    and explicit counterexamples for aliasing stores, external calls, and memory barriers. -/
theorem codex_b11_arm64_load_store_alias_fuse_master_sound :
    -- (1) Strict adjacency soundness (`loadOff` and `loadIdx`)
    (∀ (env : Env) (st : State) (ldReg base fpDst : Reg) (off : Nat),
      OptObsEquiv ldReg
        (execProg env st [.loadOff ldReg base off, .bitcastI2F fpDst ldReg])
        (execProg env st [.fusedF64LoadOff fpDst base off])) ∧
    (∀ (env : Env) (st : State) (ldReg base idx fpDst : Reg),
      OptObsEquiv ldReg
        (execProg env st [.loadIdx ldReg base idx, .bitcastI2F fpDst ldReg])
        (execProg env st [.fusedF64LoadIdx fpDst base idx])) ∧
    -- (2) B11 computable matcher soundness
    (∀ (env : Env) (st : State) (sameBlk : Bool) (useCount : Nat) (mid : List Inst)
       (ldReg base fpDst : Reg) (off : Nat),
      canFuseLoadOffBitcast sameBlk useCount mid ldReg base off = true →
      OptObsEquiv ldReg
        (execProg env st ([.loadOff ldReg base off] ++ mid ++ [.bitcastI2F fpDst ldReg]))
        (execProg env st (mid ++ [.fusedF64LoadOff fpDst base off]))) ∧
    -- (3) Semantic memory-disjointness soundness across disjoint store chains
    (∀ (env : Env) (st : State) (mid : List Inst) (ldReg base fpDst : Reg) (off : Nat),
      DisjointMid env (addrUoff st base off) st mid →
      noReadGpr mid ldReg →
      noWriteGpr mid base →
      noWriteGpr mid ldReg →
      OptObsEquiv ldReg
        (execProg env st ([.loadOff ldReg base off] ++ mid ++ [.bitcastI2F fpDst ldReg]))
        (execProg env st (mid ++ [.fusedF64LoadOff fpDst base off]))) ∧
    -- (4) Negative controls: aliasing store, external call, and memory barrier are unsound
    (∃ (env : Env) (st : State) (ldReg base val fpDst : Reg) (off : Nat),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .storeOff base val off, .bitcastI2F fpDst ldReg])
          (execProg env st [.storeOff base val off, .fusedF64LoadOff fpDst base off])) ∧
    (∃ (env : Env) (st : State) (ldReg base callDst fpDst : Reg) (off fnId : Nat),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .callExt callDst fnId base, .bitcastI2F fpDst ldReg])
          (execProg env st [.callExt callDst fnId base, .fusedF64LoadOff fpDst base off])) ∧
    (∃ (env : Env) (st : State) (ldReg base fpDst : Reg) (off kind : Nat),
      ¬ OptObsEquiv ldReg
          (execProg env st [.loadOff ldReg base off, .memBarrier kind, .bitcastI2F fpDst ldReg])
          (execProg env st [.memBarrier kind, .fusedF64LoadOff fpDst base off])) :=
  ⟨ adjacent_loadOff_bitcast_fuse_sound
  , adjacent_loadIdx_bitcast_fuse_sound
  , canFuseLoadOffBitcast_sound
  , defer_loadOff_across_disjoint_chain_sound
  , neg_defer_loadOff_across_aliasing_store_unsound
  , neg_defer_loadOff_across_ext_call_unsound
  , neg_defer_loadOff_across_memBarrier_unsound ⟩

end ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound

/-! ## Part 8 — Kernel Foundation Verification -/
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.load64_store64_same
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.load64_store64_disjoint
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.disjoint64_symm
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.disjoint64_of_aligned_ne
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.store64_comm_disjoint
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.store64_overwrite_same
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_partial_overlap_alias_counterexample
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.execProg_append
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.noHazard_step_preserves_mem_trace
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.noMemHazardBetween_preserves_mem_trace
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.execProg_preserves_unwritten_gpr
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.obsEquiv_refl
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.adjacent_loadOff_bitcast_fuse_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.adjacent_loadIdx_bitcast_fuse_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.adjacent_loadOff_fuse_before_aliasing_store_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.adjacent_scaled_addr_lsl3_fuse_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.noMemHazardBetween_nil
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.defer_loadOff_across_noHazard_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.defer_loadIdx_across_noHazard_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.defer_loadOff_with_continuation_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.disjointMid_preserves_load64
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.defer_loadOff_across_disjoint_store_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.defer_loadOff_across_aligned_distinct_store_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.defer_loadOff_across_disjoint_chain_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.noMemHazardBetween_implies_disjointMid
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_defer_loadOff_across_aliasing_store_unsound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_defer_loadOff_across_partial_overlap_store_unsound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_defer_loadIdx_across_aliasing_storeOff_unsound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_defer_loadOff_across_ext_call_unsound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_defer_loadOff_across_memBarrier_unsound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_defer_loadOff_across_wipe_unsound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_fuse_multi_use_load_breaks_second_consumer
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.neg_defer_loadOff_across_clobbered_base_unsound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.canFuseLoadOffBitcast_sound
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.canFuseLoadOffBitcast_rejects_hazards
#print axioms ZedVerify.CodexB11Arm64LoadStoreAliasFuseSound.codex_b11_arm64_load_store_alias_fuse_master_sound
