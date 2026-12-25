/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  CODEX_AUDIT B7 & B8 — RISC-V RV64 LP64D Unified Argument Placement &
  O(1) Precomputed Block-Offset Table Equivalence to Linear Scan

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexB7B8Rv64Lp64dAbiOffsetSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/riscv64_lp64d_abi.zed`
      (`plan_lp64d_args`, `plan_lp64d_call`, `plan_lp64d_params`,
       `lp64d_param_hints`, `lp64d_tail_call_ok`)
    - `zed/selfhost/stage1_driver/riscv64_bridge_helpers.zed`
      (`marshal_rv_call_args`, `emit_rv_prologue`)
    - `zed/selfhost/stage1_driver/riscv64_bridge.zed`
      (`RvSt`, `blk_off`, `finish_br_if`, `lower_rv_br_if`)
    - `zed/selfhost/stage1_driver/riscv64_ops_lower.zed`
      (`emit_rv_fused_cmp_br`)
    - `zed/selfhost/stage1_driver/riscv64_elf64_emit.zed`
      (`compile_ir_func_riscv64`, `emit_rv_cold_stubs`, `finalize_rv64_unit`)

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB7B8Rv64Lp64dAbiOffsetSound.lean
-/

namespace ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound

/-! ============================================================================
    Part 1: RV64 LP64D Unified Argument Placement (`CODEX_AUDIT` B7)
    ============================================================================ -/

/-- 64-bit architectural word (GPR value, IEEE-754 `f64` bit pattern, or 8-byte stack slot). -/
abbrev Word64 := BitVec 64

/-- Canonical LP64D argument register window (`a0..a7` = `x10..x17`, `fa0..fa7` = `f10..f17`). -/
def LP64D_ARG_BASE : Nat := 10
def LP64D_ARG_REGS : Nat := 8
def LP64D_SLOT_BYTES : Nat := 8

/-- Byte offset from `sp` for outgoing/incoming stack slot `slot`. -/
def stackByteOffset (slot : Nat) : Nat := slot * LP64D_SLOT_BYTES

/-- Every LP64D stack argument slot offset is 8-byte aligned. -/
theorem stackByteOffset_aligned8 (slot : Nat) : stackByteOffset slot % 8 = 0 := by
  simp [stackByteOffset, LP64D_SLOT_BYTES]

/-- Argument ABI class in ZedC RV64 IR (`int64`/pointer vs IEEE-754 `f64`). -/
inductive ArgKind where
  | int64
  | f64
  deriving DecidableEq, Repr

/-- Unified LP64D argument placement class mirroring `LP64D_LOC` in `riscv64_lp64d_abi.zed`. -/
inductive Lp64dLoc where
  | gpr      (reg : Nat)   -- integer argument in `a0..a7` (`10..17`)
  | fpr      (reg : Nat)   -- `f64` argument in `fa0..fa7` (`10..17`)
  | f64InGpr (reg : Nat)   -- overflow `f64` bit-cast into remaining `a0..a7` (`10..17`)
  | stk      (slot : Nat)  -- stack argument at `[sp + 8 * slot]`
  deriving DecidableEq, Repr

/-- Underlying physical storage location (collapsing `.gpr r` and `.f64InGpr r` to the same GPR). -/
inductive PhysLoc where
  | physGpr (reg : Nat)
  | physFpr (reg : Nat)
  | physStk (slot : Nat)
  deriving DecidableEq, Repr

/-- Maps a logical LP64D placement to its underlying architectural storage location. -/
def toPhysLoc : Lp64dLoc → PhysLoc
  | .gpr r      => .physGpr r
  | .fpr r      => .physFpr r
  | .f64InGpr r => .physGpr r
  | .stk s      => .physStk s

/-- True iff `r` is an LP64D argument register (`10..17`, i.e., `a0..a7` or `fa0..fa7`). -/
def isArgRegIdx (r : Nat) : Prop :=
  LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + LP64D_ARG_REGS

/-- True iff `r` is an LP64D callee-saved GPR (`s0..s1` = `8..9`, `s2..s11` = `18..27`). -/
def isCalleeSavedGpr (r : Nat) : Prop :=
  (8 ≤ r ∧ r ≤ 9) ∨ (18 ≤ r ∧ r ≤ 27)

/-- True iff `r` is an LP64D callee-saved FPR (`fs0..fs1` = `8..9`, `fs2..fs11` = `18..27`). -/
def isCalleeSavedFpr (r : Nat) : Prop :=
  (8 ≤ r ∧ r ≤ 9) ∨ (18 ≤ r ∧ r ≤ 27)

/-- Running LP64D allocator counters (`gn` GPRs used, `fn` FPRs used, `sn` stack slots used). -/
structure AbiState where
  gn : Nat
  fn : Nat
  sn : Nat
  deriving DecidableEq, Repr

/-- Initial allocator state before placing any arguments. -/
def AbiState.init : AbiState := ⟨0, 0, 0⟩

/-- Single-argument LP64D transition:
    - `f64`: `fa0..fa7` (`fn < 8`) -> overflow to remaining `a0..a7` (`gn < 8`) -> stack (`sn`).
    - `int64`: `a0..a7` (`gn < 8`) -> stack (`sn`) (never overflows to `fa0..fa7`). -/
def stepAbi (st : AbiState) (k : ArgKind) : Lp64dLoc × AbiState :=
  match k with
  | .f64 =>
      if st.fn < LP64D_ARG_REGS then
        (.fpr (LP64D_ARG_BASE + st.fn), { st with fn := st.fn + 1 })
      else if st.gn < LP64D_ARG_REGS then
        (.f64InGpr (LP64D_ARG_BASE + st.gn), { st with gn := st.gn + 1 })
      else
        (.stk st.sn, { st with sn := st.sn + 1 })
  | .int64 =>
      if st.gn < LP64D_ARG_REGS then
        (.gpr (LP64D_ARG_BASE + st.gn), { st with gn := st.gn + 1 })
      else
        (.stk st.sn, { st with sn := st.sn + 1 })

/-- Structural fold implementing `plan_lp64d_args` from an arbitrary starting state `st`. -/
def planLp64dFrom (st : AbiState) : List ArgKind → List Lp64dLoc × AbiState
  | []      => ([], st)
  | k :: ks =>
      let (loc, st1) := stepAbi st k
      let (locs, st2) := planLp64dFrom st1 ks
      (loc :: locs, st2)

/-- Unified LP64D argument planner (mirrors `plan_lp64d_args` in `riscv64_lp64d_abi.zed`). -/
def planLp64d (sig : List ArgKind) : List Lp64dLoc × AbiState :=
  planLp64dFrom AbiState.init sig

/-- Planned argument locations list for signature `sig`. -/
def planLp64dLocs (sig : List ArgKind) : List Lp64dLoc :=
  (planLp64d sig).1

/-- Final allocator counter state for signature `sig`. -/
def planLp64dState (sig : List ArgKind) : AbiState :=
  (planLp64d sig).2

/-- Sibling tail-call register-fit predicate (`lp64d_tail_call_ok`). -/
def lp64dTailCallOk (sig : List ArgKind) : Bool :=
  (planLp64dState sig).sn == 0

/-- Register hint (`0..7` for direct `a0..a7`/`fa0..fa7`, `none` for overflow/stack). -/
def lp64dParamHint : Lp64dLoc → Option Nat
  | .gpr r      => some (r - LP64D_ARG_BASE)
  | .fpr r      => some (r - LP64D_ARG_BASE)
  | .f64InGpr _ => none
  | .stk _      => none

/-- Number of `int64` arguments in a signature. -/
def countInt : List ArgKind → Nat
  | []           => 0
  | .int64 :: ks => 1 + countInt ks
  | .f64   :: ks => countInt ks

/-- Number of `f64` arguments in a signature. -/
def countF64 : List ArgKind → Nat
  | []           => 0
  | .int64 :: ks => countF64 ks
  | .f64   :: ks => 1 + countF64 ks

theorem countInt_append (xs ys : List ArgKind) :
    countInt (xs ++ ys) = countInt xs + countInt ys := by
  induction xs with
  | nil => simp [countInt]
  | cons k ks ih =>
      cases k <;> simp [countInt, ih, Nat.add_assoc]

theorem countF64_append (xs ys : List ArgKind) :
    countF64 (xs ++ ys) = countF64 xs + countF64 ys := by
  induction xs with
  | nil => simp [countF64]
  | cons k ks ih =>
      cases k <;> simp [countF64, ih, Nat.add_assoc]

theorem countInt_add_countF64 (sig : List ArgKind) :
    countInt sig + countF64 sig = sig.length := by
  induction sig with
  | nil => simp [countInt, countF64]
  | cons k ks ih =>
      cases k <;> simp [countInt, countF64] <;> omega

/-- Composition law for `planLp64dFrom` over list concatenation. -/
theorem planLp64dFrom_append (st : AbiState) (xs ys : List ArgKind) :
    planLp64dFrom st (xs ++ ys) =
      let r1 := planLp64dFrom st xs
      let r2 := planLp64dFrom r1.2 ys
      (r1.1 ++ r2.1, r2.2) := by
  induction xs generalizing st with
  | nil =>
      simp [planLp64dFrom]
  | cons k ks ih =>
      simp only [List.cons_append, planLp64dFrom]
      rw [ih (stepAbi st k).2]

/-- Theorem 1: `planLp64d` produces exactly one location per argument. -/
theorem planLp64dFrom_len (st : AbiState) (sig : List ArgKind) :
    (planLp64dFrom st sig).1.length = sig.length := by
  induction sig generalizing st with
  | nil => simp [planLp64dFrom]
  | cons k ks ih =>
      simp [planLp64dFrom, ih]

theorem planLp64d_len (sig : List ArgKind) :
    (planLp64dLocs sig).length = sig.length :=
  planLp64dFrom_len AbiState.init sig

/-- Monotonicity of counters in a single `stepAbi` transition. -/
theorem stepAbi_mono (st : AbiState) (k : ArgKind) :
    st.gn ≤ (stepAbi st k).2.gn ∧
    st.fn ≤ (stepAbi st k).2.fn ∧
    st.sn ≤ (stepAbi st k).2.sn := by
  cases k <;> simp only [stepAbi]
  · split <;> dsimp only <;> omega
  · split
    · dsimp only; omega
    · split <;> dsimp only <;> omega

/-- Monotonicity of counters across `planLp64dFrom`. -/
theorem planLp64dFrom_mono (st : AbiState) (sig : List ArgKind) :
    st.gn ≤ (planLp64dFrom st sig).2.gn ∧
    st.fn ≤ (planLp64dFrom st sig).2.fn ∧
    st.sn ≤ (planLp64dFrom st sig).2.sn := by
  induction sig generalizing st with
  | nil => simp [planLp64dFrom]
  | cons k ks ih =>
      have h1 := stepAbi_mono st k
      have h2 := ih (stepAbi st k).2
      simp only [planLp64dFrom]
      omega

/-- Theorem 2: Allocator register counters never exceed 8 (`a0..a7`, `fa0..fa7`). -/
theorem planLp64dFrom_bounds (st : AbiState) (sig : List ArgKind)
    (hgn : st.gn ≤ LP64D_ARG_REGS) (hfn : st.fn ≤ LP64D_ARG_REGS) :
    (planLp64dFrom st sig).2.gn ≤ LP64D_ARG_REGS ∧
    (planLp64dFrom st sig).2.fn ≤ LP64D_ARG_REGS := by
  induction sig generalizing st with
  | nil => exact ⟨hgn, hfn⟩
  | cons k ks ih =>
      simp only [planLp64dFrom]
      apply ih
      · cases k <;> simp only [stepAbi]
        · split <;> dsimp only <;> omega
        · split
          · dsimp only; omega
          · split <;> dsimp only <;> omega
      · cases k <;> simp only [stepAbi]
        · split <;> dsimp only <;> omega
        · split
          · dsimp only; omega
          · split <;> dsimp only <;> omega

theorem planLp64d_state_bounds (sig : List ArgKind) :
    (planLp64dState sig).gn ≤ LP64D_ARG_REGS ∧
    (planLp64dState sig).fn ≤ LP64D_ARG_REGS :=
  planLp64dFrom_bounds AbiState.init sig (by decide) (by decide)

/-- Theorem 3: Conservation of arguments (`gn + fn + sn = sig.length`). -/
theorem planLp64dFrom_conservation (st : AbiState) (sig : List ArgKind) :
    (planLp64dFrom st sig).2.gn + (planLp64dFrom st sig).2.fn + (planLp64dFrom st sig).2.sn =
      st.gn + st.fn + st.sn + sig.length := by
  induction sig generalizing st with
  | nil => simp [planLp64dFrom]
  | cons k ks ih =>
      simp only [planLp64dFrom, List.length_cons]
      rw [ih (stepAbi st k).2]
      cases k <;> simp only [stepAbi]
      · split <;> dsimp only <;> omega
      · split
        · dsimp only; omega
        · split <;> dsimp only <;> omega

theorem planLp64d_conservation (sig : List ArgKind) :
    (planLp64dState sig).gn + (planLp64dState sig).fn + (planLp64dState sig).sn = sig.length := by
  have h := planLp64dFrom_conservation AbiState.init sig
  simpa [planLp64dState, planLp64d, AbiState.init] using h

/-- General invariant form of the closed-form LP64D counter law. -/
theorem planLp64dFrom_exact_counts (st : AbiState) (g0 f0 : Nat) (sig : List ArgKind)
    (hfn : st.fn = min f0 8)
    (hgn : st.gn = min (g0 + (f0 - 8)) 8)
    (hsn : st.sn = (g0 + (f0 - 8)) - 8) :
    let st' := (planLp64dFrom st sig).2
    let g := g0 + countInt sig
    let f := f0 + countF64 sig
    st'.fn = min f 8 ∧
    st'.gn = min (g + (f - 8)) 8 ∧
    st'.sn = (g + (f - 8)) - 8 := by
  induction sig generalizing st g0 f0 with
  | nil =>
      simp [planLp64dFrom, countInt, countF64, hfn, hgn, hsn]
  | cons k ks ih =>
      simp only [planLp64dFrom]
      cases k with
      | int64 =>
          have hstep :
              (stepAbi st .int64).2.fn = min f0 8 ∧
              (stepAbi st .int64).2.gn = min ((g0 + 1) + (f0 - 8)) 8 ∧
              (stepAbi st .int64).2.sn = ((g0 + 1) + (f0 - 8)) - 8 := by
            simp only [stepAbi, LP64D_ARG_REGS]
            by_cases hlt : st.gn < 8 <;> simp [hlt] <;> omega
          have hrec := ih (stepAbi st .int64).2 (g0 + 1) f0 hstep.1 hstep.2.1 hstep.2.2
          have hg_eq : g0 + (1 + countInt ks) = (g0 + 1) + countInt ks := by omega
          simpa [countInt, countF64, hg_eq] using hrec
      | f64 =>
          have hstep :
              (stepAbi st .f64).2.fn = min (f0 + 1) 8 ∧
              (stepAbi st .f64).2.gn = min (g0 + ((f0 + 1) - 8)) 8 ∧
              (stepAbi st .f64).2.sn = (g0 + ((f0 + 1) - 8)) - 8 := by
            simp only [stepAbi, LP64D_ARG_REGS]
            by_cases hfn8 : st.fn < 8
            · simp [hfn8]; omega
            · by_cases hgn8 : st.gn < 8 <;> simp [hfn8, hgn8] <;> omega
          have hrec := ih (stepAbi st .f64).2 g0 (f0 + 1) hstep.1 hstep.2.1 hstep.2.2
          have hf_eq : f0 + (1 + countF64 ks) = (f0 + 1) + countF64 ks := by omega
          simpa [countInt, countF64, hf_eq] using hrec

/-- Theorem 4: Closed-form LP64D counter specification for ANY interleaved signature `sig`.
    Every `f64` beyond the first 8 competes uniformly with `int64` for `a0..a7` and then stack. -/
theorem planLp64d_exact_counts (sig : List ArgKind) :
    let st := planLp64dState sig
    let g := countInt sig
    let f := countF64 sig
    st.fn = min f 8 ∧
    st.gn = min (g + (f - 8)) 8 ∧
    st.sn = (g + (f - 8)) - 8 := by
  have h := planLp64dFrom_exact_counts AbiState.init 0 0 sig rfl rfl rfl
  simpa [planLp64dState, planLp64d] using h

/-- Physical freshness predicate: location `p` lies strictly outside the prefix allocated in `st`. -/
def physFreshFor (st : AbiState) : PhysLoc → Prop
  | .physGpr r => LP64D_ARG_BASE + st.gn ≤ r
  | .physFpr r => LP64D_ARG_BASE + st.fn ≤ r
  | .physStk s => st.sn ≤ s

/-- Physical containment predicate: location `p` lies strictly inside the prefix allocated in `st`. -/
def physUsedIn (st : AbiState) : PhysLoc → Prop
  | .physGpr r => LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + st.gn
  | .physFpr r => LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + st.fn
  | .physStk s => s < st.sn

theorem physUsedIn_ne_physFreshFor {st : AbiState} {p q : PhysLoc}
    (hu : physUsedIn st p) (hf : physFreshFor st q) : p ≠ q := by
  intro heq
  subst heq
  cases p <;> simp only [physUsedIn, physFreshFor] at hu hf <;> omega

theorem stepAbi_phys_used_after (st : AbiState) (k : ArgKind) :
    physUsedIn (stepAbi st k).2 (toPhysLoc (stepAbi st k).1) := by
  cases k <;> simp only [stepAbi]
  · split
    · simp [toPhysLoc, physUsedIn]
    · simp [toPhysLoc, physUsedIn]
  · split
    · simp [toPhysLoc, physUsedIn]
    · split
      · simp [toPhysLoc, physUsedIn]
      · simp [toPhysLoc, physUsedIn]

theorem stepAbi_phys_fresh_before (st : AbiState) (k : ArgKind) :
    physFreshFor st (toPhysLoc (stepAbi st k).1) := by
  cases k <;> simp only [stepAbi]
  · split <;> simp [toPhysLoc, physFreshFor]
  · split
    · simp [toPhysLoc, physFreshFor]
    · split <;> simp [toPhysLoc, physFreshFor]

theorem physFreshFor_of_mono {st1 st2 : AbiState} {p : PhysLoc}
    (hgn : st1.gn ≤ st2.gn) (hfn : st1.fn ≤ st2.fn) (hsn : st1.sn ≤ st2.sn)
    (hf : physFreshFor st2 p) : physFreshFor st1 p := by
  cases p <;> simp only [physFreshFor] at hf ⊢ <;> omega

theorem planLp64dFrom_all_fresh (st : AbiState) (sig : List ArgKind) :
    ∀ loc ∈ (planLp64dFrom st sig).1, physFreshFor st (toPhysLoc loc) := by
  induction sig generalizing st with
  | nil =>
      intro loc hmem
      simp [planLp64dFrom] at hmem
  | cons k ks ih =>
      intro loc hmem
      simp only [planLp64dFrom, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact stepAbi_phys_fresh_before st k
      · have hm := stepAbi_mono st k
        exact physFreshFor_of_mono hm.1 hm.2.1 hm.2.2 (ih (stepAbi st k).2 loc htail)

/-- Theorem 5: Every planned location is within LP64D register/stack bounds (`a0..a7`, `fa0..fa7`, `sn`). -/
def locInBounds (st : AbiState) : Lp64dLoc → Prop
  | .gpr r      => isArgRegIdx r ∧ r < LP64D_ARG_BASE + st.gn
  | .fpr r      => isArgRegIdx r ∧ r < LP64D_ARG_BASE + st.fn
  | .f64InGpr r => isArgRegIdx r ∧ r < LP64D_ARG_BASE + st.gn
  | .stk s      => s < st.sn

theorem locInBounds_mono {st1 st2 : AbiState} {loc : Lp64dLoc}
    (hgn : st1.gn ≤ st2.gn) (hfn : st1.fn ≤ st2.fn) (hsn : st1.sn ≤ st2.sn)
    (hb : locInBounds st1 loc) : locInBounds st2 loc := by
  cases loc <;> simp only [locInBounds, isArgRegIdx] at hb ⊢ <;> omega

theorem planLp64dFrom_loc_in_bounds (st : AbiState) (sig : List ArgKind)
    (hgn : st.gn ≤ LP64D_ARG_REGS) (hfn : st.fn ≤ LP64D_ARG_REGS) :
    ∀ loc ∈ (planLp64dFrom st sig).1, locInBounds (planLp64dFrom st sig).2 loc := by
  induction sig generalizing st with
  | nil =>
      intro loc hmem
      simp [planLp64dFrom] at hmem
  | cons k ks ih =>
      intro loc hmem
      simp only [planLp64dFrom, List.mem_cons] at hmem
      have hst1 := planLp64dFrom_bounds st [k] hgn hfn
      simp only [planLp64dFrom] at hst1
      rcases hmem with rfl | htail
      · have hm := planLp64dFrom_mono (stepAbi st k).2 ks
        apply locInBounds_mono hm.1 hm.2.1 hm.2.2
        cases k <;> simp only [stepAbi]
        · split
          · simp only [locInBounds, isArgRegIdx, LP64D_ARG_BASE, LP64D_ARG_REGS] at *; omega
          · simp [locInBounds]
        · split
          · simp only [locInBounds, isArgRegIdx, LP64D_ARG_BASE, LP64D_ARG_REGS] at *; omega
          · split
            · simp only [locInBounds, isArgRegIdx, LP64D_ARG_BASE, LP64D_ARG_REGS] at *; omega
            · simp [locInBounds]
      · exact ih (stepAbi st k).2 hst1.1 hst1.2 loc htail

theorem planLp64d_loc_in_bounds (sig : List ArgKind) :
    ∀ loc ∈ planLp64dLocs sig, locInBounds (planLp64dState sig) loc :=
  planLp64dFrom_loc_in_bounds AbiState.init sig (by decide) (by decide)

/-- Kind-location compatibility: `int64` never lands in `fpr`/`f64InGpr`; `f64` never lands in `gpr`. -/
def kindLocCompat : ArgKind → Lp64dLoc → Prop
  | .int64, .gpr _      => True
  | .int64, .stk _      => True
  | .f64,   .fpr _      => True
  | .f64,   .f64InGpr _ => True
  | .f64,   .stk _      => True
  | _,      _           => False

/-- Theorem 6: Every argument's planned location matches its ABI type class. -/
theorem planLp64dFrom_kind_compat (st : AbiState) (sig : List ArgKind) :
    ∀ (i : Nat) (hi : i < sig.length),
      kindLocCompat sig[i]
        ((planLp64dFrom st sig).1[i]'(by rw [planLp64dFrom_len]; exact hi)) := by
  induction sig generalizing st with
  | nil =>
      intro i hi
      cases hi
  | cons k ks ih =>
      intro i hi
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, planLp64dFrom]
          cases k <;> simp only [stepAbi]
          · split <;> simp [kindLocCompat]
          · split
            · simp [kindLocCompat]
            · split <;> simp [kindLocCompat]
      | succ j =>
          simp only [List.getElem_cons_succ, planLp64dFrom]
          exact ih (stepAbi st k).2 j (Nat.lt_of_succ_lt_succ hi)

theorem planLp64d_kind_compat (sig : List ArgKind) (i : Nat) (hi : i < sig.length) :
    kindLocCompat sig[i] ((planLp64dLocs sig)[i]'(by rw [planLp64d_len]; exact hi)) :=
  planLp64dFrom_kind_compat AbiState.init sig i hi

/-- Theorem 7: Prefix monotonicity — appending arguments never changes earlier placements. -/
theorem planLp64d_prefix_agree (xs ys : List ArgKind) (i : Nat) (hi : i < xs.length) :
    (planLp64dLocs (xs ++ ys))[i]? = (planLp64dLocs xs)[i]? := by
  unfold planLp64dLocs planLp64d
  rw [planLp64dFrom_append]
  have hlen : i < (planLp64dFrom AbiState.init xs).1.length := by
    rw [planLp64dFrom_len]; exact hi
  rw [List.getElem?_append_left hlen]

/-- Pairwise physical distinctness across a list of `Lp64dLoc`. -/
def PhysDistinct : List Lp64dLoc → Prop
  | []      => True
  | x :: xs => (∀ y ∈ xs, toPhysLoc x ≠ toPhysLoc y) ∧ PhysDistinct xs

theorem planLp64dFrom_physDistinct (st : AbiState) (sig : List ArgKind) :
    PhysDistinct (planLp64dFrom st sig).1 := by
  induction sig generalizing st with
  | nil => simp [planLp64dFrom, PhysDistinct]
  | cons k ks ih =>
      simp only [planLp64dFrom, PhysDistinct]
      refine ⟨?_, ih (stepAbi st k).2⟩
      intro y hy
      have hu := stepAbi_phys_used_after st k
      have hf := planLp64dFrom_all_fresh (stepAbi st k).2 ks y hy
      exact physUsedIn_ne_physFreshFor hu hf

theorem physDistinct_index_ne {locs : List Lp64dLoc} (hd : PhysDistinct locs) :
    ∀ {i j : Nat} (hi : i < locs.length) (hj : j < locs.length),
      i < j → toPhysLoc locs[i] ≠ toPhysLoc locs[j] := by
  induction locs with
  | nil =>
      intro i j hi
      cases hi
  | cons x xs ih =>
      intro i j hi hj hlt
      rcases hd with ⟨hhead, htail⟩
      cases i with
      | zero =>
          cases j with
          | zero => cases hlt
          | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact hhead (xs[j']'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
      | succ i' =>
          cases j with
          | zero => cases hlt
          | succ j' =>
              simp only [List.getElem_cons_succ]
              exact ih htail (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                (Nat.lt_of_succ_lt_succ hlt)

/-- Theorem 8: Physical-location injectivity (zero register or stack-slot aliasing,
    including between `.gpr` and `.f64InGpr` arguments sharing `a0..a7`). -/
theorem planLp64d_phys_injective (sig : List ArgKind)
    {i j : Nat} (hi : i < sig.length) (hj : j < sig.length) (hne : i ≠ j) :
    toPhysLoc ((planLp64dLocs sig)[i]'(by rw [planLp64d_len]; exact hi)) ≠
    toPhysLoc ((planLp64dLocs sig)[j]'(by rw [planLp64d_len]; exact hj)) := by
  have hd := planLp64dFrom_physDistinct AbiState.init sig
  have hi' : i < (planLp64dLocs sig).length := by rw [planLp64d_len]; exact hi
  have hj' : j < (planLp64dLocs sig).length := by rw [planLp64d_len]; exact hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact physDistinct_index_ne hd hi' hj' hlt
  · exact Ne.symm (physDistinct_index_ne hd hj' hi' hgt)

/-- Theorem 9: Sibling tail-call register-fit characterization. -/
theorem lp64d_tail_call_ok_iff (sig : List ArgKind) :
    lp64dTailCallOk sig = true ↔ countInt sig + (countF64 sig - 8) ≤ 8 := by
  have h := planLp64d_exact_counts sig
  simp only [lp64dTailCallOk, beq_iff_eq]
  rw [h.2.2]
  omega

/-- Theorem 10: Every emitted parameter hint `h` is in `0..7` and points to `10 + h`. -/
theorem lp64d_param_hint_sound (sig : List ArgKind) (loc : Lp64dLoc)
    (hmem : loc ∈ planLp64dLocs sig) (h : Nat) (hh : lp64dParamHint loc = some h) :
    h < LP64D_ARG_REGS ∧
      (loc = .gpr (LP64D_ARG_BASE + h) ∨ loc = .fpr (LP64D_ARG_BASE + h)) := by
  have hb := planLp64d_loc_in_bounds sig loc hmem
  cases loc with
  | gpr r =>
      simp only [lp64dParamHint, Option.some.injEq] at hh
      simp only [locInBounds, isArgRegIdx] at hb
      refine ⟨by omega, Or.inl ?_⟩
      congr 1; omega
  | fpr r =>
      simp only [lp64dParamHint, Option.some.injEq] at hh
      simp only [locInBounds, isArgRegIdx] at hb
      refine ⟨by omega, Or.inr ?_⟩
      congr 1; omega
  | f64InGpr _ => simp [lp64dParamHint] at hh
  | stk _      => simp [lp64dParamHint] at hh

/-! ============================================================================
    Part 2: Architectural Machine State & Caller/Callee Agreement (B7)
    ============================================================================ -/

/-- Architectural call-boundary machine state (GPR file, FPR file, outgoing stack slots). -/
structure Rv64MachineState where
  gpr : Nat → Word64
  fpr : Nat → Word64
  stk : Nat → Word64

/-- Writes a 64-bit word to an LP64D physical location (using bit-exact `fmv.x.d` for `f64InGpr`). -/
def writePhys (m : Rv64MachineState) (p : PhysLoc) (v : Word64) : Rv64MachineState :=
  match p with
  | .physGpr r => { m with gpr := fun idx => if idx == r then v else m.gpr idx }
  | .physFpr r => { m with fpr := fun idx => if idx == r then v else m.fpr idx }
  | .physStk s => { m with stk := fun idx => if idx == s then v else m.stk idx }

/-- Reads a 64-bit word from an LP64D physical location (using bit-exact `fmv.d.x` for `f64InGpr`). -/
def readPhys (m : Rv64MachineState) (p : PhysLoc) : Word64 :=
  match p with
  | .physGpr r => m.gpr r
  | .physFpr r => m.fpr r
  | .physStk s => m.stk s

def writeLoc (m : Rv64MachineState) (loc : Lp64dLoc) (v : Word64) : Rv64MachineState :=
  writePhys m (toPhysLoc loc) v

def readLoc (m : Rv64MachineState) (loc : Lp64dLoc) : Word64 :=
  readPhys m (toPhysLoc loc)

theorem readPhys_writePhys_same (m : Rv64MachineState) (p : PhysLoc) (v : Word64) :
    readPhys (writePhys m p v) p = v := by
  cases p <;> simp [readPhys, writePhys]

theorem readPhys_writePhys_ne (m : Rv64MachineState) {p q : PhysLoc} (hne : p ≠ q) (v : Word64) :
    readPhys (writePhys m p v) q = readPhys m q := by
  cases p <;> cases q <;> simp [readPhys, writePhys]
  all_goals
    intro h
    exact False.elim (hne (by rw [h]))

/-- Caller marshaling: stores each argument word `v_k` into its planned `Lp64dLoc`. -/
def callerMarshal : Rv64MachineState → List Lp64dLoc → List Word64 → Rv64MachineState
  | m, [],          _         => m
  | m, _,           []        => m
  | m, loc :: locs, v :: vals => callerMarshal (writeLoc m loc v) locs vals

/-- Callee unmarshaling: reads each parameter word from its planned `Lp64dLoc`. -/
def calleeUnmarshal (m : Rv64MachineState) : List Lp64dLoc → List Word64
  | []          => []
  | loc :: locs => readLoc m loc :: calleeUnmarshal m locs

/-- Theorem 11: Caller marshaling never clobbers any physical location disjoint from `locs`. -/
theorem callerMarshal_preserves_other (m : Rv64MachineState) (locs : List Lp64dLoc)
    (vals : List Word64) (p : PhysLoc) (hdisj : ∀ loc ∈ locs, toPhysLoc loc ≠ p) :
    readPhys (callerMarshal m locs vals) p = readPhys m p := by
  induction locs generalizing m vals with
  | nil => simp [callerMarshal]
  | cons loc rest ih =>
      cases vals with
      | nil => simp [callerMarshal]
      | cons v vs =>
          simp only [callerMarshal]
          rw [ih (writeLoc m loc v) vs (fun l hl => hdisj l (List.mem_cons_of_mem _ hl))]
          exact readPhys_writePhys_ne m (hdisj loc (List.mem_cons_self ..)) v

/-- Theorem 12: Caller marshaling preserves all LP64D callee-saved GPRs (`s0..s11`) and FPRs (`fs0..fs11`). -/
theorem callerMarshal_preserves_callee_saved (m : Rv64MachineState) (sig : List ArgKind)
    (vals : List Word64) :
    (∀ r, isCalleeSavedGpr r →
      (callerMarshal m (planLp64dLocs sig) vals).gpr r = m.gpr r) ∧
    (∀ r, isCalleeSavedFpr r →
      (callerMarshal m (planLp64dLocs sig) vals).fpr r = m.fpr r) := by
  constructor
  · intro r hcs
    have h := callerMarshal_preserves_other m (planLp64dLocs sig) vals (.physGpr r) ?_
    · simpa [readPhys] using h
    · intro loc hmem heq
      have hb := planLp64d_loc_in_bounds sig loc hmem
      cases loc with
      | gpr reg =>
          simp only [toPhysLoc, PhysLoc.physGpr.injEq] at heq
          subst heq
          simp only [locInBounds, isArgRegIdx, LP64D_ARG_BASE, LP64D_ARG_REGS, isCalleeSavedGpr] at hb hcs
          omega
      | fpr _ =>
          simp [toPhysLoc] at heq
      | f64InGpr reg =>
          simp only [toPhysLoc, PhysLoc.physGpr.injEq] at heq
          subst heq
          simp only [locInBounds, isArgRegIdx, LP64D_ARG_BASE, LP64D_ARG_REGS, isCalleeSavedGpr] at hb hcs
          omega
      | stk _ =>
          simp [toPhysLoc] at heq
  · intro r hcs
    have h := callerMarshal_preserves_other m (planLp64dLocs sig) vals (.physFpr r) ?_
    · simpa [readPhys] using h
    · intro loc hmem heq
      have hb := planLp64d_loc_in_bounds sig loc hmem
      cases loc with
      | gpr _ =>
          simp [toPhysLoc] at heq
      | fpr reg =>
          simp only [toPhysLoc, PhysLoc.physFpr.injEq] at heq
          subst heq
          simp only [locInBounds, isArgRegIdx, LP64D_ARG_BASE, LP64D_ARG_REGS, isCalleeSavedFpr] at hb hcs
          omega
      | f64InGpr _ =>
          simp [toPhysLoc] at heq
      | stk _ =>
          simp [toPhysLoc] at heq

theorem calleeUnmarshal_callerMarshal_of_distinct (m : Rv64MachineState)
    (locs : List Lp64dLoc) (vals : List Word64)
    (hd : PhysDistinct locs) (hlen : locs.length = vals.length) :
    calleeUnmarshal (callerMarshal m locs vals) locs = vals := by
  induction locs generalizing m vals with
  | nil =>
      cases vals with
      | nil => simp [calleeUnmarshal]
      | cons _ _ => simp at hlen
  | cons loc rest ih =>
      cases vals with
      | nil => simp at hlen
      | cons v vs =>
          rcases hd with ⟨hhead, htail⟩
          simp only [callerMarshal, calleeUnmarshal, List.cons.injEq]
          refine ⟨?_, ih (writeLoc m loc v) vs htail (Nat.succ.inj hlen)⟩
          have hpres := callerMarshal_preserves_other (writeLoc m loc v) rest vs (toPhysLoc loc)
            (fun l hl => Ne.symm (hhead l hl))
          simp only [readLoc]
          rw [hpres]
          exact readPhys_writePhys_same m (toPhysLoc loc) v

/-- Theorem 13: Exact bit-for-bit Caller/Callee Agreement under unified LP64D placement. -/
theorem lp64d_caller_callee_agreement (m0 : Rv64MachineState) (sig : List ArgKind)
    (vals : List Word64) (hlen : vals.length = sig.length) :
    calleeUnmarshal (callerMarshal m0 (planLp64dLocs sig) vals) (planLp64dLocs sig) = vals := by
  apply calleeUnmarshal_callerMarshal_of_distinct
  · exact planLp64dFrom_physDistinct AbiState.init sig
  · rw [planLp64d_len, hlen]

/-- Theorem 14: Pointwise caller/callee agreement for every argument index `k < sig.length`. -/
theorem lp64d_caller_callee_index_agreement (m0 : Rv64MachineState) (sig : List ArgKind)
    (vals : List Word64) (hlen : vals.length = sig.length)
    (k : Nat) (hk : k < sig.length) :
    readLoc (callerMarshal m0 (planLp64dLocs sig) vals)
      ((planLp64dLocs sig)[k]'(by rw [planLp64d_len]; exact hk)) =
      vals[k]'(by rw [hlen]; exact hk) := by
  have h := lp64d_caller_callee_agreement m0 sig vals hlen
  have hget : ∀ (m : Rv64MachineState) (locs : List Lp64dLoc) (i : Nat) (hi : i < locs.length),
      (calleeUnmarshal m locs)[i]'(by
        clear h hlen hk
        induction locs generalizing i with
        | nil => cases hi
        | cons _ _ ih =>
            cases i with
            | zero => simp [calleeUnmarshal]
            | succ j => simp [calleeUnmarshal]; exact ih j (Nat.lt_of_succ_lt_succ hi)) =
      readLoc m locs[i] := by
    intro m locs
    induction locs with
    | nil => intro i hi; cases hi
    | cons l ls ih =>
        intro i hi
        cases i with
        | zero => simp [calleeUnmarshal]
        | succ j => simp [calleeUnmarshal]; exact ih j (Nat.lt_of_succ_lt_succ hi)
  have hk_locs : k < (planLp64dLocs sig).length := by rw [planLp64d_len]; exact hk
  have h1 := hget (callerMarshal m0 (planLp64dLocs sig) vals) (planLp64dLocs sig) k hk_locs
  rw [← h1]
  simp [h]

/-! ============================================================================
    Part 3: Negative-Control Counterexamples for B7
    ============================================================================ -/

/-- Buggy naive allocator (the B7 bug class): spills `f64` directly to stack once `fn ≥ 8`,
    ignoring remaining integer argument registers `a0..a7`. -/
def naiveStepAbi (st : AbiState) (k : ArgKind) : Lp64dLoc × AbiState :=
  match k with
  | .f64 =>
      if st.fn < LP64D_ARG_REGS then
        (.fpr (LP64D_ARG_BASE + st.fn), { st with fn := st.fn + 1 })
      else
        (.stk st.sn, { st with sn := st.sn + 1 })
  | .int64 =>
      if st.gn < LP64D_ARG_REGS then
        (.gpr (LP64D_ARG_BASE + st.gn), { st with gn := st.gn + 1 })
      else
        (.stk st.sn, { st with sn := st.sn + 1 })

def naivePlanFrom (st : AbiState) : List ArgKind → List Lp64dLoc × AbiState
  | []      => ([], st)
  | k :: ks =>
      let (loc, st1) := naiveStepAbi st k
      let (locs, st2) := naivePlanFrom st1 ks
      (loc :: locs, st2)

def naivePlan (sig : List ArgKind) : List Lp64dLoc × AbiState :=
  naivePlanFrom AbiState.init sig

/-- Naive outgoing stack slot formula `max(G - 8, 0) + max(F - 8, 0)`. -/
def naiveStackSlots (sig : List ArgKind) : Nat :=
  (countInt sig - 8) + (countF64 sig - 8)

/-- Theorem 15 (Negative Control B7-1): On 9 `f64` args, the naive direct-spill allocator
    disagrees with LP64D on the 9th argument (`stk 0` vs `f64InGpr 10`) and causes a naive
    caller to fail caller/callee agreement with an LP64D callee. -/
theorem counterexample_naive_f64_spill_disagrees_on_9_f64 :
    let sig := List.replicate 9 ArgKind.f64
    let vals := List.replicate 9 (BitVec.ofNat 64 0x3FF0000000000000)
    let m0 : Rv64MachineState := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    (planLp64dLocs sig)[8]? = some (.f64InGpr 10) ∧
    (naivePlan sig).1[8]? = some (.stk 0) ∧
    (planLp64dState sig).sn = 0 ∧
    (naivePlan sig).2.sn = 1 ∧
    calleeUnmarshal (callerMarshal m0 (naivePlan sig).1 vals) (planLp64dLocs sig) ≠ vals := by
  decide

/-- Theorem 16 (Negative Control B7-2): Whenever `G < 8` and `F > 8`, the naive stack formula
    `max(G - 8, 0) + max(F - 8, 0)` strictly overcounts outgoing stack slots compared to LP64D. -/
theorem counterexample_naive_stack_formula_overcounts (sig : List ArgKind)
    (hg : countInt sig < 8) (hf : 8 < countF64 sig) :
    (planLp64dState sig).sn < naiveStackSlots sig := by
  have h := planLp64d_exact_counts sig
  simp only [naiveStackSlots]
  rw [h.2.2]
  omega

/-- Theorem 17 (Negative Control B7-3): Naive `G ≤ 8 ∧ F ≤ 8` rejects a valid 9-`f64`
    sibling tail call that fits strictly in LP64D registers (`fa0..fa7 + a0`). -/
theorem counterexample_naive_tail_call_rejects_valid_9_f64 :
    let sig := List.replicate 9 ArgKind.f64
    lp64dTailCallOk sig = true ∧ !(countInt sig ≤ 8 && countF64 sig ≤ 8) = true := by
  decide

/-- Theorem 18 (Negative Control B7-4): Asymmetry of LP64D — integer arguments NEVER overflow
    into unused floating-point registers (`9 int64 + 0 f64` places arg 8 on `stk 0`, not `fa0`). -/
theorem counterexample_int_never_overflows_to_fpr :
    let sig := List.replicate 9 ArgKind.int64
    (planLp64dLocs sig)[8]? = some (.stk 0) ∧
    (planLp64dState sig).fn = 0 ∧
    (planLp64dState sig).sn = 1 := by
  decide

/-! ============================================================================
    Part 4: O(1) Precomputed Block-Offset Table vs. Linear Scan (`CODEX_AUDIT` B8)
    ============================================================================ -/

/-- Reference O(B) linear scan: sums `proLen + ∑_{k < target} sizes[k]` for `target < sizes.length`,
    returning `none` when `target` is out of bounds. -/
def linearScanBlockOffset (proLen : Nat) : List Nat → Nat → Option Nat
  | [],       _     => none
  | _ :: _,   0     => some proLen
  | s :: ss,  n + 1 => linearScanBlockOffset (proLen + s) ss n

/-- Single O(B) prefix-sum pass building the precomputed block-offset table. -/
def buildBlockOffsetTable (proLen : Nat) : List Nat → List Nat
  | []      => []
  | s :: ss => proLen :: buildBlockOffsetTable (proLen + s) ss

/-- O(1) indexed lookup into the precomputed block-offset table. -/
def o1LookupBlockOffset (tbl : List Nat) (target : Nat) : Option Nat :=
  tbl[target]?

/-- Theorem 19: The precomputed offset table has exact length `sizes.length`. -/
theorem buildBlockOffsetTable_len (proLen : Nat) (sizes : List Nat) :
    (buildBlockOffsetTable proLen sizes).length = sizes.length := by
  induction sizes generalizing proLen with
  | nil => simp [buildBlockOffsetTable]
  | cons s ss ih => simp [buildBlockOffsetTable, ih]

/-- Theorem 20: Exact equivalence of O(1) precomputed block-offset table and O(B) linear scan
    for ALL `proLen`, ALL block-size lists `sizes`, and ALL targets `target` (in-bounds and OOB). -/
theorem o1_table_eq_linear_scan (proLen : Nat) (sizes : List Nat) (target : Nat) :
    o1LookupBlockOffset (buildBlockOffsetTable proLen sizes) target =
      linearScanBlockOffset proLen sizes target := by
  induction sizes generalizing proLen target with
  | nil =>
      simp [o1LookupBlockOffset, buildBlockOffsetTable, linearScanBlockOffset]
  | cons s ss ih =>
      cases target with
      | zero =>
          simp [o1LookupBlockOffset, buildBlockOffsetTable, linearScanBlockOffset]
      | succ n =>
          simp [o1LookupBlockOffset, buildBlockOffsetTable, linearScanBlockOffset]
          exact ih (proLen + s) n

/-- Theorem 21: Out-of-bounds fail-closed equivalence (`target ≥ sizes.length → none`). -/
theorem o1_table_oob_none (proLen : Nat) (sizes : List Nat) (target : Nat)
    (hoob : sizes.length ≤ target) :
    o1LookupBlockOffset (buildBlockOffsetTable proLen sizes) target = none ∧
    linearScanBlockOffset proLen sizes target = none := by
  have h1 : o1LookupBlockOffset (buildBlockOffsetTable proLen sizes) target = none := by
    unfold o1LookupBlockOffset
    exact List.getElem?_eq_none (by rw [buildBlockOffsetTable_len]; exact hoob)
  rw [← o1_table_eq_linear_scan]
  exact ⟨h1, h1⟩

/-- Monotonicity helper: `linearScanBlockOffset` shifts additively with `proLen`. -/
theorem linearScanBlockOffset_add (a b : Nat) (sizes : List Nat) (target : Nat) :
    linearScanBlockOffset (a + b) sizes target =
      (linearScanBlockOffset b sizes target).map (fun x => a + x) := by
  induction sizes generalizing a b target with
  | nil => simp [linearScanBlockOffset]
  | cons s ss ih =>
      cases target with
      | zero => simp [linearScanBlockOffset]
      | succ n =>
          simp only [linearScanBlockOffset]
          rw [Nat.add_assoc]
          exact ih a (b + s) n

/-- Every entry in `buildBlockOffsetTable proLen sizes` is at least `proLen`. -/
theorem buildBlockOffsetTable_ge_proLen (proLen : Nat) (sizes : List Nat)
    (k : Nat) (hk : k < sizes.length) :
    proLen ≤ (buildBlockOffsetTable proLen sizes)[k]'(by rw [buildBlockOffsetTable_len]; exact hk) := by
  induction sizes generalizing proLen k with
  | nil => cases hk
  | cons s ss ih =>
      cases k with
      | zero => simp [buildBlockOffsetTable]
      | succ n =>
          simp only [buildBlockOffsetTable, List.getElem_cons_succ]
          have h := ih (proLen + s) n (Nat.lt_of_succ_lt_succ hk)
          omega

/-- Theorem 22: Non-decreasing monotonicity of the precomputed block-offset table. -/
theorem o1_table_monotone (proLen : Nat) (sizes : List Nat)
    {b1 b2 : Nat} (hle : b1 ≤ b2) (hb2 : b2 < sizes.length) :
    (buildBlockOffsetTable proLen sizes)[b1]'(by rw [buildBlockOffsetTable_len]; omega) ≤
    (buildBlockOffsetTable proLen sizes)[b2]'(by rw [buildBlockOffsetTable_len]; exact hb2) := by
  induction sizes generalizing proLen b1 b2 with
  | nil => cases hb2
  | cons s ss ih =>
      cases b1 with
      | zero =>
          cases b2 with
          | zero => simp [buildBlockOffsetTable]
          | succ n =>
              simp only [buildBlockOffsetTable, List.getElem_cons_zero, List.getElem_cons_succ]
              have h := buildBlockOffsetTable_ge_proLen (proLen + s) ss n (Nat.lt_of_succ_lt_succ hb2)
              omega
      | succ m =>
          cases b2 with
          | zero => omega
          | succ n =>
              simp only [buildBlockOffsetTable, List.getElem_cons_succ]
              exact ih (proLen + s) (Nat.le_of_succ_le_succ hle) (Nat.lt_of_succ_lt_succ hb2)

/-- Theorem 23: Strict monotonicity (and hence injectivity) when every basic block emits ≥ 1 byte. -/
theorem o1_table_strictly_monotone (proLen : Nat) (sizes : List Nat)
    (hpos : ∀ s ∈ sizes, 0 < s)
    {b1 b2 : Nat} (hlt : b1 < b2) (hb2 : b2 < sizes.length) :
    (buildBlockOffsetTable proLen sizes)[b1]'(by rw [buildBlockOffsetTable_len]; omega) <
    (buildBlockOffsetTable proLen sizes)[b2]'(by rw [buildBlockOffsetTable_len]; exact hb2) := by
  induction sizes generalizing proLen b1 b2 with
  | nil => cases hb2
  | cons s ss ih =>
      have hs : 0 < s := hpos s (List.mem_cons_self ..)
      have hss : ∀ x ∈ ss, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      cases b1 with
      | zero =>
          cases b2 with
          | zero => cases hlt
          | succ n =>
              simp only [buildBlockOffsetTable, List.getElem_cons_zero, List.getElem_cons_succ]
              have h := buildBlockOffsetTable_ge_proLen (proLen + s) ss n (Nat.lt_of_succ_lt_succ hb2)
              omega
      | succ m =>
          cases b2 with
          | zero => cases hlt
          | succ n =>
              simp only [buildBlockOffsetTable, List.getElem_cons_succ]
              exact ih (proLen + s) hss (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hb2)

/-- Theorem 24: 4-byte RV64GC instruction alignment preservation across the entire offset table. -/
theorem o1_table_aligned4 (proLen : Nat) (sizes : List Nat)
    (hpro : proLen % 4 = 0) (hsizes : ∀ s ∈ sizes, s % 4 = 0) :
    ∀ off ∈ buildBlockOffsetTable proLen sizes, off % 4 = 0 := by
  induction sizes generalizing proLen with
  | nil =>
      intro off hmem
      simp [buildBlockOffsetTable] at hmem
  | cons s ss ih =>
      intro off hmem
      simp only [buildBlockOffsetTable, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact hpro
      · have hs : s % 4 = 0 := hsizes s (List.mem_cons_self ..)
        have hss : ∀ x ∈ ss, x % 4 = 0 := fun x hx => hsizes x (List.mem_cons_of_mem _ hx)
        exact ih (proLen + s) (by omega) hss off htail

/-! ============================================================================
    Part 5: Exact `RvSt` (`bl` + `lo`) Indirection, Cold-Stub Invariance,
            & Pass-2 Branch/Jump Fixup Resolution (`CODEX_AUDIT` B8)
    ============================================================================ -/

/-- Exact Pass-1/Pass-2 label table state mirroring `RvSt.bl` and `RvSt.lo` in
    `riscv64_bridge.zed` and `riscv64_elf64_emit.zed`. -/
structure RvOffsetState where
  bl : List (Option Nat)   -- block `b ↦ some label_idx` once lowered, `none` (`-1`) before
  lo : List Nat            -- label index `l ↦ byte offset` (blocks + aux/cold-stub labels)
  deriving DecidableEq, Repr

/-- Exact O(1) two-level lookup mirroring `blk_off(st, blk)` in `riscv64_bridge.zed`. -/
def rvBlkOff (st : RvOffsetState) (blk : Nat) : Option Nat :=
  match st.bl[blk]? with
  | some (some lbl) => st.lo[lbl]?
  | _               => none

/-- Reference O(B) linear search over an append-only `(blkId, byteOff)` emission log. -/
def linearSearchLog : List (Nat × Nat) → Nat → Option Nat
  | [],                _   => none
  | (b, off) :: rest,  tgt => if b == tgt then some off else linearSearchLog rest tgt

/-- Initial Pass-1 state for `numBlocks` blocks (`bl = replicate numBlocks none`, `lo = []`). -/
def RvOffsetState.init (numBlocks : Nat) : RvOffsetState :=
  ⟨List.replicate numBlocks none, []⟩

/-- Records block `b` at byte offset `off`, mirroring:
    `lo_i = st.lo.len; lo' = st.lo.push buf.len; bl' = si(st.bl, b, lo_i)`. -/
def recordBlock (st : RvOffsetState) (b off : Nat) : RvOffsetState :=
  let lbl := st.lo.length
  ⟨st.bl.set b (some lbl), st.lo ++ [off]⟩

/-- Appends an auxiliary/cold-stub label offset to `st.lo` without modifying `st.bl`. -/
def appendStubOffsets (st : RvOffsetState) (stubOffs : List Nat) : RvOffsetState :=
  ⟨st.bl, st.lo ++ stubOffs⟩

/-- Theorem 25: Appending cold-stub offsets in Pass 2 (`emit_rv_cold_stubs`) leaves every
    basic block's `rvBlkOff` strictly invariant! -/
theorem rvst_cold_stubs_preserve_blkOff (st : RvOffsetState) (stubOffs : List Nat) (blk : Nat)
    (hwf : ∀ (b lbl : Nat), st.bl[b]? = some (some lbl) → lbl < st.lo.length) :
    rvBlkOff (appendStubOffsets st stubOffs) blk = rvBlkOff st blk := by
  unfold rvBlkOff appendStubOffsets
  cases hbl : st.bl[blk]? with
  | none => rfl
  | some opt =>
      cases opt with
      | none => rfl
      | some lbl =>
          have hlt : lbl < st.lo.length := hwf blk lbl hbl
          exact List.getElem?_append_left hlt

/-- Pass-1 invariant connecting `RvOffsetState` and the append-only emission log after lowering
    blocks `0 .. cur - 1` (with `cur ≤ sizes.length`). -/
structure Pass1Inv (proLen : Nat) (sizes : List Nat) (cur : Nat)
    (st : RvOffsetState) (log : List (Nat × Nat)) : Prop where
  bl_len : st.bl.length = sizes.length
  wf_lbl : ∀ (b lbl : Nat), st.bl[b]? = some (some lbl) → lbl < st.lo.length
  visited_eq : ∀ b, b < cur →
    rvBlkOff st b = linearScanBlockOffset proLen sizes b
  unvisited_none : ∀ b, cur ≤ b →
    rvBlkOff st b = none
  log_agree : ∀ b, rvBlkOff st b = linearSearchLog log b

theorem pass1Inv_init (proLen : Nat) (sizes : List Nat) :
    Pass1Inv proLen sizes 0 (RvOffsetState.init sizes.length) [] := by
  refine ⟨by simp [RvOffsetState.init], ?_, ?_, ?_, ?_⟩
  · intro b lbl h
    simp only [RvOffsetState.init] at h
    by_cases hb : b < sizes.length
    · rw [List.getElem?_replicate] at h
      simp [hb] at h
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h
  · intro b hb; omega
  · intro b _
    unfold rvBlkOff RvOffsetState.init
    by_cases hb : b < sizes.length
    · rw [List.getElem?_replicate]; simp [hb]
    · rw [List.getElem?_eq_none (by simp; omega)]
  · intro b
    unfold rvBlkOff RvOffsetState.init linearSearchLog
    by_cases hb : b < sizes.length
    · rw [List.getElem?_replicate]; simp [hb]
    · rw [List.getElem?_eq_none (by simp; omega)]

/-- Helper: `linearSearchLog` on `log ++ [(cur, off)]`. -/
theorem linearSearchLog_append_singleton (log : List (Nat × Nat)) (cur off b : Nat) :
    linearSearchLog (log ++ [(cur, off)]) b =
      match linearSearchLog log b with
      | some v => some v
      | none   => if cur == b then some off else none := by
  induction log with
  | nil => simp [linearSearchLog]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [List.cons_append, linearSearchLog]
      split
      · rfl
      · exact ih

/-- Theorem 26: Single Pass-1 block-lowering step (with arbitrary interleaved auxiliary labels
    appended to `lo`) preserves `Pass1Inv`, maintaining exact O(1) = linear-scan = log-search! -/
theorem pass1Inv_step (proLen : Nat) (sizes : List Nat) (cur : Nat)
    (hcur : cur < sizes.length) (off : Nat)
    (hoff : linearScanBlockOffset proLen sizes cur = some off)
    (auxOffs : List Nat)
    {st : RvOffsetState} {log : List (Nat × Nat)}
    (hinv : Pass1Inv proLen sizes cur st log) :
    Pass1Inv proLen sizes (cur + 1)
      (appendStubOffsets (recordBlock st cur off) auxOffs)
      (log ++ [(cur, off)]) := by
  have hcur_bl : cur < st.bl.length := by rw [hinv.bl_len]; exact hcur
  have hwf_rec : ∀ (b lbl : Nat), (recordBlock st cur off).bl[b]? = some (some lbl) →
      lbl < (recordBlock st cur off).lo.length := by
    intro b lbl h
    simp only [recordBlock] at h ⊢
    by_cases hbc : b = cur
    · subst hbc
      rw [List.getElem?_set_self hcur_bl] at h
      simp only [Option.some.injEq] at h
      subst h
      simp
    · rw [List.getElem?_set_ne (Ne.symm hbc)] at h
      have hlt := hinv.wf_lbl b lbl h
      simp; omega
  have hblk_rec : ∀ b, rvBlkOff (recordBlock st cur off) b =
      if b = cur then some off else rvBlkOff st b := by
    intro b
    unfold rvBlkOff recordBlock
    by_cases hbc : b = cur
    · subst hbc
      rw [List.getElem?_set_self hcur_bl]
      simp
    · rw [List.getElem?_set_ne (Ne.symm hbc)]
      simp only [hbc, ↓reduceIte]
      cases hbl : st.bl[b]? with
      | none => rfl
      | some opt =>
          cases opt with
          | none => rfl
          | some lbl => exact List.getElem?_append_left (hinv.wf_lbl b lbl hbl)
  have hblk_step : ∀ b,
      rvBlkOff (appendStubOffsets (recordBlock st cur off) auxOffs) b =
      if b = cur then some off else rvBlkOff st b := by
    intro b
    rw [rvst_cold_stubs_preserve_blkOff _ auxOffs b hwf_rec]
    exact hblk_rec b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [appendStubOffsets, recordBlock, hinv.bl_len]
  · intro b lbl h
    simp only [appendStubOffsets] at h ⊢
    have hlt := hwf_rec b lbl h
    simp only [List.length_append]
    omega
  · intro b hb
    rw [hblk_step b]
    by_cases hbc : b = cur
    · subst hbc; simp [hoff]
    · simp only [hbc, ↓reduceIte]
      exact hinv.visited_eq b (by omega)
  · intro b hb
    rw [hblk_step b]
    have hne : b ≠ cur := by omega
    simp only [hne, ↓reduceIte]
    exact hinv.unvisited_none b (by omega)
  · intro b
    rw [hblk_step b, linearSearchLog_append_singleton, ← hinv.log_agree b]
    by_cases hbc : b = cur
    · rw [hbc, hinv.unvisited_none cur (Nat.le_refl cur)]
      simp
    · simp only [hbc, ↓reduceIte]
      have hbeq : (cur == b) = false := beq_false_of_ne (Ne.symm hbc)
      cases hprev : rvBlkOff st b with
      | some v => rfl
      | none   => simp [hbeq]

/-- RISC-V B-type (`±4 KiB`) and J-type (`±1 MiB`) signed displacement bounds
    mirroring `emit_rv_fused_cmp_br` and `RV_ELF[#jal_min/#jal_max]`. -/
def BTYPE_MIN : Int := -4096
def BTYPE_MAX : Int := 4094
def JTYPE_MIN : Int := -1048576
def JTYPE_MAX : Int := 1048574

def fitsBType (rel : Int) : Bool :=
  decide (BTYPE_MIN ≤ rel ∧ rel ≤ BTYPE_MAX ∧ rel % 2 = 0)

def fitsJType (rel : Int) : Bool :=
  decide (JTYPE_MIN ≤ rel ∧ rel ≤ JTYPE_MAX ∧ rel % 2 = 0)

/-- Branch lowering decision mirroring `emit_rv_fused_cmp_br` in `riscv64_ops_lower.zed`. -/
inductive BranchPlan where
  | directBType (rel : Int)
  | deferFixup  (target : Nat)
  deriving DecidableEq, Repr

/-- Decides between a direct 1-instruction B-type backward branch and a deferred Pass-2 `jal` fixup. -/
def planBranchOrDefer (siteOff : Nat) (target : Nat) (targetOffOpt : Option Nat) : BranchPlan :=
  match targetOffOpt with
  | some to =>
      let rel : Int := (to : Int) - (siteOff : Int)
      if fitsBType rel then .directBType rel else .deferFixup target
  | none =>
      .deferFixup target

/-- Pass-2 fixup error class mirroring `finalize_rv64_unit`. -/
inductive FixupErr where
  | encOutOfBounds
  | jumpRangeExceeded (rel : Int)
  deriving DecidableEq, Repr

/-- Pass-2 `jal` fixup resolution mirroring `finalize_rv64_unit` in `riscv64_elf64_emit.zed`. -/
def resolveFixup (codeLen siteOff : Nat) (targetOffOpt : Option Nat) : Except FixupErr Int :=
  match targetOffOpt with
  | none => .error .encOutOfBounds
  | some to =>
      if siteOff + 4 > codeLen then
        .error .encOutOfBounds
      else
        let rel : Int := (to : Int) - (siteOff : Int)
        if fitsJType rel then .ok rel else .error (.jumpRangeExceeded rel)

/-- Theorem 27: Signed displacement and branch planning via O(1) table equal linear scan. -/
theorem branch_plan_o1_eq_linear (proLen : Nat) (sizes : List Nat) (siteOff target : Nat) :
    planBranchOrDefer siteOff target (o1LookupBlockOffset (buildBlockOffsetTable proLen sizes) target) =
      planBranchOrDefer siteOff target (linearScanBlockOffset proLen sizes target) := by
  rw [o1_table_eq_linear_scan]

/-- Theorem 28: Any displacement between 4-byte aligned RV64GC sites is 4-byte aligned (hence even). -/
theorem aligned4_displacement_even (po to : Nat) (hpo : po % 4 = 0) (hto : to % 4 = 0) :
    ((to : Int) - (po : Int)) % 4 = 0 ∧ ((to : Int) - (po : Int)) % 2 = 0 := by
  omega

/-- Theorem 29: Pass-2 fixup resolution via O(1) `RvOffsetState` (after Pass 1 + cold stubs)
    equals linear scan identically, and every `.ok rel` recovers the exact hardware target PC
    `siteOff + rel = targetOff`! -/
theorem resolveFixup_o1_eq_linear_and_exact_pc
    (proLen : Nat) (sizes : List Nat) (st : RvOffsetState) (log : List (Nat × Nat))
    (hinv : Pass1Inv proLen sizes sizes.length st log)
    (stubOffs : List Nat) (codeLen siteOff target : Nat) :
    let stFinal := appendStubOffsets st stubOffs
    resolveFixup codeLen siteOff (rvBlkOff stFinal target) =
      resolveFixup codeLen siteOff (linearScanBlockOffset proLen sizes target) ∧
    (∀ rel, resolveFixup codeLen siteOff (rvBlkOff stFinal target) = .ok rel →
      ∃ to, linearScanBlockOffset proLen sizes target = some to ∧
            (siteOff : Int) + rel = (to : Int)) := by
  have hlookup : rvBlkOff (appendStubOffsets st stubOffs) target =
      linearScanBlockOffset proLen sizes target := by
    rw [rvst_cold_stubs_preserve_blkOff st stubOffs target hinv.wf_lbl]
    by_cases ht : target < sizes.length
    · exact hinv.visited_eq target ht
    · rw [hinv.unvisited_none target (Nat.le_of_not_lt ht)]
      exact (o1_table_oob_none proLen sizes target (Nat.le_of_not_lt ht)).2.symm
  refine ⟨by simp [hlookup], ?_⟩
  intro rel hok
  simp only [hlookup] at hok
  unfold resolveFixup at hok
  cases hto : linearScanBlockOffset proLen sizes target with
  | none => simp [hto] at hok
  | some to =>
      simp only [hto] at hok
      split at hok
      · cases hok
      · split at hok
        · simp only [Except.ok.injEq] at hok
          refine ⟨to, rfl, ?_⟩
          omega
        · cases hok

/-- Theorem 30: Under `Pass1Inv`, any forward branch (`cur ≤ target`) is unvisited (`none`)
    and MUST defer to a Pass-2 fixup (impossible to emit a bogus eager B-type displacement). -/
theorem forward_branch_always_defers (proLen : Nat) (sizes : List Nat) (cur : Nat)
    (st : RvOffsetState) (log : List (Nat × Nat))
    (hinv : Pass1Inv proLen sizes cur st log)
    (siteOff target : Nat) (hfwd : cur ≤ target) :
    planBranchOrDefer siteOff target (rvBlkOff st target) = .deferFixup target := by
  rw [hinv.unvisited_none target hfwd]
  rfl

/-! ============================================================================
    Part 6: Negative-Control Counterexamples for B8
    ============================================================================ -/

/-- Theorem 31 (Negative Control B8-1): A stale precomputed offset table (not refreshed after
    block 0 grows by 4 bytes) disagrees with linear scan on block 1 by `-4` bytes. -/
theorem counterexample_stale_table_disagrees_on_block_growth :
    let proLen := 16
    let oldSizes := [12, 8]
    let newSizes := [16, 8]
    let staleTbl := buildBlockOffsetTable proLen oldSizes
    o1LookupBlockOffset staleTbl 1 = some 28 ∧
    linearScanBlockOffset proLen newSizes 1 = some 32 ∧
    o1LookupBlockOffset staleTbl 1 ≠ linearScanBlockOffset proLen newSizes 1 := by
  decide

/-- Theorem 32 (Negative Control B8-2): Omitting a 16-byte prologue shifts every precomputed
    block offset by `-16` bytes relative to linear scan. -/
theorem counterexample_zero_prolen_shifts_all_offsets :
    let sizes := [12, 8, 16]
    let badTbl := buildBlockOffsetTable 0 sizes
    o1LookupBlockOffset badTbl 0 = some 0 ∧
    linearScanBlockOffset 16 sizes 0 = some 16 ∧
    o1LookupBlockOffset badTbl 2 = some 20 ∧
    linearScanBlockOffset 16 sizes 2 = some 36 ∧
    o1LookupBlockOffset badTbl 2 ≠ linearScanBlockOffset 16 sizes 2 := by
  decide

/-- Theorem 33 (Negative Control B8-3): Out-of-range `jal` displacements (`+1048576` and
    `-1048578`) are rejected fail-closed with `.jumpRangeExceeded`. -/
theorem counterexample_jal_out_of_range_rejected :
    resolveFixup 2000000 0 (some 1048576) = .error (.jumpRangeExceeded 1048576) ∧
    resolveFixup 2000000 1048578 (some 0) = .error (.jumpRangeExceeded (-1048578)) := by
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 7: Master End-to-End Composition Theorem (B7 + B8)
    ============================================================================ -/

/-- Theorem 34 (Master Composition): Unites CODEX_AUDIT B7 (LP64D unified argument placement,
    exact register/stack counts, physical injectivity, callee-saved preservation, and bit-exact
    caller/callee agreement) with CODEX_AUDIT B8 (O(1) precomputed block-offset table
    equivalence to linear scan and log search, 4-byte alignment, cold-stub invariance, and
    exact Pass-2 jump-target PC recovery). -/
theorem codex_b7_b8_rv64_lp64d_abi_offset_sound
    -- B7 parameters
    (m0 : Rv64MachineState) (sig : List ArgKind) (vals : List Word64)
    (hvals : vals.length = sig.length)
    -- B8 parameters
    (proLen : Nat) (sizes : List Nat) (hpro4 : proLen % 4 = 0)
    (hsizes4 : ∀ s ∈ sizes, s % 4 = 0)
    (st : RvOffsetState) (log : List (Nat × Nat))
    (hinv : Pass1Inv proLen sizes sizes.length st log)
    (stubOffs : List Nat) (codeLen siteOff target : Nat) :
    -- B7 guarantees
    ((planLp64dState sig).fn = min (countF64 sig) 8 ∧
     (planLp64dState sig).gn = min (countInt sig + (countF64 sig - 8)) 8 ∧
     (planLp64dState sig).sn = (countInt sig + (countF64 sig - 8)) - 8) ∧
    PhysDistinct (planLp64dLocs sig) ∧
    calleeUnmarshal (callerMarshal m0 (planLp64dLocs sig) vals) (planLp64dLocs sig) = vals ∧
    -- B8 guarantees
    o1LookupBlockOffset (buildBlockOffsetTable proLen sizes) target =
      linearScanBlockOffset proLen sizes target ∧
    (∀ off ∈ buildBlockOffsetTable proLen sizes, off % 4 = 0) ∧
    resolveFixup codeLen siteOff (rvBlkOff (appendStubOffsets st stubOffs) target) =
      resolveFixup codeLen siteOff (linearScanBlockOffset proLen sizes target) ∧
    (∀ rel, resolveFixup codeLen siteOff (rvBlkOff (appendStubOffsets st stubOffs) target) = .ok rel →
      ∃ to, linearScanBlockOffset proLen sizes target = some to ∧
            (siteOff : Int) + rel = (to : Int)) := by
  have hfix := resolveFixup_o1_eq_linear_and_exact_pc proLen sizes st log hinv stubOffs codeLen siteOff target
  exact ⟨
    planLp64d_exact_counts sig,
    planLp64dFrom_physDistinct AbiState.init sig,
    lp64d_caller_callee_agreement m0 sig vals hvals,
    o1_table_eq_linear_scan proLen sizes target,
    o1_table_aligned4 proLen sizes hpro4 hsizes4,
    hfix.1,
    hfix.2
  ⟩

end ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound

/-! ============================================================================
    Part 8: Zero-Trust Kernel Dependency Audits (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.planLp64d_exact_counts
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.planLp64d_phys_injective
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.callerMarshal_preserves_callee_saved
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.lp64d_caller_callee_agreement
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.lp64d_tail_call_ok_iff
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.counterexample_naive_f64_spill_disagrees_on_9_f64
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.counterexample_naive_stack_formula_overcounts
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.o1_table_eq_linear_scan
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.o1_table_strictly_monotone
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.o1_table_aligned4
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.rvst_cold_stubs_preserve_blkOff
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.pass1Inv_step
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.resolveFixup_o1_eq_linear_and_exact_pc
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.forward_branch_always_defers
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.counterexample_stale_table_disagrees_on_block_growth
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.counterexample_jal_out_of_range_rejected
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiOffsetSound.codex_b7_b8_rv64_lp64d_abi_offset_sound
