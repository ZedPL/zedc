/-
  Header-Preloaded Virtual Shift-Register 2D Skewing & `ssa_slp` Virtual-Row Exclusion
  Zero-trust Lean 4 (`--trust=0`) soundness proofs for ZedPL/zedc (Waves 5D-27 + 5D-34).

  Mechanized source modules (read-only reference):
  * `zed/selfhost/codegen/ssa_fast_loop_opt.zed` & `zed/selfhost/codegen/ssa_fast_loop_opt_emit.zed`
    (models former ShiftRegPlan / enter_fast_header_opt / and_shift_alias_guards shift-register loop header opt; helpers refactored)
  * `zed/selfhost/codegen/ssa_fast_loop_2d_skew.zed` (`can_skew_2x`) & `zed/selfhost/codegen/ssa_fast_loop_2d_skew_step.zed`
    (models former emit_skew_prologue / emit_skew_main_step / emit_skew_epilogue skew emitters; helpers refactored)
  * `zed/selfhost/codegen/ssa_slp/mem.zed`
    (models former collect_cg_mem_cands exclusion guard; helper refactored)

  All proofs use Lean 4 core only with zero custom trust escapes.
-/
namespace ZedVerify.FastLoop2dHeaderShift

/-! ## Section 1: SSA Dominance of Header-Preloaded Shift Operands -/

/-- Structured CFG blocks of a fast loop (`fast_header`/`skew_hdr`) with inner
    conditional arms (`SaddOverflow` / `ElseHandle`) converging at the backedge `latch`. -/
inductive LoopBlock where
  | entry
  | header
  | armMain
  | armAlt
  | latch
  | exit
  deriving DecidableEq, Repr

/-- Directed CFG successor relation for the fast-loop skeleton. -/
def cfgSucc : LoopBlock → List LoopBlock
  | .entry   => [.header]
  | .header  => [.armMain, .armAlt]
  | .armMain => [.latch]
  | .armAlt  => [.latch]
  | .latch   => [.header, .exit]
  | .exit    => []

/-- A valid non-empty CFG path from `src` to `dst`. -/
inductive ValidPath : LoopBlock → LoopBlock → List LoopBlock → Prop where
  | single (b : LoopBlock) : ValidPath b b [b]
  | cons {a b c : LoopBlock} {p : List LoopBlock}
      (hEdge : b ∈ cfgSucc a) (hRest : ValidPath b c p) :
      ValidPath a c (a :: p)

/-- Standard SSA block dominance: every path from `.entry` to `u` passes through `d`. -/
def Dominates (d u : LoopBlock) : Prop :=
  ∀ p, ValidPath .entry u p → d ∈ p

/-- Strict SSA block dominance (`d ≠ u` and `d` dominates `u`). -/
def StrictlyDominates (d u : LoopBlock) : Prop :=
  d ≠ u ∧ Dominates d u

/-- Placement of a carried shift-register definition and its backedge operand use. -/
structure ShiftDefUse where
  defBlock : LoopBlock
  useBlock : LoopBlock
  deriving DecidableEq, Repr

/-- Backedge operand SSA validity requires strict dominance of `defBlock` over `useBlock`. -/
def backedgeOperandValid (du : ShiftDefUse) : Prop :=
  StrictlyDominates du.defBlock du.useBlock

private theorem validPath_start_mem {a b : LoopBlock} {p : List LoopBlock}
    (hp : ValidPath a b p) : a ∈ p := by
  cases hp with
  | single _ => exact List.Mem.head _
  | cons _ _ => exact List.Mem.head _

private theorem header_mem_of_entry_path {u : LoopBlock} {p : List LoopBlock}
    (hu : u ≠ .entry) (hp : ValidPath .entry u p) : .header ∈ p := by
  cases hp with
  | single _ => exact False.elim (hu rfl)
  | @cons _ b _ _ hEdge hRest =>
    have hb : b = LoopBlock.header := by
      simpa [cfgSucc] using hEdge
    subst hb
    exact List.Mem.tail _ (validPath_start_mem hRest)

/-- Theorem 1: `fast_header` / `skew_hdr` dominates every body arm, the backedge latch,
    and the loop exit along all CFG paths (including arbitrary loop iterations). -/
theorem header_dominates_loop_region :
    Dominates .header .armMain ∧
    Dominates .header .armAlt ∧
    Dominates .header .latch ∧
    Dominates .header .exit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp; exact header_mem_of_entry_path (by decide) hp
  · intro p hp; exact header_mem_of_entry_path (by decide) hp
  · intro p hp; exact header_mem_of_entry_path (by decide) hp
  · intro p hp; exact header_mem_of_entry_path (by decide) hp

/--
info: 'ZedVerify.FastLoop2dHeaderShift.header_dominates_loop_region' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.header_dominates_loop_region

/-- Theorem 2: Preloading `next_v` (`arr[iv + lo_off + 1]`), `diag1_next` (`row[j + 1]`),
    and `bj_next` (`b[j]`) directly in `fast_header` / `skew_hdr` strictly dominates the
    backedge latch operand use. -/
theorem header_preload_strictly_dominates_backedge :
    backedgeOperandValid { defBlock := .header, useBlock := .latch } := by
  refine ⟨by decide, ?_⟩
  exact header_dominates_loop_region.2.2.1

/--
info: 'ZedVerify.FastLoop2dHeaderShift.header_preload_strictly_dominates_backedge' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.header_preload_strictly_dominates_backedge

/-- Theorem 3 (Negative Control 1 — Non-Dominating Arm Definition):
    Defining a backedge shift operand inside a non-dominating `SaddOverflow` or
    `ElseHandle` arm (`.armMain` or `.armAlt`) violates SSA dominance at `.latch`. -/
theorem neg_arm_def_not_dominating_latch :
    ¬ backedgeOperandValid { defBlock := .armMain, useBlock := .latch } ∧
    ¬ backedgeOperandValid { defBlock := .armAlt, useBlock := .latch } := by
  constructor
  · intro h
    have hPath : ValidPath .entry .latch [.entry, .header, .armAlt, .latch] :=
      .cons (by simp [cfgSucc]) (.cons (by simp [cfgSucc]) (.cons (by simp [cfgSucc]) (.single _)))
    have hMem := h.2 _ hPath
    simp at hMem
  · intro h
    have hPath : ValidPath .entry .latch [.entry, .header, .armMain, .latch] :=
      .cons (by simp [cfgSucc]) (.cons (by simp [cfgSucc]) (.cons (by simp [cfgSucc]) (.single _)))
    have hMem := h.2 _ hPath
    simp at hMem

/--
info: 'ZedVerify.FastLoop2dHeaderShift.neg_arm_def_not_dominating_latch' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.neg_arm_def_not_dominating_latch

/-! ## Section 2: 1D Header-Preloaded Shift-Register Loop Equivalence -/

/-- Guard predicate mirroring `plan_fast_loop_opt_with_muts` + `and_shift_alias_guards`. -/
def canPlan1dShift (unitStep hasArraySet mutCountZero arrDistinctFromPush inBounds : Bool) : Bool :=
  unitStep && !hasArraySet && mutCountZero && arrDistinctFromPush && inBounds

/-- Direct 1D loop reading `arr[iv0 + k + loOff]` and `arr[iv0 + k + loOff + 1]` from memory. -/
def loop1dDirect (arr : Nat → Int) (iv0 loOff : Nat)
    (step : Int → Int → Int → Int) (acc0 : Int) : Nat → Int
  | 0     => acc0
  | k + 1 =>
    let acc := loop1dDirect arr iv0 loOff step acc0 k
    step acc (arr (iv0 + k + loOff)) (arr (iv0 + k + loOff + 1))

/-- Header-preloaded 1D shift-register loop: `fast_entry` preloads `arr[iv0 + loOff]`;
    each `fast_header` iteration preloads `nextV = arr[iv0 + k + loOff + 1]` and forwards
    it on the backedge via `ShiftReadAction::UseCarried`. -/
def loop1dShiftState (arr : Nat → Int) (iv0 loOff : Nat)
    (step : Int → Int → Int → Int) (acc0 : Int) : Nat → Int × Int
  | 0     => (acc0, arr (iv0 + loOff))
  | k + 1 =>
    let (acc, carried) := loop1dShiftState arr iv0 loOff step acc0 k
    let nextV := arr (iv0 + k + loOff + 1)
    (step acc carried nextV, nextV)

/-- Theorem 4: 1D header-preloaded shift-register execution produces the exact same
    accumulator and carried value `arr[iv0 + k + loOff]` as direct memory loads. -/
theorem loop1d_shift_register_equiv (arr : Nat → Int) (iv0 loOff : Nat)
    (step : Int → Int → Int → Int) (acc0 : Int) (k : Nat) :
    (loop1dShiftState arr iv0 loOff step acc0 k).1 = loop1dDirect arr iv0 loOff step acc0 k ∧
    (loop1dShiftState arr iv0 loOff step acc0 k).2 = arr (iv0 + k + loOff) := by
  induction k with
  | zero =>
    simp [loop1dShiftState, loop1dDirect]
  | succ m ih =>
    rcases ih with ⟨hAcc, hCar⟩
    have hIdx : iv0 + m + loOff + 1 = iv0 + (m + 1) + loOff := by omega
    simp only [loop1dShiftState, loop1dDirect, hAcc, hCar, hIdx, and_self]

/--
info: 'ZedVerify.FastLoop2dHeaderShift.loop1d_shift_register_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.loop1d_shift_register_equiv

/-- Functional array update at index `idx`. -/
def updateArr (arr : Nat → Int) (idx : Nat) (val : Int) : Nat → Int :=
  fun k => if k = idx then val else arr k

/-- Theorem 5 (Negative Control 2 — Alias Guard `arr_ptr != push_ptr`):
    If `arr` aliases a mutated output buffer and iteration 0 overwrites `arr[1] := 99`,
    a stale shift-register carry loaded before the write (`arr[1] = 10`) diverges from
    live memory (`99`) on iteration 1; `canPlan1dShift` rejects aliasing buffers. -/
theorem neg_1d_alias_write_breaks_shift :
    let arr0 : Nat → Int := fun i => if i = 0 then 5 else 10
    let carriedBeforeWrite := arr0 1
    let arrAfterWrite := updateArr arr0 1 99
    carriedBeforeWrite ≠ arrAfterWrite 1 ∧
    canPlan1dShift true false true false true = false := by
  decide

/--
info: 'ZedVerify.FastLoop2dHeaderShift.neg_1d_alias_write_breaks_shift' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.neg_1d_alias_write_breaks_shift

/-! ## Section 3: 2x-Skewed 2D Virtual Shift-Register Recurrence Equivalence -/

/-- Unskewed single-row DP loop (`j = 0 .. k-1`): seeds `out[0] = seed` and writes
    `out[j + 1] = F(prevRow[j], prevRow[j + 1], b[j], aRow, c).1`. -/
def evalRowUnskewed {σ : Type} (F : Int → Int → Int → Int → σ → Int × σ)
    (prevRow b : Nat → Int) (aRow seed : Int) (c0 : σ) : Nat → (Nat → Int) × σ
  | 0     => (updateArr (fun _ => 0) 0 seed, c0)
  | k + 1 =>
    let (arr, c) := evalRowUnskewed F prevRow b aRow seed c0 k
    let (v, c') := F (prevRow k) (prevRow (k + 1)) (b k) aRow c
    (updateArr arr (k + 1) v, c')

/-- Two consecutive unskewed rows `(i, i + 1)` materialized through memory row `mid`. -/
def evalTwoRowsUnskewed {σ : Type} (F : Int → Int → Int → Int → σ → Int × σ)
    (row b : Nat → Int) (a0 a1 seed0 seed1 : Int) (c1_0 c2_0 : σ) (n : Nat) :
    (Nat → Int) × σ :=
  let (midArr, _) := evalRowUnskewed F row b a0 seed0 c1_0 n
  evalRowUnskewed F midArr b a1 seed1 c2_0 n

/-- Virtual shift-register state carried across `skew_hdr` (`mid0`, `mid1`, `diag1`, `bj_prev`). -/
structure SkewState (σ : Type) where
  mid0   : Int
  mid1   : Int
  diag1  : Int
  bjPrev : Int
  c1     : σ
  c2     : σ
  outArr : Nat → Int

/-- `emit_skew_prologue`: evaluates row `i` at `j = 0` (`capture_only = true`) and seeds
    `out[0] = seed1`, entering `skew_hdr` at `j = 1`. -/
def skewPrologue {σ : Type} (F : Int → Int → Int → Int → σ → Int × σ)
    (row b : Nat → Int) (a0 seed0 seed1 : Int) (c1_0 c2_0 : σ) : SkewState σ :=
  let diag0 := row 0
  let diag1Init := row 1
  let bj0 := b 0
  let (v1_0, c1After0) := F diag0 diag1Init bj0 a0 c1_0
  { mid0   := seed0
    mid1   := v1_0
    diag1  := diag1Init
    bjPrev := bj0
    c1     := c1After0
    c2     := c2_0
    outArr := updateArr (fun _ => 0) 0 seed1 }

/-- `emit_skew_main_step`: preloads `diag1_next = row[j + 1]` and `bj_next = b[j]` in
    `skew_hdr`, runs row `i` at `j` (`capture_only = true`), and runs row `i + 1` at `j - 1`
    using virtual shift registers `(mid0, mid1, bj_prev)` to write `out[j]`. -/
def skewMainStep {σ : Type} (F : Int → Int → Int → Int → σ → Int × σ)
    (row b : Nat → Int) (a0 a1 : Int) (j : Nat) (st : SkewState σ) : SkewState σ :=
  let diag1Next := row (j + 1)
  let bjNext := b j
  let (v1J, c1Next) := F st.diag1 diag1Next bjNext a0 st.c1
  let (v2Prev, c2Next) := F st.mid0 st.mid1 st.bjPrev a1 st.c2
  { mid0   := st.mid1
    mid1   := v1J
    diag1  := diag1Next
    bjPrev := bjNext
    c1     := c1Next
    c2     := c2Next
    outArr := updateArr st.outArr j v2Prev }

/-- Executes `m` iterations of `skew_hdr` (`j = 1 .. m`). -/
def skewMainLoop {σ : Type} (F : Int → Int → Int → Int → σ → Int × σ)
    (row b : Nat → Int) (a0 a1 seed0 seed1 : Int) (c1_0 c2_0 : σ) : Nat → SkewState σ
  | 0     => skewPrologue F row b a0 seed0 seed1 c1_0 c2_0
  | m + 1 => skewMainStep F row b a0 a1 (m + 1)
               (skewMainLoop F row b a0 a1 seed0 seed1 c1_0 c2_0 m)

/-- Complete 2x-skewed virtual shift-register execution (`prologue` + `n - 1` main steps +
    `emit_skew_epilogue` writing `out[n]`). Requires `n ≥ 2` (`inner_excl >= 2`). -/
def eval2dSkewed {σ : Type} (F : Int → Int → Int → Int → σ → Int × σ)
    (row b : Nat → Int) (a0 a1 seed0 seed1 : Int) (c1_0 c2_0 : σ) (n : Nat) :
    (Nat → Int) × σ :=
  let st := skewMainLoop F row b a0 a1 seed0 seed1 c1_0 c2_0 (n - 1)
  let (v2End, c2End) := F st.mid0 st.mid1 st.bjPrev a1 st.c2
  (updateArr st.outArr n v2End, c2End)

private theorem evalRowUnskewed_prefix_stable {σ : Type}
    (F : Int → Int → Int → Int → σ → Int × σ)
    (prevRow b : Nat → Int) (aRow seed : Int) (c0 : σ) (k idx : Nat)
    (h : idx ≤ k) :
    (evalRowUnskewed F prevRow b aRow seed c0 (k + 1)).1 idx =
    (evalRowUnskewed F prevRow b aRow seed c0 k).1 idx := by
  have hne : idx ≠ k + 1 := by omega
  simp [evalRowUnskewed, updateArr, hne]

private theorem evalRowUnskewed_mono_prefix {σ : Type}
    (F : Int → Int → Int → Int → σ → Int × σ)
    (prevRow b : Nat → Int) (aRow seed : Int) (c0 : σ) (m n idx : Nat)
    (hmn : m ≤ n) (hidx : idx ≤ m) :
    (evalRowUnskewed F prevRow b aRow seed c0 n).1 idx =
    (evalRowUnskewed F prevRow b aRow seed c0 m).1 idx := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    rw [evalRowUnskewed_prefix_stable F prevRow b aRow seed c0 k idx (Nat.le_trans hidx hmk)]
    exact ih

private theorem skew_loop_invariant {σ : Type} (F : Int → Int → Int → Int → σ → Int × σ)
    (row b : Nat → Int) (a0 a1 seed0 seed1 : Int) (c1_0 c2_0 : σ) (n m : Nat)
    (hmn : m + 1 ≤ n) :
    let midArr := (evalRowUnskewed F row b a0 seed0 c1_0 n).1
    let st := skewMainLoop F row b a0 a1 seed0 seed1 c1_0 c2_0 m
    st.mid0 = midArr m ∧
    st.mid1 = midArr (m + 1) ∧
    st.diag1 = row (m + 1) ∧
    st.bjPrev = b m ∧
    st.c1 = (evalRowUnskewed F row b a0 seed0 c1_0 (m + 1)).2 ∧
    st.outArr = (evalRowUnskewed F midArr b a1 seed1 c2_0 m).1 ∧
    st.c2 = (evalRowUnskewed F midArr b a1 seed1 c2_0 m).2 := by
  induction m with
  | zero =>
    have h0 := evalRowUnskewed_mono_prefix F row b a0 seed0 c1_0 1 n 0 hmn (by omega)
    have h1 := evalRowUnskewed_mono_prefix F row b a0 seed0 c1_0 1 n 1 hmn (by omega)
    simp only [skewMainLoop, skewPrologue, evalRowUnskewed, updateArr, h0, h1]
    simp
  | succ k ih =>
    have hk : k + 1 ≤ n := by omega
    rcases ih hk with ⟨hm0, hm1, hd1, hbj, hc1, hout, hc2⟩
    have hMidNext :=
      evalRowUnskewed_mono_prefix F row b a0 seed0 c1_0 (k + 2) n (k + 2) hmn (Nat.le_refl _)
    simp only [skewMainLoop, skewMainStep]
    refine ⟨hm1, ?_, trivial, trivial, ?_, ?_, ?_⟩
    · rw [hMidNext]
      simp [evalRowUnskewed, updateArr, hd1, hc1]
    · simp [evalRowUnskewed, hd1, hc1]
    · simp [evalRowUnskewed, hm0, hm1, hbj, hout, hc2]
    · simp [evalRowUnskewed, hm0, hm1, hbj, hc2]

/-- Theorem 6: Exact recurrence equivalence between unskewed row-by-row memory execution
    and 2x-skewed virtual shift-register execution (`mid0`/`mid1`) for every `n ≥ 2`. -/
theorem skew_2x_exact_recurrence_equiv {σ : Type}
    (F : Int → Int → Int → Int → σ → Int × σ)
    (row b : Nat → Int) (a0 a1 seed0 seed1 : Int) (c1_0 c2_0 : σ) (n : Nat)
    (hn : 2 ≤ n) :
    eval2dSkewed F row b a0 a1 seed0 seed1 c1_0 c2_0 n =
    evalTwoRowsUnskewed F row b a0 a1 seed0 seed1 c1_0 c2_0 n := by
  cases n with
  | zero => omega
  | succ k =>
    have hInv := skew_loop_invariant F row b a0 a1 seed0 seed1 c1_0 c2_0 (k + 1) k (Nat.le_refl _)
    rcases hInv with ⟨hm0, hm1, _, hbj, _, hout, hc2⟩
    simp only [eval2dSkewed, evalTwoRowsUnskewed, Nat.add_sub_cancel]
    simp only [evalRowUnskewed, hm0, hm1, hbj, hout, hc2]

/--
info: 'ZedVerify.FastLoop2dHeaderShift.skew_2x_exact_recurrence_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.skew_2x_exact_recurrence_equiv

/-- Levenshtein edit-distance DP step (`carried_is_push_elem = true`). -/
def levStep (diag0 diag1 bj aRow left : Int) : Int × Int :=
  let cost : Int := if aRow == bj then 0 else 1
  let v := min (min (diag1 + 1) (left + 1)) (diag0 + cost)
  (v, v)

/-- Theorem 7: Concrete Levenshtein corollary — 2x-skewed virtual shift-register execution
    matches unskewed row-by-row Levenshtein DP identically for all `n ≥ 2`. -/
theorem skew_2x_levenshtein_equiv
    (row b : Nat → Int) (a0 a1 seed0 seed1 : Int) (n : Nat) (hn : 2 ≤ n) :
    eval2dSkewed levStep row b a0 a1 seed0 seed1 seed0 seed1 n =
    evalTwoRowsUnskewed levStep row b a0 a1 seed0 seed1 seed0 seed1 n :=
  skew_2x_exact_recurrence_equiv levStep row b a0 a1 seed0 seed1 seed0 seed1 n hn

/--
info: 'ZedVerify.FastLoop2dHeaderShift.skew_2x_levenshtein_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.skew_2x_levenshtein_equiv

/-! ## Section 4: `ssa_slp` Virtual-Row Exclusion Guard & Stale-Row Counterexample -/

/-- Models the SLP memory-candidate exclusion guard formerly named collect_cg_mem_cands in `zed/selfhost/codegen/ssa_slp/mem.zed`. -/
def slpMemAllowed (regCrypto : Bool) (shiftReads : List ((Nat × Int) × Int)) : Bool :=
  !regCrypto && shiftReads.isEmpty

/-- Active source selected for an adjacent `(row[j], row[j+1])` read pair. -/
inductive RowReadSource where
  | virtualShiftReg
  | memorySlp128
  deriving DecidableEq, Repr

/-- Dispatches a row pair read: memory SLP is permitted only when `slpMemAllowed = true`. -/
def dispatchRowPairRead (regCrypto : Bool) (shiftReads : List ((Nat × Int) × Int)) :
    RowReadSource :=
  if slpMemAllowed regCrypto shiftReads then .memorySlp128 else .virtualShiftReg

/-- Theorem 8: Whenever `shift_reads` is non-empty (every 1D shift loop and every 2D
    skewed pass), `ssa_slp` emits zero memory SLP candidates and reads stay on virtual
    shift registers (`ShiftReadAction::UseCarried`). -/
theorem slp_guard_blocks_when_shift_reads_nonempty
    (regCrypto : Bool) (hd : (Nat × Int) × Int) (tl : List ((Nat × Int) × Int)) :
    slpMemAllowed regCrypto (hd :: tl) = false ∧
    dispatchRowPairRead regCrypto (hd :: tl) = .virtualShiftReg := by
  cases regCrypto <;> simp [slpMemAllowed, dispatchRowPairRead]

/--
info: 'ZedVerify.FastLoop2dHeaderShift.slp_guard_blocks_when_shift_reads_nonempty' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.slp_guard_blocks_when_shift_reads_nonempty

/-- Theorem 9: Inside `@cryptosafe` (`regCrypto = true`), `ssa_slp` memory vectorization
    is unconditionally disabled regardless of `shift_reads`. -/
theorem slp_guard_blocks_cryptosafe (shiftReads : List ((Nat × Int) × Int)) :
    slpMemAllowed true shiftReads = false := by
  simp [slpMemAllowed]

/--
info: 'ZedVerify.FastLoop2dHeaderShift.slp_guard_blocks_cryptosafe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.slp_guard_blocks_cryptosafe

/-- Theorem 10 (Negative Control 3 — Stale-Row 128-bit Memory SLP Counterexample):
    If `ssa_slp` drops the `!shift_reads.is_empty()` guard during Pass 2 (row `i + 1`)
    and reloads `row_ptr[0..2]` via 128-bit memory SLP while `row_ptr` still holds stale
    row `i - 1 = [0, 1, 2]` (instead of virtual row `i` registers `mid0 = 1, mid1 = 1`),
    the resulting Levenshtein cell `out[1]` is `1` instead of the true value `2`. -/
theorem neg_slp_stale_row_reload_wrong_result :
    let staleRow : Nat → Int := fun j => (j : Int)
    let b : Nat → Int := fun _ => 2
    let (a0, a1, seed0, seed1) : Int × Int × Int × Int := (1, 1, 1, 2)
    let expectedOut1 := (evalTwoRowsUnskewed levStep staleRow b a0 a1 seed0 seed1 seed0 seed1 2).1 1
    let guardedOut1 := (eval2dSkewed levStep staleRow b a0 a1 seed0 seed1 seed0 seed1 2).1 1
    let unguardedSlpOut1 := (levStep (staleRow 0) (staleRow 1) (b 0) a1 seed1).1
    expectedOut1 = 2 ∧ guardedOut1 = 2 ∧ unguardedSlpOut1 = 1 ∧ unguardedSlpOut1 ≠ expectedOut1 := by
  decide

/--
info: 'ZedVerify.FastLoop2dHeaderShift.neg_slp_stale_row_reload_wrong_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.neg_slp_stale_row_reload_wrong_result

/-! ## Section 5: Additional Precondition Negative Controls (`can_skew_2x` & Bounds) -/

/-- Theorem 11 (Negative Control 4 — `can_skew_2x` IV-Use Guard):
    `emit_skew_main_step` passes `j` (not `j - 1`) as `inner_iv_pvid` to Pass 2, relying
    on `inner_iv_only_used_for_indexing_and_step`. If the inner body uses `iv` directly
    in arithmetic (`mid[j] + iv`), Pass 2 at `j = 1` computes `mid[0] + 1` instead of
    unskewed `mid[0] + 0`, producing a wrong result. -/
theorem neg_iv_arithmetic_breaks_skew :
    let mid0 : Int := 10
    let unskewedAt0 := mid0 + (0 : Int)
    let skewedPass2AtJ1 := mid0 + (1 : Int)
    skewedPass2AtJ1 ≠ unskewedAt0 := by
  decide

/--
info: 'ZedVerify.FastLoop2dHeaderShift.neg_iv_arithmetic_breaks_skew' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.neg_iv_arithmetic_breaks_skew

/-- Theorem 12 (Negative Control 5 — `inner_excl >= 2` Bounds Precondition):
    `emit_2d_skewed_pair` requires `inner_excl >= 2` because `skew_hdr` at `j = 1`
    unconditionally preloads `row[j + 1] = row[2]`. When `inner_excl = 1` (row length `2`),
    entering `skew_hdr` reads index `2 ≥ 2` (out of bounds). -/
theorem neg_bounds_inner_excl_lt_2 :
    let innerExcl := 1
    let rowLen := innerExcl + 1
    let hdrPreloadIdx := 1 + 1
    ¬ (hdrPreloadIdx < rowLen) := by
  decide

/--
info: 'ZedVerify.FastLoop2dHeaderShift.neg_bounds_inner_excl_lt_2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FastLoop2dHeaderShift.neg_bounds_inner_excl_lt_2

end ZedVerify.FastLoop2dHeaderShift
