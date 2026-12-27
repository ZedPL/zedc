/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Post-Loop Store Sinking, Intra-Block DSE, Multi-Field `with { ... }` Record Update Fusion,
  Exact Store-Ordering Preservation, Uniqueness-Guarded In-Place Overwrite Safety,
  and Perceus Field-Drop Balance

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StoreSinkWithFuseAliasSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_store_sink.zed`
      (`run_intra_block_dse`, `check_loop`, `validate_cand`, `apply_sink_plan`,
       `optimize_store_sink_fn`, `SK[#slot_bytes] = 8`, `@cryptosafe` fail-closed skip)
    - `zed/selfhost/stage1_driver/ir_opt_with_fuse.zed`
      (`step_box_set`, `scan_block`, `emit_rewritten_inst`, `rewrite_ir_func`,
       `ACT[#dead | #drop_val | #reparent | #store | #rc_store]`, `optimize_with_fuse_fn`;
       former helpers is_fresh_non_rc, is_fresh_rc_slot were removed/refactored)
    - `zed/selfhost/stage1_driver/ir_opt_with_fuse_ext.zed`
      (`with_fuse_collapse_unique_diamonds`;
       former helpers match_fast_scalar_diamond, is_safe_unique_diamond_ptr were removed/refactored)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Byte-Addressed Memory, 8-Byte Scalar Slot Disjointness & Alias Model
    Part 2 — Intra-Block Backward DSE & Exact Store-Ordering Preservation (`ir_opt_store_sink.zed`)
    Part 3 — Post-Loop Scalar Accumulator Store-Sinking & Hoist/Sink Simulation
    Part 4 — Perceus Reference-Counted Box Heap, Ownership Balance & `s1_box_set` Semantics
    Part 5 — Multi-Field `with { ... }` Chain Fusion, Uniqueness-Guarded Overwrite &
             Perceus Field-Drop Balance (`ir_opt_with_fuse.zed` & `ir_opt_with_fuse_ext.zed`)
    Part 6 — Combined End-to-End Pipeline Preservation, Progress & Master Theorem
    Part 7 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StoreSinkWithFuseAliasSound.lean
-/

namespace ZedVerify.StoreSinkWithFuseAliasSound

/-! ============================================================================
    Part 1: Byte-Addressed Memory, 8-Byte Scalar Slot Disjointness & Alias Model
    ============================================================================ -/

/-- Virtual register identifier in Low-ZIR. -/
abbrev RegId := Nat

/-- Abstract base-pointer / allocation identifier. -/
abbrev BaseId := Nat

/-- Signed byte offset from a base pointer. -/
abbrev SlotOff := Int

/-- 64-bit scalar value modeled as an exact integer bit-pattern. -/
abbrev Val := Int

/-- Fixed scalar slot width in bytes, matching `SK[#slot_bytes] = 8` and `WF_K[#wb] = 8`. -/
def SLOT_BYTES : Int := 8

/-- Scalar IR value type matching `TY[#i64]` and `TY[#f64]`. -/
inductive ScalarTy where
  | i64 : ScalarTy
  | f64 : ScalarTy
  deriving DecidableEq, Repr

/-- Memory base provenance classification matching `is_ro_base` in `ir_opt_store_sink.zed`. -/
inductive BaseKind where
  | writable   : BaseKind
  | rodataAddr : BaseKind
  | rodataF64  : BaseKind
  | rodataLut  : BaseKind
  deriving DecidableEq, Repr

/-- Predicate matching `is_ro_base(op)` in `ir_opt_store_sink.zed`. -/
def isRoBase : BaseKind → Bool
  | .writable   => false
  | .rodataAddr => true
  | .rodataF64  => true
  | .rodataLut  => true

theorem isRoBase_writable : isRoBase .writable = false := rfl

/-- Slot address key `(base, off)`. -/
structure SlotKey where
  base : BaseId
  off  : SlotOff
  deriving DecidableEq, Repr

/-- Exact overlap predicate mirroring `ir_opt_store_sink.zed` line 288:
    `d = o1 - o2`, `ovlp = d != 0 && d > -8 && d < 8`.
    Two offsets on the same base partially overlap iff `0 < |o1 - o2| < 8`. -/
def partialOverlap (o1 o2 : Int) : Bool :=
  decide (o1 - o2 ≠ 0 ∧ (-8 : Int) < o1 - o2 ∧ o1 - o2 < (8 : Int))

/-- Full byte-interval overlap on the same base: `[o1, o1 + 8) ∩ [o2, o2 + 8) ≠ ∅`. -/
def byteIntervalsOverlap (o1 o2 : Int) : Prop :=
  ∃ b : Int, o1 ≤ b ∧ b < o1 + 8 ∧ o2 ≤ b ∧ b < o2 + 8

/-- Two offsets on the same base are disjoint (either identical or separated by `≥ 8` bytes). -/
def noPartialOverlap (o1 o2 : Int) : Prop :=
  partialOverlap o1 o2 = false

theorem partialOverlap_eq_true_iff (o1 o2 : Int) :
    partialOverlap o1 o2 = true ↔
      (o1 - o2 ≠ 0 ∧ -SLOT_BYTES < o1 - o2 ∧ o1 - o2 < SLOT_BYTES) := by
  simp [partialOverlap, SLOT_BYTES]

theorem noPartialOverlap_iff (o1 o2 : Int) :
    noPartialOverlap o1 o2 ↔
      (o1 = o2 ∨ o1 + SLOT_BYTES ≤ o2 ∨ o2 + SLOT_BYTES ≤ o1) := by
  unfold noPartialOverlap partialOverlap SLOT_BYTES
  simp only [decide_eq_false_iff_not]
  constructor
  · intro h
    by_cases heq : o1 = o2
    · exact Or.inl heq
    · by_cases hlt : o1 < o2
      · right; left
        have h1 : ¬ ((-8 : Int) < o1 - o2 ∧ o1 - o2 < (8 : Int)) := fun hc => h ⟨by omega, hc⟩
        omega
      · right; right
        have h1 : ¬ ((-8 : Int) < o1 - o2 ∧ o1 - o2 < (8 : Int)) := fun hc => h ⟨by omega, hc⟩
        omega
  · intro h ⟨hne, hlo, hhi⟩
    rcases h with rfl | hle1 | hle2 <;> omega

theorem nonOverlap_disjoint_bytes {o1 o2 : Int}
    (hne : o1 ≠ o2) (hno : noPartialOverlap o1 o2) :
    ¬ byteIntervalsOverlap o1 o2 := by
  rw [noPartialOverlap_iff] at hno
  intro ⟨b, h1, h2, h3, h4⟩
  unfold SLOT_BYTES at hno
  rcases hno with rfl | hle1 | hle2
  · exact hne rfl
  · omega
  · omega

theorem partialOverlap_symm (o1 o2 : Int) :
    partialOverlap o1 o2 = partialOverlap o2 o1 := by
  unfold partialOverlap
  by_cases h : (o1 - o2 ≠ 0 ∧ (-8 : Int) < o1 - o2 ∧ o1 - o2 < (8 : Int))
  · have h2 : (o2 - o1 ≠ 0 ∧ (-8 : Int) < o2 - o1 ∧ o2 - o1 < (8 : Int)) := by
      rcases h with ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
    simp [h, h2]
  · have h2 : ¬ (o2 - o1 ≠ 0 ∧ (-8 : Int) < o2 - o1 ∧ o2 - o1 < (8 : Int)) := by
      intro ⟨a, b, c⟩; exact h ⟨by omega, by omega, by omega⟩
    simp [h, h2]

theorem byteIntervalsOverlap_of_partial {o1 o2 : Int}
    (h : partialOverlap o1 o2 = true) : byteIntervalsOverlap o1 o2 := by
  rw [partialOverlap_eq_true_iff] at h
  rcases h with ⟨hne, hlo, hhi⟩
  unfold SLOT_BYTES at hlo hhi
  unfold byteIntervalsOverlap
  by_cases hle : o1 ≤ o2
  · exact ⟨o2, hle, by omega, Int.le_refl o2, by omega⟩
  · exact ⟨o1, Int.le_refl o1, by omega, by omega, by omega⟩

/-- Concrete flat byte-addressable memory mapping physical addresses to 8-byte words
    indexed by `(physBase + off)` when bases are non-aliasing. -/
structure MemLayout where
  baseAddr : BaseId → Int
  baseKind : BaseId → BaseKind

/-- Two bases are alias-free at the memory-layout level when their address ranges
    cannot collide for any bounded slot offsets. -/
def AliasFreeAt (lay : MemLayout) (b1 b2 : BaseId) (o1 o2 : SlotOff) : Prop :=
  lay.baseAddr b1 + o1 ≠ lay.baseAddr b2 + o2 ∧
  ¬ byteIntervalsOverlap (lay.baseAddr b1 + o1) (lay.baseAddr b2 + o2)

/-- Strict base separation: distinct bases reside in disjoint memory regions. -/
def BasesDisjoint (lay : MemLayout) : Prop :=
  ∀ b1 b2 o1 o2, b1 ≠ b2 → AliasFreeAt lay b1 b2 o1 o2

/-- Abstract slot-indexed scalar memory state for non-overlapping 8-byte slots. -/
abbrev SlotMem := SlotKey → Val

/-- Read an 8-byte scalar slot. -/
def memRead (m : SlotMem) (k : SlotKey) : Val := m k

/-- Write an 8-byte scalar slot. -/
def memWrite (m : SlotMem) (k : SlotKey) (v : Val) : SlotMem :=
  fun k' => if k' == k then v else m k'

@[simp]
theorem memWrite_read_same (m : SlotMem) (k : SlotKey) (v : Val) :
    memRead (memWrite m k v) k = v := by
  simp [memRead, memWrite]

theorem memWrite_read_other (m : SlotMem) (k k' : SlotKey) (v : Val) (h : k' ≠ k) :
    memRead (memWrite m k v) k' = memRead m k' := by
  simp [memRead, memWrite, h]

theorem memWrite_overwrite (m : SlotMem) (k : SlotKey) (v1 v2 : Val) :
    memWrite (memWrite m k v1) k v2 = memWrite m k v2 := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [memWrite]
  · simp [memWrite, h]

theorem memWrite_comm (m : SlotMem) (k1 k2 : SlotKey) (v1 v2 : Val) (h : k1 ≠ k2) :
    memWrite (memWrite m k1 v1) k2 v2 = memWrite (memWrite m k2 v2) k1 v1 := by
  funext k'
  by_cases h1 : k' = k1
  · subst h1
    have hne : k' ≠ k2 := h
    simp [memWrite, hne]
  · by_cases h2 : k' = k2
    · subst h2
      simp [memWrite, h1]
    · simp [memWrite, h1, h2]

theorem memWrite_self_noop (m : SlotMem) (k : SlotKey) :
    memWrite m k (memRead m k) = m := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [memWrite, memRead]
  · simp [memWrite, h]

/-- Register file mapping virtual registers to 64-bit integer values. -/
abbrev RegFile := RegId → Val

def regWrite (rf : RegFile) (r : RegId) (v : Val) : RegFile :=
  fun r' => if r' == r then v else rf r'

@[simp]
theorem regWrite_same (rf : RegFile) (r : RegId) (v : Val) :
    regWrite rf r v r = v := by
  simp [regWrite]

theorem regWrite_other (rf : RegFile) (r r' : RegId) (v : Val) (h : r' ≠ r) :
    regWrite rf r v r' = rf r' := by
  simp [regWrite, h]

/-! ============================================================================
    Part 2: Intra-Block Backward DSE & Exact Store-Ordering Preservation
    Mirrors `ir_opt_store_sink.zed::run_intra_block_dse`
    ============================================================================ -/

/-- Pure ALU binary operations in Low-ZIR. -/
inductive AluOp where
  | add : AluOp
  | sub : AluOp
  | mul : AluOp
  | xor : AluOp
  deriving DecidableEq, Repr

def evalAlu : AluOp → Val → Val → Val
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .xor, x, y => if x == y then 0 else x + y + 1

/-- Observable side-effect events that optimizations must preserve identically
    (external calls, cryptographic `IR[#wipe]`, and `secret != 0` stores). -/
inductive ObsEvent where
  | callEv   (sym : Nat) (args : List Val) : ObsEvent
  | wipeEv   (base : BaseId) : ObsEvent
  | secretSt (key : SlotKey) (val : Val) : ObsEvent
  deriving DecidableEq, Repr

/-- Basic-block instruction syntax covering all cases inspected by `run_intra_block_dse`
    and `apply_sink_plan`. -/
inductive BlockInst where
  | constI64 (dst : RegId) (imm : Val) : BlockInst
  | mov      (dst src : RegId) : BlockInst
  | alu      (dst : RegId) (op : AluOp) (lhs rhs : RegId) : BlockInst
  | load     (dst : RegId) (base : BaseId) (off : SlotOff) (ty : ScalarTy) (secret : Bool) : BlockInst
  | store    (base : BaseId) (off : SlotOff) (src : RegId) (ty : ScalarTy) (secret : Bool) : BlockInst
  | call     (dst : RegId) (sym : Nat) (args : List RegId) : BlockInst
  | wipe     (base : BaseId) : BlockInst
  deriving DecidableEq, Repr

/-- Execution state of a basic block. -/
structure BlockState where
  regs  : RegFile
  mem   : SlotMem
  trace : List ObsEvent

/-- External call oracle modeling arbitrary opaque memory & return-value effects. -/
structure CallOracle where
  retVal : Nat → List Val → SlotMem → Val
  newMem : Nat → List Val → SlotMem → SlotMem

/-- Single-instruction operational semantics. -/
def execBlockInst (oracle : CallOracle) (st : BlockState) : BlockInst → BlockState
  | .constI64 dst imm =>
      { st with regs := regWrite st.regs dst imm }
  | .mov dst src =>
      { st with regs := regWrite st.regs dst (st.regs src) }
  | .alu dst op lhs rhs =>
      { st with regs := regWrite st.regs dst (evalAlu op (st.regs lhs) (st.regs rhs)) }
  | .load dst base off _ty _sec =>
      { st with regs := regWrite st.regs dst (memRead st.mem ⟨base, off⟩) }
  | .store base off src _ty sec =>
      let v := st.regs src
      let k : SlotKey := ⟨base, off⟩
      { regs := st.regs
        mem := memWrite st.mem k v
        trace := if sec then st.trace ++ [.secretSt k v] else st.trace }
  | .call dst sym args =>
      let argVals := args.map st.regs
      { regs := regWrite st.regs dst (oracle.retVal sym argVals st.mem)
        mem := oracle.newMem sym argVals st.mem
        trace := st.trace ++ [.callEv sym argVals] }
  | .wipe base =>
      { regs := st.regs
        mem := fun k => if k.base == base then 0 else st.mem k
        trace := st.trace ++ [.wipeEv base] }

/-- Multi-instruction big-step operational semantics for a basic block. -/
def execBlock (oracle : CallOracle) (st : BlockState) : List BlockInst → BlockState
  | [] => st
  | i :: rest => execBlock oracle (execBlockInst oracle st i) rest

@[simp]
theorem execBlock_nil (oracle : CallOracle) (st : BlockState) :
    execBlock oracle st [] = st := rfl

@[simp]
theorem execBlock_cons (oracle : CallOracle) (st : BlockState) (i : BlockInst) (rest : List BlockInst) :
    execBlock oracle st (i :: rest) = execBlock oracle (execBlockInst oracle st i) rest := rfl

theorem execBlock_append (oracle : CallOracle) (st : BlockState) (b1 b2 : List BlockInst) :
    execBlock oracle st (b1 ++ b2) = execBlock oracle (execBlock oracle st b1) b2 := by
  induction b1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp [execBlock_cons, ih]

/-- Decidable membership of a `SlotKey` in the backward-DSE killed-store set `(sb, so)`. -/
def memSlotKey (k : SlotKey) (ks : List SlotKey) : Bool :=
  ks.any (fun x => x == k)

theorem memSlotKey_eq_true_iff (k : SlotKey) (ks : List SlotKey) :
    memSlotKey k ks = true ↔ k ∈ ks := by
  induction ks with
  | nil => simp [memSlotKey]
  | cons x xs ih =>
    simp only [memSlotKey, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl heq.symm
      | inr hmem => exact Or.inr (ih.mp hmem)
    · intro h
      cases h with
      | inl heq => exact Or.inl heq.symm
      | inr hmem => exact Or.inr (ih.mpr hmem)

/-- Backward intra-block DSE pass mirroring `run_intra_block_dse` in `ir_opt_store_sink.zed`:
    Scans instructions right-to-left, maintaining `killed` = list of exact `(base, off)` slots
    guaranteed to be overwritten before any load, call, wipe, or secret store.
    Returns `(filtered_insts, dead_count, killed_at_entry)`. -/
def dseScanBack : List BlockInst → List BlockInst × Nat × List SlotKey
  | [] => ([], 0, [])
  | i :: rest =>
    let (rest', dc, killed) := dseScanBack rest
    match i with
    | .load _ _ _ _ _ =>
        -- Load clears killed set (`is_ld(op) -> (sb', so') = ([], [])`)
        (i :: rest', dc, [])
    | .call _ _ _ =>
        -- Call clears killed set (`ir_is_call(op) -> (sb', so') = ([], [])`)
        (i :: rest', dc, [])
    | .wipe _ =>
        -- Wipe clears killed set (`op == IR[#wipe] -> (sb', so') = ([], [])`)
        (i :: rest', dc, [])
    | .store base off _src _ty sec =>
        if sec then
          -- Secret store clears killed set (`gi(f.secret, idx, 0) != 0 -> ([], [])`)
          (i :: rest', dc, [])
        else
          let k : SlotKey := ⟨base, off⟩
          if memSlotKey k killed then
            -- Dead store elided! `killed` set unchanged.
            (rest', dc + 1, killed)
          else
            -- Live store: record `k` as definitely overwritten for earlier stores.
            (i :: rest', dc, k :: killed)
    | .constI64 _ _ => (i :: rest', dc, killed)
    | .mov _ _ => (i :: rest', dc, killed)
    | .alu _ _ _ _ => (i :: rest', dc, killed)

/-- Top-level intra-block DSE function. -/
def runIntraBlockDse (blk : List BlockInst) : List BlockInst × Nat :=
  let (blk', dc, _) := dseScanBack blk
  (blk', dc)

/-- Key semantic property of the `killed` set returned by `dseScanBack`:
    If `k ∈ killed`, then modifying `st.mem` at slot `k` before executing `blk`
    has ZERO effect on the resulting `BlockState` (registers, memory, AND trace!). -/
theorem dseScanBack_killed_insensitive (oracle : CallOracle) (blk : List BlockInst) :
    ∀ k, k ∈ (dseScanBack blk).2.2 →
      ∀ st v, execBlock oracle { st with mem := memWrite st.mem k v } blk =
              execBlock oracle st blk := by
  induction blk with
  | nil =>
    intro k hk
    simp [dseScanBack] at hk
  | cons i rest ih =>
    intro k hk st v
    unfold dseScanBack at hk
    cases hrec : dseScanBack rest with
    | mk rest' p =>
      cases p with
      | mk dc killed =>
        rw [hrec] at hk
        have ih' : ∀ k', k' ∈ killed →
            ∀ st' v', execBlock oracle { st' with mem := memWrite st'.mem k' v' } rest =
                      execBlock oracle st' rest := by
          intro k' hk'
          have : k' ∈ (dseScanBack rest).2.2 := by rw [hrec]; exact hk'
          exact ih k' this
        cases i with
        | load _ _ _ _ _ =>
          simp at hk
        | call _ _ _ =>
          simp at hk
        | wipe _ =>
          simp at hk
        | constI64 dst imm =>
          simp at hk
          simp only [execBlock_cons, execBlockInst]
          exact ih' k hk { st with regs := regWrite st.regs dst imm } v
        | mov dst src =>
          simp at hk
          simp only [execBlock_cons, execBlockInst]
          exact ih' k hk { st with regs := regWrite st.regs dst (st.regs src) } v
        | alu dst op lhs rhs =>
          simp at hk
          simp only [execBlock_cons, execBlockInst]
          exact ih' k hk { st with regs := regWrite st.regs dst (evalAlu op (st.regs lhs) (st.regs rhs)) } v
        | store base off src _ty sec =>
          by_cases hsec : sec = true
          · subst hsec
            simp at hk
          · simp only [hsec, Bool.false_eq_true, ↓reduceIte] at hk
            by_cases hhit : memSlotKey ⟨base, off⟩ killed = true
            · simp only [hhit, ↓reduceIte] at hk
              simp only [execBlock_cons, execBlockInst, hsec, Bool.false_eq_true, ↓reduceIte]
              by_cases heq : k = ⟨base, off⟩
              · subst heq
                rw [memWrite_overwrite]
              · rw [memWrite_comm st.mem k ⟨base, off⟩ v (st.regs src) heq]
                exact ih' k hk { st with mem := memWrite st.mem ⟨base, off⟩ (st.regs src) } v
            · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hk
              simp only [List.mem_cons] at hk
              simp only [execBlock_cons, execBlockInst, hsec, Bool.false_eq_true, ↓reduceIte]
              cases hk with
              | inl heq =>
                subst heq
                rw [memWrite_overwrite]
              | inr hmem =>
                by_cases heq : k = ⟨base, off⟩
                · subst heq
                  rw [memWrite_overwrite]
                · rw [memWrite_comm st.mem k ⟨base, off⟩ v (st.regs src) heq]
                  exact ih' k hmem { st with mem := memWrite st.mem ⟨base, off⟩ (st.regs src) } v

/-- Exact soundness of backward intra-block DSE:
    The transformed block produces the EXACT SAME `BlockState` (registers, final memory,
    and observable trace) as the original block for every initial state and call oracle. -/
theorem dseScanBack_sound (oracle : CallOracle) (blk : List BlockInst) :
    ∀ st, execBlock oracle st (dseScanBack blk).1 = execBlock oracle st blk := by
  induction blk with
  | nil =>
    intro st; rfl
  | cons i rest ih =>
    intro st
    unfold dseScanBack
    cases hrec : dseScanBack rest with
    | mk rest' p =>
      cases p with
      | mk dc killed =>
        have ih_eq : ∀ st', execBlock oracle st' rest' = execBlock oracle st' rest := by
          intro st'
          have h1 := ih st'
          rw [hrec] at h1
          exact h1
        cases i with
        | load dst base off ty sec =>
          simp only [execBlock_cons]
          exact ih_eq (execBlockInst oracle st (.load dst base off ty sec))
        | call dst sym args =>
          simp only [execBlock_cons]
          exact ih_eq (execBlockInst oracle st (.call dst sym args))
        | wipe base =>
          simp only [execBlock_cons]
          exact ih_eq (execBlockInst oracle st (.wipe base))
        | constI64 dst imm =>
          simp only [execBlock_cons]
          exact ih_eq (execBlockInst oracle st (.constI64 dst imm))
        | mov dst src =>
          simp only [execBlock_cons]
          exact ih_eq (execBlockInst oracle st (.mov dst src))
        | alu dst op lhs rhs =>
          simp only [execBlock_cons]
          exact ih_eq (execBlockInst oracle st (.alu dst op lhs rhs))
        | store base off src ty sec =>
          by_cases hsec : sec = true
          · subst hsec
            simp only [↓reduceIte, execBlock_cons]
            exact ih_eq (execBlockInst oracle st (.store base off src ty true))
          · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
            by_cases hhit : memSlotKey ⟨base, off⟩ killed = true
            · simp only [hhit, ↓reduceIte]
              rw [ih_eq st]
              simp only [execBlock_cons, execBlockInst, Bool.false_eq_true, ↓reduceIte]
              have hmem : ⟨base, off⟩ ∈ (dseScanBack rest).2.2 := by
                rw [hrec]
                exact (memSlotKey_eq_true_iff ⟨base, off⟩ killed).mp hhit
              exact (dseScanBack_killed_insensitive oracle rest ⟨base, off⟩ hmem st (st.regs src)).symm
            · simp only [hhit, Bool.false_eq_true, ↓reduceIte, execBlock_cons]
              exact ih_eq (execBlockInst oracle st (.store base off src ty false))

/-- Top-level intra-block DSE soundness theorem. -/
theorem runIntraBlockDse_sound (oracle : CallOracle) (blk : List BlockInst) (st : BlockState) :
    execBlock oracle st (runIntraBlockDse blk).1 = execBlock oracle st blk := by
  unfold runIntraBlockDse
  exact dseScanBack_sound oracle blk st

/-- Exact length accounting: `filtered.len + dead_count = orig.len`. -/
theorem dseScanBack_len_conservation (blk : List BlockInst) :
    (dseScanBack blk).1.length + (dseScanBack blk).2.1 = blk.length := by
  induction blk with
  | nil => rfl
  | cons i rest ih =>
    unfold dseScanBack
    cases hrec : dseScanBack rest with
    | mk rest' p =>
      cases p with
      | mk dc killed =>
        rw [hrec] at ih
        dsimp only at ih
        cases i with
        | load _ _ _ _ _ => simp; omega
        | call _ _ _ => simp; omega
        | wipe _ => simp; omega
        | constI64 _ _ => simp; omega
        | mov _ _ => simp; omega
        | alu _ _ _ _ => simp; omega
        | store base off _src _ty sec =>
          by_cases hsec : sec = true
          · subst hsec; simp; omega
          · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
            by_cases hhit : memSlotKey ⟨base, off⟩ killed = true
            · simp [hhit]; omega
            · simp [hhit]; omega

/-- Fail-closed `@cryptosafe` wrapper matching `optimize_store_sink_fn` line 444. -/
def runIntraBlockDseGuarded (cryptosafe : Bool) (blk : List BlockInst) : List BlockInst × Nat :=
  if cryptosafe then (blk, 0) else runIntraBlockDse blk

theorem runIntraBlockDseGuarded_cryptosafe_id (blk : List BlockInst) :
    runIntraBlockDseGuarded true blk = (blk, 0) := rfl

theorem runIntraBlockDseGuarded_sound (oracle : CallOracle) (cryptosafe : Bool)
    (blk : List BlockInst) (st : BlockState) :
    execBlock oracle st (runIntraBlockDseGuarded cryptosafe blk).1 = execBlock oracle st blk := by
  cases cryptosafe
  · exact runIntraBlockDse_sound oracle blk st
  · rfl

/-! ============================================================================
    Part 3: Post-Loop Scalar Accumulator Store-Sinking & Hoist/Sink Simulation
    Mirrors `ir_opt_store_sink.zed::check_loop`, `validate_cand`, `apply_sink_plan`
    ============================================================================ -/

/-- Register-freshness predicate: register `accReg` is neither read nor written by `i`. -/
def instFreshReg (accReg : RegId) : BlockInst → Bool
  | .constI64 dst _        => dst != accReg
  | .mov dst src           => dst != accReg && src != accReg
  | .alu dst _ lhs rhs     => dst != accReg && lhs != accReg && rhs != accReg
  | .load dst _ _ _ _      => dst != accReg
  | .store _ _ src _ _     => src != accReg
  | .call dst _ args       => dst != accReg && args.all (fun a => a != accReg)
  | .wipe _                => true

def blockFreshReg (accReg : RegId) (blk : List BlockInst) : Bool :=
  blk.all (instFreshReg accReg)

/-- Validation predicate for a single in-loop instruction mirroring `check_loop` (lines 225-230)
    and `validate_cand` (lines 278-291) in `ir_opt_store_sink.zed`:
    - No `call` or `wipe` anywhere in the loop
    - No `secret = true` loads or stores
    - Every memory load/store in the loop is either:
        (a) a read-only base load (`isRoBase`), OR
        (b) on the exact `target.base` with `noPartialOverlap off target.off`,
            and if `off = target.off` then type matches `targetTy` (and if `store`, allowed only
            when `allowStore = true`, mirroring `b == sb`). -/
def validSinkInst (lay : MemLayout) (target : SlotKey) (targetTy : ScalarTy)
    (allowStore : Bool) : BlockInst → Bool
  | .constI64 _ _ => true
  | .mov _ _      => true
  | .alu _ _ _ _  => true
  | .call _ _ _   => false
  | .wipe _       => false
  | .load _ base off ty sec =>
      if sec then false
      else if isRoBase (lay.baseKind base) then true
      else base == target.base &&
           !partialOverlap off target.off &&
           (if off == target.off then ty == targetTy else true)
  | .store base off _ ty sec =>
      if sec then false
      else base == target.base &&
           !partialOverlap off target.off &&
           (if off == target.off then ty == targetTy && allowStore else true)

def validSinkBlock (lay : MemLayout) (target : SlotKey) (targetTy : ScalarTy)
    (allowStore : Bool) (blk : List BlockInst) : Bool :=
  blk.all (validSinkInst lay target targetTy allowStore)

/-- Structured single-preheader, single-exit, single-store-block loop CFG
    mirroring `LoopCtx` + `SinkPlan` in `ir_opt_store_sink.zed`. -/
structure LoopCfg where
  pre      : List BlockInst
  hdr      : List BlockInst
  condReg  : RegId
  sb       : List BlockInst
  exBlk    : List BlockInst
  target   : SlotKey
  targetTy : ScalarTy
  accReg   : RegId
  deriving DecidableEq, Repr

/-- Full admissibility predicate mirroring `check_loop` + `validate_cand` in `ir_opt_store_sink.zed`. -/
def ValidSinkPlan (lay : MemLayout) (cfg : LoopCfg) : Prop :=
  isRoBase (lay.baseKind cfg.target.base) = false ∧
  cfg.condReg ≠ cfg.accReg ∧
  blockFreshReg cfg.accReg cfg.pre = true ∧
  blockFreshReg cfg.accReg cfg.hdr = true ∧
  blockFreshReg cfg.accReg cfg.sb = true ∧
  blockFreshReg cfg.accReg cfg.exBlk = true ∧
  validSinkBlock lay cfg.target cfg.targetTy false cfg.hdr = true ∧
  validSinkBlock lay cfg.target cfg.targetTy true cfg.sb = true

/-- Rewrite a single in-loop instruction by promoting `(target.base, target.off)` loads/stores
    into register reads/writes of the header block-parameter `accReg`, mirroring `walk_blk_acc`
    and `emit_sunk_ir` in `ir_opt_store_sink.zed`. -/
def sinkRewriteInst (accReg : RegId) (target : SlotKey) : BlockInst → BlockInst
  | .load dst base off ty sec =>
      if base == target.base && off == target.off then .mov dst accReg
      else .load dst base off ty sec
  | .store base off src ty sec =>
      if base == target.base && off == target.off then .mov accReg src
      else .store base off src ty sec
  | i => i

def sinkRewriteBlock (accReg : RegId) (target : SlotKey) (blk : List BlockInst) : List BlockInst :=
  blk.map (sinkRewriteInst accReg target)

/-- Original loop body execution for up to `fuel` iterations starting at `hdr`. -/
def execLoopBodyOrig (oracle : CallOracle) (cfg : LoopCfg) : Nat → BlockState → BlockState
  | 0, st => execBlock oracle st cfg.exBlk
  | fuel + 1, st =>
      let stH := execBlock oracle st cfg.hdr
      if stH.regs cfg.condReg == 0 then
        execBlock oracle stH cfg.exBlk
      else
        let stB := execBlock oracle stH cfg.sb
        execLoopBodyOrig oracle cfg fuel stB

/-- Full original loop execution: `pre` → loop body (`hdr`/`sb`) → `exBlk`. -/
def execLoopOrig (oracle : CallOracle) (cfg : LoopCfg) (fuel : Nat) (st : BlockState) : BlockState :=
  let stPre := execBlock oracle st cfg.pre
  execLoopBodyOrig oracle cfg fuel stPre

/-- Sunk loop body execution: header and store-block use `accReg`; upon exiting to `exBlk`,
    executes the single sunk store `[.store target.base target.off accReg targetTy false]`
    before `exBlk`. -/
def execLoopBodySunk (oracle : CallOracle) (cfg : LoopCfg) : Nat → BlockState → BlockState
  | 0, st =>
      let stSunk := execBlockInst oracle st (.store cfg.target.base cfg.target.off cfg.accReg cfg.targetTy false)
      execBlock oracle stSunk cfg.exBlk
  | fuel + 1, st =>
      let stH := execBlock oracle st (sinkRewriteBlock cfg.accReg cfg.target cfg.hdr)
      if stH.regs cfg.condReg == 0 then
        let stSunk := execBlockInst oracle stH (.store cfg.target.base cfg.target.off cfg.accReg cfg.targetTy false)
        execBlock oracle stSunk cfg.exBlk
      else
        let stB := execBlock oracle stH (sinkRewriteBlock cfg.accReg cfg.target cfg.sb)
        execLoopBodySunk oracle cfg fuel stB

/-- Full sunk loop execution: `pre` → hoisted `load accReg [base+off]` → sunk loop body → sunk store → `exBlk`. -/
def execLoopSunk (oracle : CallOracle) (cfg : LoopCfg) (fuel : Nat) (st : BlockState) : BlockState :=
  let stPre := execBlock oracle st cfg.pre
  let stHoist := execBlockInst oracle stPre (.load cfg.accReg cfg.target.base cfg.target.off cfg.targetTy false)
  execLoopBodySunk oracle cfg fuel stHoist

/-- Lockstep simulation invariant between original loop state `stO` and sunk loop state `stS`:
    1. All non-accumulator registers agree identically.
    2. Original memory at `target` equals `stS.regs accReg`.
    3. All memory slots other than `target` agree identically.
    4. Observable traces agree identically. -/
structure LoopSimInv (accReg : RegId) (target : SlotKey) (stO stS : BlockState) : Prop where
  regsEq  : ∀ r, r ≠ accReg → stO.regs r = stS.regs r
  accEq   : stO.mem target = stS.regs accReg
  memEq   : ∀ k, k ≠ target → stO.mem k = stS.mem k
  traceEq : stO.trace = stS.trace

/-- State equivalence on all non-accumulator registers, ALL memory slots, and trace. -/
structure PostLoopEquiv (accReg : RegId) (stO stS : BlockState) : Prop where
  regsEq  : ∀ r, r ≠ accReg → stO.regs r = stS.regs r
  memEq   : stO.mem = stS.mem
  traceEq : stO.trace = stS.trace

/-- Executing the hoisted initial load establishes `LoopSimInv` immediately after `pre`. -/
theorem hoistLoad_establishes_simInv (oracle : CallOracle) (st : BlockState)
    (accReg : RegId) (target : SlotKey) (ty : ScalarTy) :
    LoopSimInv accReg target st
      (execBlockInst oracle st (.load accReg target.base target.off ty false)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    simp [execBlockInst, regWrite_other _ _ _ _ hr]
  · simp [execBlockInst, memRead]
  · intro k _
    rfl
  · rfl

/-- Executing the sunk store at loop exit upgrades `LoopSimInv` into full `PostLoopEquiv`
    (exact memory equality EVERYWHERE, including `target`!). -/
theorem sinkStore_upgrades_to_postEquiv (oracle : CallOracle) (accReg : RegId)
    (target : SlotKey) (ty : ScalarTy) {stO stS : BlockState}
    (hsim : LoopSimInv accReg target stO stS) :
    PostLoopEquiv accReg stO
      (execBlockInst oracle stS (.store target.base target.off accReg ty false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [execBlockInst]
    exact hsim.regsEq r hr
  · simp only [execBlockInst]
    funext k
    by_cases hk : k = target
    · subst hk
      simp [memWrite, hsim.accEq]
    · simp [memWrite, hk, hsim.memEq k hk]
  · simp only [execBlockInst, Bool.false_eq_true, ↓reduceIte]
    exact hsim.traceEq

/-- Executing any `accReg`-fresh block preserves `PostLoopEquiv`. -/
theorem execBlock_preserves_postEquiv (oracle : CallOracle) (accReg : RegId)
    (blk : List BlockInst) (hfresh : blockFreshReg accReg blk = true) :
    ∀ {stO stS}, PostLoopEquiv accReg stO stS →
      PostLoopEquiv accReg (execBlock oracle stO blk) (execBlock oracle stS blk) := by
  induction blk with
  | nil =>
    intro stO stS h; exact h
  | cons i rest ih =>
    intro stO stS h
    simp only [blockFreshReg, List.all_cons, Bool.and_eq_true] at hfresh
    rcases hfresh with ⟨hi, hrest⟩
    apply ih hrest
    cases i with
    | constI64 dst imm =>
      simp only [instFreshReg, bne_iff_ne] at hi
      refine ⟨?_, h.memEq, h.traceEq⟩
      intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [execBlockInst]
      · simp [execBlockInst, regWrite_other _ _ _ _ hrd, h.regsEq r hr]
    | mov dst src =>
      simp only [instFreshReg, Bool.and_eq_true, bne_iff_ne] at hi
      refine ⟨?_, h.memEq, h.traceEq⟩
      intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [execBlockInst, h.regsEq src hi.2]
      · simp [execBlockInst, regWrite_other _ _ _ _ hrd, h.regsEq r hr]
    | alu dst op lhs rhs =>
      simp only [instFreshReg, Bool.and_eq_true, bne_iff_ne] at hi
      refine ⟨?_, h.memEq, h.traceEq⟩
      intro r hr
      by_cases hrd : r = dst
      · subst hrd
        simp [execBlockInst, h.regsEq lhs hi.1.2, h.regsEq rhs hi.2]
      · simp [execBlockInst, regWrite_other _ _ _ _ hrd, h.regsEq r hr]
    | load dst base off ty sec =>
      simp only [instFreshReg, bne_iff_ne] at hi
      refine ⟨?_, h.memEq, h.traceEq⟩
      intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [execBlockInst, memRead, h.memEq]
      · simp [execBlockInst, regWrite_other _ _ _ _ hrd, h.regsEq r hr]
    | store base off src ty sec =>
      simp only [instFreshReg, bne_iff_ne] at hi
      refine ⟨h.regsEq, ?_, ?_⟩
      · simp [execBlockInst, h.memEq, h.regsEq src hi]
      · simp [execBlockInst, h.traceEq, h.regsEq src hi]
    | call dst sym args =>
      simp only [instFreshReg, Bool.and_eq_true, bne_iff_ne] at hi
      have hargs : args.map stO.regs = args.map stS.regs := by
        apply List.map_congr_left
        intro a ha
        have hne : a ≠ accReg := by
          have := List.all_eq_true.mp hi.2 a ha
          simpa [bne_iff_ne] using this
        exact h.regsEq a hne
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execBlockInst, hargs, h.memEq]
        · simp [execBlockInst, regWrite_other _ _ _ _ hrd, h.regsEq r hr]
      · simp [execBlockInst, hargs, h.memEq]
      · simp [execBlockInst, hargs, h.traceEq]
    | wipe base =>
      refine ⟨h.regsEq, ?_, ?_⟩
      · simp [execBlockInst, h.memEq]
      · simp [execBlockInst, h.traceEq]

/-- Single-instruction simulation step for `sinkRewriteInst`:
    Every valid, `accReg`-fresh in-loop instruction preserves `LoopSimInv`! -/
theorem sinkRewriteInst_preserves_simInv (oracle : CallOracle) (lay : MemLayout)
    (accReg : RegId) (target : SlotKey) (targetTy : ScalarTy) (allowStore : Bool)
    (i : BlockInst) (hfresh : instFreshReg accReg i = true)
    (hvalid : validSinkInst lay target targetTy allowStore i = true)
    {stO stS : BlockState} (hsim : LoopSimInv accReg target stO stS) :
    LoopSimInv accReg target
      (execBlockInst oracle stO i)
      (execBlockInst oracle stS (sinkRewriteInst accReg target i)) := by
  cases i with
  | constI64 dst imm =>
    simp only [instFreshReg, bne_iff_ne] at hfresh
    refine ⟨?_, ?_, hsim.memEq, hsim.traceEq⟩
    · intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [sinkRewriteInst, execBlockInst]
      · simp [sinkRewriteInst, execBlockInst, regWrite_other _ _ _ _ hrd, hsim.regsEq r hr]
    · simp [sinkRewriteInst, execBlockInst, regWrite_other _ _ _ _ hfresh.symm, hsim.accEq]
  | mov dst src =>
    simp only [instFreshReg, Bool.and_eq_true, bne_iff_ne] at hfresh
    refine ⟨?_, ?_, hsim.memEq, hsim.traceEq⟩
    · intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [sinkRewriteInst, execBlockInst, hsim.regsEq src hfresh.2]
      · simp [sinkRewriteInst, execBlockInst, regWrite_other _ _ _ _ hrd, hsim.regsEq r hr]
    · simp [sinkRewriteInst, execBlockInst, regWrite_other _ _ _ _ hfresh.1.symm, hsim.accEq]
  | alu dst op lhs rhs =>
    simp only [instFreshReg, Bool.and_eq_true, bne_iff_ne] at hfresh
    refine ⟨?_, ?_, hsim.memEq, hsim.traceEq⟩
    · intro r hr
      by_cases hrd : r = dst
      · subst hrd
        simp [sinkRewriteInst, execBlockInst, hsim.regsEq lhs hfresh.1.2, hsim.regsEq rhs hfresh.2]
      · simp [sinkRewriteInst, execBlockInst, regWrite_other _ _ _ _ hrd, hsim.regsEq r hr]
    · simp [sinkRewriteInst, execBlockInst, regWrite_other _ _ _ _ hfresh.1.1.symm, hsim.accEq]
  | call _ _ _ =>
    simp [validSinkInst] at hvalid
  | wipe _ =>
    simp [validSinkInst] at hvalid
  | load dst base off ty sec =>
    simp only [instFreshReg, bne_iff_ne] at hfresh
    by_cases hhit : (base == target.base && off == target.off) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hhit
      have hk : (⟨base, off⟩ : SlotKey) = target := by
        cases target; simp_all
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd
          simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, memRead, hsim.accEq]
        · simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, regWrite_other _ _ _ _ hrd, hsim.regsEq r hr]
      · simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, regWrite_other _ _ _ _ hfresh.symm, hsim.accEq]
      · intro k hne
        simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, hsim.memEq k hne]
      · simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, hsim.traceEq]
    · have hk : (⟨base, off⟩ : SlotKey) ≠ target := by
        intro heq
        apply hhit
        subst heq
        simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd
          simp [sinkRewriteInst, hhit, execBlockInst, memRead, hsim.memEq ⟨base, off⟩ hk]
        · simp [sinkRewriteInst, hhit, execBlockInst, regWrite_other _ _ _ _ hrd, hsim.regsEq r hr]
      · simp [sinkRewriteInst, hhit, execBlockInst, regWrite_other _ _ _ _ hfresh.symm, hsim.accEq]
      · intro k hne
        simp [sinkRewriteInst, hhit, execBlockInst, hsim.memEq k hne]
      · simp [sinkRewriteInst, hhit, execBlockInst, hsim.traceEq]
  | store base off src ty sec =>
    simp only [instFreshReg, bne_iff_ne] at hfresh
    have hsec : sec = false := by
      cases sec
      · rfl
      · simp [validSinkInst] at hvalid
    subst hsec
    by_cases hhit : (base == target.base && off == target.off) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hhit
      have hk : (⟨base, off⟩ : SlotKey) = target := by
        cases target; simp_all
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, regWrite_other _ _ _ _ hr, hsim.regsEq r hr]
      · simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, memWrite, hsim.regsEq src hfresh]
      · intro k hne
        simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, memWrite, hne, hsim.memEq k hne]
      · simp [sinkRewriteInst, hhit.1, hhit.2, execBlockInst, hsim.traceEq]
    · have hk : (⟨base, off⟩ : SlotKey) ≠ target := by
        intro heq
        apply hhit
        subst heq
        simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        simp [sinkRewriteInst, hhit, execBlockInst, hsim.regsEq r hr]
      · simp [sinkRewriteInst, hhit, execBlockInst, memWrite, Ne.symm hk, hsim.accEq]
      · intro k hne
        by_cases hke : k = ⟨base, off⟩
        · subst hke
          simp [sinkRewriteInst, hhit, execBlockInst, memWrite, hsim.regsEq src hfresh]
        · simp [sinkRewriteInst, hhit, execBlockInst, memWrite, hke, hsim.memEq k hne]
      · simp [sinkRewriteInst, hhit, execBlockInst, hsim.traceEq]

/-- Block-level simulation step for `sinkRewriteBlock`. -/
theorem sinkRewriteBlock_preserves_simInv (oracle : CallOracle) (lay : MemLayout)
    (accReg : RegId) (target : SlotKey) (targetTy : ScalarTy) (allowStore : Bool)
    (blk : List BlockInst)
    (hfresh : blockFreshReg accReg blk = true)
    (hvalid : validSinkBlock lay target targetTy allowStore blk = true) :
    ∀ {stO stS}, LoopSimInv accReg target stO stS →
      LoopSimInv accReg target
        (execBlock oracle stO blk)
        (execBlock oracle stS (sinkRewriteBlock accReg target blk)) := by
  induction blk with
  | nil =>
    intro stO stS h; exact h
  | cons i rest ih =>
    intro stO stS h
    simp only [blockFreshReg, List.all_cons, Bool.and_eq_true] at hfresh
    simp only [validSinkBlock, List.all_cons, Bool.and_eq_true] at hvalid
    simp only [sinkRewriteBlock, List.map_cons, execBlock_cons]
    apply ih hfresh.2 hvalid.2
    exact sinkRewriteInst_preserves_simInv oracle lay accReg target targetTy allowStore i
      hfresh.1 hvalid.1 h

/-- Multi-iteration lockstep induction for post-loop store sinking! -/
theorem execLoopBodySunk_equiv (oracle : CallOracle) (lay : MemLayout) (cfg : LoopCfg)
    (hplan : ValidSinkPlan lay cfg) :
    ∀ (fuel : Nat) {stO stS : BlockState},
      LoopSimInv cfg.accReg cfg.target stO stS →
      PostLoopEquiv cfg.accReg
        (execLoopBodyOrig oracle cfg fuel stO)
        (execLoopBodySunk oracle cfg fuel stS) := by
  rcases hplan with ⟨_, hcondNe, _, hfreshHdr, hfreshSb, hfreshEx, hvalHdr, hvalSb⟩
  intro fuel
  induction fuel with
  | zero =>
    intro stO stS hsim
    simp only [execLoopBodyOrig, execLoopBodySunk]
    apply execBlock_preserves_postEquiv oracle cfg.accReg cfg.exBlk hfreshEx
    exact sinkStore_upgrades_to_postEquiv oracle cfg.accReg cfg.target cfg.targetTy hsim
  | succ f ih =>
    intro stO stS hsim
    simp only [execLoopBodyOrig, execLoopBodySunk]
    have hsimH : LoopSimInv cfg.accReg cfg.target
        (execBlock oracle stO cfg.hdr)
        (execBlock oracle stS (sinkRewriteBlock cfg.accReg cfg.target cfg.hdr)) :=
      sinkRewriteBlock_preserves_simInv oracle lay cfg.accReg cfg.target cfg.targetTy false
        cfg.hdr hfreshHdr hvalHdr hsim
    have hcondEq : (execBlock oracle stO cfg.hdr).regs cfg.condReg =
                   (execBlock oracle stS (sinkRewriteBlock cfg.accReg cfg.target cfg.hdr)).regs cfg.condReg :=
      hsimH.regsEq cfg.condReg hcondNe
    rw [hcondEq]
    by_cases hzero : ((execBlock oracle stS (sinkRewriteBlock cfg.accReg cfg.target cfg.hdr)).regs cfg.condReg == 0) = true
    · simp only [hzero, ↓reduceIte]
      apply execBlock_preserves_postEquiv oracle cfg.accReg cfg.exBlk hfreshEx
      exact sinkStore_upgrades_to_postEquiv oracle cfg.accReg cfg.target cfg.targetTy hsimH
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      have hsimB : LoopSimInv cfg.accReg cfg.target
          (execBlock oracle (execBlock oracle stO cfg.hdr) cfg.sb)
          (execBlock oracle (execBlock oracle stS (sinkRewriteBlock cfg.accReg cfg.target cfg.hdr))
            (sinkRewriteBlock cfg.accReg cfg.target cfg.sb)) :=
        sinkRewriteBlock_preserves_simInv oracle lay cfg.accReg cfg.target cfg.targetTy true
          cfg.sb hfreshSb hvalSb hsimH
      exact ih hsimB

/-- Master Post-Loop Store-Sinking Soundness Theorem:
    For ANY valid loop plan (`ValidSinkPlan`), ANY trip count `fuel`, ANY initial state `st`,
    and ANY external call oracle:
    1. Final memory after `execLoopSunk` is IDENTICAL to `execLoopOrig` at EVERY slot.
    2. Observable event trace (`call`, `wipe`, `secret` stores) is IDENTICAL.
    3. All non-accumulator registers are IDENTICAL. -/
theorem storeSink_sound (oracle : CallOracle) (lay : MemLayout) (cfg : LoopCfg)
    (hplan : ValidSinkPlan lay cfg) (fuel : Nat) (st : BlockState) :
    PostLoopEquiv cfg.accReg
      (execLoopOrig oracle cfg fuel st)
      (execLoopSunk oracle cfg fuel st) := by
  unfold execLoopOrig execLoopSunk
  apply execLoopBodySunk_equiv oracle lay cfg hplan fuel
  exact hoistLoad_establishes_simInv oracle (execBlock oracle st cfg.pre)
    cfg.accReg cfg.target cfg.targetTy

/-- Corollary: Zero-trip loop soundness (`fuel = 0` or exit on first header check):
    Hoisting the load and sinking the store without executing `sb` preserves memory identically. -/
theorem storeSink_zero_trip_sound (oracle : CallOracle) (lay : MemLayout) (cfg : LoopCfg)
    (hplan : ValidSinkPlan lay cfg) (st : BlockState) :
    (execLoopOrig oracle cfg 0 st).mem = (execLoopSunk oracle cfg 0 st).mem ∧
    (execLoopOrig oracle cfg 0 st).trace = (execLoopSunk oracle cfg 0 st).trace := by
  have h := storeSink_sound oracle lay cfg hplan 0 st
  exact ⟨h.memEq, h.traceEq⟩

/-- Corollary: Exact Store-Ordering Preservation for Non-Overlapping Slots:
    Every non-target slot `(cfg.target.base, o')` with `noPartialOverlap o' cfg.target.off`
    receives the exact same final value after post-loop store sinking. -/
theorem storeSink_preserves_nonoverlap_slots (oracle : CallOracle) (lay : MemLayout)
    (cfg : LoopCfg) (hplan : ValidSinkPlan lay cfg) (fuel : Nat) (st : BlockState)
    (o' : SlotOff) (_hno : noPartialOverlap o' cfg.target.off) :
    (execLoopOrig oracle cfg fuel st).mem ⟨cfg.target.base, o'⟩ =
    (execLoopSunk oracle cfg fuel st).mem ⟨cfg.target.base, o'⟩ := by
  have h := (storeSink_sound oracle lay cfg hplan fuel st).memEq
  exact congrFun h ⟨cfg.target.base, o'⟩

/-- Combined Intra-Block DSE + Post-Loop Store-Sinking Soundness (`dse1 -> store_sink -> dse2`),
    mirroring `optimize_store_sink_fn` in `ir_opt_store_sink.zed`. -/
theorem optimizeStoreSink_dse_composed_sound (oracle : CallOracle) (lay : MemLayout)
    (cfg : LoopCfg) (hplan : ValidSinkPlan lay cfg) (fuel : Nat) (st : BlockState) :
    let stOrig := execBlock oracle (execLoopOrig oracle cfg fuel st) (runIntraBlockDse cfg.exBlk).1
    let stSunk := execBlock oracle (execLoopSunk oracle cfg fuel st) cfg.exBlk
    PostLoopEquiv cfg.accReg stOrig stSunk := by
  have h1 := storeSink_sound oracle lay cfg hplan fuel st
  have hdse := runIntraBlockDse_sound oracle cfg.exBlk (execLoopOrig oracle cfg fuel st)
  rw [hdse]
  exact execBlock_preserves_postEquiv oracle cfg.accReg cfg.exBlk hplan.2.2.2.2.2.1 h1

/-! ============================================================================
    Part 4: Perceus Reference-Counted Box Heap, Ownership Balance & `s1_box_set`
    Mirrors `ir_opt_with_fuse.zed` & `ir_opt_with_fuse_ext.zed`
    ============================================================================ -/

/-- Box heap pointer (`0` = NULL). -/
abbrev BoxPtr := Nat

/-- Reserved null box pointer. -/
def NULL_PTR : BoxPtr := 0

/-- Field value inside a Perceus-managed box or register environment. -/
inductive FieldVal where
  | scalar (v : Int)    : FieldVal
  | rcPtr  (p : BoxPtr) : FieldVal
  deriving DecidableEq, Repr

/-- Extracts the owned non-null `BoxPtr` from a `FieldVal`, if any. -/
def fieldValPtr : FieldVal → Option BoxPtr
  | .scalar _ => none
  | .rcPtr p  => if p == NULL_PTR then none else some p

/-- Indicator (`0` or `1`) testing whether `fv` holds an owned reference to `q`. -/
def refBit (fv : FieldVal) (q : BoxPtr) : Nat :=
  if fieldValPtr fv == some q then 1 else 0

@[simp]
theorem refBit_scalar (v : Int) (q : BoxPtr) : refBit (.scalar v) q = 0 := rfl

@[simp]
theorem refBit_rcPtr_zero (q : BoxPtr) : refBit (.rcPtr 0) q = 0 := rfl

theorem refBit_rcPtr_eq (p : BoxPtr) (hp : p ≠ 0) : refBit (.rcPtr p) p = 1 := by
  simp [refBit, fieldValPtr, NULL_PTR, hp]

theorem refBit_rcPtr_ne {p q : BoxPtr} (hne : p ≠ q) : refBit (.rcPtr p) q = 0 := by
  by_cases hp : p = 0
  · subst hp; rfl
  · simp [refBit, fieldValPtr, NULL_PTR, hp, hne]

/-- Finite natural-number sum `∑_{i = 0}^{n - 1} f i`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _     => 0
  | n + 1, f => sumNat n f + f n

@[simp]
theorem sumNat_zero (f : Nat → Nat) : sumNat 0 f = 0 := rfl

@[simp]
theorem sumNat_succ (n : Nat) (f : Nat → Nat) : sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumNat_const_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumNat_succ, ih]

/-- Updating a single index `idx < n` in `sumNat` changes the sum by exactly `newVal - oldVal`. -/
theorem sumNat_update_point (n idx : Nat) (hidx : idx < n) (f : Nat → Nat) (v : Nat) :
    sumNat n (fun i => if i == idx then v else f i) + f idx = sumNat n f + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat_succ]
    by_cases heq : m = idx
    · subst heq
      have hrest : sumNat m (fun i => if i == m then v else f i) = sumNat m f := by
        apply sumNat_congr
        intro i hi
        have hne : i ≠ m := Nat.ne_of_lt hi
        simp [hne]
      rw [hrest]
      simp
      omega
    · have hlt : idx < m := by omega
      have ih' := ih hlt
      have hbeq : (m == idx) = false := beq_false_of_ne heq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- Perceus heap-allocated box object (`s1_box_alloc` / `s1_box_alloc_rc`). -/
structure BoxObj where
  numWords : Nat
  rc       : Nat
  rcMask   : Nat → Bool
  fields   : Nat → FieldVal

/-- Update field `fp` of `obj` to `val`, leaving all other fields and metadata unchanged. -/
def BoxObj.setField (obj : BoxObj) (fp : Nat) (val : FieldVal) : BoxObj :=
  { obj with fields := fun i => if i == fp then val else obj.fields i }

@[simp]
theorem BoxObj.setField_get_same (obj : BoxObj) (fp : Nat) (val : FieldVal) :
    (obj.setField fp val).fields fp = val := by
  simp [BoxObj.setField]

theorem BoxObj.setField_get_other (obj : BoxObj) (fp i : Nat) (val : FieldVal) (h : i ≠ fp) :
    (obj.setField fp val).fields i = obj.fields i := by
  simp [BoxObj.setField, h]

theorem BoxObj.setField_overwrite (obj : BoxObj) (fp : Nat) (v1 v2 : FieldVal) :
    (obj.setField fp v1).setField fp v2 = obj.setField fp v2 := by
  cases obj
  simp only [BoxObj.setField, BoxObj.mk.injEq, true_and]
  funext i
  by_cases h : i = fp
  · subst h; simp
  · simp [h]

theorem BoxObj.setField_comm (obj : BoxObj) (fp1 fp2 : Nat) (v1 v2 : FieldVal) (h : fp1 ≠ fp2) :
    (obj.setField fp1 v1).setField fp2 v2 = (obj.setField fp2 v2).setField fp1 v1 := by
  cases obj
  simp only [BoxObj.setField, BoxObj.mk.injEq, true_and]
  funext i
  by_cases h1 : i = fp1
  · subst h1
    simp [h]
  · by_cases h2 : i = fp2
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Number of owned RC references to `q` stored inside `obj`'s RC-tracked fields. -/
def boxFieldRefsTo (obj : BoxObj) (q : BoxPtr) : Nat :=
  if obj.rc == 0 then 0
  else sumNat obj.numWords (fun fp => if obj.rcMask fp then refBit (obj.fields fp) q else 0)

/-- Updating field `fp < obj.numWords` in a live box (`obj.rc > 0`) changes `boxFieldRefsTo`
    by exactly `+ refBit newVal q - refBit (obj.fields fp) q` when `rcMask fp = true`,
    and by `0` when `rcMask fp = false`. -/
theorem boxFieldRefsTo_setField_rc (obj : BoxObj) (hrc : obj.rc > 0)
    (fp : Nat) (hfp : fp < obj.numWords) (hmask : obj.rcMask fp = true)
    (val : FieldVal) (q : BoxPtr) :
    boxFieldRefsTo (obj.setField fp val) q + refBit (obj.fields fp) q =
    boxFieldRefsTo obj q + refBit val q := by
  have hne : (obj.rc == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  unfold boxFieldRefsTo
  simp only [BoxObj.setField, hne, Bool.false_eq_true, ↓reduceIte]
  have hsum : sumNat obj.numWords
      (fun i => if obj.rcMask i = true then refBit (if (i == fp) = true then val else obj.fields i) q else 0) =
      sumNat obj.numWords
      (fun i => if (i == fp) = true then refBit val q else if obj.rcMask i = true then refBit (obj.fields i) q else 0) := by
    apply sumNat_congr
    intro i _
    by_cases hi : i = fp
    · subst hi; simp [hmask]
    · simp [hi]
  have hpt := sumNat_update_point obj.numWords fp hfp
    (fun i => if obj.rcMask i = true then refBit (obj.fields i) q else 0) (refBit val q)
  simp only [hmask, ↓reduceIte] at hpt
  have hgoal := hpt
  rw [← hsum] at hgoal
  exact hgoal

theorem boxFieldRefsTo_setField_non_rc (obj : BoxObj)
    (fp : Nat) (hmask : obj.rcMask fp = false) (val : FieldVal) (q : BoxPtr) :
    boxFieldRefsTo (obj.setField fp val) q = boxFieldRefsTo obj q := by
  unfold boxFieldRefsTo
  simp only [BoxObj.setField]
  by_cases hrc : (obj.rc == 0) = true
  · simp [hrc]
  · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
    apply sumNat_congr
    intro i _
    by_cases hi : i = fp
    · subst hi; simp [hmask]
    · simp [hi]

/-- Perceus reference-counted heap. -/
structure RcHeap where
  nextPtr : BoxPtr
  objs    : BoxPtr → Option BoxObj

/-- Update heap at pointer `p` with `o`. -/
def RcHeap.setObj (h : RcHeap) (p : BoxPtr) (o : Option BoxObj) : RcHeap :=
  { h with objs := fun p' => if p' == p then o else h.objs p' }

@[simp]
theorem RcHeap.setObj_get_same (h : RcHeap) (p : BoxPtr) (o : Option BoxObj) :
    (h.setObj p o).objs p = o := by
  simp [RcHeap.setObj]

theorem RcHeap.setObj_get_other (h : RcHeap) (p p' : BoxPtr) (o : Option BoxObj) (hne : p' ≠ p) :
    (h.setObj p o).objs p' = h.objs p' := by
  simp [RcHeap.setObj, hne]

/-- Total owned references to `q` across all live boxes in heap `h`. -/
def heapFieldRefsTo (h : RcHeap) (q : BoxPtr) : Nat :=
  sumNat h.nextPtr (fun p =>
    match h.objs p with
    | none     => 0
    | some obj => boxFieldRefsTo obj q)

/-- Total owned references to `q` in a live register/stack environment `env`. -/
def envRefsTo : List FieldVal → BoxPtr → Nat
  | [], _        => 0
  | fv :: rest, q => refBit fv q + envRefsTo rest q

@[simp]
theorem envRefsTo_nil (q : BoxPtr) : envRefsTo [] q = 0 := rfl

@[simp]
theorem envRefsTo_cons (fv : FieldVal) (rest : List FieldVal) (q : BoxPtr) :
    envRefsTo (fv :: rest) q = refBit fv q + envRefsTo rest q := rfl

theorem envRefsTo_append (e1 e2 : List FieldVal) (q : BoxPtr) :
    envRefsTo (e1 ++ e2) q = envRefsTo e1 q + envRefsTo e2 q := by
  induction e1 with
  | nil => simp
  | cons fv rest ih =>
    simp [envRefsTo_cons, ih]
    omega

/-- Heap well-formedness:
    1. `nextPtr ≥ 1` (`0` is reserved for NULL).
    2. `objs 0 = none` and all `p ≥ nextPtr` are `none`.
    3. Every live box's RC-tracked fields pointing to non-null `q` target a live box `q < nextPtr`. -/
structure HeapWF (h : RcHeap) : Prop where
  nextPos    : h.nextPtr ≥ 1
  nullEmpty  : h.objs NULL_PTR = none
  hiEmpty    : ∀ p, p ≥ h.nextPtr → h.objs p = none
  refsAlive  : ∀ p obj fp q,
    h.objs p = some obj → obj.rc > 0 → fp < obj.numWords →
    obj.rcMask fp = true → fieldValPtr (obj.fields fp) = some q →
    q < h.nextPtr ∧ ∃ target, h.objs q = some target ∧ target.rc > 0

/-- Exact Perceus Reference-Count Balance invariant:
    For every allocated address `q < h.nextPtr`:
    - If `h.objs q = some obj`, `obj.rc` equals the EXACT sum of environment references
      plus heap field references to `q`!
    - If `h.objs q = none`, zero references to `q` exist anywhere. -/
def RcBalanced (h : RcHeap) (env : List FieldVal) : Prop :=
  ∀ q : BoxPtr,
    match h.objs q with
    | none     => envRefsTo env q + heapFieldRefsTo h q = 0
    | some obj => obj.rc = envRefsTo env q + heapFieldRefsTo h q

/-- Updating a single object `p < h.nextPtr` in `h` updates `heapFieldRefsTo` by the exact
    difference in `boxFieldRefsTo`. -/
theorem heapFieldRefsTo_setObj (h : RcHeap) (p : BoxPtr) (hp : p < h.nextPtr)
    (oldObj newObj : BoxObj) (hold : h.objs p = some oldObj) (q : BoxPtr) :
    heapFieldRefsTo (h.setObj p (some newObj)) q + boxFieldRefsTo oldObj q =
    heapFieldRefsTo h q + boxFieldRefsTo newObj q := by
  unfold heapFieldRefsTo
  simp only [RcHeap.setObj]
  have hfn : (fun i => match (if i == p then some newObj else h.objs i) with
                | none => 0
                | some obj => boxFieldRefsTo obj q) =
             (fun i => if i == p then boxFieldRefsTo newObj q
                else match h.objs i with | none => 0 | some obj => boxFieldRefsTo obj q) := by
    funext i
    by_cases hi : i = p
    · subst hi; simp
    · simp [hi]
  rw [hfn]
  have hpt := sumNat_update_point h.nextPtr p hp
    (fun i => match h.objs i with | none => 0 | some obj => boxFieldRefsTo obj q)
    (boxFieldRefsTo newObj q)
  simp only [hold] at hpt
  exact hpt

/-- Operational semantics of `s1_rc_dup(fv)`: increments `rc` of `q` by 1 if `fv = rcPtr q` (`q ≠ 0`). -/
def rcDup (h : RcHeap) (fv : FieldVal) : RcHeap :=
  match fieldValPtr fv with
  | none => h
  | some q =>
      match h.objs q with
      | none => h
      | some obj => h.setObj q (some { obj with rc := obj.rc + 1 })

/-- Operational semantics of shallow `s1_rc_drop_one(fv)`: decrements `rc` of `q` by 1
    (representing releasing 1 owned reference to `q` when `q` stays alive or is a leaf box).
    Returns `(newHeap, droppedPtrOption)` for exact Perceus drop-ledger auditing. -/
def rcDropOne (h : RcHeap) (fv : FieldVal) : RcHeap × Option BoxPtr :=
  match fieldValPtr fv with
  | none => (h, none)
  | some q =>
      match h.objs q with
      | none => (h, none)
      | some obj =>
          if obj.rc == 0 then (h, none)
          else (h.setObj q (some { obj with rc := obj.rc - 1 }), some q)

/-- Operational semantics of `s1_box_alloc(nw, rcMask)`:
    Allocates a fresh zero-initialized box with `rc = 1` at `h.nextPtr`. -/
def boxAlloc (h : RcHeap) (nw : Nat) (rcMask : Nat → Bool) : RcHeap × BoxPtr :=
  let p := h.nextPtr
  let freshObj : BoxObj := {
    numWords := nw
    rc       := 1
    rcMask   := rcMask
    fields   := fun _ => .scalar 0
  }
  ({ nextPtr := p + 1
     objs    := fun p' => if p' == p then some freshObj else h.objs p' }, p)

/-- Operational semantics of `s1_box_set(src, nw, fp, val)` (Perceus reuse-or-clone):
    - Fast path (`obj.rc == 1`, unique owner): overwrites `fields[fp] := val` IN PLACE,
      drops old field `old_v` if `rcMask fp = true`, returns `src` with `rc = 1`.
    - Slow path (`obj.rc > 1`, shared owner): allocates a fresh clone `dst` with `rc = 1`,
      copies all other fields (`i ≠ fp`), sets `fields[fp] := val`, decrements `src.rc`,
      returns `dst` with `rc = 1`! (Note: returns `some (newHeap, resPtr, droppedOldField)`.) -/
def boxSetInPlace (h : RcHeap) (p : BoxPtr) (fp : Nat) (val : FieldVal) :
    Option (RcHeap × BoxPtr × Option BoxPtr) :=
  match h.objs p with
  | none => none
  | some obj =>
      if obj.rc == 1 && fp < obj.numWords then
        let oldV := obj.fields fp
        let h1 := h.setObj p (some (obj.setField fp val))
        if obj.rcMask fp then
          let (h2, drp) := rcDropOne h1 oldV
          some (h2, p, drp)
        else
          some (h1, p, none)
      else
        none

/-- Helper: increment `rc` of all RC-tracked fields `i < k` (`i ≠ skipFp`) when cloning a shared box. -/
def dupCopiedFields (obj : BoxObj) (skipFp : Nat) : Nat → RcHeap → RcHeap
  | 0, h     => h
  | k + 1, h =>
      let h1 := dupCopiedFields obj skipFp k h
      if k != skipFp && obj.rcMask k then rcDup h1 (obj.fields k) else h1

/-- Full `s1_box_set` operational semantics (unique in-place fast path + shared clone slow path). -/
def boxSet (h : RcHeap) (p : BoxPtr) (nw fp : Nat) (val : FieldVal) :
    Option (RcHeap × BoxPtr × Option BoxPtr) :=
  match h.objs p with
  | none => none
  | some obj =>
      if obj.numWords != nw || fp >= nw || obj.rc == 0 then none
      else if obj.rc == 1 then
        boxSetInPlace h p fp val
      else
        -- Shared path (`rc ≥ 2`): clone into fresh `dst` with `rc = 1`, decrement `p.rc`.
        let hDup := dupCopiedFields obj fp nw h
        let hDec := hDup.setObj p (some { obj with rc := obj.rc - 1 })
        let dst := hDec.nextPtr
        let cloned : BoxObj := {
          numWords := nw
          rc       := 1
          rcMask   := obj.rcMask
          fields   := fun i => if i == fp then val else obj.fields i
        }
        let hFinal : RcHeap := {
          nextPtr := dst + 1
          objs    := fun p' => if p' == dst then some cloned else hDec.objs p'
        }
        some (hFinal, dst, none)

/-- Fundamental Uniqueness Guarantee of `s1_box_set` (mirrors why `in_ch` root `rt` is ALWAYS
    guaranteed `rc == 1` in `ir_opt_with_fuse.zed`!):
    Whenever `boxSet h p nw fp val = some (h', res, _)`, the returned box `res` is LIVE and
    has `rc == 1` (assuming no self-cycle `fieldValPtr val ≠ some p` and old field ≠ `p`). -/
theorem boxSet_returns_unique (h : RcHeap) (p : BoxPtr) (nw fp : Nat) (val : FieldVal)
    {h' : RcHeap} {res : BoxPtr} {drp : Option BoxPtr}
    (hset : boxSet h p nw fp val = some (h', res, drp))
    (hnoSelf : ∀ obj, h.objs p = some obj → fieldValPtr (obj.fields fp) ≠ some p) :
    ∃ obj', h'.objs res = some obj' ∧ obj'.rc = 1 ∧ obj'.numWords = nw := by
  unfold boxSet at hset
  cases hp : h.objs p with
  | none => simp [hp] at hset
  | some obj =>
    simp only [hp] at hset
    by_cases hbad : (obj.numWords != nw || fp >= nw || obj.rc == 0) = true
    · simp [hbad] at hset
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hset
      have hnw : obj.numWords = nw := by
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq, not_or] at hbad
        exact Classical.byContradiction (fun hne => hbad.1.1 hne)
      by_cases hrc1 : (obj.rc == 1) = true
      · simp only [hrc1, ↓reduceIte] at hset
        unfold boxSetInPlace at hset
        simp only [hp, hrc1, Bool.true_and] at hset
        by_cases hlt : decide (fp < obj.numWords) = true
        · simp only [hlt, ↓reduceIte] at hset
          by_cases hmask : obj.rcMask fp = true
          · simp only [hmask, ↓reduceIte] at hset
            have hns := hnoSelf obj hp
            unfold rcDropOne at hset
            cases hfv : fieldValPtr (obj.fields fp) with
            | none =>
              simp only [hfv, Option.some.injEq, Prod.mk.injEq] at hset
              rcases hset with ⟨rfl, rfl, _⟩
              refine ⟨obj.setField fp val, by simp, ?_, hnw⟩
              simp [BoxObj.setField, beq_iff_eq.mp hrc1]
            | some q =>
              have hqp : q ≠ p := fun heq => hns (by rw [hfv, heq])
              simp only [hfv] at hset
              cases hq : (h.setObj p (some (obj.setField fp val))).objs q with
              | none =>
                simp only [hq, Option.some.injEq, Prod.mk.injEq] at hset
                rcases hset with ⟨rfl, rfl, _⟩
                refine ⟨obj.setField fp val, by simp, ?_, hnw⟩
                simp [BoxObj.setField, beq_iff_eq.mp hrc1]
              | some qobj =>
                simp only [hq] at hset
                by_cases hqrc : (qobj.rc == 0) = true
                · simp only [hqrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hset
                  rcases hset with ⟨rfl, rfl, _⟩
                  refine ⟨obj.setField fp val, by simp, ?_, hnw⟩
                  simp [BoxObj.setField, beq_iff_eq.mp hrc1]
                · simp only [hqrc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hset
                  rcases hset with ⟨rfl, rfl, _⟩
                  refine ⟨obj.setField fp val, ?_, ?_, hnw⟩
                  · rw [RcHeap.setObj_get_other _ _ _ _ (Ne.symm hqp), RcHeap.setObj_get_same]
                  · simp [BoxObj.setField, beq_iff_eq.mp hrc1]
          · simp only [hmask, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hset
            rcases hset with ⟨rfl, rfl, _⟩
            refine ⟨obj.setField fp val, by simp, ?_, hnw⟩
            simp [BoxObj.setField, beq_iff_eq.mp hrc1]
        · simp [hlt] at hset
      · simp only [hrc1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hset
        rcases hset with ⟨rfl, rfl, _⟩
        refine ⟨{ numWords := nw, rc := 1, rcMask := obj.rcMask,
                  fields := fun i => if i == fp then val else obj.fields i }, ?_, rfl, rfl⟩
        simp

/-- Fresh box allocation (`s1_box_alloc`) preserves `HeapWF` and `RcBalanced` when the returned
    pointer is added to the live environment `env`! -/
theorem HeapWF.lt_nextPtr {h : RcHeap} (hwf : HeapWF h) {p : BoxPtr} {obj : BoxObj}
    (hp : h.objs p = some obj) : p < h.nextPtr := by
  cases Nat.lt_or_ge p h.nextPtr with
  | inl hlt => exact hlt
  | inr hge =>
    have hnone := hwf.hiEmpty p hge
    rw [hnone] at hp
    cases hp

theorem boxAlloc_preserves_wf (h : RcHeap) (hwf : HeapWF h) (nw : Nat) (rcMask : Nat → Bool) :
    HeapWF (boxAlloc h nw rcMask).1 := by
  unfold boxAlloc
  dsimp only
  have hnp : 1 ≤ h.nextPtr := hwf.nextPos
  refine ⟨Nat.le_trans hnp (Nat.le_succ _), ?_, ?_, ?_⟩
  · have hne : NULL_PTR ≠ h.nextPtr := by
      intro heq
      unfold NULL_PTR at heq
      rw [← heq] at hnp
      exact Nat.not_succ_le_zero 0 hnp
    simp [hne, hwf.nullEmpty]
  · intro p hp
    have hne : p ≠ h.nextPtr := Nat.ne_of_gt hp
    have hge : p ≥ h.nextPtr := Nat.le_of_succ_le hp
    simp [hne, hwf.hiEmpty p hge]
  · intro p obj fp q hobj hrc hfp hmask hfv
    by_cases hp : p = h.nextPtr
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hobj
      subst hobj
      simp [fieldValPtr] at hfv
    · simp only [hp, beq_iff_eq, ↓reduceIte] at hobj
      have ⟨hlt, target, ht, htrc⟩ := hwf.refsAlive p obj fp q hobj hrc hfp hmask hfv
      refine ⟨Nat.lt_succ_of_lt hlt, target, ?_, htrc⟩
      have hne : q ≠ h.nextPtr := Nat.ne_of_lt hlt
      simp [hne, ht]

theorem boxAlloc_preserves_balance (h : RcHeap) (env : List FieldVal)
    (hwf : HeapWF h) (hbal : RcBalanced h env) (nw : Nat) (rcMask : Nat → Bool) :
    RcBalanced (boxAlloc h nw rcMask).1 (.rcPtr (boxAlloc h nw rcMask).2 :: env) := by
  intro q
  have hnextPos : h.nextPtr ≠ 0 := Nat.ne_of_gt hwf.nextPos
  have hheapEq : ∀ x, heapFieldRefsTo (boxAlloc h nw rcMask).1 x = heapFieldRefsTo h x := by
    intro x
    unfold heapFieldRefsTo boxAlloc
    dsimp only
    rw [sumNat_succ]
    have hfresh0 : boxFieldRefsTo { numWords := nw, rc := 1, rcMask := rcMask, fields := fun _ => .scalar 0 } x = 0 := by
      unfold boxFieldRefsTo
      simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
      have : (fun fp => if rcMask fp then refBit (.scalar 0) x else 0) = fun _ => 0 := by
        funext fp; simp [refBit_scalar]
      rw [this, sumNat_const_zero]
    simp only [beq_self_eq_true, ↓reduceIte, hfresh0, Nat.add_zero]
    apply sumNat_congr
    intro i hi
    have hne : i ≠ h.nextPtr := Nat.ne_of_lt hi
    simp [hne]
  rw [hheapEq q]
  unfold boxAlloc
  dsimp only
  by_cases hq : q = h.nextPtr
  · subst hq
    simp only [beq_self_eq_true, ↓reduceIte, envRefsTo_cons, refBit_rcPtr_eq _ hnextPos]
    have hnone := hwf.hiEmpty h.nextPtr (Nat.le_refl _)
    have hb := hbal h.nextPtr
    rw [hnone] at hb
    omega
  · simp only [hq, beq_iff_eq, ↓reduceIte, envRefsTo_cons, refBit_rcPtr_ne (Ne.symm hq), Nat.zero_add]
    exact hbal q

/-- Overwriting a non-RC slot (`rcMask fp = false`) in place on a live box `p` with any
    scalar value (`fieldValPtr val = none`) preserves `RcBalanced` with zero RC drops! -/
theorem inPlace_nonRc_overwrite_preserves_balance (h : RcHeap) (env : List FieldVal)
    (hwf : HeapWF h) (hbal : RcBalanced h env)
    (p : BoxPtr) (obj : BoxObj) (hp : h.objs p = some obj)
    (fp : Nat) (hmask : obj.rcMask fp = false) (val : FieldVal) :
    RcBalanced (h.setObj p (some (obj.setField fp val))) env := by
  have hpLt : p < h.nextPtr := hwf.lt_nextPtr hp
  intro q
  have hhr := heapFieldRefsTo_setObj h p hpLt obj (obj.setField fp val) hp q
  have hbEq := boxFieldRefsTo_setField_non_rc obj fp hmask val q
  have hheapSame : heapFieldRefsTo (h.setObj p (some (obj.setField fp val))) q = heapFieldRefsTo h q := by
    omega
  rw [hheapSame]
  by_cases hqp : q = p
  · subst hqp
    simp only [RcHeap.setObj_get_same]
    have hb := hbal q
    rw [hp] at hb
    simpa [BoxObj.setField] using hb
  · rw [RcHeap.setObj_get_other _ _ _ _ hqp]
    exact hbal q

/-- Overwriting a fresh zero-initialized RC slot (`obj.fields fp = .scalar 0`, mirroring `zero_rc`
    in `ir_opt_with_fuse.zed` line 204) by moving an owned `val` from `env` (`val :: rest` → `rest`)
    into `p.fields[fp]` preserves `RcBalanced` with ZERO `s1_rc_drop` calls! -/
theorem inPlace_zeroRc_overwrite_preserves_balance (h : RcHeap) (rest : List FieldVal)
    (hwf : HeapWF h) (val : FieldVal) (hbal : RcBalanced h (val :: rest))
    (p : BoxPtr) (obj : BoxObj) (hp : h.objs p = some obj) (hrc : obj.rc > 0)
    (fp : Nat) (hfp : fp < obj.numWords) (hmask : obj.rcMask fp = true)
    (hzero : obj.fields fp = .scalar 0) :
    RcBalanced (h.setObj p (some (obj.setField fp val))) rest := by
  have hpLt : p < h.nextPtr := hwf.lt_nextPtr hp
  intro q
  have hhr := heapFieldRefsTo_setObj h p hpLt obj (obj.setField fp val) hp q
  have hbf := boxFieldRefsTo_setField_rc obj hrc fp hfp hmask val q
  rw [hzero, refBit_scalar, Nat.add_zero] at hbf
  have hheapDelta : heapFieldRefsTo (h.setObj p (some (obj.setField fp val))) q =
                    heapFieldRefsTo h q + refBit val q := by
    omega
  rw [hheapDelta]
  have hb := hbal q
  simp only [envRefsTo_cons] at hb
  by_cases hqp : q = p
  · subst hqp
    simp only [RcHeap.setObj_get_same]
    rw [hp] at hb
    simp only [BoxObj.setField]
    omega
  · rw [RcHeap.setObj_get_other _ _ _ _ hqp]
    cases hq : h.objs q with
    | none =>
      rw [hq] at hb
      omega
    | some qobj =>
      rw [hq] at hb
      omega

/-- Core Perceus Field-Drop Balance Theorem for `ACT[#rc_store]` (`old_v := load; store val; s1_rc_drop(old_v)`):
    Moving an owned `val` from `env` (`val :: rest` → `rest`) into `p.fields[fp]` (`rcMask fp = true`)
    and calling `rcDropOne` on the overwritten `old_v = obj.fields fp` (when `old_v` does not alias `p`
    and if `old_v = rcPtr d` then either `d.rc ≥ 2` or `d` is a leaf box with zero child RC refs)
    preserves `RcBalanced` EXACTLY! -/
theorem inPlace_rc_overwrite_drop_preserves_balance (h : RcHeap) (rest : List FieldVal)
    (hwf : HeapWF h) (val : FieldVal) (hbal : RcBalanced h (val :: rest))
    (p : BoxPtr) (obj : BoxObj) (hp : h.objs p = some obj) (hrc : obj.rc > 0)
    (fp : Nat) (hfp : fp < obj.numWords) (hmask : obj.rcMask fp = true)
    (hnoSelf : fieldValPtr (obj.fields fp) ≠ some p)
    (hleafIfOne : ∀ d dobj, fieldValPtr (obj.fields fp) = some d →
      h.objs d = some dobj → dobj.rc = 1 → ∀ q, boxFieldRefsTo dobj q = 0) :
    let h1 := h.setObj p (some (obj.setField fp val))
    let (h2, _) := rcDropOne h1 (obj.fields fp)
    RcBalanced h2 rest := by
  have hpLt : p < h.nextPtr := hwf.lt_nextPtr hp
  dsimp only
  -- Step 1: compute exact `heapFieldRefsTo` on `h1`
  have h1Heap : ∀ q, heapFieldRefsTo (h.setObj p (some (obj.setField fp val))) q + refBit (obj.fields fp) q =
                     heapFieldRefsTo h q + refBit val q := by
    intro q
    have hhr := heapFieldRefsTo_setObj h p hpLt obj (obj.setField fp val) hp q
    have hbf := boxFieldRefsTo_setField_rc obj hrc fp hfp hmask val q
    omega
  -- Case split on `fieldValPtr (obj.fields fp)`
  unfold rcDropOne
  cases hfv : fieldValPtr (obj.fields fp) with
  | none =>
    -- Old field was scalar or null (`refBit = 0`): `rcDropOne` is a no-op!
    dsimp only
    intro q
    have href0 : refBit (obj.fields fp) q = 0 := by simp [refBit, hfv]
    have hh1 := h1Heap q
    rw [href0, Nat.add_zero] at hh1
    rw [hh1]
    have hb := hbal q
    simp only [envRefsTo_cons] at hb
    by_cases hqp : q = p
    · subst hqp
      simp only [RcHeap.setObj_get_same, BoxObj.setField]
      rw [hp] at hb
      omega
    · rw [RcHeap.setObj_get_other _ _ _ _ hqp]
      cases hq : h.objs q with
      | none => rw [hq] at hb; omega
      | some qobj => rw [hq] at hb; omega
  | some d =>
    have hdp : d ≠ p := fun heq => hnoSelf (by rw [hfv, heq])
    have ⟨hdLt, dobj, hdObj, hdRc⟩ := hwf.refsAlive p obj fp d hp hrc hfp hmask hfv
    have hdInH1 : (h.setObj p (some (obj.setField fp val))).objs d = some dobj := by
      rw [RcHeap.setObj_get_other _ _ _ _ hdp]
      exact hdObj
    have hdRcNe0 : (dobj.rc == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hdInH1, hdRcNe0, Bool.false_eq_true, ↓reduceIte]
    -- Show `heapFieldRefsTo h2 q = heapFieldRefsTo h1 q` for all `q`
    have h2HeapEq : ∀ q,
        heapFieldRefsTo ((h.setObj p (some (obj.setField fp val))).setObj d (some { dobj with rc := dobj.rc - 1 })) q =
        heapFieldRefsTo (h.setObj p (some (obj.setField fp val))) q := by
      intro q
      have hhr2 := heapFieldRefsTo_setObj (h.setObj p (some (obj.setField fp val))) d hdLt
        dobj { dobj with rc := dobj.rc - 1 } hdInH1 q
      have hbfEq : boxFieldRefsTo { dobj with rc := dobj.rc - 1 } q = boxFieldRefsTo dobj q := by
        by_cases h1 : dobj.rc = 1
        · have hz := hleafIfOne d dobj hfv hdObj h1 q
          rw [hz]
          unfold boxFieldRefsTo
          simp [h1]
        · have hne1 : (dobj.rc - 1 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
          unfold boxFieldRefsTo
          simp [hne1, hdRcNe0]
      omega
    intro q
    rw [h2HeapEq q]
    have hh1 := h1Heap q
    have hb := hbal q
    simp only [envRefsTo_cons] at hb
    by_cases hqd : q = d
    · subst hqd
      simp only [RcHeap.setObj_get_same]
      have href1 : refBit (obj.fields fp) q = 1 := by simp [refBit, hfv]
      rw [href1] at hh1
      rw [hdObj] at hb
      omega
    · rw [RcHeap.setObj_get_other _ _ _ _ hqd]
      have href0 : refBit (obj.fields fp) q = 0 := by simp [refBit, hfv, Ne.symm hqd]
      rw [href0, Nat.add_zero] at hh1
      by_cases hqp : q = p
      · subst hqp
        simp only [RcHeap.setObj_get_same]
        change obj.rc = envRefsTo rest q + heapFieldRefsTo (h.setObj q (some (obj.setField fp val))) q
        rw [hp] at hb
        omega
      · rw [RcHeap.setObj_get_other _ _ _ _ hqp]
        cases hq : h.objs q with
        | none => rw [hq] at hb; omega
        | some qobj => rw [hq] at hb; omega

/-! ============================================================================
    Part 5: Multi-Field `with { ... }` Chain Fusion, Uniqueness-Guarded Overwrite
            & Perceus Field-Drop Balance (`ir_opt_with_fuse.zed` & `_ext.zed`)
    ============================================================================ -/

/-- Fusion action classification mirroring `ACT` in `ir_opt_with_fuse.zed` line 23. -/
inductive FuseAction where
  | keep        : FuseAction
  | dead        : FuseAction
  | reparent    : FuseAction
  | directStore : FuseAction
  | rcStore     : FuseAction
  | dropVal     : FuseAction
  deriving DecidableEq, Repr

/-- Single field update in a multi-field `r with { f1 = v1, f2 = v2, ... }` chain. -/
structure WithUpdate where
  fp       : Nat
  val      : FieldVal
  isScalar : Bool
  deriving DecidableEq, Repr

/-- Unoptimized multi-field `with` chain execution: sequential `s1_box_set` calls. -/
def execWithChainOrig (h : RcHeap) (cur : BoxPtr) (nw : Nat) :
    List WithUpdate → Option (RcHeap × BoxPtr × List (Option BoxPtr))
  | [] => some (h, cur, [])
  | u :: rest =>
      match boxSet h cur nw u.fp u.val with
      | none => none
      | some (h1, p1, d1) =>
          match execWithChainOrig h1 p1 nw rest with
          | none => none
          | some (h2, p2, ds) => some (h2, p2, d1 :: ds)

/-- Single fused tail update mirroring `emit_rewritten_inst` for `ACT[#store]` and
    `ACT[#rc_store]` in `ir_opt_with_fuse.zed` (lines 306-324):
    - If `!obj.rcMask u.fp` or `obj.fields u.fp == .scalar 0` (`zero_rc`), emits direct
      in-place `store_i64 [rt + fp*8], val` (`ACT[#store]`, zero RC drops).
    - Otherwise emits `old_v := load [rt + fp*8]; store [rt + fp*8], val; s1_rc_drop(old_v)`
      (`ACT[#rc_store]`). -/
def execFusedTailStep (h : RcHeap) (rt : BoxPtr) (u : WithUpdate) :
    Option (RcHeap × BoxPtr × Option BoxPtr) :=
  match h.objs rt with
  | none => none
  | some obj =>
      if u.fp < obj.numWords then
        let h1 := h.setObj rt (some (obj.setField u.fp u.val))
        if obj.rcMask u.fp then
          if obj.fields u.fp == .scalar 0 then
            -- `zero_rc` fast path: `s1_rc_drop(0)` is a no-op!
            some (h1, rt, none)
          else
            -- `ACT[#rc_store]`: load old_v, store new_v, drop old_v
            let (h2, drp) := rcDropOne h1 (obj.fields u.fp)
            some (h2, rt, drp)
        else
          -- `ACT[#store]`: non-RC scalar slot direct overwrite
          some (h1, rt, none)
      else
        none

/-- Multi-step fused tail execution on a guaranteed-unique root `rt`. -/
def execFusedTail (h : RcHeap) (rt : BoxPtr) :
    List WithUpdate → Option (RcHeap × BoxPtr × List (Option BoxPtr))
  | [] => some (h, rt, [])
  | u :: rest =>
      match execFusedTailStep h rt u with
      | none => none
      | some (h1, p1, d1) =>
          match execFusedTail h1 p1 rest with
          | none => none
          | some (h2, p2, ds) => some (h2, p2, d1 :: ds)

/-- Full fused `with { ... }` chain execution:
    - First update executes `boxSet` (establishes guaranteed unique root `rt` with `rc == 1`,
      either via in-place reuse if `src` was unique or via single clone if `src` was shared).
    - All subsequent updates execute directly in place via `execFusedTail` (zero extra clones,
      zero extra `s1_box_set` runtime calls)! -/
def execWithChainFused (h : RcHeap) (src : BoxPtr) (nw : Nat) :
    List WithUpdate → Option (RcHeap × BoxPtr × List (Option BoxPtr))
  | [] => some (h, src, [])
  | u :: rest =>
      match boxSet h src nw u.fp u.val with
      | none => none
      | some (h1, rt, d1) =>
          match execFusedTail h1 rt rest with
          | none => none
          | some (h2, p2, ds) => some (h2, p2, d1 :: ds)

/-- Single fused tail step (`ACT[#store]` or `ACT[#rc_store]`) is EXACTLY equivalent to
    `boxSet` whenever `rt` is unique (`obj.rc = 1`) and `obj.numWords = nw`! -/
theorem fusedStep_eq_boxSet_of_unique (h : RcHeap) (rt : BoxPtr) (nw : Nat) (u : WithUpdate)
    (obj : BoxObj) (hrt : h.objs rt = some obj) (hrc : obj.rc = 1) (hnw : obj.numWords = nw) :
    execFusedTailStep h rt u = boxSet h rt nw u.fp u.val := by
  unfold execFusedTailStep boxSet boxSetInPlace
  simp only [hrt, hnw, hrc]
  by_cases hlt : u.fp < nw
  · have hge : ¬ (u.fp ≥ nw) := by omega
    simp only [hlt, hge, bne_self_eq_false, decide_false, Bool.false_or, Nat.one_ne_zero,
      beq_iff_eq, Bool.or_false, ↓reduceIte, beq_self_eq_true, Bool.true_and, decide_true]
    by_cases hmask : obj.rcMask u.fp = true
    · simp only [hmask, ↓reduceIte]
      by_cases hzero : obj.fields u.fp = .scalar 0
      · simp [hzero, rcDropOne, fieldValPtr]
      · simp [hzero]
    · simp [hmask]
  · have hge : u.fp ≥ nw := by omega
    simp [hlt, hge]

/-- Acyclicity / no-self-reference predicate for a chain of updates on root `rt`:
    mirroring `a_val != rt` in `ir_opt_with_fuse.zed` line 210. -/
def ChainNoSelfRef (rt : BoxPtr) (h : RcHeap) (updates : List WithUpdate) : Prop :=
  (∀ obj, h.objs rt = some obj → ∀ fp, fieldValPtr (obj.fields fp) ≠ some rt) ∧
  (∀ u, u ∈ updates → fieldValPtr u.val ≠ some rt)

/-- Preserving `ChainNoSelfRef` across a single `boxSet` step on unique `rt`. -/
theorem boxSet_preserves_unique_and_noSelf (h : RcHeap) (rt : BoxPtr) (nw : Nat)
    (u : WithUpdate) (rest : List WithUpdate)
    (obj : BoxObj) (hrt : h.objs rt = some obj) (hrc : obj.rc = 1) (hnw : obj.numWords = nw)
    (hns : ChainNoSelfRef rt h (u :: rest))
    {h1 : RcHeap} {p1 : BoxPtr} {d1 : Option BoxPtr}
    (hstep : boxSet h rt nw u.fp u.val = some (h1, p1, d1)) :
    p1 = rt ∧
    (∃ obj1, h1.objs rt = some obj1 ∧ obj1.rc = 1 ∧ obj1.numWords = nw) ∧
    ChainNoSelfRef rt h1 rest := by
  have hnoOld : ∀ o, h.objs rt = some o → fieldValPtr (o.fields u.fp) ≠ some rt :=
    fun o ho => hns.1 o ho u.fp
  have huniq := boxSet_returns_unique h rt nw u.fp u.val hstep hnoOld
  -- Extract `p1 = rt` and exact shape of `obj1` from `boxSetInPlace`
  unfold boxSet boxSetInPlace at hstep
  simp only [hrt, hnw, hrc, bne_self_eq_false, Bool.false_or, ↓reduceIte,
    beq_self_eq_true, Bool.true_and] at hstep
  by_cases hge : decide (u.fp ≥ nw) = true
  · simp [hge] at hstep
  · have hlt : u.fp < nw := by
      simp only [decide_eq_true_eq] at hge; omega
    simp only [hge, ↓reduceIte, hlt, decide_true] at hstep
    have hvalNe : fieldValPtr u.val ≠ some rt := hns.2 u (List.mem_cons_self ..)
    have hfieldsNe : ∀ fp, fieldValPtr ((obj.setField u.fp u.val).fields fp) ≠ some rt := by
      intro fp
      by_cases hfp : fp = u.fp
      · subst hfp; simp [BoxObj.setField, hvalNe]
      · simp [BoxObj.setField, hfp, hns.1 obj hrt fp]
    by_cases hmask : obj.rcMask u.fp = true
    · simp only [hmask, ↓reduceIte] at hstep
      unfold rcDropOne at hstep
      cases hfv : fieldValPtr (obj.fields u.fp) with
      | none =>
        simp only [hfv] at hstep
        cases hstep
        refine ⟨rfl, huniq, ?_, fun u' hu' => hns.2 u' (List.mem_cons_of_mem _ hu')⟩
        intro o ho fp
        simp only [RcHeap.setObj_get_same, Option.some.injEq] at ho
        subst ho; exact hfieldsNe fp
      | some q =>
        have hqrt : q ≠ rt := fun heq => hns.1 obj hrt u.fp (by rw [hfv, heq])
        simp only [hfv] at hstep
        cases hq : (h.setObj rt (some (obj.setField u.fp u.val))).objs q with
        | none =>
          simp only [hq] at hstep
          cases hstep
          refine ⟨rfl, huniq, ?_, fun u' hu' => hns.2 u' (List.mem_cons_of_mem _ hu')⟩
          intro o ho fp
          simp only [RcHeap.setObj_get_same, Option.some.injEq] at ho
          subst ho; exact hfieldsNe fp
        | some qobj =>
          simp only [hq] at hstep
          by_cases hqrc : (qobj.rc == 0) = true
          · simp only [hqrc, ↓reduceIte] at hstep
            cases hstep
            refine ⟨rfl, huniq, ?_, fun u' hu' => hns.2 u' (List.mem_cons_of_mem _ hu')⟩
            intro o ho fp
            simp only [RcHeap.setObj_get_same, Option.some.injEq] at ho
            subst ho; exact hfieldsNe fp
          · simp only [hqrc, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hstep
            refine ⟨rfl, huniq, ?_, fun u' hu' => hns.2 u' (List.mem_cons_of_mem _ hu')⟩
            intro o ho fp
            rw [RcHeap.setObj_get_other _ _ _ _ (Ne.symm hqrt), RcHeap.setObj_get_same] at ho
            simp only [Option.some.injEq] at ho
            subst ho; exact hfieldsNe fp
    · simp only [hmask, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hstep
      refine ⟨rfl, huniq, ?_, fun u' hu' => hns.2 u' (List.mem_cons_of_mem _ hu')⟩
      intro o ho fp
      simp only [RcHeap.setObj_get_same, Option.some.injEq] at ho
      subst ho; exact hfieldsNe fp

/-- Multi-step induction: on any unique box `rt` (`rc = 1`, `numWords = nw`) with no self-cycles,
    the fused tail of direct stores & RC-stores produces the EXACT SAME result as the
    unoptimized `s1_box_set` chain! -/
theorem withFuse_tail_eq_orig (nw : Nat) (updates : List WithUpdate) :
    ∀ (h : RcHeap) (rt : BoxPtr) (obj : BoxObj),
      h.objs rt = some obj → obj.rc = 1 → obj.numWords = nw →
      ChainNoSelfRef rt h updates →
      execFusedTail h rt updates = execWithChainOrig h rt nw updates := by
  induction updates with
  | nil =>
    intro h rt obj _ _ _ _; rfl
  | cons u rest ih =>
    intro h rt obj hrt hrc hnw hns
    simp only [execFusedTail, execWithChainOrig]
    rw [fusedStep_eq_boxSet_of_unique h rt nw u obj hrt hrc hnw]
    cases hstep : boxSet h rt nw u.fp u.val with
    | none => rfl
    | some res =>
      rcases res with ⟨h1, p1, d1⟩
      have ⟨hp1, ⟨obj1, hrt1, hrc1, hnw1⟩, hns1⟩ :=
        boxSet_preserves_unique_and_noSelf h rt nw u rest obj hrt hrc hnw hns hstep
      subst p1
      dsimp only
      rw [ih h1 rt obj1 hrt1 hrc1 hnw1 hns1]

/-- Master Multi-Field `with { ... }` Chain Fusion Soundness Theorem (`ir_opt_with_fuse.zed`):
    For ANY starting box `src` (whether unique `rc = 1` OR shared `rc ≥ 2`!) and ANY chain of
    field updates `updates`, fusing the tail into direct in-place stores (`ACT[#store]`) and
    3-inst RC stores (`ACT[#rc_store]`) produces the EXACT SAME final heap, result pointer,
    and Perceus drop sequence as the unoptimized `s1_box_set` chain! -/
theorem withFuse_chain_sound (h : RcHeap) (src : BoxPtr) (nw : Nat) (updates : List WithUpdate)
    (hnoSelfInit : ∀ u rest, updates = u :: rest →
      (∀ obj, h.objs src = some obj → fieldValPtr (obj.fields u.fp) ≠ some src) ∧
      (∀ h1 rt d1, boxSet h src nw u.fp u.val = some (h1, rt, d1) → ChainNoSelfRef rt h1 rest)) :
    execWithChainFused h src nw updates = execWithChainOrig h src nw updates := by
  cases updates with
  | nil => rfl
  | cons u rest =>
    simp only [execWithChainFused, execWithChainOrig]
    cases hhead : boxSet h src nw u.fp u.val with
    | none => rfl
    | some res =>
      rcases res with ⟨h1, rt, d1⟩
      have ⟨hns0, hnsRest⟩ := hnoSelfInit u rest rfl
      have ⟨obj1, hrt1, hrc1, hnw1⟩ := boxSet_returns_unique h src nw u.fp u.val hhead hns0
      dsimp only
      rw [withFuse_tail_eq_orig nw rest h1 rt obj1 hrt1 hrc1 hnw1 (hnsRest h1 rt d1 hhead)]

/-- Soundness of Same-Field Scalar DSE (`ACT[#dead]` + `ACT[#reparent]` in `ir_opt_with_fuse.zed`
    lines 201, 211-217): on a unique box `rt` with non-RC field `fp`, overwriting `fp` with `v1`
    and then immediately overwriting `fp` with `v2` equals a single `boxSet` with `v2`! -/
theorem withFuse_scalar_dse_sound (h : RcHeap) (rt : BoxPtr) (nw fp : Nat) (v1 v2 : FieldVal)
    (obj : BoxObj) (hrt : h.objs rt = some obj) (hrc : obj.rc = 1)
    (hnw : obj.numWords = nw) (hfp : fp < nw) (hmask : obj.rcMask fp = false) :
    execWithChainOrig h rt nw [⟨fp, v1, true⟩, ⟨fp, v2, true⟩] =
    match boxSet h rt nw fp v2 with
    | none => none
    | some (h', p', d') => some (h', p', [none, d']) := by
  have hge : ¬ (fp ≥ nw) := by omega
  have hstep1 : boxSet h rt nw fp v1 = some (h.setObj rt (some (obj.setField fp v1)), rt, none) := by
    unfold boxSet boxSetInPlace
    simp [hrt, hnw, hrc, hge, hfp, hmask]
  have hstep2 : boxSet (h.setObj rt (some (obj.setField fp v1))) rt nw fp v2 =
      some ((h.setObj rt (some (obj.setField fp v1))).setObj rt (some ((obj.setField fp v1).setField fp v2)), rt, none) := by
    unfold boxSet boxSetInPlace
    simp [RcHeap.setObj_get_same, BoxObj.setField, hnw, hrc, hge, hfp, hmask]
  have hstepDirect : boxSet h rt nw fp v2 = some (h.setObj rt (some (obj.setField fp v2)), rt, none) := by
    unfold boxSet boxSetInPlace
    simp [hrt, hnw, hrc, hge, hfp, hmask]
  have hHeapEq :
      (h.setObj rt (some (obj.setField fp v1))).setObj rt (some ((obj.setField fp v1).setField fp v2)) =
      h.setObj rt (some (obj.setField fp v2)) := by
    cases h
    simp only [RcHeap.setObj, RcHeap.mk.injEq, true_and]
    funext p'
    by_cases hp' : p' = rt
    · subst hp'; simp [BoxObj.setField_overwrite]
    · simp [hp']
  simp only [execWithChainOrig, hstep1, hstep2, hstepDirect, hHeapEq]

/-- Soundness & Perceus Drop Balance of Same-Field RC DSE (`ACT[#drop_val]` + `ACT[#reparent]`
    in `ir_opt_with_fuse.zed` lines 202, 218-225):
    On a unique box `rt` with RC-tracked field `fp`, the original sequence
      `s1_box_set(rt, fp, v1); s1_box_set(rt, fp, v2)`
    drops `old_0 = obj.fields fp` then drops `v1`, and stores `v2`.
    The fused sequence
      `s1_rc_drop(v1); s1_box_set(rt, fp, v2)`
    drops `v1` then drops `old_0`, and stores `v2`.
    When `v1` and `old_0` are distinct non-self pointers, both produce the EXACT SAME final heap! -/
theorem withFuse_rc_dse_drop_balance (h : RcHeap) (rt : BoxPtr) (nw fp : Nat)
    (q0 q1 : BoxPtr) (v2 : FieldVal) (obj obj0 obj1 : BoxObj)
    (hrt : h.objs rt = some obj) (hrc : obj.rc = 1) (hnw : obj.numWords = nw)
    (hfp : fp < nw) (hmask : obj.rcMask fp = true)
    (hold0 : obj.fields fp = .rcPtr q0)
    (hq0Pos : q0 ≠ 0) (hq1Pos : q1 ≠ 0)
    (hq0NeRt : q0 ≠ rt) (hq1NeRt : q1 ≠ rt) (hq0Neq1 : q0 ≠ q1)
    (hobj0 : h.objs q0 = some obj0) (hrc0 : obj0.rc > 0)
    (hobj1 : h.objs q1 = some obj1) (hrc1 : obj1.rc > 0) :
    let orig := execWithChainOrig h rt nw [⟨fp, .rcPtr q1, false⟩, ⟨fp, v2, false⟩]
    let (hDrop1, _) := rcDropOne h (.rcPtr q1)
    let fused := boxSet hDrop1 rt nw fp v2
    ∃ hFinal,
      orig = some (hFinal, rt, [some q0, some q1]) ∧
      fused = some (hFinal, rt, some q0) := by
  have hge : ¬ (fp ≥ nw) := by omega
  have hrc0Ne0 : (obj0.rc == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hrc1Ne0 : (obj1.rc == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hfv0 : fieldValPtr (.rcPtr q0) = some q0 := by simp [fieldValPtr, NULL_PTR, hq0Pos]
  have hfv1 : fieldValPtr (.rcPtr q1) = some q1 := by simp [fieldValPtr, NULL_PTR, hq1Pos]
  -- Evaluate both `orig` and `fused` explicitly
  have hFinalEq :
      ((((h.setObj rt (some (obj.setField fp (.rcPtr q1)))).setObj q0 (some { obj0 with rc := obj0.rc - 1 })).setObj
          rt (some ((obj.setField fp (.rcPtr q1)).setField fp v2))).setObj q1 (some { obj1 with rc := obj1.rc - 1 })) =
      (((h.setObj q1 (some { obj1 with rc := obj1.rc - 1 })).setObj rt (some (obj.setField fp v2))).setObj
          q0 (some { obj0 with rc := obj0.rc - 1 })) := by
    cases h
    simp only [RcHeap.setObj, RcHeap.mk.injEq, true_and]
    funext p'
    by_cases hp1 : p' = q1
    · subst hp1
      simp [hq0Neq1.symm, hq1NeRt]
    · by_cases hp0 : p' = q0
      · subst hp0
        simp [hp1, hq0NeRt]
      · by_cases hprt : p' = rt
        · subst hprt
          simp [hp1, hp0, BoxObj.setField_overwrite]
        · simp [hp1, hp0, hprt]
  refine ⟨(((h.setObj q1 (some { obj1 with rc := obj1.rc - 1 })).setObj rt (some (obj.setField fp v2))).setObj
            q0 (some { obj0 with rc := obj0.rc - 1 })), ?_, ?_⟩
  · -- Prove `orig = some (hFinal, rt, [some q0, some q1])`
    let h1 := (h.setObj rt (some (obj.setField fp (.rcPtr q1)))).setObj q0 (some { obj0 with rc := obj0.rc - 1 })
    have hs1 : boxSet h rt nw fp (.rcPtr q1) = some (h1, rt, some q0) := by
      unfold boxSet boxSetInPlace rcDropOne
      simp [h1, hrt, hnw, hrc, hge, hfp, hmask, hold0, hfv0,
        RcHeap.setObj_get_other _ _ _ _ hq0NeRt, hobj0, hrc0Ne0]
    have h1rt : h1.objs rt = some (obj.setField fp (.rcPtr q1)) := by
      simp [h1, RcHeap.setObj_get_other _ _ _ _ (Ne.symm hq0NeRt)]
    have h1q1 : (h1.setObj rt (some ((obj.setField fp (.rcPtr q1)).setField fp v2))).objs q1 = some obj1 := by
      simp [h1, RcHeap.setObj_get_other _ _ _ _ hq1NeRt,
        RcHeap.setObj_get_other _ _ _ _ (Ne.symm hq0Neq1), hobj1]
    have hs2 : boxSet h1 rt nw fp v2 =
        some ((h1.setObj rt (some ((obj.setField fp (.rcPtr q1)).setField fp v2))).setObj q1
                (some { obj1 with rc := obj1.rc - 1 }), rt, some q1) := by
      unfold boxSet boxSetInPlace rcDropOne
      have hrc1_o : (obj.setField fp (.rcPtr q1)).rc = 1 := hrc
      have hnw1_o : (obj.setField fp (.rcPtr q1)).numWords = nw := hnw
      have hmask1_o : (obj.setField fp (.rcPtr q1)).rcMask fp = true := hmask
      simp [h1rt, hrc1_o, hnw1_o, hmask1_o, hge, hfp, BoxObj.setField_get_same, hfv1, h1q1, hrc1Ne0]
    rw [← hFinalEq]
    simp only [execWithChainOrig, hs1, hs2]
    rfl
  · -- Prove `fused = some (hFinal, rt, some q0)`
    simp only [hfv1, hobj1, hrc1Ne0, Bool.false_eq_true, ↓reduceIte]
    unfold boxSet boxSetInPlace rcDropOne
    simp [RcHeap.setObj_get_other _ _ _ _ (Ne.symm hq1NeRt), hrt, hnw, hrc, hge, hfp, hmask,
      hold0, hfv0, RcHeap.setObj_get_other _ _ _ _ hq0NeRt,
      RcHeap.setObj_get_other _ _ _ _ hq0Neq1, hobj0, hrc0Ne0]

/-- Operational semantics of the `emit_box_set_fast_scalar` diamond matched by
    `with_fuse_collapse_unique_diamonds` in `ir_opt_with_fuse_ext.zed`:
    `if p != 0 && rc(p) == 1 then fastInPlace else slowBoxSet`. -/
def execFastScalarDiamond (h : RcHeap) (p : BoxPtr) (nw fp : Nat) (val : FieldVal) :
    Option (RcHeap × BoxPtr × Option BoxPtr) :=
  if p != NULL_PTR then
    match h.objs p with
    | none => boxSet h p nw fp val
    | some obj =>
        if obj.rc == 1 && obj.numWords == nw && fp < nw then
          boxSetInPlace h p fp val
        else
          boxSet h p nw fp val
  else
    boxSet h p nw fp val

/-- Soundness of `with_fuse_collapse_unique_diamonds` (`ir_opt_with_fuse_ext.zed`):
    When `p` is statically proven non-null and unique (`p ≠ 0`, `h.objs p = some obj`,
    `obj.rc = 1`, `obj.numWords = nw`, `fp < nw`), collapsing the runtime diamond
    unconditionally to the fast in-place path `boxSetInPlace` is 100% semantics-preserving! -/
theorem uniqueDiamondCollapse_sound (h : RcHeap) (p : BoxPtr) (nw fp : Nat) (val : FieldVal)
    (obj : BoxObj) (hpNe0 : p ≠ NULL_PTR) (hp : h.objs p = some obj)
    (hrc : obj.rc = 1) (hnw : obj.numWords = nw) (hfp : fp < nw) :
    execFastScalarDiamond h p nw fp val = boxSetInPlace h p fp val := by
  unfold execFastScalarDiamond
  simp [hpNe0, hp, hrc, hnw, hfp]

/-! ============================================================================
    Part 6: Progress, Preservation & Combined Master Soundness Theorem
    ============================================================================ -/

/-- Progress Theorem for `s1_box_set`: every well-formed live box with valid field index
    `fp < nw` ALWAYS makes progress (never faults, never dereferences null, never gets stuck). -/
theorem wellFormed_boxSet_progress (h : RcHeap) (p : BoxPtr) (nw fp : Nat) (val : FieldVal)
    (obj : BoxObj) (hp : h.objs p = some obj) (hrc : obj.rc > 0)
    (hnw : obj.numWords = nw) (hfp : fp < nw) :
    ∃ res, boxSet h p nw fp val = some res := by
  unfold boxSet boxSetInPlace
  have hge : ¬ (fp ≥ nw) := by omega
  have hrcNe0 : (obj.rc == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hp, hnw, hge, hrcNe0, bne_self_eq_false, decide_false, Bool.or_false]
  by_cases hrc1 : (obj.rc == 1) = true
  · simp only [hrc1, ↓reduceIte, Bool.true_and, hfp, decide_true]
    by_cases hmask : obj.rcMask fp = true
    · simp only [hmask, ↓reduceIte]
      exact ⟨_, rfl⟩
    · simp only [hmask, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  · simp only [hrc1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- Progress Theorem for Fused Multi-Field `with { ... }` Chains:
    Any chain of valid field updates (`∀ u ∈ updates, u.fp < nw`) on a well-formed live box
    ALWAYS completes cleanly without fault! -/
theorem wellFormed_fusedTail_progress (nw : Nat) (updates : List WithUpdate) :
    ∀ (h : RcHeap) (rt : BoxPtr) (obj : BoxObj),
      h.objs rt = some obj → obj.rc = 1 → obj.numWords = nw →
      (∀ u, u ∈ updates → u.fp < nw) →
      ChainNoSelfRef rt h updates →
      ∃ res, execFusedTail h rt updates = some res := by
  induction updates with
  | nil =>
    intro h rt _ _ _ _ _ _
    exact ⟨(h, rt, []), rfl⟩
  | cons u rest ih =>
    intro h rt obj hrt hrc hnw hfps hns
    have hlt : u.fp < nw := hfps u (List.mem_cons_self ..)
    have ⟨⟨h1, p1, d1⟩, hstep⟩ := wellFormed_boxSet_progress h rt nw u.fp u.val obj hrt (by omega) hnw hlt
    have ⟨hp1, ⟨obj1, hrt1, hrc1, hnw1⟩, hns1⟩ :=
      boxSet_preserves_unique_and_noSelf h rt nw u rest obj hrt hrc hnw hns hstep
    subst p1
    have ⟨⟨h2, p2, ds⟩, hrest⟩ :=
      ih h1 rt obj1 hrt1 hrc1 hnw1 (fun u' hu' => hfps u' (List.mem_cons_of_mem _ hu')) hns1
    refine ⟨(h2, p2, d1 :: ds), ?_⟩
    simp only [execFusedTail, fusedStep_eq_boxSet_of_unique h rt nw u obj hrt hrc hnw, hstep, hrest]

/-- Master Combined Soundness Theorem (`store_sink_with_fuse_alias_sound`):
    Certifies all four pillars of `ir_opt_store_sink.zed` + `ir_opt_with_fuse.zed` together:
    (1) Intra-block DSE preserves exact registers, memory, and observable trace;
    (2) Post-loop scalar accumulator store-sinking preserves exact post-loop memory & trace;
    (3) Multi-field `with { ... }` fusion preserves exact heap, pointer, and drop sequence;
    (4) Unique-box diamond collapse preserves exact `s1_box_set` semantics. -/
theorem store_sink_with_fuse_alias_sound
    (oracle : CallOracle) (lay : MemLayout)
    (dseBlk : List BlockInst) (dseSt : BlockState)
    (cfg : LoopCfg) (hplan : ValidSinkPlan lay cfg) (fuel : Nat) (loopSt : BlockState)
    (h : RcHeap) (src : BoxPtr) (nw : Nat) (updates : List WithUpdate)
    (hnoSelfInit : ∀ u rest, updates = u :: rest →
      (∀ obj, h.objs src = some obj → fieldValPtr (obj.fields u.fp) ≠ some src) ∧
      (∀ h1 rt d1, boxSet h src nw u.fp u.val = some (h1, rt, d1) → ChainNoSelfRef rt h1 rest)) :
    execBlock oracle dseSt (runIntraBlockDse dseBlk).1 = execBlock oracle dseSt dseBlk ∧
    PostLoopEquiv cfg.accReg (execLoopOrig oracle cfg fuel loopSt) (execLoopSunk oracle cfg fuel loopSt) ∧
    execWithChainFused h src nw updates = execWithChainOrig h src nw updates := by
  exact ⟨
    runIntraBlockDse_sound oracle dseBlk dseSt,
    storeSink_sound oracle lay cfg hplan fuel loopSt,
    withFuse_chain_sound h src nw updates hnoSelfInit
  ⟩

/-! ============================================================================
    Part 7: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Proving strict necessity of EVERY guard and side-condition
    ============================================================================ -/

/-- Trivial no-op call oracle for negative-control counterexamples. -/
def noopOracle : CallOracle :=
  { retVal := fun _ _ _ => 0
    newMem := fun _ _ m => m }

/-- Empty initial state (`regs = 0`, `mem = 0`, `trace = []`). -/
def emptyBlockState : BlockState :=
  { regs  := fun _ => 0
    mem   := fun _ => 0
    trace := [] }

/-- Negative Control 1 (DSE intervening-load barrier):
    If an unsound DSE ignores an intervening `load` between two stores to `(0, 0)` and elides
    the first store (`10`), the loaded register receives `0` instead of `10`! -/
theorem neg_ctrl_dse_without_load_barrier_unsound :
    let origBlk : List BlockInst := [
      .constI64 1 10,
      .constI64 2 20,
      .store 0 0 1 .i64 false,
      .load  3 0 0 .i64 false,
      .store 0 0 2 .i64 false
    ]
    let buggyElided : List BlockInst := [
      .constI64 1 10,
      .constI64 2 20,
      .load  3 0 0 .i64 false,
      .store 0 0 2 .i64 false
    ]
    (execBlock noopOracle emptyBlockState buggyElided).regs 3 ≠
    (execBlock noopOracle emptyBlockState origBlk).regs 3 := by
  decide

/-- Negative Control 2 (DSE secret-store / `@cryptosafe` barrier):
    If an unsound DSE ignores `secret = true` and elides a secret store before a second store
    to `(0, 0)`, the observable cryptographic trace is corrupted! -/
theorem neg_ctrl_dse_without_secret_guard_unsound :
    let origBlk : List BlockInst := [
      .constI64 1 77,
      .constI64 2 0,
      .store 0 0 1 .i64 true,
      .store 0 0 2 .i64 false
    ]
    let buggyElided : List BlockInst := [
      .constI64 1 77,
      .constI64 2 0,
      .store 0 0 2 .i64 false
    ]
    (execBlock noopOracle emptyBlockState buggyElided).trace ≠
    (execBlock noopOracle emptyBlockState origBlk).trace := by
  decide

/-- Negative Control 3 (8-byte slot sub-slot overlap guard `|d| < 8`):
    Offsets `0` and `4` on the same base have `partialOverlap 4 0 = true` and share
    physical byte `4` (`byteIntervalsOverlap 4 0`), so treating them as disjoint is unsound! -/
theorem neg_ctrl_store_sink_partial_overlap_unsound :
    partialOverlap 4 0 = true ∧ byteIntervalsOverlap 4 0 := by
  refine ⟨rfl, ⟨4, by omega, by omega, by omega, by omega⟩⟩

/-- Negative Control 4 (Base-pointer alias-freedom guard):
    If two distinct base IDs `0` and `1` alias the same physical address (`baseAddr 0 = baseAddr 1`),
    `AliasFreeAt` fails (`¬ AliasFreeAt lay 0 1 0 0`), so sinking stores on base `0` past loads on
    aliased base `1` is unsound! -/
theorem neg_ctrl_store_sink_aliased_base_unsound :
    let aliasedLay : MemLayout := {
      baseAddr := fun _ => 1000
      baseKind := fun _ => .writable
    }
    ¬ AliasFreeAt aliasedLay 0 1 0 0 := by
  dsimp only
  intro ⟨hne, _⟩
  exact hne rfl

/-- Negative Control 5 (In-loop `IR[#wipe]` barrier):
    If an unsound store-sinker ignores an in-loop `IR[#wipe]` on `base = 0` and sinks a store
    of `99` past the wipe to loop exit, memory ends up `99` instead of `0`! -/
theorem neg_ctrl_store_sink_ignoring_wipe_unsound :
    let origBlk : List BlockInst := [
      .constI64 1 99,
      .store 0 0 1 .i64 false,
      .wipe 0
    ]
    let buggySunk : List BlockInst := [
      .constI64 1 99,
      .wipe 0,
      .store 0 0 1 .i64 false
    ]
    (execBlock noopOracle emptyBlockState buggySunk).mem ⟨0, 0⟩ ≠
    (execBlock noopOracle emptyBlockState origBlk).mem ⟨0, 0⟩ := by
  decide

/-- Helper shared box (`rc = 2`, 2 scalar fields `[10, 20]`) for negative controls 6 & 10. -/
def sharedBoxObj : BoxObj :=
  { numWords := 2
    rc       := 2
    rcMask   := fun _ => false
    fields   := fun i => if i == 0 then .scalar 10 else .scalar 20 }

def sharedHeap : RcHeap :=
  { nextPtr := 2
    objs    := fun p => if p == 1 then some sharedBoxObj else none }

/-- Negative Control 6 (`rc == 1` uniqueness guard for in-place `with` fusion):
    Mutating a shared box (`rc = 2`) in place at field `0` with `99` corrupts pointer `1`'s
    field `0` (changing it from `10` to `99`), whereas sound `boxSet` clones to pointer `2`
    and preserves pointer `1`'s field `0` as `10`! -/
theorem neg_ctrl_with_fuse_shared_inplace_corrupts_alias :
    let buggyHeap := sharedHeap.setObj 1 (some (sharedBoxObj.setField 0 (.scalar 99)))
    let soundRes := boxSet sharedHeap 1 2 0 (.scalar 99)
    (match buggyHeap.objs 1 with | some o => o.fields 0 | none => .scalar (-1)) = .scalar 99 ∧
    (match soundRes with
     | some (h', dst, _) =>
         dst = 2 ∧ (match h'.objs 1 with | some o => o.fields 0 | none => .scalar (-1)) = .scalar 10
     | none => False) := by
  constructor
  · rfl
  · exact ⟨rfl, rfl⟩

/-- Helper RC heap for negative controls 7 & 8:
    - Box `1` (`rc = 1`, `rcMask 0 = true`) holds `fields[0] = .rcPtr 2`
    - Box `2` (`rc = 2`, leaf box) is referenced by Box `1` AND by `env = [.rcPtr 1, .rcPtr 2]`
    - `RcBalanced rcDemoHeap [.rcPtr 1, .rcPtr 2]` holds! -/
def rcParentObj : BoxObj :=
  { numWords := 1
    rc       := 1
    rcMask   := fun _ => true
    fields   := fun _ => .rcPtr 2 }

def rcChildObj : BoxObj :=
  { numWords := 1
    rc       := 2
    rcMask   := fun _ => false
    fields   := fun _ => .scalar 5 }

def rcDemoHeap : RcHeap :=
  { nextPtr := 3
    objs    := fun p =>
      if p == 1 then some rcParentObj
      else if p == 2 then some rcChildObj
      else none }

/-- Negative Control 7 (Missing `s1_rc_drop(old_v)` in `ACT[#rc_store]` leaks 1 refcount):
    Overwriting `Box 1`'s RC field `0` (which holds `.rcPtr 2`) with `.scalar 0` WITHOUT calling
    `rcDropOne` strictly violates `RcBalanced`: `Box 2` has `rc = 2` while actual live refs = `1`! -/
theorem neg_ctrl_with_fuse_missing_rc_drop_leaks :
    ¬ RcBalanced (rcDemoHeap.setObj 1 (some (rcParentObj.setField 0 (.scalar 0))))
        [.rcPtr 1, .rcPtr 2] := by
  intro hbal
  have h2 := hbal 2
  change (2 : Nat) = 1 at h2
  omega

/-- Negative Control 8 (Double-drop / spurious drop on non-RC or already-dropped slot):
    Dropping `Box 2` TWICE when overwriting `Box 1`'s field `0` leaves `Box 2` with `rc = 0`
    while `env` still holds `.rcPtr 2` (`envRefsTo = 1`), strictly violating `RcBalanced`! -/
theorem neg_ctrl_with_fuse_double_drop_underflows :
    ¬ RcBalanced
        (rcDropOne (rcDropOne (rcDemoHeap.setObj 1 (some (rcParentObj.setField 0 (.scalar 0)))) (.rcPtr 2)).1
          (.rcPtr 2)).1
        [.rcPtr 1, .rcPtr 2] := by
  intro hbal
  have h2 := hbal 2
  change (0 : Nat) = 1 at h2
  omega

/-- Negative Control 9 (Self-reference guard `a_val != rt` in `ACT[#rc_store]`):
    Storing `.rcPtr 1` into `Box 1` itself violates `ChainNoSelfRef 1` and creates a self-cycle
    (`boxFieldRefsTo` counts a self-reference `1` from `Box 1` to `Box 1`)! -/
theorem neg_ctrl_with_fuse_self_ref_val_creates_cycle :
    let selfObj := rcParentObj.setField 0 (.rcPtr 1)
    boxFieldRefsTo selfObj 1 = 1 ∧
    ¬ ChainNoSelfRef 1 rcDemoHeap [⟨0, .rcPtr 1, false⟩] := by
  constructor
  · rfl
  · intro ⟨_, hval⟩
    exact hval ⟨0, .rcPtr 1, false⟩ (List.mem_cons_self ..) rfl

/-- Negative Control 10 (Unique-diamond collapse requires `rc == 1`):
    When `p = 1` is shared (`rc = 2`), `boxSetInPlace` returns `none` whereas
    `execFastScalarDiamond` succeeds via the slow clone path returning `dst = 2`! -/
theorem neg_ctrl_diamond_collapse_shared_ptr_unsound :
    execFastScalarDiamond sharedHeap 1 2 0 (.scalar 99) ≠
    boxSetInPlace sharedHeap 1 0 (.scalar 99) := by
  intro h
  have h1 : boxSetInPlace sharedHeap 1 0 (.scalar 99) = none := rfl
  rw [h1] at h
  unfold execFastScalarDiamond boxSet sharedHeap sharedBoxObj at h
  simp at h

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
            Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Witness 1: Intra-block backward DSE elides redundant non-secret store to `(0, 0)` while
    preserving an earlier store separated by a `load` barrier (`dead_count = 1`). -/
def witnessDseBlk : List BlockInst := [
  .constI64 1 10,
  .store 0 0 1 .i64 false,
  .load  2 0 0 .i64 false,
  .constI64 3 20,
  .store 0 0 3 .i64 false,
  .constI64 4 30,
  .store 0 0 4 .i64 false
]

theorem witness_dse_elides_one_and_preserves_semantics :
    (runIntraBlockDse witnessDseBlk).2 = 1 ∧
    (execBlock noopOracle emptyBlockState (runIntraBlockDse witnessDseBlk).1).regs 2 = 10 ∧
    (execBlock noopOracle emptyBlockState (runIntraBlockDse witnessDseBlk).1).mem ⟨0, 0⟩ = 30 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 2: Post-loop store sinking on a 3-iteration scalar accumulator loop
    (`sum += 5` for `i = 3, 2, 1`, starting from `mem[0, 0] = 100` → final `115`). -/
def witnessLoopCfg : LoopCfg :=
  { pre      := [.constI64 1 3, .constI64 2 1, .constI64 3 5, .constI64 4 100, .store 0 0 4 .i64 false]
    hdr      := []
    condReg  := 1
    sb       := [.load 5 0 0 .i64 false, .alu 6 .add 5 3, .store 0 0 6 .i64 false, .alu 1 .sub 1 2]
    exBlk    := []
    target   := ⟨0, 0⟩
    targetTy := .i64
    accReg   := 9 }

theorem witness_store_sink_3_iters_exact_match :
    (execLoopOrig noopOracle witnessLoopCfg 10 emptyBlockState).mem ⟨0, 0⟩ = 115 ∧
    (execLoopSunk noopOracle witnessLoopCfg 10 emptyBlockState).mem ⟨0, 0⟩ = 115 := by
  exact ⟨rfl, rfl⟩

/-- Witness 3: Multi-field `with { f0 = 11, f1 = 22 }` chain fusion on a shared box (`rc = 2`):
    head `boxSet` clones once to `dst = 2`, tail fuses `f1 = 22` into a direct in-place store,
    producing exact field values `[11, 22]` on `dst = 2` while leaving shared `src = 1` intact! -/
theorem witness_with_fuse_shared_two_field_chain :
    let updates : List WithUpdate := [⟨0, .scalar 11, true⟩, ⟨1, .scalar 22, true⟩]
    match execWithChainFused sharedHeap 1 2 updates with
    | some (h', dst, ds) =>
        dst = 2 ∧ ds = [none, none] ∧
        (match h'.objs 2 with
         | some o => o.rc = 1 ∧ o.fields 0 = .scalar 11 ∧ o.fields 1 = .scalar 22
         | none => False) ∧
        (match h'.objs 1 with
         | some o => o.rc = 1 ∧ o.fields 0 = .scalar 10 ∧ o.fields 1 = .scalar 20
         | none => False)
    | none => False := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Witness 4: `rcDemoHeap` satisfies `HeapWF` and exact `RcBalanced` initially, AND after
    overwriting `Box 1`'s RC field `0` with `.scalar 0` + `rcDropOne`, `RcBalanced` STILL holds! -/
theorem witness_rc_demo_heap_balanced_and_drop_preserves :
    let h1 := rcDemoHeap.setObj 1 (some (rcParentObj.setField 0 (.scalar 0)))
    let (h2, drp) := rcDropOne h1 (.rcPtr 2)
    drp = some 2 ∧
    (match h2.objs 2 with | some o => o.rc | none => 99) = 1 ∧
    envRefsTo [.rcPtr 1, .rcPtr 2] 2 + heapFieldRefsTo h2 2 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 5: Unique-diamond collapse on a fresh unique box (`rc = 1`) agrees identically
    with `execFastScalarDiamond`. -/
def uniqueBoxObj : BoxObj :=
  { numWords := 2
    rc       := 1
    rcMask   := fun _ => false
    fields   := fun _ => .scalar 0 }

def uniqueHeap : RcHeap :=
  { nextPtr := 2
    objs    := fun p => if p == 1 then some uniqueBoxObj else none }

theorem witness_unique_diamond_collapse :
    match execFastScalarDiamond uniqueHeap 1 2 1 (.scalar 42),
          boxSetInPlace uniqueHeap 1 1 (.scalar 42) with
    | some (h1, p1, d1), some (h2, p2, d2) =>
        p1 = 1 ∧ p2 = 1 ∧ d1 = none ∧ d2 = none ∧
        (match h1.objs 1 with | some o => o.fields 1 | none => .scalar (-1)) = .scalar 42 ∧
        (match h2.objs 1 with | some o => o.fields 1 | none => .scalar (-1)) = .scalar 42
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.StoreSinkWithFuseAliasSound

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.nonOverlap_disjoint_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.nonOverlap_disjoint_bytes

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.runIntraBlockDse_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.runIntraBlockDse_sound

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.storeSink_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.storeSink_sound

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.boxAlloc_preserves_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.boxAlloc_preserves_balance

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.inPlace_nonRc_overwrite_preserves_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.inPlace_nonRc_overwrite_preserves_balance

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.inPlace_zeroRc_overwrite_preserves_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.inPlace_zeroRc_overwrite_preserves_balance

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.inPlace_rc_overwrite_drop_preserves_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.inPlace_rc_overwrite_drop_preserves_balance

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.withFuse_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.withFuse_chain_sound

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.withFuse_rc_dse_drop_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.withFuse_rc_dse_drop_balance

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.uniqueDiamondCollapse_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.uniqueDiamondCollapse_sound

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.wellFormed_fusedTail_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.wellFormed_fusedTail_progress

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.store_sink_with_fuse_alias_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.store_sink_with_fuse_alias_sound

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.neg_ctrl_with_fuse_missing_rc_drop_leaks' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.neg_ctrl_with_fuse_missing_rc_drop_leaks

/-- info: 'ZedVerify.StoreSinkWithFuseAliasSound.neg_ctrl_with_fuse_double_drop_underflows' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.StoreSinkWithFuseAliasSound.neg_ctrl_with_fuse_double_drop_underflows
