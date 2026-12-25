/-!
# LoopAlignColdResumeNoNopSound.lean

Standalone zero-trust Lean 4 formal verification of Zed's x86-64 hot-loop
alignment pass (`zed/backend/x64_full/loop_align.zed` + `loop_align_cfg.zed`).

## Scope & Main Theorems

We model a linearized x86-64 CFG with basic blocks, a `ret` boundary (`retIdx`)
separating hot code (`idx < retIdx`) from cold outlined slow/OOB fallback blocks
(`idx > retIdx`), canonical Intel multi-byte NOP sled emission (`1..9` bytes),
16-byte hot natural-loop header alignment, branch displacement relocation,
small-step byte-addressed machine semantics, and `@cryptosafe` gating:

1. **Zero Hot-Loop Resume NOPs**:
   - `cold_chain_resume_not_dominated`: In a cold-outlined CFG where cold blocks
     (`> retIdx`) are entered from a hot guard block reachable without visiting
     a hot join `tgt < retIdx`, `tgt` never dominates any block in a transitive
     cold chain.
   - `zero_hot_loop_resume_nops` & `zero_hot_loop_resume_nops_cold_chain`: Any
     hot join block (`tgt < retIdx`) targeted by backward jumps from cold blocks
     (`src > retIdx`) or transitive cold chains with no hot back-edge is never
     classified as a natural loop header and receives `0` padding NOP bytes.
2. **True Natural Loop Header Preservation**:
   - `true_natural_loop_header_aligned_16`: Every natural loop whose back-edge
     originates in hot code (`src < retIdx ∧ tgt ≤ src ∧ Dominates cfg tgt src`)
     with `0 < tgt < retIdx` is aligned to `16` bytes (`alignedPc % 16 = 0`)
     when `cryptosafe = false`, and receives `0` padding when `cryptosafe = true`.
3. **Semantic Equivalence & Jump-Target Relocation Soundness**:
   - `emitNopPad_length`: Canonical Intel multi-byte NOP sled emission produces
     the exact requested byte count.
   - `jump_target_relocation_sound`: Post-padding offsets equal `origPc + cumPad`,
     are strictly monotone, and every patched branch displacement maps the
     branch's post-padding fall-through offset to the exact post-padding target
     instruction offset.
   - `remapRelocOff_matches_alignedPc`: Relocation offset remapping agrees with
     exact post-padding instruction offsets.
   - `single_step_simulation` & `multi_step_trace_equivalence`: Small-step
     bisimulation proving that inserting NOP sleds and patching jump
     displacements preserves exact architectural state (`regs`, `flag`, `mem`,
     `halted`) and observable trace semantics across arbitrary execution lengths.
4. **`@cryptosafe` Invariance**:
   - `cryptosafe_bit_identical`: When `cryptosafe = true`, zero padding is
     emitted, every offset and displacement is unchanged, and the output byte
     stream is bit-identical to the input byte stream.

Verification command:
  `lean --trust=0 -DwarningAsError=true verify/lean/LoopAlignColdResumeNoNopSound.lean`
-/

namespace LoopAlignColdResumeNoNopSound

/-! ## Section 1: Canonical Intel Multi-Byte NOP Encoding (`1..9` bytes) -/

/-- Canonical Intel SDM Vol. 2B Table 4-12 multi-byte NOP encodings (`1..9` bytes),
    mirroring `encode_canonical_nop` in `zed/backend/x64_full/loop_align.zed`. -/
def encodeCanonicalNop (len : Nat) : List UInt8 :=
  match len with
  | 1 => [0x90]
  | 2 => [0x66, 0x90]
  | 3 => [0x0F, 0x1F, 0x00]
  | 4 => [0x0F, 0x1F, 0x40, 0x00]
  | 5 => [0x0F, 0x1F, 0x44, 0x00, 0x00]
  | 6 => [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00]
  | 7 => [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 8 => [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 9 => [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _ => []

theorem encodeCanonicalNop_length (len : Nat) (hlo : 1 ≤ len) (hhi : len ≤ 9) :
    (encodeCanonicalNop len).length = len := by
  have : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5 ∨
         len = 6 ∨ len = 7 ∨ len = 8 ∨ len = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Emits minimal-instruction canonical Intel NOP padding of `n` bytes,
    mirroring `emit_nop_pad` in `zed/backend/x64_full/loop_align.zed`. -/
def emitNopPad (n : Nat) : List UInt8 :=
  if n = 0 then
    []
  else if n ≥ 9 then
    encodeCanonicalNop 9 ++ emitNopPad (n - 9)
  else
    encodeCanonicalNop n
termination_by n
decreasing_by
  omega

theorem emitNopPad_zero : emitNopPad 0 = [] := by
  unfold emitNopPad
  simp

theorem emitNopPad_length (n : Nat) : (emitNopPad n).length = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold emitNopPad
    split
    · next h => subst h; rfl
    · next h =>
      split
      · next hge =>
        rw [List.length_append]
        have h1 : (encodeCanonicalNop 9).length = 9 :=
          encodeCanonicalNop_length 9 (by omega) (by omega)
        have h2 : (emitNopPad (n - 9)).length = n - 9 := ih (n - 9) (by omega)
        omega
      · next hlt9 =>
        exact encodeCanonicalNop_length n (by omega) (by omega)

/-- Number of canonical NOP instructions emitted for `n` padding bytes. -/
def nopInstCount (n : Nat) : Nat :=
  if n = 0 then 0 else (n + 8) / 9

theorem nopInstCount_zero : nopInstCount 0 = 0 := rfl

theorem nopInstCount_pos {n : Nat} (h : 0 < n) : 0 < nopInstCount n := by
  unfold nopInstCount
  have hne : n ≠ 0 := by omega
  simp [hne]
  omega

/-! ## Section 2: Linearized x86-64 CFG, Hot/Cold Regions & Dominance -/

/-- A basic block in a linearized x86-64 CFG. -/
structure BasicBlock where
  id : Nat
  succs : List Nat
  deriving DecidableEq, Repr

/-- Linearized x86-64 CFG with a `ret` boundary `retIdx` separating hot blocks
    (`id < retIdx`) from cold outlined slow/OOB fallback blocks (`id > retIdx`). -/
structure LinearCFG where
  blocks : List BasicBlock
  retIdx : Nat
  deriving DecidableEq, Repr

/-- Hot region: strictly before the `ret` boundary. -/
def isHot (retIdx idx : Nat) : Prop := idx < retIdx

/-- Cold outlined region: strictly after the `ret` boundary. -/
def isCold (retIdx idx : Nat) : Prop := retIdx < idx

/-- Directed CFG edge `u → v`. -/
def Edge (cfg : LinearCFG) (u v : Nat) : Prop :=
  ∃ b ∈ cfg.blocks, b.id = u ∧ v ∈ b.succs

/-- Directed path from `u` to `v` in `cfg` avoiding an optional forbidden block
    `forbid`, mirroring `bfs_avoid` in `zed/backend/x64_full/loop_align_cfg.zed`. -/
inductive PathAvoiding (cfg : LinearCFG) (forbid : Option Nat) : Nat → Nat → Prop where
  | refl (u : Nat) (h : forbid ≠ some u) : PathAvoiding cfg forbid u u
  | step {u w v : Nat}
      (hu : forbid ≠ some u)
      (hedge : Edge cfg u w)
      (hrest : PathAvoiding cfg forbid w v) :
      PathAvoiding cfg forbid u v

theorem PathAvoiding.trans {cfg : LinearCFG} {forbid : Option Nat} {u w v : Nat}
    (h1 : PathAvoiding cfg forbid u w) (h2 : PathAvoiding cfg forbid w v) :
    PathAvoiding cfg forbid u v := by
  induction h1 with
  | refl _ _ => exact h2
  | step hu hedge _ ih => exact PathAvoiding.step hu hedge (ih h2)

/-- Standard reachability from entry block `0`. -/
def Reachable (cfg : LinearCFG) (v : Nat) : Prop :=
  PathAvoiding cfg none 0 v

/-- Exact CFG dominance: `d` dominates `u` iff `u` is reachable from entry `0`
    and no path from `0` to `u` avoids `d`. -/
def Dominates (cfg : LinearCFG) (d u : Nat) : Prop :=
  Reachable cfg u ∧ ¬ PathAvoiding cfg (some d) 0 u

/-- A transitive cold chain from `c0` to `ck` where every block on the chain
    lies strictly in the cold outlined region (`retIdx < b`). -/
inductive ColdChain (cfg : LinearCFG) : Nat → Nat → Prop where
  | single {c : Nat} (hc : isCold cfg.retIdx c) : ColdChain cfg c c
  | cons {c w k : Nat}
      (hc : isCold cfg.retIdx c)
      (hedge : Edge cfg c w)
      (hrest : ColdChain cfg w k) :
      ColdChain cfg c k

theorem coldChain_avoids_hot {cfg : LinearCFG} {tgt c0 ck : Nat}
    (htgt : isHot cfg.retIdx tgt)
    (hchain : ColdChain cfg c0 ck) :
    PathAvoiding cfg (some tgt) c0 ck := by
  induction hchain with
  | single hc =>
    apply PathAvoiding.refl
    intro heq
    have : tgt = _ := Option.some.inj heq
    unfold isHot isCold at *
    omega
  | cons hc hedge _ ih =>
    apply PathAvoiding.step _ hedge ih
    intro heq
    have : tgt = _ := Option.some.inj heq
    unfold isHot isCold at *
    omega

/-- **Theorem (Transitive Cold-Chain Non-Dominance)**:
    If a cold block `ck > retIdx` is reached via a transitive cold chain from
    cold entry `c0 > retIdx`, and `c0` is entered via a branch from a hot guard
    block `guard` that is reachable from entry `0` without visiting hot join
    `tgt < retIdx`, then `tgt` NEVER dominates `ck`. -/
theorem cold_chain_resume_not_dominated
    {cfg : LinearCFG} {tgt guard c0 ck : Nat}
    (htgt : isHot cfg.retIdx tgt)
    (hguard_reach : PathAvoiding cfg (some tgt) 0 guard)
    (hguard_ne : guard ≠ tgt)
    (hguard_to_cold : Edge cfg guard c0)
    (hchain : ColdChain cfg c0 ck) :
    ¬ Dominates cfg tgt ck := by
  intro ⟨_, hno_avoid⟩
  apply hno_avoid
  have hcold_path : PathAvoiding cfg (some tgt) c0 ck :=
    coldChain_avoids_hot htgt hchain
  have hstep : PathAvoiding cfg (some tgt) guard ck :=
    PathAvoiding.step (by intro heq; exact hguard_ne (Option.some.inj heq).symm)
      hguard_to_cold hcold_path
  exact PathAvoiding.trans hguard_reach hstep

/-! ## Section 3: Natural Loop Header Classification & Hot/Cold Filtering -/

/-- A true hot natural-loop back-edge: `src` is in hot code (`src < retIdx`),
    jumps backward or to itself (`tgt ≤ src`), has a CFG edge `src → tgt`,
    and `tgt` dominates `src`. -/
def IsHotBackEdge (cfg : LinearCFG) (src tgt : Nat) : Prop :=
  isHot cfg.retIdx src ∧ tgt ≤ src ∧ Edge cfg src tgt ∧ Dominates cfg tgt src

/-- Specification of a true natural loop header eligible for 16-byte alignment:
    non-entry hot block (`0 < tgt < retIdx`) with at least one hot back-edge. -/
def IsNaturalLoopHeader (cfg : LinearCFG) (tgt : Nat) : Prop :=
  0 < tgt ∧ isHot cfg.retIdx tgt ∧ ∃ src, IsHotBackEdge cfg src tgt

/-- Soundness and completeness contract for a computable dominance oracle `dom`
    (instantiated by `bfs_avoid` in `loop_align_cfg.zed`). -/
def DomOracleExact (cfg : LinearCFG) (dom : Nat → Nat → Bool) : Prop :=
  ∀ d u, dom d u = true ↔ Dominates cfg d u

/-- Computable check for whether block `tgt` has a hot natural-loop back-edge. -/
def hasHotBackEdgeBool (cfg : LinearCFG) (dom : Nat → Nat → Bool) (tgt : Nat) : Bool :=
  cfg.blocks.any fun b =>
    decide (b.id < cfg.retIdx) &&
    decide (tgt ≤ b.id) &&
    b.succs.contains tgt &&
    dom tgt b.id

/-- Computable alignment header classifier gated by `cryptosafe`. -/
def isAlignedHeader (cfg : LinearCFG) (dom : Nat → Nat → Bool)
    (cryptosafe : Bool) (tgt : Nat) : Bool :=
  !cryptosafe && decide (0 < tgt) && decide (tgt < cfg.retIdx) && hasHotBackEdgeBool cfg dom tgt

theorem hasHotBackEdgeBool_iff
    {cfg : LinearCFG} {dom : Nat → Nat → Bool}
    (hdom : DomOracleExact cfg dom) (tgt : Nat) :
    hasHotBackEdgeBool cfg dom tgt = true ↔ ∃ src, IsHotBackEdge cfg src tgt := by
  unfold hasHotBackEdgeBool IsHotBackEdge Edge isHot
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
  constructor
  · rintro ⟨b, hb_mem, ⟨⟨⟨hhot, hle⟩, hsucc⟩, hdom_b⟩⟩
    exact ⟨b.id, hhot, hle, ⟨b, hb_mem, rfl, hsucc⟩, (hdom tgt b.id).mp hdom_b⟩
  · rintro ⟨src, hhot, hle, ⟨b, hb_mem, rfl, hsucc⟩, hdom_src⟩
    exact ⟨b, hb_mem, ⟨⟨⟨hhot, hle⟩, hsucc⟩, (hdom tgt b.id).mpr hdom_src⟩⟩

theorem isAlignedHeader_iff_true
    {cfg : LinearCFG} {dom : Nat → Nat → Bool}
    (hdom : DomOracleExact cfg dom) (tgt : Nat) :
    isAlignedHeader cfg dom false tgt = true ↔ IsNaturalLoopHeader cfg tgt := by
  unfold isAlignedHeader IsNaturalLoopHeader isHot
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  rw [hasHotBackEdgeBool_iff hdom]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem isAlignedHeader_cryptosafe_false
    (cfg : LinearCFG) (dom : Nat → Nat → Bool) (tgt : Nat) :
    isAlignedHeader cfg dom true tgt = false := by
  unfold isAlignedHeader
  rfl

/-- Any backward edge originating from a cold block (`src > retIdx`) is never
    a hot back-edge. -/
theorem cold_back_edge_not_hot {cfg : LinearCFG} {src tgt : Nat}
    (hcold : isCold cfg.retIdx src) :
    ¬ IsHotBackEdge cfg src tgt := by
  intro ⟨hhot, _, _, _⟩
  unfold isCold isHot at *
  omega

/-- If a hot join block `tgt < retIdx` has no hot back-edge (for example, its
    only backward incoming edges are cold-fallback resume jumps from `src > retIdx`
    or transitive cold chains), `isAlignedHeader` is always `false`. -/
theorem cold_resume_target_never_header
    {cfg : LinearCFG} {dom : Nat → Nat → Bool}
    (hdom : DomOracleExact cfg dom)
    (cryptosafe : Bool) {tgt : Nat}
    (hno_hot : ∀ src, isHot cfg.retIdx src → tgt ≤ src → Edge cfg src tgt → ¬ Dominates cfg tgt src) :
    isAlignedHeader cfg dom cryptosafe tgt = false := by
  cases cryptosafe with
  | true => exact isAlignedHeader_cryptosafe_false cfg dom tgt
  | false =>
    cases h : isAlignedHeader cfg dom false tgt with
    | false => rfl
    | true =>
      exfalso
      have ⟨_, _, src, hhot, hle, hedge, hdom_src⟩ := (isAlignedHeader_iff_true hdom tgt).mp h
      exact hno_hot src hhot hle hedge hdom_src

/-! ## Section 4: 16-Byte Padding Arithmetic & Instruction-Stream Layout Plan -/

/-- Bytes needed to advance byte offset `cur` to the next 16-byte boundary. -/
def padTo16 (cur : Nat) : Nat :=
  (16 - cur % 16) % 16

theorem padTo16_lt_16 (cur : Nat) : padTo16 cur < 16 := by
  unfold padTo16
  omega

theorem padTo16_aligned (cur : Nat) : (cur + padTo16 cur) % 16 = 0 := by
  unfold padTo16
  omega

theorem padTo16_zero_iff (cur : Nat) : padTo16 cur = 0 ↔ cur % 16 = 0 := by
  unfold padTo16
  omega

/-- Abstract x86-64 instruction operation for trace semantics and relocation. -/
inductive Op where
  | nop
  | alu (dst src : Nat) (imm : Int)
  | cmp (lhs rhs : Nat)
  | jmp (tgtIdx : Nat)
  | jcc (tgtIdx : Nat)
  | ret
  deriving DecidableEq, Repr

/-- A single decoded instruction in a linearized x86-64 function stream. -/
structure Inst where
  blockId : Nat
  isBlockStart : Bool
  size : Nat
  hsize : 0 < size
  op : Op
  origDisp : Int
  rawBytes : List UInt8
  encodeWithDisp : Int → List UInt8
  hraw : encodeWithDisp origDisp = rawBytes
  hencLen : ∀ d, (encodeWithDisp d).length = size

/-- Optional target instruction index of a local branch instruction. -/
def Inst.branchTarget (i : Inst) : Option Nat :=
  match i.op with
  | Op.jmp t => some t
  | Op.jcc t => some t
  | _ => none

/-- Original byte offset of instruction `k` (sum of sizes of instructions `0..k-1`). -/
def origPcAt : List Inst → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | i :: rest, k + 1 => i.size + origPcAt rest k

/-- Total original byte length of an instruction stream. -/
def origCodeLen : List Inst → Nat
  | [] => 0
  | i :: rest => i.size + origCodeLen rest

theorem origPcAt_zero (insts : List Inst) : origPcAt insts 0 = 0 := by
  cases insts <;> rfl

theorem origPcAt_succ_le (insts : List Inst) (k : Nat) (hk : k < insts.length) :
    origPcAt insts (k + 1) = origPcAt insts k + (insts[k]).size := by
  induction insts generalizing k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero => simp [origPcAt, origPcAt_zero]
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [origPcAt, List.getElem_cons_succ]
      rw [ih k' hk]
      omega

theorem origPcAt_strict_mono (insts : List Inst) {i j : Nat}
    (hij : i < j) (hj : j ≤ insts.length) :
    origPcAt insts i < origPcAt insts j := by
  induction insts generalizing i j with
  | nil => simp at hj; omega
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [origPcAt]
        have hpos : 0 < hd.size := hd.hsize
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [origPcAt]
        simp only [List.length_cons] at hj
        have hlt := ih (i := i') (j := j') (by omega) (by omega)
        omega

/-- Functional alignment layout planner computing exact `(padAt, alignedPc)`
    for every instruction in a single forward pass, mirroring `plan_unit_align`
    in `zed/backend/x64_full/loop_align.zed`. -/
def planAux (isHdr : Nat → Bool) (cur : Nat) : List Inst → List (Nat × Nat)
  | [] => []
  | i :: rest =>
    let pad := if i.isBlockStart && isHdr i.blockId then padTo16 cur else 0
    let apc := cur + pad
    (pad, apc) :: planAux isHdr (apc + i.size) rest

/-- Full layout plan starting at byte offset `0`. -/
def planAlign (isHdr : Nat → Bool) (insts : List Inst) : List (Nat × Nat) :=
  planAux isHdr 0 insts

theorem planAux_length (isHdr : Nat → Bool) (cur : Nat) (insts : List Inst) :
    (planAux isHdr cur insts).length = insts.length := by
  induction insts generalizing cur with
  | nil => rfl
  | cons i rest ih => simp [planAux, ih]

theorem planAlign_length (isHdr : Nat → Bool) (insts : List Inst) :
    (planAlign isHdr insts).length = insts.length :=
  planAux_length isHdr 0 insts

/-- Padding bytes inserted immediately before instruction `k`. -/
def padAt (isHdr : Nat → Bool) (insts : List Inst) (k : Nat) : Nat :=
  ((planAlign isHdr insts).getD k (0, 0)).1

/-- Post-padding byte offset of instruction `k`. -/
def alignedPcAt (isHdr : Nat → Bool) (insts : List Inst) (k : Nat) : Nat :=
  ((planAlign isHdr insts).getD k (0, 0)).2

/-- Cumulative padding bytes inserted at instructions `0..k` (inclusive). -/
def cumPadAux (plan : List (Nat × Nat)) : Nat → Nat
  | 0 => match plan with
         | [] => 0
         | (p, _) :: _ => p
  | k + 1 => match plan with
             | [] => 0
             | (p, _) :: rest => p + cumPadAux rest k

def cumPadAt (isHdr : Nat → Bool) (insts : List Inst) (k : Nat) : Nat :=
  cumPadAux (planAlign isHdr insts) k

/-- Total padding bytes inserted across the entire instruction stream. -/
def totalPadBytes (isHdr : Nat → Bool) (insts : List Inst) : Nat :=
  ((planAlign isHdr insts).map Prod.fst).foldl (· + ·) 0

/-- Key structural invariant of `planAux`: for every `k < insts.length`,
    entry `k` has `alignedPc = cur + origPcAt insts k + cumPadAux plan k`. -/
theorem planAux_spec (isHdr : Nat → Bool) (cur : Nat) (insts : List Inst) (k : Nat)
    (hk : k < insts.length) :
    let plan := planAux isHdr cur insts
    let entry := plan.getD k (0, 0)
    let inst := insts[k]
    entry.2 = cur + origPcAt insts k + cumPadAux plan k ∧
    (inst.isBlockStart = false ∨ isHdr inst.blockId = false → entry.1 = 0) ∧
    (inst.isBlockStart = true → isHdr inst.blockId = true → entry.2 % 16 = 0) := by
  induction insts generalizing cur k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero =>
      simp only [planAux, List.getD_cons_zero, origPcAt, cumPadAux, List.getElem_cons_zero]
      refine ⟨?_, ?_, ?_⟩
      · omega
      · intro hcond
        rcases hcond with h1 | h2
        · simp [h1]
        · simp [h2]
      · intro h1 h2
        simp only [h1, h2, Bool.and_self, ↓reduceIte]
        exact padTo16_aligned cur
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [planAux, List.getD_cons_succ, origPcAt, cumPadAux, List.getElem_cons_succ]
      let pad0 := if i.isBlockStart && isHdr i.blockId then padTo16 cur else 0
      have ⟨hpos, hzero, halign⟩ := ih (cur + pad0 + i.size) k' hk
      refine ⟨?_, hzero, halign⟩
      dsimp only [pad0] at hpos
      omega

theorem alignedPcAt_eq_origPcAt_add_cumPad (isHdr : Nat → Bool) (insts : List Inst)
    {k : Nat} (hk : k < insts.length) :
    alignedPcAt isHdr insts k = origPcAt insts k + cumPadAt isHdr insts k := by
  have ⟨h, _, _⟩ := planAux_spec isHdr 0 insts k hk
  simpa [alignedPcAt, planAlign, cumPadAt] using h

/-- Step relation between consecutive aligned PCs:
    `alignedPcAt (k + 1) = alignedPcAt k + size k + padAt (k + 1)`. -/
theorem planAux_next_pc (isHdr : Nat → Bool) (cur : Nat) (insts : List Inst) (k : Nat)
    (hk : k + 1 < insts.length) :
    ((planAux isHdr cur insts).getD (k + 1) (0, 0)).2 =
      ((planAux isHdr cur insts).getD k (0, 0)).2 +
      (insts[k]'(by omega)).size +
      ((planAux isHdr cur insts).getD (k + 1) (0, 0)).1 := by
  induction insts generalizing cur k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero =>
      cases rest with
      | nil => simp at hk
      | cons i2 rest2 =>
        simp only [planAux, List.getD_cons_zero, List.getD_cons_succ, List.getElem_cons_zero]
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [planAux, List.getD_cons_succ, List.getElem_cons_succ]
      let pad0 := if i.isBlockStart && isHdr i.blockId then padTo16 cur else 0
      exact ih (cur + pad0 + i.size) k' hk

theorem alignedPcAt_succ (isHdr : Nat → Bool) (insts : List Inst) {k : Nat}
    (hk : k + 1 < insts.length) :
    alignedPcAt isHdr insts (k + 1) =
      alignedPcAt isHdr insts k + (insts[k]'(by omega)).size + padAt isHdr insts (k + 1) := by
  exact planAux_next_pc isHdr 0 insts k hk

theorem alignedPcAt_strict_mono (isHdr : Nat → Bool) (insts : List Inst) {i j : Nat}
    (hij : i < j) (hj : j < insts.length) :
    alignedPcAt isHdr insts i < alignedPcAt isHdr insts j := by
  induction j with
  | zero => omega
  | succ j' ih =>
    have hstep := alignedPcAt_succ isHdr insts (k := j') hj
    have hpos : 0 < (insts[j']'(by omega)).size := (insts[j']'(by omega)).hsize
    by_cases heq : i = j'
    · subst heq; omega
    · have hlt : i < j' := by omega
      have hrec := ih hlt (by omega)
      omega

/-! ## Section 5: Main Theorem 1 — Zero Hot-Loop Resume NOPs -/

/-- **Main Theorem 1 (Zero Hot-Loop Resume NOPs)**:
    For any hot join block `tgt < cfg.retIdx` that is resumed into from a cold
    block (`src > retIdx`) or transitive cold chain and has no hot back-edge,
    `tgt` is NEVER classified as a natural loop header and receives `0` padding
    NOP bytes at its block entry instruction `k`. -/
theorem zero_hot_loop_resume_nops
    {cfg : LinearCFG} {dom : Nat → Nat → Bool}
    (hdom : DomOracleExact cfg dom)
    (cryptosafe : Bool)
    (insts : List Inst) {k tgt : Nat}
    (hk : k < insts.length)
    (hblk : (insts[k]).blockId = tgt)
    (hno_hot : ∀ src, isHot cfg.retIdx src → tgt ≤ src → Edge cfg src tgt → ¬ Dominates cfg tgt src) :
    isAlignedHeader cfg dom cryptosafe tgt = false ∧
    padAt (isAlignedHeader cfg dom cryptosafe) insts k = 0 := by
  have hnot_hdr : isAlignedHeader cfg dom cryptosafe tgt = false :=
    cold_resume_target_never_header hdom cryptosafe hno_hot
  refine ⟨hnot_hdr, ?_⟩
  have ⟨_, hzero, _⟩ := planAux_spec (isAlignedHeader cfg dom cryptosafe) 0 insts k hk
  apply hzero
  right
  rw [hblk]
  exact hnot_hdr

/-- Corollary combining transitive cold-chain non-dominance with zero NOPs:
    if a hot join block `tgt < retIdx` only has incoming backward edges from a
    cold fallback chain (`src > retIdx`), then `tgt` neither dominates the cold
    chain nor receives any padding NOP bytes. -/
theorem zero_hot_loop_resume_nops_cold_chain
    {cfg : LinearCFG} {dom : Nat → Nat → Bool}
    (hdom : DomOracleExact cfg dom)
    (cryptosafe : Bool)
    (insts : List Inst) {k tgt guard c0 ck : Nat}
    (hk : k < insts.length)
    (hblk : (insts[k]).blockId = tgt)
    (htgt : isHot cfg.retIdx tgt)
    (hguard_reach : PathAvoiding cfg (some tgt) 0 guard)
    (hguard_ne : guard ≠ tgt)
    (hguard_to_cold : Edge cfg guard c0)
    (hchain : ColdChain cfg c0 ck)
    (honly_cold_back : ∀ src, isHot cfg.retIdx src → tgt ≤ src → ¬ Edge cfg src tgt) :
    ¬ Dominates cfg tgt ck ∧
    isAlignedHeader cfg dom cryptosafe tgt = false ∧
    padAt (isAlignedHeader cfg dom cryptosafe) insts k = 0 := by
  have hndom := cold_chain_resume_not_dominated htgt hguard_reach hguard_ne hguard_to_cold hchain
  have hzero := zero_hot_loop_resume_nops hdom cryptosafe insts hk hblk (fun src hhot hle hedge =>
    False.elim (honly_cold_back src hhot hle hedge))
  exact ⟨hndom, hzero.1, hzero.2⟩

/-! ## Section 6: Main Theorem 2 — True Natural Loop Header Preservation -/

/-- **Main Theorem 2 (True Natural Loop Header Preservation)**:
    Every natural loop header `tgt` (`0 < tgt < cfg.retIdx`) whose back-edge
    originates in hot code (`src < cfg.retIdx ∧ tgt ≤ src ∧ Edge cfg src tgt ∧
    Dominates cfg tgt src`) IS aligned to `16` bytes (`alignedPc % 16 = 0`)
    when `cryptosafe = false`, and receives `0` padding bytes when
    `cryptosafe = true`. -/
theorem true_natural_loop_header_aligned_16
    {cfg : LinearCFG} {dom : Nat → Nat → Bool}
    (hdom : DomOracleExact cfg dom)
    (insts : List Inst) {k src tgt : Nat}
    (hk : k < insts.length)
    (hblk : (insts[k]).blockId = tgt)
    (hstart : (insts[k]).isBlockStart = true)
    (htgt_pos : 0 < tgt)
    (htgt_hot : isHot cfg.retIdx tgt)
    (hsrc_hot : isHot cfg.retIdx src)
    (hle : tgt ≤ src)
    (hedge : Edge cfg src tgt)
    (hdom_st : Dominates cfg tgt src) :
    isAlignedHeader cfg dom false tgt = true ∧
    alignedPcAt (isAlignedHeader cfg dom false) insts k % 16 = 0 ∧
    padAt (isAlignedHeader cfg dom true) insts k = 0 := by
  have hhdr : isAlignedHeader cfg dom false tgt = true := by
    rw [isAlignedHeader_iff_true hdom]
    exact ⟨htgt_pos, htgt_hot, ⟨src, hsrc_hot, hle, hedge, hdom_st⟩⟩
  have ⟨_, _, halign⟩ := planAux_spec (isAlignedHeader cfg dom false) 0 insts k hk
  have hal : alignedPcAt (isAlignedHeader cfg dom false) insts k % 16 = 0 := by
    apply halign hstart
    rw [hblk]
    exact hhdr
  have ⟨_, hzero_cs, _⟩ := planAux_spec (isAlignedHeader cfg dom true) 0 insts k hk
  have hpad_cs : padAt (isAlignedHeader cfg dom true) insts k = 0 := by
    apply hzero_cs
    right
    exact isAlignedHeader_cryptosafe_false cfg dom (insts[k]).blockId
  exact ⟨hhdr, hal, hpad_cs⟩

/-! ## Section 7: Jump-Target Relocation Soundness & Byte-Stream Emission -/

/-- Patched relative branch displacement for instruction `k`:
    if `insts[k]` is a local branch targeting instruction `tgt`, computes
    `alignedPc tgt - (alignedPc k + size k)`; otherwise keeps `origDisp`. -/
def patchedDisp (isHdr : Nat → Bool) (insts : List Inst) (k : Nat) : Int :=
  match insts[k]? with
  | none => 0
  | some inst =>
    match inst.branchTarget with
    | none => inst.origDisp
    | some tgt =>
      (alignedPcAt isHdr insts tgt : Int) -
      ((alignedPcAt isHdr insts k + inst.size : Nat) : Int)

/-- **Main Theorem 3a (Jump-Target Relocation Soundness)**:
    For every local branch instruction `k` targeting instruction `tgt`,
    applying the patched displacement from the post-padding fall-through PC
    lands on the exact post-padding target instruction offset `alignedPcAt tgt`. -/
theorem jump_target_relocation_sound
    (isHdr : Nat → Bool) (insts : List Inst) {k tgt : Nat}
    (hk : k < insts.length)
    (htgt_op : (insts[k]).branchTarget = some tgt) :
    ((alignedPcAt isHdr insts k + (insts[k]).size : Nat) : Int) +
      patchedDisp isHdr insts k =
    (alignedPcAt isHdr insts tgt : Int) := by
  unfold patchedDisp
  rw [List.getElem?_eq_getElem hk]
  dsimp only
  rw [htgt_op]
  dsimp only
  omega

/-- Relocation offset remapping mirroring `remap_reloc_offs` in `loop_align.zed`:
    adds the padding of every instruction whose original offset is `≤ r`. -/
def remapRelocOffAux (plan : List (Nat × Nat)) (insts : List Inst) (baseOff r : Nat) : Nat :=
  match plan, insts with
  | (p, _) :: prest, i :: irest =>
    (if baseOff ≤ r then p else 0) + remapRelocOffAux prest irest (baseOff + i.size) r
  | _, _ => 0

def remapRelocOff (isHdr : Nat → Bool) (insts : List Inst) (r : Nat) : Nat :=
  r + remapRelocOffAux (planAlign isHdr insts) insts 0 r

theorem remapRelocOffAux_eq_cumPadAux
    (isHdr : Nat → Bool) (cur baseOff : Nat) (insts : List Inst) (k : Nat)
    (hk : k < insts.length) :
    remapRelocOffAux (planAux isHdr cur insts) insts baseOff (baseOff + origPcAt insts k) =
      cumPadAux (planAux isHdr cur insts) k := by
  induction insts generalizing cur baseOff k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero =>
      simp only [planAux, origPcAt, Nat.add_zero, remapRelocOffAux, Nat.le_refl, ↓reduceIte, cumPadAux]
      have htail : ∀ (c b : Nat) (rs : List Inst) (r : Nat),
          r < b → remapRelocOffAux (planAux isHdr c rs) rs b r = 0 := by
        intro c b rs r hr
        induction rs generalizing c b with
        | nil => rfl
        | cons x xs ihx =>
          simp only [planAux, remapRelocOffAux]
          have hnot : ¬ (b ≤ r) := by omega
          simp only [hnot, ↓reduceIte, Nat.zero_add]
          exact ihx _ _ (by omega)
      have hlt : baseOff < baseOff + i.size := by have := i.hsize; omega
      rw [htail _ _ _ _ hlt, Nat.add_zero]
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [planAux, origPcAt, remapRelocOffAux, cumPadAux]
      have hle : baseOff ≤ baseOff + (i.size + origPcAt rest k') := by omega
      simp only [hle, ↓reduceIte]
      have hrew : baseOff + (i.size + origPcAt rest k') = (baseOff + i.size) + origPcAt rest k' := by
        omega
      rw [hrew]
      congr 1
      let pad0 := if i.isBlockStart && isHdr i.blockId then padTo16 cur else 0
      exact ih (cur + pad0 + i.size) (baseOff + i.size) k' hk

/-- **Relocation Map Exactness**:
    `remapRelocOff` maps the original byte offset `origPcAt insts k` of any
    instruction `k` to its exact post-padding byte offset `alignedPcAt insts k`. -/
theorem remapRelocOff_matches_alignedPc
    (isHdr : Nat → Bool) (insts : List Inst) {k : Nat} (hk : k < insts.length) :
    remapRelocOff isHdr insts (origPcAt insts k) = alignedPcAt isHdr insts k := by
  unfold remapRelocOff
  have h := remapRelocOffAux_eq_cumPadAux isHdr 0 0 insts k hk
  simp only [Nat.zero_add] at h
  rw [alignedPcAt_eq_origPcAt_add_cumPad isHdr insts hk]
  simp only [planAlign, cumPadAt, h]

/-- Original byte stream emitted by concatenating each instruction's raw bytes. -/
def emitOrigBytes (insts : List Inst) : List UInt8 :=
  insts.flatMap fun i => i.rawBytes

/-- Aligned byte stream emitted by prepending `emitNopPad (padAt k)` and
    encoding each instruction with its relocated displacement `patchedDisp k`. -/
def emitAlignedBytesAux (isHdr : Nat → Bool) (allInsts : List Inst) (k : Nat) :
    List Inst → List UInt8
  | [] => []
  | i :: rest =>
    emitNopPad (padAt isHdr allInsts k) ++
    i.encodeWithDisp (patchedDisp isHdr allInsts k) ++
    emitAlignedBytesAux isHdr allInsts (k + 1) rest

def emitAlignedBytes (isHdr : Nat → Bool) (insts : List Inst) : List UInt8 :=
  emitAlignedBytesAux isHdr insts 0 insts

/-! ## Section 8: Main Theorem 3b — Byte-Addressed Operational Semantics & Trace Equivalence -/

/-- Architectural machine state (registers, condition flag, memory, halt bit). -/
structure ArchState where
  regs : Nat → Int
  flag : Bool
  mem : Nat → Int
  halted : Bool

/-- Full byte-addressed machine state `(pc, arch)`. -/
structure MachState where
  pc : Nat
  arch : ArchState

/-- Well-formedness of an instruction stream: every branch target index is in
    bounds and its original displacement matches the original PC difference. -/
def StreamWellFormed (insts : List Inst) : Prop :=
  ∀ k (hk : k < insts.length),
    match (insts[k]).branchTarget with
    | none => True
    | some tgt =>
      tgt < insts.length ∧
      ((origPcAt insts k + (insts[k]).size : Nat) : Int) + (insts[k]).origDisp =
        (origPcAt insts tgt : Int)

/-- Pure architectural transition of a single instruction (independent of PC). -/
def execArch (op : Op) (a : ArchState) : ArchState :=
  match op with
  | Op.nop => a
  | Op.alu dst src imm =>
    { a with regs := fun r => if r = dst then a.regs src + imm else a.regs r }
  | Op.cmp lhs rhs =>
    { a with flag := decide (a.regs lhs = a.regs rhs) }
  | Op.jmp _ => a
  | Op.jcc _ => a
  | Op.ret => { a with halted := true }

/-- Look up the instruction index `k` whose `origPcAt` equals `pc`. -/
def findOrigIdx (insts : List Inst) (pc : Nat) : Option Nat :=
  (List.range insts.length).find? fun k => decide (origPcAt insts k = pc)

/-- Look up whether `pc` is inside the NOP padding sled immediately preceding
    instruction `k` in the aligned stream (`alignedPc k - padAt k ≤ pc < alignedPc k`). -/
def isInNopSled (isHdr : Nat → Bool) (insts : List Inst) (pc : Nat) : Bool :=
  (List.range insts.length).any fun k =>
    let apc := alignedPcAt isHdr insts k
    let p := padAt isHdr insts k
    decide (apc - p ≤ pc ∧ pc < apc)

/-- Look up the instruction index `k` whose `alignedPcAt` equals `pc`. -/
def findAlignedIdx (isHdr : Nat → Bool) (insts : List Inst) (pc : Nat) : Option Nat :=
  (List.range insts.length).find? fun k => decide (alignedPcAt isHdr insts k = pc)

/-- Single-step small-step semantics on the ORIGINAL byte-addressed program. -/
def stepOrig (insts : List Inst) (s : MachState) : MachState :=
  if s.arch.halted then s
  else
    match findOrigIdx insts s.pc with
    | none => { s with arch := { s.arch with halted := true } }
    | some k =>
      match insts[k]? with
      | none => { s with arch := { s.arch with halted := true } }
      | some inst =>
        let arch' := execArch inst.op s.arch
        let fallthroughPc := s.pc + inst.size
        let nextPc :=
          match inst.op with
          | Op.ret => s.pc
          | Op.jmp _ => Int.toNat ((fallthroughPc : Int) + inst.origDisp)
          | Op.jcc _ =>
            if s.arch.flag then Int.toNat ((fallthroughPc : Int) + inst.origDisp)
            else fallthroughPc
          | _ => fallthroughPc
        { pc := nextPc, arch := arch' }

/-- Single-step small-step semantics on the ALIGNED byte-addressed program:
    - If `s.pc` lands inside a canonical NOP padding sled, the CPU executes NOP
      bytes advancing `pc` by 1 without modifying `arch`.
    - Otherwise, it decodes the instruction at `alignedPcAt k` and uses
      `patchedDisp` for local branches. -/
def stepAligned (isHdr : Nat → Bool) (insts : List Inst) (s : MachState) : MachState :=
  if s.arch.halted then s
  else if isInNopSled isHdr insts s.pc then
    { pc := s.pc + 1, arch := s.arch }
  else
    match findAlignedIdx isHdr insts s.pc with
    | none => { s with arch := { s.arch with halted := true } }
    | some k =>
      match insts[k]? with
      | none => { s with arch := { s.arch with halted := true } }
      | some inst =>
        let arch' := execArch inst.op s.arch
        let fallthroughPc := s.pc + inst.size
        let disp := patchedDisp isHdr insts k
        let nextPc :=
          match inst.op with
          | Op.ret => s.pc
          | Op.jmp _ => Int.toNat ((fallthroughPc : Int) + disp)
          | Op.jcc _ =>
            if s.arch.flag then Int.toNat ((fallthroughPc : Int) + disp)
            else fallthroughPc
          | _ => fallthroughPc
        { pc := nextPc, arch := arch' }

/-- Helper: `List.find?` on `List.range n` returns `some k` when `k < n` is the
    unique index satisfying a strictly monotone predicate. -/
theorem find_range_unique {n k : Nat} {p : Nat → Bool}
    (hk : k < n)
    (hp : p k = true)
    (huniq : ∀ j, j < n → p j = true → j = k) :
    (List.range n).find? p = some k := by
  have hmem : k ∈ List.range n := List.mem_range.mpr hk
  cases hf : (List.range n).find? p with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf k hmem
    simp [hp] at this
  | some j =>
    have hj_mem : j ∈ List.range n := List.mem_of_find?_eq_some hf
    have hj_lt : j < n := List.mem_range.mp hj_mem
    have hj_p : p j = true := List.find?_some hf
    have heq : j = k := huniq j hj_lt hj_p
    subst heq
    rfl

theorem findOrigIdx_at (insts : List Inst) {k : Nat} (hk : k < insts.length) :
    findOrigIdx insts (origPcAt insts k) = some k := by
  unfold findOrigIdx
  apply find_range_unique hk (by simp)
  intro j hj heq
  simp only [decide_eq_true_eq] at heq
  by_cases hlt : j < k
  · exfalso; have := origPcAt_strict_mono insts (i := j) (j := k) hlt (by omega); omega
  · by_cases hgt : k < j
    · exfalso; have := origPcAt_strict_mono insts (i := k) (j := j) hgt (by omega); omega
    · omega

theorem findAlignedIdx_at (isHdr : Nat → Bool) (insts : List Inst) {k : Nat}
    (hk : k < insts.length) :
    findAlignedIdx isHdr insts (alignedPcAt isHdr insts k) = some k := by
  unfold findAlignedIdx
  apply find_range_unique hk (by simp)
  intro j hj heq
  simp only [decide_eq_true_eq] at heq
  by_cases hlt : j < k
  · exfalso; have := alignedPcAt_strict_mono isHdr insts (i := j) (j := k) hlt hk; omega
  · by_cases hgt : k < j
    · exfalso; have := alignedPcAt_strict_mono isHdr insts (i := k) (j := j) hgt hj; omega
    · omega

/-- No instruction's `alignedPcAt k` lies inside any NOP sled. -/
theorem not_in_nop_sled_at_alignedPc (isHdr : Nat → Bool) (insts : List Inst)
    {k : Nat} (hk : k < insts.length) :
    isInNopSled isHdr insts (alignedPcAt isHdr insts k) = false := by
  unfold isInNopSled
  cases h : ((List.range insts.length).any fun j =>
      decide (alignedPcAt isHdr insts j - padAt isHdr insts j ≤ alignedPcAt isHdr insts k ∧
              alignedPcAt isHdr insts k < alignedPcAt isHdr insts j)) with
  | false => rfl
  | true =>
    exfalso
    rw [List.any_eq_true] at h
    rcases h with ⟨j, hj_mem, hj_cond⟩
    have hj : j < insts.length := List.mem_range.mp hj_mem
    simp only [decide_eq_true_eq] at hj_cond
    rcases hj_cond with ⟨hlo, hhi⟩
    have hkltj : k < j := by
      by_cases hge : j ≤ k
      · by_cases heq : j = k
        · subst heq; omega
        · have := alignedPcAt_strict_mono isHdr insts (i := j) (j := k) (by omega) hk; omega
      · omega
    cases j with
    | zero => omega
    | succ j' =>
      have hsucc := alignedPcAt_succ isHdr insts (k := j') hj
      have hpos : 0 < (insts[j']'(by omega)).size := (insts[j']'(by omega)).hsize
      have hle_j' : alignedPcAt isHdr insts k ≤ alignedPcAt isHdr insts j' := by
        by_cases heq : k = j'
        · subst heq; omega
        · have := alignedPcAt_strict_mono isHdr insts (i := k) (j := j') (by omega) (by omega)
          omega
      omega

/-- Any byte offset strictly inside the NOP sled of instruction `k` satisfies
    `isInNopSled = true`. -/
theorem in_nop_sled_range (isHdr : Nat → Bool) (insts : List Inst)
    {k pc : Nat} (hk : k < insts.length)
    (hlo : alignedPcAt isHdr insts k - padAt isHdr insts k ≤ pc)
    (hhi : pc < alignedPcAt isHdr insts k) :
    isInNopSled isHdr insts pc = true := by
  unfold isInNopSled
  rw [List.any_eq_true]
  exact ⟨k, List.mem_range.mpr hk, by simp [hlo, hhi]⟩

/-- Iterated execution of a transition function `f` for `n` steps. -/
def runSteps {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => runSteps f n (f s)

theorem runSteps_add {α : Type} (f : α → α) (m n : Nat) (s : α) :
    runSteps f (m + n) s = runSteps f n (runSteps f m s) := by
  induction m generalizing s with
  | zero => simp [runSteps]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (f s)

/-- Stepping through `d` bytes of a NOP sled advances `pc` by `d` and preserves
    the exact architectural state `arch`. -/
theorem nop_sled_exec_preserves_state (isHdr : Nat → Bool) (insts : List Inst)
    {k : Nat} (hk : k < insts.length)
    (arch : ArchState) (hnot_halted : arch.halted = false) :
    ∀ d pc,
      alignedPcAt isHdr insts k - padAt isHdr insts k ≤ pc →
      pc + d = alignedPcAt isHdr insts k →
      runSteps (stepAligned isHdr insts) d { pc := pc, arch := arch } =
        { pc := alignedPcAt isHdr insts k, arch := arch } := by
  intro d
  induction d with
  | zero =>
    intro pc _ heq
    simp only [runSteps]
    have : pc = alignedPcAt isHdr insts k := by omega
    subst this
    rfl
  | succ d' ih =>
    intro pc hlo heq
    simp only [runSteps]
    have hin : isInNopSled isHdr insts pc = true :=
      in_nop_sled_range isHdr insts hk hlo (by omega)
    have hstep : stepAligned isHdr insts { pc := pc, arch := arch } =
        { pc := pc + 1, arch := arch } := by
      unfold stepAligned
      simp [hnot_halted, hin]
    rw [hstep]
    exact ih (pc + 1) (by omega) (by omega)

/-- Bisimulation relation between original and aligned machine states:
    either both are halted with identical architectural state, both are past the
    end of the stream (and will halt synchronously on the next step), or both are
    positioned at the exact same instruction index `k < insts.length` with
    identical architectural state. -/
def StateRel (isHdr : Nat → Bool) (insts : List Inst)
    (sOrig sAligned : MachState) : Prop :=
  sOrig.arch = sAligned.arch ∧
  (sOrig.arch.halted = true ∨
   (findOrigIdx insts sOrig.pc = none ∧
    isInNopSled isHdr insts sAligned.pc = false ∧
    findAlignedIdx isHdr insts sAligned.pc = none) ∨
   ∃ k, k < insts.length ∧
     sOrig.pc = origPcAt insts k ∧
     sAligned.pc = alignedPcAt isHdr insts k)

/-- Helper for fall-through transitions (used by `nop`, `alu`, `cmp`, and
    not-taken `jcc`): advancing from instruction `k` to `k + 1` (traversing any
    NOP sled before `k + 1`) or past the end of the stream preserves `StateRel`. -/
private theorem fallthrough_simulation
    (isHdr : Nat → Bool) (insts : List Inst) {k : Nat} (hk : k < insts.length)
    (arch' : ArchState) (hhalt' : arch'.halted = false) :
    ∃ p, StateRel isHdr insts
      { pc := origPcAt insts k + (insts[k]).size, arch := arch' }
      (runSteps (stepAligned isHdr insts) p
        { pc := alignedPcAt isHdr insts k + (insts[k]).size, arch := arch' }) := by
  by_cases hnext : k + 1 < insts.length
  · let p := padAt isHdr insts (k + 1)
    refine ⟨p, ?_⟩
    have horig_next : origPcAt insts k + (insts[k]).size = origPcAt insts (k + 1) :=
      (origPcAt_succ_le insts k hk).symm
    have halign_next := alignedPcAt_succ isHdr insts hnext
    have hsled := nop_sled_exec_preserves_state isHdr insts hnext arch' hhalt' p
      (alignedPcAt isHdr insts k + (insts[k]).size) (by omega) (by omega)
    rw [hsled]
    exact ⟨rfl, Or.inr (Or.inr ⟨k + 1, hnext, horig_next, rfl⟩)⟩
  · refine ⟨0, ?_⟩
    simp only [runSteps]
    have hnot_in_orig : findOrigIdx insts (origPcAt insts k + (insts[k]).size) = none := by
      unfold findOrigIdx
      rw [List.find?_eq_none]
      intro j hj
      have hj_lt : j < insts.length := List.mem_range.mp hj
      simp only [decide_eq_true_eq]
      have hle_j : origPcAt insts j ≤ origPcAt insts k := by
        by_cases heq : j = k
        · subst heq; omega
        · have := origPcAt_strict_mono insts (i := j) (j := k) (by omega) (by omega); omega
      have hpos := (insts[k]).hsize
      omega
    have hnot_in_sled : isInNopSled isHdr insts (alignedPcAt isHdr insts k + (insts[k]).size) = false := by
      unfold isInNopSled
      cases h : ((List.range insts.length).any fun j =>
          decide (alignedPcAt isHdr insts j - padAt isHdr insts j ≤ alignedPcAt isHdr insts k + (insts[k]).size ∧
                  alignedPcAt isHdr insts k + (insts[k]).size < alignedPcAt isHdr insts j)) with
      | false => rfl
      | true =>
        exfalso
        rw [List.any_eq_true] at h
        rcases h with ⟨j, hj_mem, hj_cond⟩
        have hj_lt : j < insts.length := List.mem_range.mp hj_mem
        simp only [decide_eq_true_eq] at hj_cond
        have hle_j : alignedPcAt isHdr insts j ≤ alignedPcAt isHdr insts k := by
          by_cases heq : j = k
          · subst heq; omega
          · have := alignedPcAt_strict_mono isHdr insts (i := j) (j := k) (by omega) hk; omega
        omega
    have hnot_in_aligned : findAlignedIdx isHdr insts (alignedPcAt isHdr insts k + (insts[k]).size) = none := by
      unfold findAlignedIdx
      rw [List.find?_eq_none]
      intro j hj
      have hj_lt : j < insts.length := List.mem_range.mp hj
      simp only [decide_eq_true_eq]
      have hle_j : alignedPcAt isHdr insts j ≤ alignedPcAt isHdr insts k := by
        by_cases heq : j = k
        · subst heq; omega
        · have := alignedPcAt_strict_mono isHdr insts (i := j) (j := k) (by omega) hk; omega
      have hpos := (insts[k]).hsize
      omega
    exact ⟨rfl, Or.inr (Or.inl ⟨hnot_in_orig, hnot_in_sled, hnot_in_aligned⟩)⟩

/-- **Main Theorem 3b (Single-Step Forward Simulation)**:
    Every single step of `stepOrig` from a related state `(sOrig, sAligned)` is
    simulated by `d ≥ 1` steps of `stepAligned`, preserving exact architectural
    state (`regs`, `flag`, `mem`, `halted`) and maintaining `StateRel`. -/
theorem single_step_simulation
    (isHdr : Nat → Bool) (insts : List Inst)
    (hwf : StreamWellFormed insts)
    {sOrig sAligned : MachState}
    (hrel : StateRel isHdr insts sOrig sAligned) :
    ∃ d, 1 ≤ d ∧
      StateRel isHdr insts (stepOrig insts sOrig)
        (runSteps (stepAligned isHdr insts) d sAligned) := by
  rcases hrel with ⟨harch, hcase⟩
  cases hhalt : sOrig.arch.halted with
  | true =>
    refine ⟨1, Nat.le_refl 1, ?_⟩
    have hhaltA : sAligned.arch.halted = true := by rw [← harch]; exact hhalt
    simp only [runSteps, stepOrig, stepAligned, hhalt, hhaltA, ↓reduceIte]
    exact ⟨harch, Or.inl hhalt⟩
  | false =>
    have hhaltA : sAligned.arch.halted = false := by rw [← harch]; exact hhalt
    rcases hcase with hcontra | ⟨hnoO, hnoSled, hnoA⟩ | ⟨k, hk, hpcO, hpcA⟩
    · simp [hhalt] at hcontra
    · -- End-of-stream synchronous halt
      refine ⟨1, Nat.le_refl 1, ?_⟩
      simp only [runSteps, stepOrig, stepAligned, hhalt, hhaltA, hnoO, hnoSled, hnoA,
                 Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [harch], Or.inl rfl⟩
    · -- Executing instruction k
      have hfindO : findOrigIdx insts (origPcAt insts k) = some k :=
        findOrigIdx_at insts hk
      have hfindA : findAlignedIdx isHdr insts (alignedPcAt isHdr insts k) = some k :=
        findAlignedIdx_at isHdr insts hk
      have hnotSled : isInNopSled isHdr insts (alignedPcAt isHdr insts k) = false :=
        not_in_nop_sled_at_alignedPc isHdr insts hk
      have hget : insts[k]? = some (insts[k]) := List.getElem?_eq_getElem hk
      have hstepO : stepOrig insts sOrig =
          let inst := insts[k]
          let arch' := execArch inst.op sOrig.arch
          let ft := origPcAt insts k + inst.size
          let npc := match inst.op with
            | Op.ret => origPcAt insts k
            | Op.jmp _ => Int.toNat ((ft : Int) + inst.origDisp)
            | Op.jcc _ => if sOrig.arch.flag then Int.toNat ((ft : Int) + inst.origDisp) else ft
            | _ => ft
          { pc := npc, arch := arch' } := by
        simp only [stepOrig, hhalt, Bool.false_eq_true, ↓reduceIte, hpcO, hfindO, hget]
      have hstepA : stepAligned isHdr insts sAligned =
          let inst := insts[k]
          let arch' := execArch inst.op sOrig.arch
          let ft := alignedPcAt isHdr insts k + inst.size
          let disp := patchedDisp isHdr insts k
          let npc := match inst.op with
            | Op.ret => alignedPcAt isHdr insts k
            | Op.jmp _ => Int.toNat ((ft : Int) + disp)
            | Op.jcc _ => if sOrig.arch.flag then Int.toNat ((ft : Int) + disp) else ft
            | _ => ft
          { pc := npc, arch := arch' } := by
        simp only [stepAligned, ← harch, hhalt, Bool.false_eq_true, ↓reduceIte, hpcA,
                   hnotSled, hfindA, hget]
      have hwf_k := hwf k hk
      cases hop : (insts[k]).op with
      | ret =>
        refine ⟨1, Nat.le_refl 1, ?_⟩
        simp only [runSteps, hstepO, hstepA, hop, execArch]
        exact ⟨rfl, Or.inl rfl⟩
      | jmp tgt =>
        have hbt : (insts[k]).branchTarget = some tgt := by simp [Inst.branchTarget, hop]
        rw [hbt] at hwf_k
        rcases hwf_k with ⟨htgt_lt, horig_eq⟩
        have hreloc := jump_target_relocation_sound isHdr insts hk hbt
        refine ⟨1, Nat.le_refl 1, ?_⟩
        simp only [runSteps, hstepO, hstepA, hop, horig_eq, hreloc, Int.toNat_natCast]
        exact ⟨rfl, Or.inr (Or.inr ⟨tgt, htgt_lt, rfl, rfl⟩)⟩
      | jcc tgt =>
        have hbt : (insts[k]).branchTarget = some tgt := by simp [Inst.branchTarget, hop]
        rw [hbt] at hwf_k
        rcases hwf_k with ⟨htgt_lt, horig_eq⟩
        have hreloc := jump_target_relocation_sound isHdr insts hk hbt
        cases hflag : sOrig.arch.flag with
        | true =>
          refine ⟨1, Nat.le_refl 1, ?_⟩
          simp only [runSteps, hstepO, hstepA, hop, hflag, ↓reduceIte,
                     horig_eq, hreloc, Int.toNat_natCast]
          exact ⟨rfl, Or.inr (Or.inr ⟨tgt, htgt_lt, rfl, rfl⟩)⟩
        | false =>
          have ⟨p, hft⟩ := fallthrough_simulation isHdr insts hk sOrig.arch hhalt
          refine ⟨1 + p, by omega, ?_⟩
          rw [runSteps_add]
          simp only [runSteps, hstepO, hstepA, hop, hflag, Bool.false_eq_true, ↓reduceIte, execArch]
          exact hft
      | nop =>
        have ⟨p, hft⟩ := fallthrough_simulation isHdr insts hk sOrig.arch hhalt
        refine ⟨1 + p, by omega, ?_⟩
        rw [runSteps_add]
        simp only [runSteps, hstepO, hstepA, hop, execArch]
        exact hft
      | alu dst src imm =>
        let arch' : ArchState :=
          { sOrig.arch with regs := fun r => if r = dst then sOrig.arch.regs src + imm else sOrig.arch.regs r }
        have ⟨p, hft⟩ := fallthrough_simulation isHdr insts hk arch' hhalt
        refine ⟨1 + p, by omega, ?_⟩
        rw [runSteps_add]
        simp only [runSteps, hstepO, hstepA, hop, execArch]
        exact hft
      | cmp lhs rhs =>
        let arch' : ArchState :=
          { sOrig.arch with flag := decide (sOrig.arch.regs lhs = sOrig.arch.regs rhs) }
        have ⟨p, hft⟩ := fallthrough_simulation isHdr insts hk arch' hhalt
        refine ⟨1 + p, by omega, ?_⟩
        rw [runSteps_add]
        simp only [runSteps, hstepO, hstepA, hop, execArch]
        exact hft

/-- **Main Theorem 3c (Multi-Step Trace & Architectural Equivalence)**:
    For any step count `n` and any initial architectural state `a0` starting at
    entry instruction `0` (`origPcAt 0 = 0` vs `alignedPcAt 0`), there exists
    `m ≥ n` such that `n` steps of original execution and `m` steps of aligned
    execution arrive at related states with identical architectural state
    `(regs, flag, mem, halted)`. -/
theorem multi_step_trace_equivalence
    (isHdr : Nat → Bool) (insts : List Inst)
    (hwf : StreamWellFormed insts)
    (hne : 0 < insts.length)
    (a0 : ArchState) (n : Nat) :
    let s0 : MachState := { pc := origPcAt insts 0, arch := a0 }
    let t0 : MachState := { pc := alignedPcAt isHdr insts 0, arch := a0 }
    ∃ m, n ≤ m ∧
      StateRel isHdr insts
        (runSteps (stepOrig insts) n s0)
        (runSteps (stepAligned isHdr insts) m t0) ∧
      (runSteps (stepOrig insts) n s0).arch =
        (runSteps (stepAligned isHdr insts) m t0).arch := by
  dsimp only
  have hinit : StateRel isHdr insts
      { pc := origPcAt insts 0, arch := a0 }
      { pc := alignedPcAt isHdr insts 0, arch := a0 } :=
    ⟨rfl, Or.inr (Or.inr ⟨0, hne, rfl, rfl⟩)⟩
  suffices hgen : ∀ (k : Nat) (s t : MachState),
      StateRel isHdr insts s t →
      ∃ m, k ≤ m ∧
        StateRel isHdr insts (runSteps (stepOrig insts) k s) (runSteps (stepAligned isHdr insts) m t) by
    rcases hgen n _ _ hinit with ⟨m, hle, hrel⟩
    exact ⟨m, hle, hrel, hrel.1⟩
  intro k
  induction k with
  | zero =>
    intro s t hrel
    exact ⟨0, Nat.le_refl 0, hrel⟩
  | succ k' ih =>
    intro s t hrel
    rcases single_step_simulation isHdr insts hwf hrel with ⟨d, hd, hrel1⟩
    rcases ih _ _ hrel1 with ⟨m', hm', hrel2⟩
    refine ⟨d + m', by omega, ?_⟩
    rw [runSteps_add (stepAligned isHdr insts) d m' t]
    exact hrel2

/-! ## Section 9: Main Theorem 4 — `@cryptosafe` Bit-Identical Invariance -/

private theorem planAux_all_false (cur : Nat) (insts : List Inst) (k : Nat)
    (hk : k < insts.length) :
    ((planAux (fun _ => false) cur insts).getD k (0, 0)).1 = 0 ∧
    ((planAux (fun _ => false) cur insts).getD k (0, 0)).2 = cur + origPcAt insts k := by
  induction insts generalizing cur k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero =>
      simp [planAux, origPcAt]
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [planAux, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                 List.getD_cons_succ, origPcAt]
      have ⟨h1, h2⟩ := ih (cur + i.size) k' hk
      refine ⟨h1, ?_⟩
      omega

private theorem totalPad_foldl_zero (init : Nat) (xs : List (Nat × Nat))
    (hall : ∀ x ∈ xs, x.1 = 0) :
    (xs.map Prod.fst).foldl (· + ·) init = init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hx : x.1 = 0 := hall x (List.mem_cons_self)
    rw [hx, Nat.add_zero]
    exact ih init (fun y hy => hall y (List.mem_cons_of_mem x hy))

private theorem planAux_all_false_fst_zero (cur : Nat) (insts : List Inst) :
    ∀ x ∈ planAux (fun _ => false) cur insts, x.1 = 0 := by
  induction insts generalizing cur with
  | nil => intro x hx; cases hx
  | cons i rest ih =>
    intro x hx
    simp only [planAux, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
               List.mem_cons] at hx
    rcases hx with rfl | hmem
    · rfl
    · exact ih (cur + i.size) x hmem

private theorem isAlignedHeader_true_eq_const_false (cfg : LinearCFG) (dom : Nat → Nat → Bool) :
    isAlignedHeader cfg dom true = fun _ => false := by
  funext tgt
  exact isAlignedHeader_cryptosafe_false cfg dom tgt

private theorem emitAlignedBytesAux_all_false
    (allInsts : List Inst) (hwf : StreamWellFormed allInsts) :
    ∀ (k : Nat) (suf : List Inst) (hlen : k + suf.length ≤ allInsts.length),
      (∀ j (hj : j < suf.length), allInsts[k + j]'(by omega) = suf[j]) →
      emitAlignedBytesAux (fun _ => false) allInsts k suf = emitOrigBytes suf := by
  intro k suf
  induction suf generalizing k with
  | nil =>
    intro _ _
    rfl
  | cons i rest ih =>
    intro hlen hsuf
    have hk : k < allInsts.length := by simp only [List.length_cons] at hlen; omega
    have heq_i : allInsts[k] = i := by
      have h0 := hsuf 0 (by simp)
      simpa using h0
    simp only [emitAlignedBytesAux, emitOrigBytes, List.flatMap_cons]
    have hpad0 : padAt (fun _ => false) allInsts k = 0 :=
      (planAux_all_false 0 allInsts k hk).1
    rw [hpad0, emitNopPad_zero, List.nil_append]
    have hdisp : patchedDisp (fun _ => false) allInsts k = i.origDisp := by
      unfold patchedDisp
      rw [List.getElem?_eq_getElem hk, heq_i]
      dsimp only
      have hwf_k := hwf k hk
      rw [heq_i] at hwf_k
      cases hbt : i.branchTarget with
      | none => rfl
      | some tgt =>
        rw [hbt] at hwf_k
        rcases hwf_k with ⟨htgt_lt, horig_eq⟩
        have hapc_tgt : alignedPcAt (fun _ => false) allInsts tgt = origPcAt allInsts tgt := by
          simpa [alignedPcAt, planAlign] using (planAux_all_false 0 allInsts tgt htgt_lt).2
        have hapc_k : alignedPcAt (fun _ => false) allInsts k = origPcAt allInsts k := by
          simpa [alignedPcAt, planAlign] using (planAux_all_false 0 allInsts k hk).2
        dsimp only
        rw [hapc_tgt, hapc_k]
        omega
    rw [hdisp, i.hraw]
    congr 1
    apply ih (k + 1) (by simp only [List.length_cons] at hlen; omega)
    intro j hj
    have hsub := hsuf (j + 1) (by simp only [List.length_cons]; omega)
    have hidx : k + 1 + j = k + (j + 1) := by omega
    simpa [hidx] using hsub

/-- **Main Theorem 4 (`@cryptosafe` Bit-Identical Invariance)**:
    When `cryptosafe = true`, the alignment pass emits `0` total padding bytes,
    leaves every instruction offset unchanged (`alignedPcAt = origPcAt`), and
    produces an output byte stream bit-identical to the input byte stream. -/
theorem cryptosafe_bit_identical
    (cfg : LinearCFG) (dom : Nat → Nat → Bool)
    (insts : List Inst) (hwf : StreamWellFormed insts) :
    totalPadBytes (isAlignedHeader cfg dom true) insts = 0 ∧
    (∀ k, k < insts.length →
      padAt (isAlignedHeader cfg dom true) insts k = 0 ∧
      alignedPcAt (isAlignedHeader cfg dom true) insts k = origPcAt insts k) ∧
    emitAlignedBytes (isAlignedHeader cfg dom true) insts = emitOrigBytes insts := by
  rw [isAlignedHeader_true_eq_const_false]
  refine ⟨?_, ?_, ?_⟩
  · unfold totalPadBytes planAlign
    exact totalPad_foldl_zero 0 _ (planAux_all_false_fst_zero 0 insts)
  · intro k hk
    have ⟨h1, h2⟩ := planAux_all_false 0 insts k hk
    exact ⟨h1, by simpa [alignedPcAt, planAlign] using h2⟩
  · unfold emitAlignedBytes
    apply emitAlignedBytesAux_all_false insts hwf 0 insts (by omega)
    intro j hj
    simp

/-! ## Section 10: Standard Axiom Audit (`#print axioms`) -/

#print axioms emitNopPad_length
#print axioms cold_chain_resume_not_dominated
#print axioms zero_hot_loop_resume_nops
#print axioms zero_hot_loop_resume_nops_cold_chain
#print axioms true_natural_loop_header_aligned_16
#print axioms jump_target_relocation_sound
#print axioms remapRelocOff_matches_alignedPc
#print axioms single_step_simulation
#print axioms multi_step_trace_equivalence
#print axioms cryptosafe_bit_identical

end LoopAlignColdResumeNoNopSound
