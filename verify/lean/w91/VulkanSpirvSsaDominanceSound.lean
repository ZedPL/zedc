/-
  Wave 91 (`w91_lean_06_spirv_ssa_dom`) — Zero-Trust Soundness of Vulkan SPIR-V
  CFG Lowering Preserving SSA Definition Dominance and Mandatory Structured
  Merge-Block Terminators
  (`verify/lean/w91/VulkanSpirvSsaDominanceSound.lean`).

  Formalizes structured ZIR-to-Vulkan-SPIR-V CFG lowering (`SrcFunc` -> `SpvCfg`)
  and proves:
    1. Core CFG path semantics, semantic dominance (`Dominates`), strict dominance
       (`StrictDom`), dominance partial-order laws, `single_entry_region_dom`, and
       `first_entry_into_region`.
    2. Vulkan SPIR-V Section 2.11 & 2.16 validity invariants:
       - Unique block IDs and closed CFG edge targets (`UniqueBlockIds`, `ClosedCfg`).
       - Mandatory block terminators for every block including all merge and continue
         blocks (`AllBlocksTerminated`) and merge-instruction / terminator pairing
         (`MergeTermCompatible`, `StructuredMergeTerminators`).
       - Strict header dominance of `OpSelectionMerge` and `OpLoopMerge` merge blocks
         and header dominance of loop continue targets (`StructuredMergeDom`).
       - Unique SSA definitions (`UniqueSsaDefs`) and SPIR-V SSA dominance for
         instruction operands, terminator operands, and `OpPhi` incoming predecessor
         edges (`SsaDominanceValid`).
    3. Operational def-before-use preservation (`ssa_dom_implies_defined_along_path`):
       any CFG satisfying `SsaDominanceValid` guarantees that along every entry-rooted
       execution path, every SSA operand used by an instruction, terminator, or `OpPhi`
       incoming edge is strictly defined prior to use.
    4. Compositional structured Vulkan SPIR-V CFG lowering (`lowerStmt`, `lowerFunc`)
       with explicit `OpSelectionMerge`, `OpLoopMerge`, and trampoline/continue latch
       blocks, plus full constructive preservation theorems:
       - `lowerFunc_unique_block_ids`
       - `lowerFunc_all_blocks_terminated`
       - `lowerFunc_closed_cfg`
       - `lowerFunc_structured_merge_terminators`
       - `lowerFunc_structured_merge_dom`
       - `lowerFunc_unique_ssa_defs`
       - `lowerFunc_ssa_dominance_valid`
       - Master theorem `vulkan_spirv_lowering_sound` combining all guarantees
         with operational def-before-use safety.
    5. Executable decidable SPIR-V CFG validator (`validateSpvCfg`) backed by a
       verified immediate-dominator tree (`ValidIdom`) with soundness theorem
       (`validateSpvCfg_sound`).
    6. Three positive end-to-end executable witnesses (diamond selection, structured
       loop, nested selection inside loop) verified via `decide` / `rfl`, plus five
       negative counterexample/refutation theorems (CE1-CE5) demonstrating both
       semantic violation and validator rejection.
    7. Zero-trust kernel axiom audit (`#guard_msgs in #print axioms`).

  Pure Lean 4 core (`Init` only, zero external imports); zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.W91.VulkanSpirvSsaDominanceSound

/-! ## 1. Identifiers, Source Structured IR, and Target Vulkan SPIR-V CFG IR -/

local notation "BlockId" => Nat
local notation "SsaId" => Nat

/-- Binary scalar operator in source structured IR. -/
inductive BinOp where
  | add | sub | mul | eq | lt
  deriving DecidableEq, Repr

/-- Pure SSA source expression. -/
inductive SrcExpr where
  | const (val : Int)
  | var (id : SsaId)
  | binOp (op : BinOp) (lhs rhs : SsaId)
  deriving DecidableEq, Repr

/-- SSA operand uses of a source expression. -/
def SrcExpr.uses : SrcExpr → List SsaId
  | .const _ => []
  | .var x => [x]
  | .binOp _ l r => [l, r]

/-- Structured source statement lowered to Vulkan SPIR-V structured CFG. -/
inductive SrcStmt where
  | nop
  | letBind (dst : SsaId) (rhs : SrcExpr)
  | seq (s1 s2 : SrcStmt)
  | ite (cond : SsaId) (thenBr elseBr : SrcStmt)
      (phiDst : SsaId) (thenVal elseVal : SsaId)
  | whileLoop (hdrCond : SsaId) (body : SrcStmt)
      (loopDst : SsaId) (initVal stepVal : SsaId)
  deriving DecidableEq, Repr

/-- Source function with SSA parameter list, structured body, and return SSA value. -/
structure SrcFunc where
  params : List SsaId
  body : SrcStmt
  retVal : SsaId
  deriving DecidableEq, Repr

/-- Top-level SSA definitions exported by a structured statement to subsequent statements. -/
def SrcStmt.exportedDefs : SrcStmt → List SsaId
  | .nop => []
  | .letBind dst _ => [dst]
  | .seq s1 s2 => s2.exportedDefs ++ s1.exportedDefs
  | .ite _ _ _ phiDst _ _ => [phiDst]
  | .whileLoop _ _ loopDst _ _ => [loopDst]

/-- All SSA definitions (both exported and branch/loop-internal) occurring in a statement. -/
def SrcStmt.allDefs : SrcStmt → List SsaId
  | .nop => []
  | .letBind dst _ => [dst]
  | .seq s1 s2 => s1.allDefs ++ s2.allDefs
  | .ite _ thenBr elseBr phiDst _ _ => phiDst :: (thenBr.allDefs ++ elseBr.allDefs)
  | .whileLoop _ body loopDst _ _ => loopDst :: body.allDefs

/-- SPIR-V Section 2.11 structured merge instruction immediately preceding a block terminator. -/
inductive MergeOp where
  | none
  | selectionMerge (mergeBlock : BlockId)
  | loopMerge (mergeBlock : BlockId) (continueBlock : BlockId)
  deriving DecidableEq, Repr

/-- SPIR-V mandatory block terminator instruction. -/
inductive SpvTerm where
  | branch (target : BlockId)
  | branchCond (cond : SsaId) (trueTarget falseTarget : BlockId)
  | retVal (val : SsaId)
  | unreachable
  deriving DecidableEq, Repr

/-- Outgoing CFG successor block IDs of a SPIR-V terminator. -/
def SpvTerm.succs : SpvTerm → List BlockId
  | .branch t => [t]
  | .branchCond _ t f => [t, f]
  | .retVal _ => []
  | .unreachable => []

/-- SSA operand uses of a SPIR-V terminator. -/
def SpvTerm.uses : SpvTerm → List SsaId
  | .branch _ => []
  | .branchCond c _ _ => [c]
  | .retVal v => [v]
  | .unreachable => []

/-- SPIR-V `OpPhi` node: destination SSA ID and `(value, predecessorBlock)` pairs. -/
structure SpvPhi where
  dst : SsaId
  incomings : List (SsaId × BlockId)
  deriving DecidableEq, Repr

/-- Pure SPIR-V non-phi SSA instruction. -/
structure SpvInst where
  dst : SsaId
  uses : List SsaId
  deriving DecidableEq, Repr

/-- A basic block in a Vulkan SPIR-V function CFG.
    `term` is modeled as `Option SpvTerm` so mandatory terminator presence is
    explicitly verified rather than assumed by construction. -/
structure SpvBlock where
  id : BlockId
  phis : List SpvPhi
  insts : List SpvInst
  merge : MergeOp
  term : Option SpvTerm
  deriving DecidableEq, Repr

/-- All SSA IDs defined by a single SPIR-V basic block (phis then instructions). -/
def SpvBlock.definedIds (blk : SpvBlock) : List SsaId :=
  blk.phis.map (·.dst) ++ blk.insts.map (·.dst)

/-- Outgoing CFG successor block IDs of a SPIR-V basic block. -/
def SpvBlock.succs (blk : SpvBlock) : List BlockId :=
  match blk.term with
  | some t => t.succs
  | none => []

/-- A Vulkan SPIR-V function CFG with a designated entry block. -/
structure SpvCfg where
  entry : BlockId
  blocks : List SpvBlock
  deriving DecidableEq, Repr

/-- Lookup a basic block by its `BlockId`. -/
def SpvCfg.getBlock (cfg : SpvCfg) (b : BlockId) : Option SpvBlock :=
  cfg.blocks.find? (fun blk => blk.id == b)

/-- Directed CFG edge `u → v`. -/
def SpvCfg.hasEdge (cfg : SpvCfg) (u v : BlockId) : Prop :=
  ∃ blk, cfg.getBlock u = some blk ∧ v ∈ blk.succs

/-! ## 2. Basic List Helpers & Pairwise-Distinctness Lemmas -/

/-- Pairwise distinctness predicate for lists. -/
def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- Decidable check for pairwise distinctness. -/
def noDupCheck {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupCheck xs

/-- Two lists have no common element. -/
def Disjoint {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs → x ∉ ys

theorem noDup_append {α : Type} {xs ys : List α}
    (hx : NoDup xs) (hy : NoDup ys) (hdisj : Disjoint xs ys) :
    NoDup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a t ih =>
    rcases hx with ⟨ha_not, ht⟩
    constructor
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact ha_not h1
      · exact hdisj a (List.mem_cons_self ..) h2
    · exact ih ht (fun x hx_t => hdisj x (List.mem_cons_of_mem a hx_t))

theorem noDup_singleton {α : Type} (x : α) : NoDup [x] :=
  ⟨(by intro h; cases h), trivial⟩

theorem noDup_pair {α : Type} {x y : α} (hne : x ≠ y) : NoDup [x, y] :=
  ⟨by intro h; exact hne (List.mem_singleton.mp h), noDup_singleton y⟩

theorem noDup_append_elim {α : Type} : ∀ {xs ys : List α},
    NoDup (xs ++ ys) → NoDup xs ∧ NoDup ys ∧ Disjoint xs ys
  | [], _, h => ⟨trivial, h, fun _ hx => by cases hx⟩
  | a :: t, ys, h => by
    rcases h with ⟨ha, ht⟩
    rcases noDup_append_elim ht with ⟨ht1, hy, hdisj⟩
    refine ⟨⟨fun hm => ha (List.mem_append_left _ hm), ht1⟩, hy, ?_⟩
    intro x hx hmy
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha (List.mem_append_right _ hmy)
    · exact hdisj x hxt hmy

theorem noDupCheck_sound {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, noDupCheck xs = true → NoDup xs
  | [], _ => trivial
  | x :: xs, h => by
    simp only [noDupCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hnot, hrest⟩
    refine ⟨?_, noDupCheck_sound hrest⟩
    intro hmem
    have hcont : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hcont] at hnot
    cases hnot

theorem exportedDefs_subset_allDefs :
    ∀ (s : SrcStmt) {v : SsaId}, v ∈ s.exportedDefs → v ∈ s.allDefs
  | .nop, _, h => by cases h
  | .letBind _ _, _, h => h
  | .seq s1 s2, _, h => by
    simp only [SrcStmt.exportedDefs, SrcStmt.allDefs, List.mem_append] at h ⊢
    rcases h with h2 | h1
    · exact Or.inr (exportedDefs_subset_allDefs s2 h2)
    · exact Or.inl (exportedDefs_subset_allDefs s1 h1)
  | .ite _ _ _ _ _ _, _, h => by
    simp only [SrcStmt.exportedDefs, List.mem_singleton] at h
    subst h
    exact List.mem_cons_self ..
  | .whileLoop _ _ _ _ _, _, h => by
    simp only [SrcStmt.exportedDefs, List.mem_singleton] at h
    subst h
    exact List.mem_cons_self ..

/-! ## 3. CFG Paths, Reachability, Semantic Dominance, and Single-Entry Regions -/

/-- CFG execution path starting at `a` and ending at `b`, recording the non-empty
    sequence of visited block IDs in execution order. -/
inductive Path (cfg : SpvCfg) (a : BlockId) : BlockId → List BlockId → Prop where
  | single : Path cfg a a [a]
  | snoc {u b : BlockId} {p : List BlockId} :
      Path cfg a u p → cfg.hasEdge u b → Path cfg a b (p ++ [b])

/-- A block is reachable if there is a path from `cfg.entry` to it. -/
def Reachable (cfg : SpvCfg) (b : BlockId) : Prop :=
  ∃ p, Path cfg cfg.entry b p

/-- Semantic dominance: `d` dominates `b` iff every path from `cfg.entry` to `b`
    passes through `d`. -/
def Dominates (cfg : SpvCfg) (d b : BlockId) : Prop :=
  ∀ p, Path cfg cfg.entry b p → d ∈ p

/-- Strict semantic dominance: `d` dominates `b` and `d ≠ b`. -/
def StrictDom (cfg : SpvCfg) (d b : BlockId) : Prop :=
  Dominates cfg d b ∧ d ≠ b

theorem path_mem_start {cfg : SpvCfg} {a b : BlockId} {p : List BlockId}
    (hp : Path cfg a b p) : a ∈ p := by
  induction hp with
  | single => exact List.mem_singleton_self a
  | snoc _ _ ih => exact List.mem_append_left _ ih

theorem path_mem_end {cfg : SpvCfg} {a b : BlockId} {p : List BlockId}
    (hp : Path cfg a b p) : b ∈ p := by
  induction hp with
  | single => exact List.mem_singleton_self a
  | snoc _ _ _ => exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Any element `x` occurring in a path from `a` to `b` yields a prefix path
    from `a` to `x` whose vertices are a subset of the original path. -/
theorem path_prefix_of_mem {cfg : SpvCfg} {a b x : BlockId} {p : List BlockId}
    (hp : Path cfg a b p) (hx : x ∈ p) :
    ∃ q, Path cfg a x q ∧ (∀ y, y ∈ q → y ∈ p) ∧ q.length ≤ p.length := by
  induction hp with
  | single =>
    have hxa : x = a := List.mem_singleton.mp hx
    subst hxa
    exact ⟨[x], Path.single, fun _ hy => hy, Nat.le_refl _⟩
  | @snoc u b p' hp' hedge ih =>
    rcases List.mem_append.mp hx with h1 | h2
    · rcases ih h1 with ⟨q, hq, hsub, hlen⟩
      refine ⟨q, hq, fun y hy => List.mem_append_left _ (hsub y hy), ?_⟩
      simp only [List.length_append, List.length_singleton]
      exact Nat.le_trans hlen (Nat.le_succ _)
    · have hxb : x = b := List.mem_singleton.mp h2
      subst hxb
      exact ⟨p' ++ [x], Path.snoc hp' hedge, fun _ hy => hy, Nat.le_refl _⟩

/-- Strict prefix decomposition: if `x ∈ p` and `x ≠ b`, then the prefix path
    to `x` is strictly shorter than `p`. -/
theorem path_strict_prefix_of_mem {cfg : SpvCfg} {a b x : BlockId} {p : List BlockId}
    (hp : Path cfg a b p) (hx : x ∈ p) (hne : x ≠ b) :
    ∃ q, Path cfg a x q ∧ q.length < p.length := by
  induction hp with
  | single =>
    have hxa : x = a := List.mem_singleton.mp hx
    exact absurd hxa hne
  | @snoc u b p' hp' hedge _ =>
    rcases List.mem_append.mp hx with h1 | h2
    · rcases path_prefix_of_mem hp' h1 with ⟨q, hq, _, hlen⟩
      refine ⟨q, hq, ?_⟩
      simp only [List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_le hlen
    · have hxb : x = b := List.mem_singleton.mp h2
      exact absurd hxb hne

theorem dom_refl (cfg : SpvCfg) (b : BlockId) : Dominates cfg b b :=
  fun _ hp => path_mem_end hp

theorem dom_entry (cfg : SpvCfg) (b : BlockId) : Dominates cfg cfg.entry b :=
  fun _ hp => path_mem_start hp

theorem dom_trans {cfg : SpvCfg} {a b c : BlockId}
    (hab : Dominates cfg a b) (hbc : Dominates cfg b c) : Dominates cfg a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  rcases path_prefix_of_mem hp hb with ⟨q, hq, hsub, _⟩
  exact hsub a (hab q hq)

theorem dom_antisymm {cfg : SpvCfg} {a b : BlockId}
    (hreach : Reachable cfg b) (hab : Dominates cfg a b) (hba : Dominates cfg b a) :
    a = b := by
  by_cases h : a = b
  · exact h
  · exfalso
    rcases hreach with ⟨pb, hpb⟩
    have hcontra : ∀ n (p : List BlockId), p.length ≤ n →
        Path cfg cfg.entry b p → False := by
      intro n
      induction n with
      | zero =>
        intro p hlen hp
        cases hp with
        | single => simp at hlen
        | snoc _ _ => simp at hlen
      | succ k ih =>
        intro p hlen hp
        have ha_mem : a ∈ p := hab p hp
        rcases path_strict_prefix_of_mem hp ha_mem h with ⟨q, hq, hqlt⟩
        have hb_mem : b ∈ q := hba q hq
        rcases path_strict_prefix_of_mem hq hb_mem (Ne.symm h) with ⟨r, hr, hrlt⟩
        exact ih r (by omega) hr
    exact hcontra pb.length pb (Nat.le_refl _) hpb

/-- Fundamental CFG edge-predecessor dominance lemma:
    if `d` strictly dominates `b` and `u → b` is an edge, then `d` dominates `u`. -/
theorem dom_edge_pred {cfg : SpvCfg} {d u b : BlockId}
    (hdom : StrictDom cfg d b) (hedge : cfg.hasEdge u b) :
    Dominates cfg d u := by
  intro p hp
  have hd : d ∈ p ++ [b] := hdom.1 (p ++ [b]) (Path.snoc hp hedge)
  rcases List.mem_append.mp hd with h1 | h2
  · exact h1
  · exact absurd (List.mem_singleton.mp h2) hdom.2

/-- **Single-Entry Region Dominance Theorem**:
    If `R` is a set of blocks with designated entry `e` such that:
    (1) `cfg.entry ∈ R → cfg.entry = e`, and
    (2) every CFG edge `u → v` entering `R` from outside `R` targets `e`,
    then `e` dominates every block `b ∈ R`. -/
theorem single_entry_region_dom {cfg : SpvCfg} {R : BlockId → Prop} {e : BlockId}
    (hentry : R cfg.entry → cfg.entry = e)
    (hsingle : ∀ u v, ¬ R u → R v → cfg.hasEdge u v → v = e) :
    ∀ b, R b → Dominates cfg e b := by
  intro b hb p hp
  induction hp with
  | single =>
    rw [hentry hb]
    exact List.mem_singleton_self e
  | @snoc u v p' _ hedge ih =>
    by_cases hu : R u
    · exact List.mem_append_left _ (ih hu)
    · have hve : v = e := hsingle u v hu hb hedge
      subst hve
      exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **First Entry Into Region Lemma**:
    If `¬ R cfg.entry`, then any path `p` from `cfg.entry` to a block `b ∈ R`
    contains a prefix path `q` to some `u ∉ R` followed by an entry edge `u → v`
    into `v ∈ R`. -/
theorem first_entry_into_region {cfg : SpvCfg} {R : BlockId → Prop} {b : BlockId}
    {p : List BlockId}
    (hnot_entry : ¬ R cfg.entry)
    (hp : Path cfg cfg.entry b p) (hb : R b) :
    ∃ u v q, ¬ R u ∧ R v ∧ cfg.hasEdge u v ∧
      Path cfg cfg.entry u q ∧ (∀ y, y ∈ q → y ∈ p) := by
  induction hp with
  | single => exact absurd hb hnot_entry
  | @snoc u v p' hp' hedge ih =>
    by_cases hu : R u
    · rcases ih hu with ⟨u0, v0, q, hnu0, hv0, hedge0, hq, hsub⟩
      exact ⟨u0, v0, q, hnu0, hv0, hedge0, hq, fun y hy => List.mem_append_left _ (hsub y hy)⟩
    · exact ⟨u, v, p', hu, hb, hedge, hp', fun y hy => List.mem_append_left _ hy⟩

/-! ## 4. Vulkan SPIR-V Validity Invariants (Section 2.11 & 2.16) -/

/-- No two blocks in `cfg` share the same `BlockId`. -/
def UniqueBlockIds (cfg : SpvCfg) : Prop :=
  NoDup (cfg.blocks.map (·.id))

/-- Every block in `cfg` has a mandatory SPIR-V terminator (`term = some t`). -/
def AllBlocksTerminated (cfg : SpvCfg) : Prop :=
  ∀ blk, blk ∈ cfg.blocks → ∃ t, blk.term = some t

/-- Every outgoing branch target of every block resolves to an existing block in `cfg`. -/
def ClosedCfg (cfg : SpvCfg) : Prop :=
  ∀ blk, blk ∈ cfg.blocks → ∀ v, v ∈ blk.succs → ∃ dst, cfg.getBlock v = some dst

/-- SPIR-V Section 2.11 merge-instruction / terminator compatibility:
    - `OpSelectionMerge` pairs only with `OpBranchConditional`.
    - `OpLoopMerge` pairs only with `OpBranch` or `OpBranchConditional`. -/
def MergeTermCompatible (m : MergeOp) (t : SpvTerm) : Prop :=
  match m, t with
  | .none, _ => True
  | .selectionMerge _, .branchCond _ _ _ => True
  | .loopMerge _ _, .branch _ => True
  | .loopMerge _ _, .branchCond _ _ _ => True
  | _, _ => False

/-- Mandatory structured merge-block terminator invariant:
    1. Every block has a mandatory terminator compatible with its `MergeOp`.
    2. For every `OpSelectionMerge m` in header `h`: `m ≠ h`, and `m` exists in `cfg`
       with a mandatory terminator.
    3. For every `OpLoopMerge m c` in header `h`: `m ≠ h`, `m ≠ c`, and both `m` and `c`
       exist in `cfg` with mandatory terminators. -/
def StructuredMergeTerminators (cfg : SpvCfg) : Prop :=
  (∀ blk, blk ∈ cfg.blocks →
    ∃ t, blk.term = some t ∧ MergeTermCompatible blk.merge t) ∧
  (∀ blk m, blk ∈ cfg.blocks → blk.merge = .selectionMerge m →
    m ≠ blk.id ∧ ∃ mb mt, cfg.getBlock m = some mb ∧ mb.term = some mt) ∧
  (∀ blk m c, blk ∈ cfg.blocks → blk.merge = .loopMerge m c →
    m ≠ blk.id ∧ m ≠ c ∧
    (∃ mb mt, cfg.getBlock m = some mb ∧ mb.term = some mt) ∧
    (∃ cb ct, cfg.getBlock c = some cb ∧ cb.term = some ct))

/-- SPIR-V Section 2.11 structured merge dominance invariant:
    - Every `OpSelectionMerge m` header strictly dominates `m`.
    - Every `OpLoopMerge m c` header strictly dominates `m` and dominates `c`. -/
def StructuredMergeDom (cfg : SpvCfg) : Prop :=
  (∀ blk m, blk ∈ cfg.blocks → blk.merge = .selectionMerge m →
    StrictDom cfg blk.id m) ∧
  (∀ blk m c, blk ∈ cfg.blocks → blk.merge = .loopMerge m c →
    StrictDom cfg blk.id m ∧ Dominates cfg blk.id c)

/-- Every SSA ID in `cfg` is defined at most once across all blocks and instructions. -/
def UniqueSsaDefs (cfg : SpvCfg) : Prop :=
  NoDup (cfg.blocks.flatMap SpvBlock.definedIds)

/-- An SSA value `v` is defined in block `b`. -/
def DefinedInBlock (cfg : SpvCfg) (d : BlockId) (v : SsaId) : Prop :=
  ∃ blk, cfg.getBlock d = some blk ∧ v ∈ blk.definedIds

/-- An SSA value `v` is defined in block `blk` strictly before instruction index `i`. -/
def DefinedBeforeInst (blk : SpvBlock) (i : Nat) (v : SsaId) : Prop :=
  v ∈ blk.phis.map (·.dst) ∨
  ∃ k, k < i ∧ ∃ inst, blk.insts[k]? = some inst ∧ inst.dst = v

/-- Vulkan SPIR-V Section 2.16.1 SSA Definition Dominance Invariant:
    - **D1 (Instruction uses)**: every operand `v` of instruction `i` in block `b` is
      either defined earlier in `b` or defined in a block `d` strictly dominating `b`.
    - **D2 (Terminator uses)**: every operand `v` of `b`'s terminator is either defined
      in `b` or defined in a block `d` strictly dominating `b`.
    - **D3 (`OpPhi` incoming edges)**: for every `(v, pred)` of an `OpPhi` in block `b`,
      `pred → b` is a CFG edge and `v` is defined in a block `d` dominating `pred`. -/
def SsaDominanceValid (cfg : SpvCfg) : Prop :=
  (∀ blk, blk ∈ cfg.blocks →
    ∀ i inst, blk.insts[i]? = some inst → ∀ v, v ∈ inst.uses →
      DefinedBeforeInst blk i v ∨
      ∃ d, DefinedInBlock cfg d v ∧ StrictDom cfg d blk.id) ∧
  (∀ blk t, blk ∈ cfg.blocks → blk.term = some t → ∀ v, v ∈ t.uses →
    v ∈ blk.definedIds ∨
    ∃ d, DefinedInBlock cfg d v ∧ StrictDom cfg d blk.id) ∧
  (∀ blk phi, blk ∈ cfg.blocks → phi ∈ blk.phis →
    ∀ v pred, (v, pred) ∈ phi.incomings →
      cfg.hasEdge pred blk.id ∧
      ∃ d, DefinedInBlock cfg d v ∧ Dominates cfg d pred)

/-! ## 5. Operational Def-Before-Use Preservation Along Execution Paths -/

/-- An SSA value `v` has been defined by some block along an execution path `p`. -/
def DefinedAlongPath (cfg : SpvCfg) (p : List BlockId) (v : SsaId) : Prop :=
  ∃ d, d ∈ p ∧ DefinedInBlock cfg d v

/-- **Operational Def-Before-Use Theorem**:
    If `cfg` satisfies `SsaDominanceValid`, then along EVERY entry-rooted execution
    path `p` reaching block `b`:
    1. Every instruction operand in `b` is either defined earlier in `b` or defined by
       a strict ancestor block already visited on `p`.
    2. Every terminator operand in `b` is defined in `b` or by a block already visited on `p`.
    3. Every `OpPhi` incoming value `(v, pred)` arriving along edge `pred → b` is defined
       by a block already visited on the prefix path reaching `pred`. -/
theorem ssa_dom_implies_defined_along_path {cfg : SpvCfg}
    (hssa : SsaDominanceValid cfg) :
    (∀ blk p, blk ∈ cfg.blocks → Path cfg cfg.entry blk.id p →
      ∀ i inst, blk.insts[i]? = some inst → ∀ v, v ∈ inst.uses →
        DefinedBeforeInst blk i v ∨ DefinedAlongPath cfg p v) ∧
    (∀ blk t p, blk ∈ cfg.blocks → blk.term = some t → Path cfg cfg.entry blk.id p →
      ∀ v, v ∈ t.uses → v ∈ blk.definedIds ∨ DefinedAlongPath cfg p v) ∧
    (∀ blk phi pred p, blk ∈ cfg.blocks → phi ∈ blk.phis →
      ∀ v, (v, pred) ∈ phi.incomings → Path cfg cfg.entry pred p →
        DefinedAlongPath cfg p v) := by
  rcases hssa with ⟨hinst, hterm, hphi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro blk p hblk hp i inst hget v hv
    rcases hinst blk hblk i inst hget v hv with hloc | ⟨d, hdef, hdom⟩
    · exact Or.inl hloc
    · exact Or.inr ⟨d, hdom.1 p hp, hdef⟩
  · intro blk t p hblk ht hp v hv
    rcases hterm blk t hblk ht v hv with hloc | ⟨d, hdef, hdom⟩
    · exact Or.inl hloc
    · exact Or.inr ⟨d, hdom.1 p hp, hdef⟩
  · intro blk phi pred p hblk hph v hinc hp
    rcases (hphi blk phi hblk hph v pred hinc).2 with ⟨d, hdef, hdom⟩
    exact ⟨d, hdom p hp, hdef⟩

/-! ## 6. Source Well-Formedness (`SrcStmtWf`, `SrcFuncWf`) -/

/-- Well-formedness of a structured source statement under in-scope definitions `env`. -/
inductive SrcStmtWf : List SsaId → SrcStmt → Prop where
  | nop (env : List SsaId) : SrcStmtWf env .nop
  | letBind {env : List SsaId} {dst : SsaId} {rhs : SrcExpr}
      (huses : ∀ v, v ∈ rhs.uses → v ∈ env)
      (hfresh : dst ∉ env) :
      SrcStmtWf env (.letBind dst rhs)
  | seq {env : List SsaId} {s1 s2 : SrcStmt}
      (h1 : SrcStmtWf env s1)
      (h2 : SrcStmtWf (s1.exportedDefs ++ env) s2)
      (hdisj : Disjoint s1.allDefs s2.allDefs) :
      SrcStmtWf env (.seq s1 s2)
  | ite {env : List SsaId} {cond phiDst thenVal elseVal : SsaId}
      {thenBr elseBr : SrcStmt}
      (hcond : cond ∈ env)
      (hthen : SrcStmtWf env thenBr)
      (helse : SrcStmtWf env elseBr)
      (hthenVal : thenVal ∈ thenBr.exportedDefs ++ env)
      (helseVal : elseVal ∈ elseBr.exportedDefs ++ env)
      (hphiFresh : phiDst ∉ env)
      (hphiNotThen : phiDst ∉ thenBr.allDefs)
      (hphiNotElse : phiDst ∉ elseBr.allDefs)
      (hbrDisj : Disjoint thenBr.allDefs elseBr.allDefs) :
      SrcStmtWf env (.ite cond thenBr elseBr phiDst thenVal elseVal)
  | whileLoop {env : List SsaId} {hdrCond loopDst initVal stepVal : SsaId}
      {body : SrcStmt}
      (hinit : initVal ∈ env)
      (hloopFresh : loopDst ∉ env)
      (hcond : hdrCond ∈ loopDst :: env)
      (hbody : SrcStmtWf (loopDst :: env) body)
      (hstep : stepVal ∈ body.exportedDefs ++ (loopDst :: env)) :
      SrcStmtWf env (.whileLoop hdrCond body loopDst initVal stepVal)

/-- Well-formedness of a complete source function. -/
structure SrcFuncWf (f : SrcFunc) : Prop where
  paramsNoDup : NoDup f.params
  bodyWf : SrcStmtWf f.params f.body
  retInScope : f.retVal ∈ f.body.exportedDefs ++ f.params

/-- Executable decidable checker for `SrcStmtWf`. -/
def srcStmtWfCheck (env : List SsaId) : SrcStmt → Bool
  | .nop => true
  | .letBind dst rhs =>
    rhs.uses.all (fun v => env.contains v) && !env.contains dst
  | .seq s1 s2 =>
    srcStmtWfCheck env s1 &&
    srcStmtWfCheck (s1.exportedDefs ++ env) s2 &&
    s1.allDefs.all (fun v => !s2.allDefs.contains v)
  | .ite cond thenBr elseBr phiDst thenVal elseVal =>
    env.contains cond &&
    srcStmtWfCheck env thenBr &&
    srcStmtWfCheck env elseBr &&
    (thenBr.exportedDefs ++ env).contains thenVal &&
    (elseBr.exportedDefs ++ env).contains elseVal &&
    !env.contains phiDst &&
    !thenBr.allDefs.contains phiDst &&
    !elseBr.allDefs.contains phiDst &&
    thenBr.allDefs.all (fun v => !elseBr.allDefs.contains v)
  | .whileLoop hdrCond body loopDst initVal stepVal =>
    env.contains initVal &&
    !env.contains loopDst &&
    (loopDst :: env).contains hdrCond &&
    srcStmtWfCheck (loopDst :: env) body &&
    (body.exportedDefs ++ (loopDst :: env)).contains stepVal

/-- Executable decidable checker for `SrcFuncWf`. -/
def srcFuncWfCheck (f : SrcFunc) : Bool :=
  noDupCheck f.params &&
  srcStmtWfCheck f.params f.body &&
  (f.body.exportedDefs ++ f.params).contains f.retVal

theorem srcStmtWfCheck_sound :
    ∀ (s : SrcStmt) (env : List SsaId), srcStmtWfCheck env s = true → SrcStmtWf env s := by
  intro s
  induction s with
  | nop => intro env _; exact SrcStmtWf.nop env
  | letBind dst rhs =>
    intro env h
    simp only [srcStmtWfCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨huses, hfresh⟩
    refine SrcStmtWf.letBind ?_ ?_
    · intro v hv
      exact List.contains_iff_mem.mp (huses v hv)
    · intro hmem
      have hc := List.contains_iff_mem.mpr hmem
      rw [hc] at hfresh; cases hfresh
  | seq s1 s2 ih1 ih2 =>
    intro env h
    simp only [srcStmtWfCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨h1, h2⟩, hdisj⟩
    refine SrcStmtWf.seq (ih1 env h1) (ih2 _ h2) ?_
    intro x hx1 hx2
    have hnot := hdisj x hx1
    have hc := List.contains_iff_mem.mpr hx2
    rw [hc] at hnot; cases hnot
  | ite cond thenBr elseBr phiDst thenVal elseVal ih1 ih2 =>
    intro env h
    simp only [srcStmtWfCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hc, h1⟩, h2⟩, htv⟩, hev⟩, hpf⟩, hpt⟩, hpe⟩, hdisj⟩
    refine SrcStmtWf.ite
      (List.contains_iff_mem.mp hc)
      (ih1 env h1) (ih2 env h2)
      (List.contains_iff_mem.mp htv)
      (List.contains_iff_mem.mp hev)
      (fun hm => by rw [List.contains_iff_mem.mpr hm] at hpf; cases hpf)
      (fun hm => by rw [List.contains_iff_mem.mpr hm] at hpt; cases hpt)
      (fun hm => by rw [List.contains_iff_mem.mpr hm] at hpe; cases hpe)
      (fun x hx1 hx2 => by
        have hnot := hdisj x hx1
        rw [List.contains_iff_mem.mpr hx2] at hnot; cases hnot)
  | whileLoop hdrCond body loopDst initVal stepVal ih =>
    intro env h
    simp only [srcStmtWfCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨hi, hlf⟩, hc⟩, hb⟩, hs⟩
    exact SrcStmtWf.whileLoop
      (List.contains_iff_mem.mp hi)
      (fun hm => by rw [List.contains_iff_mem.mpr hm] at hlf; cases hlf)
      (List.contains_iff_mem.mp hc)
      (ih _ hb)
      (List.contains_iff_mem.mp hs)

theorem srcFuncWfCheck_sound {f : SrcFunc} (h : srcFuncWfCheck f = true) :
    SrcFuncWf f := by
  simp only [srcFuncWfCheck, Bool.and_eq_true] at h
  rcases h with ⟨⟨hnd, hb⟩, hret⟩
  exact {
    paramsNoDup := noDupCheck_sound hnd
    bodyWf := srcStmtWfCheck_sound f.body f.params hb
    retInScope := List.contains_iff_mem.mp hret
  }

theorem srcStmtWf_allDefs_disjoint_env {env : List SsaId} {s : SrcStmt}
    (hwf : SrcStmtWf env s) : Disjoint s.allDefs env := by
  induction hwf with
  | nop _ => intro _ h; cases h
  | letBind _ hfresh =>
    intro x hx hmem
    have hxd : x = _ := List.mem_singleton.mp hx
    subst hxd
    exact hfresh hmem
  | @seq env s1 s2 _ _ _ ih1 ih2 =>
    intro x hx hmem
    rcases List.mem_append.mp hx with h1 | h2
    · exact ih1 x h1 hmem
    · exact ih2 x h2 (List.mem_append_right _ hmem)
  | @ite env _ phiDst _ _ _ _ _ _ _ _ _ hphiFresh _ _ _ ih1 ih2 =>
    intro x hx hmem
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hphiFresh hmem
    · rcases List.mem_append.mp htail with h1 | h2
      · exact ih1 x h1 hmem
      · exact ih2 x h2 hmem
  | @whileLoop env _ loopDst _ _ _ _ hloopFresh _ _ _ ih =>
    intro x hx hmem
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hloopFresh hmem
    · exact ih x htail (List.mem_cons_of_mem _ hmem)

theorem srcStmtWf_allDefs_noDup {env : List SsaId} {s : SrcStmt}
    (hwf : SrcStmtWf env s) : NoDup s.allDefs := by
  induction hwf with
  | nop _ => trivial
  | letBind _ _ => exact ⟨(by intro h; cases h), trivial⟩
  | seq _ _ hdisj ih1 ih2 => exact noDup_append ih1 ih2 hdisj
  | ite _ _ _ _ _ _ hnot1 hnot2 hbrDisj ih1 ih2 =>
    refine ⟨?_, noDup_append ih1 ih2 hbrDisj⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnot1 h1
    · exact hnot2 h2
  | @whileLoop env _ loopDst _ _ body _ _ _ hbody _ ih =>
    refine ⟨?_, ih⟩
    intro hmem
    exact srcStmtWf_allDefs_disjoint_env hbody loopDst hmem (List.mem_cons_self ..)

/-! ## 7. Compositional Structured Vulkan SPIR-V CFG Lowering -/

/-- Compositional structured statement lowering into Vulkan SPIR-V basic blocks.
    Emits blocks with IDs in `{entryBlk} ∪ [nextBlk, nextBlk')` whose sole entry
    is `entryBlk` and whose sole exit to outside the fragment targets `exitBlk`. -/
def lowerStmt (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId) :
    List SpvBlock × BlockId :=
  match s with
  | .nop =>
    let blk : SpvBlock := {
      id := entryBlk, phis := [], insts := [],
      merge := .none, term := some (.branch exitBlk)
    }
    ([blk], nextBlk)
  | .letBind dst rhs =>
    let blk : SpvBlock := {
      id := entryBlk, phis := [], insts := [{ dst := dst, uses := rhs.uses }],
      merge := .none, term := some (.branch exitBlk)
    }
    ([blk], nextBlk)
  | .seq s1 s2 =>
    let midBlk := nextBlk
    let r1 := lowerStmt s1 entryBlk midBlk (nextBlk + 1)
    let r2 := lowerStmt s2 midBlk exitBlk r1.2
    (r1.1 ++ r2.1, r2.2)
  | .ite cond thenBr elseBr phiDst thenVal elseVal =>
    let thenEntry := nextBlk
    let elseEntry := nextBlk + 1
    let thenExit := nextBlk + 2
    let elseExit := nextBlk + 3
    let mergeBlk := nextBlk + 4
    let hdr : SpvBlock := {
      id := entryBlk, phis := [], insts := [],
      merge := .selectionMerge mergeBlk,
      term := some (.branchCond cond thenEntry elseEntry)
    }
    let r1 := lowerStmt thenBr thenEntry thenExit (nextBlk + 5)
    let thenLatch : SpvBlock := {
      id := thenExit, phis := [], insts := [],
      merge := .none, term := some (.branch mergeBlk)
    }
    let r2 := lowerStmt elseBr elseEntry elseExit r1.2
    let elseLatch : SpvBlock := {
      id := elseExit, phis := [], insts := [],
      merge := .none, term := some (.branch mergeBlk)
    }
    let mergeB : SpvBlock := {
      id := mergeBlk,
      phis := [{ dst := phiDst, incomings := [(thenVal, thenExit), (elseVal, elseExit)] }],
      insts := [],
      merge := .none,
      term := some (.branch exitBlk)
    }
    (hdr :: (r1.1 ++ [thenLatch] ++ r2.1 ++ [elseLatch, mergeB]), r2.2)
  | .whileLoop hdrCond body loopDst initVal stepVal =>
    let hdrBlk := nextBlk
    let bodyEntry := nextBlk + 1
    let contBlk := nextBlk + 2
    let mergeBlk := nextBlk + 3
    let preHdr : SpvBlock := {
      id := entryBlk, phis := [], insts := [],
      merge := .none, term := some (.branch hdrBlk)
    }
    let hdr : SpvBlock := {
      id := hdrBlk,
      phis := [{ dst := loopDst, incomings := [(initVal, entryBlk), (stepVal, contBlk)] }],
      insts := [],
      merge := .loopMerge mergeBlk contBlk,
      term := some (.branchCond hdrCond bodyEntry mergeBlk)
    }
    let r1 := lowerStmt body bodyEntry contBlk (nextBlk + 4)
    let contB : SpvBlock := {
      id := contBlk, phis := [], insts := [],
      merge := .none, term := some (.branch hdrBlk)
    }
    let mergeB : SpvBlock := {
      id := mergeBlk, phis := [], insts := [],
      merge := .none, term := some (.branch exitBlk)
    }
    (preHdr :: hdr :: (r1.1 ++ [contB, mergeB]), r1.2)

/-- Lowers a complete structured source function to a Vulkan SPIR-V CFG:
    - Block `0`: entry prologue defining `f.params` and branching to block `1`.
    - Blocks `1, [3..next)`: lowered structured body exiting to block `2`.
    - Block `2`: unified function return block executing `OpReturnValue f.retVal`. -/
def lowerFunc (f : SrcFunc) : SpvCfg :=
  let entryB : SpvBlock := {
    id := 0,
    phis := [],
    insts := f.params.map (fun p => { dst := p, uses := [] }),
    merge := .none,
    term := some (.branch 1)
  }
  let r := lowerStmt f.body 1 2 3
  let retB : SpvBlock := {
    id := 2,
    phis := [],
    insts := [],
    merge := .none,
    term := some (.retVal f.retVal)
  }
  { entry := 0, blocks := entryB :: (r.1 ++ [retB]) }

/-! ## 8. Structural Properties of `lowerStmt` (Block-ID Range, Disjointness, Edges, Defs) -/

/-- Region membership predicate for a lowered statement fragment. -/
def InFrag (entryBlk nextBlk nextBlk' : BlockId) (b : BlockId) : Prop :=
  b = entryBlk ∨ (nextBlk ≤ b ∧ b < nextBlk')

theorem lowerStmt_next_ge (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId) :
    nextBlk ≤ (lowerStmt s entryBlk exitBlk nextBlk).2 := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop => exact Nat.le_refl _
  | letBind _ _ => exact Nat.le_refl _
  | seq s1 s2 ih1 ih2 =>
    simp only [lowerStmt]
    have h1 := ih1 entryBlk nextBlk (nextBlk + 1)
    have h2 := ih2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    omega
  | ite _ thenBr elseBr _ _ _ ih1 ih2 =>
    simp only [lowerStmt]
    have h1 := ih1 nextBlk (nextBlk + 2) (nextBlk + 5)
    have h2 := ih2 (nextBlk + 1) (nextBlk + 3)
      (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    omega
  | whileLoop _ body _ _ _ ih =>
    simp only [lowerStmt]
    have h1 := ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    omega

/-- Every block emitted by `lowerStmt` has its ID in `InFrag entryBlk nextBlk nextBlk'`. -/
theorem lowerStmt_ids_in_frag (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId) :
    ∀ blk, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 →
      InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 blk.id := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop =>
    intro blk h
    simp only [lowerStmt, List.mem_singleton] at h
    subst h; exact Or.inl rfl
  | letBind _ _ =>
    intro blk h
    simp only [lowerStmt, List.mem_singleton] at h
    subst h; exact Or.inl rfl
  | seq s1 s2 ih1 ih2 =>
    intro blk h
    simp only [lowerStmt, List.mem_append] at h ⊢
    have hge1 := lowerStmt_next_ge s1 entryBlk nextBlk (nextBlk + 1)
    have hge2 := lowerStmt_next_ge s2 nextBlk exitBlk
      (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    rcases h with h1 | h2
    · rcases ih1 entryBlk nextBlk (nextBlk + 1) blk h1 with heq | ⟨hl, hr⟩
      · exact Or.inl heq
      · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
    · rcases ih2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2 blk h2 with
        heq | ⟨hl, hr⟩
      · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
  | ite _ thenBr elseBr _ _ _ ih1 ih2 =>
    intro blk h
    simp only [lowerStmt] at h ⊢
    have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
    have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3)
      (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    rcases List.mem_cons.mp h with rfl | htail
    · exact Or.inl rfl
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
      · rcases ih1 nextBlk (nextBlk + 2) (nextBlk + 5) blk h1 with heq | ⟨hl, hr⟩
        · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      · rcases ih2 (nextBlk + 1) (nextBlk + 3)
          (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2 blk h2 with heq | ⟨hl, hr⟩
        · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
  | whileLoop _ body _ _ _ ih =>
    intro blk h
    simp only [lowerStmt] at h ⊢
    have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    rcases List.mem_cons.mp h with rfl | h1
    · exact Or.inl rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with hb | rfl | rfl
        · rcases ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) blk hb with heq | ⟨hl, hr⟩
          · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩

/-- Every block ID in `InFrag entryBlk nextBlk nextBlk'` is actually emitted by `lowerStmt`. -/
theorem lowerStmt_frag_complete (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId) :
    ∀ b, InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 b →
      ∃ blk, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 ∧ blk.id = b := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop =>
    intro b hb
    rcases hb with rfl | ⟨hl, hr⟩
    · exact ⟨_, List.mem_singleton_self _, rfl⟩
    · simp [lowerStmt] at hr; omega
  | letBind _ _ =>
    intro b hb
    rcases hb with rfl | ⟨hl, hr⟩
    · exact ⟨_, List.mem_singleton_self _, rfl⟩
    · simp [lowerStmt] at hr; omega
  | seq s1 s2 ih1 ih2 =>
    intro b hb
    simp only [lowerStmt] at hb ⊢
    let mid := nextBlk
    let n1 := (lowerStmt s1 entryBlk mid (nextBlk + 1)).2
    have hge1 := lowerStmt_next_ge s1 entryBlk mid (nextBlk + 1)
    rcases hb with heq | ⟨hl, hr⟩
    · rw [heq]
      rcases ih1 entryBlk mid (nextBlk + 1) entryBlk (Or.inl rfl) with ⟨blk, hm, hid⟩
      exact ⟨blk, List.mem_append_left _ hm, hid⟩
    · by_cases hmid : b = mid
      · subst hmid
        rcases ih2 mid exitBlk n1 mid (Or.inl rfl) with ⟨blk, hm, hid⟩
        exact ⟨blk, List.mem_append_right _ hm, hid⟩
      · by_cases hlt1 : b < n1
        · rcases ih1 entryBlk mid (nextBlk + 1) b (Or.inr ⟨by omega, hlt1⟩) with ⟨blk, hm, hid⟩
          exact ⟨blk, List.mem_append_left _ hm, hid⟩
        · rcases ih2 mid exitBlk n1 b (Or.inr ⟨by omega, hr⟩) with ⟨blk, hm, hid⟩
          exact ⟨blk, List.mem_append_right _ hm, hid⟩
  | ite _ thenBr elseBr phiDst thenVal elseVal ih1 ih2 =>
    intro b hb
    simp only [lowerStmt] at hb ⊢
    let n1 := (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
    rcases hb with rfl | ⟨hl, hr⟩
    · exact ⟨_, List.mem_cons_self .., rfl⟩
    · by_cases h0 : b = nextBlk
      · rw [h0]
        rcases ih1 nextBlk (nextBlk + 2) (nextBlk + 5) nextBlk (Or.inl rfl) with ⟨blk, hm, hid⟩
        exact ⟨blk, List.mem_cons_of_mem _ (by simp [hm]), hid⟩
      · by_cases h1 : b = nextBlk + 1
        · rw [h1]
          rcases ih2 (nextBlk + 1) (nextBlk + 3) n1 (nextBlk + 1) (Or.inl rfl) with ⟨blk, hm, hid⟩
          exact ⟨blk, List.mem_cons_of_mem _ (by simp [n1, hm]), hid⟩
        · by_cases h2 : b = nextBlk + 2
          · rw [h2]
            exact ⟨{ id := nextBlk + 2, phis := [], insts := [], merge := .none,
                     term := some (.branch (nextBlk + 4)) },
                   List.mem_cons_of_mem _ (by simp), rfl⟩
          · by_cases h3 : b = nextBlk + 3
            · rw [h3]
              exact ⟨{ id := nextBlk + 3, phis := [], insts := [], merge := .none,
                       term := some (.branch (nextBlk + 4)) },
                     List.mem_cons_of_mem _ (by simp), rfl⟩
            · by_cases h4 : b = nextBlk + 4
              · rw [h4]
                exact ⟨{ id := nextBlk + 4,
                         phis := [{ dst := phiDst, incomings := [(thenVal, nextBlk + 2), (elseVal, nextBlk + 3)] }],
                         insts := [], merge := .none, term := some (.branch exitBlk) },
                       List.mem_cons_of_mem _ (by simp), rfl⟩
              · by_cases hlt1 : b < n1
                · rcases ih1 nextBlk (nextBlk + 2) (nextBlk + 5) b (Or.inr ⟨by omega, hlt1⟩) with
                    ⟨blk, hm, hid⟩
                  exact ⟨blk, List.mem_cons_of_mem _ (by simp [hm]), hid⟩
                · rcases ih2 (nextBlk + 1) (nextBlk + 3) n1 b (Or.inr ⟨by omega, hr⟩) with
                    ⟨blk, hm, hid⟩
                  exact ⟨blk, List.mem_cons_of_mem _ (by simp [n1, hm]), hid⟩
  | whileLoop _ body _ _ _ ih =>
    intro b hb
    simp only [lowerStmt] at hb ⊢
    have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    rcases hb with rfl | ⟨hl, hr⟩
    · exact ⟨_, List.mem_cons_self .., rfl⟩
    · by_cases h0 : b = nextBlk
      · rw [h0]
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
      · by_cases h1 : b = nextBlk + 1
        · rw [h1]
          rcases ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) (nextBlk + 1) (Or.inl rfl) with
            ⟨blk, hm, hid⟩
          exact ⟨blk, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [hm])), hid⟩
        · by_cases h2 : b = nextBlk + 2
          · rw [h2]
            exact ⟨{ id := nextBlk + 2, phis := [], insts := [], merge := .none,
                     term := some (.branch nextBlk) },
                   List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp)), rfl⟩
          · by_cases h3 : b = nextBlk + 3
            · rw [h3]
              exact ⟨{ id := nextBlk + 3, phis := [], insts := [], merge := .none,
                       term := some (.branch exitBlk) },
                     List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp)), rfl⟩
            · rcases ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) b (Or.inr ⟨by omega, hr⟩) with
                ⟨blk, hm, hid⟩
              exact ⟨blk, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [hm])), hid⟩

/-- `lowerStmt` produces pairwise distinct block IDs whenever `entryBlk < nextBlk`. -/
theorem lowerStmt_unique_ids (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId)
    (hlt : entryBlk < nextBlk) :
    NoDup ((lowerStmt s entryBlk exitBlk nextBlk).1.map (·.id)) := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop => exact ⟨(by intro h; cases h), trivial⟩
  | letBind _ _ => exact ⟨(by intro h; cases h), trivial⟩
  | seq s1 s2 ih1 ih2 =>
    simp only [lowerStmt, List.map_append]
    let n1 := (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    have hge1 := lowerStmt_next_ge s1 entryBlk nextBlk (nextBlk + 1)
    apply noDup_append
    · exact ih1 entryBlk nextBlk (nextBlk + 1) (by omega)
    · exact ih2 nextBlk exitBlk n1 (by omega)
    · intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨b1, hb1, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨b2, hb2, heq⟩
      have hi1 := lowerStmt_ids_in_frag s1 entryBlk nextBlk (nextBlk + 1) b1 hb1
      have hi2 := lowerStmt_ids_in_frag s2 nextBlk exitBlk n1 b2 hb2
      rcases hi1 with h1 | ⟨h1l, h1r⟩ <;> rcases hi2 with h2 | ⟨h2l, h2r⟩ <;> omega
  | ite _ thenBr elseBr _ _ _ ih1 ih2 =>
    simp only [lowerStmt, List.map_cons, List.map_append]
    let n1 := (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
    have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3) (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    have hnd1 := ih1 nextBlk (nextBlk + 2) (nextBlk + 5) (by omega)
    have hnd2 := ih2 (nextBlk + 1) (nextBlk + 3) n1 (by omega)
    have hmem1 : ∀ x, x ∈ (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).1.map (·.id) →
        x = nextBlk ∨ (nextBlk + 5 ≤ x ∧ x < n1) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact lowerStmt_ids_in_frag thenBr nextBlk (nextBlk + 2) (nextBlk + 5) b hb
    have hmem2 : ∀ x, x ∈ (lowerStmt elseBr (nextBlk + 1) (nextBlk + 3) n1).1.map (·.id) →
        x = nextBlk + 1 ∨ (n1 ≤ x ∧ x < (lowerStmt elseBr (nextBlk + 1) (nextBlk + 3) n1).2) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact lowerStmt_ids_in_frag elseBr (nextBlk + 1) (nextBlk + 3) n1 b hb
    constructor
    · intro hmem
      simp only [List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((h | h) | h) | h | h)
      · rcases hmem1 _ h with h' | ⟨_, _⟩ <;> omega
      · omega
      · rcases hmem2 _ h with h' | ⟨_, _⟩ <;> omega
      · omega
      · omega
    · apply noDup_append
      · apply noDup_append
        · apply noDup_append hnd1 (noDup_singleton _)
          intro x hx h2
          have h2' : x = nextBlk + 2 := List.mem_singleton.mp h2
          rcases hmem1 x hx with h' | ⟨_, _⟩ <;> omega
        · exact hnd2
        · intro x hx1 hx2
          rcases List.mem_append.mp hx1 with h1 | h1
          · rcases hmem1 x h1 with ha | ⟨_, _⟩ <;> rcases hmem2 x hx2 with hb | ⟨_, _⟩ <;> omega
          · have h1' : x = nextBlk + 2 := List.mem_singleton.mp h1
            rcases hmem2 x hx2 with hb | ⟨_, _⟩ <;> omega
      · exact noDup_pair (by omega)
      · intro x hx1 hx2
        simp only [List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
        simp only [List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx1
        rcases hx1 with ((h1 | h1) | h1)
        · rcases hmem1 x h1 with ha | ⟨_, _⟩ <;> rcases hx2 with hb | hb <;> ((try dsimp only at *); omega)
        · rcases hx2 with hb | hb <;> ((try dsimp only at *); omega)
        · rcases hmem2 x h1 with ha | ⟨_, _⟩ <;> rcases hx2 with hb | hb <;> ((try dsimp only at *); omega)
  | whileLoop _ body _ _ _ ih =>
    simp only [lowerStmt, List.map_cons, List.map_append]
    have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    have hnd1 := ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) (by omega)
    have hmem1 : ∀ x, x ∈ (lowerStmt body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)).1.map (·.id) →
        x = nextBlk + 1 ∨ (nextBlk + 4 ≤ x ∧ x < (lowerStmt body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)).2) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact lowerStmt_ids_in_frag body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) b hb
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      simp only [List.map_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h
      · omega
      · rcases hmem1 _ h with ha | ⟨_, _⟩ <;> omega
      · omega
      · omega
    · intro hmem
      simp only [List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h
      · rcases hmem1 _ h with ha | ⟨_, _⟩ <;> omega
      · omega
      · omega
    · apply noDup_append hnd1 (noDup_pair (by omega))
      intro x hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hmem1 x hx1 with ha | ⟨_, _⟩ <;> rcases hx2 with hb | hb <;> omega

/-- Every block emitted by `lowerStmt` has a mandatory terminator compatible with its `MergeOp`,
    and every successor lies in `InFrag entryBlk nextBlk nextBlk' ∪ {exitBlk}`. -/
theorem lowerStmt_term_and_edges (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId) :
    ∀ blk, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 →
      (∃ t, blk.term = some t ∧ MergeTermCompatible blk.merge t) ∧
      (∀ v, v ∈ blk.succs →
        InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 v ∨ v = exitBlk) := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop =>
    intro blk h
    simp only [lowerStmt, List.mem_singleton] at h
    subst h
    refine ⟨⟨.branch exitBlk, rfl, trivial⟩, ?_⟩
    intro v hv
    simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
    exact Or.inr hv
  | letBind _ _ =>
    intro blk h
    simp only [lowerStmt, List.mem_singleton] at h
    subst h
    refine ⟨⟨.branch exitBlk, rfl, trivial⟩, ?_⟩
    intro v hv
    simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
    exact Or.inr hv
  | seq s1 s2 ih1 ih2 =>
    intro blk h
    simp only [lowerStmt, List.mem_append] at h ⊢
    let n1 := (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    have hge1 := lowerStmt_next_ge s1 entryBlk nextBlk (nextBlk + 1)
    have hge2 := lowerStmt_next_ge s2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    rcases h with h1 | h2
    · rcases ih1 entryBlk nextBlk (nextBlk + 1) blk h1 with ⟨ht, hs⟩
      refine ⟨ht, fun v hv => ?_⟩
      rcases hs v hv with (heq | ⟨hl, hr⟩) | heq
      · exact Or.inl (Or.inl heq)
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · rcases ih2 nextBlk exitBlk n1 blk h2 with ⟨ht, hs⟩
      refine ⟨ht, fun v hv => ?_⟩
      rcases hs v hv with (heq | ⟨hl, hr⟩) | heq
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr heq
  | ite cond thenBr elseBr _ _ _ ih1 ih2 =>
    intro blk h
    simp only [lowerStmt] at h ⊢
    let n1 := (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
    have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3) (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    rcases List.mem_cons.mp h with rfl | htail
    · refine ⟨⟨.branchCond cond nextBlk (nextBlk + 1), rfl, trivial⟩, ?_⟩
      intro v hv
      simp only [SpvBlock.succs, SpvTerm.succs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
      · rcases ih1 nextBlk (nextBlk + 2) (nextBlk + 5) blk h1 with ⟨ht, hs⟩
        refine ⟨ht, fun v hv => ?_⟩
        rcases hs v hv with (heq | ⟨hl, hr⟩) | heq
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · refine ⟨⟨.branch (nextBlk + 4), rfl, trivial⟩, ?_⟩
        intro v hv
        simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
        exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · rcases ih2 (nextBlk + 1) (nextBlk + 3) n1 blk h2 with ⟨ht, hs⟩
        refine ⟨ht, fun v hv => ?_⟩
        rcases hs v hv with (heq | ⟨hl, hr⟩) | heq
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · refine ⟨⟨.branch (nextBlk + 4), rfl, trivial⟩, ?_⟩
        intro v hv
        simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
        exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · refine ⟨⟨.branch exitBlk, rfl, trivial⟩, ?_⟩
        intro v hv
        simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
        exact Or.inr hv
  | whileLoop hdrCond body _ _ _ ih =>
    intro blk h
    simp only [lowerStmt] at h ⊢
    have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    rcases List.mem_cons.mp h with rfl | h1
    · refine ⟨⟨.branch nextBlk, rfl, trivial⟩, ?_⟩
      intro v hv
      simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
      exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · refine ⟨⟨.branchCond hdrCond (nextBlk + 1) (nextBlk + 3), rfl, trivial⟩, ?_⟩
        intro v hv
        simp only [SpvBlock.succs, SpvTerm.succs, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with hb | rfl | rfl
        · rcases ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) blk hb with ⟨ht, hs⟩
          refine ⟨ht, fun v hv => ?_⟩
          rcases hs v hv with (heq | ⟨hl, hr⟩) | heq
          · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · refine ⟨⟨.branch nextBlk, rfl, trivial⟩, ?_⟩
          intro v hv
          simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
          exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · refine ⟨⟨.branch exitBlk, rfl, trivial⟩, ?_⟩
          intro v hv
          simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv
          exact Or.inr hv

/-- Helper: in any `SpvCfg` with unique block IDs, `blk ∈ cfg.blocks` implies `cfg.getBlock blk.id = some blk`. -/
theorem find?_id_of_mem : ∀ {blks : List SpvBlock}, NoDup (blks.map (·.id)) →
    ∀ {blk : SpvBlock}, blk ∈ blks → blks.find? (fun b => b.id == blk.id) = some blk
  | [], _, _, hmem => by cases hmem
  | hd :: tl, huniq, blk, hmem => by
    simp only [List.map_cons] at huniq
    rcases huniq with ⟨hnot, htl⟩
    simp only [List.find?]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp
    · have hne : hd.id ≠ blk.id := by
        intro heq
        apply hnot
        exact List.mem_map.mpr ⟨blk, hmem', heq.symm⟩
      have hbeq : (hd.id == blk.id) = false := beq_false_of_ne hne
      rw [hbeq]
      exact find?_id_of_mem htl hmem'

theorem getBlock_of_mem {cfg : SpvCfg} (huniq : UniqueBlockIds cfg)
    {blk : SpvBlock} (hmem : blk ∈ cfg.blocks) :
    cfg.getBlock blk.id = some blk :=
  find?_id_of_mem huniq hmem

theorem mem_of_getBlock {cfg : SpvCfg} {b : BlockId} {blk : SpvBlock}
    (h : cfg.getBlock b = some blk) : blk ∈ cfg.blocks ∧ blk.id = b := by
  unfold SpvCfg.getBlock at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, beq_iff_eq.mp hpred⟩

/-- Every `OpSelectionMerge` and `OpLoopMerge` emitted by `lowerStmt` has valid
    distinct targets inside the fragment itself. -/
theorem lowerStmt_merge_targets (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId)
    (hlt : entryBlk < nextBlk) :
    (∀ blk m, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 →
      blk.merge = .selectionMerge m →
      m ≠ blk.id ∧ InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 m) ∧
    (∀ blk m c, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 →
      blk.merge = .loopMerge m c →
      m ≠ blk.id ∧ m ≠ c ∧
      InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 m ∧
      InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 c) := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop =>
    refine ⟨?_, ?_⟩
    · intro blk m h hm; simp [lowerStmt] at h; subst h; cases hm
    · intro blk m c h hm; simp [lowerStmt] at h; subst h; cases hm
  | letBind _ _ =>
    refine ⟨?_, ?_⟩
    · intro blk m h hm; simp [lowerStmt] at h; subst h; cases hm
    · intro blk m c h hm; simp [lowerStmt] at h; subst h; cases hm
  | seq s1 s2 ih1 ih2 =>
    let n1 := (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    have hge1 := lowerStmt_next_ge s1 entryBlk nextBlk (nextBlk + 1)
    have hge2 := lowerStmt_next_ge s2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    rcases ih1 entryBlk nextBlk (nextBlk + 1) (by omega) with ⟨hs1, hl1⟩
    rcases ih2 nextBlk exitBlk n1 (by omega) with ⟨hs2, hl2⟩
    refine ⟨?_, ?_⟩
    · intro blk m h hm
      simp only [lowerStmt, List.mem_append] at h ⊢
      rcases h with h1 | h2
      · rcases hs1 blk m h1 hm with ⟨hne, hif | ⟨a, b⟩⟩
        · exact ⟨hne, Or.inl hif⟩
        · exact ⟨hne, Or.inr ⟨by omega, by omega⟩⟩
      · rcases hs2 blk m h2 hm with ⟨hne, hif | ⟨a, b⟩⟩
        · exact ⟨hne, Or.inr ⟨by omega, by omega⟩⟩
        · exact ⟨hne, Or.inr ⟨by omega, by omega⟩⟩
    · intro blk m c h hm
      simp only [lowerStmt, List.mem_append] at h ⊢
      rcases h with h1 | h2
      · rcases hl1 blk m c h1 hm with ⟨h1', h2', hm1, hc1⟩
        refine ⟨h1', h2', ?_, ?_⟩
        · rcases hm1 with h' | ⟨a, b⟩; exact Or.inl h'; exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · rcases hc1 with h' | ⟨a, b⟩; exact Or.inl h'; exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      · rcases hl2 blk m c h2 hm with ⟨h1', h2', hm2, hc2⟩
        refine ⟨h1', h2', ?_, ?_⟩
        · rcases hm2 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · rcases hc2 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
  | ite _ thenBr elseBr _ _ _ ih1 ih2 =>
    let n1 := (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
    have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3) (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    rcases ih1 nextBlk (nextBlk + 2) (nextBlk + 5) (by omega) with ⟨hs1, hl1⟩
    rcases ih2 (nextBlk + 1) (nextBlk + 3) n1 (by omega) with ⟨hs2, hl2⟩
    refine ⟨?_, ?_⟩
    · intro blk m h hm
      simp only [lowerStmt] at h ⊢
      rcases List.mem_cons.mp h with rfl | htail
      · cases hm
        exact ⟨by dsimp only; omega, Or.inr ⟨by omega, by omega⟩⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
        rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
        · rcases hs1 blk m h1 hm with ⟨hne, hif | ⟨a, b⟩⟩ <;> exact ⟨hne, Or.inr ⟨by omega, by omega⟩⟩
        · cases hm
        · rcases hs2 blk m h2 hm with ⟨hne, hif | ⟨a, b⟩⟩ <;> exact ⟨hne, Or.inr ⟨by omega, by omega⟩⟩
        · cases hm
        · cases hm
    · intro blk m c h hm
      simp only [lowerStmt] at h ⊢
      rcases List.mem_cons.mp h with rfl | htail
      · cases hm
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
        rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
        · rcases hl1 blk m c h1 hm with ⟨h1', h2', hm1, hc1⟩
          refine ⟨h1', h2', ?_, ?_⟩
          · rcases hm1 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          · rcases hc1 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · cases hm
        · rcases hl2 blk m c h2 hm with ⟨h1', h2', hm2, hc2⟩
          refine ⟨h1', h2', ?_, ?_⟩
          · rcases hm2 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          · rcases hc2 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · cases hm
        · cases hm
  | whileLoop _ body _ _ _ ih =>
    have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    rcases ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) (by omega) with ⟨hs1, hl1⟩
    refine ⟨?_, ?_⟩
    · intro blk m h hm
      simp only [lowerStmt] at h ⊢
      rcases List.mem_cons.mp h with rfl | h1
      · cases hm
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases hm
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hb | rfl | rfl
          · rcases hs1 blk m hb hm with ⟨hne, hif | ⟨a, b⟩⟩ <;> exact ⟨hne, Or.inr ⟨by omega, by omega⟩⟩
          · cases hm
          · cases hm
    · intro blk m c h hm
      simp only [lowerStmt] at h ⊢
      rcases List.mem_cons.mp h with rfl | h1
      · cases hm
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases hm
          exact ⟨by dsimp only; omega, by omega, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hb | rfl | rfl
          · rcases hl1 blk m c hb hm with ⟨h1', h2', hm1, hc1⟩
            refine ⟨h1', h2', ?_, ?_⟩
            · rcases hm1 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            · rcases hc1 with h' | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          · cases hm
          · cases hm

/-- Every SSA ID defined in `lowerStmt s` is in `s.allDefs`, and `NoDup` is preserved. -/
theorem lowerStmt_definedIds_eq_perm (s : SrcStmt) (entryBlk exitBlk nextBlk : BlockId) :
    (∀ v, v ∈ (lowerStmt s entryBlk exitBlk nextBlk).1.flatMap SpvBlock.definedIds ↔
      v ∈ s.allDefs) ∧
    (NoDup s.allDefs → NoDup ((lowerStmt s entryBlk exitBlk nextBlk).1.flatMap SpvBlock.definedIds)) := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop =>
    refine ⟨fun v => by simp [lowerStmt, SpvBlock.definedIds, SrcStmt.allDefs], fun _ => trivial⟩
  | letBind dst rhs =>
    refine ⟨fun v => by simp [lowerStmt, SpvBlock.definedIds, SrcStmt.allDefs], fun h => h⟩
  | seq s1 s2 ih1 ih2 =>
    rcases ih1 entryBlk nextBlk (nextBlk + 1) with ⟨hiff1, hnd1⟩
    rcases ih2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2 with ⟨hiff2, hnd2⟩
    refine ⟨?_, ?_⟩
    · intro v
      simp only [lowerStmt, List.flatMap_append, SrcStmt.allDefs, List.mem_append]
      rw [hiff1 v, hiff2 v]
    · intro hnd
      simp only [lowerStmt, List.flatMap_append]
      simp only [SrcStmt.allDefs] at hnd
      rcases noDup_append_elim hnd with ⟨h1, h2, hdisj⟩
      apply noDup_append (hnd1 h1) (hnd2 h2)
      intro x hx1 hx2
      exact hdisj x ((hiff1 x).mp hx1) ((hiff2 x).mp hx2)
  | ite _ thenBr elseBr phiDst _ _ ih1 ih2 =>
    rcases ih1 nextBlk (nextBlk + 2) (nextBlk + 5) with ⟨hiff1, hnd1⟩
    rcases ih2 (nextBlk + 1) (nextBlk + 3)
      (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2 with ⟨hiff2, hnd2⟩
    refine ⟨?_, ?_⟩
    · intro v
      simp only [lowerStmt, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
        SpvBlock.definedIds, List.map_nil, List.map_cons, List.append_nil, List.nil_append,
        SrcStmt.allDefs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rw [hiff1 v, hiff2 v]
      constructor
      · rintro ((h1 | h2) | h3)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl h3
      · rintro (h3 | h1 | h2)
        · exact Or.inr h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
    · intro hnd
      simp only [lowerStmt, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
        SpvBlock.definedIds, List.map_nil, List.map_cons, List.append_nil, List.nil_append]
      simp only [SrcStmt.allDefs] at hnd
      rcases hnd with ⟨hphiNot, hbrNd⟩
      rcases noDup_append_elim hbrNd with ⟨h1, h2, hdisj⟩
      apply noDup_append
      · apply noDup_append (hnd1 h1) (hnd2 h2)
        intro x hx1 hx2
        exact hdisj x ((hiff1 x).mp hx1) ((hiff2 x).mp hx2)
      · exact ⟨(by intro h; cases h), trivial⟩
      · intro x hx hphi
        have hxeq : x = phiDst := List.mem_singleton.mp hphi
        subst x
        rcases List.mem_append.mp hx with h1' | h2'
        · exact hphiNot (List.mem_append_left _ ((hiff1 phiDst).mp h1'))
        · exact hphiNot (List.mem_append_right _ ((hiff2 phiDst).mp h2'))
  | whileLoop _ body loopDst _ _ ih =>
    rcases ih (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) with ⟨hiff1, hnd1⟩
    refine ⟨?_, ?_⟩
    · intro v
      simp only [lowerStmt, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
        SpvBlock.definedIds, List.map_nil, List.map_cons, List.append_nil, List.nil_append,
        SrcStmt.allDefs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rw [hiff1 v]
    · intro hnd
      simp only [lowerStmt, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
        SpvBlock.definedIds, List.map_nil, List.map_cons, List.append_nil, List.nil_append]
      simp only [SrcStmt.allDefs] at hnd
      rcases hnd with ⟨hloopNot, hbodyNd⟩
      refine ⟨?_, hnd1 hbodyNd⟩
      intro hmem
      exact hloopNot ((hiff1 loopDst).mp hmem)

/-! ## 9. Embedded Fragment Dominance & SSA Dominance Preservation -/

/-- A lowered statement fragment `lowerStmt s entryBlk exitBlk nextBlk` is cleanly
    embedded inside an ambient `SpvCfg`. -/
structure EmbeddedFrag (cfg : SpvCfg) (s : SrcStmt)
    (entryBlk exitBlk nextBlk : BlockId) : Prop where
  uniq : UniqueBlockIds cfg
  sub : ∀ blk, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 → blk ∈ cfg.blocks
  entryLt : entryBlk < nextBlk
  exitLt : exitBlk < nextBlk
  entryNeExit : entryBlk ≠ exitBlk
  cfgEntryOutside : ¬ InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 cfg.entry
  singleEntry : ∀ u v,
    ¬ InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 u →
    InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 v →
    cfg.hasEdge u v → v = entryBlk

/-- In an `EmbeddedFrag`, `entryBlk` dominates every block in the fragment. -/
theorem embeddedFrag_entry_dom {cfg : SpvCfg} {s : SrcStmt}
    {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg s entryBlk exitBlk nextBlk) :
    ∀ b, InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 b →
      Dominates cfg entryBlk b :=
  single_entry_region_dom
    (fun h => absurd h hemb.cfgEntryOutside)
    hemb.singleEntry

/-- Any block `d` outside an `EmbeddedFrag` that dominates `entryBlk`
    strictly dominates every block inside the fragment. -/
theorem embeddedFrag_outer_strictDom {cfg : SpvCfg} {s : SrcStmt}
    {entryBlk exitBlk nextBlk d : BlockId}
    (hemb : EmbeddedFrag cfg s entryBlk exitBlk nextBlk)
    (hd_out : ¬ InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 d)
    (hdom : Dominates cfg d entryBlk) :
    ∀ b, InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 b →
      StrictDom cfg d b := by
  intro b hb
  refine ⟨dom_trans hdom (embeddedFrag_entry_dom hemb b hb), ?_⟩
  intro hdb
  subst hdb
  exact hd_out hb

/-- Sub-embedding helpers for `seq`, `ite`, and `whileLoop` (reused across merge-dom and SSA-dom). -/
theorem embeddedFrag_seq_left {cfg : SpvCfg} {s1 s2 : SrcStmt}
    {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg (.seq s1 s2) entryBlk exitBlk nextBlk) :
    EmbeddedFrag cfg s1 entryBlk nextBlk (nextBlk + 1) := by
  let n1 := (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
  have hge1 := lowerStmt_next_ge s1 entryBlk nextBlk (nextBlk + 1)
  have hge2 := lowerStmt_next_ge s2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
  exact {
    uniq := hemb.uniq
    sub := fun b hb => hemb.sub b (by simp [lowerStmt, hb])
    entryLt := by have := hemb.entryLt; omega
    exitLt := by omega
    entryNeExit := by have := hemb.entryLt; omega
    cfgEntryOutside := fun h => hemb.cfgEntryOutside (by
      simp only [lowerStmt, InFrag] at h ⊢
      rcases h with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩)
    singleEntry := fun u v hu hv hedge => by
      by_cases hu_all : InFrag entryBlk nextBlk (lowerStmt (.seq s1 s2) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete (.seq s1 s2) entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt, List.mem_append] at hublk_mem
        rcases hublk_mem with h1 | h2
        · exact absurd (by rw [← hublk_id]; exact lowerStmt_ids_in_frag s1 _ _ _ ublk h1) hu
        · have hsucc := (lowerStmt_term_and_edges s2 nextBlk exitBlk n1 ublk h2).2 v hv_succ
          rcases hv with rfl | ⟨vl, vr⟩
          · rfl
          · rcases hsucc with (h' | ⟨a, b⟩) | h'
            · omega
            · omega
            · have := hemb.exitLt; omega
      · have hv_all : InFrag entryBlk nextBlk (lowerStmt (.seq s1 s2) entryBlk exitBlk nextBlk).2 v := by
          simp only [lowerStmt, InFrag] at hv ⊢
          rcases hv with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        exact hemb.singleEntry u v hu_all hv_all hedge
  }

theorem embeddedFrag_seq_right {cfg : SpvCfg} {s1 s2 : SrcStmt}
    {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg (.seq s1 s2) entryBlk exitBlk nextBlk) :
    EmbeddedFrag cfg s2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2 := by
  let n1 := (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
  have hge1 := lowerStmt_next_ge s1 entryBlk nextBlk (nextBlk + 1)
  have hge2 := lowerStmt_next_ge s2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
  exact {
    uniq := hemb.uniq
    sub := fun b hb => hemb.sub b (by simp [lowerStmt, hb])
    entryLt := by omega
    exitLt := by have := hemb.exitLt; omega
    entryNeExit := by have := hemb.exitLt; omega
    cfgEntryOutside := fun h => hemb.cfgEntryOutside (by
      simp only [lowerStmt, InFrag] at h ⊢
      rcases h with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩)
    singleEntry := fun u v hu hv hedge => by
      by_cases hu_all : InFrag entryBlk nextBlk (lowerStmt (.seq s1 s2) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete (.seq s1 s2) entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt, List.mem_append] at hublk_mem
        rcases hublk_mem with h1 | h2
        · have hsucc := (lowerStmt_term_and_edges s1 entryBlk nextBlk (nextBlk + 1) ublk h1).2 v hv_succ
          rcases hv with rfl | ⟨vl, vr⟩
          · rfl
          · rcases hsucc with (h' | ⟨a, b⟩) | h'
            · have := hemb.entryLt; omega
            · omega
            · omega
        · exact absurd (by rw [← hublk_id]; exact lowerStmt_ids_in_frag s2 _ _ _ ublk h2) hu
      · have hv_all : InFrag entryBlk nextBlk (lowerStmt (.seq s1 s2) entryBlk exitBlk nextBlk).2 v := by
          simp only [lowerStmt, InFrag] at hv ⊢
          rcases hv with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hve := hemb.singleEntry u v hu_all hv_all hedge
        have := hemb.entryLt
        rcases hv with h' | ⟨a, b⟩ <;> omega
  }

theorem embeddedFrag_ite_then {cfg : SpvCfg} {cond phiDst thenVal elseVal : SsaId}
    {thenBr elseBr : SrcStmt} {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg (.ite cond thenBr elseBr phiDst thenVal elseVal)
      entryBlk exitBlk nextBlk) :
    EmbeddedFrag cfg thenBr nextBlk (nextBlk + 2) (nextBlk + 5) := by
  let n1 := (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
  have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
  have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3) (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
  exact {
    uniq := hemb.uniq
    sub := fun b hb => hemb.sub b (by simp [lowerStmt, hb])
    entryLt := by omega
    exitLt := by omega
    entryNeExit := by omega
    cfgEntryOutside := fun h => hemb.cfgEntryOutside (by
      simp only [lowerStmt, InFrag] at h ⊢
      rcases h with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩)
    singleEntry := fun u v hu hv hedge => by
      by_cases hu_all : InFrag entryBlk nextBlk
          (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt] at hublk_mem
        rcases List.mem_cons.mp hublk_mem with rfl | htail
        · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_cons, List.not_mem_nil, or_false] at hv_succ
          rcases hv_succ with rfl | rfl
          · rfl
          · rcases hv with h | ⟨_, _⟩ <;> omega
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
          rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
          · exact absurd (by rw [← hublk_id]; exact lowerStmt_ids_in_frag thenBr _ _ _ ublk h1) hu
          · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
            rcases hv with h | ⟨_, _⟩ <;> omega
          · have hsucc := (lowerStmt_term_and_edges elseBr (nextBlk + 1) (nextBlk + 3) n1 ublk h2).2 v hv_succ
            rcases hv with h | ⟨_, _⟩ <;> rcases hsucc with (h' | ⟨_, _⟩) | h' <;> omega
          · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
            rcases hv with h | ⟨_, _⟩ <;> omega
          · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
            have := hemb.exitLt
            rcases hv with h | ⟨_, _⟩ <;> omega
      · have hv_all : InFrag entryBlk nextBlk
            (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 v := by
          simp only [lowerStmt, InFrag] at hv ⊢
          rcases hv with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hve := hemb.singleEntry u v hu_all hv_all hedge
        have := hemb.entryLt
        rcases hv with h | ⟨_, _⟩ <;> omega
  }

theorem embeddedFrag_ite_else {cfg : SpvCfg} {cond phiDst thenVal elseVal : SsaId}
    {thenBr elseBr : SrcStmt} {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg (.ite cond thenBr elseBr phiDst thenVal elseVal)
      entryBlk exitBlk nextBlk) :
    EmbeddedFrag cfg elseBr (nextBlk + 1) (nextBlk + 3)
      (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2 := by
  let n1 := (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
  have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
  have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3) (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
  exact {
    uniq := hemb.uniq
    sub := fun b hb => hemb.sub b (by simp [lowerStmt, hb])
    entryLt := by omega
    exitLt := by omega
    entryNeExit := by omega
    cfgEntryOutside := fun h => hemb.cfgEntryOutside (by
      simp only [lowerStmt, InFrag] at h ⊢
      rcases h with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩)
    singleEntry := fun u v hu hv hedge => by
      by_cases hu_all : InFrag entryBlk nextBlk
          (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt] at hublk_mem
        rcases List.mem_cons.mp hublk_mem with rfl | htail
        · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_cons, List.not_mem_nil, or_false] at hv_succ
          rcases hv_succ with rfl | rfl
          · rcases hv with h | ⟨_, _⟩ <;> omega
          · rfl
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
          rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
          · have hsucc := (lowerStmt_term_and_edges thenBr nextBlk (nextBlk + 2) (nextBlk + 5) ublk h1).2 v hv_succ
            rcases hv with h | ⟨_, _⟩ <;> rcases hsucc with (h' | ⟨_, _⟩) | h' <;> omega
          · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
            rcases hv with h | ⟨_, _⟩ <;> omega
          · exact absurd (by rw [← hublk_id]; exact lowerStmt_ids_in_frag elseBr _ _ _ ublk h2) hu
          · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
            rcases hv with h | ⟨_, _⟩ <;> omega
          · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
            have := hemb.exitLt
            rcases hv with h | ⟨_, _⟩ <;> omega
      · have hv_all : InFrag entryBlk nextBlk
            (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 v := by
          simp only [lowerStmt, InFrag] at hv ⊢
          rcases hv with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hve := hemb.singleEntry u v hu_all hv_all hedge
        have := hemb.entryLt
        rcases hv with h | ⟨_, _⟩ <;> omega
  }

theorem embeddedFrag_while_hdr_dom {cfg : SpvCfg} {hdrCond loopDst initVal stepVal : SsaId}
    {body : SrcStmt} {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg (.whileLoop hdrCond body loopDst initVal stepVal)
      entryBlk exitBlk nextBlk) :
    ∀ b, (nextBlk ≤ b ∧ b < (lowerStmt body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)).2) →
      Dominates cfg nextBlk b := by
  have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
  apply single_entry_region_dom
  · intro h
    exact absurd (Or.inr h) hemb.cfgEntryOutside
  · intro u v hu hv hedge
    by_cases hu_all : InFrag entryBlk nextBlk
        (lowerStmt (.whileLoop hdrCond body loopDst initVal stepVal) entryBlk exitBlk nextBlk).2 u
    · have hu_eq : u = entryBlk := by
        simp only [lowerStmt, InFrag] at hu_all
        rcases hu_all with h | h
        · exact h
        · exact absurd h hu
      subst u
      let preB : SpvBlock := {
        id := entryBlk, phis := [], insts := [],
        merge := .none, term := some (.branch nextBlk)
      }
      have hpre_get : cfg.getBlock entryBlk = some preB :=
        getBlock_of_mem hemb.uniq (hemb.sub preB (by simp [lowerStmt, preB]))
      rcases hedge with ⟨ublk', hget', hv_succ⟩
      rw [hpre_get] at hget'; cases hget'
      simp only [preB, SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
      exact hv_succ
    · have hv_all : InFrag entryBlk nextBlk
          (lowerStmt (.whileLoop hdrCond body loopDst initVal stepVal) entryBlk exitBlk nextBlk).2 v :=
        Or.inr hv
      have hve := hemb.singleEntry u v hu_all hv_all hedge
      have := hemb.entryLt; omega

theorem embeddedFrag_while_body {cfg : SpvCfg} {hdrCond loopDst initVal stepVal : SsaId}
    {body : SrcStmt} {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg (.whileLoop hdrCond body loopDst initVal stepVal)
      entryBlk exitBlk nextBlk) :
    EmbeddedFrag cfg body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) := by
  have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
  exact {
    uniq := hemb.uniq
    sub := fun b hb => hemb.sub b (by simp [lowerStmt, hb])
    entryLt := by omega
    exitLt := by omega
    entryNeExit := by omega
    cfgEntryOutside := fun h => hemb.cfgEntryOutside (by
      simp only [lowerStmt, InFrag] at h ⊢
      rcases h with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩)
    singleEntry := fun u v hu hv hedge => by
      by_cases hu_all : InFrag entryBlk nextBlk
          (lowerStmt (.whileLoop hdrCond body loopDst initVal stepVal) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt] at hublk_mem
        rcases List.mem_cons.mp hublk_mem with rfl | h1
        · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
          rcases hv with h | ⟨_, _⟩ <;> omega
        · rcases List.mem_cons.mp h1 with rfl | h2
          · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_cons, List.not_mem_nil, or_false] at hv_succ
            rcases hv_succ with rfl | rfl
            · rfl
            · rcases hv with h | ⟨_, _⟩ <;> omega
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with hb | rfl | rfl
            · exact absurd (by rw [← hublk_id]; exact lowerStmt_ids_in_frag body _ _ _ ublk hb) hu
            · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
              rcases hv with h | ⟨_, _⟩ <;> omega
            · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
              have := hemb.exitLt
              rcases hv with h | ⟨_, _⟩ <;> omega
      · have hv_all : InFrag entryBlk nextBlk
            (lowerStmt (.whileLoop hdrCond body loopDst initVal stepVal) entryBlk exitBlk nextBlk).2 v := by
          simp only [lowerStmt, InFrag] at hv ⊢
          rcases hv with h | ⟨a, b⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hve := hemb.singleEntry u v hu_all hv_all hedge
        have := hemb.entryLt
        rcases hv with h | ⟨_, _⟩ <;> omega
  }

/-- Every block in an `EmbeddedFrag` satisfies `StructuredMergeDom` inside `cfg`. -/
theorem embeddedFrag_structured_merge_dom {cfg : SpvCfg} {s : SrcStmt}
    {entryBlk exitBlk nextBlk : BlockId}
    (hemb : EmbeddedFrag cfg s entryBlk exitBlk nextBlk) :
    (∀ blk m, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 →
      blk.merge = .selectionMerge m → StrictDom cfg blk.id m) ∧
    (∀ blk m c, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 →
      blk.merge = .loopMerge m c →
      StrictDom cfg blk.id m ∧ Dominates cfg blk.id c) := by
  induction s generalizing entryBlk exitBlk nextBlk with
  | nop =>
    refine ⟨?_, ?_⟩
    · intro blk m h hm; simp [lowerStmt] at h; subst h; cases hm
    · intro blk m c h hm; simp [lowerStmt] at h; subst h; cases hm
  | letBind _ _ =>
    refine ⟨?_, ?_⟩
    · intro blk m h hm; simp [lowerStmt] at h; subst h; cases hm
    · intro blk m c h hm; simp [lowerStmt] at h; subst h; cases hm
  | seq s1 s2 ih1 ih2 =>
    rcases ih1 (embeddedFrag_seq_left hemb) with ⟨hs1, hl1⟩
    rcases ih2 (embeddedFrag_seq_right hemb) with ⟨hs2, hl2⟩
    refine ⟨?_, ?_⟩
    · intro blk m h hm
      simp only [lowerStmt, List.mem_append] at h
      rcases h with h1 | h2
      · exact hs1 blk m h1 hm
      · exact hs2 blk m h2 hm
    · intro blk m c h hm
      simp only [lowerStmt, List.mem_append] at h
      rcases h with h1 | h2
      · exact hl1 blk m c h1 hm
      · exact hl2 blk m c h2 hm
  | ite cond thenBr elseBr phiDst thenVal elseVal ih1 ih2 =>
    have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
    have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3)
      (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    rcases ih1 (embeddedFrag_ite_then hemb) with ⟨hs1, hl1⟩
    rcases ih2 (embeddedFrag_ite_else hemb) with ⟨hs2, hl2⟩
    refine ⟨?_, ?_⟩
    · intro blk m h hm
      simp only [lowerStmt] at h
      rcases List.mem_cons.mp h with rfl | htail
      · cases hm
        refine ⟨embeddedFrag_entry_dom hemb (nextBlk + 4) (Or.inr ⟨by omega, by simp [lowerStmt]; omega⟩), ?_⟩
        have := hemb.entryLt; dsimp only; omega
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
        rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
        · exact hs1 blk m h1 hm
        · cases hm
        · exact hs2 blk m h2 hm
        · cases hm
        · cases hm
    · intro blk m c h hm
      simp only [lowerStmt] at h
      rcases List.mem_cons.mp h with rfl | htail
      · cases hm
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
        rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
        · exact hl1 blk m c h1 hm
        · cases hm
        · exact hl2 blk m c h2 hm
        · cases hm
        · cases hm
  | whileLoop hdrCond body loopDst initVal stepVal ih =>
    have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    have hloop_dom := embeddedFrag_while_hdr_dom hemb
    rcases ih (embeddedFrag_while_body hemb) with ⟨hs1, hl1⟩
    refine ⟨?_, ?_⟩
    · intro blk m h hm
      simp only [lowerStmt] at h
      rcases List.mem_cons.mp h with rfl | h1
      · cases hm
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases hm
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hb | rfl | rfl
          · exact hs1 blk m hb hm
          · cases hm
          · cases hm
    · intro blk m c h hm
      simp only [lowerStmt] at h
      rcases List.mem_cons.mp h with rfl | h1
      · cases hm
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases hm
          exact ⟨⟨hloop_dom (nextBlk + 3) ⟨by omega, by omega⟩, by dsimp only; omega⟩,
                 hloop_dom (nextBlk + 2) ⟨by omega, by omega⟩⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hb | rfl | rfl
          · exact hl1 blk m c hb hm
          · cases hm
          · cases hm

/-- An SSA value `v` is defined in block `d` inside the fragment which dominates
    every path exiting the fragment to `exitBlk`. -/
def DefinedAtFragExit (cfg : SpvCfg) (s : SrcStmt)
    (entryBlk exitBlk nextBlk : BlockId) (v : SsaId) : Prop :=
  ∃ d, InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 d ∧
    DefinedInBlock cfg d v ∧
    ∀ u p, InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 u →
      Path cfg cfg.entry u p → cfg.hasEdge u exitBlk → d ∈ p

/-- **Compositional SSA Dominance Preservation Theorem for `lowerStmt`**:
    If `s` is well-formed under `env`, `s` is cleanly embedded in `cfg`, and every
    `v ∈ env` is defined in a block outside the fragment that dominates `entryBlk`,
    then:
    1. Every instruction, terminator, and `OpPhi` in `lowerStmt s` satisfies SPIR-V
       SSA dominance inside `cfg`.
    2. Every `v ∈ s.exportedDefs` satisfies `DefinedAtFragExit` at the fragment exit. -/
theorem embeddedFrag_ssa_dom {cfg : SpvCfg} {env : List SsaId} {s : SrcStmt}
    {entryBlk exitBlk nextBlk : BlockId}
    (hwf : SrcStmtWf env s)
    (hemb : EmbeddedFrag cfg s entryBlk exitBlk nextBlk)
    (henv : ∀ v, v ∈ env → ∃ d,
      ¬ InFrag entryBlk nextBlk (lowerStmt s entryBlk exitBlk nextBlk).2 d ∧
      DefinedInBlock cfg d v ∧ Dominates cfg d entryBlk) :
    (∀ blk, blk ∈ (lowerStmt s entryBlk exitBlk nextBlk).1 →
      (∀ i inst, blk.insts[i]? = some inst → ∀ v, v ∈ inst.uses →
        DefinedBeforeInst blk i v ∨ ∃ d, DefinedInBlock cfg d v ∧ StrictDom cfg d blk.id) ∧
      (∀ t, blk.term = some t → ∀ v, v ∈ t.uses →
        v ∈ blk.definedIds ∨ ∃ d, DefinedInBlock cfg d v ∧ StrictDom cfg d blk.id) ∧
      (∀ phi, phi ∈ blk.phis → ∀ v pred, (v, pred) ∈ phi.incomings →
        cfg.hasEdge pred blk.id ∧ ∃ d, DefinedInBlock cfg d v ∧ Dominates cfg d pred)) ∧
    (∀ v, v ∈ s.exportedDefs → DefinedAtFragExit cfg s entryBlk exitBlk nextBlk v) := by
  induction hwf generalizing entryBlk exitBlk nextBlk with
  | nop env =>
    refine ⟨?_, fun _ h => by cases h⟩
    intro blk hblk
    simp only [lowerStmt, List.mem_singleton] at hblk; subst hblk
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ hi; simp at hi
    · intro t ht v hv; cases ht; simp [SpvTerm.uses] at hv
    · intro _ hphi; cases hphi
  | @letBind env dst rhs huses _ =>
    refine ⟨?_, ?_⟩
    · intro blk hblk
      simp only [lowerStmt, List.mem_singleton] at hblk; subst hblk
      refine ⟨?_, ?_, ?_⟩
      · intro i inst hget v hv
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rcases henv v (huses v hv) with ⟨d, hd_out, hdef, hdom⟩
          exact Or.inr ⟨d, hdef, embeddedFrag_outer_strictDom hemb hd_out hdom _ (Or.inl rfl)⟩
        | succ k => simp at hget
      · intro t ht v hv; cases ht; simp [SpvTerm.uses] at hv
      · intro _ hphi; cases hphi
    · intro v hv
      have hvd : v = dst := List.mem_singleton.mp hv
      subst hvd
      refine ⟨entryBlk, Or.inl rfl, ?_, ?_⟩
      · refine ⟨_, getBlock_of_mem hemb.uniq (hemb.sub _ (List.mem_singleton_self _)), ?_⟩
        simp [SpvBlock.definedIds]
      · intro u p hu hp _
        exact embeddedFrag_entry_dom hemb u hu p hp
  | @seq env s1 s2 h1 h2 _ ih1 ih2 =>
    let n1 := (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    have hge1 := lowerStmt_next_ge s1 entryBlk nextBlk (nextBlk + 1)
    have hge2 := lowerStmt_next_ge s2 nextBlk exitBlk (lowerStmt s1 entryBlk nextBlk (nextBlk + 1)).2
    have hemb1 := embeddedFrag_seq_left hemb
    have hemb2 := embeddedFrag_seq_right hemb
    have henv1 : ∀ v, v ∈ env → ∃ d,
        ¬ InFrag entryBlk (nextBlk + 1) n1 d ∧ DefinedInBlock cfg d v ∧ Dominates cfg d entryBlk := by
      intro v hv
      rcases henv v hv with ⟨d, hd_out, hdef, hdom⟩
      refine ⟨d, fun hd1 => hd_out ?_, hdef, hdom⟩
      simp only [lowerStmt, InFrag] at hd1 ⊢
      rcases hd1 with h | ⟨a, b⟩; exact Or.inl h; exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
    rcases ih1 hemb1 henv1 with ⟨hssa1, hexit1⟩
    -- Helper: any path to a block `b ∈ R_s2` must first enter `R_s2` from `R_s1` via `nextBlk`
    have hfirst_s2 : ∀ b p, InFrag nextBlk n1 (lowerStmt s2 nextBlk exitBlk n1).2 b →
        Path cfg cfg.entry b p →
        ∃ u q, InFrag entryBlk (nextBlk + 1) n1 u ∧ cfg.hasEdge u nextBlk ∧
          Path cfg cfg.entry u q ∧ (∀ y, y ∈ q → y ∈ p) := by
      intro b p hb hp
      rcases first_entry_into_region hemb2.cfgEntryOutside hp hb with
        ⟨u, v, q, hnu, hv, hedge, hq, hsub⟩
      have hveq : v = nextBlk := hemb2.singleEntry u v hnu hv hedge
      subst v
      have hu_s1 : InFrag entryBlk (nextBlk + 1) n1 u := by
        by_cases hu_all : InFrag entryBlk nextBlk (lowerStmt (.seq s1 s2) entryBlk exitBlk nextBlk).2 u
        · simp only [lowerStmt, InFrag] at hu_all hnu ⊢
          rcases hu_all with rfl | ⟨ul, ur⟩
          · exact Or.inl rfl
          · by_cases hlt : u < n1
            · by_cases hu_eq : u = nextBlk
              · exact absurd (Or.inl hu_eq) hnu
              · exact Or.inr ⟨by omega, hlt⟩
            · exact absurd (Or.inr ⟨by omega, ur⟩) hnu
        · have hv_all : InFrag entryBlk nextBlk (lowerStmt (.seq s1 s2) entryBlk exitBlk nextBlk).2 nextBlk :=
            Or.inr ⟨Nat.le_refl _, by simp only [lowerStmt]; omega⟩
          have hcontra := hemb.singleEntry u nextBlk hu_all hv_all hedge
          have := hemb.entryLt; omega
      exact ⟨u, q, hu_s1, hedge, hq, hsub⟩
    have henv2 : ∀ v, v ∈ s1.exportedDefs ++ env → ∃ d,
        ¬ InFrag nextBlk n1 (lowerStmt s2 nextBlk exitBlk n1).2 d ∧
        DefinedInBlock cfg d v ∧ Dominates cfg d nextBlk := by
      intro v hv
      rcases List.mem_append.mp hv with hv1 | hve
      · rcases hexit1 v hv1 with ⟨d, hd1, hdef, hd_exit⟩
        refine ⟨d, ?_, hdef, ?_⟩
        · intro hd2
          have := hemb.entryLt
          rcases hd1 with rfl | ⟨_, _⟩ <;> rcases hd2 with h' | ⟨_, _⟩ <;> omega
        · intro p hp
          rcases hfirst_s2 nextBlk p (Or.inl rfl) hp with ⟨u, q, hu1, hedge, hq, hsub⟩
          exact hsub d (hd_exit u q hu1 hq hedge)
      · rcases henv v hve with ⟨d, hd_out, hdef, hdom⟩
        refine ⟨d, ?_, hdef, ?_⟩
        · intro hd2
          apply hd_out
          simp only [lowerStmt, InFrag] at hd2 ⊢
          rcases hd2 with h | ⟨_, _⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · exact dom_trans hdom (embeddedFrag_entry_dom hemb nextBlk (Or.inr ⟨Nat.le_refl _, by simp only [lowerStmt]; omega⟩))
    rcases ih2 hemb2 henv2 with ⟨hssa2, hexit2⟩
    refine ⟨?_, ?_⟩
    · intro blk hblk
      simp only [lowerStmt, List.mem_append] at hblk
      rcases hblk with h1' | h2'
      · exact hssa1 blk h1'
      · exact hssa2 blk h2'
    · intro v hv
      simp only [SrcStmt.exportedDefs, List.mem_append] at hv
      rcases hv with hv2 | hv1
      · rcases hexit2 v hv2 with ⟨d, hd2, hdef, hd_exit2⟩
        refine ⟨d, ?_, hdef, ?_⟩
        · simp only [lowerStmt, InFrag] at hd2 ⊢
          rcases hd2 with h | ⟨_, _⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · intro u p hu hp hedge
          have hu2 : InFrag nextBlk n1 (lowerStmt s2 nextBlk exitBlk n1).2 u := by
            rcases lowerStmt_frag_complete (.seq s1 s2) entryBlk exitBlk nextBlk u hu with
              ⟨ublk, hublk_mem, hublk_id⟩
            have hublk_get : cfg.getBlock u = some ublk := by
              rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
            rcases hedge with ⟨ublk', hget', hv_succ⟩
            rw [hublk_get] at hget'; cases hget'
            simp only [lowerStmt, List.mem_append] at hublk_mem
            rcases hublk_mem with h1' | h2'
            · have hsucc := (lowerStmt_term_and_edges s1 entryBlk nextBlk (nextBlk + 1) ublk h1').2 exitBlk hv_succ
              have := hemb.exitLt; have := hemb.entryNeExit
              rcases hsucc with (h' | ⟨_, _⟩) | h' <;> omega
            · rw [← hublk_id]; exact lowerStmt_ids_in_frag s2 nextBlk exitBlk n1 ublk h2'
          exact hd_exit2 u p hu2 hp hedge
      · rcases hexit1 v hv1 with ⟨d, hd1, hdef, hd_exit1⟩
        refine ⟨d, ?_, hdef, ?_⟩
        · simp only [lowerStmt, InFrag] at hd1 ⊢
          rcases hd1 with h | ⟨_, _⟩; exact Or.inl h; exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        · intro u p hu hp hedge
          have hu2 : InFrag nextBlk n1 (lowerStmt s2 nextBlk exitBlk n1).2 u := by
            rcases lowerStmt_frag_complete (.seq s1 s2) entryBlk exitBlk nextBlk u hu with
              ⟨ublk, hublk_mem, hublk_id⟩
            have hublk_get : cfg.getBlock u = some ublk := by
              rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
            rcases hedge with ⟨ublk', hget', hv_succ⟩
            rw [hublk_get] at hget'; cases hget'
            simp only [lowerStmt, List.mem_append] at hublk_mem
            rcases hublk_mem with h1' | h2'
            · have hsucc := (lowerStmt_term_and_edges s1 entryBlk nextBlk (nextBlk + 1) ublk h1').2 exitBlk hv_succ
              have := hemb.exitLt; have := hemb.entryNeExit
              rcases hsucc with (h' | ⟨_, _⟩) | h' <;> omega
            · rw [← hublk_id]; exact lowerStmt_ids_in_frag s2 nextBlk exitBlk n1 ublk h2'
          rcases hfirst_s2 u p hu2 hp with ⟨w, q, hw1, hedge_w, hq, hsub⟩
          exact hsub d (hd_exit1 w q hw1 hq hedge_w)
  | @ite env cond phiDst thenVal elseVal thenBr elseBr
      hcond hthen helse hthenVal helseVal _ _ _ _ ih1 ih2 =>
    let n1 := (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    have hge1 := lowerStmt_next_ge thenBr nextBlk (nextBlk + 2) (nextBlk + 5)
    have hge2 := lowerStmt_next_ge elseBr (nextBlk + 1) (nextBlk + 3) (lowerStmt thenBr nextBlk (nextBlk + 2) (nextBlk + 5)).2
    have hemb_then := embeddedFrag_ite_then hemb
    have hemb_else := embeddedFrag_ite_else hemb
    have henv_then : ∀ v, v ∈ env → ∃ d,
        ¬ InFrag nextBlk (nextBlk + 5) n1 d ∧ DefinedInBlock cfg d v ∧ Dominates cfg d nextBlk := by
      intro v hv
      rcases henv v hv with ⟨d, hd_out, hdef, hdom⟩
      refine ⟨d, fun hd => hd_out ?_, hdef,
        dom_trans hdom (embeddedFrag_entry_dom hemb nextBlk (Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩))⟩
      simp only [lowerStmt, InFrag] at hd ⊢
      rcases hd with h | ⟨_, _⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
    have henv_else : ∀ v, v ∈ env → ∃ d,
        ¬ InFrag (nextBlk + 1) n1 (lowerStmt elseBr (nextBlk + 1) (nextBlk + 3) n1).2 d ∧
        DefinedInBlock cfg d v ∧ Dominates cfg d (nextBlk + 1) := by
      intro v hv
      rcases henv v hv with ⟨d, hd_out, hdef, hdom⟩
      refine ⟨d, fun hd => hd_out ?_, hdef,
        dom_trans hdom (embeddedFrag_entry_dom hemb (nextBlk + 1) (Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩))⟩
      simp only [lowerStmt, InFrag] at hd ⊢
      rcases hd with h | ⟨_, _⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
    rcases ih1 hemb_then henv_then with ⟨hssa_then, hexit_then⟩
    rcases ih2 hemb_else henv_else with ⟨hssa_else, hexit_else⟩
    -- Helper: only `thenBr` has edges to `nextBlk + 2` (thenExit)
    have hthenExit_pred : ∀ u, cfg.hasEdge u (nextBlk + 2) → InFrag nextBlk (nextBlk + 5) n1 u := by
      intro u hedge
      by_cases hu_all : InFrag entryBlk nextBlk
          (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt] at hublk_mem
        rcases List.mem_cons.mp hublk_mem with rfl | htail
        · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_cons, List.not_mem_nil, or_false] at hv_succ
          rcases hv_succ with h | h <;> omega
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
          rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
          · rw [← hublk_id]; exact lowerStmt_ids_in_frag thenBr _ _ _ ublk h1
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
          · have hsucc := (lowerStmt_term_and_edges elseBr (nextBlk + 1) (nextBlk + 3) n1 ublk h2).2 _ hv_succ
            rcases hsucc with (h' | ⟨_, _⟩) | h' <;> omega
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; have := hemb.exitLt; omega
      · have hv_all : InFrag entryBlk nextBlk
            (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 (nextBlk + 2) :=
          Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩
        have hve := hemb.singleEntry u (nextBlk + 2) hu_all hv_all hedge
        have := hemb.entryLt; omega
    -- Helper: only `elseBr` has edges to `nextBlk + 3` (elseExit)
    have helseExit_pred : ∀ u, cfg.hasEdge u (nextBlk + 3) →
        InFrag (nextBlk + 1) n1 (lowerStmt elseBr (nextBlk + 1) (nextBlk + 3) n1).2 u := by
      intro u hedge
      by_cases hu_all : InFrag entryBlk nextBlk
          (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt] at hublk_mem
        rcases List.mem_cons.mp hublk_mem with rfl | htail
        · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_cons, List.not_mem_nil, or_false] at hv_succ
          rcases hv_succ with h | h <;> omega
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
          rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
          · have hsucc := (lowerStmt_term_and_edges thenBr nextBlk (nextBlk + 2) (nextBlk + 5) ublk h1).2 _ hv_succ
            rcases hsucc with (h' | ⟨_, _⟩) | h' <;> omega
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
          · rw [← hublk_id]; exact lowerStmt_ids_in_frag elseBr _ _ _ ublk h2
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; have := hemb.exitLt; omega
      · have hv_all : InFrag entryBlk nextBlk
            (lowerStmt (.ite cond thenBr elseBr phiDst thenVal elseVal) entryBlk exitBlk nextBlk).2 (nextBlk + 3) :=
          Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩
        have hve := hemb.singleEntry u (nextBlk + 3) hu_all hv_all hedge
        have := hemb.entryLt; omega
    refine ⟨?_, ?_⟩
    · intro blk hblk
      simp only [lowerStmt] at hblk
      rcases List.mem_cons.mp hblk with rfl | htail
      · -- Header block `entryBlk`
        refine ⟨fun _ _ hi => by simp at hi, ?_, fun _ hp => by cases hp⟩
        intro t ht v hv
        cases ht
        simp only [SpvTerm.uses, List.mem_singleton] at hv; subst hv
        rcases henv v hcond with ⟨d, hd_out, hdef, hdom⟩
        exact Or.inr ⟨d, hdef, embeddedFrag_outer_strictDom hemb hd_out hdom _ (Or.inl rfl)⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
        rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
        · exact hssa_then blk h1
        · -- `thenLatch`
          exact ⟨fun _ _ hi => by simp at hi,
                 fun t ht v hv => by cases ht; simp [SpvTerm.uses] at hv,
                 fun _ hp => by cases hp⟩
        · exact hssa_else blk h2
        · -- `elseLatch`
          exact ⟨fun _ _ hi => by simp at hi,
                 fun t ht v hv => by cases ht; simp [SpvTerm.uses] at hv,
                 fun _ hp => by cases hp⟩
        · -- `mergeB` with `OpPhi`
          refine ⟨fun _ _ hi => by simp at hi,
                  fun t ht v hv => by cases ht; simp [SpvTerm.uses] at hv, ?_⟩
          intro phi hphi v pred hinc
          have hphieq : phi = { dst := phiDst, incomings := [(thenVal, nextBlk + 2), (elseVal, nextBlk + 3)] } :=
            List.mem_singleton.mp hphi
          subst hphieq
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hinc
          rcases hinc with ⟨hv_eq, hpred_eq⟩ | ⟨hv_eq, hpred_eq⟩
          · -- Incoming `(thenVal, thenExit)`
            rw [hv_eq, hpred_eq]
            let tlB : SpvBlock := { id := nextBlk + 2, phis := [], insts := [], merge := .none, term := some (.branch (nextBlk + 4)) }
            refine ⟨⟨tlB, getBlock_of_mem hemb.uniq (hemb.sub tlB (by simp [lowerStmt, tlB])), by simp [tlB, SpvBlock.succs, SpvTerm.succs]⟩, ?_⟩
            rcases List.mem_append.mp hthenVal with ht1 | hte
            · rcases hexit_then thenVal ht1 with ⟨d, _, hdef, hd_exit⟩
              refine ⟨d, hdef, fun p hp => ?_⟩
              generalize htgt : nextBlk + 2 = tgt at hp
              cases hp with
              | single =>
                exact absurd (by rw [← htgt]; exact Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩) hemb.cfgEntryOutside
              | @snoc u _ p' hp' hedge =>
                rw [← htgt] at hedge
                exact List.mem_append_left _ (hd_exit u p' (hthenExit_pred u hedge) hp' hedge)
            · rcases henv thenVal hte with ⟨d, _, hdef, hdom⟩
              exact ⟨d, hdef, dom_trans hdom (embeddedFrag_entry_dom hemb (nextBlk + 2) (Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩))⟩
          · -- Incoming `(elseVal, elseExit)`
            rw [hv_eq, hpred_eq]
            let elB : SpvBlock := { id := nextBlk + 3, phis := [], insts := [], merge := .none, term := some (.branch (nextBlk + 4)) }
            refine ⟨⟨elB, getBlock_of_mem hemb.uniq (hemb.sub elB (by simp [lowerStmt, elB])), by simp [elB, SpvBlock.succs, SpvTerm.succs]⟩, ?_⟩
            rcases List.mem_append.mp helseVal with he1 | hee
            · rcases hexit_else elseVal he1 with ⟨d, _, hdef, hd_exit⟩
              refine ⟨d, hdef, fun p hp => ?_⟩
              generalize htgt : nextBlk + 3 = tgt at hp
              cases hp with
              | single =>
                exact absurd (by rw [← htgt]; exact Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩) hemb.cfgEntryOutside
              | @snoc u _ p' hp' hedge =>
                rw [← htgt] at hedge
                exact List.mem_append_left _ (hd_exit u p' (helseExit_pred u hedge) hp' hedge)
            · rcases henv elseVal hee with ⟨d, _, hdef, hdom⟩
              exact ⟨d, hdef, dom_trans hdom (embeddedFrag_entry_dom hemb (nextBlk + 3) (Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩))⟩
    · -- Exported def `phiDst` at `mergeBlk = nextBlk + 4`
      intro v hv
      have hvp : v = phiDst := List.mem_singleton.mp hv
      subst v
      refine ⟨nextBlk + 4, Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩, ?_, ?_⟩
      · let mB : SpvBlock := { id := nextBlk + 4, phis := [{ dst := phiDst, incomings := [(thenVal, nextBlk + 2), (elseVal, nextBlk + 3)] }], insts := [], merge := .none, term := some (.branch exitBlk) }
        refine ⟨mB, getBlock_of_mem hemb.uniq (hemb.sub mB (by simp [lowerStmt, mB])), ?_⟩
        simp [mB, SpvBlock.definedIds]
      · intro u p hu hp hedge
        -- Only `mergeBlk = nextBlk + 4` inside the `ite` fragment has an edge to `exitBlk`!
        rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt] at hublk_mem
        have hueq : u = nextBlk + 4 := by
          have := hemb.exitLt
          rcases List.mem_cons.mp hublk_mem with rfl | htail
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; rcases hv_succ with h | h <;> omega
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
            rcases htail with (((h1 | rfl) | h2) | rfl | rfl)
            · have hs := (lowerStmt_term_and_edges thenBr nextBlk (nextBlk + 2) (nextBlk + 5) ublk h1).2 exitBlk hv_succ
              rcases hs with (h' | ⟨_, _⟩) | h' <;> omega
            · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; omega
            · have hs := (lowerStmt_term_and_edges elseBr (nextBlk + 1) (nextBlk + 3) n1 ublk h2).2 exitBlk hv_succ
              rcases hs with (h' | ⟨_, _⟩) | h' <;> omega
            · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; omega
            · exact hublk_id.symm
        subst hueq
        exact path_mem_end hp
  | @whileLoop env hdrCond loopDst initVal stepVal body
      hinit _ hcond hbody hstep ih =>
    have hge1 := lowerStmt_next_ge body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)
    have hloop_dom := embeddedFrag_while_hdr_dom hemb
    have hemb_body := embeddedFrag_while_body hemb
    have hhdr_def : DefinedInBlock cfg nextBlk loopDst := by
      let hB : SpvBlock := { id := nextBlk, phis := [{ dst := loopDst, incomings := [(initVal, entryBlk), (stepVal, nextBlk + 2)] }], insts := [], merge := .loopMerge (nextBlk + 3) (nextBlk + 2), term := some (.branchCond hdrCond (nextBlk + 1) (nextBlk + 3)) }
      refine ⟨hB, getBlock_of_mem hemb.uniq (hemb.sub hB (by simp [lowerStmt, hB])), ?_⟩
      simp [hB, SpvBlock.definedIds]
    have henv_body : ∀ v, v ∈ loopDst :: env → ∃ d,
        ¬ InFrag (nextBlk + 1) (nextBlk + 4)
          (lowerStmt body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)).2 d ∧
        DefinedInBlock cfg d v ∧ Dominates cfg d (nextBlk + 1) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hve
      · refine ⟨nextBlk, ?_, hhdr_def, hloop_dom (nextBlk + 1) ⟨by omega, by omega⟩⟩
        intro h; rcases h with h | ⟨_, _⟩ <;> omega
      · rcases henv v hve with ⟨d, hd_out, hdef, hdom⟩
        refine ⟨d, fun hd => hd_out ?_, hdef,
          dom_trans hdom (embeddedFrag_entry_dom hemb (nextBlk + 1) (Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩))⟩
        simp only [lowerStmt, InFrag] at hd ⊢
        rcases hd with h | ⟨_, _⟩ <;> exact Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
    rcases ih hemb_body henv_body with ⟨hssa_body, hexit_body⟩
    -- Helper: only `body` has edges to `nextBlk + 2` (contBlk)
    have hcont_pred : ∀ u, cfg.hasEdge u (nextBlk + 2) →
        InFrag (nextBlk + 1) (nextBlk + 4)
          (lowerStmt body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4)).2 u := by
      intro u hedge
      by_cases hu_all : InFrag entryBlk nextBlk
          (lowerStmt (.whileLoop hdrCond body loopDst initVal stepVal) entryBlk exitBlk nextBlk).2 u
      · rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu_all with
          ⟨ublk, hublk_mem, hublk_id⟩
        have hublk_get : cfg.getBlock u = some ublk := by
          rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
        rcases hedge with ⟨ublk', hget', hv_succ⟩
        rw [hublk_get] at hget'; cases hget'
        simp only [lowerStmt] at hublk_mem
        rcases List.mem_cons.mp hublk_mem with rfl | h1
        · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
        · rcases List.mem_cons.mp h1 with rfl | h2
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with hb | rfl | rfl
            · rw [← hublk_id]; exact lowerStmt_ids_in_frag body _ _ _ ublk hb
            · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
            · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; have := hemb.exitLt; omega
      · have hv_all : InFrag entryBlk nextBlk
            (lowerStmt (.whileLoop hdrCond body loopDst initVal stepVal) entryBlk exitBlk nextBlk).2 (nextBlk + 2) :=
          Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩
        have hve := hemb.singleEntry u (nextBlk + 2) hu_all hv_all hedge
        have := hemb.entryLt; omega
    refine ⟨?_, ?_⟩
    · intro blk hblk
      simp only [lowerStmt] at hblk
      rcases List.mem_cons.mp hblk with rfl | h1
      · -- Preheader `entryBlk`
        exact ⟨fun _ _ hi => by simp at hi,
               fun t ht v hv => by cases ht; simp [SpvTerm.uses] at hv,
               fun _ hp => by cases hp⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · -- Loop header `hdrBlk = nextBlk`
          refine ⟨fun _ _ hi => by simp at hi, ?_, ?_⟩
          · intro t ht v hv
            cases ht
            simp only [SpvTerm.uses, List.mem_singleton] at hv; subst hv
            rcases List.mem_cons.mp hcond with rfl | hce
            · exact Or.inl (by simp [SpvBlock.definedIds])
            · rcases henv v hce with ⟨d, hd_out, hdef, hdom⟩
              exact Or.inr ⟨d, hdef, embeddedFrag_outer_strictDom hemb hd_out hdom nextBlk (Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩)⟩
          · intro phi hphi v pred hinc
            have hphieq : phi = { dst := loopDst, incomings := [(initVal, entryBlk), (stepVal, nextBlk + 2)] } :=
              List.mem_singleton.mp hphi
            subst hphieq
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hinc
            rcases hinc with ⟨hv_eq, hpred_eq⟩ | ⟨hv_eq, hpred_eq⟩
            · -- Incoming `(initVal, entryBlk)`
              rw [hv_eq, hpred_eq]
              let preB : SpvBlock := { id := entryBlk, phis := [], insts := [], merge := .none, term := some (.branch nextBlk) }
              refine ⟨⟨preB, getBlock_of_mem hemb.uniq (hemb.sub preB (by simp [lowerStmt, preB])), by simp [preB, SpvBlock.succs, SpvTerm.succs]⟩, ?_⟩
              rcases henv initVal hinit with ⟨d, _, hdef, hdom⟩
              exact ⟨d, hdef, hdom⟩
            · -- Incoming `(stepVal, contBlk)`
              rw [hv_eq, hpred_eq]
              let cB : SpvBlock := { id := nextBlk + 2, phis := [], insts := [], merge := .none, term := some (.branch nextBlk) }
              refine ⟨⟨cB, getBlock_of_mem hemb.uniq (hemb.sub cB (by simp [lowerStmt, cB])), by simp [cB, SpvBlock.succs, SpvTerm.succs]⟩, ?_⟩
              rcases List.mem_append.mp hstep with hs_body | hs_outer
              · rcases hexit_body stepVal hs_body with ⟨d, _, hdef, hd_exit⟩
                refine ⟨d, hdef, fun p hp => ?_⟩
                generalize htgt : nextBlk + 2 = tgt at hp
                cases hp with
                | single =>
                  exact absurd (by rw [← htgt]; exact Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩) hemb.cfgEntryOutside
                | @snoc u _ p' hp' hedge =>
                  rw [← htgt] at hedge
                  exact List.mem_append_left _ (hd_exit u p' (hcont_pred u hedge) hp' hedge)
              · rcases List.mem_cons.mp hs_outer with rfl | hs_env
                · exact ⟨nextBlk, hhdr_def, hloop_dom (nextBlk + 2) ⟨by omega, by omega⟩⟩
                · rcases henv stepVal hs_env with ⟨d, _, hdef, hdom⟩
                  exact ⟨d, hdef, dom_trans hdom (embeddedFrag_entry_dom hemb (nextBlk + 2) (Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩))⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hb | rfl | rfl
          · exact hssa_body blk hb
          · exact ⟨fun _ _ hi => by simp at hi,
                   fun t ht v hv => by cases ht; simp [SpvTerm.uses] at hv,
                   fun _ hp => by cases hp⟩
          · exact ⟨fun _ _ hi => by simp at hi,
                   fun t ht v hv => by cases ht; simp [SpvTerm.uses] at hv,
                   fun _ hp => by cases hp⟩
    · -- Exported def `loopDst` defined at `hdrBlk = nextBlk`, dominating `mergeBlk = nextBlk + 3`
      intro v hv
      have hvl : v = loopDst := List.mem_singleton.mp hv
      subst hvl
      refine ⟨nextBlk, Or.inr ⟨by omega, by simp only [lowerStmt]; omega⟩, hhdr_def, ?_⟩
      intro u p hu hp hedge
      -- Only `mergeBlk = nextBlk + 3` inside the whileLoop fragment has an edge to `exitBlk`!
      rcases lowerStmt_frag_complete _ entryBlk exitBlk nextBlk u hu with
        ⟨ublk, hublk_mem, hublk_id⟩
      have hublk_get : cfg.getBlock u = some ublk := by
        rw [← hublk_id]; exact getBlock_of_mem hemb.uniq (hemb.sub ublk hublk_mem)
      rcases hedge with ⟨ublk', hget', hv_succ⟩
      rw [hublk_get] at hget'; cases hget'
      simp only [lowerStmt] at hublk_mem
      have hueq : u = nextBlk + 3 := by
        have := hemb.exitLt
        rcases List.mem_cons.mp hublk_mem with rfl | h1
        · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; omega
        · rcases List.mem_cons.mp h1 with rfl | h2
          · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; rcases hv_succ with h | h <;> omega
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with hb | rfl | rfl
            · have hs := (lowerStmt_term_and_edges body (nextBlk + 1) (nextBlk + 2) (nextBlk + 4) ublk hb).2 exitBlk hv_succ
              rcases hs with (h' | ⟨_, _⟩) | h' <;> omega
            · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ; omega
            · exact hublk_id.symm
      subst hueq
      exact hloop_dom (nextBlk + 3) ⟨by omega, by omega⟩ p hp

/-! ## 10. Top-Level `lowerFunc` Soundness & Preservation Theorems -/

theorem lowerFunc_unique_block_ids (f : SrcFunc) :
    UniqueBlockIds (lowerFunc f) := by
  unfold UniqueBlockIds lowerFunc
  simp only [List.map_cons, List.map_append, List.map_nil]
  have hbody := lowerStmt_unique_ids f.body 1 2 3 (by omega)
  have hmem : ∀ x, x ∈ (lowerStmt f.body 1 2 3).1.map (·.id) →
      x = 1 ∨ (3 ≤ x ∧ x < (lowerStmt f.body 1 2 3).2) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact lowerStmt_ids_in_frag f.body 1 2 3 b hb
  constructor
  · intro h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h1 | h2
    · rcases hmem 0 h1 with h' | ⟨_, _⟩ <;> omega
    · omega
  · apply noDup_append hbody (noDup_singleton _)
    intro x hx1 hx2
    have hx2' : x = 2 := List.mem_singleton.mp hx2
    rcases hmem x hx1 with h' | ⟨_, _⟩ <;> omega

theorem lowerFunc_body_embedded (f : SrcFunc) :
    EmbeddedFrag (lowerFunc f) f.body 1 2 3 := by
  have huniq := lowerFunc_unique_block_ids f
  exact {
    uniq := huniq
    sub := fun b hb => by
      simp only [lowerFunc, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hb)
    entryLt := by omega
    exitLt := by omega
    entryNeExit := by omega
    cfgEntryOutside := fun h => by
      simp only [lowerFunc, InFrag] at h
      rcases h with h | ⟨_, _⟩ <;> omega
    singleEntry := fun u v hu hv hedge => by
      rcases hedge with ⟨ublk, hget, hv_succ⟩
      rcases mem_of_getBlock hget with ⟨hmem, hid⟩
      simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | hb | rfl
      · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv_succ
        exact hv_succ
      · exact absurd (by rw [← hid]; exact lowerStmt_ids_in_frag f.body 1 2 3 ublk hb) hu
      · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
  }

theorem lowerFunc_all_blocks_terminated (f : SrcFunc) :
    AllBlocksTerminated (lowerFunc f) := by
  intro blk hblk
  simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | hb | rfl
  · exact ⟨.branch 1, rfl⟩
  · rcases (lowerStmt_term_and_edges f.body 1 2 3 blk hb).1 with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · exact ⟨.retVal f.retVal, rfl⟩

theorem lowerFunc_closed_cfg (f : SrcFunc) :
    ClosedCfg (lowerFunc f) := by
  have huniq := lowerFunc_unique_block_ids f
  intro blk hblk v hv
  simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | hb | rfl
  · simp only [SpvBlock.succs, SpvTerm.succs, List.mem_singleton] at hv; subst hv
    rcases lowerStmt_frag_complete f.body 1 2 3 1 (Or.inl rfl) with ⟨b1, hb1, hid1⟩
    refine ⟨b1, ?_⟩
    rw [← hid1]
    exact getBlock_of_mem huniq (by simp [lowerFunc, hb1])
  · rcases (lowerStmt_term_and_edges f.body 1 2 3 blk hb).2 v hv with hfrag | rfl
    · rcases lowerStmt_frag_complete f.body 1 2 3 v hfrag with ⟨bv, hbv, hidv⟩
      refine ⟨bv, ?_⟩
      rw [← hidv]
      exact getBlock_of_mem huniq (by simp [lowerFunc, hbv])
    · let retB : SpvBlock := { id := 2, phis := [], insts := [], merge := .none, term := some (.retVal f.retVal) }
      have hretB_mem : retB ∈ (lowerFunc f).blocks := by simp [lowerFunc, retB]
      exact ⟨retB, getBlock_of_mem huniq hretB_mem⟩
  · simp [SpvBlock.succs, SpvTerm.succs] at hv

theorem lowerFunc_structured_merge_terminators (f : SrcFunc) :
    StructuredMergeTerminators (lowerFunc f) := by
  have huniq := lowerFunc_unique_block_ids f
  have hmt := lowerStmt_merge_targets f.body 1 2 3 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro blk hblk
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · exact ⟨.branch 1, rfl, trivial⟩
    · exact (lowerStmt_term_and_edges f.body 1 2 3 blk hb).1
    · exact ⟨.retVal f.retVal, rfl, trivial⟩
  · intro blk m hblk hm
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · cases hm
    · rcases hmt.1 blk m hb hm with ⟨hne, hfrag⟩
      rcases lowerStmt_frag_complete f.body 1 2 3 m hfrag with ⟨mb, hmb, hmid⟩
      rcases (lowerStmt_term_and_edges f.body 1 2 3 mb hmb).1 with ⟨mt, hmt', _⟩
      refine ⟨hne, mb, mt, ?_, hmt'⟩
      rw [← hmid]
      exact getBlock_of_mem huniq (by simp [lowerFunc, hmb])
    · cases hm
  · intro blk m c hblk hm
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · cases hm
    · rcases hmt.2 blk m c hb hm with ⟨hne1, hne2, hfm, hfc⟩
      rcases lowerStmt_frag_complete f.body 1 2 3 m hfm with ⟨mb, hmb, hmid⟩
      rcases (lowerStmt_term_and_edges f.body 1 2 3 mb hmb).1 with ⟨mt, hmt', _⟩
      rcases lowerStmt_frag_complete f.body 1 2 3 c hfc with ⟨cb, hcb, hcid⟩
      rcases (lowerStmt_term_and_edges f.body 1 2 3 cb hcb).1 with ⟨ct, hct', _⟩
      refine ⟨hne1, hne2, ⟨mb, mt, ?_, hmt'⟩, ⟨cb, ct, ?_, hct'⟩⟩
      · rw [← hmid]; exact getBlock_of_mem huniq (by simp [lowerFunc, hmb])
      · rw [← hcid]; exact getBlock_of_mem huniq (by simp [lowerFunc, hcb])
    · cases hm

theorem lowerFunc_structured_merge_dom (f : SrcFunc) :
    StructuredMergeDom (lowerFunc f) := by
  have hemb := lowerFunc_body_embedded f
  rcases embeddedFrag_structured_merge_dom hemb with ⟨hs, hl⟩
  refine ⟨?_, ?_⟩
  · intro blk m hblk hm
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · cases hm
    · exact hs blk m hb hm
    · cases hm
  · intro blk m c hblk hm
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · cases hm
    · exact hl blk m c hb hm
    · cases hm

theorem lowerFunc_unique_ssa_defs {f : SrcFunc} (hwf : SrcFuncWf f) :
    UniqueSsaDefs (lowerFunc f) := by
  unfold UniqueSsaDefs lowerFunc
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, SpvBlock.definedIds,
    List.map_nil, List.nil_append, List.append_nil, List.map_map]
  have hmap_id : ((fun (i : SpvInst) => i.dst) ∘ fun p => ({ dst := p, uses := [] } : SpvInst)) = id := rfl
  rw [hmap_id, List.map_id]
  rcases lowerStmt_definedIds_eq_perm f.body 1 2 3 with ⟨hiff, hnd⟩
  apply noDup_append hwf.paramsNoDup (hnd (srcStmtWf_allDefs_noDup hwf.bodyWf))
  intro x hxp hxbody
  exact srcStmtWf_allDefs_disjoint_env hwf.bodyWf x ((hiff x).mp hxbody) hxp

theorem lowerFunc_ssa_dominance_valid {f : SrcFunc} (hwf : SrcFuncWf f) :
    SsaDominanceValid (lowerFunc f) := by
  have huniq := lowerFunc_unique_block_ids f
  have hemb := lowerFunc_body_embedded f
  have henv : ∀ v, v ∈ f.params → ∃ d,
      ¬ InFrag 1 3 (lowerStmt f.body 1 2 3).2 d ∧
      DefinedInBlock (lowerFunc f) d v ∧ Dominates (lowerFunc f) d 1 := by
    intro v hv
    refine ⟨0, fun h => by rcases h with h | ⟨_, _⟩ <;> omega, ?_, dom_entry (lowerFunc f) 1⟩
    let eB : SpvBlock := { id := 0, phis := [], insts := f.params.map (fun p => { dst := p, uses := [] }), merge := .none, term := some (.branch 1) }
    have heB_mem : eB ∈ (lowerFunc f).blocks := by simp [lowerFunc, eB]
    refine ⟨eB, getBlock_of_mem huniq heB_mem, ?_⟩
    simp only [eB, SpvBlock.definedIds, List.map_nil, List.nil_append, List.map_map]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  rcases embeddedFrag_ssa_dom hwf.bodyWf hemb henv with ⟨hssa_body, hexit_body⟩
  -- Helper: only `f.body` has edges to block `2` (retB)
  have hret_pred : ∀ u, (lowerFunc f).hasEdge u 2 → InFrag 1 3 (lowerStmt f.body 1 2 3).2 u := by
    intro u hedge
    rcases hedge with ⟨ublk, hget, hv_succ⟩
    rcases mem_of_getBlock hget with ⟨hmem, hid⟩
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | hb | rfl
    · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
    · rw [← hid]; exact lowerStmt_ids_in_frag f.body 1 2 3 ublk hb
    · simp [SpvBlock.succs, SpvTerm.succs] at hv_succ
  refine ⟨?_, ?_, ?_⟩
  · -- D1: Instruction uses
    intro blk hblk i inst hget v hv
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · -- Entry block instructions have `uses = []`
      simp only [List.getElem?_map] at hget
      cases hpi : f.params[i]? with
      | none => rw [hpi] at hget; cases hget
      | some p =>
        rw [hpi] at hget
        simp only [Option.map_some, Option.some.injEq] at hget
        subst hget; cases hv
    · exact (hssa_body blk hb).1 i inst hget v hv
    · simp at hget
  · -- D2: Terminator uses
    intro blk t hblk ht v hv
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · cases ht; simp [SpvTerm.uses] at hv
    · exact (hssa_body blk hb).2.1 t ht v hv
    · -- Unified return block `2` with `OpReturnValue f.retVal`
      cases ht
      simp only [SpvTerm.uses, List.mem_singleton] at hv; subst hv
      rcases List.mem_append.mp hwf.retInScope with hfrom_body | hfrom_params
      · rcases hexit_body f.retVal hfrom_body with ⟨d, hd_frag, hdef, hd_exit⟩
        refine Or.inr ⟨d, hdef, ⟨?_, ?_⟩⟩
        · intro p hp
          cases hp with
          | @snoc u _ p' hp' hedge =>
            exact List.mem_append_left _ (hd_exit u p' (hret_pred u hedge) hp' hedge)
        · rcases hd_frag with rfl | ⟨_, _⟩ <;> (dsimp only; omega)
      · let eB : SpvBlock := { id := 0, phis := [], insts := f.params.map (fun p => { dst := p, uses := [] }), merge := .none, term := some (.branch 1) }
        have heB_mem : eB ∈ (lowerFunc f).blocks := by simp [lowerFunc, eB]
        have hdef0 : DefinedInBlock (lowerFunc f) 0 f.retVal := by
          refine ⟨eB, getBlock_of_mem huniq heB_mem, ?_⟩
          simp only [eB, SpvBlock.definedIds, List.map_nil, List.nil_append, List.map_map]
          exact List.mem_map.mpr ⟨f.retVal, hfrom_params, rfl⟩
        exact Or.inr ⟨0, hdef0, ⟨dom_entry (lowerFunc f) 2, by dsimp only; omega⟩⟩
  · -- D3: `OpPhi` incoming edges
    intro blk phi hblk hphi v pred hinc
    simp only [lowerFunc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | hb | rfl
    · cases hphi
    · exact (hssa_body blk hb).2.2 phi hphi v pred hinc
    · cases hphi

/-- **Master Lowering Soundness Theorem (`vulkan_spirv_lowering_sound`)**:
    For every well-formed structured source function `f`, `lowerFunc f` produces a
    Vulkan SPIR-V CFG satisfying:
    1. Unique block IDs and closed CFG edges,
    2. Mandatory terminators on every block (including all merge and continue blocks)
       and Section 2.11 merge-terminator compatibility,
    3. Section 2.11 strict header dominance of merge blocks and loop continue dominance,
    4. Unique SSA definitions and Section 2.16.1 SSA dominance across all instructions,
       terminators, and `OpPhi` incoming edges,
    5. Operational def-before-use safety along every entry-rooted execution path. -/
theorem vulkan_spirv_lowering_sound {f : SrcFunc} (hwf : SrcFuncWf f) :
    let cfg := lowerFunc f
    UniqueBlockIds cfg ∧
    AllBlocksTerminated cfg ∧
    ClosedCfg cfg ∧
    StructuredMergeTerminators cfg ∧
    StructuredMergeDom cfg ∧
    UniqueSsaDefs cfg ∧
    SsaDominanceValid cfg ∧
    (∀ blk t p, blk ∈ cfg.blocks → blk.term = some t → Path cfg cfg.entry blk.id p →
      ∀ v, v ∈ t.uses → v ∈ blk.definedIds ∨ DefinedAlongPath cfg p v) := by
  have hssa := lowerFunc_ssa_dominance_valid hwf
  exact ⟨
    lowerFunc_unique_block_ids f,
    lowerFunc_all_blocks_terminated f,
    lowerFunc_closed_cfg f,
    lowerFunc_structured_merge_terminators f,
    lowerFunc_structured_merge_dom f,
    lowerFunc_unique_ssa_defs hwf,
    hssa,
    (ssa_dom_implies_defined_along_path hssa).2.1
  ⟩

/-! ## 11. Executable Decidable SPIR-V CFG Validator & Soundness Bridge -/

/-- Valid immediate-dominator oracle `idom : BlockId → Option BlockId`:
    whenever `idom b = some p`, `p` semantically dominates `b`. -/
def ValidIdom (cfg : SpvCfg) (idom : BlockId → Option BlockId) : Prop :=
  ∀ b p, idom b = some p → Dominates cfg p b

/-- Fuel-bounded dominator-tree walk checking whether `d` dominates `b`. -/
def domWalk (idom : BlockId → Option BlockId) : Nat → BlockId → BlockId → Bool
  | 0, d, b => d == b
  | fuel + 1, d, b =>
    if d == b then true
    else match idom b with
      | some p => domWalk idom fuel d p
      | none => false

theorem domWalk_sound {cfg : SpvCfg} {idom : BlockId → Option BlockId}
    (hvalid : ValidIdom cfg idom) :
    ∀ fuel d b, domWalk idom fuel d b = true → Dominates cfg d b := by
  intro fuel
  induction fuel with
  | zero =>
    intro d b h
    simp only [domWalk, beq_iff_eq] at h
    subst h
    exact dom_refl cfg d
  | succ k ih =>
    intro d b h
    simp only [domWalk] at h
    split at h
    · rename_i heq
      have hdb : d = b := beq_iff_eq.mp heq
      subst hdb
      exact dom_refl cfg d
    · cases hp : idom b with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        exact dom_trans (ih d p h) (hvalid b p hp)

/-- Strict dominance check via `domWalk`. -/
def strictDomCheck (idom : BlockId → Option BlockId) (fuel : Nat) (d b : BlockId) : Bool :=
  (d != b) && domWalk idom fuel d b

theorem strictDomCheck_sound {cfg : SpvCfg} {idom : BlockId → Option BlockId}
    (hvalid : ValidIdom cfg idom) {fuel : Nat} {d b : BlockId}
    (h : strictDomCheck idom fuel d b = true) :
    StrictDom cfg d b := by
  simp only [strictDomCheck, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨domWalk_sound hvalid fuel d b h.2, h.1⟩

/-- Decidable merge-terminator compatibility check. -/
def mergeTermCompatCheck (m : MergeOp) (t : SpvTerm) : Bool :=
  match m, t with
  | .none, _ => true
  | .selectionMerge _, .branchCond _ _ _ => true
  | .loopMerge _ _, .branch _ => true
  | .loopMerge _ _, .branchCond _ _ _ => true
  | _, _ => false

theorem mergeTermCompatCheck_sound {m : MergeOp} {t : SpvTerm}
    (h : mergeTermCompatCheck m t = true) : MergeTermCompatible m t := by
  cases m <;> cases t <;> simp [mergeTermCompatCheck, MergeTermCompatible] at h ⊢

/-- Decidable check for whether block `u` has an edge to `v`. -/
def hasEdgeCheck (cfg : SpvCfg) (u v : BlockId) : Bool :=
  match cfg.getBlock u with
  | some blk => blk.succs.contains v
  | none => false

theorem hasEdgeCheck_sound {cfg : SpvCfg} {u v : BlockId}
    (h : hasEdgeCheck cfg u v = true) : cfg.hasEdge u v := by
  unfold hasEdgeCheck at h
  cases hg : cfg.getBlock u with
  | none => rw [hg] at h; cases h
  | some blk =>
    rw [hg] at h
    exact ⟨blk, hg, List.contains_iff_mem.mp h⟩

/-- Find the defining block of an SSA ID `v` in `cfg`. -/
def findDefBlock (cfg : SpvCfg) (v : SsaId) : Option BlockId :=
  (cfg.blocks.find? (fun blk => blk.definedIds.contains v)).map (·.id)

theorem findDefBlock_sound {cfg : SpvCfg} (huniq : UniqueBlockIds cfg)
    {v : SsaId} {d : BlockId} (h : findDefBlock cfg v = some d) :
    DefinedInBlock cfg d v := by
  unfold findDefBlock at h
  cases hf : cfg.blocks.find? (fun blk => blk.definedIds.contains v) with
  | none => rw [hf] at h; cases h
  | some blk =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hmem := List.mem_of_find?_eq_some hf
    have hdef0 : blk.definedIds.contains v = true := by simpa using List.find?_some hf
    have hdef := List.contains_iff_mem.mp hdef0
    exact ⟨blk, getBlock_of_mem huniq hmem, hdef⟩

/-- Check whether `v` is defined in `blk` strictly before instruction index `i`. -/
def definedBeforeInstCheck (blk : SpvBlock) (i : Nat) (v : SsaId) : Bool :=
  (blk.phis.map (·.dst)).contains v ||
  ((blk.insts.take i).map (·.dst)).contains v

theorem definedBeforeInstCheck_sound {blk : SpvBlock} {i : Nat} {v : SsaId}
    (h : definedBeforeInstCheck blk i v = true) : DefinedBeforeInst blk i v := by
  unfold definedBeforeInstCheck at h
  simp only [Bool.or_eq_true] at h
  rcases h with hphi | hinst
  · exact Or.inl (List.contains_iff_mem.mp hphi)
  · right
    have hmem := List.contains_iff_mem.mp hinst
    rcases List.mem_map.mp hmem with ⟨inst, hinst_take, hdst⟩
    rcases List.getElem_of_mem hinst_take with ⟨k, hk_lt, hget_take⟩
    have hk_lt_i : k < i := by
      have := List.length_take (i := i) (l := blk.insts)
      omega
    have hk_lt_len : k < blk.insts.length := by
      have := List.length_take (i := i) (l := blk.insts)
      omega
    have hget_orig : blk.insts[k]? = some inst := by
      rw [List.getElem?_eq_getElem hk_lt_len]
      congr 1
      rw [← hget_take]
      simp [List.getElem_take]
    exact ⟨k, hk_lt_i, inst, hget_orig, hdst⟩

/-- Check all instruction operands in `blk` starting at index `idx`. -/
def checkInstsDom (cfg : SpvCfg) (idom : BlockId → Option BlockId) (fuel : Nat)
    (blk : SpvBlock) : Nat → List SpvInst → Bool
  | _, [] => true
  | idx, inst :: rest =>
    inst.uses.all (fun v =>
      definedBeforeInstCheck blk idx v ||
      match findDefBlock cfg v with
      | some d => strictDomCheck idom fuel d blk.id
      | none => false) &&
    checkInstsDom cfg idom fuel blk (idx + 1) rest

theorem checkInstsDom_sound {cfg : SpvCfg} {idom : BlockId → Option BlockId}
    (huniq : UniqueBlockIds cfg) (hvalid : ValidIdom cfg idom) {fuel : Nat}
    {blk : SpvBlock} :
    ∀ (idx : Nat) (xs : List SpvInst),
      checkInstsDom cfg idom fuel blk idx xs = true →
      ∀ j inst, xs[j]? = some inst → ∀ v, v ∈ inst.uses →
        DefinedBeforeInst blk (idx + j) v ∨
        ∃ d, DefinedInBlock cfg d v ∧ StrictDom cfg d blk.id := by
  intro idx xs
  induction xs generalizing idx with
  | nil => intro _ j _ hj; simp at hj
  | cons hd tl ih =>
    intro h j inst hj v hv
    simp only [checkInstsDom, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨hhd, htl⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp only [Nat.add_zero]
      have hok := hhd v hv
      simp only [Bool.or_eq_true] at hok
      rcases hok with hloc | hdom
      · exact Or.inl (definedBeforeInstCheck_sound hloc)
      · cases hf : findDefBlock cfg v with
        | none => rw [hf] at hdom; cases hdom
        | some d =>
          rw [hf] at hdom
          exact Or.inr ⟨d, findDefBlock_sound huniq hf, strictDomCheck_sound hvalid hdom⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hj
      have hrec := ih (idx + 1) htl k inst hj v hv
      have hadd : idx + 1 + k = idx + (k + 1) := by omega
      rw [hadd] at hrec
      exact hrec

/-- Complete executable Vulkan SPIR-V CFG validator checking:
    1. Unique block IDs & unique SSA definitions,
    2. Mandatory terminators & merge-terminator pairing on every block,
    3. Existence & mandatory terminators of all merge and continue target blocks,
    4. Strict header dominance of merge blocks and header dominance of continue blocks,
    5. SSA dominance for all instructions, terminators, and `OpPhi` incoming edges. -/
def validateSpvCfg (cfg : SpvCfg) (idom : BlockId → Option BlockId) : Bool :=
  let fuel := cfg.blocks.length + 1
  noDupCheck (cfg.blocks.map (·.id)) &&
  noDupCheck (cfg.blocks.flatMap SpvBlock.definedIds) &&
  cfg.blocks.all (fun blk =>
    -- Mandatory terminator & merge compatibility
    (match blk.term with
     | some t =>
       mergeTermCompatCheck blk.merge t &&
       t.succs.all (fun s => (cfg.getBlock s).isSome) &&
       t.uses.all (fun v =>
         blk.definedIds.contains v ||
         match findDefBlock cfg v with
         | some d => strictDomCheck idom fuel d blk.id
         | none => false)
     | none => false) &&
    -- Merge target existence, mandatory terminators, and structured dominance
    (match blk.merge with
     | .none => true
     | .selectionMerge m =>
       (m != blk.id) &&
       strictDomCheck idom fuel blk.id m &&
       match cfg.getBlock m with
       | some mb => mb.term.isSome
       | none => false
     | .loopMerge m c =>
       (m != blk.id) && (m != c) &&
       strictDomCheck idom fuel blk.id m &&
       domWalk idom fuel blk.id c &&
       (match cfg.getBlock m with | some mb => mb.term.isSome | none => false) &&
       (match cfg.getBlock c with | some cb => cb.term.isSome | none => false)) &&
    -- Instruction SSA dominance
    checkInstsDom cfg idom fuel blk 0 blk.insts &&
    -- OpPhi incoming edge and predecessor dominance
    blk.phis.all (fun phi =>
      phi.incomings.all (fun (v, pred) =>
        hasEdgeCheck cfg pred blk.id &&
        match findDefBlock cfg v with
        | some d => domWalk idom fuel d pred
        | none => false)))

/-- **Validator Soundness Theorem (`validateSpvCfg_sound`)**:
    If `validateSpvCfg cfg idom = true` under a valid immediate-dominator oracle
    `ValidIdom cfg idom`, then `cfg` satisfies ALL semantic Vulkan SPIR-V invariants:
    `UniqueBlockIds`, `AllBlocksTerminated`, `ClosedCfg`, `StructuredMergeTerminators`,
    `StructuredMergeDom`, `UniqueSsaDefs`, and `SsaDominanceValid`. -/
theorem validateSpvCfg_sound {cfg : SpvCfg} {idom : BlockId → Option BlockId}
    (hvalid : ValidIdom cfg idom) (hchk : validateSpvCfg cfg idom = true) :
    UniqueBlockIds cfg ∧
    AllBlocksTerminated cfg ∧
    ClosedCfg cfg ∧
    StructuredMergeTerminators cfg ∧
    StructuredMergeDom cfg ∧
    UniqueSsaDefs cfg ∧
    SsaDominanceValid cfg := by
  unfold validateSpvCfg at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨huniq_b, huniq_ssa⟩, hall⟩
  have huniq : UniqueBlockIds cfg := noDupCheck_sound huniq_b
  have hssa_nd : UniqueSsaDefs cfg := noDupCheck_sound huniq_ssa
  have hterm_all : ∀ blk, blk ∈ cfg.blocks →
      ∃ t, blk.term = some t ∧ MergeTermCompatible blk.merge t ∧
      (∀ s, s ∈ t.succs → ∃ dst, cfg.getBlock s = some dst) ∧
      (∀ v, v ∈ t.uses → v ∈ blk.definedIds ∨ ∃ d, DefinedInBlock cfg d v ∧ StrictDom cfg d blk.id) := by
    intro blk hblk
    have hb := (hall blk hblk).1.1.1
    cases ht : blk.term with
    | none => rw [ht] at hb; cases hb
    | some t =>
      rw [ht] at hb
      simp only [Bool.and_eq_true, List.all_eq_true] at hb
      rcases hb with ⟨⟨hcompat, hsuccs⟩, huses⟩
      refine ⟨t, rfl, mergeTermCompatCheck_sound hcompat, ?_, ?_⟩
      · intro s hs
        have hsome := hsuccs s hs
        cases hg : cfg.getBlock s with
        | none => rw [hg] at hsome; cases hsome
        | some dst => exact ⟨dst, rfl⟩
      · intro v hv
        have hu := huses v hv
        simp only [Bool.or_eq_true] at hu
        rcases hu with hloc | hdom
        · exact Or.inl (List.contains_iff_mem.mp hloc)
        · cases hf : findDefBlock cfg v with
          | none => rw [hf] at hdom; cases hdom
          | some d =>
            rw [hf] at hdom
            exact Or.inr ⟨d, findDefBlock_sound huniq hf, strictDomCheck_sound hvalid hdom⟩
  refine ⟨huniq, ?_, ?_, ?_, ?_, hssa_nd, ?_⟩
  · -- AllBlocksTerminated
    intro blk hblk
    rcases hterm_all blk hblk with ⟨t, ht, _, _, _⟩
    exact ⟨t, ht⟩
  · -- ClosedCfg
    intro blk hblk v hv
    rcases hterm_all blk hblk with ⟨t, ht, _, hsuccs, _⟩
    unfold SpvBlock.succs at hv
    rw [ht] at hv
    exact hsuccs v hv
  · -- StructuredMergeTerminators
    refine ⟨fun blk hblk => ?_, fun blk m hblk hm => ?_, fun blk m c hblk hm => ?_⟩
    · rcases hterm_all blk hblk with ⟨t, ht, hcomp, _, _⟩
      exact ⟨t, ht, hcomp⟩
    · have hb := (hall blk hblk).1.1.2
      rw [hm] at hb
      simp only [Bool.and_eq_true, bne_iff_ne] at hb
      rcases hb with ⟨⟨hne, _⟩, hgetm⟩
      cases hgm : cfg.getBlock m with
      | none => rw [hgm] at hgetm; cases hgetm
      | some mb =>
        rw [hgm] at hgetm
        dsimp only at hgetm
        cases hmt : mb.term with
        | none => simp [hmt] at hgetm
        | some mt => exact ⟨hne, mb, mt, rfl, hmt⟩
    · have hb := (hall blk hblk).1.1.2
      rw [hm] at hb
      simp only [Bool.and_eq_true, bne_iff_ne] at hb
      rcases hb with ⟨⟨⟨⟨⟨hne1, hne2⟩, _⟩, _⟩, hgetm⟩, hgetc⟩
      refine ⟨hne1, hne2, ?_, ?_⟩
      · cases hgm : cfg.getBlock m with
        | none => rw [hgm] at hgetm; cases hgetm
        | some mb =>
          rw [hgm] at hgetm
          dsimp only at hgetm
          cases hmt : mb.term with
          | none => simp [hmt] at hgetm
          | some mt => exact ⟨mb, mt, rfl, hmt⟩
      · cases hgc : cfg.getBlock c with
        | none => rw [hgc] at hgetc; cases hgetc
        | some cb =>
          rw [hgc] at hgetc
          dsimp only at hgetc
          cases hct : cb.term with
          | none => simp [hct] at hgetc
          | some ct => exact ⟨cb, ct, rfl, hct⟩
  · -- StructuredMergeDom
    refine ⟨fun blk m hblk hm => ?_, fun blk m c hblk hm => ?_⟩
    · have hb := (hall blk hblk).1.1.2
      rw [hm] at hb
      simp only [Bool.and_eq_true] at hb
      exact strictDomCheck_sound hvalid hb.1.2
    · have hb := (hall blk hblk).1.1.2
      rw [hm] at hb
      simp only [Bool.and_eq_true] at hb
      exact ⟨strictDomCheck_sound hvalid hb.1.1.1.2, domWalk_sound hvalid _ _ _ hb.1.1.2⟩
  · -- SsaDominanceValid
    refine ⟨?_, ?_, ?_⟩
    · intro blk hblk i inst hget v hv
      have hi := (hall blk hblk).1.2
      have hres := checkInstsDom_sound huniq hvalid 0 blk.insts hi i inst hget v hv
      simpa using hres
    · intro blk t hblk ht v hv
      rcases hterm_all blk hblk with ⟨t', ht', _, _, huses⟩
      rw [ht] at ht'; cases ht'
      exact huses v hv
    · intro blk phi hblk hphi v pred hinc
      have hp := (hall blk hblk).2 phi hphi (v, pred) hinc
      dsimp only at hp
      rcases hp with ⟨hedge, hdom⟩
      refine ⟨hasEdgeCheck_sound hedge, ?_⟩
      cases hf : findDefBlock cfg v with
      | none => rw [hf] at hdom; cases hdom
      | some d =>
        rw [hf] at hdom
        exact ⟨d, findDefBlock_sound huniq hf, domWalk_sound hvalid _ _ _ hdom⟩

/-! ## 12. Concrete Executable Witnesses (`decide` / `rfl`) -/

/-- Witness 1: Diamond `ite` selection with branch-local definitions merged via `OpPhi`. -/
def srcDiamond : SrcFunc := {
  params := [1, 2],
  body := .ite 1
    (.letBind 3 (.binOp .add 1 2))
    (.letBind 4 (.binOp .sub 2 1))
    5 3 4,
  retVal := 5
}

def spvDiamond : SpvCfg := lowerFunc srcDiamond

def idomDiamond : BlockId → Option BlockId
  | 0 => some 0
  | 1 => some 0
  | 2 => some 7
  | 3 => some 1
  | 4 => some 1
  | 5 => some 3
  | 6 => some 4
  | 7 => some 1
  | _ => none

theorem witness_diamond_src_wf : srcFuncWfCheck srcDiamond = true := by decide

theorem witness_diamond_validator_pass : validateSpvCfg spvDiamond idomDiamond = true := by decide

theorem witness_diamond_sound :
    UniqueBlockIds spvDiamond ∧
    AllBlocksTerminated spvDiamond ∧
    ClosedCfg spvDiamond ∧
    StructuredMergeTerminators spvDiamond ∧
    StructuredMergeDom spvDiamond ∧
    UniqueSsaDefs spvDiamond ∧
    SsaDominanceValid spvDiamond := by
  have h := vulkan_spirv_lowering_sound (srcFuncWfCheck_sound witness_diamond_src_wf)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Witness 2: Structured `whileLoop` with loop-carried `OpPhi`, `OpLoopMerge`, and continue latch. -/
def srcLoop : SrcFunc := {
  params := [10, 11],
  body := .whileLoop 12
    (.letBind 13 (.binOp .add 12 11))
    12 10 13,
  retVal := 12
}

def spvLoop : SpvCfg := lowerFunc srcLoop

def idomLoop : BlockId → Option BlockId
  | 0 => some 0
  | 1 => some 0
  | 2 => some 6
  | 3 => some 1
  | 4 => some 3
  | 5 => some 4
  | 6 => some 3
  | _ => none

theorem witness_loop_src_wf : srcFuncWfCheck srcLoop = true := by decide

theorem witness_loop_validator_pass : validateSpvCfg spvLoop idomLoop = true := by decide

theorem witness_loop_sound :
    UniqueBlockIds spvLoop ∧
    AllBlocksTerminated spvLoop ∧
    StructuredMergeTerminators spvLoop ∧
    StructuredMergeDom spvLoop ∧
    SsaDominanceValid spvLoop := by
  have h := vulkan_spirv_lowering_sound (srcFuncWfCheck_sound witness_loop_src_wf)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Witness 3: Nested `ite` inside a `whileLoop` (nested `OpSelectionMerge` inside `OpLoopMerge`). -/
def srcNested : SrcFunc := {
  params := [1, 2],
  body := .whileLoop 3
    (.ite 1
      (.letBind 4 (.binOp .add 3 2))
      (.letBind 5 (.binOp .sub 3 2))
      6 4 5)
    3 2 6,
  retVal := 3
}

def spvNested : SpvCfg := lowerFunc srcNested

theorem witness_nested_src_wf : srcFuncWfCheck srcNested = true := by decide

theorem witness_nested_sound :
    UniqueBlockIds spvNested ∧
    AllBlocksTerminated spvNested ∧
    ClosedCfg spvNested ∧
    StructuredMergeTerminators spvNested ∧
    StructuredMergeDom spvNested ∧
    UniqueSsaDefs spvNested ∧
    SsaDominanceValid spvNested := by
  have h := vulkan_spirv_lowering_sound (srcFuncWfCheck_sound witness_nested_src_wf)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-! ## 13. Negative Counterexample / Refutation Theorems (CE1–CE5) -/

/-- CE1: Merge block missing its mandatory SPIR-V terminator (`term := none`). -/
def cfgCe1MissingMergeTerm : SpvCfg := {
  entry := 0,
  blocks := [
    { id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
      merge := .selectionMerge 3, term := some (.branchCond 1 1 2) },
    { id := 1, phis := [], insts := [], merge := .none, term := some (.branch 3) },
    { id := 2, phis := [], insts := [], merge := .none, term := some (.branch 3) },
    { id := 3, phis := [], insts := [], merge := .none, term := none }
  ]
}

def idomCe1 : BlockId → Option BlockId
  | 0 => some 0 | 1 => some 0 | 2 => some 0 | 3 => some 0 | _ => none

theorem ce1_missing_merge_terminator :
    ¬ AllBlocksTerminated cfgCe1MissingMergeTerm ∧
    ¬ StructuredMergeTerminators cfgCe1MissingMergeTerm ∧
    validateSpvCfg cfgCe1MissingMergeTerm idomCe1 = false := by
  refine ⟨?_, ?_, by decide⟩
  · intro hall
    have hmem : ({ id := 3, phis := [], insts := [], merge := .none, term := none } : SpvBlock) ∈
        cfgCe1MissingMergeTerm.blocks := by decide
    rcases hall _ hmem with ⟨t, ht⟩
    cases ht
  · intro hmt
    have hmem : ({ id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
                   merge := .selectionMerge 3, term := some (.branchCond 1 1 2) } : SpvBlock) ∈
        cfgCe1MissingMergeTerm.blocks := by decide
    rcases hmt.2.1 _ 3 hmem rfl with ⟨_, mb, mt, hget, hterm⟩
    simp [cfgCe1MissingMergeTerm, SpvCfg.getBlock] at hget
    subst hget
    cases hterm

/-- CE2: Incompatible merge-terminator pairing (`OpSelectionMerge` paired with `OpBranch`). -/
def cfgCe2BadMergeTerm : SpvCfg := {
  entry := 0,
  blocks := [
    { id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
      merge := .selectionMerge 1, term := some (.branch 1) },
    { id := 1, phis := [], insts := [], merge := .none, term := some (.retVal 1) }
  ]
}

def idomCe2 : BlockId → Option BlockId
  | 0 => some 0 | 1 => some 0 | _ => none

theorem ce2_incompatible_merge_terminator :
    ¬ StructuredMergeTerminators cfgCe2BadMergeTerm ∧
    validateSpvCfg cfgCe2BadMergeTerm idomCe2 = false := by
  refine ⟨?_, by decide⟩
  intro hmt
  have hmem : ({ id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
                 merge := .selectionMerge 1, term := some (.branch 1) } : SpvBlock) ∈
      cfgCe2BadMergeTerm.blocks := by decide
  rcases hmt.1 _ hmem with ⟨t, ht, hcompat⟩
  cases ht
  exact hcompat

/-- CE3: SSA use in merge block not dominated by its definition (defined only in `then` branch). -/
def cfgCe3UndominatedUse : SpvCfg := {
  entry := 0,
  blocks := [
    { id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
      merge := .selectionMerge 3, term := some (.branchCond 1 1 2) },
    { id := 1, phis := [], insts := [{ dst := 2, uses := [] }],
      merge := .none, term := some (.branch 3) },
    { id := 2, phis := [], insts := [],
      merge := .none, term := some (.branch 3) },
    { id := 3, phis := [], insts := [],
      merge := .none, term := some (.retVal 2) }
  ]
}

def idomCe3 : BlockId → Option BlockId
  | 0 => some 0 | 1 => some 0 | 2 => some 0 | 3 => some 0 | _ => none

theorem ce3_ssa_use_not_dominated :
    ¬ SsaDominanceValid cfgCe3UndominatedUse ∧
    validateSpvCfg cfgCe3UndominatedUse idomCe3 = false := by
  refine ⟨?_, by decide⟩
  intro hssa
  have hmem3 : ({ id := 3, phis := [], insts := [],
                  merge := .none, term := some (.retVal 2) } : SpvBlock) ∈
      cfgCe3UndominatedUse.blocks := by decide
  rcases hssa.2.1 _ (.retVal 2) hmem3 rfl 2 (List.mem_singleton_self 2) with hloc | ⟨d, hdef, hdom⟩
  · simp [SpvBlock.definedIds] at hloc
  · -- The only block defining SSA ID `2` is block `1`
    have hd1 : d = 1 := by
      rcases hdef with ⟨blk, hget, hmemv⟩
      rcases mem_of_getBlock hget with ⟨hb, hid⟩
      simp only [cfgCe3UndominatedUse, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · simp [SpvBlock.definedIds] at hmemv
      · exact hid.symm
      · simp [SpvBlock.definedIds] at hmemv
      · simp [SpvBlock.definedIds] at hmemv
    subst hd1
    -- Path `0 → 2 → 3` bypasses block `1`!
    have he02 : cfgCe3UndominatedUse.hasEdge 0 2 :=
      ⟨{ id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
         merge := .selectionMerge 3, term := some (.branchCond 1 1 2) }, by decide, by decide⟩
    have he23 : cfgCe3UndominatedUse.hasEdge 2 3 :=
      ⟨{ id := 2, phis := [], insts := [], merge := .none, term := some (.branch 3) }, by decide, by decide⟩
    have hpath : Path cfgCe3UndominatedUse 0 3 ([0] ++ [2] ++ [3]) :=
      Path.snoc (Path.snoc Path.single he02) he23
    have h1in := hdom.1 _ hpath
    simp at h1in

/-- CE4: `OpPhi` incoming value `(3, 1)` defined in sibling branch `2`, which does NOT dominate `1`. -/
def cfgCe4PhiIncomingUndom : SpvCfg := {
  entry := 0,
  blocks := [
    { id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
      merge := .selectionMerge 3, term := some (.branchCond 1 1 2) },
    { id := 1, phis := [], insts := [{ dst := 2, uses := [] }],
      merge := .none, term := some (.branch 3) },
    { id := 2, phis := [], insts := [{ dst := 3, uses := [] }],
      merge := .none, term := some (.branch 3) },
    { id := 3, phis := [{ dst := 4, incomings := [(3, 1), (3, 2)] }],
      insts := [], merge := .none, term := some (.retVal 4) }
  ]
}

def idomCe4 : BlockId → Option BlockId
  | 0 => some 0 | 1 => some 0 | 2 => some 0 | 3 => some 0 | _ => none

theorem ce4_phi_incoming_not_dominated :
    ¬ SsaDominanceValid cfgCe4PhiIncomingUndom ∧
    validateSpvCfg cfgCe4PhiIncomingUndom idomCe4 = false := by
  refine ⟨?_, by decide⟩
  intro hssa
  have hmem3 : ({ id := 3, phis := [{ dst := 4, incomings := [(3, 1), (3, 2)] }],
                  insts := [], merge := .none, term := some (.retVal 4) } : SpvBlock) ∈
      cfgCe4PhiIncomingUndom.blocks := by decide
  rcases (hssa.2.2 _ _ hmem3 (List.mem_cons_self ..) 3 1 (List.mem_cons_self ..)).2 with ⟨d, hdef, hdom⟩
  have hd2 : d = 2 := by
    rcases hdef with ⟨blk, hget, hmemv⟩
    rcases mem_of_getBlock hget with ⟨hb, hid⟩
    simp only [cfgCe4PhiIncomingUndom, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · simp [SpvBlock.definedIds] at hmemv
    · simp [SpvBlock.definedIds] at hmemv
    · exact hid.symm
    · simp [SpvBlock.definedIds] at hmemv
  subst hd2
  -- Path `0 → 1` bypasses block `2`!
  have he01 : cfgCe4PhiIncomingUndom.hasEdge 0 1 := ⟨{ id := 0, phis := [], insts := [{ dst := 1, uses := [] }], merge := .selectionMerge 3, term := some (.branchCond 1 1 2) }, by decide, by decide⟩
  have hpath : Path cfgCe4PhiIncomingUndom 0 1 ([0] ++ [1]) := Path.snoc Path.single he01
  have h2in := hdom _ hpath
  simp at h2in

/-- CE5: Selection merge block `3` is NOT strictly dominated by header `1` because
    entry block `0` has a direct edge `0 → 3` bypassing `1`. -/
def cfgCe5BypassedMerge : SpvCfg := {
  entry := 0,
  blocks := [
    { id := 0, phis := [], insts := [{ dst := 1, uses := [] }],
      merge := .none, term := some (.branchCond 1 1 3) },
    { id := 1, phis := [], insts := [],
      merge := .selectionMerge 3, term := some (.branchCond 1 2 3) },
    { id := 2, phis := [], insts := [],
      merge := .none, term := some (.branch 3) },
    { id := 3, phis := [], insts := [],
      merge := .none, term := some (.retVal 1) }
  ]
}

def idomCe5 : BlockId → Option BlockId
  | 0 => some 0 | 1 => some 0 | 2 => some 1 | 3 => some 0 | _ => none

theorem ce5_merge_not_strictly_dominated :
    ¬ StructuredMergeDom cfgCe5BypassedMerge ∧
    validateSpvCfg cfgCe5BypassedMerge idomCe5 = false := by
  refine ⟨?_, by decide⟩
  intro hsmd
  have hmem1 : ({ id := 1, phis := [], insts := [],
                  merge := .selectionMerge 3, term := some (.branchCond 1 2 3) } : SpvBlock) ∈
      cfgCe5BypassedMerge.blocks := by decide
  have hdom : StrictDom cfgCe5BypassedMerge 1 3 := hsmd.1 _ 3 hmem1 rfl
  -- Direct path `0 → 3` bypasses header `1`!
  have he03 : cfgCe5BypassedMerge.hasEdge 0 3 := ⟨{ id := 0, phis := [], insts := [{ dst := 1, uses := [] }], merge := .none, term := some (.branchCond 1 1 3) }, by decide, by decide⟩
  have hpath : Path cfgCe5BypassedMerge 0 3 ([0] ++ [3]) := Path.snoc Path.single he03
  have h1in := hdom.1 _ hpath
  simp at h1in

/-! ## 14. Zero-Trust Kernel Axiom Audit -/

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.vulkan_spirv_lowering_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vulkan_spirv_lowering_sound

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.validateSpvCfg_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms validateSpvCfg_sound

/-- info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.ssa_dom_implies_defined_along_path' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ssa_dom_implies_defined_along_path

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.witness_diamond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_diamond_sound

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.witness_loop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_loop_sound

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.witness_nested_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_nested_sound

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.ce1_missing_merge_terminator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce1_missing_merge_terminator

/-- info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.ce2_incompatible_merge_terminator' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ce2_incompatible_merge_terminator

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.ce3_ssa_use_not_dominated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce3_ssa_use_not_dominated

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.ce4_phi_incoming_not_dominated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce4_phi_incoming_not_dominated

/--
info: 'ZedVerify.W91.VulkanSpirvSsaDominanceSound.ce5_merge_not_strictly_dominated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ce5_merge_not_strictly_dominated

end ZedVerify.W91.VulkanSpirvSsaDominanceSound
