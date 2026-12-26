/-
  Wave 86 — Zero-Trust Soundness of Vulkan SPIR-V Structured Control-Flow
  `OpSelectionMerge` / `OpLoopMerge` Dominance & Validation
  (`verify/lean/SpirvStructuredCfgMergeBlockSound.lean`).

  Formalizes the Khronos SPIR-V Section 2.11 Structured Control-Flow rules and
  proves soundness of an executable validator backed by a verified immediate-
  dominator tree:
    1. Concrete SPIR-V CFG IR (`MergeInst`, `Terminator`, `Block`, `Cfg`),
       entry-rooted execution `Path` semantics, semantic dominance (`SemDom`),
       strict dominance (`StrictDom`), and dominance partial-order laws
       (reflexivity, transitivity, antisymmetry on reachable blocks, entry
       dominance, and strict prefix decomposition).
    2. Verified immediate-dominator chain (`DomChain`) and fuel-bounded
       `domCheck` soundness (`domChain_implies_semDom`, `domCheck_implies_semDom`).
    3. Khronos SPIR-V Section 2.11 structured control-flow invariants:
       - V1: Merge-instruction / terminator pairing (`OpSelectionMerge` pairs
         only with `OpBranchConditional` / `OpSwitch`; `OpLoopMerge` pairs only
         with `OpBranch` / `OpBranchConditional`).
       - V2: Header / merge / continue distinctness (`m ≠ h`, and `m ≠ c` for loops).
       - V3: Strict header dominance of merge blocks (`StrictDom cfg h m`) and
         header dominance of loop continue targets (`SemDom cfg h c`).
       - V4: Unique merge-block ownership (no two distinct headers share a merge block).
       - V5: Structured back-edges (every back-edge `u → h` targets an `OpLoopMerge`
         header `h` and originates inside `h`'s continue construct, `SemDom cfg c u`).
       - V6: Structured nesting (any header strictly inside an outer construct has
         its merge block strictly dominated by the outer header).
    4. SSA def-before-use initialization preservation across structured merge
       blocks (`header_def_initialized_at_merge`, `phi_incoming_edge_sound`).
    5. Master soundness theorem (`spirv_structured_cfg_validator_sound`) connecting
       the executable validator `validateStructuredCfg` to all semantic properties.
    6. Six concrete negative-control counterexample/refutation theorems (CE1-CE6)
       plus two positive end-to-end witnesses (diamond selection and loop with
       continue construct and early break).
    7. Zero-trust kernel axiom audit (`#guard_msgs in #print axioms`).

  Pure Lean 4.36.0 `Init` (zero external imports); strictly zero-trust kernel proof.
-/

namespace ZedVerify.SpirvStructuredCfgMergeBlockSound

/-! ## 1. SPIR-V Structured CFG IR and Operational Path Semantics -/

abbrev BlockId := Nat
abbrev SsaId := Nat

/-- SPIR-V Section 2.11 structured merge instruction immediately preceding a block terminator. -/
inductive MergeInst where
  | none
  | selectionMerge (mergeBlock : BlockId)
  | loopMerge (mergeBlock : BlockId) (continueTarget : BlockId)
  deriving DecidableEq, Repr

/-- SPIR-V block terminator instruction. -/
inductive Terminator where
  | branch (target : BlockId)
  | branchConditional (cond : SsaId) (trueTarget falseTarget : BlockId)
  | switch (selector : SsaId) (defaultTarget : BlockId) (caseTargets : List BlockId)
  | ret
  | unreachable
  deriving DecidableEq, Repr

/-- Outgoing CFG successor block IDs of a terminator. -/
def Terminator.succs : Terminator → List BlockId
  | .branch t => [t]
  | .branchConditional _ t f => [t, f]
  | .switch _ d cs => d :: cs
  | .ret => []
  | .unreachable => []

/-- A single SPIR-V `OpPhi` instruction: destination SSA ID and `(value, predecessor)` pairs. -/
structure PhiNode where
  dst : SsaId
  incomings : List (SsaId × BlockId)
  deriving DecidableEq, Repr

/-- A basic block in a SPIR-V function CFG. -/
structure Block where
  id : BlockId
  phis : List PhiNode
  defs : List SsaId
  uses : List SsaId
  merge : MergeInst
  term : Terminator
  deriving DecidableEq, Repr

/-- A SPIR-V function control-flow graph with a designated entry block. -/
structure Cfg where
  entry : BlockId
  blocks : List Block
  deriving DecidableEq, Repr

/-- Lookup a block by its `BlockId`. -/
def Cfg.getBlock (cfg : Cfg) (b : BlockId) : Option Block :=
  cfg.blocks.find? (fun blk => blk.id == b)

/-- Directed CFG edge `u → v`. -/
def Cfg.hasEdge (cfg : Cfg) (u v : BlockId) : Prop :=
  ∃ blk, cfg.getBlock u = some blk ∧ v ∈ blk.term.succs

/-- Extract the declared merge block of a `MergeInst`, if any. -/
def MergeInst.mergeTarget? : MergeInst → Option BlockId
  | .none => Option.none
  | .selectionMerge m => some m
  | .loopMerge m _ => some m

/-- Extract the continue target of an `OpLoopMerge`, if any. -/
def MergeInst.continueTarget? : MergeInst → Option BlockId
  | .loopMerge _ c => some c
  | _ => Option.none

/-- Entry-rooted execution path to block `b`, stored in reverse (head = `b`, last = `cfg.entry`). -/
inductive Path (cfg : Cfg) : BlockId → List BlockId → Prop where
  | start : Path cfg cfg.entry [cfg.entry]
  | step {u v : BlockId} {p : List BlockId} :
      Path cfg u p → cfg.hasEdge u v → Path cfg v (v :: p)

/-- A block `b` is reachable from `cfg.entry` iff some execution path ends at `b`. -/
def Reachable (cfg : Cfg) (b : BlockId) : Prop :=
  ∃ p, Path cfg b p

/-- Semantic dominance: `d` dominates `b` iff every entry-rooted path to `b` visits `d`. -/
def SemDom (cfg : Cfg) (d b : BlockId) : Prop :=
  ∀ p, Path cfg b p → d ∈ p

/-- Strict semantic dominance: `d` dominates `b` and `d ≠ b`. -/
def StrictDom (cfg : Cfg) (d b : BlockId) : Prop :=
  SemDom cfg d b ∧ d ≠ b

/-- Every path to `b` contains `b`. -/
theorem Path.mem_self {cfg : Cfg} {b : BlockId} {p : List BlockId} (hp : Path cfg b p) :
    b ∈ p := by
  cases hp with
  | start => exact List.Mem.head _
  | step _ _ => exact List.Mem.head _

/-- Every path contains `cfg.entry`. -/
theorem Path.mem_entry {cfg : Cfg} {b : BlockId} {p : List BlockId} (hp : Path cfg b p) :
    cfg.entry ∈ p := by
  induction hp with
  | start => exact List.Mem.head _
  | step _ _ ih => exact List.Mem.tail _ ih

/-- Prefix extraction: any block `x` visited on a path `p` to `b` has a prefix path `p'` to `x`
    contained in `p`, strictly shorter whenever `x ≠ b`. -/
theorem Path.prefix_of_mem {cfg : Cfg} {b x : BlockId} {p : List BlockId}
    (hp : Path cfg b p) (hx : x ∈ p) :
    ∃ p', Path cfg x p' ∧ (∀ z, z ∈ p' → z ∈ p) ∧
      p'.length ≤ p.length ∧ (x ≠ b → p'.length < p.length) := by
  induction hp with
  | start =>
    cases hx with
    | head =>
      exact ⟨[cfg.entry], Path.start, fun _ hz => hz, Nat.le_refl _, fun hne => (hne rfl).elim⟩
    | tail _ h => cases h
  | @step u w p_u hpu hedge ih =>
    cases hx with
    | head =>
      exact ⟨x :: p_u, Path.step hpu hedge, fun _ hz => hz, Nat.le_refl _,
        fun hne => (hne rfl).elim⟩
    | tail _ hmem =>
      rcases ih hmem with ⟨p', hp', hsub, hle, _⟩
      exact ⟨p', hp', fun z hz => List.Mem.tail _ (hsub z hz),
        Nat.le_trans hle (Nat.le_succ _),
        fun _ => Nat.lt_succ_of_le hle⟩

/-- Dominance is reflexive. -/
theorem semDom_refl (cfg : Cfg) (b : BlockId) : SemDom cfg b b :=
  fun _ hp => hp.mem_self

/-- Entry dominates every block. -/
theorem semDom_entry (cfg : Cfg) (b : BlockId) : SemDom cfg cfg.entry b :=
  fun _ hp => hp.mem_entry

/-- Dominance is transitive. -/
theorem semDom_trans {cfg : Cfg} {a b c : BlockId}
    (hab : SemDom cfg a b) (hbc : SemDom cfg b c) : SemDom cfg a c := by
  intro p hpc
  have hb : b ∈ p := hbc p hpc
  rcases hpc.prefix_of_mem hb with ⟨p', hp', hsub, _, _⟩
  exact hsub a (hab p' hp')

/-- Strict dominance is irreflexive. -/
theorem strictDom_irrefl (cfg : Cfg) (b : BlockId) : ¬ StrictDom cfg b b :=
  fun ⟨_, hne⟩ => hne rfl

/-- Helper for antisymmetry: no two distinct blocks can mutually dominate each other if one
    has a path of length `≤ n`. -/
private theorem semDom_antisymm_aux {cfg : Cfg} :
    ∀ n a b p, Path cfg b p → p.length ≤ n → SemDom cfg a b → SemDom cfg b a → a = b := by
  intro n
  induction n with
  | zero =>
    intro a b p hp hlen _ _
    cases hp with
    | start => simp at hlen
    | step _ _ => simp at hlen
  | succ k ih =>
    intro a b p hp hlen hab hba
    by_cases hEq : a = b
    · exact hEq
    · have ha : a ∈ p := hab p hp
      rcases hp.prefix_of_mem ha with ⟨p', hp', _, _, hlt⟩
      have hle' : p'.length ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hlt hEq) hlen)
      exact (ih b a p' hp' hle' hba hab).symm

/-- Dominance is antisymmetric on reachable blocks. -/
theorem semDom_antisymm {cfg : Cfg} {a b : BlockId}
    (hreach : Reachable cfg b) (hab : SemDom cfg a b) (hba : SemDom cfg b a) : a = b := by
  rcases hreach with ⟨p, hp⟩
  exact semDom_antisymm_aux p.length a b p hp (Nat.le_refl _) hab hba

/-- Strict dominance is asymmetric on reachable blocks. -/
theorem strictDom_asymm {cfg : Cfg} {a b : BlockId}
    (hreach : Reachable cfg b) (hab : StrictDom cfg a b) : ¬ StrictDom cfg b a := by
  intro hba
  exact hab.2 (semDom_antisymm hreach hab.1 hba.1)

/-- If `h` strictly dominates `m`, then every path to `m` has a strictly shorter prefix path to `h`. -/
theorem strictDom_path_precedes {cfg : Cfg} {h m : BlockId} {p : List BlockId}
    (hdom : StrictDom cfg h m) (hp : Path cfg m p) :
    ∃ p_pre, Path cfg h p_pre ∧ p_pre.length < p.length ∧ ∀ x, x ∈ p_pre → x ∈ p := by
  have hmem : h ∈ p := hdom.1 p hp
  rcases hp.prefix_of_mem hmem with ⟨p', hp', hsub, _, hlt⟩
  exact ⟨p', hp', hlt hdom.2, hsub⟩

/-! ## 2. Immediate-Dominator Tree Chain & Executable Dominance Checker -/

/-- Immediate-dominator table mapping each block ID to its immediate dominator. -/
abbrev IdomTable := BlockId → BlockId

/-- Inductive dominator-tree ancestor relation induced by `idom`, rooted at `entry`. -/
inductive DomChain (idom : IdomTable) (entry : BlockId) : BlockId → BlockId → Prop where
  | refl (b : BlockId) : DomChain idom entry b b
  | step {d b : BlockId} : b ≠ entry → DomChain idom entry d (idom b) → DomChain idom entry d b

/-- Transitivity of `DomChain`. -/
theorem DomChain.trans {idom : IdomTable} {entry a b c : BlockId}
    (hab : DomChain idom entry a b) (hbc : DomChain idom entry b c) :
    DomChain idom entry a c := by
  induction hbc with
  | refl => exact hab
  | step hne _ ih => exact DomChain.step hne ih

/-- Executable fuel-bounded dominator check walking up `idom` from `b` toward `entry`. -/
def domCheck (idom : IdomTable) (entry : BlockId) : Nat → BlockId → BlockId → Bool
  | 0, d, b => d == b
  | fuel + 1, d, b =>
    if d == b then true
    else if b == entry then false
    else domCheck idom entry fuel d (idom b)

/-- Strict dominance executable check: `d ≠ b` and `domCheck idom entry fuel d b`. -/
def strictDomCheck (idom : IdomTable) (entry : BlockId) (fuel : Nat) (d b : BlockId) : Bool :=
  (d != b) && domCheck idom entry fuel d b

/-- Soundness of `domCheck` with respect to `DomChain`. -/
theorem domCheck_implies_domChain {idom : IdomTable} {entry : BlockId} :
    ∀ fuel d b, domCheck idom entry fuel d b = true → DomChain idom entry d b := by
  intro fuel
  induction fuel with
  | zero =>
    intro d b h
    simp [domCheck] at h
    subst h
    exact DomChain.refl d
  | succ k ih =>
    intro d b h
    unfold domCheck at h
    by_cases hdb : d = b
    · subst hdb; exact DomChain.refl d
    · have hdb_beq : (d == b) = false := beq_false_of_ne hdb
      rw [hdb_beq] at h
      simp at h
      exact DomChain.step h.1 (ih d (idom b) h.2)

/-- Local immediate-dominator edge soundness: for every CFG edge `u → v` with `v ≠ entry`,
    `idom v` is a dominator-tree ancestor of `u`. -/
def IdomEdgeSound (cfg : Cfg) (idom : IdomTable) : Prop :=
  ∀ u v, cfg.hasEdge u v → v ≠ cfg.entry → DomChain idom cfg.entry (idom v) u

/-- Fundamental Dominator-Tree Soundness: any `DomChain` ancestor under an edge-sound
    `idom` table is a true semantic dominator across all execution paths. -/
theorem domChain_implies_semDom {cfg : Cfg} {idom : IdomTable}
    (hsound : IdomEdgeSound cfg idom) {d b : BlockId}
    (hdc : DomChain idom cfg.entry d b) : SemDom cfg d b := by
  intro p hp
  induction hp generalizing d with
  | start =>
    cases hdc with
    | refl => exact List.Mem.head _
    | step hne _ => exact (hne rfl).elim
  | @step u v p_u hpu hedge ih =>
    cases hdc with
    | refl => exact List.Mem.head _
    | step hne hparent =>
      have hEdgeDom : DomChain idom cfg.entry (idom v) u := hsound u v hedge hne
      have hdu : DomChain idom cfg.entry d u := hparent.trans hEdgeDom
      exact List.Mem.tail _ (ih hdu)

/-- Executable `domCheck` soundness: `domCheck = true` implies `SemDom`. -/
theorem domCheck_implies_semDom {cfg : Cfg} {idom : IdomTable}
    (hsound : IdomEdgeSound cfg idom) {fuel : Nat} {d b : BlockId}
    (hchk : domCheck idom cfg.entry fuel d b = true) : SemDom cfg d b :=
  domChain_implies_semDom hsound (domCheck_implies_domChain fuel d b hchk)

/-- Executable `strictDomCheck` soundness: `strictDomCheck = true` implies `StrictDom`. -/
theorem strictDomCheck_implies_strictDom {cfg : Cfg} {idom : IdomTable}
    (hsound : IdomEdgeSound cfg idom) {fuel : Nat} {d b : BlockId}
    (hchk : strictDomCheck idom cfg.entry fuel d b = true) : StrictDom cfg d b := by
  unfold strictDomCheck at hchk
  simp [Bool.and_eq_true] at hchk
  exact ⟨domCheck_implies_semDom hsound hchk.2, hchk.1⟩

/-! ## 3. Khronos SPIR-V Section 2.11 Structured Control-Flow Invariants -/

/-- Rule V1: Merge instruction must be paired with a legal SPIR-V terminator. -/
def validMergeTermPair (m : MergeInst) (t : Terminator) : Bool :=
  match m, t with
  | .none, _ => true
  | .selectionMerge _, .branchConditional _ _ _ => true
  | .selectionMerge _, .switch _ _ _ => true
  | .selectionMerge _, _ => false
  | .loopMerge _ _, .branch _ => true
  | .loopMerge _ _, .branchConditional _ _ _ => true
  | .loopMerge _ _, _ => false

/-- Rule V2: Merge block must be distinct from its header (and from continue target for loops). -/
def validMergeDistinct (blk : Block) : Bool :=
  match blk.merge with
  | .none => true
  | .selectionMerge m => m != blk.id
  | .loopMerge m c => (m != blk.id) && (m != c)

/-- Semantic SPIR-V structured CFG validity specification (Rules V1-V6). -/
structure ValidStructuredCfg (cfg : Cfg) : Prop where
  /-- V1: Every block's merge instruction pairs legally with its terminator. -/
  mergeTermPair : ∀ blk, blk ∈ cfg.blocks → validMergeTermPair blk.merge blk.term = true
  /-- V2: Every merge block is distinct from its header (and from its continue target). -/
  mergeDistinct : ∀ blk, blk ∈ cfg.blocks → validMergeDistinct blk = true
  /-- V3a: Every header strictly dominates its declared merge block. -/
  headerStrictDomMerge : ∀ blk m, blk ∈ cfg.blocks → blk.merge.mergeTarget? = some m →
      StrictDom cfg blk.id m
  /-- V3b: Every loop header dominates its declared continue target. -/
  loopHeaderDomContinue : ∀ blk m c, blk ∈ cfg.blocks → blk.merge = .loopMerge m c →
      SemDom cfg blk.id c
  /-- V4: Unique merge-block ownership — no two distinct headers declare the same merge block. -/
  uniqueMergeOwner : ∀ b1 b2 m, b1 ∈ cfg.blocks → b2 ∈ cfg.blocks →
      b1.merge.mergeTarget? = some m → b2.merge.mergeTarget? = some m → b1.id = b2.id
  /-- V5: Every back-edge `u → h` (where `h` dominates `u`) targets an `OpLoopMerge m c` header
      and originates from a block `u` dominated by `c` (inside the continue construct). -/
  backedgeStructured : ∀ u h, cfg.hasEdge u h → SemDom cfg h u →
      ∃ hblk m c, cfg.getBlock h = some hblk ∧ hblk.merge = .loopMerge m c ∧ SemDom cfg c u
  /-- V6: Structured nesting — if header `b2` is strictly inside `b1`'s construct
      (`StrictDom b1 b2` and `¬ SemDom m1 b2`), then `b1` strictly dominates `b2`'s merge `m2`. -/
  nestedMergeDom : ∀ b1 b2 m1 m2, b1 ∈ cfg.blocks → b2 ∈ cfg.blocks →
      b1.merge.mergeTarget? = some m1 → b2.merge.mergeTarget? = some m2 →
      StrictDom cfg b1.id b2.id → ¬ SemDom cfg m1 b2.id → StrictDom cfg b1.id m2

/-- Consequence of V3a: every execution path to a merge block visits its header strictly earlier. -/
theorem merge_block_entry_requires_header {cfg : Cfg} (hval : ValidStructuredCfg cfg)
    {hblk : Block} {m : BlockId} {p : List BlockId}
    (hmem : hblk ∈ cfg.blocks) (hm : hblk.merge.mergeTarget? = some m) (hp : Path cfg m p) :
    ∃ p_pre, Path cfg hblk.id p_pre ∧ p_pre.length < p.length ∧ ∀ x, x ∈ p_pre → x ∈ p :=
  strictDom_path_precedes (hval.headerStrictDomMerge hblk m hmem hm) hp

/-- Consequence of V3b + V5: along any execution path reaching the source `u` of a back-edge
    `u → h`, the path must visit BOTH the loop header `h` and the continue target `c`. -/
theorem backedge_path_visits_header_and_continue {cfg : Cfg} (hval : ValidStructuredCfg cfg)
    {u h : BlockId} {p : List BlockId}
    (hedge : cfg.hasEdge u h) (hdom : SemDom cfg h u) (hp : Path cfg u p) :
    ∃ hblk m c, cfg.getBlock h = some hblk ∧ hblk.merge = .loopMerge m c ∧
      h ∈ p ∧ c ∈ p := by
  rcases hval.backedgeStructured u h hedge hdom with ⟨hblk, m, c, hget, hloop, hcdom⟩
  exact ⟨hblk, m, c, hget, hloop, hdom p hp, hcdom p hp⟩

/-- Consequence of V4 + V6: nested constructs strictly inside an outer construct cannot share
    the outer construct's merge block, and their merge block is strictly dominated by the outer header. -/
theorem nested_merge_distinct_and_dominated {cfg : Cfg} (hval : ValidStructuredCfg cfg)
    {b1 b2 : Block} {m1 m2 : BlockId}
    (hb1 : b1 ∈ cfg.blocks) (hb2 : b2 ∈ cfg.blocks)
    (hm1 : b1.merge.mergeTarget? = some m1) (hm2 : b2.merge.mergeTarget? = some m2)
    (hstrict : StrictDom cfg b1.id b2.id) (hnotpast : ¬ SemDom cfg m1 b2.id) :
    StrictDom cfg b1.id m2 ∧ m1 ≠ m2 := by
  refine ⟨hval.nestedMergeDom b1 b2 m1 m2 hb1 hb2 hm1 hm2 hstrict hnotpast, ?_⟩
  intro heq
  subst heq
  have hid := hval.uniqueMergeOwner b1 b2 m1 hb1 hb2 hm1 hm2
  exact hstrict.2 hid

/-! ## 4. SSA Def-Before-Use Preservation Across Structured Merge Blocks -/

/-- SSA value definition site: `x` is defined in block `b` (either via `defs` or `phis`). -/
def DefinesSsa (blk : Block) (x : SsaId) : Prop :=
  x ∈ blk.defs ∨ ∃ phi, phi ∈ blk.phis ∧ phi.dst = x

/-- An SSA value `x` is initialized along an execution path `p` iff some block in `p` defines `x`. -/
def InitializedOnPath (cfg : Cfg) (x : SsaId) (p : List BlockId) : Prop :=
  ∃ d blk, d ∈ p ∧ cfg.getBlock d = some blk ∧ DefinesSsa blk x

/-- SSA Dominance Soundness: if block `d` defines `x` and `d` dominates `b`, then `x` is
    guaranteed initialized on EVERY entry-rooted execution path reaching `b`. -/
theorem ssa_dom_implies_initialized {cfg : Cfg} {d b : BlockId} {blk : Block} {x : SsaId}
    (hget : cfg.getBlock d = some blk) (hdef : DefinesSsa blk x)
    (hdom : SemDom cfg d b) :
    ∀ p, Path cfg b p → InitializedOnPath cfg x p :=
  fun p hp => ⟨d, blk, hdom p hp, hget, hdef⟩

/-- Structured Header-to-Merge SSA Preservation: any SSA value defined in a selection or loop
    header `h` is guaranteed initialized on every execution path reaching its merge block `m`. -/
theorem header_def_initialized_at_merge {cfg : Cfg} (hval : ValidStructuredCfg cfg)
    {hblk : Block} {m : BlockId} {x : SsaId}
    (hget : cfg.getBlock hblk.id = some hblk) (hmem : hblk ∈ cfg.blocks)
    (hm : hblk.merge.mergeTarget? = some m) (hdef : DefinesSsa hblk x) :
    ∀ p, Path cfg m p → InitializedOnPath cfg x p :=
  ssa_dom_implies_initialized hget hdef (hval.headerStrictDomMerge hblk m hmem hm).1

/-- `OpPhi` Predecessor-Edge Initialization Soundness: if an incoming operand `(val, pred)` of an
    `OpPhi` in block `m` is defined in a block `d` dominating `pred`, then whenever execution
    arrives at `m` via edge `pred → m`, `val` is guaranteed initialized on the predecessor path. -/
theorem phi_incoming_edge_sound {cfg : Cfg} {d pred m : BlockId} {dblk : Block} {val : SsaId}
    (hget : cfg.getBlock d = some dblk) (hdef : DefinesSsa dblk val)
    (hdom : SemDom cfg d pred)
    {p_pred : List BlockId} (hp : Path cfg pred p_pred) (_hedge : cfg.hasEdge pred m) :
    InitializedOnPath cfg val p_pred ∧ InitializedOnPath cfg val (m :: p_pred) := by
  have hd : d ∈ p_pred := hdom p_pred hp
  exact ⟨⟨d, dblk, hd, hget, hdef⟩, ⟨d, dblk, List.Mem.tail _ hd, hget, hdef⟩⟩

/-! ## 5. Executable Decidable Validator & Master Soundness Theorem -/

/-- Check that no two blocks in `blocks` share the same `BlockId`. -/
def hasUniqueBlockIds : List Block → Bool
  | [] => true
  | b :: bs => !(bs.any (fun b' => b'.id == b.id)) && hasUniqueBlockIds bs

/-- Lemma: `hasUniqueBlockIds` implies `getBlock` returns the exact block for any member. -/
private theorem find_eq_some_of_unique_ids :
    ∀ (bs : List Block) (b : Block),
      hasUniqueBlockIds bs = true → b ∈ bs →
      bs.find? (fun blk => blk.id == b.id) = some b := by
  intro bs
  induction bs with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    intro b huniq hmem
    unfold hasUniqueBlockIds at huniq
    simp [Bool.and_eq_true] at huniq
    rcases huniq with ⟨hnotany, htl⟩
    cases hmem with
    | head =>
      simp [List.find?]
    | tail _ hmem_tl =>
      have hne : (hd.id == b.id) = false := by
        cases hEq : (hd.id == b.id) with
        | false => rfl
        | true =>
          have hid : hd.id = b.id := beq_iff_eq.mp hEq
          exact ((hnotany b hmem_tl) hid.symm).elim
      simp [List.find?, hne]
      exact ih b htl hmem_tl

/-- Lemma: if `List.find?` succeeds, the returned element is a member of the list with matching ID. -/
private theorem mem_and_id_of_find_some {bs : List Block} {id : BlockId} {blk : Block}
    (h : bs.find? (fun b => b.id == id) = some blk) :
    blk ∈ bs ∧ blk.id = id := by
  induction bs with
  | nil => simp [List.find?] at h
  | cons hd tl ih =>
    simp [List.find?] at h
    cases hEq : (hd.id == id) with
    | true =>
      rw [hEq] at h
      simp at h
      subst h
      exact ⟨List.Mem.head _, beq_iff_eq.mp hEq⟩
    | false =>
      rw [hEq] at h
      simp at h
      rcases ih h with ⟨hmem, hid⟩
      exact ⟨List.Mem.tail _ hmem, hid⟩

/-- Check Rule V1 + V2 across all blocks. -/
def checkMergeRulesLocal (cfg : Cfg) : Bool :=
  cfg.blocks.all (fun blk => validMergeTermPair blk.merge blk.term && validMergeDistinct blk)

/-- Check `IdomEdgeSound` across all edges in `cfg`. -/
def checkIdomEdges (cfg : Cfg) (idom : IdomTable) (fuel : Nat) : Bool :=
  cfg.blocks.all (fun blk =>
    blk.term.succs.all (fun v =>
      (v == cfg.entry) || domCheck idom cfg.entry fuel (idom v) blk.id))

/-- Check Rule V3: header strictly dominates merge, and loop header dominates continue target. -/
def checkHeaderDominance (cfg : Cfg) (idom : IdomTable) (fuel : Nat) : Bool :=
  cfg.blocks.all (fun blk =>
    match blk.merge with
    | .none => true
    | .selectionMerge m => strictDomCheck idom cfg.entry fuel blk.id m
    | .loopMerge m c =>
      strictDomCheck idom cfg.entry fuel blk.id m && domCheck idom cfg.entry fuel blk.id c)

/-- Check Rule V4: no two distinct blocks declare the same merge block. -/
def checkUniqueMergeOwners (cfg : Cfg) : Bool :=
  cfg.blocks.all (fun b1 =>
    match b1.merge.mergeTarget? with
    | Option.none => true
    | some m1 =>
      cfg.blocks.all (fun b2 =>
        match b2.merge.mergeTarget? with
        | Option.none => true
        | some m2 => (m1 != m2) || (b1.id == b2.id)))

/-- Executable path validator for spanning-tree non-dominance witness paths. -/
def isValidPath (cfg : Cfg) : BlockId → List BlockId → Bool
  | b, [x] => (b == cfg.entry) && (x == cfg.entry)
  | b, x :: y :: rest =>
    (b == x) &&
    (match cfg.getBlock y with
     | some yblk => yblk.term.succs.contains x
     | Option.none => false) &&
    isValidPath cfg y (y :: rest)
  | _, [] => false

/-- Soundness of executable `isValidPath`: `isValidPath = true` implies `Path cfg b p`. -/
theorem isValidPath_implies_path {cfg : Cfg} :
    ∀ p b, isValidPath cfg b p = true → Path cfg b p := by
  intro p
  induction p with
  | nil => intro b h; simp [isValidPath] at h
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro b h
      simp [isValidPath] at h
      rcases h with ⟨hbe, hxe⟩
      subst hbe; subst hxe
      exact Path.start
    | cons y tl =>
      intro b h
      unfold isValidPath at h
      simp [Bool.and_eq_true] at h
      rcases h with ⟨⟨hbx, hedge_b⟩, hrest⟩
      subst hbx
      have hpy : Path cfg y (y :: tl) := ih y hrest
      cases hget : cfg.getBlock y with
      | none =>
        rw [hget] at hedge_b
        cases hedge_b
      | some yblk =>
        rw [hget] at hedge_b
        have hmem : b ∈ yblk.term.succs := List.contains_iff_mem.mp hedge_b
        exact Path.step hpy ⟨yblk, hget, hmem⟩

/-- A spanning-tree witness table `wpath : BlockId → List BlockId` certifies `¬ SemDom cfg v u`
    whenever `isValidPath cfg u (wpath u) = true` and `!(wpath u).contains v`. -/
def certifiesNotDom (cfg : Cfg) (wpath : BlockId → List BlockId) (v u : BlockId) : Bool :=
  isValidPath cfg u (wpath u) && !((wpath u).contains v)

/-- Soundness of `certifiesNotDom`: produces a genuine semantic non-dominance proof. -/
theorem certifiesNotDom_implies_not_semDom {cfg : Cfg} {wpath : BlockId → List BlockId}
    {v u : BlockId} (h : certifiesNotDom cfg wpath v u = true) : ¬ SemDom cfg v u := by
  unfold certifiesNotDom at h
  simp [Bool.and_eq_true] at h
  rcases h with ⟨hvp, hnotmem⟩
  intro hdom
  exact hnotmem (hdom (wpath u) (isValidPath_implies_path (wpath u) u hvp))

/-- Check Rule V5 across all edges: every edge `u → v` is either certified non-back-edge
    (`certifiesNotDom cfg wpath v u = true`) OR targets an `OpLoopMerge m c` block with
    `domCheck idom entry fuel c u = true`. -/
def checkBackedges (cfg : Cfg) (idom : IdomTable) (wpath : BlockId → List BlockId)
    (fuel : Nat) : Bool :=
  cfg.blocks.all (fun ublk =>
    ublk.term.succs.all (fun v =>
      certifiesNotDom cfg wpath v ublk.id ||
      match cfg.getBlock v with
      | some vblk =>
        match vblk.merge with
        | .loopMerge _ c => domCheck idom cfg.entry fuel c ublk.id
        | _ => false
      | Option.none => false))

/-- Check Rule V6: for every pair of header blocks `b1, b2` with merges `m1, m2`, either
    `b1` does not strictly dominate `b2` (certified by `b1 = b2` or `certifiesNotDom b1 b2`),
    or `m1` dominates `b2` (`domCheck ... m1 b2`), or `b1` strictly dominates `m2`. -/
def checkNestedMergeDom (cfg : Cfg) (idom : IdomTable) (wpath : BlockId → List BlockId)
    (fuel : Nat) : Bool :=
  cfg.blocks.all (fun b1 =>
    match b1.merge.mergeTarget? with
    | Option.none => true
    | some m1 =>
      cfg.blocks.all (fun b2 =>
        match b2.merge.mergeTarget? with
        | Option.none => true
        | some m2 =>
          (b1.id == b2.id) ||
          certifiesNotDom cfg wpath b1.id b2.id ||
          domCheck idom cfg.entry fuel m1 b2.id ||
          strictDomCheck idom cfg.entry fuel b1.id m2))

/-- Full executable zero-trust SPIR-V structured CFG validator. -/
def validateStructuredCfg (cfg : Cfg) (idom : IdomTable) (wpath : BlockId → List BlockId)
    (fuel : Nat) : Bool :=
  hasUniqueBlockIds cfg.blocks &&
  checkMergeRulesLocal cfg &&
  checkIdomEdges cfg idom fuel &&
  checkHeaderDominance cfg idom fuel &&
  checkUniqueMergeOwners cfg &&
  checkBackedges cfg idom wpath fuel &&
  checkNestedMergeDom cfg idom wpath fuel

/-- Helper: `checkIdomEdges = true` implies `IdomEdgeSound`. -/
theorem checkIdomEdges_sound {cfg : Cfg} {idom : IdomTable} {fuel : Nat}
    (h : checkIdomEdges cfg idom fuel = true) : IdomEdgeSound cfg idom := by
  intro u v ⟨blk, hget, hsucc⟩ hne
  rcases mem_and_id_of_find_some hget with ⟨hmem, hid⟩
  unfold checkIdomEdges at h
  have hblk := (List.all_eq_true.mp h) blk hmem
  have hv := (List.all_eq_true.mp hblk) v hsucc
  simp [Bool.or_eq_true] at hv
  cases hv with
  | inl heq => exact (hne heq).elim
  | inr hdom =>
    rw [hid] at hdom
    exact domCheck_implies_domChain fuel (idom v) u hdom

/-- Master Soundness Theorem: if the executable validator `validateStructuredCfg` accepts a
    SPIR-V CFG with its immediate-dominator table and spanning-tree witness paths, then:
    1. `IdomEdgeSound cfg idom` holds and `domCheck` is sound for semantic dominance;
    2. `ValidStructuredCfg cfg` holds in full (Rules V1-V6);
    3. Every merge block is strictly preceded by its header on all entry-rooted paths;
    4. Every SSA value defined in a header is guaranteed initialized at its merge block. -/
theorem spirv_structured_cfg_validator_sound
    (cfg : Cfg) (idom : IdomTable) (wpath : BlockId → List BlockId) (fuel : Nat)
    (hvalid : validateStructuredCfg cfg idom wpath fuel = true) :
    IdomEdgeSound cfg idom ∧
    ValidStructuredCfg cfg ∧
    (∀ hblk m p, hblk ∈ cfg.blocks → hblk.merge.mergeTarget? = some m → Path cfg m p →
      ∃ p_pre, Path cfg hblk.id p_pre ∧ p_pre.length < p.length ∧ ∀ x, x ∈ p_pre → x ∈ p) ∧
    (∀ hblk m x p, hblk ∈ cfg.blocks → hblk.merge.mergeTarget? = some m →
      DefinesSsa hblk x → Path cfg m p → InitializedOnPath cfg x p) := by
  unfold validateStructuredCfg at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨huniq, hlocal⟩, hidom⟩, hhdom⟩, huniqM⟩, hback⟩, hnest⟩
  have hEdgeSound : IdomEdgeSound cfg idom := checkIdomEdges_sound hidom
  have hVal : ValidStructuredCfg cfg := {
    mergeTermPair := by
      intro blk hmem
      have hb := (List.all_eq_true.mp hlocal) blk hmem
      simp [Bool.and_eq_true] at hb
      exact hb.1
    mergeDistinct := by
      intro blk hmem
      have hb := (List.all_eq_true.mp hlocal) blk hmem
      simp [Bool.and_eq_true] at hb
      exact hb.2
    headerStrictDomMerge := by
      intro blk m hmem hm
      have hb := (List.all_eq_true.mp hhdom) blk hmem
      cases hmg : blk.merge with
      | none => rw [hmg] at hm; cases hm
      | selectionMerge m' =>
        rw [hmg] at hm hb
        simp [MergeInst.mergeTarget?] at hm
        subst hm
        exact strictDomCheck_implies_strictDom hEdgeSound hb
      | loopMerge m' c' =>
        rw [hmg] at hm hb
        simp [MergeInst.mergeTarget?] at hm
        subst hm
        simp [Bool.and_eq_true] at hb
        exact strictDomCheck_implies_strictDom hEdgeSound hb.1
    loopHeaderDomContinue := by
      intro blk m c hmem hloop
      have hb := (List.all_eq_true.mp hhdom) blk hmem
      rw [hloop] at hb
      simp [Bool.and_eq_true] at hb
      exact domCheck_implies_semDom hEdgeSound hb.2
    uniqueMergeOwner := by
      intro b1 b2 m hb1 hb2 hm1 hm2
      have h1 := (List.all_eq_true.mp huniqM) b1 hb1
      rw [hm1] at h1
      have h2 := (List.all_eq_true.mp h1) b2 hb2
      rw [hm2] at h2
      simp at h2
      exact h2
    backedgeStructured := by
      intro u h ⟨ublk, hget_u, hsucc⟩ hdom
      rcases mem_and_id_of_find_some hget_u with ⟨hmem_u, hid_u⟩
      have hu := (List.all_eq_true.mp hback) ublk hmem_u
      have hv := (List.all_eq_true.mp hu) h hsucc
      simp [Bool.or_eq_true] at hv
      cases hv with
      | inl hnotdom =>
        rw [hid_u] at hnotdom
        exact (certifiesNotDom_implies_not_semDom hnotdom hdom).elim
      | inr hloopchk =>
        cases hget_h : cfg.getBlock h with
        | none =>
          rw [hget_h] at hloopchk
          cases hloopchk
        | some hblk =>
          rw [hget_h] at hloopchk
          dsimp only at hloopchk
          cases hmg : hblk.merge with
          | none => rw [hmg] at hloopchk; cases hloopchk
          | selectionMerge _ => rw [hmg] at hloopchk; cases hloopchk
          | loopMerge m c =>
            rw [hmg] at hloopchk
            rw [hid_u] at hloopchk
            exact ⟨hblk, m, c, rfl, hmg, domCheck_implies_semDom hEdgeSound hloopchk⟩
    nestedMergeDom := by
      intro b1 b2 m1 m2 hb1 hb2 hm1 hm2 hstrict hnotpast
      have h1 := (List.all_eq_true.mp hnest) b1 hb1
      rw [hm1] at h1
      have h2 := (List.all_eq_true.mp h1) b2 hb2
      rw [hm2] at h2
      simp [Bool.or_eq_true] at h2
      rcases h2 with ((heq | hnotdom12) | hm1dom2) | hdom1m2
      · exact (hstrict.2 heq).elim
      · exact (certifiesNotDom_implies_not_semDom hnotdom12 hstrict.1).elim
      · exact (hnotpast (domCheck_implies_semDom hEdgeSound hm1dom2)).elim
      · exact strictDomCheck_implies_strictDom hEdgeSound hdom1m2
  }
  refine ⟨hEdgeSound, hVal, ?_, ?_⟩
  · intro hblk m p hmem hm hp
    exact merge_block_entry_requires_header hVal hmem hm hp
  · intro hblk m x p hmem hm hdef hp
    have hget : cfg.getBlock hblk.id = some hblk :=
      find_eq_some_of_unique_ids cfg.blocks hblk huniq hmem
    exact header_def_initialized_at_merge hVal hget hmem hm hdef p hp

/-! ## 6. Concrete Positive Witnesses & Negative-Control Refutation Theorems -/

/-- Positive Witness 1: Structured diamond `OpSelectionMerge` (0 -> {1, 2} -> 3) with `OpPhi`. -/
def diamondCfg : Cfg := {
  entry := 0
  blocks := [
    { id := 0, phis := [], defs := [10, 11], uses := [],
      merge := .selectionMerge 3, term := .branchConditional 10 1 2 },
    { id := 1, phis := [], defs := [12], uses := [11],
      merge := .none, term := .branch 3 },
    { id := 2, phis := [], defs := [13], uses := [11],
      merge := .none, term := .branch 3 },
    { id := 3, phis := [{ dst := 14, incomings := [(12, 1), (13, 2)] }],
      defs := [], uses := [11, 14], merge := .none, term := .ret }
  ]
}

def diamondIdom : IdomTable
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | _ => 0

def diamondWPath : BlockId → List BlockId
  | 0 => [0]
  | 1 => [1, 0]
  | 2 => [2, 0]
  | 3 => [3, 1, 0]
  | _ => []

theorem witness1_diamond_selection_valid :
    validateStructuredCfg diamondCfg diamondIdom diamondWPath 4 = true := by
  decide

theorem witness1_diamond_header_def_initialized_at_merge :
    ∀ p, Path diamondCfg 3 p → InitializedOnPath diamondCfg 11 p := by
  have h := spirv_structured_cfg_validator_sound diamondCfg diamondIdom diamondWPath 4
    witness1_diamond_selection_valid
  intro p hp
  exact h.2.2.2
    { id := 0, phis := [], defs := [10, 11], uses := [],
      merge := .selectionMerge 3, term := .branchConditional 10 1 2 }
    3 11 p (by decide) rfl (Or.inl (by decide)) hp

/-- Positive Witness 2: Structured `OpLoopMerge` with preheader (0), loop header (1),
    body with early break (2), continue block (3 -> 1), and merge block (4). -/
def structuredLoopCfg : Cfg := {
  entry := 0
  blocks := [
    { id := 0, phis := [], defs := [1], uses := [],
      merge := .none, term := .branch 1 },
    { id := 1, phis := [{ dst := 2, incomings := [(1, 0), (4, 3)] }],
      defs := [3], uses := [2],
      merge := .loopMerge 4 3, term := .branchConditional 3 2 4 },
    { id := 2, phis := [], defs := [5], uses := [2],
      merge := .selectionMerge 3, term := .branchConditional 5 3 4 },
    { id := 3, phis := [], defs := [4], uses := [2],
      merge := .none, term := .branch 1 },
    { id := 4, phis := [], defs := [], uses := [2],
      merge := .none, term := .ret }
  ]
}

def structuredLoopIdom : IdomTable
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0

def structuredLoopWPath : BlockId → List BlockId
  | 0 => [0]
  | 1 => [1, 0]
  | 2 => [2, 1, 0]
  | 3 => [3, 2, 1, 0]
  | 4 => [4, 1, 0]
  | _ => []

theorem witness2_structured_loop_valid :
    validateStructuredCfg structuredLoopCfg structuredLoopIdom structuredLoopWPath 5 = true := by
  decide

theorem witness2_loop_backedge_visits_header_and_continue :
    ∀ p, Path structuredLoopCfg 3 p → 1 ∈ p ∧ 3 ∈ p := by
  have h := spirv_structured_cfg_validator_sound structuredLoopCfg structuredLoopIdom
    structuredLoopWPath 5 witness2_structured_loop_valid
  intro p hp
  have hdom13 : SemDom structuredLoopCfg 1 3 :=
    domCheck_implies_semDom h.1 (by decide : domCheck structuredLoopIdom 0 5 1 3 = true)
  have hedge : structuredLoopCfg.hasEdge 3 1 :=
    ⟨{ id := 3, phis := [], defs := [4], uses := [2], merge := .none, term := .branch 1 },
      by decide, by decide⟩
  rcases backedge_path_visits_header_and_continue h.2.1 hedge hdom13 hp with
    ⟨_, _, _, _, _, h1, _⟩
  exact ⟨h1, hp.mem_self⟩

/-! ### Negative-Control Counterexample / Refutation Theorems (CE1 - CE6) -/

/-- CE1 (Rule V3 Violation — Merge Block Not Dominated by Header):
    Entry 0 branches to header 1 OR directly to merge block 3, bypassing header 1.
    Header 1 declares `OpSelectionMerge 3`, which is semantically invalid because
    path `[3, 0]` reaches 3 without visiting 1. -/
def ce1Blk0 : Block :=
  { id := 0, phis := [], defs := [1], uses := [],
    merge := .none, term := .branchConditional 1 1 3 }

def ce1Blk1 : Block :=
  { id := 1, phis := [], defs := [2], uses := [],
    merge := .selectionMerge 3, term := .branchConditional 2 2 3 }

def ce1Cfg : Cfg := {
  entry := 0
  blocks := [
    ce1Blk0,
    ce1Blk1,
    { id := 2, phis := [], defs := [], uses := [], merge := .none, term := .branch 3 },
    { id := 3, phis := [], defs := [], uses := [], merge := .none, term := .ret }
  ]
}

theorem ce1_merge_not_dominated_semantic_refutation :
    ¬ SemDom ce1Cfg 1 3 ∧ ¬ ValidStructuredCfg ce1Cfg := by
  have hp3 : Path ce1Cfg 3 [3, 0] :=
    Path.step Path.start ⟨ce1Blk0, by decide, by decide⟩
  have hnotdom : ¬ SemDom ce1Cfg 1 3 := by
    intro hdom
    have hmem : (1 : BlockId) ∈ [3, 0] := hdom [3, 0] hp3
    cases hmem with
    | tail _ h => cases h with | tail _ h' => cases h'
  refine ⟨hnotdom, ?_⟩
  intro hval
  have hsd := hval.headerStrictDomMerge ce1Blk1 3 (by decide) rfl
  exact hnotdom hsd.1

theorem ce1_validator_rejects_for_any_idom_and_wpath (idom : IdomTable)
    (wpath : BlockId → List BlockId) (fuel : Nat) :
    validateStructuredCfg ce1Cfg idom wpath fuel = false := by
  cases hv : validateStructuredCfg ce1Cfg idom wpath fuel with
  | false => rfl
  | true =>
    exfalso
    exact ce1_merge_not_dominated_semantic_refutation.2
      (spirv_structured_cfg_validator_sound ce1Cfg idom wpath fuel hv).2.1

/-- CE2 (Rule V4 Violation — Shared Merge Block Across Distinct Headers):
    Two distinct selection headers 1 and 2 both declare `OpSelectionMerge 3`. -/
def ce2Blk1 : Block :=
  { id := 1, phis := [], defs := [2], uses := [],
    merge := .selectionMerge 3, term := .branchConditional 2 3 3 }

def ce2Blk2 : Block :=
  { id := 2, phis := [], defs := [3], uses := [],
    merge := .selectionMerge 3, term := .branchConditional 3 3 3 }

def ce2Cfg : Cfg := {
  entry := 0
  blocks := [
    { id := 0, phis := [], defs := [1], uses := [],
      merge := .none, term := .branchConditional 1 1 2 },
    ce2Blk1,
    ce2Blk2,
    { id := 3, phis := [], defs := [], uses := [], merge := .none, term := .ret }
  ]
}

theorem ce2_shared_merge_block_refutation :
    ¬ ValidStructuredCfg ce2Cfg ∧
    ∀ idom wpath fuel, validateStructuredCfg ce2Cfg idom wpath fuel = false := by
  have hnot : ¬ ValidStructuredCfg ce2Cfg := by
    intro hval
    have hid := hval.uniqueMergeOwner ce2Blk1 ce2Blk2 3 (by decide) (by decide) rfl rfl
    cases hid
  refine ⟨hnot, fun idom wpath fuel => ?_⟩
  cases hv : validateStructuredCfg ce2Cfg idom wpath fuel with
  | false => rfl
  | true =>
    exfalso
    exact hnot (spirv_structured_cfg_validator_sound ce2Cfg idom wpath fuel hv).2.1

/-- CE3 (Rule V1 Violation — `OpSelectionMerge` Paired With Unconditional `OpBranch`):
    Header 0 declares `OpSelectionMerge 1` before an unconditional `OpBranch 1`. -/
def ce3Blk0 : Block :=
  { id := 0, phis := [], defs := [], uses := [],
    merge := .selectionMerge 1, term := .branch 1 }

def ce3Cfg : Cfg := {
  entry := 0
  blocks := [
    ce3Blk0,
    { id := 1, phis := [], defs := [], uses := [], merge := .none, term := .ret }
  ]
}

theorem ce3_selection_merge_branch_terminator_refutation :
    ¬ ValidStructuredCfg ce3Cfg ∧
    ∀ idom wpath fuel, validateStructuredCfg ce3Cfg idom wpath fuel = false := by
  have hnot : ¬ ValidStructuredCfg ce3Cfg := by
    intro hval
    have hp := hval.mergeTermPair ce3Blk0 (by decide)
    cases hp
  refine ⟨hnot, fun idom wpath fuel => ?_⟩
  cases hv : validateStructuredCfg ce3Cfg idom wpath fuel with
  | false => rfl
  | true =>
    exfalso
    exact hnot (spirv_structured_cfg_validator_sound ce3Cfg idom wpath fuel hv).2.1

/-- CE4 (Rule V5 Violation — Back-Edge Into Non-Loop Header):
    Block 1 branches back to entry 0 (`0` dominates `1`), but block 0 has `MergeInst.none`
    instead of `OpLoopMerge`. -/
def ce4Blk0 : Block :=
  { id := 0, phis := [], defs := [1], uses := [],
    merge := .none, term := .branchConditional 1 1 2 }

def ce4Blk1 : Block :=
  { id := 1, phis := [], defs := [], uses := [], merge := .none, term := .branch 0 }

def ce4Cfg : Cfg := {
  entry := 0
  blocks := [
    ce4Blk0,
    ce4Blk1,
    { id := 2, phis := [], defs := [], uses := [], merge := .none, term := .ret }
  ]
}

theorem ce4_unstructured_backedge_without_loop_merge_refutation :
    SemDom ce4Cfg 0 1 ∧ ¬ ValidStructuredCfg ce4Cfg ∧
    ∀ idom wpath fuel, validateStructuredCfg ce4Cfg idom wpath fuel = false := by
  have hdom : SemDom ce4Cfg 0 1 := semDom_entry ce4Cfg 1
  have hnot : ¬ ValidStructuredCfg ce4Cfg := by
    intro hval
    have hedge : ce4Cfg.hasEdge 1 0 := ⟨ce4Blk1, by decide, by decide⟩
    rcases hval.backedgeStructured 1 0 hedge hdom with ⟨hblk, m, c, hget, hloop, _⟩
    have hblk0 : hblk = ce4Blk0 := by
      have : ce4Cfg.getBlock 0 = some ce4Blk0 := by decide
      rw [hget] at this
      exact Option.some.inj this
    rw [hblk0] at hloop
    cases hloop
  refine ⟨hdom, hnot, fun idom wpath fuel => ?_⟩
  cases hv : validateStructuredCfg ce4Cfg idom wpath fuel with
  | false => rfl
  | true =>
    exfalso
    exact hnot (spirv_structured_cfg_validator_sound ce4Cfg idom wpath fuel hv).2.1

/-- CE5 (Rule V2 Violation — `OpLoopMerge` With Merge Block Equal to Continue Target):
    Header 0 declares `OpLoopMerge 1 1` (`mergeBlock = continueTarget = 1`). -/
def ce5Blk0 : Block :=
  { id := 0, phis := [], defs := [1], uses := [],
    merge := .loopMerge 1 1, term := .branchConditional 1 1 1 }

def ce5Cfg : Cfg := {
  entry := 0
  blocks := [
    ce5Blk0,
    { id := 1, phis := [], defs := [], uses := [], merge := .none, term := .ret }
  ]
}

theorem ce5_loop_merge_equals_continue_refutation :
    ¬ ValidStructuredCfg ce5Cfg ∧
    ∀ idom wpath fuel, validateStructuredCfg ce5Cfg idom wpath fuel = false := by
  have hnot : ¬ ValidStructuredCfg ce5Cfg := by
    intro hval
    have hd := hval.mergeDistinct ce5Blk0 (by decide)
    cases hd
  refine ⟨hnot, fun idom wpath fuel => ?_⟩
  cases hv : validateStructuredCfg ce5Cfg idom wpath fuel with
  | false => rfl
  | true =>
    exfalso
    exact hnot (spirv_structured_cfg_validator_sound ce5Cfg idom wpath fuel hv).2.1

/-- CE6 (Rule V5 Continue-Construct Violation — Back-Edge From Outside Continue Construct):
    Loop header 0 declares `OpLoopMerge 3 2` (continue target = 2), branches to body 1,
    and body 1 branches directly back to header 0 bypassing continue target 2!
    Path `[1, 0]` reaches 1 without visiting 2, so `¬ SemDom ce6Cfg 2 1`. -/
def ce6Blk0 : Block :=
  { id := 0, phis := [], defs := [1], uses := [],
    merge := .loopMerge 3 2, term := .branchConditional 1 1 3 }

def ce6Blk1 : Block :=
  { id := 1, phis := [], defs := [2], uses := [],
    merge := .none, term := .branchConditional 2 0 2 }

def ce6Cfg : Cfg := {
  entry := 0
  blocks := [
    ce6Blk0,
    ce6Blk1,
    { id := 2, phis := [], defs := [], uses := [], merge := .none, term := .branch 0 },
    { id := 3, phis := [], defs := [], uses := [], merge := .none, term := .ret }
  ]
}

theorem ce6_backedge_outside_continue_construct_refutation :
    ¬ SemDom ce6Cfg 2 1 ∧ ¬ ValidStructuredCfg ce6Cfg ∧
    ∀ idom wpath fuel, validateStructuredCfg ce6Cfg idom wpath fuel = false := by
  have hp1 : Path ce6Cfg 1 [1, 0] :=
    Path.step Path.start ⟨ce6Blk0, by decide, by decide⟩
  have hnotdom : ¬ SemDom ce6Cfg 2 1 := by
    intro hdom
    have hmem : (2 : BlockId) ∈ [1, 0] := hdom [1, 0] hp1
    cases hmem with
    | tail _ h => cases h with | tail _ h' => cases h'
  have hnot : ¬ ValidStructuredCfg ce6Cfg := by
    intro hval
    have hedge : ce6Cfg.hasEdge 1 0 := ⟨ce6Blk1, by decide, by decide⟩
    rcases hval.backedgeStructured 1 0 hedge (semDom_entry ce6Cfg 1) with
      ⟨hblk, m, c, hget, hloop, hcdom⟩
    have hblk0 : hblk = ce6Blk0 := by
      have : ce6Cfg.getBlock 0 = some ce6Blk0 := by decide
      rw [hget] at this
      exact Option.some.inj this
    rw [hblk0] at hloop
    injection hloop with _ hc
    subst hc
    exact hnotdom hcdom
  refine ⟨hnotdom, hnot, fun idom wpath fuel => ?_⟩
  cases hv : validateStructuredCfg ce6Cfg idom wpath fuel with
  | false => rfl
  | true =>
    exfalso
    exact hnot (spirv_structured_cfg_validator_sound ce6Cfg idom wpath fuel hv).2.1

/-! ## 7. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.SpirvStructuredCfgMergeBlockSound.semDom_antisymm' depends on axioms: [propext] -/
#guard_msgs in #print axioms semDom_antisymm

/-- info: 'ZedVerify.SpirvStructuredCfgMergeBlockSound.domChain_implies_semDom' does not depend on any axioms -/
#guard_msgs in #print axioms domChain_implies_semDom

/-- info: 'ZedVerify.SpirvStructuredCfgMergeBlockSound.header_def_initialized_at_merge' depends on axioms: [propext] -/
#guard_msgs in #print axioms header_def_initialized_at_merge

/--
info: 'ZedVerify.SpirvStructuredCfgMergeBlockSound.spirv_structured_cfg_validator_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms spirv_structured_cfg_validator_sound

/--
info: 'ZedVerify.SpirvStructuredCfgMergeBlockSound.ce1_validator_rejects_for_any_idom_and_wpath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ce1_validator_rejects_for_any_idom_and_wpath

/--
info: 'ZedVerify.SpirvStructuredCfgMergeBlockSound.ce6_backedge_outside_continue_construct_refutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ce6_backedge_outside_continue_construct_refutation

end ZedVerify.SpirvStructuredCfgMergeBlockSound
