/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  G15 MCU SSA Validation Soundness (`zir_to_mcu_validate`):
  Vacuous Dominance for Unreachable Basic Blocks Preserves SSA Soundness on
  All Reachable Execution Paths While Still Rejecting Every Reachable Use-Before-Def.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler, `zed/backend/mcu_full/zir_to_mcu_validate.zed`)
  Module: verify/lean/McuG15UnreachableBlockSsaSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:

    Part 1 — Low-ZIR MCU Instruction Set, Error Codes & Program Representation
      - Exact model of `MCU_VAL_ERR` (`0..=12`), `McuValTy`, `McuOp` (`0..=20`),
        `McuInst`, and `McuProg` matching `zed/backend/mcu_full/zir_to_mcu_validate.zed`.

    Part 2 — CFG Paths, Reachability, Graph-Theoretic Dominance & Vacuous Dominance
      - Inductive CFG paths `CfgPath`, reachability `Reachable`, unreachability `Unreachable`,
        and path-based dominance `GraphDom` / `StrictGraphDom`.
      - Universal theorems: `graphDom_vacuous_of_unreachable`,
        `graphDom_reachable_implies_dom_reachable`, `graphDom_unreachable_cannot_dom_reachable`,
        `graphDom_refl`, `graphDom_trans`, `strictGraphDom_implies_dom_pred`.

    Part 3 — Immediate Dominator Trees (`ValidIdom`), Strict G7 vs. Vacuous G15 Dominance
      - Executable `walkIdom`, `mcuDominatesStrict` (G7), `mcuDominatesG15` (G15),
        `ssaOkStrict`, and `ssaOkG15`.
      - Soundness bridge: `walkIdom_sound`, `mcuDominatesG15_sound`,
        `mcuDominatesG15_eq_strict_on_reachable`, `ssaOkG15_eq_strict_on_reachable`,
        `ssaOkG15_subsumes_strict`, `ssaOkG15_rejects_unreachable_def_for_reachable_use`,
        `ssaOkG15_rejects_reachable_same_block_use_before_def`,
        `ssaOkG15_rejects_non_dominating_reachable_def`.

    Part 4 — Finite-List Pigeonhole & Complete Executable G15/G7 Validator
      - Self-contained finite-list pigeonhole theorem (`nodup_subset_length_eq_mem`) proving
        distinct phi-edge destinations matching the target block's `blockParam` count cover
        every `blockParam` of the target block.
      - Structurally recursive `checkLayoutGo` / `checkLayoutBool`, `checkEdge`, `checkInst`,
        `validateMcuG15`, and `validateMcuStrict`.
      - Universal `checkLayoutBool_sound`, `checkInst_g15_eq_strict_on_reachable`, and
        `validateMcuG15_subsumes_strict`.

    Part 5 — Operational Semantics & Universal Reachable-Path SSA Soundness
      - Small-step operational semantics (`stepState`, `execFuel`) with explicit partial SSA
        register file (`ValEnv := Nat → Option Int`) and explicit `ExecFault`
        (`useBeforeDef`, `badBlock`, `missingPhiDef`, `hostOrUnsupportedOp`).
      - Inductive execution invariant `StateInv` proving `g15_step_preserves_inv`,
        `g15_execFuel_never_faults`, and `g15_unreachable_never_executed`.

    Part 6 — Universal Rejection Theorems for Every Reachable Use-Before-Def & Master Theorem
      - `g15_rejects_reachable_same_block_use_before_def`
      - `g15_rejects_reachable_non_dominated_cross_block_use`
      - `g15_rejects_reachable_use_of_unreachable_def`
      - `g15_rejects_reachable_phi_edge_use_before_def`
      - Unified master theorem `mcu_g15_unreachable_block_ssa_master_sound`.

    Part 7 — Concrete Positive Witnesses & Adversarial Negative-Control Counterexamples
      - 4 positive executable witnesses and 7 adversarial negative-control counterexamples
        verified completely by kernel `decide` and `rfl`.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/McuG15UnreachableBlockSsaSound.lean
-/

namespace ZedVerify.McuG15UnreachableBlockSsaSound

/-! ============================================================================
    PART 1: LOW-ZIR MCU INSTRUCTION SET, ERROR CODES & PROGRAM REPRESENTATION
    ============================================================================ -/

/-- Compact validation error codes matching `MCU_VAL_ERR` (`0..=12`) in
    `zed/backend/mcu_full/zir_to_mcu_validate.zed`. -/
inductive McuValErr where
  | ok | emptyFunc | badShape | badBlock | badOperand | missingTerminator
  | badEdge | duplicatePhiDst | tooManyParams | unsupportedHostCall
  | unsupportedSoftFloatF64 | unsupportedPortIo | unsupportedOp
  deriving DecidableEq, Repr

/-- Numeric error code matching `MCU_VAL_ERR`. -/
def McuValErr.code : McuValErr → Nat
  | .ok => 0 | .emptyFunc => 1 | .badShape => 2 | .badBlock => 3
  | .badOperand => 4 | .missingTerminator => 5 | .badEdge => 6
  | .duplicatePhiDst => 7 | .tooManyParams => 8 | .unsupportedHostCall => 9
  | .unsupportedSoftFloatF64 => 10 | .unsupportedPortIo => 11 | .unsupportedOp => 12

theorem McuValErr.code_injective {a b : McuValErr} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp [McuValErr.code] at h <;> rfl

/-- Value type tag in Low-ZIR MCU IR (`0` = i32, `1` = f64 rejected on MCU, `2` = bool). -/
inductive McuValTy where
  | i32 | f64 | bool
  deriving DecidableEq, Repr

/-- Binary ALU / comparison operation kinds (Low-ZIR ops `3..=12`). -/
inductive BinOpKind where
  | add | sub | mul | bitAnd | bitOr | bitXor | shl | lsr | asr | cmpEq | cmpLt
  deriving DecidableEq, Repr

/-- Low-ZIR MCU instruction operations matching `zir_to_mcu_validate.zed` (`op = 0..=20`). -/
inductive McuOp where
  | constI32 (imm : Int)
  | fnParam (paramIdx : Nat)
  | blockParam
  | binOp (kind : BinOpKind) (a0 a1 : Nat)
  | select (cond tVal fVal : Nat)
  | jmp (tgt : Nat) (edgeArgs : List (Nat × Nat))
  | brIf (cond tBlk fBlk : Nat) (tArgs fArgs : List (Nat × Nat))
  | ret (val : Nat)
  | hostCall | softFloatF64 | portIo | unknownOp
  deriving DecidableEq, Repr

/-- A single Low-ZIR MCU instruction annotated with its owning basic block and value type. -/
structure McuInst where
  blk : Nat
  vty : McuValTy
  op  : McuOp
  deriving DecidableEq, Repr

/-- Mirrors `op_produces_val(op)` (`op >= 0 && op <= 13`) in `zir_to_mcu_validate.zed`. -/
def McuOp.producesVal : McuOp → Bool
  | .constI32 _ | .fnParam _ | .blockParam | .binOp _ _ _ | .select _ _ _ => true
  | _ => false

def McuInst.producesVal (inst : McuInst) : Bool := inst.op.producesVal

/-- Mirrors `op_is_term(op)` (`op == 14 || op == 15 || op == 16`). -/
def McuOp.isTerm : McuOp → Bool
  | .jmp _ _ | .brIf _ _ _ _ _ | .ret _ => true
  | _ => false

def McuInst.isTerm (inst : McuInst) : Bool := inst.op.isTerm

/-- Mirrors `is_p = op == 1 || op == 2` in `mcu_check_layout`. -/
def McuOp.isParam : McuOp → Bool
  | .fnParam _ | .blockParam => true
  | _ => false

def McuInst.isParam (inst : McuInst) : Bool := inst.op.isParam

def McuOp.isBlockParam : McuOp → Bool
  | .blockParam => true
  | _ => false

def McuInst.isBlockParam (inst : McuInst) : Bool := inst.op.isBlockParam

/-- Direct (non-phi-edge) SSA operands read by an instruction. -/
def McuOp.uses : McuOp → List Nat
  | .binOp _ a0 a1  => [a0, a1]
  | .select c t f   => [c, t, f]
  | .brIf c _ _ _ _ => [c]
  | .ret v          => [v]
  | _               => []

def McuInst.uses (inst : McuInst) : List Nat := inst.op.uses

/-- Outgoing CFG successor basic blocks of an instruction (mirrors `mcu_extract_succs`). -/
def McuOp.succs : McuOp → List Nat
  | .jmp tgt _            => [tgt]
  | .brIf _ tBlk fBlk _ _ => [tBlk, fBlk]
  | _                     => []

def McuInst.succs (inst : McuInst) : List Nat := inst.op.succs

/-- Outgoing CFG edges with their `(dst, src)` phi-argument lists. -/
def McuOp.edges : McuOp → List (Nat × List (Nat × Nat))
  | .jmp tgt args           => [(tgt, args)]
  | .brIf _ tBlk fBlk tA fA => [(tBlk, tA), (fBlk, fA)]
  | _                       => []

def McuInst.edges (inst : McuInst) : List (Nat × List (Nat × Nat)) := inst.op.edges

theorem McuOp.term_not_producesVal (op : McuOp) (ht : op.isTerm = true) :
    op.producesVal = false := by cases op <;> simp [McuOp.isTerm, McuOp.producesVal] at ht ⊢

/-- A Low-ZIR MCU function consisting of `numBlocks` basic blocks, parameter cap `maxParams`,
    and flat instruction list `insts`. -/
structure McuProg where
  numBlocks : Nat
  maxParams : Nat
  insts     : List McuInst
  deriving DecidableEq, Repr

/-- Safe block index for instruction `i` (returns `p.numBlocks` sentinel if OOB). -/
def McuProg.blkOf (p : McuProg) (i : Nat) : Nat :=
  match p.insts[i]? with
  | some inst => inst.blk
  | none      => p.numBlocks

theorem lt_length_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => simp [getElem?_neg xs i (Nat.not_lt.mpr hge)] at h

theorem getElem_eq_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) (hi : i < xs.length) : xs[i] = x := by
  have hpos := getElem?_pos xs i hi
  rw [hpos] at h
  injection h

/-! ============================================================================
    PART 2: CFG PATHS, REACHABILITY, GRAPH DOMINANCE & VACUOUS DOMINANCE
    ============================================================================ -/

/-- Direct CFG edge `u → v` induced by a terminator instruction in block `u`. -/
def CfgEdge (p : McuProg) (u v : Nat) : Prop :=
  u < p.numBlocks ∧ v < p.numBlocks ∧
  ∃ i, ∃ hi : i < p.insts.length, (p.insts[i]).blk = u ∧ v ∈ (p.insts[i]).succs

/-- Inductive CFG path from block `u` to block `v` recording all visited blocks
    in execution order (including both endpoints `u` and `v`). -/
inductive CfgPath (p : McuProg) : Nat → Nat → List Nat → Prop where
  | nil {u : Nat} (hu : u < p.numBlocks) : CfgPath p u u [u]
  | cons {u w v : Nat} {rest : List Nat}
      (he : CfgEdge p u w) (hp : CfgPath p w v rest) : CfgPath p u v (u :: rest)

theorem CfgPath.head_mem {p : McuProg} {u v : Nat} {path : List Nat}
    (hp : CfgPath p u v path) : u ∈ path := by cases hp <;> simp

theorem CfgPath.last_mem {p : McuProg} {u v : Nat} {path : List Nat}
    (hp : CfgPath p u v path) : v ∈ path := by
  induction hp with
  | nil _ => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem CfgPath.all_in_bounds {p : McuProg} {u v : Nat} {path : List Nat}
    (hp : CfgPath p u v path) : ∀ b ∈ path, b < p.numBlocks := by
  induction hp with
  | nil hu => intro b hb; simp at hb; omega
  | cons he _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hrest
      · exact he.1
      · exact ih b hrest

theorem CfgPath.end_lt {p : McuProg} {u v : Nat} {path : List Nat}
    (hp : CfgPath p u v path) : v < p.numBlocks :=
  hp.all_in_bounds v hp.last_mem

/-- Extending a CFG path by one outgoing edge at the end (`snoc`). -/
theorem CfgPath.snoc {p : McuProg} {u w v : Nat} {path : List Nat}
    (hp : CfgPath p u w path) (he : CfgEdge p w v) :
    CfgPath p u v (path ++ [v]) := by
  induction hp with
  | nil _ => exact CfgPath.cons he (CfgPath.nil he.2.1)
  | cons he1 _ ih => exact CfgPath.cons he1 (ih he)

/-- Concatenating two CFG paths `u ⇝ w` and `w ⇝ v`. -/
theorem CfgPath.append_tail {p : McuProg} {u w v : Nat} {p1 p2 : List Nat}
    (h1 : CfgPath p u w p1) (h2 : CfgPath p w v p2) :
    ∃ p3, CfgPath p u v p3 ∧ ∀ x, x ∈ p3 ↔ x ∈ p1 ∨ x ∈ p2 := by
  induction h1 with
  | nil _ =>
      refine ⟨p2, h2, fun x => ⟨Or.inr, fun hx => ?_⟩⟩
      rcases hx with hx1 | hx2
      · simp at hx1; subst hx1; exact h2.head_mem
      · exact hx2
  | cons he1 _ ih =>
      obtain ⟨p3, hp3, hmem⟩ := ih h2
      refine ⟨_ :: p3, CfgPath.cons he1 hp3, fun x => ?_⟩
      simp only [List.mem_cons, hmem]
      constructor
      · intro h; rcases h with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · intro h; rcases h with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)

/-- Every block `b` occurring on a path `u ⇝ v` has a prefix path `u ⇝ b`
    whose blocks are a subset of the original path. -/
theorem CfgPath.prefix_to_mem {p : McuProg} {u v b : Nat} {path : List Nat}
    (hp : CfgPath p u v path) (hb : b ∈ path) :
    ∃ pre, CfgPath p u b pre ∧ ∀ x ∈ pre, x ∈ path := by
  induction hp with
  | nil hu =>
      simp at hb
      cases hb
      exact ⟨[_], CfgPath.nil hu, fun _ hx => hx⟩
  | cons he _ ih =>
      rcases List.mem_cons.mp hb with rfl | htail
      · refine ⟨[_], CfgPath.nil he.1, fun x hx => ?_⟩
        simp at hx; subst hx; simp
      · obtain ⟨pre, hpre, hsub⟩ := ih htail
        refine ⟨_ :: pre, CfgPath.cons he hpre, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp
        · exact List.mem_cons_of_mem _ (hsub x hx')

/-- Block `b` is reachable from the function entry block `0`. -/
def Reachable (p : McuProg) (b : Nat) : Prop :=
  ∃ path, CfgPath p 0 b path

/-- Block `b` is a valid block index in `p` that is unreachable from entry block `0`. -/
def Unreachable (p : McuProg) (b : Nat) : Prop :=
  b < p.numBlocks ∧ ¬ Reachable p b

theorem reachable_entry {p : McuProg} (h0 : 0 < p.numBlocks) : Reachable p 0 :=
  ⟨[0], CfgPath.nil h0⟩

theorem reachable_in_bounds {p : McuProg} {b : Nat} (hr : Reachable p b) : b < p.numBlocks := by
  obtain ⟨_, hp⟩ := hr; exact hp.end_lt

theorem reachable_step {p : McuProg} {u v : Nat} (hu : Reachable p u) (he : CfgEdge p u v) :
    Reachable p v := by obtain ⟨path, hp⟩ := hu; exact ⟨path ++ [v], hp.snoc he⟩

theorem reachable_of_mem_path {p : McuProg} {v b : Nat} {path : List Nat}
    (hp : CfgPath p 0 v path) (hb : b ∈ path) : Reachable p b := by
  obtain ⟨pre, hpre, _⟩ := hp.prefix_to_mem hb; exact ⟨pre, hpre⟩

theorem unreachable_never_on_entry_path {p : McuProg} {u v : Nat} {path : List Nat}
    (hu : Unreachable p u) (hp : CfgPath p 0 v path) : u ∉ path :=
  fun hmem => hu.2 (reachable_of_mem_path hp hmem)

theorem unreachable_not_succ_of_reachable {p : McuProg} {u v : Nat}
    (hu : Reachable p u) (hv : Unreachable p v) : ¬ CfgEdge p u v :=
  fun he => hv.2 (reachable_step hu he)

/-- Classical graph-theoretic dominance: block `d` dominates block `u` iff every
    CFG path from entry block `0` to `u` visits `d`. -/
def GraphDom (p : McuProg) (d u : Nat) : Prop :=
  ∀ path, CfgPath p 0 u path → d ∈ path

/-- Strict graph-theoretic dominance: `d ≠ u` and `d` dominates `u`. -/
def StrictGraphDom (p : McuProg) (d u : Nat) : Prop :=
  d ≠ u ∧ GraphDom p d u

/-- **Vacuous Dominance Theorem**: If block `u` is unreachable from entry `0`,
    then EVERY block `d` vacuously dominates `u`. -/
theorem graphDom_vacuous_of_unreachable {p : McuProg} {u : Nat}
    (hunreach : ¬ Reachable p u) (d : Nat) : GraphDom p d u :=
  fun path hp => False.elim (hunreach ⟨path, hp⟩)

/-- **Reachability Preservation of Dominance**: If `u` is reachable and `d`
    dominates `u`, then `d` MUST be reachable. -/
theorem graphDom_reachable_implies_dom_reachable {p : McuProg} {d u : Nat}
    (hu : Reachable p u) (hdom : GraphDom p d u) : Reachable p d := by
  obtain ⟨path, hp⟩ := hu
  exact reachable_of_mem_path hp (hdom path hp)

/-- **Core G15 Asymmetry**: An unreachable block `d` can NEVER dominate a reachable block `u`. -/
theorem graphDom_unreachable_cannot_dom_reachable {p : McuProg} {d u : Nat}
    (hd : Unreachable p d) (hu : Reachable p u) : ¬ GraphDom p d u :=
  fun hdom => hd.2 (graphDom_reachable_implies_dom_reachable hu hdom)

theorem graphDom_refl (p : McuProg) (b : Nat) : GraphDom p b b :=
  fun _ hp => hp.last_mem

theorem graphDom_entry (p : McuProg) (u : Nat) : GraphDom p 0 u :=
  fun _ hp => hp.head_mem

theorem graphDom_trans {p : McuProg} {a b c : Nat}
    (hab : GraphDom p a b) (hbc : GraphDom p b c) : GraphDom p a c := by
  intro path hpc
  obtain ⟨pre, hpre, hsub⟩ := hpc.prefix_to_mem (hbc path hpc)
  exact hsub a (hab pre hpre)

/-- **Strict Dominance Predecessor Lemma**: If `d` strictly dominates `u` and
    there is a CFG edge `pred → u`, then `d` dominates `pred`. -/
theorem strictGraphDom_implies_dom_pred {p : McuProg} {d u pred : Nat}
    (hsdom : StrictGraphDom p d u) (he : CfgEdge p pred u) : GraphDom p d pred := by
  intro path hpath
  have hmem : d ∈ path ++ [u] := hsdom.2 (path ++ [u]) (hpath.snoc he)
  rcases List.mem_append.mp hmem with h1 | h2
  · exact h1
  · simp at h2; exact False.elim (hsdom.1 h2)

/-! ============================================================================
    PART 3: IMMEDIATE DOMINATOR TREES, STRICT G7 VS. VACUOUS G15 DOMINANCE
    ============================================================================ -/

/-- Mirrors `vg(idom, b, -1)` in `zir_to_mcu_validate.zed`. -/
def idomGet (idom : List Int) (b : Nat) : Int :=
  idom.getD b (-1)

/-- Mirrors `b < idom.len && vg(idom, b, -1) >= 0`. -/
def idomReachable (idom : List Int) (b : Nat) : Bool :=
  decide (b < idom.length) && decide (0 ≤ idomGet idom b)

/-- Bounded dominator-tree ancestor walk matching `mcu_dominates` in `zir_to_mcu_validate.zed`. -/
def walkIdom (idom : List Int) (defB : Nat) : Nat → Nat → Bool
  | 0, cur => cur == defB
  | fuel + 1, cur =>
      if cur == defB then true
      else if cur == 0 then false
      else
        let parent := idomGet idom cur
        if parent < 0 then false
        else walkIdom idom defB fuel parent.toNat

/-- Legacy G7 strict dominance predicate (`mcu_dominates` in `zir_to_mcu_validate.zed`):
    requires BOTH `defB` and `useB` to be reachable (`idom[b] >= 0`). -/
def mcuDominatesStrict (idom : List Int) (defB useB : Nat) : Bool :=
  if idomReachable idom defB && idomReachable idom useB then
    walkIdom idom defB idom.length useB
  else
    false

/-- G15 vacuous-dominance predicate:
    - Out-of-bounds blocks return `false`.
    - If `useB` is unreachable (`idom[useB] < 0`), returns `true` vacuously.
    - If `useB` is reachable and `defB` is unreachable (`idom[defB] < 0`), returns `false`.
    - If both are reachable, walks `idom` from `useB` toward `0` looking for `defB`. -/
def mcuDominatesG15 (idom : List Int) (defB useB : Nat) : Bool :=
  if defB ≥ idom.length || useB ≥ idom.length then false
  else if !idomReachable idom useB then true
  else if !idomReachable idom defB then false
  else walkIdom idom defB idom.length useB

/-- Legacy G7 `ssa_ok` (`zir_to_mcu_validate.zed` lines 141–147). -/
def ssaOkStrict (p : McuProg) (idom : List Int) (u useI : Nat) : Bool :=
  match p.insts[u]?, p.insts[useI]? with
  | some defInst, some useInst =>
      defInst.producesVal &&
      if defInst.blk == useInst.blk then
        decide (u < useI) && idomReachable idom useInst.blk
      else
        mcuDominatesStrict idom defInst.blk useInst.blk
  | _, _ => false

/-- G15 `ssa_ok` with vacuous dominance for unreachable basic blocks. -/
def ssaOkG15 (p : McuProg) (idom : List Int) (u useI : Nat) : Bool :=
  match p.insts[u]?, p.insts[useI]? with
  | some defInst, some useInst =>
      defInst.producesVal &&
      if !idomReachable idom useInst.blk then
        decide (defInst.blk < idom.length) && decide (useInst.blk < idom.length)
      else if defInst.blk == useInst.blk then
        decide (u < useI)
      else
        mcuDominatesG15 idom defInst.blk useInst.blk
  | _, _ => false

/-- Semantic soundness specification for an immediate-dominator array `idom`
    computed by `mcu_build_idom` on `p`. -/
structure ValidIdom (p : McuProg) (idom : List Int) : Prop where
  len_eq : idom.length = p.numBlocks
  reach_iff : ∀ b, b < p.numBlocks → (idomReachable idom b = true ↔ Reachable p b)
  entry_root : 0 < p.numBlocks → idomGet idom 0 = 0
  parent_dom : ∀ b, b < p.numBlocks → b ≠ 0 → idomReachable idom b = true →
    ∃ parent : Nat,
      idomGet idom b = Int.ofNat parent ∧
      parent < p.numBlocks ∧
      idomReachable idom parent = true ∧
      GraphDom p parent b

theorem ValidIdom.reach_of_idomReachable {p : McuProg} {idom : List Int}
    (hv : ValidIdom p idom) {b : Nat} (hb : idomReachable idom b = true) :
    Reachable p b := by
  have hlt : b < idom.length := by simp [idomReachable] at hb; exact hb.1
  rw [hv.len_eq] at hlt
  exact (hv.reach_iff b hlt).mp hb

theorem ValidIdom.idomReachable_of_reach {p : McuProg} {idom : List Int}
    (hv : ValidIdom p idom) {b : Nat} (hr : Reachable p b) :
    idomReachable idom b = true :=
  (hv.reach_iff b (reachable_in_bounds hr)).mpr hr

theorem ValidIdom.not_idomReachable_of_unreach {p : McuProg} {idom : List Int}
    (hv : ValidIdom p idom) {b : Nat} (hu : ¬ Reachable p b) :
    idomReachable idom b = false := by
  cases h : idomReachable idom b with
  | false => rfl
  | true => exact False.elim (hu (hv.reach_of_idomReachable h))

/-- Every successful ancestor walk in a sound `idom` tree establishes `GraphDom p defB cur`. -/
theorem walkIdom_sound {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    (defB : Nat) : ∀ fuel cur,
    idomReachable idom cur = true →
    walkIdom idom defB fuel cur = true →
    GraphDom p defB cur := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur _ hw
      simp [walkIdom] at hw; subst hw; exact graphDom_refl p cur
  | succ f ih =>
      intro cur hcur hw
      unfold walkIdom at hw
      split at hw
      · rename_i heq
        have heq' : cur = defB := beq_iff_eq.mp heq
        subst heq'; exact graphDom_refl p cur
      · split at hw
        · contradiction
        · rename_i _ hne0
          have hcurNe0 : cur ≠ 0 := fun h => hne0 (beq_iff_eq.mpr h)
          have hcurLt : cur < p.numBlocks := by
            have h1 : cur < idom.length := by simp [idomReachable] at hcur; exact hcur.1
            have hlen := hv.len_eq
            omega
          obtain ⟨parent, hget, _, hparReach, hparDom⟩ := hv.parent_dom cur hcurLt hcurNe0 hcur
          rw [hget] at hw
          have hnotneg : ¬ (Int.ofNat parent < 0) := Int.not_lt.mpr (Int.natCast_nonneg parent)
          have hto : (Int.ofNat parent).toNat = parent := rfl
          simp only [hnotneg, ↓reduceIte, hto] at hw
          exact graphDom_trans (ih parent hparReach hw) hparDom

/-- **G15 Dominance Soundness**: Whenever `mcuDominatesG15 idom defB useB = true` under a
    sound `ValidIdom p idom`, `defB` genuinely dominates `useB` in the CFG (`GraphDom p defB useB`). -/
theorem mcuDominatesG15_sound {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {defB useB : Nat} (h : mcuDominatesG15 idom defB useB = true) :
    GraphDom p defB useB := by
  unfold mcuDominatesG15 at h
  split at h; · contradiction
  · split at h
    · rename_i _ hunreach
      have hnotr : ¬ Reachable p useB := fun hr => by
        have htr := hv.idomReachable_of_reach hr
        simp [htr] at hunreach
      exact graphDom_vacuous_of_unreachable hnotr defB
    · split at h
      · contradiction
      · rename_i _ hreachUse _
        have huseTrue : idomReachable idom useB = true := by
          cases hu : idomReachable idom useB with
          | true => rfl
          | false => simp [hu] at hreachUse
        exact walkIdom_sound hv defB idom.length useB huseTrue h

/-- On every reachable target block `useB`, `mcuDominatesG15` is identical to `mcuDominatesStrict`. -/
theorem mcuDominatesG15_eq_strict_on_reachable (idom : List Int) (defB useB : Nat)
    (hreach : idomReachable idom useB = true) :
    mcuDominatesG15 idom defB useB = mcuDominatesStrict idom defB useB := by
  have huseLt : useB < idom.length := by simp [idomReachable] at hreach; exact hreach.1
  unfold mcuDominatesG15 mcuDominatesStrict
  by_cases hdefLt : defB < idom.length
  · have hcond : (defB ≥ idom.length || useB ≥ idom.length) = false := by
      simp [Nat.not_le.mpr hdefLt, Nat.not_le.mpr huseLt]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hreach, Bool.not_true, Bool.and_true]
    cases hd : idomReachable idom defB <;> simp
  · have hcond : (defB ≥ idom.length || useB ≥ idom.length) = true := by
      have : defB ≥ idom.length := Nat.le_of_not_lt hdefLt
      simp [this]
    have hdFalse : idomReachable idom defB = false := by simp [idomReachable, hdefLt]
    simp [hcond, hdFalse]

/-- `mcuDominatesG15` strictly subsumes `mcuDominatesStrict`. -/
theorem mcuDominatesG15_subsumes_strict (idom : List Int) (defB useB : Nat)
    (h : mcuDominatesStrict idom defB useB = true) :
    mcuDominatesG15 idom defB useB = true := by
  unfold mcuDominatesStrict at h
  split at h
  · rename_i hboth; simp only [Bool.and_eq_true] at hboth
    rw [mcuDominatesG15_eq_strict_on_reachable idom defB useB hboth.2]
    unfold mcuDominatesStrict
    simp [hboth.1, hboth.2, h]
  · contradiction

/-- On every instruction `useI` in a reachable block, `ssaOkG15` is identical to `ssaOkStrict`. -/
theorem ssaOkG15_eq_strict_on_reachable (p : McuProg) (idom : List Int) (u useI : Nat)
    (hreach : idomReachable idom (p.blkOf useI) = true) :
    ssaOkG15 p idom u useI = ssaOkStrict p idom u useI := by
  unfold ssaOkG15 ssaOkStrict
  cases hu : p.insts[u]? with
  | none => rfl
  | some defInst => cases huse : p.insts[useI]? with
      | none => rfl
      | some useInst =>
          have hblk : p.blkOf useI = useInst.blk := by simp [McuProg.blkOf, huse]
          rw [hblk] at hreach
          simp only [hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
          by_cases hsame : defInst.blk = useInst.blk
          · simp [hsame]
          · have hneq : (defInst.blk == useInst.blk) = false := beq_false_of_ne hsame
            simp [hneq, mcuDominatesG15_eq_strict_on_reachable idom defInst.blk useInst.blk hreach]

/-- `ssaOkG15` strictly subsumes `ssaOkStrict`. -/
theorem ssaOkG15_subsumes_strict (p : McuProg) (idom : List Int) (u useI : Nat)
    (h : ssaOkStrict p idom u useI = true) :
    ssaOkG15 p idom u useI = true := by
  unfold ssaOkStrict at h
  cases hu : p.insts[u]? with
  | none => simp [hu] at h
  | some defInst => cases huse : p.insts[useI]? with
      | none => simp [hu, huse] at h
      | some useInst =>
          simp only [hu, huse, Bool.and_eq_true] at h
          rcases h with ⟨hprod, hdom⟩
          have hreachUse : idomReachable idom useInst.blk = true := by
            split at hdom
            · simp only [Bool.and_eq_true] at hdom; exact hdom.2
            · unfold mcuDominatesStrict at hdom
              split at hdom
              · rename_i hb; simp only [Bool.and_eq_true] at hb; exact hb.2
              · contradiction
          have hblk : p.blkOf useI = useInst.blk := by simp [McuProg.blkOf, huse]
          rw [ssaOkG15_eq_strict_on_reachable p idom u useI (hblk ▸ hreachUse)]
          unfold ssaOkStrict
          simp only [hu, huse, hprod, Bool.true_and]
          exact hdom

/-- **Rejection Lemma 1**: Under `ValidIdom`, `ssaOkG15` rejects any reachable use of an
    SSA value defined in an unreachable block. -/
theorem ssaOkG15_rejects_unreachable_def_for_reachable_use
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {u useI : Nat} {defInst useInst : McuInst}
    (hu : p.insts[u]? = some defInst) (huse : p.insts[useI]? = some useInst)
    (hreachUse : Reachable p useInst.blk) (hunreachDef : Unreachable p defInst.blk) :
    ssaOkG15 p idom u useI = false := by
  have hrUse : idomReachable idom useInst.blk = true := hv.idomReachable_of_reach hreachUse
  have hrDef : idomReachable idom defInst.blk = false := hv.not_idomReachable_of_unreach hunreachDef.2
  have hneq : defInst.blk ≠ useInst.blk := fun heq => hunreachDef.2 (heq ▸ hreachUse)
  have hbeq : (defInst.blk == useInst.blk) = false := beq_false_of_ne hneq
  unfold ssaOkG15
  simp only [hu, huse, hrUse, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq]
  unfold mcuDominatesG15
  split
  · simp
  · simp [hrUse, hrDef]

/-- **Rejection Lemma 2**: Under `ValidIdom`, `ssaOkG15` rejects any same-block
    self-use or forward use (`useI ≤ u`) in a reachable block. -/
theorem ssaOkG15_rejects_reachable_same_block_use_before_def
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {u useI : Nat} {defInst useInst : McuInst}
    (hu : p.insts[u]? = some defInst) (huse : p.insts[useI]? = some useInst)
    (hreachUse : Reachable p useInst.blk)
    (hsame : defInst.blk = useInst.blk) (hle : useI ≤ u) :
    ssaOkG15 p idom u useI = false := by
  have hrUse : idomReachable idom useInst.blk = true := hv.idomReachable_of_reach hreachUse
  have hnotlt : ¬ (u < useI) := Nat.not_lt.mpr hle
  unfold ssaOkG15
  simp [hu, huse, hrUse, hsame, hnotlt]

/-- **Rejection Lemma 3**: Under `ValidIdom`, `ssaOkG15` rejects any cross-block use in a
    reachable block whose defining block does NOT graph-theoretically dominate the use block. -/
theorem ssaOkG15_rejects_non_dominating_reachable_def
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {u useI : Nat} {defInst useInst : McuInst}
    (hu : p.insts[u]? = some defInst) (huse : p.insts[useI]? = some useInst)
    (hreachUse : Reachable p useInst.blk)
    (hne : defInst.blk ≠ useInst.blk) (hndom : ¬ GraphDom p defInst.blk useInst.blk) :
    ssaOkG15 p idom u useI = false := by
  cases hok : ssaOkG15 p idom u useI with
  | false => rfl
  | true =>
      have hrUse : idomReachable idom useInst.blk = true := hv.idomReachable_of_reach hreachUse
      have hbeq : (defInst.blk == useInst.blk) = false := beq_false_of_ne hne
      unfold ssaOkG15 at hok
      simp only [hu, huse, hrUse, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq,
        Bool.and_eq_true] at hok
      exact False.elim (hndom (mcuDominatesG15_sound hv hok.2))

/-- **Semantic Extraction Lemma**: If `ssaOkG15 p idom u useI = true` under `ValidIdom`
    and `useI` is in a reachable block, then `u` is in bounds, produces a value, and either
    `u` is in the same block with `u < useI`, or `u`'s block strictly dominates `useI`'s block. -/
theorem ssaOkG15_reachable_spec
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {u useI : Nat} {useInst : McuInst}
    (huse : p.insts[useI]? = some useInst)
    (hreachUse : Reachable p useInst.blk)
    (hok : ssaOkG15 p idom u useI = true) :
    ∃ (hu : u < p.insts.length),
      (p.insts[u]).producesVal = true ∧
      (((p.insts[u]).blk = useInst.blk ∧ u < useI) ∨
       StrictGraphDom p (p.insts[u]).blk useInst.blk) := by
  unfold ssaOkG15 at hok
  cases hget : p.insts[u]? with
  | none => simp [hget] at hok
  | some defInst =>
      have hu : u < p.insts.length := lt_length_of_getElem?_eq_some hget
      have hdefEq : p.insts[u] = defInst := getElem_eq_of_getElem?_eq_some hget hu
      have hrUse : idomReachable idom useInst.blk = true := hv.idomReachable_of_reach hreachUse
      simp only [hget, huse, hrUse, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hok
      refine ⟨hu, hdefEq ▸ hok.1, ?_⟩
      by_cases hsame : defInst.blk = useInst.blk
      · simp only [hsame, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        exact Or.inl ⟨hdefEq ▸ hsame, hok.2⟩
      · have hbeq : (defInst.blk == useInst.blk) = false := beq_false_of_ne hsame
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok
        exact Or.inr ⟨hdefEq ▸ hsame, hdefEq ▸ mcuDominatesG15_sound hv hok.2⟩

/-! ============================================================================
    PART 4: FINITE-LIST PIGEONHOLE & COMPLETE EXECUTABLE G15/G7 VALIDATOR
    ============================================================================ -/

/-- Decidable duplicate-free check on a `List Nat`. -/
def noDupNat : List Nat → Bool
  | []      => true
  | x :: xs => !(xs.contains x) && noDupNat xs

theorem noDupNat_cons {x : Nat} {xs : List Nat} :
    noDupNat (x :: xs) = true ↔ x ∉ xs ∧ noDupNat xs = true := by simp [noDupNat]

def removeNat (x : Nat) : List Nat → List Nat
  | []      => []
  | y :: ys => if y == x then ys else y :: removeNat x ys

theorem mem_removeNat_of_ne {x y : Nat} {xs : List Nat} (hy : y ∈ xs) (hne : y ≠ x) :
    y ∈ removeNat x xs := by
  induction xs with
  | nil => simp at hy
  | cons z zs ih =>
      rcases List.mem_cons.mp hy with rfl | htail
      · simp [removeNat, beq_false_of_ne hne]
      · unfold removeNat; split
        · exact htail
        · exact List.mem_cons_of_mem _ (ih htail)

theorem removeNat_length_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    (removeNat x xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
      rcases List.mem_cons.mp hx with rfl | htail
      · simp [removeNat]
      · unfold removeNat; split
        · simp
        · simp [ih htail]

/-- **Finite-List Pigeonhole Inequality**: A duplicate-free list `xs` contained in `ys`
    has `xs.length ≤ ys.length`. -/
theorem nodup_subset_length_le :
    ∀ (xs ys : List Nat), noDupNat xs = true → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; exact Nat.zero_le _
  | cons x rest ih =>
      intro ys hnd hsub
      obtain ⟨hxNotIn, hndRest⟩ := noDupNat_cons.mp hnd
      have hsub' : ∀ a ∈ rest, a ∈ removeNat x ys := fun a ha =>
        mem_removeNat_of_ne (hsub a (List.mem_cons_of_mem _ ha)) (fun heq => hxNotIn (heq ▸ ha))
      have hle := ih (removeNat x ys) hndRest hsub'
      have hlen := removeNat_length_of_mem (hsub x (by simp))
      simp only [List.length_cons]; omega

/-- **Finite-List Surjectivity (Pigeonhole Equality)**: A duplicate-free list `xs ⊆ ys`
    with `xs.length = ys.length` contains EVERY element of `ys`. -/
theorem nodup_subset_length_eq_mem {xs ys : List Nat}
    (hnd : noDupNat xs = true) (hsub : ∀ a ∈ xs, a ∈ ys) (hlen : xs.length = ys.length) :
    ∀ y ∈ ys, y ∈ xs := by
  intro y hy
  by_cases hmem : y ∈ xs
  · exact hmem
  · have hle := nodup_subset_length_le (y :: xs) ys (noDupNat_cons.mpr ⟨hmem, hnd⟩) (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | htail
      · exact hy
      · exact hsub a htail)
    simp only [List.length_cons] at hle; omega

/-- Collects all instruction indices `i` in `p` whose block is `b` and whose op is `.blockParam`. -/
def blockParamIndices (p : McuProg) (b : Nat) : List Nat :=
  let rec go : Nat → List McuInst → List Nat
    | _, [] => []
    | idx, inst :: rest =>
        if inst.blk == b && inst.isBlockParam then idx :: go (idx + 1) rest
        else go (idx + 1) rest
  go 0 p.insts

theorem blockParamIndices_go_mem (b : Nat) :
    ∀ (k : Nat) (xs : List McuInst) (j : Nat),
      j ∈ blockParamIndices.go b k xs ↔
      ∃ off, ∃ hoff : off < xs.length,
        j = k + off ∧ (xs[off]).blk = b ∧ (xs[off]).isBlockParam = true := by
  intro k xs
  induction xs generalizing k with
  | nil => intro j; simp [blockParamIndices.go]
  | cons inst rest ih =>
      intro j
      unfold blockParamIndices.go
      by_cases hc : (inst.blk == b && inst.isBlockParam) = true
      · simp only [hc, ↓reduceIte, List.mem_cons, ih (k + 1) j]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        constructor
        · intro h; rcases h with rfl | ⟨off, hoff, rfl, hblk, hbp⟩
          · exact ⟨0, by simp, by omega, hc.1, hc.2⟩
          · exact ⟨off + 1, Nat.succ_lt_succ hoff, by omega, hblk, hbp⟩
        · intro ⟨off, hoff, hj, hblk, hbp⟩
          cases off with
          | zero => left; omega
          | succ off' => right; exact ⟨off', Nat.lt_of_succ_lt_succ hoff, by omega, hblk, hbp⟩
      · have hcf : (inst.blk == b && inst.isBlockParam) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, ih (k + 1) j]
        constructor
        · intro ⟨off, hoff, hj, hblk, hbp⟩
          exact ⟨off + 1, Nat.succ_lt_succ hoff, by omega, hblk, hbp⟩
        · intro ⟨off, hoff, hj, hblk, hbp⟩
          cases off with
          | zero =>
              simp only [List.getElem_cons_zero] at hblk hbp
              exact False.elim (hc (by simp [hblk, hbp]))
          | succ off' => exact ⟨off', Nat.lt_of_succ_lt_succ hoff, by omega, hblk, hbp⟩

theorem mem_blockParamIndices_iff (p : McuProg) (b j : Nat) :
    j ∈ blockParamIndices p b ↔
    ∃ hj : j < p.insts.length, (p.insts[j]).blk = b ∧ (p.insts[j]).isBlockParam = true := by
  unfold blockParamIndices
  rw [blockParamIndices_go_mem]
  constructor
  · intro ⟨off, hoff, hj, hblk, hbp⟩
    have hEq : j = off := by omega
    subst hEq; exact ⟨hoff, hblk, hbp⟩
  · intro ⟨hj, hblk, hbp⟩; exact ⟨j, hj, by omega, hblk, hbp⟩

/-- First instruction index belonging to basic block `b` (or `none` if empty). -/
def blockStart (p : McuProg) (b : Nat) : Option Nat :=
  let rec go : Nat → List McuInst → Option Nat
    | _, [] => none
    | idx, inst :: rest => if inst.blk == b then some idx else go (idx + 1) rest
  go 0 p.insts

theorem blockStart_go_some (b : Nat) :
    ∀ (k : Nat) (xs : List McuInst) (i : Nat),
      blockStart.go b k xs = some i →
      ∃ off, ∃ hoff : off < xs.length,
        i = k + off ∧ (xs[off]).blk = b ∧
        ∀ prev, ∀ _ : prev < off, (xs[prev]'(Nat.lt_trans ‹_› hoff)).blk ≠ b := by
  intro k xs
  induction xs generalizing k with
  | nil => intro i h; simp [blockStart.go] at h
  | cons inst rest ih =>
      intro i h
      unfold blockStart.go at h
      by_cases hbe : inst.blk = b
      · simp [hbe] at h; subst h
        exact ⟨0, by simp, by omega, hbe, fun _ hlt => by omega⟩
      · simp [beq_false_of_ne hbe] at h
        obtain ⟨off, hoff, hi, hblk, hprev⟩ := ih (k + 1) i h
        refine ⟨off + 1, Nat.succ_lt_succ hoff, by omega, hblk, fun prev hlt => ?_⟩
        cases prev with
        | zero => simp [hbe]
        | succ prev' => exact hprev prev' (Nat.lt_of_succ_lt_succ hlt)

theorem blockStart_some_spec {p : McuProg} {b i : Nat} (h : blockStart p b = some i) :
    ∃ hi : i < p.insts.length,
      (p.insts[i]).blk = b ∧
      ∀ u, u < i → ∀ hu : u < p.insts.length, (p.insts[u]).blk ≠ b := by
  obtain ⟨off, hoff, hi, hblk, hprev⟩ := blockStart_go_some b 0 p.insts i h
  have hEq : i = off := by omega
  subst hEq
  exact ⟨hoff, hblk, fun u hu _ => hprev u hu⟩

theorem blockStart_go_none (b : Nat) :
    ∀ (k : Nat) (xs : List McuInst),
      blockStart.go b k xs = none →
      ∀ off, ∀ hoff : off < xs.length, (xs[off]).blk ≠ b := by
  intro k xs
  induction xs generalizing k with
  | nil => intro _ off hoff; simp at hoff
  | cons inst rest ih =>
      intro h off hoff
      unfold blockStart.go at h
      by_cases hbe : inst.blk = b
      · simp [hbe] at h
      · simp [beq_false_of_ne hbe] at h
        cases off with
        | zero => simp [hbe]
        | succ off' => exact ih (k + 1) h off' (Nat.lt_of_succ_lt_succ hoff)

/-- Structurally recursive layout checker mirroring `mcu_check_layout` in
    `zir_to_mcu_validate.zed` (lines 244–277). -/
def checkLayoutGo (nb cb : Nat) (sterm sbody : Bool) (tcnt : Nat) : List McuInst → Bool
  | [] => sterm && (tcnt == nb)
  | inst :: rest =>
      let b := inst.blk
      let isP := inst.isParam
      let isT := inst.isTerm
      if b ≥ nb || b < cb then false
      else if b > cb then
        if !sterm || b != cb + 1 then false
        else checkLayoutGo nb b isT (!isP) (if isT then tcnt + 1 else tcnt) rest
      else
        if sterm || (isP && sbody) then false
        else checkLayoutGo nb cb isT (sbody || !isP) (if isT then tcnt + 1 else tcnt) rest

def checkLayoutBool (p : McuProg) : Bool :=
  if p.insts.length == 0 || p.numBlocks == 0 then false
  else checkLayoutGo p.numBlocks 0 false false 0 p.insts

/-- Declarative specification of a well-laid-out MCU program (verified by `checkLayoutBool`). -/
structure ValidLayout (p : McuProg) : Prop where
  nonempty_insts : 0 < p.insts.length
  nonempty_blocks : 0 < p.numBlocks
  blk_lt : ∀ i, ∀ hi : i < p.insts.length, (p.insts[i]).blk < p.numBlocks
  blk_mono : ∀ i j, ∀ hi : i < p.insts.length, ∀ hj : j < p.insts.length,
    i ≤ j → (p.insts[i]).blk ≤ (p.insts[j]).blk
  every_blk_nonempty : ∀ b, b < p.numBlocks → ∃ idx, blockStart p b = some idx
  non_term_next_same_blk : ∀ i, ∀ hi : i < p.insts.length,
    (p.insts[i]).isTerm = false →
    ∃ hi' : i + 1 < p.insts.length, (p.insts[i + 1]).blk = (p.insts[i]).blk
  term_is_last_in_blk : ∀ i, ∀ hi : i < p.insts.length,
    (p.insts[i]).isTerm = true →
    ∀ j, ∀ hj : j < p.insts.length, (p.insts[j]).blk = (p.insts[i]).blk → j ≤ i

/-- Structural induction proving all 5 layout invariants from `checkLayoutGo`. -/
theorem checkLayoutGo_props (nb : Nat) :
    ∀ (xs : List McuInst) (cb : Nat) (sterm sbody : Bool) (tcnt : Nat),
      (sterm = true → cb < nb ∧ tcnt = cb + 1) →
      (sterm = false → tcnt = cb) →
      checkLayoutGo nb cb sterm sbody tcnt xs = true →
      (∀ k, ∀ hk : k < xs.length, (xs[k]).blk < nb ∧ cb ≤ (xs[k]).blk) ∧
      (∀ k, ∀ hk : k < xs.length, (xs[k]).isTerm = false →
        ∃ hk' : k + 1 < xs.length, (xs[k + 1]).blk = (xs[k]).blk) ∧
      (∀ k, ∀ hk : k < xs.length, (xs[k]).isTerm = true →
        ∀ k', k < k' → ∀ hk' : k' < xs.length, (xs[k]).blk < (xs[k']).blk) ∧
      (∀ k1 k2, k1 ≤ k2 → ∀ hk1 : k1 < xs.length, ∀ hk2 : k2 < xs.length,
        (xs[k1]).blk ≤ (xs[k2]).blk) ∧
      (∀ b, b < nb → (sterm = true → cb < b) → (sterm = false → cb ≤ b) →
        ∃ k, ∃ hk : k < xs.length, (xs[k]).blk = b) := by
  intro xs
  induction xs with
  | nil =>
      intro cb sterm _ tcnt hstT _ hgo
      simp only [checkLayoutGo, Bool.and_eq_true, beq_iff_eq] at hgo
      refine ⟨fun _ hk => by simp at hk, fun _ hk => by simp at hk,
        fun _ hk => by simp at hk, fun _ _ _ hk1 => by simp at hk1, ?_⟩
      intro b hb hgt _
      have ⟨_, htcnt⟩ := hstT hgo.1
      have hcb := hgt hgo.1
      omega
  | cons inst rest ih =>
      intro cb sterm sbody tcnt hstT hstF hgo
      unfold checkLayoutGo at hgo
      simp only at hgo
      have hbounds : inst.blk < nb ∧ cb ≤ inst.blk := by
        by_cases hbad : (inst.blk ≥ nb || inst.blk < cb) = true
        · simp [hbad] at hgo
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
      have hbadF : (inst.blk ≥ nb || inst.blk < cb) = false := by
        simp [Nat.not_le.mpr hbounds.1, Nat.not_lt.mpr hbounds.2]
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hgo
      -- Extract the two valid cases (new block vs same block)
      have hstep :
          ∃ sbody',
            checkLayoutGo nb inst.blk inst.isTerm sbody'
              (if inst.isTerm then tcnt + 1 else tcnt) rest = true ∧
            (inst.isTerm = true → inst.blk < nb ∧ (if inst.isTerm then tcnt + 1 else tcnt) = inst.blk + 1) ∧
            (inst.isTerm = false → (if inst.isTerm then tcnt + 1 else tcnt) = inst.blk) ∧
            (sterm = true → inst.blk = cb + 1) ∧
            (sterm = false → inst.blk = cb) := by
        by_cases hgt : inst.blk > cb
        · simp only [hgt, ↓reduceIte] at hgo
          by_cases hbad2 : (!sterm || inst.blk != cb + 1) = true
          · simp [hbad2] at hgo
          · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hbad2
            have hstTrue : sterm = true := by cases sterm <;> simp at hbad2 ⊢
            have hcb1 : inst.blk = cb + 1 := Classical.byContradiction hbad2.2
            have hbad2F : (!sterm || inst.blk != cb + 1) = false := by simp [hstTrue, hcb1]
            simp only [hbad2F, Bool.false_eq_true, ↓reduceIte] at hgo
            have ⟨_, htcnt⟩ := hstT hstTrue
            refine ⟨!inst.isParam, hgo,
              fun ht => ⟨hbounds.1, by simp [ht]; omega⟩,
              fun hf => by simp [hf]; omega,
              fun _ => hcb1, fun hf => by rw [hf] at hstTrue; contradiction⟩
        · simp only [hgt, ↓reduceIte] at hgo
          have heq : inst.blk = cb := by omega
          by_cases hbad2 : (sterm || (inst.isParam && sbody)) = true
          · simp [hbad2] at hgo
          · have hbad2F : (sterm || (inst.isParam && sbody)) = false := Bool.eq_false_iff.mpr hbad2
            simp only [hbad2F, Bool.false_eq_true, ↓reduceIte] at hgo
            simp only [Bool.or_eq_true, not_or] at hbad2
            have hstFalse : sterm = false := Bool.eq_false_iff.mpr hbad2.1
            have htcnt := hstF hstFalse
            refine ⟨sbody || !inst.isParam, heq ▸ hgo,
              fun ht => ⟨hbounds.1, by simp [ht]; omega⟩,
              fun hf => by simp [hf]; omega,
              fun ht => by rw [ht] at hstFalse; contradiction, fun _ => heq⟩
      obtain ⟨sbody', hgo', hntT, hntF, hstT_eq, hstF_eq⟩ := hstep
      obtain ⟨ih_bnd, ih_nt, ih_tm, ih_mono, ih_cov⟩ :=
        ih inst.blk inst.isTerm sbody' (if inst.isTerm then tcnt + 1 else tcnt) hntT hntF hgo'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact hbounds
        | succ k' =>
            have ⟨h1, h2⟩ := ih_bnd k' (Nat.lt_of_succ_lt_succ hk)
            exact ⟨h1, Nat.le_trans hbounds.2 h2⟩
      · intro k hk hnt
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero] at hnt ⊢
            have ⟨k', hk', hk'b⟩ := ih_cov inst.blk hbounds.1
              (fun ht => by rw [ht] at hnt; contradiction) (fun _ => Nat.le_refl _)
            have h0lt : 0 < rest.length := Nat.lt_of_le_of_lt (Nat.zero_le k') hk'
            have hle := ih_mono 0 k' (Nat.zero_le k') h0lt hk'
            have hge := (ih_bnd 0 h0lt).2
            exact ⟨Nat.succ_lt_succ h0lt, by simp only [List.getElem_cons_succ]; omega⟩
        | succ k' =>
            obtain ⟨hk', heq⟩ := ih_nt k' (Nat.lt_of_succ_lt_succ hk) hnt
            exact ⟨Nat.succ_lt_succ hk', heq⟩
      · intro k hk htm k' hkk' hk'
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero] at htm ⊢
            cases k' with
            | zero => omega
            | succ k'' =>
                simp only [List.getElem_cons_succ]
                cases rest with
                | nil => simp at hk'
                | cons nxt tl =>
                    have hnxtGt : inst.blk < nxt.blk := by
                      unfold checkLayoutGo at hgo'
                      simp only [htm] at hgo'
                      by_cases hbad : (nxt.blk ≥ nb || nxt.blk < inst.blk) = true
                      · simp [hbad] at hgo'
                      · have hbadF : (nxt.blk ≥ nb || nxt.blk < inst.blk) = false := Bool.eq_false_iff.mpr hbad
                        simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hgo'
                        by_cases hgt : nxt.blk > inst.blk
                        · exact hgt
                        · simp [hgt] at hgo'
                    have hmono := ih_mono 0 k'' (Nat.zero_le k'') (by simp) (Nat.lt_of_succ_lt_succ hk')
                    exact Nat.lt_of_lt_of_le hnxtGt hmono
        | succ k1 => cases k' with
            | zero => omega
            | succ k2 =>
                exact ih_tm k1 (Nat.lt_of_succ_lt_succ hk) htm k2
                  (Nat.lt_of_succ_lt_succ hkk') (Nat.lt_of_succ_lt_succ hk')
      · intro k1 k2 h12 hk1 hk2
        cases k1 with
        | zero => cases k2 with
            | zero => exact Nat.le_refl _
            | succ k2' => exact (ih_bnd k2' (Nat.lt_of_succ_lt_succ hk2)).2
        | succ k1' => cases k2 with
            | zero => omega
            | succ k2' =>
                exact ih_mono k1' k2' (Nat.le_of_succ_le_succ h12)
                  (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
      · intro b hb hgt1 hgt2
        by_cases hbi : b = inst.blk
        · exact ⟨0, by simp, hbi.symm⟩
        · have hgt_b : inst.blk < b := by
            cases hst : sterm with
            | true => have := hgt1 hst; have := hstT_eq hst; omega
            | false => have := hgt2 hst; have := hstF_eq hst; omega
          obtain ⟨k, hk, hkb⟩ := ih_cov b hb (fun _ => hgt_b) (fun _ => Nat.le_of_lt hgt_b)
          exact ⟨k + 1, Nat.succ_lt_succ hk, hkb⟩

/-- **Layout Soundness**: Whenever `checkLayoutBool p = true`, `p` satisfies `ValidLayout p`. -/
theorem checkLayoutBool_sound {p : McuProg} (h : checkLayoutBool p = true) : ValidLayout p := by
  unfold checkLayoutBool at h
  by_cases hemp : (p.insts.length == 0 || p.numBlocks == 0) = true
  · simp [hemp] at h
  · have hempF : (p.insts.length == 0 || p.numBlocks == 0) = false := Bool.eq_false_iff.mpr hemp
    simp only [hempF, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hemp
    obtain ⟨hbnd, hnt, htm, hmono, hcov⟩ :=
      checkLayoutGo_props p.numBlocks p.insts 0 false false 0
        (fun hf => by contradiction) (fun _ => rfl) h
    refine ⟨Nat.pos_of_ne_zero hemp.1, Nat.pos_of_ne_zero hemp.2,
      fun i hi => (hbnd i hi).1,
      fun i j hi hj hij => hmono i j hij hi hj, ?_, hnt, ?_⟩
    · intro b hb
      obtain ⟨k, hk, hkb⟩ := hcov b hb (fun hf => by contradiction) (fun _ => Nat.zero_le _)
      cases hbs : blockStart p b with
      | some idx => exact ⟨idx, rfl⟩
      | none => exact False.elim (blockStart_go_none b 0 p.insts hbs k hk hkb)
    · intro i hi hti j hj hbj
      cases Nat.lt_or_ge i j with
      | inr hle => exact hle
      | inl hlt => have := htm i hi hti j hlt hj; omega

/-- Unified `ssaOk` parameterized by `vacuous : Bool` (`true` = G15, `false` = legacy G7). -/
def ssaOkMode (p : McuProg) (idom : List Int) (u useI : Nat) (vacuous : Bool) : Bool :=
  if vacuous then ssaOkG15 p idom u useI else ssaOkStrict p idom u useI

/-- Checks a single phi edge `(tgtBlk, args)` originating at terminator instruction `curI`
    (mirrors `chk_edge` in `zir_to_mcu_validate.zed` lines 150–184). -/
def checkEdgeArgsOk (p : McuProg) (idom : List Int) (tgtBlk curI : Nat)
    (args : List (Nat × Nat)) (vacuous : Bool) : Bool :=
  args.all fun (dst, src) =>
    match p.insts[dst]? with
    | some dInst => dInst.isBlockParam && (dInst.blk == tgtBlk) && ssaOkMode p idom src curI vacuous
    | none => false

def checkEdge (p : McuProg) (idom : List Int) (tgtBlk curI : Nat)
    (args : List (Nat × Nat)) (vacuous : Bool) : McuValErr :=
  if !noDupNat (args.map Prod.fst) then .duplicatePhiDst
  else if !checkEdgeArgsOk p idom tgtBlk curI args vacuous then .badEdge
  else if args.length != (blockParamIndices p tgtBlk).length then .badEdge
  else .ok

theorem checkEdge_ok_iff (p : McuProg) (idom : List Int) (tgtBlk curI : Nat)
    (args : List (Nat × Nat)) (vacuous : Bool) :
    checkEdge p idom tgtBlk curI args vacuous = .ok ↔
    noDupNat (args.map Prod.fst) = true ∧
    checkEdgeArgsOk p idom tgtBlk curI args vacuous = true ∧
    args.length = (blockParamIndices p tgtBlk).length := by
  unfold checkEdge
  cases hnd : noDupNat (args.map Prod.fst)
  · simp
  · cases ha : checkEdgeArgsOk p idom tgtBlk curI args vacuous
    · simp
    · by_cases hlen : args.length = (blockParamIndices p tgtBlk).length <;> simp [hlen]

/-- Checks a single instruction `i` (mirrors `chk_inst` in `zir_to_mcu_validate.zed` lines 187–241). -/
def checkInst (p : McuProg) (idom : List Int) (i : Nat) (vacuous : Bool) : McuValErr :=
  match p.insts[i]? with
  | none => .badShape
  | some inst => match inst.op with
      | .hostCall => .unsupportedHostCall
      | .softFloatF64 => .unsupportedSoftFloatF64
      | .portIo => .unsupportedPortIo
      | .unknownOp => .unsupportedOp
      | _ =>
          if inst.vty == .f64 then .unsupportedSoftFloatF64
          else
            match inst.op with
            | .constI32 _ => .ok
            | .fnParam idx =>
                if inst.blk != 0 then .badBlock
                else if idx ≥ p.maxParams then .tooManyParams
                else .ok
            | .blockParam => if inst.blk == 0 then .badBlock else .ok
            | .binOp _ a0 a1 =>
                if ssaOkMode p idom a0 i vacuous && ssaOkMode p idom a1 i vacuous then .ok
                else .badOperand
            | .select c t f =>
                if ssaOkMode p idom c i vacuous && ssaOkMode p idom t i vacuous &&
                   ssaOkMode p idom f i vacuous then .ok
                else .badOperand
            | .ret v => if ssaOkMode p idom v i vacuous then .ok else .badOperand
            | .jmp tgt args =>
                if tgt ≥ p.numBlocks then .badBlock
                else checkEdge p idom tgt i args vacuous
            | .brIf c tBlk fBlk tArgs fArgs =>
                if !ssaOkMode p idom c i vacuous then .badOperand
                else if tBlk ≥ p.numBlocks || fBlk ≥ p.numBlocks then .badBlock
                else
                  let r1 := checkEdge p idom tBlk i tArgs vacuous
                  if r1 != .ok then r1
                  else checkEdge p idom fBlk i fArgs vacuous
            | _ => .unsupportedOp

def checkAllInsts (p : McuProg) (idom : List Int) (vacuous : Bool) : McuValErr :=
  let rec go : Nat → McuValErr
    | 0 => .ok
    | k + 1 =>
        let prev := go k
        if prev != .ok then prev else checkInst p idom k vacuous
  go p.insts.length

theorem checkAllInsts_go_ok_iff (p : McuProg) (idom : List Int) (vacuous : Bool) :
    ∀ n, checkAllInsts.go p idom vacuous n = .ok ↔
      ∀ i, i < n → checkInst p idom i vacuous = .ok := by
  intro n
  induction n with
  | zero => simp [checkAllInsts.go]
  | succ k ih =>
      unfold checkAllInsts.go
      constructor
      · intro h i hi
        cases hp : checkAllInsts.go p idom vacuous k with
        | ok =>
            simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hki : i = k
            · subst hki; exact h
            · exact (ih.mp hp) i (by omega)
        | _ => simp [hp] at h
      · intro hall
        have hp := ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
        simp [hp, hall k (Nat.lt_succ_self k)]

theorem checkAllInsts_ok_iff (p : McuProg) (idom : List Int) (vacuous : Bool) :
    checkAllInsts p idom vacuous = .ok ↔
    ∀ i, i < p.insts.length → checkInst p idom i vacuous = .ok :=
  checkAllInsts_go_ok_iff p idom vacuous p.insts.length

/-- Complete Low-ZIR MCU validator (mirrors `mcu_validate_ir_raw` in `zir_to_mcu_validate.zed`). -/
def validateMcu (p : McuProg) (idom : List Int) (vacuous : Bool) : McuValErr :=
  if p.insts.length == 0 || p.numBlocks == 0 then .emptyFunc
  else if idom.length != p.numBlocks then .badShape
  else if !checkLayoutBool p then .missingTerminator
  else checkAllInsts p idom vacuous

/-- G15 validator (vacuous dominance enabled for unreachable basic blocks). -/
def validateMcuG15 (p : McuProg) (idom : List Int) : McuValErr := validateMcu p idom true

/-- Legacy G7 validator (strict dominance requiring reachable use blocks). -/
def validateMcuStrict (p : McuProg) (idom : List Int) : McuValErr := validateMcu p idom false

/-- On every reachable instruction `i`, `checkEdge` gives the exact same result under G15 and G7. -/
theorem checkEdge_g15_eq_strict_on_reachable (p : McuProg) (idom : List Int)
    (tgtBlk curI : Nat) (args : List (Nat × Nat))
    (hreach : idomReachable idom (p.blkOf curI) = true) :
    checkEdge p idom tgtBlk curI args true = checkEdge p idom tgtBlk curI args false := by
  have hall : checkEdgeArgsOk p idom tgtBlk curI args true =
      checkEdgeArgsOk p idom tgtBlk curI args false := by
    unfold checkEdgeArgsOk
    induction args with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨dst, src⟩
        simp only [List.all_cons, ih]
        congr 1
        cases p.insts[dst]? with
        | none => rfl
        | some dInst => simp [ssaOkMode, ssaOkG15_eq_strict_on_reachable p idom src curI hreach]
  unfold checkEdge
  rw [hall]

/-- On every reachable instruction `i`, `checkInst` gives the exact same result under G15 and G7. -/
theorem checkInst_g15_eq_strict_on_reachable (p : McuProg) (idom : List Int) (i : Nat)
    (hreach : idomReachable idom (p.blkOf i) = true) :
    checkInst p idom i true = checkInst p idom i false := by
  unfold checkInst
  cases hi : p.insts[i]? with
  | none => rfl
  | some inst =>
      simp only
      cases hop : inst.op with
      | hostCall | softFloatF64 | portIo | unknownOp | constI32 _ | fnParam _ | blockParam => rfl
      | binOp _ a0 a1 =>
          simp only [ssaOkMode, ↓reduceIte, Bool.false_eq_true,
            ssaOkG15_eq_strict_on_reachable p idom a0 i hreach,
            ssaOkG15_eq_strict_on_reachable p idom a1 i hreach]
      | select c t f =>
          simp only [ssaOkMode, ↓reduceIte, Bool.false_eq_true,
            ssaOkG15_eq_strict_on_reachable p idom c i hreach,
            ssaOkG15_eq_strict_on_reachable p idom t i hreach,
            ssaOkG15_eq_strict_on_reachable p idom f i hreach]
      | ret v =>
          simp only [ssaOkMode, ↓reduceIte, Bool.false_eq_true,
            ssaOkG15_eq_strict_on_reachable p idom v i hreach]
      | jmp tgt args => simp only [checkEdge_g15_eq_strict_on_reachable p idom tgt i args hreach]
      | brIf c tBlk fBlk tArgs fArgs =>
          simp only [ssaOkMode, ↓reduceIte, Bool.false_eq_true,
            ssaOkG15_eq_strict_on_reachable p idom c i hreach,
            checkEdge_g15_eq_strict_on_reachable p idom tBlk i tArgs hreach,
            checkEdge_g15_eq_strict_on_reachable p idom fBlk i fArgs hreach]

theorem checkEdge_g15_subsumes_strict (p : McuProg) (idom : List Int)
    (tgtBlk curI : Nat) (args : List (Nat × Nat))
    (h : checkEdge p idom tgtBlk curI args false = .ok) :
    checkEdge p idom tgtBlk curI args true = .ok := by
  rw [checkEdge_ok_iff] at h ⊢
  refine ⟨h.1, ?_, h.2.2⟩
  unfold checkEdgeArgsOk at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro pair hpair
  have hp := h.2.1 pair hpair
  cases hd : p.insts[pair.1]? with
  | none => simp [hd] at hp
  | some dInst =>
      simp only [hd, Bool.and_eq_true, ssaOkMode, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      exact ⟨hp.1, ssaOkG15_subsumes_strict p idom pair.2 curI hp.2⟩

theorem checkInst_g15_subsumes_strict (p : McuProg) (idom : List Int) (i : Nat)
    (h : checkInst p idom i false = .ok) :
    checkInst p idom i true = .ok := by
  unfold checkInst at h ⊢
  cases hi : p.insts[i]? with
  | none => simp [hi] at h
  | some inst =>
      simp only [hi] at h ⊢
      cases hop : inst.op with
      | hostCall | softFloatF64 | portIo | unknownOp => simp [hop] at h
      | constI32 _ | fnParam _ | blockParam => simp [hop] at h ⊢; exact h
      | binOp _ a0 a1 =>
          simp only [hop] at h ⊢
          split at h; · contradiction
          · rename_i hty; simp only [hty, ↓reduceIte, ssaOkMode, Bool.false_eq_true] at h ⊢
            split at h
            · rename_i hs; simp only [Bool.and_eq_true] at hs
              simp [ssaOkG15_subsumes_strict p idom a0 i hs.1,
                    ssaOkG15_subsumes_strict p idom a1 i hs.2]
            · contradiction
      | select c t f =>
          simp only [hop] at h ⊢
          split at h; · contradiction
          · rename_i hty; simp only [hty, ↓reduceIte, ssaOkMode, Bool.false_eq_true] at h ⊢
            split at h
            · rename_i hs; simp only [Bool.and_eq_true] at hs
              simp [ssaOkG15_subsumes_strict p idom c i hs.1.1,
                    ssaOkG15_subsumes_strict p idom t i hs.1.2,
                    ssaOkG15_subsumes_strict p idom f i hs.2]
            · contradiction
      | ret v =>
          simp only [hop] at h ⊢
          split at h; · contradiction
          · rename_i hty; simp only [hty, ↓reduceIte, ssaOkMode, Bool.false_eq_true] at h ⊢
            split at h
            · rename_i hs; simp [ssaOkG15_subsumes_strict p idom v i hs]
            · contradiction
      | jmp tgt args =>
          simp only [hop] at h ⊢
          split at h; · contradiction
          · rename_i hty; simp only [hty] at h ⊢
            split at h; · contradiction
            · rename_i htgt; simp only [htgt, ↓reduceIte]
              exact checkEdge_g15_subsumes_strict p idom tgt i args h
      | brIf c tBlk fBlk tArgs fArgs =>
          simp only [hop] at h ⊢
          split at h; · contradiction
          · rename_i hty; simp only [hty, ↓reduceIte, ssaOkMode, Bool.false_eq_true] at h ⊢
            split at h; · contradiction
            · rename_i hc
              have hc' : ssaOkStrict p idom c i = true := by
                cases hcc : ssaOkStrict p idom c i with
                | true => rfl
                | false => simp [hcc] at hc
              have hcG15 := ssaOkG15_subsumes_strict p idom c i hc'
              simp only [hcG15, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split at h; · contradiction
              · rename_i hblks; simp only [hblks]
                split at h
                · rename_i hne; exact False.elim ((bne_iff_ne.mp hne) h)
                · rename_i heq
                  have hr1F : checkEdge p idom tBlk i tArgs false = .ok := by
                    cases hr : checkEdge p idom tBlk i tArgs false with
                    | ok => rfl
                    | _ => simp [hr] at heq
                  have hr1T := checkEdge_g15_subsumes_strict p idom tBlk i tArgs hr1F
                  simp only [hr1T, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  exact checkEdge_g15_subsumes_strict p idom fBlk i fArgs h

/-- **G15 Monotone Acceptance**: Every program accepted by legacy G7 (`validateMcuStrict`)
    is guaranteed to be accepted by G15 (`validateMcuG15`). -/
theorem validateMcuG15_subsumes_strict (p : McuProg) (idom : List Int)
    (h : validateMcuStrict p idom = .ok) :
    validateMcuG15 p idom = .ok := by
  unfold validateMcuStrict validateMcu at h
  unfold validateMcuG15 validateMcu
  split at h; · contradiction
  · rename_i h1
    split at h; · contradiction
    · rename_i h2
      split at h; · contradiction
      · rename_i h3; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        rw [checkAllInsts_ok_iff] at h ⊢
        intro i hi
        exact checkInst_g15_subsumes_strict p idom i (h i hi)

/-! ============================================================================
    PART 5: OPERATIONAL SEMANTICS & UNIVERSAL REACHABLE-PATH SSA SOUNDNESS
    ============================================================================ -/

/-- Partial SSA register environment mapping instruction index `u` to `some val` once defined. -/
abbrev ValEnv := Nat → Option Int

def ValEnv.empty : ValEnv := fun _ => none

def ValEnv.set (env : ValEnv) (k : Nat) (v : Int) : ValEnv :=
  fun x => if x == k then some v else env x

theorem ValEnv.set_self (env : ValEnv) (k : Nat) (v : Int) :
    (env.set k v) k = some v := by simp [ValEnv.set]

theorem ValEnv.set_preserves_isSome (env : ValEnv) (k : Nat) (v : Int) (u : Nat)
    (h : (env u).isSome = true) : ((env.set k v) u).isSome = true := by
  unfold ValEnv.set; split
  · rfl
  · exact h

/-- Evaluates a Low-ZIR binary ALU or comparison operation on two `Int` operands. -/
def evalBinOp (k : BinOpKind) (x y : Int) : Int :=
  match k with
  | .add => x + y | .sub => x - y | .mul => x * y
  | .bitAnd => Int.ofNat (x.toNat &&& y.toNat)
  | .bitOr  => Int.ofNat (x.toNat ||| y.toNat)
  | .bitXor => Int.ofNat (x.toNat ^^^ y.toNat)
  | .shl    => Int.ofNat (x.toNat <<< (y.toNat % 32))
  | .lsr    => Int.ofNat (x.toNat >>> (y.toNat % 32))
  | .asr    => x / Int.ofNat (2 ^ (y.toNat % 32))
  | .cmpEq  => if x == y then 1 else 0
  | .cmpLt  => if x < y then 1 else 0

/-- Explicit runtime safety faults detected by the reference Low-ZIR MCU interpreter. -/
inductive ExecFault where
  | useBeforeDef (instIdx operandIdx : Nat)
  | badBlock (blk : Nat)
  | missingPhiDef (blk phiIdx : Nat)
  | hostOrUnsupportedOp (instIdx : Nat)
  deriving DecidableEq, Repr

/-- Machine execution state at instruction index `pc` inside basic block `blk`,
    with SSA environment `env` and visited CFG block trace `trace`. -/
structure ExecState where
  pc    : Nat
  blk   : Nat
  env   : ValEnv
  trace : List Nat

inductive StepResult where
  | next (st : ExecState)
  | returned (v : Int)
  | fault (f : ExecFault)

inductive RunResult where
  | returned (v : Int)
  | outOfFuel (st : ExecState)
  | fault (f : ExecFault)

/-- Reads an SSA operand `u` from `env`, faulting with `useBeforeDef` if undefined. -/
def readSsa (env : ValEnv) (instIdx u : Nat) : Except ExecFault Int :=
  match env u with
  | some v => .ok v
  | none   => .error (.useBeforeDef instIdx u)

/-- Evaluates all phi-edge source operands simultaneously in the predecessor's `env`. -/
def evalPhiSources (env : ValEnv) (curI : Nat) :
    List (Nat × Nat) → Except ExecFault (List (Nat × Int))
  | [] => .ok []
  | (dst, src) :: rest => match readSsa env curI src with
      | .error f => .error f
      | .ok v => match evalPhiSources env curI rest with
          | .error f => .error f
          | .ok tl => .ok ((dst, v) :: tl)

/-- Applies a list of evaluated `(phiDst, val)` writes to `env`. -/
def applyPhiWrites (env : ValEnv) : List (Nat × Int) → ValEnv
  | [] => env
  | (dst, v) :: rest => applyPhiWrites (env.set dst v) rest

theorem applyPhiWrites_preserves_isSome (env : ValEnv) (writes : List (Nat × Int)) (u : Nat)
    (h : (env u).isSome = true) : ((applyPhiWrites env writes) u).isSome = true := by
  induction writes generalizing env with
  | nil => exact h
  | cons hd tl ih => exact ih (env.set hd.1 hd.2) (ValEnv.set_preserves_isSome env hd.1 hd.2 u h)

theorem applyPhiWrites_mem_isSome (env : ValEnv) (writes : List (Nat × Int)) (dst : Nat)
    (h : dst ∈ writes.map Prod.fst) : ((applyPhiWrites env writes) dst).isSome = true := by
  induction writes generalizing env with
  | nil => simp at h
  | cons hd tl ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · unfold applyPhiWrites
        apply applyPhiWrites_preserves_isSome
        rw [ValEnv.set_self]; rfl
      · exact ih (env.set hd.1 hd.2) htail

theorem evalPhiSources_ok_of_defined (env : ValEnv) (curI : Nat) (args : List (Nat × Nat))
    (hdef : ∀ pair ∈ args, (env pair.2).isSome = true) :
    ∃ writes, evalPhiSources env curI args = .ok writes ∧
      writes.map Prod.fst = args.map Prod.fst := by
  induction args with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons hd tl ih =>
      rcases hd with ⟨dst, src⟩
      have hhd := hdef (dst, src) (by simp)
      cases hval : env src with
      | none => simp [hval] at hhd
      | some v =>
          obtain ⟨writes, htl, hmap⟩ := ih (fun p hp => hdef p (List.mem_cons_of_mem _ hp))
          refine ⟨(dst, v) :: writes, ?_, by simp [hmap]⟩
          simp [evalPhiSources, readSsa, hval, htl]

/-- Single-instruction small-step semantics of a Low-ZIR MCU program. -/
def stepState (p : McuProg) (argVals : Nat → Int) (st : ExecState) : StepResult :=
  match p.insts[st.pc]? with
  | none => .fault (.badBlock st.blk)
  | some inst =>
      if inst.vty == .f64 then .fault (.hostOrUnsupportedOp st.pc)
      else
        match inst.op with
        | .constI32 imm =>
            .next { pc := st.pc + 1, blk := st.blk, env := st.env.set st.pc imm, trace := st.trace }
        | .fnParam idx =>
            .next { pc := st.pc + 1, blk := st.blk, env := st.env.set st.pc (argVals idx), trace := st.trace }
        | .blockParam => match st.env st.pc with
            | some _ => .next { pc := st.pc + 1, blk := st.blk, env := st.env, trace := st.trace }
            | none   => .fault (.missingPhiDef st.blk st.pc)
        | .binOp kind a0 a1 => match readSsa st.env st.pc a0, readSsa st.env st.pc a1 with
            | .ok v0, .ok v1 =>
                .next { pc := st.pc + 1, blk := st.blk, env := st.env.set st.pc (evalBinOp kind v0 v1), trace := st.trace }
            | .error f, _ => .fault f
            | _, .error f => .fault f
        | .select c t f =>
            match readSsa st.env st.pc c, readSsa st.env st.pc t, readSsa st.env st.pc f with
            | .ok vc, .ok vt, .ok vf =>
                .next { pc := st.pc + 1, blk := st.blk, env := st.env.set st.pc (if vc != 0 then vt else vf), trace := st.trace }
            | .error f, _, _ => .fault f
            | _, .error f, _ => .fault f
            | _, _, .error f => .fault f
        | .ret v => match readSsa st.env st.pc v with
            | .ok rv => .returned rv
            | .error f => .fault f
        | .jmp tgt args => match evalPhiSources st.env st.pc args, blockStart p tgt with
            | .ok writes, some nextPc =>
                .next { pc := nextPc, blk := tgt, env := applyPhiWrites st.env writes, trace := st.trace ++ [tgt] }
            | .error f, _ => .fault f
            | .ok _, none => .fault (.badBlock tgt)
        | .brIf c tBlk fBlk tArgs fArgs => match readSsa st.env st.pc c with
            | .error f => .fault f
            | .ok vc =>
                let (tgt, args) := if vc != 0 then (tBlk, tArgs) else (fBlk, fArgs)
                match evalPhiSources st.env st.pc args, blockStart p tgt with
                | .ok writes, some nextPc =>
                    .next { pc := nextPc, blk := tgt, env := applyPhiWrites st.env writes, trace := st.trace ++ [tgt] }
                | .error f, _ => .fault f
                | .ok _, none => .fault (.badBlock tgt)
        | .hostCall | .softFloatF64 | .portIo | .unknownOp => .fault (.hostOrUnsupportedOp st.pc)

def runFuel (p : McuProg) (argVals : Nat → Int) : Nat → ExecState → RunResult
  | 0, st => .outOfFuel st
  | fuel + 1, st => match stepState p argVals st with
      | .next st'   => runFuel p argVals fuel st'
      | .returned v => .returned v
      | .fault f    => .fault f

def initState (p : McuProg) : Option ExecState :=
  match blockStart p 0 with
  | some pc0 => some { pc := pc0, blk := 0, env := ValEnv.empty, trace := [0] }
  | none     => none

def execFuel (p : McuProg) (argVals : Nat → Int) (fuel : Nat) : RunResult :=
  match initState p with
  | some st0 => runFuel p argVals fuel st0
  | none     => .fault (.badBlock 0)

/-- **Core Inductive Execution Invariant (`StateInv`)**:
    1. `trace` is a genuine CFG path from entry block `0` to `st.blk` (so `st.blk` is Reachable).
    2. `st.pc` is in bounds and belongs to `st.blk`.
    3. Every value-producing instruction `u < st.pc` in `st.blk` is defined in `st.env`.
    4. Every value-producing instruction `u` in every previously visited block `b ∈ st.trace`
       with `b ≠ st.blk` is defined in `st.env`.
    5. Every `.blockParam` of the current block `st.blk` is already defined in `st.env`. -/
structure StateInv (p : McuProg) (st : ExecState) : Prop where
  hpath   : CfgPath p 0 st.blk st.trace
  hpc_lt  : st.pc < p.insts.length
  hpc_blk : (p.insts[st.pc]'hpc_lt).blk = st.blk
  hcur    : ∀ u, u < st.pc → ∀ hu : u < p.insts.length,
              (p.insts[u]).blk = st.blk → (p.insts[u]).producesVal = true →
              (st.env u).isSome = true
  hprev   : ∀ b, b ∈ st.trace → b ≠ st.blk →
              ∀ u, ∀ hu : u < p.insts.length,
              (p.insts[u]).blk = b → (p.insts[u]).producesVal = true →
              (st.env u).isSome = true
  hphi    : ∀ u, ∀ hu : u < p.insts.length,
              (p.insts[u]).blk = st.blk → (p.insts[u]).isBlockParam = true →
              (st.env u).isSome = true

/-- **Key Bridge Lemma**: Under `StateInv p st` and `ValidIdom p idom`, any SSA operand `u`
    that passes `ssaOkG15 p idom u st.pc = true` is GUARANTEED to be defined in `st.env`. -/
theorem stateInv_ssaOkG15_defined {p : McuProg} {idom : List Int} {st : ExecState}
    (hv : ValidIdom p idom) (hinv : StateInv p st) {u : Nat}
    (hok : ssaOkG15 p idom u st.pc = true) :
    (st.env u).isSome = true := by
  have hreach : Reachable p st.blk := ⟨st.trace, hinv.hpath⟩
  have huse : p.insts[st.pc]? = some (p.insts[st.pc]'hinv.hpc_lt) :=
    getElem?_pos p.insts st.pc hinv.hpc_lt
  rw [← hinv.hpc_blk] at hreach
  obtain ⟨hu, hprod, hdom⟩ := ssaOkG15_reachable_spec hv huse hreach hok
  rcases hdom with ⟨hsame, hlt⟩ | ⟨hne, hgdom⟩
  · rw [hinv.hpc_blk] at hsame
    exact hinv.hcur u hlt hu hsame hprod
  · rw [hinv.hpc_blk] at hne hgdom
    exact hinv.hprev (p.insts[u]).blk (hgdom st.trace hinv.hpath) hne u hu rfl hprod

/-- Jumping along a validated CFG edge `(tgt, args)` succeeds and preserves `StateInv`. -/
theorem jump_edge_preserves_inv {p : McuProg} {idom : List Int} {st : ExecState}
    (hv : ValidIdom p idom) (hlay : ValidLayout p) (hinv : StateInv p st)
    {tgt : Nat} {args : List (Nat × Nat)}
    (hterm : (p.insts[st.pc]'hinv.hpc_lt).isTerm = true)
    (htgt_lt : tgt < p.numBlocks)
    (hsucc : tgt ∈ (p.insts[st.pc]'hinv.hpc_lt).succs)
    (hedge : checkEdge p idom tgt st.pc args true = .ok) :
    ∃ writes nextPc,
      evalPhiSources st.env st.pc args = .ok writes ∧
      blockStart p tgt = some nextPc ∧
      StateInv p { pc := nextPc, blk := tgt, env := applyPhiWrites st.env writes, trace := st.trace ++ [tgt] } := by
  obtain ⟨hnd, hall, hlenEq⟩ := (checkEdge_ok_iff p idom tgt st.pc args true).mp hedge
  have hsrcDef : ∀ pair ∈ args, (st.env pair.2).isSome = true := by
    intro pair hpair
    have hp := (List.all_eq_true.mp hall) pair hpair
    cases hd : p.insts[pair.1]? with
    | none => simp [hd] at hp
    | some dInst =>
        simp only [hd, Bool.and_eq_true, ssaOkMode, ↓reduceIte] at hp
        exact stateInv_ssaOkG15_defined hv hinv hp.2
  obtain ⟨writes, hwrites, hmapEq⟩ := evalPhiSources_ok_of_defined st.env st.pc args hsrcDef
  obtain ⟨nextPc, hstart⟩ := hlay.every_blk_nonempty tgt htgt_lt
  obtain ⟨hnext_lt, hnext_blk, hnext_first⟩ := blockStart_some_spec hstart
  have hsub : ∀ a ∈ args.map Prod.fst, a ∈ blockParamIndices p tgt := by
    intro a ha
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp ha
    have hp := (List.all_eq_true.mp hall) pair hpair
    cases hd : p.insts[pair.1]? with
    | none => simp [hd] at hp
    | some dInst =>
        have hlt := lt_length_of_getElem?_eq_some hd
        have hdeq := getElem_eq_of_getElem?_eq_some hd hlt
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hp
        exact (mem_blockParamIndices_iff p tgt pair.1).mpr ⟨hlt, hdeq ▸ hp.1.2, hdeq ▸ hp.1.1⟩
  have hsurj := nodup_subset_length_eq_mem hnd hsub (by simp [hlenEq])
  have hedgeCfg : CfgEdge p st.blk tgt :=
    ⟨by rw [← hinv.hpc_blk]; exact hlay.blk_lt st.pc hinv.hpc_lt,
     htgt_lt, ⟨st.pc, hinv.hpc_lt, hinv.hpc_blk, hsucc⟩⟩
  refine ⟨writes, nextPc, hwrites, hstart,
    ⟨hinv.hpath.snoc hedgeCfg, hnext_lt, hnext_blk, ?_, ?_, ?_⟩⟩
  · intro u hu hult hublk _; exact False.elim (hnext_first u hu hult hublk)
  · intro b hb hbne u hult hublk hprod
    rcases List.mem_append.mp hb with htr | hlast
    · apply applyPhiWrites_preserves_isSome
      by_cases hbe : b = st.blk
      · subst hbe
        have hle := hlay.term_is_last_in_blk st.pc hinv.hpc_lt hterm u hult (hublk.trans hinv.hpc_blk.symm)
        have hneq : u ≠ st.pc := fun heq => by
          subst heq
          have hfalse := McuOp.term_not_producesVal (p.insts[st.pc]'hinv.hpc_lt).op hterm
          simp [McuInst.producesVal, hfalse] at hprod
        exact hinv.hcur u (by omega) hult hublk hprod
      · exact hinv.hprev b htr hbe u hult hublk hprod
    · simp at hlast; exact False.elim (hbne hlast)
  · intro u hult hublk hbp
    have hinArgs := hsurj u ((mem_blockParamIndices_iff p tgt u).mpr ⟨hult, hublk, hbp⟩)
    rw [← hmapEq] at hinArgs
    exact applyPhiWrites_mem_isSome st.env writes u hinArgs

/-- **Single-Step Soundness (`g15_step_preserves_inv`)**:
    Under a G15-validated program `validateMcuG15 p idom = .ok` and sound `ValidIdom p idom`,
    every step from a state satisfying `StateInv p st` NEVER faults. -/
theorem g15_step_preserves_inv {p : McuProg} {idom : List Int} (argVals : Nat → Int)
    (hv : ValidIdom p idom) (hval : validateMcuG15 p idom = .ok)
    {st : ExecState} (hinv : StateInv p st) :
    (∃ st', stepState p argVals st = .next st' ∧ StateInv p st') ∨
    (∃ v, stepState p argVals st = .returned v) := by
  unfold validateMcuG15 validateMcu at hval
  split at hval; · contradiction
  · split at hval
    · contradiction
    · split at hval
      · contradiction
      · rename_i _ _ hlayNot
        have hlayB : checkLayoutBool p = true := by
          cases hl : checkLayoutBool p with
          | true => rfl
          | false => simp [hl] at hlayNot
        have hlay := checkLayoutBool_sound hlayB
        have hchk := (checkAllInsts_ok_iff p idom true).mp hval st.pc hinv.hpc_lt
        have hpos : p.insts[st.pc]? = some (p.insts[st.pc]'hinv.hpc_lt) :=
          getElem?_pos p.insts st.pc hinv.hpc_lt
        have mkNext : ∀ (env' : ValEnv),
            (p.insts[st.pc]'hinv.hpc_lt).isTerm = false →
            (∀ u, (st.env u).isSome = true → (env' u).isSome = true) →
            ((p.insts[st.pc]'hinv.hpc_lt).producesVal = true → (env' st.pc).isSome = true) →
            StateInv p { pc := st.pc + 1, blk := st.blk, env := env', trace := st.trace } := by
          intro env' hnt hmono hdefPc
          obtain ⟨hnext_lt, hnext_blk⟩ := hlay.non_term_next_same_blk st.pc hinv.hpc_lt hnt
          refine ⟨hinv.hpath, hnext_lt, hnext_blk.trans hinv.hpc_blk, ?_, ?_, ?_⟩
          · intro u hu hult hublk hprod
            by_cases hup : u = st.pc
            · subst hup; exact hdefPc hprod
            · exact hmono u (hinv.hcur u (by dsimp only at hu; omega) hult hublk hprod)
          · intro b hb hbne u hult hublk hprod
            exact hmono u (hinv.hprev b hb hbne u hult hublk hprod)
          · intro u hult hublk hbp
            exact hmono u (hinv.hphi u hult hublk hbp)
        unfold stepState; rw [hpos]
        unfold checkInst at hchk; rw [hpos] at hchk
        cases hop : (p.insts[st.pc]'hinv.hpc_lt).op with
        | hostCall | softFloatF64 | portIo | unknownOp => simp [hop] at hchk
        | constI32 imm =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨_, rfl, mkNext (st.env.set st.pc imm) (by simp [McuInst.isTerm, hop, McuOp.isTerm])
              (ValEnv.set_preserves_isSome st.env st.pc imm) (fun _ => by simp [ValEnv.set_self])⟩
        | fnParam idx =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨_, rfl, mkNext (st.env.set st.pc (argVals idx)) (by simp [McuInst.isTerm, hop, McuOp.isTerm])
              (ValEnv.set_preserves_isSome st.env st.pc (argVals idx)) (fun _ => by simp [ValEnv.set_self])⟩
        | blockParam =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte]
            have hdef := hinv.hphi st.pc hinv.hpc_lt hinv.hpc_blk
              (by simp [McuInst.isBlockParam, hop, McuOp.isBlockParam])
            cases hvalPc : st.env st.pc with
            | none => simp [hvalPc] at hdef
            | some _ =>
                exact Or.inl ⟨_, rfl, mkNext st.env (by simp [McuInst.isTerm, hop, McuOp.isTerm])
                  (fun _ h => h) (fun _ => hdef)⟩
        | binOp kind a0 a1 =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte, ssaOkMode] at hchk ⊢
            have hs : ssaOkG15 p idom a0 st.pc = true ∧ ssaOkG15 p idom a1 st.pc = true := by
              split at hchk
              · rename_i hb; exact Bool.and_eq_true _ _ |>.mp hb
              · contradiction
            have h0 := stateInv_ssaOkG15_defined hv hinv hs.1
            have h1 := stateInv_ssaOkG15_defined hv hinv hs.2
            cases hv0 : st.env a0 with
            | none => simp [hv0] at h0
            | some v0 => cases hv1 : st.env a1 with
                | none => simp [hv1] at h1
                | some v1 =>
                    simp only [readSsa, hv0, hv1]
                    exact Or.inl ⟨_, rfl, mkNext (st.env.set st.pc (evalBinOp kind v0 v1))
                      (by simp [McuInst.isTerm, hop, McuOp.isTerm])
                      (ValEnv.set_preserves_isSome st.env st.pc _) (fun _ => by simp [ValEnv.set_self])⟩
        | select c t f =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte, ssaOkMode] at hchk ⊢
            have hs : ssaOkG15 p idom c st.pc = true ∧ ssaOkG15 p idom t st.pc = true ∧
                ssaOkG15 p idom f st.pc = true := by
              split at hchk
              · rename_i ha; simp only [Bool.and_eq_true] at ha; exact ⟨ha.1.1, ha.1.2, ha.2⟩
              · contradiction
            have hc := stateInv_ssaOkG15_defined hv hinv hs.1
            have ht := stateInv_ssaOkG15_defined hv hinv hs.2.1
            have hf := stateInv_ssaOkG15_defined hv hinv hs.2.2
            cases hvc : st.env c with
            | none => simp [hvc] at hc
            | some vc => cases hvt : st.env t with
                | none => simp [hvt] at ht
                | some vt => cases hvf : st.env f with
                    | none => simp [hvf] at hf
                    | some vf =>
                        simp only [readSsa, hvc, hvt, hvf]
                        exact Or.inl ⟨_, rfl, mkNext (st.env.set st.pc (if vc != 0 then vt else vf))
                          (by simp [McuInst.isTerm, hop, McuOp.isTerm])
                          (ValEnv.set_preserves_isSome st.env st.pc _) (fun _ => by simp [ValEnv.set_self])⟩
        | ret v =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte, ssaOkMode] at hchk ⊢
            have hs : ssaOkG15 p idom v st.pc = true := by split at hchk <;> first | assumption | contradiction
            have hdef := stateInv_ssaOkG15_defined hv hinv hs
            cases hrv : st.env v with
            | none => simp [hrv] at hdef
            | some rv => simp only [readSsa, hrv]; exact Or.inr ⟨rv, rfl⟩
        | jmp tgt args =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
            have htgt : tgt < p.numBlocks ∧ checkEdge p idom tgt st.pc args true = .ok := by
              split at hchk; · contradiction
              · rename_i hge; exact ⟨Nat.lt_of_not_le hge, hchk⟩
            obtain ⟨writes, nextPc, hwrites, hstart, hinv'⟩ :=
              jump_edge_preserves_inv hv hlay hinv (by simp [McuInst.isTerm, hop, McuOp.isTerm])
                htgt.1 (by simp [McuInst.succs, hop, McuOp.succs]) htgt.2
            simp only [hwrites, hstart]
            exact Or.inl ⟨_, rfl, hinv'⟩
        | brIf c tBlk fBlk tArgs fArgs =>
            simp only [hop] at hchk ⊢
            have htyF : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) = false := by
              cases hty : ((p.insts[st.pc]'hinv.hpc_lt).vty == .f64) <;> simp [hty] at hchk ⊢
            simp only [htyF, Bool.false_eq_true, ↓reduceIte, ssaOkMode] at hchk ⊢
            have hcondOk : ssaOkG15 p idom c st.pc = true := by
              split at hchk; · contradiction
              · rename_i hc; cases hcc : ssaOkG15 p idom c st.pc <;> simp [hcc] at hc ⊢
            simp only [hcondOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            have hblksOk : tBlk < p.numBlocks ∧ fBlk < p.numBlocks := by
              split at hchk; · contradiction
              · rename_i hbad; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
            have hblksF : (tBlk ≥ p.numBlocks || fBlk ≥ p.numBlocks) = false := by
              simp [Nat.not_le.mpr hblksOk.1, Nat.not_le.mpr hblksOk.2]
            simp only [hblksF, Bool.false_eq_true, ↓reduceIte] at hchk
            have hedgesOk : checkEdge p idom tBlk st.pc tArgs true = .ok ∧
                checkEdge p idom fBlk st.pc fArgs true = .ok := by
              split at hchk
              · rename_i hne; exact False.elim ((bne_iff_ne.mp hne) hchk)
              · rename_i heq
                have hr1 : checkEdge p idom tBlk st.pc tArgs true = .ok := by
                  cases hr : checkEdge p idom tBlk st.pc tArgs true <;> simp [hr] at heq ⊢
                exact ⟨hr1, hchk⟩
            have hcDef := stateInv_ssaOkG15_defined hv hinv hcondOk
            cases hvc : st.env c with
            | none => simp [hvc] at hcDef
            | some vc =>
                simp only [readSsa, hvc]
                by_cases hbr : vc != 0
                · simp only [hbr, ↓reduceIte]
                  obtain ⟨writes, nextPc, hwrites, hstart, hinv'⟩ :=
                    jump_edge_preserves_inv hv hlay hinv (by simp [McuInst.isTerm, hop, McuOp.isTerm])
                      hblksOk.1 (by simp [McuInst.succs, hop, McuOp.succs]) hedgesOk.1
                  simp only [hwrites, hstart]; exact Or.inl ⟨_, rfl, hinv'⟩
                · have hbrF : (vc != 0) = false := Bool.eq_false_iff.mpr hbr
                  simp only [hbrF, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨writes, nextPc, hwrites, hstart, hinv'⟩ :=
                    jump_edge_preserves_inv hv hlay hinv (by simp [McuInst.isTerm, hop, McuOp.isTerm])
                      hblksOk.2 (by simp [McuInst.succs, hop, McuOp.succs]) hedgesOk.2
                  simp only [hwrites, hstart]; exact Or.inl ⟨_, rfl, hinv'⟩

theorem initState_satisfies_inv {p : McuProg} {idom : List Int}
    (hval : validateMcuG15 p idom = .ok) :
    ∃ st0, initState p = some st0 ∧ StateInv p st0 := by
  unfold validateMcuG15 validateMcu at hval
  split at hval; · contradiction
  · split at hval
    · contradiction
    · split at hval
      · contradiction
      · rename_i _ _ hlayNot
        have hlayB : checkLayoutBool p = true := by
          cases hl : checkLayoutBool p <;> simp [hl] at hlayNot ⊢
        have hlay := checkLayoutBool_sound hlayB
        obtain ⟨pc0, hstart⟩ := hlay.every_blk_nonempty 0 hlay.nonempty_blocks
        obtain ⟨hpc_lt, hpc_blk, hpc_first⟩ := blockStart_some_spec hstart
        refine ⟨{ pc := pc0, blk := 0, env := ValEnv.empty, trace := [0] }, by simp [initState, hstart], ?_⟩
        refine ⟨CfgPath.nil hlay.nonempty_blocks, hpc_lt, hpc_blk, ?_, ?_, ?_⟩
        · intro u hu hult hublk _; exact False.elim (hpc_first u hu hult hublk)
        · intro b hb hbne; simp at hb; exact False.elim (hbne hb)
        · intro u hult hublk hbp
          have hchk := (checkAllInsts_ok_iff p idom true).mp hval u hult
          unfold checkInst at hchk
          rw [getElem?_pos p.insts u hult] at hchk
          cases hop : (p.insts[u]).op with
          | blockParam =>
              simp only [hop] at hchk
              split at hchk; · contradiction
              · simp [hublk] at hchk
          | _ => simp [McuInst.isBlockParam, hop, McuOp.isBlockParam] at hbp

theorem g15_runFuel_preserves_inv {p : McuProg} {idom : List Int} (argVals : Nat → Int)
    (hv : ValidIdom p idom) (hval : validateMcuG15 p idom = .ok) :
    ∀ fuel st, StateInv p st →
      (∀ f, runFuel p argVals fuel st ≠ .fault f) ∧
      (∀ st', runFuel p argVals fuel st = .outOfFuel st' → StateInv p st') := by
  intro fuel
  induction fuel with
  | zero =>
      intro st hinv
      exact ⟨fun _ h => by simp [runFuel] at h, fun st' h => by simp [runFuel] at h; subst h; exact hinv⟩
  | succ f' ih =>
      intro st hinv
      rcases g15_step_preserves_inv argVals hv hval hinv with ⟨st1, hstep, hinv1⟩ | ⟨v, hstep⟩
      · simp only [runFuel, hstep]; exact ih st1 hinv1
      · simp only [runFuel, hstep]; exact ⟨fun _ h => by contradiction, fun _ h => by contradiction⟩

/-- **MAIN THEOREM 1 (Universal Reachable-Path SSA Soundness)**:
    For ANY Low-ZIR MCU program `p` accepted by `validateMcuG15 p idom = .ok` with a sound
    `ValidIdom p idom`, ANY inputs `argVals`, and ANY `fuel`, execution NEVER faults. -/
theorem g15_execFuel_never_faults {p : McuProg} {idom : List Int}
    (hv : ValidIdom p idom) (hval : validateMcuG15 p idom = .ok)
    (argVals : Nat → Int) (fuel : Nat) (f : ExecFault) :
    execFuel p argVals fuel ≠ .fault f := by
  obtain ⟨st0, hinit, hinv0⟩ := initState_satisfies_inv hval
  unfold execFuel; rw [hinit]
  exact (g15_runFuel_preserves_inv argVals hv hval fuel st0 hinv0).1 f

/-- **MAIN THEOREM 2 (Unreachable Basic Blocks Are Never Executed)**:
    Along ANY execution prefix of a G15-validated program, no unreachable block `u` is
    EVER entered or appears in the execution trace. -/
theorem g15_unreachable_never_executed {p : McuProg} {idom : List Int}
    (hv : ValidIdom p idom) (hval : validateMcuG15 p idom = .ok)
    (argVals : Nat → Int) (fuel : Nat) {st : ExecState}
    (hrun : execFuel p argVals fuel = .outOfFuel st)
    {u : Nat} (hunreach : Unreachable p u) :
    st.blk ≠ u ∧ u ∉ st.trace := by
  obtain ⟨st0, hinit, hinv0⟩ := initState_satisfies_inv hval
  unfold execFuel at hrun; rw [hinit] at hrun
  have hinv := (g15_runFuel_preserves_inv argVals hv hval fuel st0 hinv0).2 st hrun
  have hnotin := unreachable_never_on_entry_path hunreach hinv.hpath
  exact ⟨fun heq => hnotin (heq ▸ hinv.hpath.last_mem), hnotin⟩

/-! ============================================================================
    PART 6: UNIVERSAL REJECTION OF EVERY REACHABLE USE-BEFORE-DEF & MASTER THEOREM
    ============================================================================ -/

theorem validateMcuG15_checkInst_ok {p : McuProg} {idom : List Int}
    (hval : validateMcuG15 p idom = .ok) {i : Nat} (hi : i < p.insts.length) :
    checkInst p idom i true = .ok := by
  unfold validateMcuG15 validateMcu at hval
  split at hval; · contradiction
  · split at hval
    · contradiction
    · split at hval
      · contradiction
      · exact (checkAllInsts_ok_iff p idom true).mp hval i hi

theorem checkInst_ok_uses_ssaOkG15 {p : McuProg} {idom : List Int} {i : Nat} {inst : McuInst}
    (hi : p.insts[i]? = some inst) (hchk : checkInst p idom i true = .ok)
    {u : Nat} (hu : u ∈ inst.uses) :
    ssaOkG15 p idom u i = true := by
  unfold checkInst at hchk; rw [hi] at hchk
  cases hop : inst.op with
  | constI32 _ | fnParam _ | blockParam | jmp _ _ | hostCall | softFloatF64 | portIo | unknownOp =>
      simp [McuInst.uses, hop, McuOp.uses] at hu
  | binOp _ a0 a1 =>
      simp only [hop] at hchk
      split at hchk; · contradiction
      · simp only [ssaOkMode, ↓reduceIte] at hchk
        split at hchk
        · rename_i hb; simp only [Bool.and_eq_true] at hb
          simp [McuInst.uses, hop, McuOp.uses] at hu
          rcases hu with rfl | rfl
          · exact hb.1
          · exact hb.2
        · contradiction
  | select c t f =>
      simp only [hop] at hchk
      split at hchk; · contradiction
      · simp only [ssaOkMode, ↓reduceIte] at hchk
        split at hchk
        · rename_i ha; simp only [Bool.and_eq_true] at ha
          simp [McuInst.uses, hop, McuOp.uses] at hu
          rcases hu with rfl | rfl | rfl
          · exact ha.1.1
          · exact ha.1.2
          · exact ha.2
        · contradiction
  | ret v =>
      simp only [hop] at hchk
      split at hchk; · contradiction
      · simp only [ssaOkMode, ↓reduceIte] at hchk
        split at hchk
        · rename_i hv; simp [McuInst.uses, hop, McuOp.uses] at hu; subst hu; exact hv
        · contradiction
  | brIf c _ _ _ _ =>
      simp only [hop] at hchk
      split at hchk; · contradiction
      · simp only [ssaOkMode, ↓reduceIte] at hchk
        split at hchk; · contradiction
        · rename_i hc; simp [McuInst.uses, hop, McuOp.uses] at hu
          subst hu
          cases hcc : ssaOkG15 p idom u i <;> simp [hcc] at hc ⊢

theorem checkInst_ok_edge_src_ssaOkG15 {p : McuProg} {idom : List Int} {i : Nat} {inst : McuInst}
    (hi : p.insts[i]? = some inst) (hchk : checkInst p idom i true = .ok)
    {tgt : Nat} {args : List (Nat × Nat)} {dst src : Nat}
    (hedge : (tgt, args) ∈ inst.edges) (hpair : (dst, src) ∈ args) :
    ssaOkG15 p idom src i = true := by
  have extractEdge : ∀ t a, checkEdge p idom t i a true = .ok → (dst, src) ∈ a →
      ssaOkG15 p idom src i = true := by
    intro t a hce hp
    have ⟨_, hall, _⟩ := (checkEdge_ok_iff p idom t i a true).mp hce
    have hmem := (List.all_eq_true.mp hall) (dst, src) hp
    cases hd : p.insts[dst]? with
    | none => simp [hd] at hmem
    | some dInst =>
        simp only [hd, Bool.and_eq_true, ssaOkMode, ↓reduceIte] at hmem
        exact hmem.2
  unfold checkInst at hchk; rw [hi] at hchk
  cases hop : inst.op with
  | jmp t a =>
      simp [McuInst.edges, hop, McuOp.edges] at hedge
      rcases hedge with ⟨rfl, rfl⟩
      simp only [hop] at hchk
      split at hchk; · contradiction
      · split at hchk
        · contradiction
        · exact extractEdge tgt args hchk hpair
  | brIf _ tBlk fBlk tArgs fArgs =>
      simp only [hop] at hchk
      split at hchk; · contradiction
      · split at hchk
        · contradiction
        · split at hchk
          · contradiction
          · split at hchk
            · rename_i hne; exact False.elim ((bne_iff_ne.mp hne) hchk)
            · rename_i heq
              have hr1 : checkEdge p idom tBlk i tArgs true = .ok := by
                cases hr : checkEdge p idom tBlk i tArgs true <;> simp [hr] at heq ⊢
              simp [McuInst.edges, hop, McuOp.edges] at hedge
              rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact extractEdge tgt args hr1 hpair
              · exact extractEdge tgt args hchk hpair
  | _ => simp [McuInst.edges, hop, McuOp.edges] at hedge

/-- **MAIN THEOREM 3 (Strict Rejection of Reachable Same-Block Use-Before-Def)**. -/
theorem g15_rejects_reachable_same_block_use_before_def
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {u useI : Nat} {defInst useInst : McuInst}
    (hu : p.insts[u]? = some defInst) (huse : p.insts[useI]? = some useInst)
    (hreachUse : Reachable p useInst.blk) (hused : u ∈ useInst.uses)
    (hsame : defInst.blk = useInst.blk) (hle : useI ≤ u) :
    validateMcuG15 p idom ≠ .ok := by
  intro hval
  have hok := checkInst_ok_uses_ssaOkG15 huse
    (validateMcuG15_checkInst_ok hval (lt_length_of_getElem?_eq_some huse)) hused
  rw [ssaOkG15_rejects_reachable_same_block_use_before_def hv hu huse hreachUse hsame hle] at hok
  contradiction

/-- **MAIN THEOREM 4 (Strict Rejection of Reachable Non-Dominated Cross-Block Use)**. -/
theorem g15_rejects_reachable_non_dominated_cross_block_use
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {u useI : Nat} {defInst useInst : McuInst}
    (hu : p.insts[u]? = some defInst) (huse : p.insts[useI]? = some useInst)
    (hreachUse : Reachable p useInst.blk) (hused : u ∈ useInst.uses)
    (hne : defInst.blk ≠ useInst.blk) (hndom : ¬ GraphDom p defInst.blk useInst.blk) :
    validateMcuG15 p idom ≠ .ok := by
  intro hval
  have hok := checkInst_ok_uses_ssaOkG15 huse
    (validateMcuG15_checkInst_ok hval (lt_length_of_getElem?_eq_some huse)) hused
  rw [ssaOkG15_rejects_non_dominating_reachable_def hv hu huse hreachUse hne hndom] at hok
  contradiction

/-- **MAIN THEOREM 5 (Strict Rejection of Reachable Use of Unreachable Def)**. -/
theorem g15_rejects_reachable_use_of_unreachable_def
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {u useI : Nat} {defInst useInst : McuInst}
    (hu : p.insts[u]? = some defInst) (huse : p.insts[useI]? = some useInst)
    (hreachUse : Reachable p useInst.blk) (hunreachDef : Unreachable p defInst.blk)
    (hused : u ∈ useInst.uses) :
    validateMcuG15 p idom ≠ .ok := by
  intro hval
  have hok := checkInst_ok_uses_ssaOkG15 huse
    (validateMcuG15_checkInst_ok hval (lt_length_of_getElem?_eq_some huse)) hused
  rw [ssaOkG15_rejects_unreachable_def_for_reachable_use hv hu huse hreachUse hunreachDef] at hok
  contradiction

/-- **MAIN THEOREM 6 (Strict Rejection of Reachable Phi-Edge Use-Before-Def)**. -/
theorem g15_rejects_reachable_phi_edge_use_before_def
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom)
    {src curI tgt dst : Nat} {args : List (Nat × Nat)} {defInst termInst : McuInst}
    (hsrc : p.insts[src]? = some defInst) (hcur : p.insts[curI]? = some termInst)
    (hreachCur : Reachable p termInst.blk)
    (hedge : (tgt, args) ∈ termInst.edges) (hpair : (dst, src) ∈ args)
    (hbad : (defInst.blk = termInst.blk ∧ curI ≤ src) ∨
            Unreachable p defInst.blk ∨
            (defInst.blk ≠ termInst.blk ∧ ¬ GraphDom p defInst.blk termInst.blk)) :
    validateMcuG15 p idom ≠ .ok := by
  intro hval
  have hok := checkInst_ok_edge_src_ssaOkG15 hcur
    (validateMcuG15_checkInst_ok hval (lt_length_of_getElem?_eq_some hcur)) hedge hpair
  rcases hbad with ⟨hsame, hle⟩ | hunreach | ⟨hne, hndom⟩
  · rw [ssaOkG15_rejects_reachable_same_block_use_before_def hv hsrc hcur hreachCur hsame hle] at hok
    contradiction
  · rw [ssaOkG15_rejects_unreachable_def_for_reachable_use hv hsrc hcur hreachCur hunreach] at hok
    contradiction
  · rw [ssaOkG15_rejects_non_dominating_reachable_def hv hsrc hcur hreachCur hne hndom] at hok
    contradiction

/-- **MASTER END-TO-END THEOREM (`mcu_g15_unreachable_block_ssa_master_sound`)**:
    For ANY Low-ZIR MCU program `p` with a sound dominator tree `ValidIdom p idom`:
    1. Vacuous Dominance Soundness: `mcuDominatesG15 idom d u = true → GraphDom p d u`.
    2. Monotone Compatibility: `validateMcuStrict p idom = .ok → validateMcuG15 p idom = .ok`.
    3. Zero Runtime SSA Faults on All Reachable Execution Paths.
    4. Unreachable Dead-Code Isolation (unreachable blocks are never executed).
    5. Complete Rejection of Every Reachable Use-Before-Def (same-block, unreachable-def,
       and non-dominating cross-block). -/
theorem mcu_g15_unreachable_block_ssa_master_sound
    {p : McuProg} {idom : List Int} (hv : ValidIdom p idom) :
    (∀ d u, mcuDominatesG15 idom d u = true → GraphDom p d u) ∧
    (validateMcuStrict p idom = .ok → validateMcuG15 p idom = .ok) ∧
    (validateMcuG15 p idom = .ok →
      ∀ argVals fuel f, execFuel p argVals fuel ≠ .fault f) ∧
    (validateMcuG15 p idom = .ok →
      ∀ argVals fuel st u,
        execFuel p argVals fuel = .outOfFuel st →
        Unreachable p u → st.blk ≠ u ∧ u ∉ st.trace) ∧
    (∀ (u useI : Nat) (defInst useInst : McuInst),
      p.insts[u]? = some defInst →
      p.insts[useI]? = some useInst →
      Reachable p useInst.blk →
      u ∈ useInst.uses →
      ((defInst.blk = useInst.blk ∧ useI ≤ u) ∨
       Unreachable p defInst.blk ∨
       (defInst.blk ≠ useInst.blk ∧ ¬ GraphDom p defInst.blk useInst.blk)) →
      validateMcuG15 p idom ≠ .ok) := by
  refine ⟨fun _ _ h => mcuDominatesG15_sound hv h,
    validateMcuG15_subsumes_strict p idom,
    fun hval argVals fuel f => g15_execFuel_never_faults hv hval argVals fuel f,
    fun hval argVals fuel st u hrun hunreach => g15_unreachable_never_executed hv hval argVals fuel hrun hunreach,
    ?_⟩
  intro u useI defInst useInst hu huse hreach hused hbad
  rcases hbad with ⟨hsame, hle⟩ | hunreach | ⟨hne, hndom⟩
  · exact g15_rejects_reachable_same_block_use_before_def hv hu huse hreach hused hsame hle
  · exact g15_rejects_reachable_use_of_unreachable_def hv hu huse hreach hunreach hused
  · exact g15_rejects_reachable_non_dominated_cross_block_use hv hu huse hreach hused hne hndom

/-! ============================================================================
    PART 7: CONCRETE POSITIVE WITNESSES & ADVERSARIAL NEGATIVE CONTROLS
    ============================================================================ -/

def mkI32 (b : Nat) (op : McuOp) : McuInst := { blk := b, vty := .i32, op := op }

/-- **Positive Witness 1**: Unreachable Block 1 has BOTH forward-use (`v3 > 2`) and self-use (`v2 = 2`).
    Legacy G7 rejects (`.badOperand`), G15 accepts (`.ok`), and execution returns `42`. -/
def progUnreachForwardSelf : McuProg :=
  { numBlocks := 2, maxParams := 0
    insts := [
      mkI32 0 (.constI32 42),
      mkI32 0 (.ret 0),
      mkI32 1 (.binOp .add 3 2),
      mkI32 1 (.constI32 7),
      mkI32 1 (.ret 2)
    ] }

theorem pos_unreachable_forward_and_self_use_accepted_g15 :
    validateMcuStrict progUnreachForwardSelf [0, -1] = .badOperand ∧
    validateMcuG15 progUnreachForwardSelf [0, -1] = .ok ∧
    execFuel progUnreachForwardSelf (fun _ => 0) 16 = .returned 42 :=
  ⟨by decide, by decide, rfl⟩

/-- **Positive Witness 2**: Reachable diamond + unreachable Block 4 using BOTH sibling branches.
    Legacy G7 rejects, G15 accepts, and execution returns `10` / `20` on the two paths. -/
def progDiamondDeadUse : McuProg :=
  { numBlocks := 5, maxParams := 1
    insts := [
      mkI32 0 (.fnParam 0),
      mkI32 0 (.brIf 0 1 2 [] []),
      mkI32 1 (.constI32 10),
      mkI32 1 (.jmp 3 [(6, 2)]),
      mkI32 2 (.constI32 20),
      mkI32 2 (.jmp 3 [(6, 4)]),
      mkI32 3 .blockParam,
      mkI32 3 (.ret 6),
      mkI32 4 (.binOp .add 2 4),
      mkI32 4 (.ret 8)
    ] }

theorem pos_diamond_with_unreachable_cross_branch_use_g15 :
    validateMcuStrict progDiamondDeadUse [0, 0, 0, 0, -1] = .badOperand ∧
    validateMcuG15 progDiamondDeadUse [0, 0, 0, 0, -1] = .ok ∧
    execFuel progDiamondDeadUse (fun _ => 1) 32 = .returned 10 ∧
    execFuel progDiamondDeadUse (fun _ => 0) 32 = .returned 20 :=
  ⟨by decide, by decide, rfl, rfl⟩

/-- **Positive Witness 3**: Unreachable self-loop Block 1 with a `blockParam` phi.
    Legacy G7 rejects, G15 accepts, and execution computes `arg0 + 1 = 42`. -/
def progUnreachLoop : McuProg :=
  { numBlocks := 2, maxParams := 1
    insts := [
      mkI32 0 (.fnParam 0),
      mkI32 0 (.constI32 1),
      mkI32 0 (.binOp .add 0 1),
      mkI32 0 (.ret 2),
      mkI32 1 .blockParam,
      mkI32 1 (.binOp .add 4 4),
      mkI32 1 (.jmp 1 [(4, 5)])
    ] }

theorem pos_unreachable_self_loop_phi_accepted_g15 :
    validateMcuStrict progUnreachLoop [0, -1] = .badOperand ∧
    validateMcuG15 progUnreachLoop [0, -1] = .ok ∧
    execFuel progUnreachLoop (fun _ => 41) 16 = .returned 42 :=
  ⟨by decide, by decide, rfl⟩

/-- **Positive Witness 4**: Valid reachable counted loop (`0 + 1 = 1`).
    BOTH legacy G7 and G15 accept, and execution returns `1`. -/
def progReachableLoop : McuProg :=
  { numBlocks := 3, maxParams := 0
    insts := [
      mkI32 0 (.constI32 0),
      mkI32 0 (.constI32 2),
      mkI32 0 (.constI32 1),
      mkI32 0 (.jmp 1 [(4, 0), (5, 0)]),
      mkI32 1 .blockParam,
      mkI32 1 .blockParam,
      mkI32 1 (.binOp .add 5 4),
      mkI32 1 (.binOp .add 4 2),
      mkI32 1 (.binOp .cmpLt 7 1),
      mkI32 1 (.brIf 8 1 2 [(4, 7), (5, 6)] [(10, 6)]),
      mkI32 2 .blockParam,
      mkI32 2 (.ret 10)
    ] }

theorem pos_reachable_counted_loop_accepted_both :
    validateMcuStrict progReachableLoop [0, 0, 1] = .ok ∧
    validateMcuG15 progReachableLoop [0, 0, 1] = .ok ∧
    execFuel progReachableLoop (fun _ => 0) 24 = .returned 1 := by
  refine ⟨by decide, by decide, ?_⟩
  simp [execFuel, initState, blockStart, blockStart.go, progReachableLoop, mkI32,
    runFuel, stepState, readSsa, evalBinOp, evalPhiSources, applyPhiWrites, ValEnv.set]

/-- **Negative Control 1**: Reachable same-block forward use (`v1` read at `0`). -/
def progNegForwardUse : McuProg :=
  { numBlocks := 1, maxParams := 0
    insts := [mkI32 0 (.binOp .add 1 1), mkI32 0 (.constI32 5), mkI32 0 (.ret 0)] }

theorem neg_reachable_same_block_forward_use_rejected :
    validateMcuG15 progNegForwardUse [0] = .badOperand ∧
    execFuel progNegForwardUse (fun _ => 0) 16 = .fault (.useBeforeDef 0 1) :=
  ⟨by decide, rfl⟩

/-- **Negative Control 2**: Reachable same-block self-use (`v0 = add v0 v0`). -/
def progNegSelfUse : McuProg :=
  { numBlocks := 1, maxParams := 0
    insts := [mkI32 0 (.binOp .add 0 0), mkI32 0 (.ret 0)] }

theorem neg_reachable_same_block_self_use_rejected :
    validateMcuG15 progNegSelfUse [0] = .badOperand ∧
    execFuel progNegSelfUse (fun _ => 0) 16 = .fault (.useBeforeDef 0 0) :=
  ⟨by decide, rfl⟩

/-- **Negative Control 3**: Reachable sibling-branch use (Block 2 reads Block 1's `v2`). -/
def progNegSiblingUse : McuProg :=
  { numBlocks := 3, maxParams := 1
    insts := [
      mkI32 0 (.fnParam 0),
      mkI32 0 (.brIf 0 1 2 [] []),
      mkI32 1 (.constI32 99),
      mkI32 1 (.ret 2),
      mkI32 2 (.ret 2)
    ] }

theorem neg_reachable_sibling_branch_use_rejected :
    validateMcuG15 progNegSiblingUse [0, 0, 0] = .badOperand ∧
    execFuel progNegSiblingUse (fun _ => 0) 16 = .fault (.useBeforeDef 4 2) :=
  ⟨by decide, rfl⟩

/-- **Negative Control 4**: Reachable Block 0 reads `v1` defined in unreachable Block 1. -/
def progNegReachUsesUnreach : McuProg :=
  { numBlocks := 2, maxParams := 0
    insts := [mkI32 0 (.ret 1), mkI32 1 (.constI32 77), mkI32 1 (.ret 1)] }

theorem neg_reachable_uses_unreachable_def_rejected :
    validateMcuG15 progNegReachUsesUnreach [0, -1] = .badOperand ∧
    execFuel progNegReachUsesUnreach (fun _ => 0) 16 = .fault (.useBeforeDef 0 1) :=
  ⟨by decide, rfl⟩

/-- **Negative Control 5**: Reachable phi edge passes unreachable `v3` as source. -/
def progNegPhiEdgeBadSrc : McuProg :=
  { numBlocks := 3, maxParams := 0
    insts := [
      mkI32 0 (.jmp 1 [(1, 3)]),
      mkI32 1 .blockParam,
      mkI32 1 (.ret 1),
      mkI32 2 (.constI32 9),
      mkI32 2 (.ret 3)
    ] }

theorem neg_reachable_phi_edge_use_before_def_rejected :
    validateMcuG15 progNegPhiEdgeBadSrc [0, 0, -1] = .badEdge ∧
    execFuel progNegPhiEdgeBadSrc (fun _ => 0) 16 = .fault (.useBeforeDef 0 3) :=
  ⟨by decide, rfl⟩

/-- **Negative Control 6**: Structural defects in unreachable blocks are STILL rejected. -/
def progNegUnreachHostCall : McuProg :=
  { numBlocks := 2, maxParams := 0
    insts := [mkI32 0 (.constI32 1), mkI32 0 (.ret 0), mkI32 1 .hostCall, mkI32 1 (.ret 0)] }

def progNegUnreachNonValUse : McuProg :=
  { numBlocks := 2, maxParams := 0
    insts := [mkI32 0 (.constI32 1), mkI32 0 (.ret 0), mkI32 1 (.ret 1)] }

theorem neg_unreachable_structural_defects_still_rejected :
    validateMcuG15 progNegUnreachHostCall [0, -1] = .unsupportedHostCall ∧
    validateMcuG15 progNegUnreachNonValUse [0, -1] = .badOperand := by decide

/-- **Negative Control 7**: A buggy symmetric vacuous-dominance rule (`!reach useB || !reach defB`)
    wrongly claims unreachable Block 1 dominates reachable Block 0, whereas G15 rejects it and
    execution immediately faults with `.useBeforeDef 0 1`. -/
def mcuDominatesBuggySymmetric (idom : List Int) (defB useB : Nat) : Bool :=
  if defB ≥ idom.length || useB ≥ idom.length then false
  else if !idomReachable idom useB || !idomReachable idom defB then true
  else walkIdom idom defB idom.length useB

theorem neg_buggy_symmetric_vacuous_rule_faults :
    mcuDominatesBuggySymmetric [0, -1] 1 0 = true ∧
    mcuDominatesG15 [0, -1] 1 0 = false ∧
    execFuel progNegReachUsesUnreach (fun _ => 0) 16 = .fault (.useBeforeDef 0 1) :=
  ⟨by decide, by decide, rfl⟩

/-! ============================================================================
    STANDARD KERNEL CHECK (`#print axioms` ON ALL MAIN THEOREMS & CONTROLS)
    ============================================================================ -/

#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.graphDom_vacuous_of_unreachable
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.graphDom_unreachable_cannot_dom_reachable
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.strictGraphDom_implies_dom_pred
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.mcuDominatesG15_sound
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.mcuDominatesG15_eq_strict_on_reachable
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.ssaOkG15_eq_strict_on_reachable
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.ssaOkG15_subsumes_strict
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.nodup_subset_length_eq_mem
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.checkLayoutBool_sound
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.validateMcuG15_subsumes_strict
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.g15_step_preserves_inv
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.g15_execFuel_never_faults
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.g15_unreachable_never_executed
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.g15_rejects_reachable_same_block_use_before_def
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.g15_rejects_reachable_non_dominated_cross_block_use
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.g15_rejects_reachable_use_of_unreachable_def
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.g15_rejects_reachable_phi_edge_use_before_def
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.mcu_g15_unreachable_block_ssa_master_sound
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.pos_unreachable_forward_and_self_use_accepted_g15
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.pos_diamond_with_unreachable_cross_branch_use_g15
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.pos_unreachable_self_loop_phi_accepted_g15
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.pos_reachable_counted_loop_accepted_both
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.neg_reachable_same_block_forward_use_rejected
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.neg_reachable_same_block_self_use_rejected
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.neg_reachable_sibling_branch_use_rejected
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.neg_reachable_uses_unreachable_def_rejected
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.neg_reachable_phi_edge_use_before_def_rejected
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.neg_unreachable_structural_defects_still_rejected
#print axioms ZedVerify.McuG15UnreachableBlockSsaSound.neg_buggy_symmetric_vacuous_rule_faults

end ZedVerify.McuG15UnreachableBlockSsaSound
