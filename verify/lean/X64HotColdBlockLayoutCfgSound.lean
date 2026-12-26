/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Hot/Cold Basic-Block Layout Splitting & Branch Polarity Inversion CFG Trace Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64HotColdBlockLayoutCfgSound.lean
  Mirrors:
    - `zed/backend/x64_full/x64_cold_path_split.zed` (`cfg_reach`, `part_blks`, `mach_loops`,
      `emit_mach`, `x64_split_cold_ir`, `x64_verify_ir_cfg_equiv`, `x64_split_cold_mach`)
    - `zed/backend/x64_full/pgo_hot_cold_driver.zed` (hot-fallthrough block ordering, branch
      polarity inversion, cold `#err`/panic tail relocation, strict `@cryptosafe` exclusion)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs only;
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `partial`, zero `native_decide`) covering:

    Part 1 — x86-64 Condition Codes, CPU Flags & Branch Polarity Inversion (`X64CC.invert`)
    Part 2 — Basic-Block CFG, Cold `#err`/Panic Terminators & Abstract Trace Semantics
    Part 3 — Executable Reachability Closure, Loop-Header Protection & Hot/Cold Partitioning
    Part 4 — Physical Linear Machine Layout, Terminator Lowering & Single/Multi-Step Bisimulation
    Part 5 — End-to-End Hot/Cold Layout Splitting Pipeline, `@cryptosafe` Guard, IR CFG Isomorphism
             & Master Soundness Theorem
    Part 6 — Constructive Negative-Control Refutation Theorems (`¬ ...`, 7 counterexamples)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`, 6 witnesses) &
             Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`)
-/

namespace ZedVerify.X64HotColdBlockLayoutCfgSound

/-! =========================================================================
    PART 1: x86-64 CONDITION CODES, CPU FLAGS & BRANCH POLARITY INVERSION
    ========================================================================= -/

/-- All 16 x86-64 Jcc condition codes (`0x0..0xF`). -/
inductive X64CC where
  | o   -- 0x0: OF = 1
  | no  -- 0x1: OF = 0
  | b   -- 0x2: CF = 1
  | ae  -- 0x3: CF = 0
  | e   -- 0x4: ZF = 1
  | ne  -- 0x5: ZF = 0
  | be  -- 0x6: CF = 1 ∨ ZF = 1
  | a   -- 0x7: CF = 0 ∧ ZF = 0
  | s   -- 0x8: SF = 1
  | ns  -- 0x9: SF = 0
  | p   -- 0xA: PF = 1
  | np  -- 0xB: PF = 0
  | l   -- 0xC: SF ≠ OF
  | ge  -- 0xD: SF = OF
  | le  -- 0xE: ZF = 1 ∨ SF ≠ OF
  | g   -- 0xF: ZF = 0 ∧ SF = OF
  deriving DecidableEq, Repr, BEq

/-- Architectural x86-64 EFLAGS subset relevant to `Jcc`. -/
structure X64Flags where
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  pf : Bool
  deriving DecidableEq, Repr, BEq

/-- 4-bit x86-64 condition code encoding (`0..15`). -/
def X64CC.toCode : X64CC → Nat
  | .o  => 0
  | .no => 1
  | .b  => 2
  | .ae => 3
  | .e  => 4
  | .ne => 5
  | .be => 6
  | .a  => 7
  | .s  => 8
  | .ns => 9
  | .p  => 10
  | .np => 11
  | .l  => 12
  | .ge => 13
  | .le => 14
  | .g  => 15

/-- Exact x86-64 condition-code polarity inversion (`cc ^ 1`). -/
def X64CC.invert : X64CC → X64CC
  | .o  => .no
  | .no => .o
  | .b  => .ae
  | .ae => .b
  | .e  => .ne
  | .ne => .e
  | .be => .a
  | .a  => .be
  | .s  => .ns
  | .ns => .s
  | .p  => .np
  | .np => .p
  | .l  => .ge
  | .ge => .l
  | .le => .g
  | .g  => .le

/-- Exact Intel SDM x86-64 `Jcc` flag predicate evaluation. -/
def evalCC (cc : X64CC) (f : X64Flags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .p  => f.pf
  | .np => !f.pf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

/-- Theorem 1: Condition-code polarity inversion is an exact involution. -/
theorem invert_involutive (cc : X64CC) : cc.invert.invert = cc := by
  cases cc <;> rfl

/-- Theorem 2: Polarity inversion never fixes any condition code. -/
theorem invert_ne_self (cc : X64CC) : cc.invert ≠ cc := by
  cases cc <;> decide

/-- Theorem 3: `X64CC.invert` matches bit-0 XOR (`cc ^ 1`) used in `emit_mach`. -/
theorem invert_toCode_xor1 (cc : X64CC) : cc.invert.toCode = cc.toCode ^^^ 1 := by
  cases cc <;> decide

/-- Theorem 4: Inverted condition code evaluates to the exact Boolean negation under all flags. -/
theorem evalCC_invert (cc : X64CC) (f : X64Flags) : evalCC cc.invert f = !(evalCC cc f) := by
  cases f with
  | mk cf zf sf of pf =>
    cases cc <;> cases cf <;> cases zf <;> cases sf <;> cases of <;> cases pf <;> rfl

/-- Theorem 5: Equivalence characterization of inverted branch evaluation. -/
theorem evalCC_invert_iff (cc : X64CC) (f : X64Flags) :
    evalCC cc.invert f = true ↔ evalCC cc f = false := by
  rw [evalCC_invert]
  cases evalCC cc f <;> simp

/-! =========================================================================
    PART 2: BASIC-BLOCK CFG, COLD `#err`/PANIC BLOCKS & TRACE SEMANTICS
    ========================================================================= -/

/-- Basic block identifier (0 is the function entry block). -/
abbrev BlockId := Nat

/-- Failure / `#err` / panic atom tag (e.g., `#outOfBounds`, `#divByZero`, `#err`). -/
abbrev ErrTag := Nat

/-- Abstract basic-block terminator before physical layout lowering. -/
inductive CfgTerm where
  | ret (val : Int)
  | panic (tag : ErrTag)
  | fallthrough (nxt : BlockId)
  | jmp (tgt : BlockId)
  | jcc (cc : X64CC) (taken : BlockId) (fall : BlockId)
  deriving DecidableEq, Repr, BEq

/-- One basic block in an x86-64 function CFG. -/
structure CfgBlock where
  id : BlockId
  bodyTag : Nat
  isColdTrap : Bool
  term : CfgTerm
  deriving DecidableEq, Repr, BEq

/-- Abstract x86-64 function CFG with `@cryptosafe` attribute. -/
structure Cfg where
  blocks : List CfgBlock
  cryptosafe : Bool
  deriving DecidableEq, Repr, BEq

/-- Look up basic block `b` by index. -/
def Cfg.getBlock (g : Cfg) (b : BlockId) : Option CfgBlock :=
  g.blocks[b]?

/-- Outgoing CFG successor block IDs of a terminator. -/
def CfgTerm.succs : CfgTerm → List BlockId
  | .ret _ => []
  | .panic _ => []
  | .fallthrough n => [n]
  | .jmp t => [t]
  | .jcc _ t f => [t, f]

/-- Outgoing CFG successors of block `b` in `g`. -/
def Cfg.succs (g : Cfg) (b : BlockId) : List BlockId :=
  match g.getBlock b with
  | none => []
  | some blk => blk.term.succs

/-- Well-formedness of a function CFG: non-empty, canonical IDs, in-bounds targets. -/
structure Cfg.WellFormed (g : Cfg) : Prop where
  nonempty : 0 < g.blocks.length
  id_eq_idx : ∀ i (hi : i < g.blocks.length), (g.blocks[i]'hi).id = i
  succs_in_bounds : ∀ b, b < g.blocks.length → ∀ s ∈ g.succs b, s < g.blocks.length

/-- Result of executing a single basic-block terminator. -/
inductive StepResult where
  | next (b : BlockId)
  | haltedRet (v : Int)
  | haltedPanic (tag : ErrTag)
  | fault
  deriving DecidableEq, Repr, BEq

/-- Final outcome of a bounded CFG or machine-layout execution trace. -/
inductive TraceOutcome where
  | ret (v : Int)
  | panic (tag : ErrTag)
  | fault
  | outOfFuel
  deriving DecidableEq, Repr, BEq

/-- Exact observable CFG execution trace: visited `(blockId, bodyTag)` sequence + outcome. -/
structure ExecTrace where
  visited : List (BlockId × Nat)
  outcome : TraceOutcome
  deriving DecidableEq, Repr, BEq

/-- Evaluate an abstract CFG terminator under CPU flags `f`. -/
def evalTerm (t : CfgTerm) (f : X64Flags) : StepResult :=
  match t with
  | .ret v => .haltedRet v
  | .panic tag => .haltedPanic tag
  | .fallthrough n => .next n
  | .jmp tgt => .next tgt
  | .jcc cc tb fb => if evalCC cc f then .next tb else .next fb

/-- Single-step abstract CFG transition from block `b` under flags `f`. -/
def cfgStep (g : Cfg) (b : BlockId) (f : X64Flags) : StepResult :=
  match g.getBlock b with
  | none => .fault
  | some blk => evalTerm blk.term f

/-- Multi-step fuel-bounded abstract CFG trace execution starting at step `stepIdx` and block `b`. -/
def execCfgTraceAux (g : Cfg) (flags : Nat → X64Flags) (stepIdx : Nat) :
    Nat → BlockId → ExecTrace
  | 0, _ => { visited := [], outcome := .outOfFuel }
  | fuel + 1, b =>
    match g.getBlock b with
    | none => { visited := [], outcome := .fault }
    | some blk =>
      match evalTerm blk.term (flags stepIdx) with
      | .haltedRet v => { visited := [(b, blk.bodyTag)], outcome := .ret v }
      | .haltedPanic tag => { visited := [(b, blk.bodyTag)], outcome := .panic tag }
      | .fault => { visited := [(b, blk.bodyTag)], outcome := .fault }
      | .next b' =>
        let rest := execCfgTraceAux g flags (stepIdx + 1) fuel b'
        { visited := (b, blk.bodyTag) :: rest.visited, outcome := rest.outcome }

/-- Abstract CFG trace starting from entry block `0`. -/
def execCfgTrace (g : Cfg) (flags : Nat → X64Flags) (fuel : Nat) : ExecTrace :=
  execCfgTraceAux g flags 0 fuel 0

/-- Theorem 6: Any `next` target of `evalTerm` is a member of `t.succs`. -/
theorem evalTerm_next_mem_succs {t : CfgTerm} {f : X64Flags} {b' : BlockId}
    (h : evalTerm t f = .next b') : b' ∈ t.succs := by
  cases t with
  | ret _ => simp [evalTerm] at h
  | panic _ => simp [evalTerm] at h
  | fallthrough n =>
    simp [evalTerm] at h
    subst h
    simp [CfgTerm.succs]
  | jmp tgt =>
    simp [evalTerm] at h
    subst h
    simp [CfgTerm.succs]
  | jcc cc tb fb =>
    simp [evalTerm] at h
    cases hc : evalCC cc f <;> simp [hc] at h <;> subst h <;> simp [CfgTerm.succs]

/-- Theorem 7: Any `next` target of `cfgStep` is a CFG successor of `b`. -/
theorem cfgStep_next_mem_succs {g : Cfg} {b b' : BlockId} {f : X64Flags}
    (h : cfgStep g b f = .next b') : b' ∈ g.succs b := by
  unfold cfgStep at h
  unfold Cfg.succs
  cases hb : g.getBlock b with
  | none => simp [hb] at h
  | some blk =>
    simp [hb] at h
    exact evalTerm_next_mem_succs h

/-- Theorem 8: An in-bounds block in `g` never faults on `cfgStep`. -/
theorem cfgStep_in_bounds_no_fault {g : Cfg} {b : BlockId}
    (hb : b < g.blocks.length) (f : X64Flags) : cfgStep g b f ≠ .fault := by
  unfold cfgStep Cfg.getBlock
  have hget : g.blocks[b]? = some (g.blocks[b]'hb) := List.getElem?_eq_getElem hb
  rw [hget]
  cases hterm : (g.blocks[b]'hb).term with
  | ret _ => simp [evalTerm, hterm]
  | panic _ => simp [evalTerm, hterm]
  | fallthrough _ => simp [evalTerm, hterm]
  | jmp _ => simp [evalTerm, hterm]
  | jcc cc _ _ =>
    simp only [evalTerm, hterm]
    cases evalCC cc f <;> simp

/-! =========================================================================
    PART 3: REACHABILITY CLOSURE, LOOP-HEADER PROTECTION & HOT/COLD PARTITION
    ========================================================================= -/

/-- Relational reachability from entry block `0`. -/
inductive Reachable (g : Cfg) : BlockId → Prop where
  | entry (h0 : 0 < g.blocks.length) : Reachable g 0
  | step {u v : BlockId} (hu : Reachable g u) (hedge : v ∈ g.succs u)
      (hv : v < g.blocks.length) : Reachable g v

/-- Append elements of `xs` not already in `vis` (preserving order and no-duplicates). -/
def appendUnique (vis : List BlockId) : List BlockId → List BlockId
  | [] => vis
  | x :: xs =>
    if x ∈ vis then appendUnique vis xs
    else appendUnique (vis ++ [x]) xs

/-- One frontier expansion round over all currently visited blocks. -/
def reachRound (g : Cfg) (vis : List BlockId) : List BlockId :=
  let n := g.blocks.length
  let candidates := vis.flatMap (fun u => (g.succs u).filter (fun v => decide (v < n)))
  appendUnique vis candidates

/-- Iterate `reachRound` for `k` rounds. -/
def reachIter (g : Cfg) : Nat → List BlockId → List BlockId
  | 0, vis => vis
  | k + 1, vis =>
    let vis' := reachRound g vis
    if vis'.length = vis.length then vis else reachIter g k vis'

/-- Executable reachable block list starting from entry block `0`. -/
def cfgReach (g : Cfg) : List BlockId :=
  if g.blocks.length = 0 then []
  else reachIter g g.blocks.length [0]

/-- Loop-header detector mirroring `mach_loops` in `x64_cold_path_split.zed`:
    a block `b` with a back-edge from some reachable block `u ≥ b`. -/
def isLoopHeader (g : Cfg) (reach : List BlockId) (b : BlockId) : Bool :=
  reach.any (fun u => decide (b ≤ u) && (g.succs u).contains b)

/-- Effective cold-block predicate: never entry (`b ≠ 0`) and never a loop header. -/
def isColdBlock (g : Cfg) (reach : List BlockId) (coldMask : BlockId → Bool)
    (b : BlockId) : Bool :=
  decide (b ≠ 0) && !(isLoopHeader g reach b) && coldMask b

/-- Default cold seed predicate: non-entry, non-loop-header block with `#err`/panic or cold trap. -/
def defaultColdMask (g : Cfg) (b : BlockId) : Bool :=
  match g.getBlock b with
  | none => false
  | some blk =>
    blk.isColdTrap || match blk.term with | .panic _ => true | _ => false

/-- Stable hot/cold block partition: `(hot ++ cold, hot.length, cold.length)`. -/
def partBlocks (ord : List BlockId) (isCold : BlockId → Bool) :
    List BlockId × Nat × Nat :=
  let hot := ord.filter (fun b => !isCold b)
  let cold := ord.filter isCold
  (hot ++ cold, hot.length, cold.length)

/-! --- Helper Lemmas for `appendUnique`, `reachRound`, and `cfgReach` --- -/

private theorem mem_appendUnique_iff (vis xs : List BlockId) (x : BlockId) :
    x ∈ appendUnique vis xs ↔ x ∈ vis ∨ x ∈ xs := by
  induction xs generalizing vis with
  | nil => simp [appendUnique]
  | cons y ys ih =>
    simp only [appendUnique]
    split
    · next hy =>
      rw [ih]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem y h)
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl hy
          · exact Or.inr h'
    · rw [ih]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        rcases h with (h | rfl) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · intro h
        rcases h with h | (rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

private theorem appendUnique_nodup {vis xs : List BlockId} (hnd : vis.Nodup) :
    (appendUnique vis xs).Nodup := by
  induction xs generalizing vis with
  | nil => exact hnd
  | cons y ys ih =>
    simp only [appendUnique]
    split
    · exact ih hnd
    · next hy =>
      apply ih
      rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro heq
      subst heq
      exact hy ha

private theorem appendUnique_length_ge (vis xs : List BlockId) :
    vis.length ≤ (appendUnique vis xs).length := by
  induction xs generalizing vis with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [appendUnique]
    split
    · exact ih vis
    · have h1 := ih (vis ++ [y])
      simp only [List.length_append, List.length_singleton] at h1
      omega

private theorem appendUnique_head? (vis xs : List BlockId) (h : vis ≠ []) :
    (appendUnique vis xs).head? = vis.head? := by
  induction xs generalizing vis with
  | nil => rfl
  | cons y ys ih =>
    simp only [appendUnique]
    split
    · exact ih vis h
    · have hne : vis ++ [y] ≠ [] := by
        cases vis with
        | nil => contradiction
        | cons _ _ => simp
      rw [ih (vis ++ [y]) hne]
      cases vis with
      | nil => contradiction
      | cons a as => rfl

private theorem appendUnique_length_eq_imp_subset {vis xs : List BlockId}
    (hlen : (appendUnique vis xs).length = vis.length) :
    ∀ x ∈ xs, x ∈ vis := by
  induction xs generalizing vis with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    simp only [appendUnique] at hlen
    split at hlen
    · next hy =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hys
      · exact hy
      · exact ih hlen x hys
    · have hge := appendUnique_length_ge (vis ++ [y]) ys
      simp only [List.length_append, List.length_singleton] at hge
      omega

private theorem nodup_length_le_of_lt {xs : List Nat} {n : Nat}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  have hsub : xs ⊆ List.range n := fun x hx => List.mem_range.mpr (hlt x hx)
  have hle : xs.length ≤ (List.range n).length := by
    have hperm : ∀ (l1 l2 : List Nat), l1.Nodup → l1 ⊆ l2 → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
        intro l2 hnd1 hsub1
        have ha : a ∈ l2 := hsub1 (List.mem_cons_self ..)
        have ⟨hnot, hnd_as⟩ := List.nodup_cons.mp hnd1
        have hsub_erase : as ⊆ l2.erase a := by
          intro x hx
          have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub1 (List.mem_cons_of_mem a hx))
        have hrec := ih (l2.erase a) hnd_as hsub_erase
        have herase : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha]
          have hpos : 0 < l2.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]
        omega
    exact hperm xs (List.range n) hnd hsub
  simpa [List.length_range] using hle

private theorem reachRound_sound {g : Cfg} {vis : List BlockId}
    (hvis : ∀ b ∈ vis, Reachable g b) :
    ∀ b ∈ reachRound g vis, Reachable g b := by
  intro b hb
  unfold reachRound at hb
  rw [mem_appendUnique_iff] at hb
  rcases hb with hb | hb
  · exact hvis b hb
  · rw [List.mem_flatMap] at hb
    rcases hb with ⟨u, hu, hfu⟩
    rw [List.mem_filter] at hfu
    exact Reachable.step (hvis u hu) hfu.1 (of_decide_eq_true hfu.2)

private theorem reachRound_bounds {g : Cfg} {vis : List BlockId}
    (hbnd : ∀ b ∈ vis, b < g.blocks.length) :
    ∀ b ∈ reachRound g vis, b < g.blocks.length := by
  intro b hb
  unfold reachRound at hb
  rw [mem_appendUnique_iff] at hb
  rcases hb with hb | hb
  · exact hbnd b hb
  · rw [List.mem_flatMap] at hb
    rcases hb with ⟨u, _, hfu⟩
    rw [List.mem_filter] at hfu
    exact of_decide_eq_true hfu.2

private theorem reachIter_sound {g : Cfg} {k : Nat} {vis : List BlockId}
    (hvis : ∀ b ∈ vis, Reachable g b) :
    ∀ b ∈ reachIter g k vis, Reachable g b := by
  induction k generalizing vis with
  | zero => exact hvis
  | succ k ih =>
    simp only [reachIter]
    split
    · exact hvis
    · exact ih (reachRound_sound hvis)

private theorem reachIter_nodup {g : Cfg} {k : Nat} {vis : List BlockId}
    (hnd : vis.Nodup) : (reachIter g k vis).Nodup := by
  induction k generalizing vis with
  | zero => exact hnd
  | succ k ih =>
    simp only [reachIter]
    split
    · exact hnd
    · exact ih (appendUnique_nodup hnd)

private theorem reachIter_head? {g : Cfg} {k : Nat} {vis : List BlockId}
    (hne : vis ≠ []) : (reachIter g k vis).head? = vis.head? := by
  induction k generalizing vis with
  | zero => rfl
  | succ k ih =>
    simp only [reachIter]
    split
    · rfl
    · have hrr_head : (reachRound g vis).head? = vis.head? := by
        unfold reachRound
        exact appendUnique_head? vis _ hne
      have hne' : reachRound g vis ≠ [] := by
        intro hemp
        rw [hemp] at hrr_head
        cases vis with
        | nil => contradiction
        | cons _ _ => simp at hrr_head
      rw [ih hne', hrr_head]

private theorem reachIter_closed {g : Cfg} (hwf : g.WellFormed) :
    ∀ (k : Nat) (vis : List BlockId),
      vis.Nodup →
      (∀ b ∈ vis, b < g.blocks.length) →
      g.blocks.length - vis.length ≤ k →
      ∀ u ∈ reachIter g k vis, ∀ v ∈ g.succs u, v ∈ reachIter g k vis := by
  intro k
  induction k with
  | zero =>
    intro vis hnd hbnd hgap u hu v hv
    have hlen_le := nodup_length_le_of_lt hnd hbnd
    have hnd' : (reachRound g vis).Nodup := appendUnique_nodup hnd
    have hbnd' := reachRound_bounds hbnd
    have hle' := nodup_length_le_of_lt hnd' hbnd'
    have hge' : vis.length ≤ (reachRound g vis).length := appendUnique_length_ge vis _
    have heq' : (reachRound g vis).length = vis.length := by omega
    have hsub := appendUnique_length_eq_imp_subset heq'
    apply hsub
    rw [List.mem_flatMap]
    refine ⟨u, hu, ?_⟩
    rw [List.mem_filter]
    exact ⟨hv, decide_eq_true (hwf.succs_in_bounds u (hbnd u hu) v hv)⟩
  | succ k ih =>
    intro vis hnd hbnd hgap
    simp only [reachIter]
    split
    · next heq =>
      intro u hu v hv
      have hsub := appendUnique_length_eq_imp_subset heq
      apply hsub
      rw [List.mem_flatMap]
      refine ⟨u, hu, ?_⟩
      rw [List.mem_filter]
      exact ⟨hv, decide_eq_true (hwf.succs_in_bounds u (hbnd u hu) v hv)⟩
    · next hne =>
      have hge : vis.length ≤ (reachRound g vis).length := appendUnique_length_ge vis _
      have hgt : vis.length < (reachRound g vis).length := Nat.lt_of_le_of_ne hge (Ne.symm hne)
      have hgap' : g.blocks.length - (reachRound g vis).length ≤ k := by omega
      exact ih (reachRound g vis) (appendUnique_nodup hnd) (reachRound_bounds hbnd) hgap'

/-- Theorem 9: Entry block `0` is NEVER classified as cold. -/
theorem isColdBlock_entry_false (g : Cfg) (reach : List BlockId) (coldMask : BlockId → Bool) :
    isColdBlock g reach coldMask 0 = false := by
  simp [isColdBlock]

/-- Theorem 10: Loop headers are NEVER classified as cold. -/
theorem isColdBlock_loopHeader_false (g : Cfg) (reach : List BlockId)
    (coldMask : BlockId → Bool) {b : BlockId} (h : isLoopHeader g reach b = true) :
    isColdBlock g reach coldMask b = false := by
  simp [isColdBlock, h]

/-- Theorem 11: Hot/cold partitioning preserves the exact set of block IDs. -/
theorem partBlocks_mem_iff (ord : List BlockId) (isCold : BlockId → Bool) (b : BlockId) :
    b ∈ (partBlocks ord isCold).1 ↔ b ∈ ord := by
  simp only [partBlocks, List.mem_append, List.mem_filter]
  cases isCold b <;> simp

/-- Theorem 12: Hot/cold partitioning preserves uniqueness (`Nodup`). -/
theorem partBlocks_nodup {ord : List BlockId} (isCold : BlockId → Bool) (hnd : ord.Nodup) :
    (partBlocks ord isCold).1.Nodup := by
  simp only [partBlocks]
  rw [List.nodup_append]
  refine ⟨hnd.filter _, hnd.filter _, ?_⟩
  intro a ha b hb heq
  subst heq
  simp only [List.mem_filter] at ha hb
  rw [hb.2] at ha
  simp at ha

/-- Theorem 13: Hot/cold partitioning preserves total block count (`hot + cold = ord.length`). -/
theorem partBlocks_length (ord : List BlockId) (isCold : BlockId → Bool) :
    (partBlocks ord isCold).1.length = ord.length := by
  simp only [partBlocks, List.length_append]
  induction ord with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases isCold x <;> simp <;> omega

/-- Theorem 14: Entry block `0` stays pinned at physical index `0` after hot/cold partitioning. -/
theorem partBlocks_entry_head {ord : List BlockId} {isCold : BlockId → Bool}
    (hhead : ord.head? = some 0) (hhot : isCold 0 = false) :
    (partBlocks ord isCold).1.head? = some 0 := by
  cases ord with
  | nil => simp at hhead
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp [partBlocks, hhot]

/-- Theorem 15: Every block in the hot prefix `[0, coldSplitIdx)` is hot (zero interleaved cold blocks). -/
theorem partBlocks_hot_prefix (ord : List BlockId) (isCold : BlockId → Bool)
    (i : Nat) (hi : i < (partBlocks ord isCold).2.1) :
    ∃ hlen : i < (partBlocks ord isCold).1.length,
      isCold ((partBlocks ord isCold).1[i]'hlen) = false := by
  simp only [partBlocks] at hi ⊢
  have hlen : i < (ord.filter (fun b => !isCold b) ++ ord.filter isCold).length := by
    rw [List.length_append]; omega
  refine ⟨hlen, ?_⟩
  rw [List.getElem_append_left hi]
  have hmem := List.getElem_mem hi
  have hfilt := (List.mem_filter.mp hmem).2
  simpa using hfilt

/-- Theorem 16: Every block in the cold suffix `[coldSplitIdx, len)` is cold (`#err`/panic tail). -/
theorem partBlocks_cold_suffix (ord : List BlockId) (isCold : BlockId → Bool)
    (i : Nat) (hlo : (partBlocks ord isCold).2.1 ≤ i)
    (hhi : i < (partBlocks ord isCold).1.length) :
    isCold ((partBlocks ord isCold).1[i]'hhi) = true := by
  simp only [partBlocks] at hlo hhi ⊢
  rw [List.getElem_append_right hlo]
  have hi' : i - (ord.filter (fun b => !isCold b)).length < (ord.filter isCold).length := by
    rw [List.length_append] at hhi; omega
  have hmem := List.getElem_mem hi'
  exact (List.mem_filter.mp hmem).2

/-- Theorem 17: Hot-prefix compaction: `coldSplitIdx ≤ ord.length`, strictly smaller when any block is cold. -/
theorem partBlocks_hot_compaction (ord : List BlockId) (isCold : BlockId → Bool) :
    (partBlocks ord isCold).2.1 ≤ ord.length ∧
    ((∃ b ∈ ord, isCold b = true) → (partBlocks ord isCold).2.1 < ord.length) := by
  have hsum : (partBlocks ord isCold).2.1 + (partBlocks ord isCold).2.2 = ord.length := by
    have h := partBlocks_length ord isCold
    simpa [partBlocks, List.length_append] using h
  refine ⟨by omega, ?_⟩
  rintro ⟨b, hb, hcold⟩
  have hmem : b ∈ ord.filter isCold := List.mem_filter.mpr ⟨hb, hcold⟩
  have hpos : 0 < (partBlocks ord isCold).2.2 := List.length_pos_of_mem hmem
  omega

/-- Theorem 18: Every block returned by `cfgReach` is genuinely reachable from entry `0`. -/
theorem cfgReach_sound {g : Cfg} : ∀ b ∈ cfgReach g, Reachable g b := by
  unfold cfgReach
  split
  · intro _ hb; cases hb
  · next hne =>
    have h0 : 0 < g.blocks.length := Nat.pos_of_ne_zero hne
    apply reachIter_sound
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact Reachable.entry h0

/-- Theorem 19: For a well-formed CFG, `cfgReach` is closed under all successor edges. -/
theorem cfgReach_closed {g : Cfg} (hwf : g.WellFormed) :
    ∀ u ∈ cfgReach g, ∀ v ∈ g.succs u, v ∈ cfgReach g := by
  unfold cfgReach
  have hne : g.blocks.length ≠ 0 := Nat.ne_of_gt hwf.nonempty
  simp only [hne, ↓reduceIte]
  apply reachIter_closed hwf g.blocks.length [0] (by simp)
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hwf.nonempty
  · simp

/-- Theorem 20: For a well-formed CFG, `cfgReach` has entry `0` at head, is `Nodup`, and stays in bounds. -/
theorem cfgReach_props {g : Cfg} (hwf : g.WellFormed) :
    (cfgReach g).head? = some 0 ∧
    (cfgReach g).Nodup ∧
    (∀ b ∈ cfgReach g, b < g.blocks.length) := by
  unfold cfgReach
  have hne : g.blocks.length ≠ 0 := Nat.ne_of_gt hwf.nonempty
  simp only [hne, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · exact reachIter_head? (by simp)
  · exact reachIter_nodup (by simp)
  · intro b hb
    have hr := reachIter_sound (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Reachable.entry hwf.nonempty) b hb
    cases hr with
    | entry h0 => exact h0
    | step _ _ hv => exact hv

/-! =========================================================================
    PART 4: MACHINE LAYOUT, TERMINATOR LOWERING & CFG TRACE BISIMULATION
    ========================================================================= -/

/-- Physical x86-64 machine-code block terminator in linear layout. -/
inductive MachTerm where
  | mRet (val : Int)
  | mPanic (tag : ErrTag)
  | mFall
  | mJmp (tgt : BlockId)
  | mJcc (cc : X64CC) (tgt : BlockId)
  | mJccJmp (cc : X64CC) (tgt1 : BlockId) (tgt2 : BlockId)
  deriving DecidableEq, Repr, BEq

/-- One physical basic block in the emitted x86-64 machine layout. -/
structure MachBlock where
  id : BlockId
  bodyTag : Nat
  term : MachTerm
  deriving DecidableEq, Repr, BEq

/-- Linear physical layout of emitted x86-64 basic blocks. -/
abbrev MachLayout := List MachBlock

/-- Exact terminator lowering mirroring `emit_mach` (lines 395–405 of `x64_cold_path_split.zed`):
    returns `(emittedMachTerm, didInvertJcc)`. -/
def lowerTerm (t : CfgTerm) (nxt : Option BlockId) : MachTerm × Bool :=
  match t with
  | .ret v => (.mRet v, false)
  | .panic tag => (.mPanic tag, false)
  | .fallthrough fb =>
    if nxt == some fb then (.mFall, false) else (.mJmp fb, false)
  | .jmp tb =>
    if nxt == some tb then (.mFall, false) else (.mJmp tb, false)
  | .jcc cc tb fb =>
    if nxt == some fb then (.mJcc cc tb, false)
    else if nxt == some tb then (.mJcc cc.invert fb, true)
    else (.mJccJmp cc tb fb, false)

/-- Emit physical machine layout for block ordering `ord`. -/
def emitLayoutAux (g : Cfg) : List BlockId → MachLayout
  | [] => []
  | b :: rest =>
    let blk := (g.getBlock b).getD { id := b, bodyTag := 0, isColdTrap := false, term := .panic 0 }
    let mt := (lowerTerm blk.term rest.head?).1
    { id := b, bodyTag := blk.bodyTag, term := mt } :: emitLayoutAux g rest

/-- Emit physical machine layout for block ordering `ord`. -/
def emitLayout (g : Cfg) (ord : List BlockId) : MachLayout :=
  emitLayoutAux g ord

/-- Count how many `jcc` terminators had their branch polarity inverted during layout emission. -/
def countInvertedJcc (g : Cfg) : List BlockId → Nat
  | [] => 0
  | b :: rest =>
    let blk := (g.getBlock b).getD { id := b, bodyTag := 0, isColdTrap := false, term := .panic 0 }
    let inv := if (lowerTerm blk.term rest.head?).2 then 1 else 0
    inv + countInvertedJcc g rest

/-- Locate the physical layout index of block ID `b`. -/
def layoutFindIdxAux (b : BlockId) (idx : Nat) : MachLayout → Option Nat
  | [] => none
  | mb :: rest => if mb.id = b then some idx else layoutFindIdxAux b (idx + 1) rest

/-- Locate the physical layout index of block ID `b`. -/
def layoutFindIdx (l : MachLayout) (b : BlockId) : Option Nat :=
  layoutFindIdxAux b 0 l

/-- Single-step machine-layout terminator evaluation at physical index `idx`.
    Checks both physical adjacency for fallthrough (`l[idx + 1]?`) and target presence
    (`layoutFindIdx l tgt`) for explicit jumps. -/
def evalMachTerm (l : MachLayout) (idx : Nat) (t : MachTerm) (f : X64Flags) : StepResult :=
  match t with
  | .mRet v => .haltedRet v
  | .mPanic tag => .haltedPanic tag
  | .mFall =>
    match l[idx + 1]? with
    | some nb => .next nb.id
    | none => .fault
  | .mJmp tgt =>
    match layoutFindIdx l tgt with
    | some _ => .next tgt
    | none => .fault
  | .mJcc cc tgt =>
    if evalCC cc f then
      match layoutFindIdx l tgt with
      | some _ => .next tgt
      | none => .fault
    else
      match l[idx + 1]? with
      | some nb => .next nb.id
      | none => .fault
  | .mJccJmp cc t1 t2 =>
    if evalCC cc f then
      match layoutFindIdx l t1 with
      | some _ => .next t1
      | none => .fault
    else
      match layoutFindIdx l t2 with
      | some _ => .next t2
      | none => .fault

/-- Single-step physical layout transition at index `idx` under CPU flags `f`. -/
def layoutStep (l : MachLayout) (idx : Nat) (f : X64Flags) : StepResult :=
  match l[idx]? with
  | none => .fault
  | some mb => evalMachTerm l idx mb.term f

/-- Multi-step fuel-bounded physical layout execution trace starting at `stepIdx` and `idx`. -/
def execLayoutTraceAux (l : MachLayout) (flags : Nat → X64Flags) (stepIdx : Nat) :
    Nat → Nat → ExecTrace
  | 0, _ => { visited := [], outcome := .outOfFuel }
  | fuel + 1, idx =>
    match l[idx]? with
    | none => { visited := [], outcome := .fault }
    | some mb =>
      match evalMachTerm l idx mb.term (flags stepIdx) with
      | .haltedRet v => { visited := [(mb.id, mb.bodyTag)], outcome := .ret v }
      | .haltedPanic tag => { visited := [(mb.id, mb.bodyTag)], outcome := .panic tag }
      | .fault => { visited := [(mb.id, mb.bodyTag)], outcome := .fault }
      | .next b' =>
        match layoutFindIdx l b' with
        | none => { visited := [(mb.id, mb.bodyTag)], outcome := .fault }
        | some idx' =>
          let rest := execLayoutTraceAux l flags (stepIdx + 1) fuel idx'
          { visited := (mb.id, mb.bodyTag) :: rest.visited, outcome := rest.outcome }

/-- Physical layout trace starting from entry index `0`. -/
def execLayoutTrace (l : MachLayout) (flags : Nat → X64Flags) (fuel : Nat) : ExecTrace :=
  execLayoutTraceAux l flags 0 fuel 0

/-- Validity invariant for a physical block ordering `ord` of `g`:
    unique block IDs, all in-bounds, and closed under CFG successors. -/
structure ValidLayoutOrder (g : Cfg) (ord : List BlockId) : Prop where
  nodup : ord.Nodup
  in_bounds : ∀ b ∈ ord, b < g.blocks.length
  closed : ∀ b ∈ ord, ∀ b' ∈ g.succs b, b' ∈ ord

/-! --- Structural & Bisimulation Theorems for `emitLayout` --- -/

/-- Theorem 21: `emitLayout` preserves the exact length of `ord`. -/
theorem emitLayout_length (g : Cfg) (ord : List BlockId) :
    (emitLayout g ord).length = ord.length := by
  unfold emitLayout
  induction ord with
  | nil => rfl
  | cons _ _ ih => simp [emitLayoutAux, ih]

/-- Theorem 22: Block `i` in `emitLayout g ord` has `id = ord[i]`, exact `bodyTag`, and lowered `term`. -/
theorem emitLayout_getElem (g : Cfg) (ord : List BlockId) (i : Nat) (hi : i < ord.length) :
    let hlen : i < (emitLayout g ord).length := by rw [emitLayout_length]; exact hi
    let b := ord[i]'hi
    let blk := (g.getBlock b).getD { id := b, bodyTag := 0, isColdTrap := false, term := .panic 0 }
    (emitLayout g ord)[i]'hlen =
      { id := b, bodyTag := blk.bodyTag, term := (lowerTerm blk.term ord[i + 1]?).1 } := by
  unfold emitLayout
  induction ord generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases xs <;> simp [emitLayoutAux]
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      simpa [emitLayoutAux] using ih i' hi'

private theorem emitLayout_ids (g : Cfg) (ord : List BlockId) :
    (emitLayout g ord).map MachBlock.id = ord := by
  unfold emitLayout
  induction ord with
  | nil => rfl
  | cons _ _ ih => simp [emitLayoutAux, ih]

private theorem layoutFindIdxAux_eq_some_of_mem (l : MachLayout) (b : BlockId) (base : Nat)
    (hmem : b ∈ l.map MachBlock.id) :
    ∃ idx, layoutFindIdxAux b base l = some idx ∧
      base ≤ idx ∧ ∃ hlt : idx - base < l.length,
      (l[idx - base]'hlt).id = b := by
  induction l generalizing base with
  | nil => simp at hmem
  | cons mb rest ih =>
    simp only [layoutFindIdxAux]
    by_cases heq : mb.id = b
    · refine ⟨base, by simp [heq], Nat.le_refl _, by simp, by simpa using heq⟩
    · simp only [heq, ↓reduceIte]
      have hmem' : b ∈ rest.map MachBlock.id := by
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · exact absurd h.symm heq
        · exact h
      rcases ih (base + 1) hmem' with ⟨idx, hfind, hle, hlt, hid⟩
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      have hlt' : idx - base < (mb :: rest).length := by simp; omega
      refine ⟨idx, hfind, by omega, hlt', ?_⟩
      simpa [hsub] using hid

private theorem layoutFindIdxAux_getElem_of_nodup (l : MachLayout) (base : Nat)
    (hnd : (l.map MachBlock.id).Nodup) (i : Nat) (hi : i < l.length) :
    layoutFindIdxAux (l[i]'hi).id base l = some (base + i) := by
  induction l generalizing base i with
  | nil => cases hi
  | cons mb rest ih =>
    cases i with
    | zero => simp [layoutFindIdxAux]
    | succ i' =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd'⟩
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hne : mb.id ≠ (rest[i']'hi').id := by
        intro heq
        apply hnot
        rw [heq]
        exact List.mem_map.mpr ⟨rest[i']'hi', List.getElem_mem hi', rfl⟩
      simp only [List.getElem_cons_succ, layoutFindIdxAux, hne, ↓reduceIte]
      have hrec := ih (base + 1) hnd' i' hi'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

/-- Theorem 23: `layoutFindIdx` inverts `emitLayout` on any duplicate-free block ordering. -/
theorem emitLayout_findIdx_eq (g : Cfg) {ord : List BlockId} (hnd : ord.Nodup)
    (i : Nat) (hi : i < ord.length) :
    layoutFindIdx (emitLayout g ord) (ord[i]'hi) = some i := by
  have hlen : i < (emitLayout g ord).length := by rw [emitLayout_length]; exact hi
  have hid : ((emitLayout g ord)[i]'hlen).id = ord[i]'hi := by
    have h := emitLayout_getElem g ord i hi
    simpa using congrArg MachBlock.id h
  have hnd' : ((emitLayout g ord).map MachBlock.id).Nodup := by
    rw [emitLayout_ids]; exact hnd
  rw [← hid]
  simpa [layoutFindIdx] using layoutFindIdxAux_getElem_of_nodup (emitLayout g ord) 0 hnd' i hlen

/-- Theorem 24: Any block present in `ord` is found by `layoutFindIdx (emitLayout g ord)`. -/
theorem emitLayout_findIdx_isSome {g : Cfg} {ord : List BlockId} {b : BlockId}
    (hmem : b ∈ ord) :
    ∃ idx, layoutFindIdx (emitLayout g ord) b = some idx ∧
      ∃ hlt : idx < ord.length, ord[idx]'hlt = b := by
  have hmem' : b ∈ (emitLayout g ord).map MachBlock.id := by
    rw [emitLayout_ids]; exact hmem
  rcases layoutFindIdxAux_eq_some_of_mem (emitLayout g ord) b 0 hmem' with
    ⟨idx, hfind, _, hlt, hid⟩
  have hlt' : idx < ord.length := by
    simpa [emitLayout_length] using hlt
  have hget := emitLayout_getElem g ord idx hlt'
  have hid' : ord[idx]'hlt' = b := by
    have h1 : ((emitLayout g ord)[idx]'(by simpa using hlt)).id = ord[idx]'hlt' := by
      simpa using congrArg MachBlock.id hget
    rw [← h1]
    simpa using hid
  exact ⟨idx, hfind, hlt', hid'⟩

/-- Theorem 25: Exact branch-polarity inversion soundness for `jcc` when `taken` is the next physical block. -/
theorem lowerTerm_jcc_polarity_inversion_sound (g : Cfg) (ord : List BlockId)
    (i : Nat) (cc : X64CC) (tb fb : BlockId)
    (hfb_in : fb ∈ ord)
    (hnxt_ne_fb : ord[i + 1]? ≠ some fb)
    (hnxt_eq_tb : ord[i + 1]? = some tb)
    (f : X64Flags) :
    lowerTerm (.jcc cc tb fb) ord[i + 1]? = (.mJcc cc.invert fb, true) ∧
    evalMachTerm (emitLayout g ord) i (.mJcc cc.invert fb) f = evalTerm (.jcc cc tb fb) f := by
  have htb_ne_fb : tb ≠ fb := fun h => hnxt_ne_fb (h ▸ hnxt_eq_tb)
  constructor
  · simp [lowerTerm, hnxt_eq_tb, htb_ne_fb]
  · simp only [evalMachTerm, evalTerm, evalCC_invert]
    rcases emitLayout_findIdx_isSome (g := g) hfb_in with ⟨_, hfind, _, _⟩
    have hi1 : i + 1 < ord.length := (List.getElem?_eq_some_iff.mp hnxt_eq_tb).1
    have htb_eq : ord[i + 1]'hi1 = tb := (List.getElem?_eq_some_iff.mp hnxt_eq_tb).2
    have hlen1 : i + 1 < (emitLayout g ord).length := by rw [emitLayout_length]; exact hi1
    have hnext_blk : (emitLayout g ord)[i + 1]? = some ((emitLayout g ord)[i + 1]'hlen1) :=
      List.getElem?_eq_getElem hlen1
    have hnext_id : ((emitLayout g ord)[i + 1]'hlen1).id = tb := by
      have hg := emitLayout_getElem g ord (i + 1) hi1
      simpa [htb_eq] using congrArg MachBlock.id hg
    cases evalCC cc f with
    | true => simp [hnext_blk, hnext_id]
    | false => simp [hfind]

/-- Theorem 26: Exact unified terminator lowering soundness across ALL 5 `CfgTerm` variants. -/
theorem lowerTerm_exact_step_sound (g : Cfg) (ord : List BlockId)
    (i : Nat) (t : CfgTerm)
    (hsuccs : ∀ s ∈ t.succs, s ∈ ord) (f : X64Flags) :
    evalMachTerm (emitLayout g ord) i (lowerTerm t ord[i + 1]?).1 f = evalTerm t f := by
  have hnext_of : ∀ target, ord[i + 1]? = some target →
      ∃ nb, (emitLayout g ord)[i + 1]? = some nb ∧ nb.id = target := by
    intro target hnxt
    have hi1 : i + 1 < ord.length := (List.getElem?_eq_some_iff.mp hnxt).1
    have hteq : ord[i + 1]'hi1 = target := (List.getElem?_eq_some_iff.mp hnxt).2
    have hlen1 : i + 1 < (emitLayout g ord).length := by rw [emitLayout_length]; exact hi1
    refine ⟨(emitLayout g ord)[i + 1]'hlen1, List.getElem?_eq_getElem hlen1, ?_⟩
    have hg := emitLayout_getElem g ord (i + 1) hi1
    simpa [hteq] using congrArg MachBlock.id hg
  cases t with
  | ret v => rfl
  | panic tag => rfl
  | fallthrough fb =>
    by_cases heq : ord[i + 1]? = some fb
    · rcases hnext_of fb heq with ⟨nb, hget, hid⟩
      simp [lowerTerm, heq, evalMachTerm, evalTerm, hget, hid]
    · have hfb : fb ∈ ord := hsuccs fb (by simp [CfgTerm.succs])
      rcases emitLayout_findIdx_isSome (g := g) hfb with ⟨_, hfind, _, _⟩
      simp [lowerTerm, heq, evalMachTerm, evalTerm, hfind]
  | jmp tb =>
    by_cases heq : ord[i + 1]? = some tb
    · rcases hnext_of tb heq with ⟨nb, hget, hid⟩
      simp [lowerTerm, heq, evalMachTerm, evalTerm, hget, hid]
    · have htb : tb ∈ ord := hsuccs tb (by simp [CfgTerm.succs])
      rcases emitLayout_findIdx_isSome (g := g) htb with ⟨_, hfind, _, _⟩
      simp [lowerTerm, heq, evalMachTerm, evalTerm, hfind]
  | jcc cc tb fb =>
    have htb : tb ∈ ord := hsuccs tb (by simp [CfgTerm.succs])
    have hfb : fb ∈ ord := hsuccs fb (by simp [CfgTerm.succs])
    rcases emitLayout_findIdx_isSome (g := g) htb with ⟨_, hfind_tb, _, _⟩
    rcases emitLayout_findIdx_isSome (g := g) hfb with ⟨_, hfind_fb, _, _⟩
    by_cases h1 : ord[i + 1]? = some fb
    · rcases hnext_of fb h1 with ⟨nb, hget, hid⟩
      cases hc : evalCC cc f <;> simp [lowerTerm, h1, evalMachTerm, evalTerm, hc, hfind_tb, hget, hid]
    · by_cases h2 : ord[i + 1]? = some tb
      · have hinv := lowerTerm_jcc_polarity_inversion_sound g ord i cc tb fb hfb h1 h2 f
        rw [hinv.1]
        exact hinv.2
      · cases hc : evalCC cc f <;> simp [lowerTerm, h1, h2, evalMachTerm, evalTerm, hc, hfind_tb, hfind_fb]

/-- Theorem 27 (Single-Step Bisimulation): Under any `ValidLayoutOrder`, physical `layoutStep`
    matches abstract `cfgStep` identically for every block index and every CPU flag state. -/
theorem layoutStep_bisim_cfgStep {g : Cfg} {ord : List BlockId}
    (hvalid : ValidLayoutOrder g ord) (i : Nat) (hi : i < ord.length) (f : X64Flags) :
    layoutStep (emitLayout g ord) i f = cfgStep g (ord[i]'hi) f := by
  have hb_in : ord[i]'hi ∈ ord := List.getElem_mem hi
  have hb_lt : ord[i]'hi < g.blocks.length := hvalid.in_bounds _ hb_in
  have hblk_get : g.getBlock (ord[i]'hi) = some (g.blocks[ord[i]'hi]'hb_lt) :=
    List.getElem?_eq_getElem hb_lt
  have hlen : i < (emitLayout g ord).length := by rw [emitLayout_length]; exact hi
  have hget_m : (emitLayout g ord)[i]? = some ((emitLayout g ord)[i]'hlen) :=
    List.getElem?_eq_getElem hlen
  unfold layoutStep cfgStep
  rw [hget_m, hblk_get]
  have hem := emitLayout_getElem g ord i hi
  simp only [hblk_get, Option.getD_some] at hem
  rw [hem]
  apply lowerTerm_exact_step_sound g ord i (g.blocks[ord[i]'hi]'hb_lt).term
  · intro s hs
    apply hvalid.closed (ord[i]'hi) hb_in s
    unfold Cfg.succs
    rw [hblk_get]
    exact hs

/-- Theorem 28 (Multi-Step CFG Trace Preservation): For ALL fuel `k`, ALL step indices `stepIdx`,
    ALL CPU flag oracles `flags`, and ALL valid layout indices `i`, the physical layout execution
    trace is bit-for-bit identical to the abstract CFG execution trace. -/
theorem execLayoutTraceAux_eq_execCfgTraceAux {g : Cfg} {ord : List BlockId}
    (hvalid : ValidLayoutOrder g ord) (flags : Nat → X64Flags) :
    ∀ (fuel stepIdx i : Nat) (hi : i < ord.length),
      execLayoutTraceAux (emitLayout g ord) flags stepIdx fuel i =
      execCfgTraceAux g flags stepIdx fuel (ord[i]'hi) := by
  intro fuel
  induction fuel with
  | zero =>
    intro stepIdx i hi
    rfl
  | succ fuel ih =>
    intro stepIdx i hi
    have hb_in : ord[i]'hi ∈ ord := List.getElem_mem hi
    have hb_lt : ord[i]'hi < g.blocks.length := hvalid.in_bounds _ hb_in
    have hblk_get : g.getBlock (ord[i]'hi) = some (g.blocks[ord[i]'hi]'hb_lt) :=
      List.getElem?_eq_getElem hb_lt
    have hlen : i < (emitLayout g ord).length := by rw [emitLayout_length]; exact hi
    have hget_m : (emitLayout g ord)[i]? = some ((emitLayout g ord)[i]'hlen) :=
      List.getElem?_eq_getElem hlen
    have hem := emitLayout_getElem g ord i hi
    simp only [hblk_get, Option.getD_some] at hem
    have hstep := layoutStep_bisim_cfgStep hvalid i hi (flags stepIdx)
    unfold layoutStep cfgStep at hstep
    rw [hget_m, hblk_get] at hstep
    simp only [execLayoutTraceAux, execCfgTraceAux, hget_m, hblk_get, hstep]
    rw [hem]
    cases hres : evalTerm (g.blocks[ord[i]'hi]'hb_lt).term (flags stepIdx) with
    | haltedRet v => rfl
    | haltedPanic tag => rfl
    | fault => rfl
    | next b' =>
      dsimp only
      have hs_mem : b' ∈ g.succs (ord[i]'hi) := by
        unfold Cfg.succs
        rw [hblk_get]
        exact evalTerm_next_mem_succs hres
      have hb'_in : b' ∈ ord := hvalid.closed (ord[i]'hi) hb_in b' hs_mem
      rcases emitLayout_findIdx_isSome (g := g) hb'_in with ⟨idx', hfind, hlt', heq'⟩
      rw [hfind]
      dsimp only
      have hrec := ih (stepIdx + 1) idx' hlt'
      rw [heq'] at hrec
      rw [hrec]

/-- Theorem 29 (Entry Trace Preservation): Starting from entry block `0` (pinned at physical index `0`),
    the emitted layout produces the exact same trace as the original CFG. -/
theorem execLayoutTrace_entry_eq_execCfgTrace {g : Cfg} {ord : List BlockId}
    (hvalid : ValidLayoutOrder g ord) (hhead : ord.head? = some 0)
    (flags : Nat → X64Flags) (fuel : Nat) :
    execLayoutTrace (emitLayout g ord) flags fuel = execCfgTrace g flags fuel := by
  cases ord with
  | nil => simp at hhead
  | cons b0 rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have h0 : 0 < (0 :: rest).length := by simp
    simpa [execLayoutTrace, execCfgTrace] using
      execLayoutTraceAux_eq_execCfgTraceAux hvalid flags fuel 0 0 h0

/-! =========================================================================
    PART 5: FULL HOT/COLD SPLITTING PIPELINE, `@cryptosafe` & IR ISOMORPHISM
    ========================================================================= -/

/-- Complete result of x86-64 hot/cold basic-block layout splitting. -/
structure SplitResult where
  order : List BlockId
  layout : MachLayout
  coldSplitIdx : Nat
  coldBlocksMoved : Nat
  jccInverted : Nat
  unreachableRemoved : Nat
  cryptosafeSkipped : Bool
  deriving DecidableEq, Repr, BEq

/-- Full x86-64 hot/cold basic-block splitting pass mirroring `x64_split_cold_mach` / `x64_split_cold_ir`:
    - When `g.cryptosafe = true`, skips transformation verbatim (identity layout, zero inversions).
    - Otherwise computes reachable blocks, protects entry & loop headers, partitions hot prefix
      before cold `#err`/panic suffix, and lowers terminators with branch polarity inversion. -/
def splitHotColdLayout (g : Cfg) (coldMask : BlockId → Bool) : SplitResult :=
  if g.cryptosafe then
    let ord := List.range g.blocks.length
    { order := ord
      layout := emitLayout g ord
      coldSplitIdx := g.blocks.length
      coldBlocksMoved := 0
      jccInverted := 0
      unreachableRemoved := 0
      cryptosafeSkipped := true }
  else
    let reach := cfgReach g
    let isCold := isColdBlock g reach coldMask
    let (ord, hc, cc) := partBlocks reach isCold
    { order := ord
      layout := emitLayout g ord
      coldSplitIdx := hc
      coldBlocksMoved := cc
      jccInverted := countInvertedJcc g ord
      unreachableRemoved := g.blocks.length - reach.length
      cryptosafeSkipped := false }

/-- Theorem 30 (`@cryptosafe` Verbatim Identity Preservation): When `g.cryptosafe = true`,
    `splitHotColdLayout` performs zero reordering, zero cold moves, and zero branch inversions. -/
theorem splitHotColdLayout_cryptosafe_identity (g : Cfg) (coldMask : BlockId → Bool)
    (hcs : g.cryptosafe = true) :
    let res := splitHotColdLayout g coldMask
    res.order = List.range g.blocks.length ∧
    res.coldSplitIdx = g.blocks.length ∧
    res.coldBlocksMoved = 0 ∧
    res.jccInverted = 0 ∧
    res.unreachableRemoved = 0 ∧
    res.cryptosafeSkipped = true := by
  simp [splitHotColdLayout, hcs]

/-- Theorem 31: For any well-formed CFG, `splitHotColdLayout` produces a `ValidLayoutOrder`
    with entry block `0` pinned at physical index `0`. -/
theorem splitHotColdLayout_valid_order {g : Cfg} (hwf : g.WellFormed)
    (coldMask : BlockId → Bool) :
    ValidLayoutOrder g (splitHotColdLayout g coldMask).order ∧
    (splitHotColdLayout g coldMask).order.head? = some 0 := by
  unfold splitHotColdLayout
  by_cases hcs : g.cryptosafe = true
  · simp only [hcs, ↓reduceIte]
    refine ⟨⟨List.nodup_range, ?_, ?_⟩, ?_⟩
    · intro b hb; exact List.mem_range.mp hb
    · intro b hb b' hb'
      exact List.mem_range.mpr (hwf.succs_in_bounds b (List.mem_range.mp hb) b' hb')
    · cases hlen : g.blocks.length with
      | zero => have := hwf.nonempty; omega
      | succ n => simp [List.range_succ_eq_map]
  · simp only [hcs]
    have ⟨hhead, hnd, hbnd⟩ := cfgReach_props hwf
    have hclosed := cfgReach_closed hwf
    refine ⟨⟨partBlocks_nodup _ hnd, ?_, ?_⟩, ?_⟩
    · intro b hb
      exact hbnd b ((partBlocks_mem_iff _ _ b).mp hb)
    · intro b hb b' hb'
      have hb_r : b ∈ cfgReach g := (partBlocks_mem_iff _ _ b).mp hb
      exact (partBlocks_mem_iff _ _ b').mpr (hclosed b hb_r b' hb')
    · exact partBlocks_entry_head hhead (isColdBlock_entry_false g (cfgReach g) coldMask)

/-- Theorem 32 (Hot/Cold Partition Separation): For any non-`@cryptosafe` CFG,
    every block before `coldSplitIdx` is hot and every block at or after `coldSplitIdx` is cold. -/
theorem splitHotColdLayout_hot_cold_separated (g : Cfg)
    (coldMask : BlockId → Bool) (hcs : g.cryptosafe = false) :
    let res := splitHotColdLayout g coldMask
    let isCold := isColdBlock g (cfgReach g) coldMask
    (∀ i, i < res.coldSplitIdx → ∃ hlen : i < res.order.length,
      isCold (res.order[i]'hlen) = false) ∧
    (∀ i, res.coldSplitIdx ≤ i → (hhi : i < res.order.length) →
      isCold (res.order[i]'hhi) = true) := by
  simp only [splitHotColdLayout, hcs, Bool.false_eq_true, ↓reduceIte]
  exact ⟨partBlocks_hot_prefix _ _, partBlocks_cold_suffix _ _⟩

/-- Theorem 33 (End-to-End CFG Trace Preservation): For EVERY well-formed CFG `g`, EVERY cold
    classification mask `coldMask`, EVERY CPU flag stream `flags`, and EVERY fuel bound `fuel`,
    the hot/cold split layout produces the EXACT SAME execution trace (visited blocks, body tags,
    return values, and `#err`/panic tags) as the original CFG. -/
theorem splitHotColdLayout_trace_preserved {g : Cfg} (hwf : g.WellFormed)
    (coldMask : BlockId → Bool) (flags : Nat → X64Flags) (fuel : Nat) :
    execLayoutTrace (splitHotColdLayout g coldMask).layout flags fuel =
    execCfgTrace g flags fuel := by
  have ⟨hvalid, hhead⟩ := splitHotColdLayout_valid_order hwf coldMask
  have hlay : (splitHotColdLayout g coldMask).layout =
      emitLayout g (splitHotColdLayout g coldMask).order := by
    unfold splitHotColdLayout
    by_cases hcs : g.cryptosafe = true <;> simp [hcs]
  rw [hlay]
  exact execLayoutTrace_entry_eq_execCfgTrace hvalid hhead flags fuel

/-- Theorem 34 (IR-Level Reachable CFG Edge Isomorphism): Mirrors `x64_verify_ir_cfg_equiv`:
    under the emitted block bijection `ord`, every reachable block `ob = ord[i]` maps every
    CFG successor `t ∈ g.succs ob` to a unique index `j` with `ord[j] = t`. -/
theorem splitHotColdLayout_ir_cfg_isomorphism {g : Cfg} (hwf : g.WellFormed)
    (coldMask : BlockId → Bool) :
    ∀ i (hi : i < (splitHotColdLayout g coldMask).order.length) t,
      t ∈ g.succs ((splitHotColdLayout g coldMask).order[i]'hi) →
      ∃ j, layoutFindIdx (splitHotColdLayout g coldMask).layout t = some j ∧
        ∃ hj : j < (splitHotColdLayout g coldMask).order.length,
          (splitHotColdLayout g coldMask).order[j]'hj = t := by
  have ⟨hvalid, _⟩ := splitHotColdLayout_valid_order hwf coldMask
  have hlay : (splitHotColdLayout g coldMask).layout =
      emitLayout g (splitHotColdLayout g coldMask).order := by
    unfold splitHotColdLayout
    by_cases hcs : g.cryptosafe = true <;> simp [hcs]
  intro i hi t ht
  have ht_in : t ∈ (splitHotColdLayout g coldMask).order :=
    hvalid.closed _ (List.getElem_mem hi) t ht
  rcases emitLayout_findIdx_isSome (g := g) ht_in with ⟨j, hfind, hj, heq⟩
  refine ⟨j, ?_, hj, heq⟩
  rw [hlay]
  exact hfind

/-- Theorem 35 (Master Soundness Theorem): Combines condition-code inversion exactness,
    hot/cold separation, `@cryptosafe` verbatim preservation, IR CFG edge isomorphism,
    and exact end-to-end CFG execution trace preservation. -/
theorem x64_hot_cold_block_layout_cfg_master_soundness :
    (∀ cc f, evalCC cc.invert f = !(evalCC cc f) ∧ cc.invert.invert = cc) ∧
    (∀ (g : Cfg) (coldMask : BlockId → Bool), g.WellFormed →
      ValidLayoutOrder g (splitHotColdLayout g coldMask).order ∧
      (splitHotColdLayout g coldMask).order.head? = some 0 ∧
      (∀ flags fuel,
        execLayoutTrace (splitHotColdLayout g coldMask).layout flags fuel =
        execCfgTrace g flags fuel)) ∧
    (∀ (g : Cfg) (coldMask : BlockId → Bool), g.cryptosafe = true →
      (splitHotColdLayout g coldMask).order = List.range g.blocks.length ∧
      (splitHotColdLayout g coldMask).cryptosafeSkipped = true ∧
      (splitHotColdLayout g coldMask).jccInverted = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cc f
    exact ⟨evalCC_invert cc f, invert_involutive cc⟩
  · intro g coldMask hwf
    have ⟨hvalid, hhead⟩ := splitHotColdLayout_valid_order hwf coldMask
    refine ⟨hvalid, hhead, ?_⟩
    intro flags fuel
    exact splitHotColdLayout_trace_preserved hwf coldMask flags fuel
  · intro g coldMask hcs
    have h := splitHotColdLayout_cryptosafe_identity g coldMask hcs
    exact ⟨h.1, h.2.2.2.2.2, h.2.2.2.1⟩

/-! =========================================================================
    PART 6: CONSTRUCTIVE NEGATIVE-CONTROL REFUTATION THEOREMS (`¬ ...`)
    ========================================================================= -/

/-- Sample 5-block hot/cold CFG:
    - `B0` (entry): `jcc NE (taken=B2 hot) (fall=B1 cold #err)`
    - `B1` (cold `#err`/panic): `panic 99`
    - `B2` (hot body): `fallthrough B3`
    - `B3` (hot exit): `ret 42`
    - `B4` (dead unreachable): `ret (-1)` -/
def sampleHotColdCfg : Cfg :=
  { blocks :=
      [ { id := 0, bodyTag := 10, isColdTrap := false, term := .jcc .ne 2 1 }
      , { id := 1, bodyTag := 11, isColdTrap := true,  term := .panic 99 }
      , { id := 2, bodyTag := 12, isColdTrap := false, term := .fallthrough 3 }
      , { id := 3, bodyTag := 13, isColdTrap := false, term := .ret 42 }
      , { id := 4, bodyTag := 14, isColdTrap := false, term := .ret (-1) } ]
    cryptosafe := false }

/-- Flags with `zf = false` (`NE` is true → hot path `B0 -> B2 -> B3 -> ret 42`). -/
def flagsHotNE : X64Flags := { cf := false, zf := false, sf := false, of := false, pf := false }

/-- Flags with `zf = true` (`NE` is false → cold `#err` path `B0 -> B1 -> panic 99`). -/
def flagsColdE : X64Flags := { cf := false, zf := true, sf := false, of := false, pf := false }

/-- Buggy Variant 1: forgets to invert `cc` when `nxt == some tb` (emits `mJcc cc fb` un-inverted). -/
def buggyLowerNoInvert (t : CfgTerm) (nxt : Option BlockId) : MachTerm :=
  match t with
  | .ret v => .mRet v
  | .panic tag => .mPanic tag
  | .fallthrough fb => if nxt == some fb then .mFall else .mJmp fb
  | .jmp tb => if nxt == some tb then .mFall else .mJmp tb
  | .jcc cc tb fb =>
    if nxt == some fb then .mJcc cc tb
    else if nxt == some tb then .mJcc cc fb  -- BUG: missing `.invert`!
    else .mJccJmp cc tb fb

def buggyEmitWith (lower : CfgTerm → Option BlockId → MachTerm) (g : Cfg) :
    List BlockId → MachLayout
  | [] => []
  | b :: rest =>
    let blk := (g.getBlock b).getD { id := b, bodyTag := 0, isColdTrap := false, term := .panic 0 }
    { id := b, bodyTag := blk.bodyTag, term := lower blk.term rest.head? } ::
      buggyEmitWith lower g rest

/-- Negative Control 1: Omitting branch polarity inversion when moving `taken` to fallthrough
    swaps the hot path into the cold `#err`/panic block and breaks trace preservation! -/
theorem neg_ctrl_missing_polarity_inversion :
    ¬ (∀ (g : Cfg) (ord : List BlockId) (flags : Nat → X64Flags) (fuel : Nat),
        execLayoutTrace (buggyEmitWith buggyLowerNoInvert g ord) flags fuel =
        execCfgTrace g flags fuel) := by
  intro h
  have hbad := h sampleHotColdCfg [0, 2, 3, 1] (fun _ => flagsHotNE) 4
  revert hbad
  decide

/-- Buggy Variant 2: omits trailing explicit `jmp fb` when neither `tb` nor `fb` is next. -/
def buggyLowerDropFallbackJmp (t : CfgTerm) (nxt : Option BlockId) : MachTerm :=
  match t with
  | .ret v => .mRet v
  | .panic tag => .mPanic tag
  | .fallthrough fb => if nxt == some fb then .mFall else .mJmp fb
  | .jmp tb => if nxt == some tb then .mFall else .mJmp tb
  | .jcc cc tb fb =>
    if nxt == some fb then .mJcc cc tb
    else if nxt == some tb then .mJcc cc.invert fb
    else .mJcc cc tb  -- BUG: drops explicit `jmp fb`, falls through into wrong block!

/-- Negative Control 2: Dropping the explicit `jmp fb` when neither `jcc` target is adjacent
    causes fallthrough into the wrong physical block (`B3` instead of `B1` panic). -/
theorem neg_ctrl_missing_explicit_jmp_on_split_jcc :
    ¬ (∀ (g : Cfg) (ord : List BlockId) (flags : Nat → X64Flags) (fuel : Nat),
        execLayoutTrace (buggyEmitWith buggyLowerDropFallbackJmp g ord) flags fuel =
        execCfgTrace g flags fuel) := by
  intro h
  have hbad := h sampleHotColdCfg [0, 3, 2, 1] (fun _ => flagsColdE) 4
  revert hbad
  decide

/-- Negative Control 3: Relocating entry block `0` out of index `0` breaks execution from entry. -/
theorem neg_ctrl_relocating_entry_block :
    ¬ (∀ (g : Cfg) (ord : List BlockId) (flags : Nat → X64Flags) (fuel : Nat),
        execLayoutTrace (emitLayout g ord) flags fuel = execCfgTrace g flags fuel) := by
  intro h
  have hbad := h sampleHotColdCfg [2, 3, 0, 1] (fun _ => flagsColdE) 4
  revert hbad
  decide

/-- Buggy Variant 4: fails to materialize `mJmp fb` when a straight-line `fallthrough` block
    is separated from its original successor. -/
def buggyLowerKeepFallthrough (t : CfgTerm) (nxt : Option BlockId) : MachTerm :=
  match t with
  | .ret v => .mRet v
  | .panic tag => .mPanic tag
  | .fallthrough _ => .mFall  -- BUG: always falls through even when `nxt ≠ some fb`!
  | .jmp tb => if nxt == some tb then .mFall else .mJmp tb
  | .jcc cc tb fb => (lowerTerm (.jcc cc tb fb) nxt).1

/-- Negative Control 4: Failing to materialize an explicit `jmp` for a broken `fallthrough`
    falls into the cold `#err`/panic block instead of `B3`. -/
theorem neg_ctrl_missing_fallthrough_materialization :
    ¬ (∀ (g : Cfg) (ord : List BlockId) (flags : Nat → X64Flags) (fuel : Nat),
        execLayoutTrace (buggyEmitWith buggyLowerKeepFallthrough g ord) flags fuel =
        execCfgTrace g flags fuel) := by
  intro h
  have hbad := h sampleHotColdCfg [0, 2, 1, 3] (fun _ => flagsHotNE) 4
  revert hbad
  decide

/-- Buggy Variant 5: unconditionally elides `jmp tb` even when `tb ≠ nxt`. -/
def buggyLowerUnsafeJmpElide (t : CfgTerm) (nxt : Option BlockId) : MachTerm :=
  match t with
  | .ret v => .mRet v
  | .panic tag => .mPanic tag
  | .fallthrough fb => if nxt == some fb then .mFall else .mJmp fb
  | .jmp _ => .mFall  -- BUG: elides jmp even when target is not physically adjacent!
  | .jcc cc tb fb => (lowerTerm (.jcc cc tb fb) nxt).1

def sampleJmpCfg : Cfg :=
  { blocks :=
      [ { id := 0, bodyTag := 1, isColdTrap := false, term := .jmp 2 }
      , { id := 1, bodyTag := 2, isColdTrap := true,  term := .panic 77 }
      , { id := 2, bodyTag := 3, isColdTrap := false, term := .ret 7 } ]
    cryptosafe := false }

/-- Negative Control 5: Eliding an unconditional `jmp` when `tb ≠ nxt` executes the wrong block. -/
theorem neg_ctrl_unsafe_jmp_elision :
    ¬ (∀ (g : Cfg) (ord : List BlockId) (flags : Nat → X64Flags) (fuel : Nat),
        execLayoutTrace (buggyEmitWith buggyLowerUnsafeJmpElide g ord) flags fuel =
        execCfgTrace g flags fuel) := by
  intro h
  have hbad := h sampleJmpCfg [0, 1, 2] (fun _ => flagsHotNE) 4
  revert hbad
  decide

/-- Negative Control 6: Dropping a reachable cold `#err`/panic block instead of moving it out-of-line
    causes `.fault` on the cold path instead of `.panic 99`. -/
theorem neg_ctrl_pruning_reachable_cold_block :
    ¬ (execLayoutTrace (emitLayout sampleHotColdCfg [0, 2, 3]) (fun _ => flagsColdE) 4 =
       execCfgTrace sampleHotColdCfg (fun _ => flagsColdE) 4) := by
  decide

/-- Negative Control 7: Ignoring `@cryptosafe = true` alters the block order and inverts `jcc`,
    refuting verbatim constant-time preservation. -/
theorem neg_ctrl_splitting_cryptosafe_breaks_identity :
    let csCfg : Cfg := { sampleHotColdCfg with cryptosafe := true }
    let nonCsCfg : Cfg := sampleHotColdCfg
    (splitHotColdLayout csCfg (defaultColdMask csCfg)).order ≠
    (splitHotColdLayout nonCsCfg (defaultColdMask nonCsCfg)).order := by
  decide

/-! =========================================================================
    PART 7: EXECUTABLE POSITIVE WITNESSES (`rfl` / `decide`) & AXIOM AUDITS
    ========================================================================= -/

/-- Witness 1: `splitHotColdLayout` on `sampleHotColdCfg` relocates cold `#err` block `B1`
    to the tail `[0, 2, 3, 1]`, sets `coldSplitIdx = 3`, `coldBlocksMoved = 1`,
    and prunes unreachable dead block `B4` (`unreachableRemoved = 1`). -/
theorem witness_partition_moves_cold_and_prunes_dead :
    let res := splitHotColdLayout sampleHotColdCfg (defaultColdMask sampleHotColdCfg)
    res.order = [0, 2, 3, 1] ∧
    res.coldSplitIdx = 3 ∧
    res.coldBlocksMoved = 1 ∧
    res.unreachableRemoved = 1 ∧
    res.cryptosafeSkipped = false := by
  decide

/-- Witness 2: Moving `B2` (hot `taken` target) directly after `B0` inverts `jcc NE` (`cc = 5`)
    into `jcc E` (`cc = 4`) targeting out-of-line cold `#err` block `B1`, with `jccInverted = 1`. -/
theorem witness_jcc_polarity_inverted_for_hot_fallthrough :
    let res := splitHotColdLayout sampleHotColdCfg (defaultColdMask sampleHotColdCfg)
    res.jccInverted = 1 ∧
    res.layout[0]?.map MachBlock.term = some (.mJcc .e 1) := by
  decide

/-- Witness 3 (`rfl`): Exact hot-path trace (`B0 -> B2 -> B3 -> ret 42`) matches before & after split. -/
theorem witness_hot_path_trace_exact_rfl :
    execLayoutTrace
      (splitHotColdLayout sampleHotColdCfg (defaultColdMask sampleHotColdCfg)).layout
      (fun _ => flagsHotNE) 8 =
    execCfgTrace sampleHotColdCfg (fun _ => flagsHotNE) 8 := by
  rfl

/-- Witness 4 (`rfl`): Exact cold `#err`/panic trace (`B0 -> B1 -> panic 99`) matches before & after split. -/
theorem witness_cold_panic_trace_exact_rfl :
    execLayoutTrace
      (splitHotColdLayout sampleHotColdCfg (defaultColdMask sampleHotColdCfg)).layout
      (fun _ => flagsColdE) 8 =
    execCfgTrace sampleHotColdCfg (fun _ => flagsColdE) 8 := by
  rfl

/-- Sample 5-block loop CFG with a cold `#err` overflow guard inside the loop:
    - `B0` (entry): `fallthrough B1`
    - `B1` (loop header): `jcc O (taken=B2 cold #err) (fall=B3 loop latch)`
    - `B2` (cold `#err` overflow trap): `panic 500`
    - `B3` (loop latch): `jcc NE (taken=B1 back-edge) (fall=B4 exit)`
    - `B4` (exit): `ret 100` -/
def sampleLoopColdCfg : Cfg :=
  { blocks :=
      [ { id := 0, bodyTag := 20, isColdTrap := false, term := .fallthrough 1 }
      , { id := 1, bodyTag := 21, isColdTrap := false, term := .jcc .o 2 3 }
      , { id := 2, bodyTag := 22, isColdTrap := true,  term := .panic 500 }
      , { id := 3, bodyTag := 23, isColdTrap := false, term := .jcc .ne 1 4 }
      , { id := 4, bodyTag := 24, isColdTrap := false, term := .ret 100 } ]
    cryptosafe := false }

/-- Flag stream executing 2 hot loop iterations (steps 0..4) then exiting cleanly on step 5. -/
def loopFlagsTwoIters (step : Nat) : X64Flags :=
  if step < 4 then flagsHotNE else flagsColdE

/-- Witness 5: Loop header `B1` is protected from cold splitting, cold trap `B2` moves to tail
    `[0, 1, 3, 4, 2]`, and the multi-iteration loop trace matches identically (`decide`). -/
theorem witness_loop_header_protected_and_trace_exact :
    let res := splitHotColdLayout sampleLoopColdCfg (defaultColdMask sampleLoopColdCfg)
    res.order = [0, 1, 3, 4, 2] ∧
    res.coldSplitIdx = 4 ∧
    execLayoutTrace res.layout loopFlagsTwoIters 12 =
      execCfgTrace sampleLoopColdCfg loopFlagsTwoIters 12 := by
  decide

/-- Witness 6: `@cryptosafe = true` preserves the original identity layout verbatim (`decide`). -/
theorem witness_cryptosafe_skipped_verbatim :
    let csCfg : Cfg := { sampleHotColdCfg with cryptosafe := true }
    let res := splitHotColdLayout csCfg (defaultColdMask csCfg)
    res.order = [0, 1, 2, 3, 4] ∧
    res.cryptosafeSkipped = true ∧
    res.coldBlocksMoved = 0 ∧
    res.jccInverted = 0 ∧
    execLayoutTrace res.layout (fun _ => flagsHotNE) 8 =
      execCfgTrace csCfg (fun _ => flagsHotNE) 8 := by
  decide

end ZedVerify.X64HotColdBlockLayoutCfgSound

/-! =========================================================================
    ZERO-TRUST AXIOM AUDITS (`#guard_msgs in #print axioms`)
    ========================================================================= -/

/-- info: 'ZedVerify.X64HotColdBlockLayoutCfgSound.evalCC_invert' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.X64HotColdBlockLayoutCfgSound.evalCC_invert

/-- info: 'ZedVerify.X64HotColdBlockLayoutCfgSound.lowerTerm_exact_step_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.X64HotColdBlockLayoutCfgSound.lowerTerm_exact_step_sound

/-- info: 'ZedVerify.X64HotColdBlockLayoutCfgSound.layoutStep_bisim_cfgStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.X64HotColdBlockLayoutCfgSound.layoutStep_bisim_cfgStep

/-- info: 'ZedVerify.X64HotColdBlockLayoutCfgSound.execLayoutTrace_entry_eq_execCfgTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.X64HotColdBlockLayoutCfgSound.execLayoutTrace_entry_eq_execCfgTrace

/-- info: 'ZedVerify.X64HotColdBlockLayoutCfgSound.splitHotColdLayout_trace_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.X64HotColdBlockLayoutCfgSound.splitHotColdLayout_trace_preserved

/-- info: 'ZedVerify.X64HotColdBlockLayoutCfgSound.x64_hot_cold_block_layout_cfg_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.X64HotColdBlockLayoutCfgSound.x64_hot_cold_block_layout_cfg_master_soundness
