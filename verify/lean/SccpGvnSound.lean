/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Sparse Conditional Constant Propagation (SCCP), Dominator-Tree GVN,
  & Beyond-Perceus RC Dup/Drop Coalescing
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SccpGvnSound.lean

  Complete zero-trust formal proofs covering three optimizer soundness pillars
  plus explicit fail-closed negative-control counterexample theorems:

    Part 1 — Wegman-Zadeck 3-Level Constant Lattice & SCCP Soundness
      - Positive:
          * `meet_comm`, `meet_assoc`, `meet_idem`
          * `lat_le_antisymm`, `lat_le_trans`, `meet_is_glb`
          * `lat_finite_height_two`
          * `absBinOp_monotone`, `absBinOp_sound`
          * `absPhi_monotone`, `absPhi_sound`
          * `sccp_const_and_branch_fold_sound`
      - Negative Controls:
          * `neg_sccp_ignore_reachable_edge_unsound`
          * `neg_sccp_fold_bottom_branch_unsound`

    Part 2 — Dominator-Tree GVN (Pure SSA Hash-Consing & Congruence)
      - Positive:
          * `dominates_refl`, `dominates_trans`
          * `gvn_dom_pure_dedup_sound`
          * `gvn_hash_cons_table_sound`
      - Negative Control:
          * `neg_gvn_aliased_load_across_store_unsound`

    Part 3 — Beyond-Perceus Adjacent `dup(x); drop(x)` Cancellation &
             Borrow-Window Elision
      - Positive:
          * `adjacent_dup_drop_cancel_sound`
          * `borrow_window_elision_sound`
          * `borrow_window_preserves_rc_ge_1`
      - Negative Controls:
          * `neg_drop_before_dup_rc1_uaf`
          * `neg_borrow_window_inner_drop_uaf`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SccpGvnSound.lean
-/

namespace ZedVerify.SccpGvnSound

/-! ============================================================================
    Part 1: Wegman-Zadeck 3-Level Constant Lattice & SCCP Soundness
    ============================================================================ -/

/-- Wegman-Zadeck 3-level constant propagation lattice:
    - `.top`    : unvisited / unreachable (optimistic top)
    - `.const c`: known single integer constant `c`
    - `.bot`    : overdefined / non-constant (bottom) -/
inductive LatVal where
  | top
  | const (c : Int)
  | bot
  deriving DecidableEq, Repr

/-- Semilattice meet operator `⊓` on `LatVal`. -/
def LatVal.meet : LatVal → LatVal → LatVal
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .const a, .const b => if a == b then .const a else .bot

/-- Partial order `a ≤ b` induced by the meet semilattice (`bot ≤ const c ≤ top`). -/
def LatVal.le : LatVal → LatVal → Prop
  | .bot, _ => True
  | _, .top => True
  | .const a, .const b => a = b
  | .top, .const _ => False
  | .top, .bot => False
  | .const _, .bot => False

/-- Strict order `a < b` on `LatVal`. -/
def LatVal.lt (a b : LatVal) : Prop :=
  a.le b ∧ a ≠ b

/-- Lattice height rank: `bot ↦ 0`, `const _ ↦ 1`, `top ↦ 2`. -/
def LatVal.height : LatVal → Nat
  | .bot => 0
  | .const _ => 1
  | .top => 2

/-- **Theorem 1a (`meet_comm`)**: `LatVal.meet` is commutative. -/
theorem meet_comm (a b : LatVal) : a.meet b = b.meet a := by
  cases a <;> cases b <;> simp only [LatVal.meet]
  rename_i x y
  by_cases h : x = y
  · subst h; simp
  · have h1 : (x == y) = false := beq_false_of_ne h
    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
    simp [h1, h2]

/-- **Theorem 1b (`meet_assoc`)**: `LatVal.meet` is associative. -/
theorem meet_assoc (a b c : LatVal) : (a.meet b).meet c = a.meet (b.meet c) := by
  cases a <;> cases b <;> cases c <;> simp only [LatVal.meet]
  · rename_i x y
    by_cases h : x = y <;> simp [h]
  · rename_i x y z
    by_cases h1 : x = y
    · subst h1
      by_cases h2 : x = z <;> simp [h2]
    · by_cases h2 : y = z
      · subst h2
        have hf : (x == y) = false := beq_false_of_ne h1
        simp [hf]
      · have hf1 : (x == y) = false := beq_false_of_ne h1
        have hf2 : (y == z) = false := beq_false_of_ne h2
        simp [hf1, hf2]
  · rename_i x y
    by_cases h : x = y <;> simp [h]
  · rename_i x y
    by_cases h : x = y <;> simp [h]

/-- **Theorem 1c (`meet_idem`)**: `LatVal.meet` is idempotent. -/
theorem meet_idem (a : LatVal) : a.meet a = a := by
  cases a <;> simp [LatVal.meet]

/-- `top` is the identity element of `meet`. -/
theorem meet_top_left (a : LatVal) : LatVal.top.meet a = a := rfl

/-- `bot` is the absorbing element of `meet`. -/
theorem meet_bot_left (a : LatVal) : LatVal.bot.meet a = .bot := by
  cases a <;> rfl

/-- Equivalence between `LatVal.le` and `a.meet b = a`. -/
theorem le_iff_meet_eq (a b : LatVal) : a.le b ↔ a.meet b = a := by
  cases a <;> cases b <;> simp [LatVal.le, LatVal.meet]

/-- Reflexivity of `LatVal.le`. -/
theorem lat_le_refl (a : LatVal) : a.le a := by
  cases a <;> simp [LatVal.le]

/-- **Theorem 1d (`lat_le_antisymm`)**: Antisymmetry of `LatVal.le`. -/
theorem lat_le_antisymm {a b : LatVal} (hab : a.le b) (hba : b.le a) : a = b := by
  cases a <;> cases b <;> simp [LatVal.le] at hab hba ⊢
  exact hab

/-- **Theorem 1e (`lat_le_trans`)**: Transitivity of `LatVal.le`. -/
theorem lat_le_trans {a b c : LatVal} (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp [LatVal.le] at hab hbc ⊢
  exact Eq.trans hab hbc

/-- **Theorem 1f (`meet_is_glb`)**: `a.meet b` is the greatest lower bound of `a` and `b`. -/
theorem meet_is_glb (a b : LatVal) :
    (a.meet b).le a ∧ (a.meet b).le b ∧
    (∀ z : LatVal, z.le a → z.le b → z.le (a.meet b)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> cases b <;> simp [LatVal.meet, LatVal.le]
    rename_i x y
    by_cases h : x = y <;> simp [h]
  · cases a <;> cases b <;> simp [LatVal.meet, LatVal.le]
    rename_i x y
    by_cases h : x = y <;> simp [h]
  · intro z hza hzb
    cases z <;> cases a <;> cases b <;> simp [LatVal.meet, LatVal.le] at hza hzb ⊢
    · exact hzb
    · exact hza
    · subst hza; subst hzb; simp

/-- Strict lattice descent strictly decreases `LatVal.height`. -/
theorem lat_lt_height {a b : LatVal} (hlt : a.lt b) : a.height < b.height := by
  rcases hlt with ⟨hle, hne⟩
  cases a <;> cases b <;> simp [LatVal.le, LatVal.height] at hle hne ⊢
  exact absurd hle hne

/-- **Theorem 1g (`lat_finite_height_two`)**: The Wegman-Zadeck lattice has finite height `2`:
    every lattice value has `height ≤ 2`, every strict descent decreases height by at least `1`,
    and no strictly descending chain of length `3` (`x3 < x2 < x1 < x0`) exists. -/
theorem lat_finite_height_two :
    (∀ x : LatVal, x.height ≤ 2) ∧
    (∀ x0 x1 x2 x3 : LatVal, x3.lt x2 → x2.lt x1 → x1.lt x0 → False) := by
  refine ⟨?_, ?_⟩
  · intro x; cases x <;> simp [LatVal.height]
  · intro x0 x1 x2 x3 h32 h21 h10
    have h1 := lat_lt_height h32
    have h2 := lat_lt_height h21
    have h3 := lat_lt_height h10
    have hBound : x0.height ≤ 2 := by cases x0 <;> simp [LatVal.height]
    omega

/-- Pure binary SSA operations tracked by SCCP. -/
inductive SsaBinOp where
  | add
  | sub
  | mul
  | eq
  | lt
  deriving DecidableEq, Repr

/-- Exact concrete integer semantics of `SsaBinOp` (comparisons return `1` for true, `0` for false). -/
def evalBinOp : SsaBinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .eq,  a, b => if a == b then 1 else 0
  | .lt,  a, b => if a < b then 1 else 0

/-- Optimistic Wegman-Zadeck abstract transfer function for `SsaBinOp`:
    `.bot` absorbs `.top`, `.top` waits for reachability, and two `.const` values fold. -/
def absBinOp (op : SsaBinOp) : LatVal → LatVal → LatVal
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, _ => .top
  | _, .top => .top
  | .const a, .const b => .const (evalBinOp op a b)

/-- Concretization predicate `γ(v, l)`: concrete integer `v` is represented by abstract value `l`. -/
def gamma (v : Int) : LatVal → Prop
  | .top => False
  | .const c => v = c
  | .bot => True

/-- Antitonicity of `gamma`: descending in the lattice (`b ≤ a`) enlarges the concretization set. -/
theorem gamma_antitone {v : Int} {a b : LatVal} (hv : gamma v a) (hle : b.le a) :
    gamma v b := by
  cases a <;> cases b <;> simp [gamma, LatVal.le] at hv hle ⊢
  subst hle; exact hv

/-- **Theorem 1h (`absBinOp_monotone`)**: The SCCP binary transfer function is monotone
    in both arguments over the Wegman-Zadeck lattice. -/
theorem absBinOp_monotone (op : SsaBinOp) {a1 a2 b1 b2 : LatVal}
    (ha : a1.le a2) (hb : b1.le b2) :
    (absBinOp op a1 b1).le (absBinOp op a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [LatVal.le, absBinOp] at ha hb ⊢
  subst ha; subst hb; rfl

/-- **Theorem 1i (`absBinOp_sound`)**: If `v1 ∈ γ(a)` and `v2 ∈ γ(b)`, then
    `evalBinOp op v1 v2 ∈ γ(absBinOp op a b)`. -/
theorem absBinOp_sound (op : SsaBinOp) {v1 v2 : Int} {a b : LatVal}
    (h1 : gamma v1 a) (h2 : gamma v2 b) :
    gamma (evalBinOp op v1 v2) (absBinOp op a b) := by
  cases a <;> cases b <;> simp [gamma, absBinOp] at h1 h2 ⊢
  subst h1; subst h2; rfl

/-- SCCP abstract `phi` transfer function over incoming `(edgeExecutable, edgeLatVal)` pairs:
    meets ONLY executable (`true`) incoming edges, ignoring unreachable (`false`) edges. -/
def absPhi : List (Bool × LatVal) → LatVal
  | [] => .top
  | (exec, v) :: rest =>
      if exec then v.meet (absPhi rest) else absPhi rest

/-- Pointwise ordering on incoming `phi` edge states: an edge may become executable
    (`false → true`) and/or its lattice value may descend (`l1 ≤ l2`). -/
def phiEdgeLe (e1 e2 : Bool × LatVal) : Prop :=
  (e2.1 = true → e1.1 = true) ∧ e1.2.le e2.2

/-- Element-wise lifting of `phiEdgeLe` to equal-length incoming edge lists. -/
inductive PhiEdgesLe : List (Bool × LatVal) → List (Bool × LatVal) → Prop where
  | nil : PhiEdgesLe [] []
  | cons {x y : Bool × LatVal} {xs ys : List (Bool × LatVal)}
      (hxy : phiEdgeLe x y) (hRest : PhiEdgesLe xs ys) :
      PhiEdgesLe (x :: xs) (y :: ys)

/-- **Theorem 1j (`absPhi_monotone`)**: `absPhi` is monotone with respect to edge reachability
    growth and lattice descent on every incoming edge. -/
theorem absPhi_monotone :
    ∀ (xs ys : List (Bool × LatVal)),
      PhiEdgesLe xs ys →
      (absPhi xs).le (absPhi ys) := by
  intro xs ys h
  induction h with
  | nil => exact lat_le_refl .top
  | @cons x y xs' ys' hxy _ ih =>
      rcases x with ⟨ex, vx⟩
      rcases y with ⟨ey, vy⟩
      rcases hxy with ⟨hExec, hVal⟩
      simp only [absPhi]
      cases ey
      · cases ex
        · exact ih
        · exact lat_le_trans (meet_is_glb vx (absPhi xs')).2.1 ih
      · have hex : ex = true := hExec rfl
        subst hex
        simp only [↓reduceIte]
        have hMeet := meet_is_glb vx (absPhi xs')
        have hTarget := meet_is_glb vy (absPhi ys')
        exact hTarget.2.2 (vx.meet (absPhi xs'))
          (lat_le_trans hMeet.1 hVal)
          (lat_le_trans hMeet.2.1 ih)

/-- **Theorem 1k (`absPhi_sound`)**: If a concrete value `v` enters a `phi` node along any
    executable incoming edge `(true, l)` with `gamma v l`, then `gamma v (absPhi edges)`. -/
theorem absPhi_sound :
    ∀ (edges : List (Bool × LatVal)) (v : Int) (l : LatVal),
      (true, l) ∈ edges →
      gamma v l →
      gamma v (absPhi edges) := by
  intro edges v l hMem hv
  induction edges with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨ex, vx⟩
      simp only [absPhi]
      rcases List.mem_cons.mp hMem with hEq | hTl
      · cases hEq
        simp only [↓reduceIte]
        exact gamma_antitone hv (meet_is_glb l (absPhi tl)).1
      · have hTailGamma := ih hTl
        cases ex
        · exact hTailGamma
        · simp only [↓reduceIte]
          exact gamma_antitone hTailGamma (meet_is_glb vx (absPhi tl)).2.1

/-- Concrete conditional branch target selection: nonzero goes to `tgtTrue`, zero goes to `tgtFalse`. -/
def evalCondBr (condVal : Int) (tgtTrue tgtFalse : Nat) : Nat :=
  if condVal != 0 then tgtTrue else tgtFalse

/-- SCCP branch folding rewrite: if abstract condition is `.const c`, fold to an unconditional
    target (`tgtTrue` when `c ≠ 0`, `tgtFalse` when `c = 0`); otherwise keep `evalCondBr`. -/
def evalFoldedCondBr (absCond : LatVal) (condVal : Int) (tgtTrue tgtFalse : Nat) : Nat :=
  match absCond with
  | .const c => if c != 0 then tgtTrue else tgtFalse
  | .top => evalCondBr condVal tgtTrue tgtFalse
  | .bot => evalCondBr condVal tgtTrue tgtFalse

/-- SCCP edge reachability flag for conditional branches: when `absCond = .const c`,
    the untaken branch edge is marked unreachable (`false`). -/
def sccpBranchEdgeExec (absCond : LatVal) (isTrueEdge : Bool) : Bool :=
  match absCond with
  | .top => false
  | .bot => true
  | .const c => if isTrueEdge then (c != 0) else (c == 0)

/-- **Theorem 1l (`sccp_const_and_branch_fold_sound`)**:
    In any reachable concrete state `env` sound with respect to `absEnv`
    (`∀ r, gamma (env r) (absEnv r)`):
    1. Constant folding: if `absEnv r = .const c`, then `env r = c`.
    2. Branch folding: for any `condBr r tgtTrue tgtFalse`, the folded branch selects the
       exact same successor block as `evalCondBr (env r) tgtTrue tgtFalse`.
    3. Unreachable edge soundness: if `sccpBranchEdgeExec (absEnv r) true = false`, concrete
       execution can never take the `tgtTrue` branch; if `sccpBranchEdgeExec (absEnv r) false = false`,
       concrete execution can never take the `tgtFalse` branch. -/
theorem sccp_const_and_branch_fold_sound
    (env : Nat → Int) (absEnv : Nat → LatVal)
    (hSound : ∀ r, gamma (env r) (absEnv r))
    (r tgtTrue tgtFalse : Nat) :
    (∀ c, absEnv r = .const c → env r = c) ∧
    evalFoldedCondBr (absEnv r) (env r) tgtTrue tgtFalse =
      evalCondBr (env r) tgtTrue tgtFalse ∧
    (sccpBranchEdgeExec (absEnv r) true = false → env r = 0) ∧
    (sccpBranchEdgeExec (absEnv r) false = false → env r ≠ 0) := by
  have hr := hSound r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hc] at hr
    exact hr
  · cases hAbs : absEnv r <;> simp [hAbs, evalFoldedCondBr, evalCondBr] at hr ⊢
    subst hr; rfl
  · intro hUnreach
    cases hAbs : absEnv r <;> simp [hAbs, sccpBranchEdgeExec, gamma] at hr hUnreach
    subst hr
    exact hUnreach
  · intro hUnreach
    cases hAbs : absEnv r <;> simp [hAbs, sccpBranchEdgeExec, gamma] at hr hUnreach
    subst hr
    exact hUnreach

/-- **Negative Control 1a (`neg_sccp_ignore_reachable_edge_unsound`)**:
    If a buggy SCCP pass ignores an executable incoming edge `(true, .const 99)` on a `phi`
    node with edges `[(true, .const 7), (true, .const 99)]`, it falsely concludes `.const 7`,
    whereas the sound `absPhi` produces `.bot` — and concrete value `99` violates `gamma 99 (.const 7)`! -/
theorem neg_sccp_ignore_reachable_edge_unsound :
    let edges : List (Bool × LatVal) := [(true, .const 7), (true, .const 99)]
    let buggyPhi : LatVal := absPhi [(true, .const 7), (false, .const 99)]
    absPhi edges = .bot ∧
    buggyPhi = .const 7 ∧
    ¬ gamma 99 buggyPhi := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  simp [absPhi, LatVal.meet, gamma] at h

/-- **Negative Control 1b (`neg_sccp_fold_bottom_branch_unsound`)**:
    Folding a conditional branch whose condition is `.bot` (overdefined) to always jump to
    `tgtTrue = 10` diverges from concrete execution when the runtime condition is `0`
    (which must jump to `tgtFalse = 20 ≠ 10`). -/
theorem neg_sccp_fold_bottom_branch_unsound :
    sccpBranchEdgeExec .bot true = true ∧
    sccpBranchEdgeExec .bot false = true ∧
    evalCondBr 0 10 20 = 20 ∧
    evalCondBr 0 10 20 ≠ 10 := by
  decide

/-! ============================================================================
    Part 2: Dominator-Tree GVN (Pure SSA Hash-Consing & Congruence)
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Basic block identifier. -/
abbrev BlockId := Nat

/-- Memory address identifier. -/
abbrev Addr := Nat

/-- Minimal directed CFG over `BlockId`s with an entry block and successor relation. -/
structure Cfg where
  entry : BlockId
  edge : BlockId → BlockId → Prop

/-- Inductive path relation `CfgPath cfg src dst p`: `p` is a valid block list from `src` to `dst`. -/
inductive CfgPath (cfg : Cfg) : BlockId → BlockId → List BlockId → Prop where
  | refl (b : BlockId) : CfgPath cfg b b [b]
  | step {a b c : BlockId} {p : List BlockId}
      (hEdge : cfg.edge a b) (hRest : CfgPath cfg b c p) :
      CfgPath cfg a c (a :: p)

/-- The start block of any `CfgPath` is a member of the path. -/
theorem cfgPath_mem_start {cfg : Cfg} {a b : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) : a ∈ p := by
  cases hp with
  | refl _ => exact List.mem_cons_self ..
  | step _ _ => exact List.mem_cons_self ..

/-- The end block of any `CfgPath` is a member of the path. -/
theorem cfgPath_mem_end {cfg : Cfg} {a b : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) : b ∈ p := by
  induction hp with
  | refl _ => exact List.mem_cons_self ..
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Prefix extraction: if `d ∈ p` for a path `a →* b`, there is a prefix path `a →* d`
    whose blocks are a subset of `p`. -/
theorem cfgPath_split_prefix {cfg : Cfg} {a b d : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) (hd : d ∈ p) :
    ∃ p1, CfgPath cfg a d p1 ∧ (∀ x, x ∈ p1 → x ∈ p) := by
  induction hp with
  | refl x =>
      have hEq : d = x := List.mem_singleton.mp hd
      subst hEq
      exact ⟨[d], .refl d, fun _ hx => hx⟩
  | @step x y z rest hEdge hRest ih =>
      rcases List.mem_cons.mp hd with hEq | hInRest
      · subst hEq
        exact ⟨[d], .refl d, fun w hw => by
          have hwx : w = d := List.mem_singleton.mp hw
          subst hwx
          exact List.mem_cons_self ..⟩
      · rcases ih hInRest with ⟨p1, hp1, hSub⟩
        exact ⟨x :: p1, .step hEdge hp1, fun w hw => by
          rcases List.mem_cons.mp hw with hwx | hw1
          · subst hwx; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hSub w hw1)⟩

/-- Dominator relation `Dominates cfg d u`: every CFG path from `cfg.entry` to `u`
    must pass through `d`. -/
def Dominates (cfg : Cfg) (d u : BlockId) : Prop :=
  ∀ p, CfgPath cfg cfg.entry u p → d ∈ p

/-- **Theorem 2a (`dominates_refl`)**: Dominance is reflexive. -/
theorem dominates_refl (cfg : Cfg) (b : BlockId) : Dominates cfg b b := by
  intro p hp
  exact cfgPath_mem_end hp

/-- **Theorem 2b (`dominates_trans`)**: Dominance is transitive. -/
theorem dominates_trans (cfg : Cfg) {a b c : BlockId}
    (hab : Dominates cfg a b) (hbc : Dominates cfg b c) :
    Dominates cfg a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  rcases cfgPath_split_prefix hp hb with ⟨p1, hp1, hSub⟩
  have ha : a ∈ p1 := hab p1 hp1
  exact hSub a ha

/-- Pure SSA expression eligible for dominator-tree GVN hash-consing. -/
inductive PureExpr where
  | const (c : Int)
  | neg (r : VReg)
  | bin (op : SsaBinOp) (r1 r2 : VReg)
  deriving DecidableEq, Repr

/-- Evaluate a `PureExpr` under a register valuation `env`. -/
def evalPureExpr (env : VReg → Int) : PureExpr → Int
  | .const c => c
  | .neg r => -(env r)
  | .bin op r1 r2 => evalBinOp op (env r1) (env r2)

/-- Congruence of two pure expressions under `env`: identical operator structure
    and runtime-equal operands. -/
def exprCongruent (env : VReg → Int) : PureExpr → PureExpr → Prop
  | .const c1, .const c2 => c1 = c2
  | .neg a, .neg b => env a = env b
  | .bin op1 a1 a2, .bin op2 b1 b2 => op1 = op2 ∧ env a1 = env b1 ∧ env a2 = env b2
  | _, _ => False

/-- Congruent pure expressions always evaluate to the exact same integer. -/
theorem evalPureExpr_of_congruent (env : VReg → Int) {e1 e2 : PureExpr}
    (hCong : exprCongruent env e1 e2) :
    evalPureExpr env e1 = evalPureExpr env e2 := by
  cases e1 <;> cases e2 <;> simp [exprCongruent, evalPureExpr] at hCong ⊢
  · exact hCong
  · rw [hCong]
  · rcases hCong with ⟨hOp, h1, h2⟩
    subst hOp; rw [h1, h2]

/-- Single-static-assignment (SSA) register update helper. -/
def updateReg (env : VReg → Int) (dst : VReg) (v : Int) : VReg → Int :=
  fun r => if r == dst then v else env r

/-- **Theorem 2c (`gvn_dom_pure_dedup_sound`)**:
    Suppose block `d` dominates block `u` (`Dominates cfg d u`) along a reachable path `p`
    from `cfg.entry` to `u`. If `d` defines `dst1 := evalPureExpr env e1` (so along any
    execution trace passing through `d` and preserving SSA immutability, `env dst1 = evalPureExpr env e1`),
    and `u` computes a congruent pure expression `e2` (`exprCongruent env e1 e2`),
    then replacing `dst2 := e2` with the GVN copy `dst2 := dst1` produces the exact same
    register file `updateReg env dst2 (env dst1) = updateReg env dst2 (evalPureExpr env e2)`! -/
theorem gvn_dom_pure_dedup_sound
    (cfg : Cfg) (d u : BlockId) (p : List BlockId)
    (hDom : Dominates cfg d u)
    (hPath : CfgPath cfg cfg.entry u p)
    (env : VReg → Int) (dst1 dst2 : VReg) (e1 e2 : PureExpr)
    (hSsaDefAtDom : d ∈ p → env dst1 = evalPureExpr env e1)
    (hCong : exprCongruent env e1 e2) :
    updateReg env dst2 (env dst1) = updateReg env dst2 (evalPureExpr env e2) := by
  have hdInP : d ∈ p := hDom p hPath
  have hVal1 : env dst1 = evalPureExpr env e1 := hSsaDefAtDom hdInP
  have hValEq : evalPureExpr env e1 = evalPureExpr env e2 :=
    evalPureExpr_of_congruent env hCong
  rw [hVal1, hValEq]

/-- Hash-consing table for dominator-scoped GVN: maps pure expression keys to
    dominating representative SSA registers `(key, repReg, defBlock)`. -/
abbrev GvnTable := List (PureExpr × VReg × BlockId)

/-- Lookup the first matching pure expression in the dominator-scoped GVN table. -/
def gvnLookup (tbl : GvnTable) (key : PureExpr) : Option (VReg × BlockId) :=
  match tbl with
  | [] => none
  | (k, rep, blk) :: rest =>
      if k == key then some (rep, blk) else gvnLookup rest key

/-- Soundness invariant of a dominator-scoped GVN table at current block `cur`:
    every entry `(k, rep, blk)` is defined in a block `blk` dominating `cur`,
    and `rep` holds the exact runtime value `evalPureExpr env k`. -/
def GvnTableValid (cfg : Cfg) (cur : BlockId) (env : VReg → Int) (tbl : GvnTable) : Prop :=
  ∀ k rep blk, (k, rep, blk) ∈ tbl →
    Dominates cfg blk cur ∧ env rep = evalPureExpr env k

/-- **Theorem 2d (`gvn_hash_cons_table_sound`)**:
    1. Lookup soundness: if `GvnTableValid cfg cur env tbl` and `gvnLookup tbl e = some (rep, blk)`,
       then `Dominates cfg blk cur` and `env rep = evalPureExpr env e`.
    2. Scoped child propagation: if `Dominates cfg cur child`, then the same table remains valid
       at `child` (`GvnTableValid cfg child env tbl`). -/
theorem gvn_hash_cons_table_sound
    (cfg : Cfg) (cur child : BlockId) (env : VReg → Int) (tbl : GvnTable)
    (hValid : GvnTableValid cfg cur env tbl) :
    (∀ e rep blk, gvnLookup tbl e = some (rep, blk) →
      Dominates cfg blk cur ∧ env rep = evalPureExpr env e) ∧
    (Dominates cfg cur child → GvnTableValid cfg child env tbl) := by
  refine ⟨?_, ?_⟩
  · intro e rep blk hLook
    induction tbl with
    | nil => simp [gvnLookup] at hLook
    | cons hd tl ih =>
        rcases hd with ⟨k, r, b⟩
        simp only [gvnLookup] at hLook
        by_cases hk : k = e
        · subst hk
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLook
          rcases hLook with ⟨hRep, hBlk⟩
          subst hRep; subst hBlk
          exact hValid k r b (List.mem_cons_self ..)
        · have hf : (k == e) = false := beq_false_of_ne hk
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hLook
          exact ih (fun k' r' b' hm => hValid k' r' b' (List.mem_cons_of_mem _ hm)) hLook
  · intro hDomChild k rep blk hMem
    rcases hValid k rep blk hMem with ⟨hDomCur, hVal⟩
    exact ⟨dominates_trans cfg hDomCur hDomChild, hVal⟩

/-- Minimal memory + register state for testing effectful load/store GVN negative control. -/
structure MemState where
  regs : VReg → Int
  mem  : Addr → Int

/-- Effectful SSA instructions: `load dst addr`, `store addr val`, and `copy dst src`. -/
inductive MemInst where
  | load  (dst : VReg) (addr : Addr)
  | store (addr : Addr) (val : Int)
  | copy  (dst src : VReg)
  deriving DecidableEq, Repr

/-- Execute a single `MemInst`. -/
def execMemInst (st : MemState) : MemInst → MemState
  | .load dst a => { st with regs := updateReg st.regs dst (st.mem a) }
  | .store a v  => { st with mem := fun x => if x == a then v else st.mem x }
  | .copy dst s => { st with regs := updateReg st.regs dst (st.regs s) }

/-- Execute a sequence of `MemInst`s. -/
def execMemProg : List MemInst → MemState → MemState
  | [], st => st
  | i :: rest, st => execMemProg rest (execMemInst st i)

/-- **Negative Control 2 (`neg_gvn_aliased_load_across_store_unsound`)**:
    Effectful / aliased loads CANNOT be GVN-deduplicated across an intervening `store`:
    executing `[load r1 0, store 0 99, load r2 0]` yields `r2 = 99`, whereas naively
    GVN-deduplicating the second load into `[load r1 0, store 0 99, copy r2 r1]` yields
    `r2 = 10 ≠ 99`! -/
theorem neg_gvn_aliased_load_across_store_unsound :
    let st0 : MemState := { regs := fun _ => 0, mem := fun a => if a == 0 then 10 else 0 }
    let origProg : List MemInst := [.load 1 0, .store 0 99, .load 2 0]
    let badGvnProg : List MemInst := [.load 1 0, .store 0 99, .copy 2 1]
    (execMemProg origProg st0).regs 2 = 99 ∧
    (execMemProg badGvnProg st0).regs 2 = 10 ∧
    (execMemProg origProg st0).regs 2 ≠ (execMemProg badGvnProg st0).regs 2 := by
  decide

/-! ============================================================================
    Part 3: Beyond-Perceus Adjacent `dup(x); drop(x)` Cancellation &
            Borrow-Window Elision
    ============================================================================ -/

/-- Heap object identifier for Perceus reference-counting model. -/
abbrev ObjId := Nat

/-- Perceus RC heap: maps each `ObjId` to `some (rc, payload)` if live, or `none` if freed. -/
abbrev RcHeap := ObjId → Option (Nat × Int)

/-- Execution result of RC operations: either `.ok heap` or `.trapUaf` (use-after-free / double-free). -/
inductive RcResult where
  | ok (h : RcHeap)
  | trapUaf

/-- Predicate asserting object `x` is live in `h` with reference count `rc ≥ 1`. -/
def isLiveObj (h : RcHeap) (x : ObjId) : Prop :=
  ∃ rc v, h x = some (rc, v) ∧ rc ≥ 1

/-- Update a single slot in an `RcHeap`. -/
def setHeap (h : RcHeap) (x : ObjId) (val : Option (Nat × Int)) : RcHeap :=
  fun y => if y == x then val else h y

/-- Perceus RC instruction set. -/
inductive RcOp where
  | dup  (x : ObjId)
  | drop (x : ObjId)
  | read (x : ObjId)
  deriving DecidableEq, Repr

/-- Exact operational semantics of a single Perceus `RcOp`:
    - `dup x`: requires `x` live with `rc ≥ 1`, increments `rc` to `rc + 1`; otherwise traps UAF.
    - `drop x`: requires `x` live with `rc ≥ 1`; if `rc = 1` frees `x` (`none`), else decrements `rc - 1`;
      if already freed or `rc = 0`, traps UAF.
    - `read x`: requires `x` live with `rc ≥ 1`, leaves heap unchanged; otherwise traps UAF. -/
def execRcOp (h : RcHeap) : RcOp → RcResult
  | .dup x =>
      match h x with
      | some (rc, v) =>
          if rc ≥ 1 then .ok (setHeap h x (some (rc + 1, v))) else .trapUaf
      | none => .trapUaf
  | .drop x =>
      match h x with
      | some (rc, v) =>
          if rc > 1 then .ok (setHeap h x (some (rc - 1, v)))
          else if rc == 1 then .ok (setHeap h x none)
          else .trapUaf
      | none => .trapUaf
  | .read x =>
      match h x with
      | some (rc, _) => if rc ≥ 1 then .ok h else .trapUaf
      | none => .trapUaf

/-- Execute a list of Perceus `RcOp`s sequentially, short-circuiting on `.trapUaf`. -/
def execRcProg : List RcOp → RcHeap → RcResult
  | [], h => .ok h
  | op :: rest, h =>
      match execRcOp h op with
      | .ok h' => execRcProg rest h'
      | .trapUaf => .trapUaf

/-- Helper: executing a concatenated program equals sequential execution. -/
theorem execRcProg_append (p1 p2 : List RcOp) (h : RcHeap) :
    execRcProg (p1 ++ p2) h =
      match execRcProg p1 h with
      | .ok h' => execRcProg p2 h'
      | .trapUaf => .trapUaf := by
  induction p1 generalizing h with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, execRcProg]
      cases execRcOp h op with
      | ok h' => exact ih h'
      | trapUaf => rfl

/-- Helper: setting slot `x` twice overwrites the first write. -/
theorem setHeap_same (h : RcHeap) (x : ObjId) (v1 v2 : Option (Nat × Int)) :
    setHeap (setHeap h x v1) x v2 = setHeap h x v2 := by
  funext y
  simp only [setHeap]
  by_cases hy : y = x
  · subst hy; simp
  · have hf : (y == x) = false := beq_false_of_ne hy
    simp [hf]

/-- Helper: writing back the existing value `h x` is a no-op on `h`. -/
theorem setHeap_self (h : RcHeap) (x : ObjId) :
    setHeap h x (h x) = h := by
  funext y
  simp only [setHeap]
  by_cases hy : y = x
  · subst hy; simp
  · have hf : (y == x) = false := beq_false_of_ne hy
    simp [hf]

/-- Helper: commuting `setHeap` on two distinct objects `x ≠ y`. -/
theorem setHeap_comm (h : RcHeap) {x y : ObjId} (hne : x ≠ y)
    (vx vy : Option (Nat × Int)) :
    setHeap (setHeap h x vx) y vy = setHeap (setHeap h y vy) x vx := by
  funext z
  simp only [setHeap]
  by_cases hzx : z = x
  · subst hzx
    have hf : (z == y) = false := beq_false_of_ne hne
    simp [hf]
  · by_cases hzy : z = y
    · subst hzy
      have hf : (z == x) = false := beq_false_of_ne (Ne.symm hne)
      simp [hf]
    · have hfx : (z == x) = false := beq_false_of_ne hzx
      have hfy : (z == y) = false := beq_false_of_ne hzy
      simp [hfx, hfy]

/-- **Theorem 3a (`adjacent_dup_drop_cancel_sound`)**:
    Beyond-Perceus adjacent `dup(x); drop(x)` cancellation is sound: whenever `x` is live
    (`rc ≥ 1`), executing `[.dup x, .drop x]` yields `.ok h` — preserving exact RC balance
    for every object and `rc ≥ 1` safety! -/
theorem adjacent_dup_drop_cancel_sound (h : RcHeap) (x : ObjId) (hLive : isLiveObj h x) :
    execRcProg [.dup x, .drop x] h = .ok h := by
  rcases hLive with ⟨rc, v, hx, hge⟩
  have hgt : rc + 1 > 1 := by omega
  simp only [execRcProg, execRcOp, hx, hge, ↓reduceIte]
  have hSlot : setHeap h x (some (rc + 1, v)) x = some (rc + 1, v) := by
    simp [setHeap]
  rw [hSlot]
  simp only [hgt, ↓reduceIte, Nat.add_sub_cancel]
  rw [setHeap_same, ← hx, setHeap_self]

/-- Borrow-window safety predicate for an instruction `op` with respect to borrowed object `x`:
    `op` may read `x` or perform any RC operation on any other object `y ≠ x`,
    but must NOT `dup x` or `drop x`. -/
def isBorrowWindowOp (x : ObjId) : RcOp → Prop
  | .read _ => True
  | .dup y  => y ≠ x
  | .drop y => y ≠ x

/-- A borrow window `W` for `x` consists exclusively of `isBorrowWindowOp x` instructions. -/
def isBorrowWindow (x : ObjId) (W : List RcOp) : Prop :=
  ∀ op, op ∈ W → isBorrowWindowOp x op

/-- Helper: incrementing `x`'s RC by `+1` commutes with every single borrow-window op `op`,
    and preserves `x`'s live status `(rc, v)`. -/
theorem borrow_window_op_comm (h : RcHeap) (x : ObjId) (rc : Nat) (v : Int)
    (hx : h x = some (rc, v)) (hge : rc ≥ 1)
    (op : RcOp) (hWin : isBorrowWindowOp x op) :
    match execRcOp h op with
    | .ok h' =>
        h' x = some (rc, v) ∧
        execRcOp (setHeap h x (some (rc + 1, v))) op =
          .ok (setHeap h' x (some (rc + 1, v)))
    | .trapUaf =>
        execRcOp (setHeap h x (some (rc + 1, v))) op = .trapUaf := by
  cases op with
  | read y =>
      by_cases hy : y = x
      · subst hy
        have hge1 : rc + 1 ≥ 1 := by omega
        simp [execRcOp, hx, hge, hge1, setHeap]
      · have hf : (y == x) = false := beq_false_of_ne hy
        simp only [execRcOp, setHeap, hf, Bool.false_eq_true, ↓reduceIte]
        cases hhy : h y with
        | none => rfl
        | some p =>
            rcases p with ⟨rcy, vy⟩
            by_cases hrcy : rcy ≥ 1
            · simp [hrcy, hx]
            · simp [hrcy]
  | dup y =>
      have hne : y ≠ x := hWin
      have hf : (y == x) = false := beq_false_of_ne hne
      have hfx : (x == y) = false := beq_false_of_ne (Ne.symm hne)
      simp only [execRcOp]
      have hSlot : setHeap h x (some (rc + 1, v)) y = h y := by simp [setHeap, hf]
      rw [hSlot]
      cases hhy : h y with
      | none => rfl
      | some p =>
          rcases p with ⟨rcy, vy⟩
          by_cases hrcy : rcy ≥ 1
          · simp only [hrcy, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · simp [setHeap, hfx, hx]
            · congr 1
              exact setHeap_comm h (Ne.symm hne) (some (rc + 1, v)) (some (rcy + 1, vy))
          · simp [hrcy]
  | drop y =>
      have hne : y ≠ x := hWin
      have hf : (y == x) = false := beq_false_of_ne hne
      have hfx : (x == y) = false := beq_false_of_ne (Ne.symm hne)
      simp only [execRcOp]
      have hSlot : setHeap h x (some (rc + 1, v)) y = h y := by simp [setHeap, hf]
      rw [hSlot]
      cases hhy : h y with
      | none => rfl
      | some p =>
          rcases p with ⟨rcy, vy⟩
          by_cases hgt : rcy > 1
          · simp only [hgt, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · simp [setHeap, hfx, hx]
            · congr 1
              exact setHeap_comm h (Ne.symm hne) (some (rc + 1, v)) (some (rcy - 1, vy))
          · by_cases heq1 : rcy = 1
            · subst heq1
              simp only [hgt, ↓reduceIte, beq_self_eq_true]
              refine ⟨?_, ?_⟩
              · simp [setHeap, hfx, hx]
              · congr 1
                exact setHeap_comm h (Ne.symm hne) (some (rc + 1, v)) none
            · have hf1 : (rcy == 1) = false := beq_false_of_ne heq1
              simp [hgt, hf1]

/-- Helper: lifting `borrow_window_op_comm` across an entire borrow window `W`. -/
theorem borrow_window_prog_comm (W : List RcOp) (h : RcHeap) (x : ObjId) (rc : Nat) (v : Int)
    (hx : h x = some (rc, v)) (hge : rc ≥ 1)
    (hWin : isBorrowWindow x W) :
    match execRcProg W h with
    | .ok h' =>
        h' x = some (rc, v) ∧
        execRcProg W (setHeap h x (some (rc + 1, v))) =
          .ok (setHeap h' x (some (rc + 1, v)))
    | .trapUaf =>
        execRcProg W (setHeap h x (some (rc + 1, v))) = .trapUaf := by
  induction W generalizing h with
  | nil =>
      exact ⟨hx, rfl⟩
  | cons op rest ih =>
      have hOp : isBorrowWindowOp x op := hWin op (List.mem_cons_self ..)
      have hRest : isBorrowWindow x rest := fun o ho => hWin o (List.mem_cons_of_mem _ ho)
      have hStep := borrow_window_op_comm h x rc v hx hge op hOp
      simp only [execRcProg]
      cases hExec : execRcOp h op with
      | trapUaf =>
          rw [hExec] at hStep
          rw [hStep]
      | ok h1 =>
          rw [hExec] at hStep
          rcases hStep with ⟨hx1, hEq1⟩
          rw [hEq1]
          exact ih h1 hx1 hRest

/-- **Theorem 3b (`borrow_window_elision_sound`)**:
    Beyond-Perceus borrow-window elision is sound: if `x` is live (`rc ≥ 1`) in `h`
    and `W` is a borrow window for `x`, then executing `[.dup x] ++ W ++ [.drop x]`
    produces the EXACT same `RcResult` (identical final heap or identical trap) as
    executing `W` directly! -/
theorem borrow_window_elision_sound (h : RcHeap) (x : ObjId) (W : List RcOp)
    (hLive : isLiveObj h x) (hWin : isBorrowWindow x W) :
    execRcProg ([.dup x] ++ W ++ [.drop x]) h = execRcProg W h := by
  rcases hLive with ⟨rc, v, hx, hge⟩
  rw [List.append_assoc, execRcProg_append]
  have hDup : execRcProg [.dup x] h = .ok (setHeap h x (some (rc + 1, v))) := by
    simp [execRcProg, execRcOp, hx, hge]
  rw [hDup]
  dsimp only
  rw [execRcProg_append]
  have hComm := borrow_window_prog_comm W h x rc v hx hge hWin
  cases hW : execRcProg W h with
  | trapUaf =>
      rw [hW] at hComm
      rw [hComm]
  | ok h' =>
      rw [hW] at hComm
      rcases hComm with ⟨hx', hEq'⟩
      rw [hEq']
      have hgt : rc + 1 > 1 := by omega
      dsimp only
      simp only [execRcProg, execRcOp]
      have hSlot : setHeap h' x (some (rc + 1, v)) x = some (rc + 1, v) := by
        simp [setHeap]
      rw [hSlot]
      simp only [hgt, ↓reduceIte, Nat.add_sub_cancel]
      rw [setHeap_same, ← hx', setHeap_self]

/-- **Theorem 3c (`borrow_window_preserves_rc_ge_1`)**:
    Whenever `x` starts live with `rc ≥ 1` and borrow window `W` succeeds (`execRcProg W h = .ok h'`),
    object `x` retains its exact reference count `rc ≥ 1` and payload `v` in `h'`. -/
theorem borrow_window_preserves_rc_ge_1 (h h' : RcHeap) (x : ObjId) (W : List RcOp)
    (rc : Nat) (v : Int) (hx : h x = some (rc, v)) (hge : rc ≥ 1)
    (hWin : isBorrowWindow x W) (hOk : execRcProg W h = .ok h') :
    h' x = some (rc, v) ∧ isLiveObj h' x := by
  have hComm := borrow_window_prog_comm W h x rc v hx hge hWin
  rw [hOk] at hComm
  exact ⟨hComm.1, ⟨rc, v, hComm.1, hge⟩⟩

/-- **Negative Control 3a (`neg_drop_before_dup_rc1_uaf`)**:
    Reordering `drop(x)` before `dup(x)` when `rc == 1` triggers a premature use-after-free!
    Starting from `h0` with `h0 0 = some (1, 42)`:
    - `[.dup 0, .drop 0]` succeeds with `.ok h0` (`0` remains live with `rc = 1`).
    - `[.drop 0, .dup 0]` frees `0` on `drop` and traps `.trapUaf` on `dup`! -/
theorem neg_drop_before_dup_rc1_uaf :
    let h0 : RcHeap := fun y => if y == 0 then some (1, 42) else none
    execRcProg [.dup 0, .drop 0] h0 = .ok h0 ∧
    execRcProg [.drop 0, .dup 0] h0 = .trapUaf := by
  refine ⟨?_, ?_⟩
  · exact adjacent_dup_drop_cancel_sound
      (fun y => if y == 0 then some (1, 42) else none) 0 ⟨1, 42, rfl, Nat.le_refl 1⟩
  · rfl

/-- **Negative Control 3b (`neg_borrow_window_inner_drop_uaf`)**:
    Eliding `dup(x) ... drop(x)` around a non-borrow window `W = [.drop 0, .read 0]`
    that drops `x` internally when `rc == 1` is UNSOUND:
    - `[.dup 0, .drop 0, .read 0, .drop 0]` succeeds (the outer `dup` keeps `rc = 1` during `read 0`),
      ending with `0` freed.
    - Elided `[.drop 0, .read 0]` frees `0` early and traps `.trapUaf` on `.read 0`! -/
theorem neg_borrow_window_inner_drop_uaf :
    let h0 : RcHeap := fun y => if y == 0 then some (1, 42) else none
    let hFreed : RcHeap := setHeap (setHeap (setHeap h0 0 (some (2, 42))) 0 (some (1, 42))) 0 none
    execRcProg ([.dup 0] ++ [.drop 0, .read 0] ++ [.drop 0]) h0 = .ok hFreed ∧
    execRcProg [.drop 0, .read 0] h0 = .trapUaf := by
  refine ⟨rfl, rfl⟩

/-! ============================================================================
    Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.SccpGvnSound.meet_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.meet_comm

/--
info: 'ZedVerify.SccpGvnSound.meet_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.meet_assoc

/--
info: 'ZedVerify.SccpGvnSound.meet_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.meet_idem

/--
info: 'ZedVerify.SccpGvnSound.lat_le_antisymm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.lat_le_antisymm

/--
info: 'ZedVerify.SccpGvnSound.lat_le_trans' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.lat_le_trans

/--
info: 'ZedVerify.SccpGvnSound.meet_is_glb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.meet_is_glb

/--
info: 'ZedVerify.SccpGvnSound.lat_finite_height_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.lat_finite_height_two

/--
info: 'ZedVerify.SccpGvnSound.absBinOp_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.absBinOp_monotone

/--
info: 'ZedVerify.SccpGvnSound.absBinOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.absBinOp_sound

/--
info: 'ZedVerify.SccpGvnSound.absPhi_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.absPhi_monotone

/--
info: 'ZedVerify.SccpGvnSound.absPhi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.absPhi_sound

/--
info: 'ZedVerify.SccpGvnSound.sccp_const_and_branch_fold_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.sccp_const_and_branch_fold_sound

/--
info: 'ZedVerify.SccpGvnSound.neg_sccp_ignore_reachable_edge_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.neg_sccp_ignore_reachable_edge_unsound

/--
info: 'ZedVerify.SccpGvnSound.neg_sccp_fold_bottom_branch_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.neg_sccp_fold_bottom_branch_unsound

/--
info: 'ZedVerify.SccpGvnSound.dominates_refl' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.dominates_refl

/--
info: 'ZedVerify.SccpGvnSound.dominates_trans' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.dominates_trans

/--
info: 'ZedVerify.SccpGvnSound.gvn_dom_pure_dedup_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.gvn_dom_pure_dedup_sound

/--
info: 'ZedVerify.SccpGvnSound.gvn_hash_cons_table_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.gvn_hash_cons_table_sound

/--
info: 'ZedVerify.SccpGvnSound.neg_gvn_aliased_load_across_store_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.neg_gvn_aliased_load_across_store_unsound

/--
info: 'ZedVerify.SccpGvnSound.adjacent_dup_drop_cancel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.adjacent_dup_drop_cancel_sound

/--
info: 'ZedVerify.SccpGvnSound.borrow_window_elision_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.borrow_window_elision_sound

/--
info: 'ZedVerify.SccpGvnSound.borrow_window_preserves_rc_ge_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.borrow_window_preserves_rc_ge_1

/--
info: 'ZedVerify.SccpGvnSound.neg_drop_before_dup_rc1_uaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.neg_drop_before_dup_rc1_uaf

/--
info: 'ZedVerify.SccpGvnSound.neg_borrow_window_inner_drop_uaf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SccpGvnSound.neg_borrow_window_inner_drop_uaf

end ZedVerify.SccpGvnSound
