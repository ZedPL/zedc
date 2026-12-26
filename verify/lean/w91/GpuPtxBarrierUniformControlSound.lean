/-
  Wave 91 (`w91_lean_05_gpu_ptx_barrier`) — Zero-Trust Lean 4 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/w91/GpuPtxBarrierUniformControlSound.lean

  Soundness of GPU PTX Barrier Uniformity Analysis:
    1. **32-Lane Warp & Active-Mask Bitmask Algebra**:
       - `WARP_SIZE := 32`, `Lane := Fin 32`, `WarpMask := BitVec 32`, `fullMask`, `emptyMask`.
       - Constructive `maskOfPred`, exact bit-extraction lemma `laneActive_maskOfPred`,
         submask partial order `maskSubset`, disjointness, and predicate partition
         `splitMask` (`splitMask_disjoint`, `splitMask_partition`,
         `splitMask_uniform_dichotomy`).
    2. **Two-Point Uniformity Lattice & Expression Analysis**:
       - `Uniformity` (`uniform`, `divergent`) with `join` and `le` forming a bounded
         join-semilattice (`join_comm`, `join_assoc`, `join_idem`, `le_refl`, `le_trans`,
         `le_antisymm`, `join_le_iff`).
       - PTX scalar expression language (`Expr`) including constants, registers, lane ID
         `%tid.x` (`tid`), arithmetic, comparisons, and boolean operations.
       - `analyzeExpr` soundness (`analyzeExpr_sound`, `analyzeExpr_cond_uniform`):
         every statically `.uniform` expression evaluates to an identical value across all
         active warp lanes.
    3. **Structured PTX SIMT IR & `bar.sync` Deadlock Operational Semantics**:
       - `PtxStmt`: `nop`, `assign`, `seq`, `ite` (divergent/uniform branch with IPDOM
         reconvergence), `whileFuel` (bounded loop with IPDOM reconvergence), and
         `barSync` (PTX `bar.sync barId`).
       - Purely structural SIMT execution (`execStmt`, `execWhile`) that splits the active
         mask on branch/loop conditions, skips empty branch masks, preserves inactive lanes,
         reconverges active masks at IPDOM, records every barrier arrival
         `(barId, arrivingMask)`, and transitions to `.deadlock barId arriving required`
         whenever a `bar.sync` is reached with `arriving ≠ required`.
       - Core operational invariants: `execStmt_preserves_active`,
         `execStmt_inactive_unchanged`, `execStmt_barLog_prefix`.
    4. **Static Barrier Uniformity Analysis & Main Soundness Theorems**:
       - Purely structural `checkStmt` / `checkWhile` tracking control-flow uniformity
         (`ctrl`) and per-register uniformity environment (`UEnv`), rejecting any
         `bar.sync` reachable under `ctrl = .divergent` and degrading any register
         written under `ctrl = .divergent`.
       - `checkStmt_divergent_invariant`: under `ctrl = .divergent`, accepted statements
         never execute `bar.sync` (hence never deadlock) and never modify any register
         that remains `.uniform` in the post-environment.
       - `checkStmt_sound`: full inductive soundness & preservation theorem proving
         deadlock-freedom, active-mask preservation, post-environment uniformity
         preservation, and full-warp arrival (`e.2 = required`) for every reached barrier.
       - `ptx_uniform_barrier_deadlock_free` & `ptx_uniform_barrier_all_lanes_arrive`:
         top-level kernel soundness guaranteeing all 32 active warp lanes reach every
         executed `bar.sync` without deadlock.
       - `post_divergent_branch_barrier_safe`: reconvergence recovery theorem proving
         a `bar.sync` after a barrier-free divergent branch is sound and deadlock-free.
    5. **Concrete Executable Witnesses & Negative Counterexamples (CE1–CE4)**:
       - Positive executable witnesses (`rfl`/`decide`) for uniform branching with
         barriers, divergent-branch reconvergence followed by `bar.sync`, and uniform
         counted loops with barriers.
       - CE1: direct divergent `%tid.x < 16` branch containing `bar.sync 0` -> rejected
         by `checkStmt` AND deadlocks at runtime with half-warp mask `0x0000FFFF`.
       - CE2: indirect data-taint divergence (`r1 := r0 + %tid.x`) -> rejected AND
         deadlocks with single-lane mask `0x00000020`.
       - CE3: control-flow-induced data divergence (constant write inside divergent
         branch, then branching on that register) -> rejected AND deadlocks at runtime.
       - CE4: divergent loop with `bar.sync` inside body -> rejected AND deadlocks at
         runtime when lanes exit on different iterations (`0xFFFFFFFE`).

  Pure core Lean 4 (zero external imports, zero `sorry`, zero `axiom`, zero `admit`,
  zero `unsafe`, zero `partial`, zero `native_decide`).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/GpuPtxBarrierUniformControlSound.lean
-/

namespace ZedVerify.W91.GpuPtxBarrierUniformControlSound

/-! ## Section 1: 32-Lane Warp & Active-Mask Bitmask Algebra -/

/-- Number of lanes in a CUDA PTX warp. -/
abbrev WARP_SIZE : Nat := 32

/-- A warp lane index in `0..31`. -/
abbrev Lane := Fin WARP_SIZE

/-- A 32-bit CUDA PTX warp active/arrival bitmask. -/
abbrev WarpMask := BitVec WARP_SIZE

/-- Full 32-lane active mask `0xFFFFFFFF`. -/
def fullMask : WarpMask := BitVec.allOnes WARP_SIZE

/-- Empty 0-lane active mask `0x00000000`. -/
def emptyMask : WarpMask := 0#WARP_SIZE

/-- Whether lane `l` is active (bit `l` set) in mask `m`. -/
def laneActive (m : WarpMask) (l : Lane) : Bool :=
  m.getLsbD l.val

/-- Pack a per-lane boolean predicate into a `Nat` bitmask over bits `[0, n)`. -/
def predToNatAux (p : Lane → Bool) : (n : Nat) → n ≤ WARP_SIZE → Nat
  | 0, _ => 0
  | k + 1, hk =>
    let rest := predToNatAux p k (Nat.le_of_succ_le hk)
    let bit := if p ⟨k, hk⟩ then 1 <<< k else 0
    rest + bit

/-- Construct a `WarpMask` from a per-lane predicate. -/
def maskOfPred (p : Lane → Bool) : WarpMask :=
  BitVec.ofNat WARP_SIZE (predToNatAux p WARP_SIZE (Nat.le_refl WARP_SIZE))

private theorem predToNatAux_lt (p : Lane → Bool) :
    ∀ (n : Nat) (hn : n ≤ WARP_SIZE), predToNatAux p n hn < 2 ^ n
  | 0, _ => by simp [predToNatAux]
  | k + 1, hk => by
    have ih := predToNatAux_lt p k (Nat.le_of_succ_le hk)
    simp only [predToNatAux]
    cases h : p ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
      omega

private theorem testBit_add_two_pow_of_lt {a k i : Nat} (hlt : a < 2 ^ k) :
    (a + 2 ^ k).testBit i = if i = k then true else a.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : i = k
  · subst hi
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
    simp [hdiv]
  · by_cases hlt_ik : i < k
    · have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt_ik)]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hdiv : (a + 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) := by
        rw [hpow, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ hpos]
      have heven : 2 ^ (k - i) % 2 = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
        rw [hm, Nat.pow_succ]
        omega
      have hmod : (a / 2 ^ i + 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
        omega
      simp only [hi, ↓reduceIte, hdiv]
      rw [Nat.and_comm 1, Nat.and_comm 1 (a / 2 ^ i), Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
    · have hgt : k < i := by omega
      have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
      have hsum_lt : a + 2 ^ k < 2 ^ i := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      have ha_lt : a < 2 ^ i := Nat.lt_of_le_of_lt (Nat.le_add_right a (2 ^ k)) hsum_lt
      simp only [hi, ↓reduceIte, Nat.div_eq_of_lt hsum_lt, Nat.div_eq_of_lt ha_lt]

private theorem predToNatAux_testBit (p : Lane → Bool) :
    ∀ (n : Nat) (hn : n ≤ WARP_SIZE) (i : Nat),
      (predToNatAux p n hn).testBit i =
        if h : i < n then p ⟨i, Nat.lt_of_lt_of_le h hn⟩ else false
  | 0, _, i => by
    simp [predToNatAux]
  | k + 1, hk, i => by
    have ih := predToNatAux_testBit p k (Nat.le_of_succ_le hk) i
    have hlt := predToNatAux_lt p k (Nat.le_of_succ_le hk)
    simp only [predToNatAux]
    cases hp : p ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih]
      by_cases hi : i < k
      · have hi' : i < k + 1 := Nat.lt_succ_of_lt hi
        simp [hi, hi']
      · by_cases heq : i = k
        · subst heq
          have hi' : i < i + 1 := Nat.lt_succ_self i
          simp [hi, hi', hp]
        · have hi' : ¬ i < k + 1 := by omega
          simp [hi, hi']
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      rw [testBit_add_two_pow_of_lt hlt, ih]
      by_cases heq : i = k
      · subst heq
        have hi' : i < i + 1 := Nat.lt_succ_self i
        simp [hi', hp]
      · by_cases hi : i < k
        · have hi' : i < k + 1 := Nat.lt_succ_of_lt hi
          simp [heq, hi, hi']
        · have hi' : ¬ i < k + 1 := by omega
          simp [heq, hi, hi']

/-- Exact bit semantics of `maskOfPred`. -/
theorem laneActive_maskOfPred (p : Lane → Bool) (l : Lane) :
    laneActive (maskOfPred p) l = p l := by
  simp only [laneActive, maskOfPred, BitVec.getLsbD_ofNat]
  rw [predToNatAux_testBit]
  simp [l.isLt]

/-- Extensionality for `WarpMask` via `laneActive`. -/
theorem warpMask_ext {m1 m2 : WarpMask}
    (h : ∀ l : Lane, laneActive m1 l = laneActive m2 l) : m1 = m2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

/-- Every lane is active in `fullMask`. -/
theorem laneActive_fullMask (l : Lane) : laneActive fullMask l = true := by
  simp [laneActive, fullMask, l.isLt]

/-- No lane is active in `emptyMask`. -/
theorem laneActive_emptyMask (l : Lane) : laneActive emptyMask l = false := by
  simp [laneActive, emptyMask]

/-- `fullMask` is not equal to `emptyMask`. -/
theorem fullMask_ne_emptyMask : fullMask ≠ emptyMask := by
  intro h
  have h0 := congrArg (fun m => laneActive m ⟨0, by decide⟩) h
  rw [laneActive_fullMask, laneActive_emptyMask] at h0
  cases h0

/-- Submask relation: every lane active in `m1` is active in `m2`. -/
def maskSubset (m1 m2 : WarpMask) : Prop :=
  ∀ l : Lane, laneActive m1 l = true → laneActive m2 l = true

theorem maskSubset_refl (m : WarpMask) : maskSubset m m :=
  fun _ h => h

theorem maskSubset_trans {m1 m2 m3 : WarpMask}
    (h12 : maskSubset m1 m2) (h23 : maskSubset m2 m3) : maskSubset m1 m3 :=
  fun l h => h23 l (h12 l h)

theorem maskSubset_fullMask (m : WarpMask) : maskSubset m fullMask :=
  fun l _ => laneActive_fullMask l

/-! ## Section 2: Uniformity Lattice & PTX Expression Uniformity Analysis -/

/-- Two-point uniformity abstract domain for GPU warp values and control flow. -/
inductive Uniformity where
  | uniform
  | divergent
  deriving DecidableEq, Repr

namespace Uniformity

/-- Lattice join: uniform iff both inputs are uniform. -/
def join : Uniformity → Uniformity → Uniformity
  | .uniform, .uniform => .uniform
  | _, _ => .divergent

/-- Lattice information order: `uniform ≤ divergent`. -/
def le : Uniformity → Uniformity → Prop
  | .uniform, _ => True
  | .divergent, .divergent => True
  | .divergent, .uniform => False

theorem join_comm (a b : Uniformity) : join a b = join b a := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : Uniformity) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_idem (a : Uniformity) : join a a = a := by
  cases a <;> rfl

theorem join_uniform_left (a : Uniformity) : join .uniform a = a := by
  cases a <;> rfl

theorem join_uniform_right (a : Uniformity) : join a .uniform = a := by
  cases a <;> rfl

theorem join_divergent_left (a : Uniformity) : join .divergent a = .divergent := by
  cases a <;> rfl

theorem join_divergent_right (a : Uniformity) : join a .divergent = .divergent := by
  cases a <;> rfl

theorem join_eq_uniform_iff {a b : Uniformity} :
    join a b = .uniform ↔ a = .uniform ∧ b = .uniform := by
  cases a <;> cases b <;> simp [join]

theorem le_refl (a : Uniformity) : le a a := by
  cases a <;> trivial

theorem le_trans {a b c : Uniformity} (h1 : le a b) (h2 : le b c) : le a c := by
  cases a <;> cases b <;> cases c <;> simp [le] at h1 h2 ⊢

theorem le_antisymm {a b : Uniformity} (h1 : le a b) (h2 : le b a) : a = b := by
  cases a <;> cases b <;> simp [le] at h1 h2 ⊢

theorem le_join_left (a b : Uniformity) : le a (join a b) := by
  cases a <;> cases b <;> trivial

theorem le_join_right (a b : Uniformity) : le b (join a b) := by
  cases a <;> cases b <;> trivial

theorem join_le_iff {a b c : Uniformity} :
    le (join a b) c ↔ le a c ∧ le b c := by
  cases a <;> cases b <;> cases c <;> simp [join, le]

theorem eq_uniform_of_le_uniform {a b : Uniformity} (hle : le a b) (hb : b = .uniform) :
    a = .uniform := by
  subst hb
  cases a <;> simp [le] at hle ⊢

end Uniformity

/-- PTX virtual register identifier. -/
abbrev Reg := Nat

/-- Per-lane scalar register file. -/
abbrev LaneRegs := Reg → Int

/-- Warp-wide register file across all 32 lanes. -/
abbrev WarpRegs := Lane → LaneRegs

/-- Static uniformity environment mapping each register to its uniformity class. -/
abbrev UEnv := Reg → Uniformity

/-- Pointwise join of uniformity environments. -/
def uenvJoin (e1 e2 : UEnv) : UEnv :=
  fun r => Uniformity.join (e1 r) (e2 r)

/-- Pointwise order on uniformity environments. -/
def uenvLe (e1 e2 : UEnv) : Prop :=
  ∀ r : Reg, Uniformity.le (e1 r) (e2 r)

/-- Functional update of a uniformity environment at register `dst`. -/
def uenvUpdate (env : UEnv) (dst : Reg) (u : Uniformity) : UEnv :=
  fun r => if r == dst then u else env r

theorem uenvLe_refl (e : UEnv) : uenvLe e e :=
  fun r => Uniformity.le_refl (e r)

theorem uenvLe_trans {e1 e2 e3 : UEnv} (h12 : uenvLe e1 e2) (h23 : uenvLe e2 e3) :
    uenvLe e1 e3 :=
  fun r => Uniformity.le_trans (h12 r) (h23 r)

theorem uenvLe_join_left (e1 e2 : UEnv) : uenvLe e1 (uenvJoin e1 e2) :=
  fun r => Uniformity.le_join_left (e1 r) (e2 r)

theorem uenvLe_join_right (e1 e2 : UEnv) : uenvLe e2 (uenvJoin e1 e2) :=
  fun r => Uniformity.le_join_right (e1 r) (e2 r)

/-- PTX scalar expression syntax, including lane ID `%tid.x` (`tid`). -/
inductive Expr where
  | const (v : Int)
  | reg (r : Reg)
  | tid
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | mul (e1 e2 : Expr)
  | eq (e1 e2 : Expr)
  | lt (e1 e2 : Expr)
  | band (e1 e2 : Expr)
  | bnot (e : Expr)
  deriving DecidableEq, Repr

/-- Per-lane evaluation of a PTX expression. -/
def evalExpr (l : Lane) (rf : LaneRegs) : Expr → Int
  | .const v => v
  | .reg r => rf r
  | .tid => Int.ofNat l.val
  | .add e1 e2 => evalExpr l rf e1 + evalExpr l rf e2
  | .sub e1 e2 => evalExpr l rf e1 - evalExpr l rf e2
  | .mul e1 e2 => evalExpr l rf e1 * evalExpr l rf e2
  | .eq e1 e2 => if evalExpr l rf e1 == evalExpr l rf e2 then 1 else 0
  | .lt e1 e2 => if evalExpr l rf e1 < evalExpr l rf e2 then 1 else 0
  | .band e1 e2 =>
    if (evalExpr l rf e1 != 0) && (evalExpr l rf e2 != 0) then 1 else 0
  | .bnot e => if evalExpr l rf e == 0 then 1 else 0

/-- Static uniformity analysis for PTX expressions. -/
def analyzeExpr (env : UEnv) : Expr → Uniformity
  | .const _ => .uniform
  | .reg r => env r
  | .tid => .divergent
  | .add e1 e2 => Uniformity.join (analyzeExpr env e1) (analyzeExpr env e2)
  | .sub e1 e2 => Uniformity.join (analyzeExpr env e1) (analyzeExpr env e2)
  | .mul e1 e2 => Uniformity.join (analyzeExpr env e1) (analyzeExpr env e2)
  | .eq e1 e2 => Uniformity.join (analyzeExpr env e1) (analyzeExpr env e2)
  | .lt e1 e2 => Uniformity.join (analyzeExpr env e1) (analyzeExpr env e2)
  | .band e1 e2 => Uniformity.join (analyzeExpr env e1) (analyzeExpr env e2)
  | .bnot e => analyzeExpr env e

/-- Semantic uniformity of register `r` across all active lanes in mask `m`. -/
def isUniformReg (m : WarpMask) (regs : WarpRegs) (r : Reg) : Prop :=
  ∀ l1 l2 : Lane, laneActive m l1 = true → laneActive m l2 = true →
    regs l1 r = regs l2 r

/-- Semantic uniformity of expression `e` across all active lanes in mask `m`. -/
def isUniformExpr (m : WarpMask) (regs : WarpRegs) (e : Expr) : Prop :=
  ∀ l1 l2 : Lane, laneActive m l1 = true → laneActive m l2 = true →
    evalExpr l1 (regs l1) e = evalExpr l2 (regs l2) e

/-- Semantic uniformity of a branch predicate across all active lanes in mask `m`. -/
def isUniformCond (m : WarpMask) (regs : WarpRegs) (e : Expr) : Prop :=
  ∀ l1 l2 : Lane, laneActive m l1 = true → laneActive m l2 = true →
    (evalExpr l1 (regs l1) e != 0) = (evalExpr l2 (regs l2) e != 0)

/-- Soundness of a static uniformity environment `env` w.r.t. `(m, regs)`. -/
def envSound (m : WarpMask) (regs : WarpRegs) (env : UEnv) : Prop :=
  ∀ r : Reg, env r = .uniform → isUniformReg m regs r

theorem isUniformReg_mono {m1 m2 : WarpMask} {regs : WarpRegs} {r : Reg}
    (hsub : maskSubset m1 m2) (hu : isUniformReg m2 regs r) :
    isUniformReg m1 regs r :=
  fun l1 l2 h1 h2 => hu l1 l2 (hsub l1 h1) (hsub l2 h2)

theorem envSound_mono_mask {m1 m2 : WarpMask} {regs : WarpRegs} {env : UEnv}
    (hsub : maskSubset m1 m2) (hs : envSound m2 regs env) :
    envSound m1 regs env :=
  fun r hr => isUniformReg_mono hsub (hs r hr)

theorem envSound_mono_env {m : WarpMask} {regs : WarpRegs} {e1 e2 : UEnv}
    (hle : uenvLe e1 e2) (hs : envSound m regs e1) :
    envSound m regs e2 := by
  intro r hr2
  exact hs r (Uniformity.eq_uniform_of_le_uniform (hle r) hr2)

theorem envSound_emptyMask (regs : WarpRegs) (env : UEnv) :
    envSound emptyMask regs env := by
  intro r _ l1 _ h1
  rw [laneActive_emptyMask] at h1
  cases h1

/-- Soundness of expression uniformity analysis: static `.uniform` implies all active
    lanes evaluate `e` to the exact same integer value. -/
theorem analyzeExpr_sound {m : WarpMask} {regs : WarpRegs} {env : UEnv}
    (hs : envSound m regs env) :
    ∀ e : Expr, analyzeExpr env e = .uniform → isUniformExpr m regs e
  | .const _, _, _, _, _, _ => rfl
  | .reg r, hu, l1, l2, h1, h2 => hs r hu l1 l2 h1 h2
  | .tid, hu, _, _, _, _ => by cases hu
  | .add e1 e2, hu, l1, l2, h1, h2 => by
    obtain ⟨hu1, hu2⟩ := Uniformity.join_eq_uniform_iff.mp hu
    have he1 := analyzeExpr_sound hs e1 hu1 l1 l2 h1 h2
    have he2 := analyzeExpr_sound hs e2 hu2 l1 l2 h1 h2
    simp only [evalExpr, he1, he2]
  | .sub e1 e2, hu, l1, l2, h1, h2 => by
    obtain ⟨hu1, hu2⟩ := Uniformity.join_eq_uniform_iff.mp hu
    have he1 := analyzeExpr_sound hs e1 hu1 l1 l2 h1 h2
    have he2 := analyzeExpr_sound hs e2 hu2 l1 l2 h1 h2
    simp only [evalExpr, he1, he2]
  | .mul e1 e2, hu, l1, l2, h1, h2 => by
    obtain ⟨hu1, hu2⟩ := Uniformity.join_eq_uniform_iff.mp hu
    have he1 := analyzeExpr_sound hs e1 hu1 l1 l2 h1 h2
    have he2 := analyzeExpr_sound hs e2 hu2 l1 l2 h1 h2
    simp only [evalExpr, he1, he2]
  | .eq e1 e2, hu, l1, l2, h1, h2 => by
    obtain ⟨hu1, hu2⟩ := Uniformity.join_eq_uniform_iff.mp hu
    have he1 := analyzeExpr_sound hs e1 hu1 l1 l2 h1 h2
    have he2 := analyzeExpr_sound hs e2 hu2 l1 l2 h1 h2
    simp only [evalExpr, he1, he2]
  | .lt e1 e2, hu, l1, l2, h1, h2 => by
    obtain ⟨hu1, hu2⟩ := Uniformity.join_eq_uniform_iff.mp hu
    have he1 := analyzeExpr_sound hs e1 hu1 l1 l2 h1 h2
    have he2 := analyzeExpr_sound hs e2 hu2 l1 l2 h1 h2
    simp only [evalExpr, he1, he2]
  | .band e1 e2, hu, l1, l2, h1, h2 => by
    obtain ⟨hu1, hu2⟩ := Uniformity.join_eq_uniform_iff.mp hu
    have he1 := analyzeExpr_sound hs e1 hu1 l1 l2 h1 h2
    have he2 := analyzeExpr_sound hs e2 hu2 l1 l2 h1 h2
    simp only [evalExpr, he1, he2]
  | .bnot e, hu, l1, l2, h1, h2 => by
    have he := analyzeExpr_sound hs e hu l1 l2 h1 h2
    simp only [evalExpr, he]

/-- A statically uniform expression produces a uniform branch predicate across all active lanes. -/
theorem analyzeExpr_cond_uniform {m : WarpMask} {regs : WarpRegs} {env : UEnv}
    (hs : envSound m regs env) {e : Expr} (hu : analyzeExpr env e = .uniform) :
    isUniformCond m regs e := by
  intro l1 l2 h1 h2
  rw [analyzeExpr_sound hs e hu l1 l2 h1 h2]

/-! ## Section 3: Active-Mask Branch Split & Uniform-Branch Dichotomy -/

/-- Partition an active mask `m` into `(mThen, mElse)` according to predicate `cond`. -/
def splitMask (m : WarpMask) (regs : WarpRegs) (cond : Expr) : WarpMask × WarpMask :=
  ( maskOfPred (fun l => laneActive m l && (evalExpr l (regs l) cond != 0)),
    maskOfPred (fun l => laneActive m l && !(evalExpr l (regs l) cond != 0)) )

theorem splitMask_fst_active (m : WarpMask) (regs : WarpRegs) (cond : Expr) (l : Lane) :
    laneActive (splitMask m regs cond).1 l =
      (laneActive m l && (evalExpr l (regs l) cond != 0)) :=
  laneActive_maskOfPred _ l

theorem splitMask_snd_active (m : WarpMask) (regs : WarpRegs) (cond : Expr) (l : Lane) :
    laneActive (splitMask m regs cond).2 l =
      (laneActive m l && !(evalExpr l (regs l) cond != 0)) :=
  laneActive_maskOfPred _ l

theorem splitMask_fst_subset (m : WarpMask) (regs : WarpRegs) (cond : Expr) :
    maskSubset (splitMask m regs cond).1 m := by
  intro l h
  rw [splitMask_fst_active] at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

theorem splitMask_snd_subset (m : WarpMask) (regs : WarpRegs) (cond : Expr) :
    maskSubset (splitMask m regs cond).2 m := by
  intro l h
  rw [splitMask_snd_active] at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

/-- The taken and not-taken branch masks are bitwise disjoint. -/
theorem splitMask_disjoint (m : WarpMask) (regs : WarpRegs) (cond : Expr) :
    (splitMask m regs cond).1 &&& (splitMask m regs cond).2 = emptyMask := by
  apply warpMask_ext
  intro l
  simp only [laneActive, BitVec.getLsbD_and, emptyMask, BitVec.getLsbD_zero]
  change (laneActive (splitMask m regs cond).1 l && laneActive (splitMask m regs cond).2 l) = false
  rw [splitMask_fst_active, splitMask_snd_active]
  cases laneActive m l <;> cases (evalExpr l (regs l) cond != 0) <;> rfl

/-- The taken and not-taken branch masks partition `m` exactly. -/
theorem splitMask_partition (m : WarpMask) (regs : WarpRegs) (cond : Expr) :
    (splitMask m regs cond).1 ||| (splitMask m regs cond).2 = m := by
  apply warpMask_ext
  intro l
  simp only [laneActive, BitVec.getLsbD_or]
  change (laneActive (splitMask m regs cond).1 l || laneActive (splitMask m regs cond).2 l) =
    laneActive m l
  rw [splitMask_fst_active, splitMask_snd_active]
  cases laneActive m l <;> cases (evalExpr l (regs l) cond != 0) <;> rfl

/-- Helper: if a mask is not `emptyMask`, there exists at least one active lane in it. -/
theorem exists_active_of_ne_empty {m : WarpMask} (hne : m ≠ emptyMask) :
    ∃ l : Lane, laneActive m l = true := by
  suffices h : ∃ n : Nat, n < WARP_SIZE ∧ m.getLsbD n = true by
    obtain ⟨n, hn, hb⟩ := h
    exact ⟨⟨n, hn⟩, hb⟩
  exact findBit 0 (Nat.zero_le _) (fun j hj => by omega)
where
  findBit : (k : Nat) → k ≤ WARP_SIZE → (∀ j : Nat, j < k → m.getLsbD j = false) →
      ∃ n : Nat, n < WARP_SIZE ∧ m.getLsbD n = true
    | k, hk, hzero =>
      if hlt : k < WARP_SIZE then
        match hb : m.getLsbD k with
        | true => ⟨k, hlt, hb⟩
        | false =>
          findBit (k + 1) hlt (fun j hj =>
            if heq : j = k then heq ▸ hb else hzero j (by omega))
      else
        False.elim (hne (warpMask_ext (fun l => by
          rw [laneActive_emptyMask]
          exact hzero l.val (by omega))))
  termination_by k => WARP_SIZE - k

/-- Fundamental Uniform-Branch Dichotomy: when `cond` is uniform over active lanes in `m`,
    branching NEVER splits `m` — either all active lanes take `then` (`mT = m, mF = 0`)
    or all active lanes take `else` (`mT = 0, mF = m`). -/
theorem splitMask_uniform_dichotomy {m : WarpMask} {regs : WarpRegs} {cond : Expr}
    (hu : isUniformCond m regs cond) :
    ((splitMask m regs cond).1 = m ∧ (splitMask m regs cond).2 = emptyMask) ∨
    ((splitMask m regs cond).1 = emptyMask ∧ (splitMask m regs cond).2 = m) := by
  by_cases hempty : m = emptyMask
  · subst hempty
    left
    constructor <;> apply warpMask_ext <;> intro l
    · rw [splitMask_fst_active, laneActive_emptyMask]; rfl
    · rw [splitMask_snd_active, laneActive_emptyMask]; rfl
  · obtain ⟨l0, hl0⟩ := exists_active_of_ne_empty hempty
    cases hc0 : (evalExpr l0 (regs l0) cond != 0)
    · right
      constructor <;> apply warpMask_ext <;> intro l
      · rw [splitMask_fst_active, laneActive_emptyMask]
        cases hl : laneActive m l
        · rfl
        · have heq := hu l l0 hl hl0
          rw [hc0] at heq
          simp [heq]
      · rw [splitMask_snd_active]
        cases hl : laneActive m l
        · rfl
        · have heq := hu l l0 hl hl0
          rw [hc0] at heq
          simp [heq]
    · left
      constructor <;> apply warpMask_ext <;> intro l
      · rw [splitMask_fst_active]
        cases hl : laneActive m l
        · rfl
        · have heq := hu l l0 hl hl0
          rw [hc0] at heq
          simp [heq]
      · rw [splitMask_snd_active, laneActive_emptyMask]
        cases hl : laneActive m l
        · rfl
        · have heq := hu l l0 hl hl0
          rw [hc0] at heq
          simp [heq]

/-! ## Section 4: Structured PTX SIMT IR & `bar.sync` Operational Semantics -/

/-- Structured PTX SIMT statement language with `bar.sync` barriers. -/
inductive PtxStmt where
  | nop
  | assign (dst : Reg) (rhs : Expr)
  | seq (s1 s2 : PtxStmt)
  | ite (cond : Expr) (sThen sElse : PtxStmt)
  | whileFuel (fuel : Nat) (cond : Expr) (body : PtxStmt)
  | barSync (barId : Nat)
  deriving DecidableEq, Repr

/-- Runtime warp state: current active lane mask, per-lane registers, and log of
    reached `(barId, arrivingMask)` barrier events. -/
structure WarpState where
  active : WarpMask
  regs   : WarpRegs
  barLog : List (Nat × WarpMask)

/-- Execution outcome of a PTX SIMT statement: either normal completion or a
    `bar.sync` deadlock where `arriving ≠ required`. -/
inductive ExecResult where
  | ok (st : WarpState)
  | deadlock (barId : Nat) (arriving : WarpMask) (required : WarpMask)

/-- Update register `dst` with `evalExpr l (regs l) rhs` ONLY on active lanes. -/
def applyAssign (active : WarpMask) (regs : WarpRegs) (dst : Reg) (rhs : Expr) : WarpRegs :=
  fun l r =>
    if laneActive active l && (r == dst) then
      evalExpr l (regs l) rhs
    else
      regs l r

/-- Structural fuel-bounded loop execution with IPDOM reconvergence. -/
def execWhile (execBody : WarpState → ExecResult) (cond : Expr) :
    Nat → WarpState → ExecResult
  | 0, st => .ok st
  | k + 1, st =>
    let (mT, _mF) := splitMask st.active st.regs cond
    if mT == emptyMask then
      .ok st
    else
      match execBody { st with active := mT } with
      | .deadlock b a r => .deadlock b a r
      | .ok st1 =>
        match execWhile execBody cond k st1 with
        | .deadlock b a r => .deadlock b a r
        | .ok st2 => .ok { st2 with active := st.active }

/-- Purely structural SIMT operational semantics for PTX statements with IPDOM
    reconvergence and strict barrier arrival checking (`st.active == required`). -/
def execStmt (required : WarpMask) : PtxStmt → WarpState → ExecResult
  | .nop, st => .ok st
  | .assign dst rhs, st =>
    .ok { st with regs := applyAssign st.active st.regs dst rhs }
  | .seq s1 s2, st =>
    match execStmt required s1 st with
    | .deadlock b a r => .deadlock b a r
    | .ok st1 => execStmt required s2 st1
  | .ite cond sThen sElse, st =>
    let (mT, mF) := splitMask st.active st.regs cond
    let res1 : ExecResult :=
      if mT == emptyMask then
        .ok st
      else
        execStmt required sThen { st with active := mT }
    match res1 with
    | .deadlock b a r => .deadlock b a r
    | .ok st1 =>
      let res2 : ExecResult :=
        if mF == emptyMask then
          .ok st1
        else
          execStmt required sElse { st1 with active := mF }
      match res2 with
      | .deadlock b a r => .deadlock b a r
      | .ok st2 => .ok { st2 with active := st.active }
  | .whileFuel fuel cond body, st =>
    execWhile (execStmt required body) cond fuel st
  | .barSync barId, st =>
    if st.active == required then
      .ok { st with barLog := st.barLog ++ [(barId, st.active)] }
    else
      .deadlock barId st.active required

theorem execWhile_preserves_active (execBody : WarpState → ExecResult) (cond : Expr) :
    ∀ (fuel : Nat) (st st' : WarpState),
      execWhile execBody cond fuel st = .ok st' → st'.active = st.active
  | 0, st, st', h => by
    simp only [execWhile, ExecResult.ok.injEq] at h
    rw [← h]
  | k + 1, st, st', h => by
    simp only [execWhile] at h
    split at h
    · simp only [ExecResult.ok.injEq] at h
      rw [← h]
    · cases h1 : execBody { st with active := (splitMask st.active st.regs cond).1 } with
      | deadlock b a r => rw [h1] at h; cases h
      | ok st1 =>
        simp only [h1] at h
        cases h2 : execWhile execBody cond k st1 with
        | deadlock b a r => simp only [h2] at h; cases h
        | ok st2 =>
          simp only [h2, ExecResult.ok.injEq] at h
          rw [← h]

/-- Structural IPDOM reconvergence preserves the pre-statement active mask. -/
theorem execStmt_preserves_active (required : WarpMask) :
    ∀ (s : PtxStmt) (st st' : WarpState),
      execStmt required s st = .ok st' → st'.active = st.active
  | .nop, st, st', h => by
    simp only [execStmt, ExecResult.ok.injEq] at h
    rw [← h]
  | .assign dst rhs, st, st', h => by
    simp only [execStmt, ExecResult.ok.injEq] at h
    rw [← h]
  | .seq s1 s2, st, st', h => by
    simp only [execStmt] at h
    cases h1 : execStmt required s1 st with
    | deadlock b a r => rw [h1] at h; cases h
    | ok st1 =>
      rw [h1] at h
      have ha1 := execStmt_preserves_active required s1 st st1 h1
      have ha2 := execStmt_preserves_active required s2 st1 st' h
      exact Eq.trans ha2 ha1
  | .ite cond sThen sElse, st, st', h => by
    simp only [execStmt] at h
    split at h
    · cases h
    · rename_i st1 _
      split at h
      · cases h
      · simp only [ExecResult.ok.injEq] at h
        rw [← h]
  | .whileFuel fuel cond body, st, st', h =>
    execWhile_preserves_active (execStmt required body) cond fuel st st' h
  | .barSync barId, st, st', h => by
    simp only [execStmt] at h
    split at h
    · simp only [ExecResult.ok.injEq] at h
      rw [← h]
    · cases h

theorem execWhile_inactive_unchanged (execBody : WarpState → ExecResult) (cond : Expr)
    (hBodyAct : ∀ st st', execBody st = .ok st' → st'.active = st.active)
    (hBodyInact : ∀ st st' l, execBody st = .ok st' → laneActive st.active l = false → st'.regs l = st.regs l) :
    ∀ (fuel : Nat) (st st' : WarpState) (l : Lane),
      execWhile execBody cond fuel st = .ok st' →
      laneActive st.active l = false →
      st'.regs l = st.regs l
  | 0, st, st', _, h, _ => by
    simp only [execWhile, ExecResult.ok.injEq] at h
    rw [← h]
  | k + 1, st, st', l, h, hl => by
    simp only [execWhile] at h
    have hlT : laneActive (splitMask st.active st.regs cond).1 l = false := by
      rw [splitMask_fst_active, hl]; rfl
    by_cases hmT : ((splitMask st.active st.regs cond).1 == emptyMask) = true
    · simp only [hmT, ↓reduceIte, ExecResult.ok.injEq] at h
      rw [← h]
    · simp only [hmT, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : execBody { st with active := (splitMask st.active st.regs cond).1 } with
      | deadlock b a r => rw [h1] at h; cases h
      | ok st1 =>
        simp only [h1] at h
        have ha1 := hBodyAct _ st1 h1
        have hr1 := hBodyInact _ st1 l h1 hlT
        cases h2 : execWhile execBody cond k st1 with
        | deadlock b a r => simp only [h2] at h; cases h
        | ok st2 =>
          simp only [h2, ExecResult.ok.injEq] at h
          have hr2 := execWhile_inactive_unchanged execBody cond hBodyAct hBodyInact k st1 st2 l h2 (ha1 ▸ hlT)
          rw [← h]
          exact Eq.trans hr2 hr1

/-- Inactive-lane framing: lanes inactive in `st.active` are never modified by `execStmt`. -/
theorem execStmt_inactive_unchanged (required : WarpMask) :
    ∀ (s : PtxStmt) (st st' : WarpState) (l : Lane),
      execStmt required s st = .ok st' →
      laneActive st.active l = false →
      st'.regs l = st.regs l
  | .nop, st, st', l, h, _ => by
    simp only [execStmt, ExecResult.ok.injEq] at h
    rw [← h]
  | .assign dst rhs, st, st', l, h, hl => by
    simp only [execStmt, ExecResult.ok.injEq] at h
    rw [← h]
    funext r
    simp [applyAssign, hl]
  | .seq s1 s2, st, st', l, h, hl => by
    simp only [execStmt] at h
    cases h1 : execStmt required s1 st with
    | deadlock b a r => rw [h1] at h; cases h
    | ok st1 =>
      rw [h1] at h
      have ha1 := execStmt_preserves_active required s1 st st1 h1
      have hr1 := execStmt_inactive_unchanged required s1 st st1 l h1 hl
      have hr2 := execStmt_inactive_unchanged required s2 st1 st' l h (ha1 ▸ hl)
      exact Eq.trans hr2 hr1
  | .ite cond sThen sElse, st, st', l, h, hl => by
    simp only [execStmt] at h
    have hlT : laneActive (splitMask st.active st.regs cond).1 l = false := by
      rw [splitMask_fst_active, hl]; rfl
    have hlF : laneActive (splitMask st.active st.regs cond).2 l = false := by
      rw [splitMask_snd_active, hl]; rfl
    cases hres1 : (if (splitMask st.active st.regs cond).1 == emptyMask then .ok st
        else execStmt required sThen { st with active := (splitMask st.active st.regs cond).1 }) with
    | deadlock b a r => rw [hres1] at h; cases h
    | ok st1 =>
      simp only [hres1] at h
      have hr1 : st1.regs l = st.regs l := by
        by_cases hmT : ((splitMask st.active st.regs cond).1 == emptyMask) = true
        · simp only [hmT, ↓reduceIte, ExecResult.ok.injEq] at hres1
          rw [← hres1]
        · simp only [hmT, Bool.false_eq_true, ↓reduceIte] at hres1
          exact execStmt_inactive_unchanged required sThen
            { st with active := (splitMask st.active st.regs cond).1 } st1 l hres1 hlT
      cases hres2 : (if (splitMask st.active st.regs cond).2 == emptyMask then .ok st1
          else execStmt required sElse { st1 with active := (splitMask st.active st.regs cond).2 }) with
      | deadlock b a r => simp only [hres2] at h; cases h
      | ok st2 =>
        simp only [hres2, ExecResult.ok.injEq] at h
        have hr2 : st2.regs l = st1.regs l := by
          by_cases hmF : ((splitMask st.active st.regs cond).2 == emptyMask) = true
          · simp only [hmF, ↓reduceIte, ExecResult.ok.injEq] at hres2
            rw [← hres2]
          · simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hres2
            exact execStmt_inactive_unchanged required sElse
              { st1 with active := (splitMask st.active st.regs cond).2 } st2 l hres2 hlF
        rw [← h]
        exact Eq.trans hr2 hr1
  | .whileFuel fuel cond body, st, st', l, h, hl =>
    execWhile_inactive_unchanged (execStmt required body) cond
      (execStmt_preserves_active required body)
      (execStmt_inactive_unchanged required body)
      fuel st st' l h hl
  | .barSync barId, st, st', l, h, _ => by
    simp only [execStmt] at h
    split at h
    · simp only [ExecResult.ok.injEq] at h
      rw [← h]
    · cases h

theorem execWhile_barLog_prefix (execBody : WarpState → ExecResult) (cond : Expr)
    (hBodyLog : ∀ st st', execBody st = .ok st' → ∃ suf, st'.barLog = st.barLog ++ suf) :
    ∀ (fuel : Nat) (st st' : WarpState),
      execWhile execBody cond fuel st = .ok st' →
      ∃ suffix : List (Nat × WarpMask), st'.barLog = st.barLog ++ suffix
  | 0, st, st', h => by
    simp only [execWhile, ExecResult.ok.injEq] at h
    exact ⟨[], by rw [← h, List.append_nil]⟩
  | k + 1, st, st', h => by
    simp only [execWhile] at h
    by_cases hmT : ((splitMask st.active st.regs cond).1 == emptyMask) = true
    · simp only [hmT, ↓reduceIte, ExecResult.ok.injEq] at h
      exact ⟨[], by rw [← h, List.append_nil]⟩
    · simp only [hmT, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : execBody { st with active := (splitMask st.active st.regs cond).1 } with
      | deadlock b a r => rw [h1] at h; cases h
      | ok st1 =>
        simp only [h1] at h
        obtain ⟨suf1, hsuf1⟩ := hBodyLog _ st1 h1
        cases h2 : execWhile execBody cond k st1 with
        | deadlock b a r => simp only [h2] at h; cases h
        | ok st2 =>
          simp only [h2, ExecResult.ok.injEq] at h
          obtain ⟨suf2, hsuf2⟩ := execWhile_barLog_prefix execBody cond hBodyLog k st1 st2 h2
          exact ⟨suf1 ++ suf2, by rw [← h]; dsimp only; rw [hsuf2, hsuf1, List.append_assoc]⟩

/-- Barrier log monotonicity: `execStmt` only appends to `st.barLog`. -/
theorem execStmt_barLog_prefix (required : WarpMask) :
    ∀ (s : PtxStmt) (st st' : WarpState),
      execStmt required s st = .ok st' →
      ∃ suffix : List (Nat × WarpMask), st'.barLog = st.barLog ++ suffix
  | .nop, st, st', h => by
    simp only [execStmt, ExecResult.ok.injEq] at h
    exact ⟨[], by rw [← h, List.append_nil]⟩
  | .assign dst rhs, st, st', h => by
    simp only [execStmt, ExecResult.ok.injEq] at h
    exact ⟨[], by rw [← h, List.append_nil]⟩
  | .seq s1 s2, st, st', h => by
    simp only [execStmt] at h
    cases h1 : execStmt required s1 st with
    | deadlock b a r => rw [h1] at h; cases h
    | ok st1 =>
      rw [h1] at h
      obtain ⟨suf1, hsuf1⟩ := execStmt_barLog_prefix required s1 st st1 h1
      obtain ⟨suf2, hsuf2⟩ := execStmt_barLog_prefix required s2 st1 st' h
      exact ⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩
  | .ite cond sThen sElse, st, st', h => by
    simp only [execStmt] at h
    cases hres1 : (if (splitMask st.active st.regs cond).1 == emptyMask then .ok st
        else execStmt required sThen { st with active := (splitMask st.active st.regs cond).1 }) with
    | deadlock b a r => rw [hres1] at h; cases h
    | ok st1 =>
      simp only [hres1] at h
      have ⟨suf1, hsuf1⟩ : ∃ suf1, st1.barLog = st.barLog ++ suf1 := by
        by_cases hmT : ((splitMask st.active st.regs cond).1 == emptyMask) = true
        · simp only [hmT, ↓reduceIte, ExecResult.ok.injEq] at hres1
          exact ⟨[], by rw [← hres1, List.append_nil]⟩
        · simp only [hmT, Bool.false_eq_true, ↓reduceIte] at hres1
          exact execStmt_barLog_prefix required sThen
            { st with active := (splitMask st.active st.regs cond).1 } st1 hres1
      cases hres2 : (if (splitMask st.active st.regs cond).2 == emptyMask then .ok st1
          else execStmt required sElse { st1 with active := (splitMask st.active st.regs cond).2 }) with
      | deadlock b a r => simp only [hres2] at h; cases h
      | ok st2 =>
        simp only [hres2, ExecResult.ok.injEq] at h
        have ⟨suf2, hsuf2⟩ : ∃ suf2, st2.barLog = st1.barLog ++ suf2 := by
          by_cases hmF : ((splitMask st.active st.regs cond).2 == emptyMask) = true
          · simp only [hmF, ↓reduceIte, ExecResult.ok.injEq] at hres2
            exact ⟨[], by rw [← hres2, List.append_nil]⟩
          · simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hres2
            exact execStmt_barLog_prefix required sElse
              { st1 with active := (splitMask st.active st.regs cond).2 } st2 hres2
        exact ⟨suf1 ++ suf2, by rw [← h]; dsimp only; rw [hsuf2, hsuf1, List.append_assoc]⟩
  | .whileFuel fuel cond body, st, st', h =>
    execWhile_barLog_prefix (execStmt required body) cond
      (execStmt_barLog_prefix required body) fuel st st' h
  | .barSync barId, st, st', h => by
    simp only [execStmt] at h
    split at h
    · simp only [ExecResult.ok.injEq] at h
      exact ⟨[(barId, st.active)], by rw [← h]⟩
    · cases h

/-! ## Section 5: Static Barrier Uniformity Analysis (`checkStmt`) -/

/-- Structural fuel-bounded loop uniformity checker. -/
def checkWhile (checkBody : Uniformity → UEnv → Option UEnv) (cond : Expr) :
    Nat → Uniformity → UEnv → Option UEnv
  | 0, _, env => some env
  | k + 1, ctrl, env =>
    let cU := Uniformity.join ctrl (analyzeExpr env cond)
    match checkBody cU env with
    | none => none
    | some env1 => checkWhile checkBody cond k cU (uenvJoin env env1)

/-- Purely structural static control-flow and register uniformity checker for PTX statements.
    Returns `some env'` iff every reachable `bar.sync` is guaranteed to execute under
    uniform control flow (`ctrl = .uniform`), and returns `none` if any `bar.sync`
    may execute under divergent control flow. -/
def checkStmt : Uniformity → UEnv → PtxStmt → Option UEnv
  | _, env, .nop => some env
  | ctrl, env, .assign dst rhs =>
    match ctrl with
    | .uniform => some (uenvUpdate env dst (analyzeExpr env rhs))
    | .divergent => some (uenvUpdate env dst .divergent)
  | ctrl, env, .seq s1 s2 =>
    match checkStmt ctrl env s1 with
    | none => none
    | some env1 => checkStmt ctrl env1 s2
  | ctrl, env, .ite cond sThen sElse =>
    let cU := Uniformity.join ctrl (analyzeExpr env cond)
    match checkStmt cU env sThen, checkStmt cU env sElse with
    | some envT, some envF => some (uenvJoin envT envF)
    | _, _ => none
  | ctrl, env, .whileFuel fuel cond body =>
    checkWhile (fun c e => checkStmt c e body) cond fuel ctrl env
  | ctrl, env, .barSync _ =>
    match ctrl with
    | .uniform => some env
    | .divergent => none

theorem checkWhile_le (checkBody : Uniformity → UEnv → Option UEnv) (cond : Expr) :
    ∀ (k : Nat) (ctrl : Uniformity) (e e' : UEnv),
      checkWhile checkBody cond k ctrl e = some e' → uenvLe e e'
  | 0, _, e, e', h => by
    simp only [checkWhile, Option.some.injEq] at h
    subst h
    exact uenvLe_refl e
  | k + 1, ctrl, e, e', h => by
    simp only [checkWhile] at h
    cases hb : checkBody (Uniformity.join ctrl (analyzeExpr e cond)) e with
    | none => rw [hb] at h; cases h
    | some e1 =>
      rw [hb] at h
      have ih := checkWhile_le checkBody cond k (Uniformity.join ctrl (analyzeExpr e cond))
        (uenvJoin e e1) e' h
      exact uenvLe_trans (uenvLe_join_left e e1) ih

theorem checkWhile_divergent_invariant
    (checkBody : Uniformity → UEnv → Option UEnv) (execBody : WarpState → ExecResult) (cond : Expr)
    (hBodyDiv : ∀ (env env' : UEnv) (st : WarpState),
      checkBody .divergent env = some env' →
      uenvLe env env' ∧
      ∃ st' : WarpState,
        execBody st = .ok st' ∧
        st'.active = st.active ∧
        st'.barLog = st.barLog ∧
        (∀ r : Reg, env' r = .uniform → ∀ l : Lane, st'.regs l r = st.regs l r)) :
    ∀ (k : Nat) (env env' : UEnv) (st : WarpState),
      checkWhile checkBody cond k .divergent env = some env' →
      uenvLe env env' ∧
      ∃ st' : WarpState,
        execWhile execBody cond k st = .ok st' ∧
        st'.active = st.active ∧
        st'.barLog = st.barLog ∧
        (∀ r : Reg, env' r = .uniform → ∀ l : Lane, st'.regs l r = st.regs l r)
  | 0, env, env', st, hchk => by
    simp only [checkWhile, Option.some.injEq] at hchk
    subst hchk
    exact ⟨uenvLe_refl env, st, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | k + 1, env, env', st, hchk => by
    simp only [checkWhile, Uniformity.join_divergent_left] at hchk
    cases hb : checkBody .divergent env with
    | none => rw [hb] at hchk; cases hchk
    | some env1 =>
      rw [hb] at hchk
      let mT := (splitMask st.active st.regs cond).1
      obtain ⟨_, st1, hex1, _, hlog1, hreg1⟩ := hBodyDiv env env1 { st with active := mT } hb
      obtain ⟨hle_rest, st2, hex2, _, hlog2, hreg2⟩ :=
        checkWhile_divergent_invariant checkBody execBody cond hBodyDiv k (uenvJoin env env1) env' st1 hchk
      have hle_total : uenvLe env env' :=
        uenvLe_trans (uenvLe_join_left env env1) hle_rest
      by_cases hmT : (mT == emptyMask) = true
      · refine ⟨hle_total, st, ?_, rfl, rfl, fun _ _ _ => rfl⟩
        simp only [execWhile]
        change (if mT == emptyMask then ExecResult.ok st else _) = ExecResult.ok st
        simp [hmT]
      · refine ⟨hle_total, { st2 with active := st.active }, ?_, rfl, Eq.trans hlog2 hlog1, ?_⟩
        · simp only [execWhile]
          change (if mT == emptyMask then ExecResult.ok st else
            match execBody { st with active := mT } with
            | ExecResult.deadlock b a r => ExecResult.deadlock b a r
            | ExecResult.ok s1 =>
              match execWhile execBody cond k s1 with
              | ExecResult.deadlock b a r => ExecResult.deadlock b a r
              | ExecResult.ok s2 => ExecResult.ok { s2 with active := st.active }) =
            ExecResult.ok { st2 with active := st.active }
          simp only [hmT, Bool.false_eq_true, ↓reduceIte, hex1, hex2]
        · intro r hr l
          have hr_join : uenvJoin env env1 r = .uniform :=
            Uniformity.eq_uniform_of_le_uniform (hle_rest r) hr
          obtain ⟨_, hr1⟩ := Uniformity.join_eq_uniform_iff.mp hr_join
          exact Eq.trans (hreg2 r hr l) (hreg1 r hr1 l)

/-- Under divergent control flow (`ctrl = .divergent`), any statement accepted by
    `checkStmt` is monotone in `UEnv` (`env ≤ env'`), never deadlocks (it contains no
    reachable `bar.sync`), preserves `st.barLog`, and leaves every register still marked
    `.uniform` in `env'` completely unmodified on ALL lanes. -/
theorem checkStmt_divergent_invariant (required : WarpMask) :
    ∀ (s : PtxStmt) (env env' : UEnv) (st : WarpState),
      checkStmt .divergent env s = some env' →
      uenvLe env env' ∧
      ∃ st' : WarpState,
        execStmt required s st = .ok st' ∧
        st'.active = st.active ∧
        st'.barLog = st.barLog ∧
        (∀ r : Reg, env' r = .uniform → ∀ l : Lane, st'.regs l r = st.regs l r)
  | .nop, env, env', st, hchk => by
    simp only [checkStmt, Option.some.injEq] at hchk
    subst hchk
    exact ⟨uenvLe_refl env, st, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | .assign dst rhs, env, env', st, hchk => by
    simp only [checkStmt, Option.some.injEq] at hchk
    subst hchk
    refine ⟨?_, { st with regs := applyAssign st.active st.regs dst rhs }, rfl, rfl, rfl, ?_⟩
    · intro r
      simp only [uenvUpdate]
      by_cases hr : (r == dst) = true
      · simp only [hr, ↓reduceIte]
        cases env r <;> trivial
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact Uniformity.le_refl (env r)
    · intro r hr l
      simp only [uenvUpdate] at hr
      by_cases heq : (r == dst) = true
      · simp only [heq, ↓reduceIte] at hr
        cases hr
      · simp [applyAssign, heq]
  | .seq s1 s2, env, env', st, hchk => by
    simp only [checkStmt] at hchk
    cases h1 : checkStmt .divergent env s1 with
    | none => rw [h1] at hchk; cases hchk
    | some env1 =>
      rw [h1] at hchk
      obtain ⟨hle1, st1, hex1, ha1, hlog1, hreg1⟩ :=
        checkStmt_divergent_invariant required s1 env env1 st h1
      obtain ⟨hle2, st2, hex2, ha2, hlog2, hreg2⟩ :=
        checkStmt_divergent_invariant required s2 env1 env' st1 hchk
      refine ⟨uenvLe_trans hle1 hle2, st2, ?_, Eq.trans ha2 ha1, Eq.trans hlog2 hlog1, ?_⟩
      · simp only [execStmt, hex1, hex2]
      · intro r hr2 l
        have hr1 : env1 r = .uniform := Uniformity.eq_uniform_of_le_uniform (hle2 r) hr2
        exact Eq.trans (hreg2 r hr2 l) (hreg1 r hr1 l)
  | .ite cond sThen sElse, env, env', st, hchk => by
    simp only [checkStmt, Uniformity.join_divergent_left] at hchk
    cases hT : checkStmt .divergent env sThen with
    | none => rw [hT] at hchk; cases hchk
    | some envT =>
      cases hF : checkStmt .divergent env sElse with
      | none => rw [hT, hF] at hchk; cases hchk
      | some envF =>
        rw [hT, hF] at hchk
        simp only [Option.some.injEq] at hchk
        subst hchk
        have hleT_join : uenvLe env (uenvJoin envT envF) := by
          obtain ⟨hleT, _⟩ := checkStmt_divergent_invariant required sThen env envT st hT
          exact uenvLe_trans hleT (uenvLe_join_left envT envF)
        let mT := (splitMask st.active st.regs cond).1
        let mF := (splitMask st.active st.regs cond).2
        have hstep1 : ∃ st1 : WarpState,
            (if mT == emptyMask then .ok st else execStmt required sThen { st with active := mT }) = .ok st1 ∧
            st1.barLog = st.barLog ∧
            (∀ r : Reg, envT r = .uniform → ∀ l : Lane, st1.regs l r = st.regs l r) := by
          by_cases hmT : (mT == emptyMask) = true
          · exact ⟨st, by simp [hmT], rfl, fun _ _ _ => rfl⟩
          · obtain ⟨_, st1, hex1, _, hlog1, hreg1⟩ :=
              checkStmt_divergent_invariant required sThen env envT { st with active := mT } hT
            exact ⟨st1, by simp [hmT, hex1], hlog1, hreg1⟩
        obtain ⟨st1, hres1, hlog1, hreg1⟩ := hstep1
        have hstep2 : ∃ st2 : WarpState,
            (if mF == emptyMask then .ok st1 else execStmt required sElse { st1 with active := mF }) = .ok st2 ∧
            st2.barLog = st1.barLog ∧
            (∀ r : Reg, envF r = .uniform → ∀ l : Lane, st2.regs l r = st1.regs l r) := by
          by_cases hmF : (mF == emptyMask) = true
          · exact ⟨st1, by simp [hmF], rfl, fun _ _ _ => rfl⟩
          · obtain ⟨_, st2, hex2, _, hlog2, hreg2⟩ :=
              checkStmt_divergent_invariant required sElse env envF { st1 with active := mF } hF
            exact ⟨st2, by simp [hmF, hex2], hlog2, hreg2⟩
        obtain ⟨st2, hres2, hlog2, hreg2⟩ := hstep2
        refine ⟨hleT_join, { st2 with active := st.active }, ?_, rfl, Eq.trans hlog2 hlog1, ?_⟩
        · simp only [execStmt]
          change (match (if mT == emptyMask then ExecResult.ok st else execStmt required sThen { st with active := mT }) with
            | ExecResult.deadlock b a r => ExecResult.deadlock b a r
            | ExecResult.ok s1 =>
              match (if mF == emptyMask then ExecResult.ok s1 else execStmt required sElse { s1 with active := mF }) with
              | ExecResult.deadlock b a r => ExecResult.deadlock b a r
              | ExecResult.ok s2 => ExecResult.ok { s2 with active := st.active }) =
            ExecResult.ok { st2 with active := st.active }
          simp only [hres1, hres2]
        · intro r hr l
          obtain ⟨hrT, hrF⟩ := Uniformity.join_eq_uniform_iff.mp hr
          exact Eq.trans (hreg2 r hrF l) (hreg1 r hrT l)
  | .whileFuel fuel cond body, env, env', st, hchk =>
    checkWhile_divergent_invariant (fun c e => checkStmt c e body) (execStmt required body) cond
      (checkStmt_divergent_invariant required body) fuel env env' st hchk
  | .barSync _, env, env', st, hchk => by
    simp only [checkStmt] at hchk
    cases hchk

theorem checkWhile_sound (required : WarpMask)
    (checkBody : Uniformity → UEnv → Option UEnv) (execBody : WarpState → ExecResult) (cond : Expr)
    (hBodyDiv : ∀ (env env' : UEnv) (st : WarpState),
      checkBody .divergent env = some env' →
      uenvLe env env' ∧
      ∃ st' : WarpState,
        execBody st = .ok st' ∧
        st'.active = st.active ∧
        st'.barLog = st.barLog ∧
        (∀ r : Reg, env' r = .uniform → ∀ l : Lane, st'.regs l r = st.regs l r))
    (hBodySound : ∀ (ctrl : Uniformity) (env env' : UEnv) (st : WarpState),
      checkBody ctrl env = some env' →
      envSound st.active st.regs env →
      (ctrl = .uniform → st.active = required) →
      (∀ e ∈ st.barLog, e.2 = required) →
      ∃ st' : WarpState,
        execBody st = .ok st' ∧
        st'.active = st.active ∧
        envSound st'.active st'.regs env' ∧
        (∀ e ∈ st'.barLog, e.2 = required)) :
    ∀ (k : Nat) (ctrl : Uniformity) (env env' : UEnv) (st : WarpState),
      checkWhile checkBody cond k ctrl env = some env' →
      envSound st.active st.regs env →
      (ctrl = .uniform → st.active = required) →
      (∀ e ∈ st.barLog, e.2 = required) →
      ∃ st' : WarpState,
        execWhile execBody cond k st = .ok st' ∧
        st'.active = st.active ∧
        envSound st'.active st'.regs env' ∧
        (∀ e ∈ st'.barLog, e.2 = required)
  | 0, _, env, env', st, hchk, hs, _, hlog => by
    simp only [checkWhile, Option.some.injEq] at hchk
    subst hchk
    exact ⟨st, rfl, rfl, hs, hlog⟩
  | k + 1, ctrl, env, env', st, hchk, hs, hctrl, hlog => by
    cases hcu : Uniformity.join ctrl (analyzeExpr env cond) with
    | divergent =>
      have hchk_div : checkWhile checkBody cond (k + 1) .divergent env = some env' := by
        simp only [checkWhile, Uniformity.join_divergent_left]
        simp only [checkWhile, hcu] at hchk
        exact hchk
      obtain ⟨hle, st', hex, ha, hlog', hreg⟩ :=
        checkWhile_divergent_invariant checkBody execBody cond hBodyDiv (k + 1) env env' st hchk_div
      refine ⟨st', hex, ha, ?_, hlog' ▸ hlog⟩
      intro r hr l1 l2 h1 h2
      rw [hreg r hr l1, hreg r hr l2]
      exact hs r (Uniformity.eq_uniform_of_le_uniform (hle r) hr) l1 l2 (ha ▸ h1) (ha ▸ h2)
    | uniform =>
      obtain ⟨hctrl_u, hcond_u⟩ := Uniformity.join_eq_uniform_iff.mp hcu
      subst hctrl_u
      simp only [checkWhile, hcu] at hchk
      cases hb : checkBody .uniform env with
      | none => rw [hb] at hchk; cases hchk
      | some env1 =>
        rw [hb] at hchk
        have hcond : isUniformCond st.active st.regs cond :=
          analyzeExpr_cond_uniform hs hcond_u
        have hdich := splitMask_uniform_dichotomy hcond
        cases hdich with
        | inr hright =>
          obtain ⟨hmT_eq, _⟩ := hright
          have hle_rest : uenvLe env env' :=
            uenvLe_trans (uenvLe_join_left env env1)
              (checkWhile_le checkBody cond k .uniform (uenvJoin env env1) env' hchk)
          refine ⟨st, ?_, rfl, envSound_mono_env hle_rest hs, hlog⟩
          simp only [execWhile, hmT_eq, beq_self_eq_true, ↓reduceIte]
        | inl hleft =>
          obtain ⟨hmT_eq, _⟩ := hleft
          by_cases hempty : st.active = emptyMask
          · refine ⟨st, ?_, rfl, ?_, hlog⟩
            · simp only [execWhile]
              rw [hmT_eq, hempty]
              simp
            · rw [hempty]; exact envSound_emptyMask _ _
          · have hmT_ne : (st.active == emptyMask) = false := beq_false_of_ne hempty
            obtain ⟨st1, hex1, ha1, hs1, hlog1⟩ := hBodySound .uniform env env1 st hb hs hctrl hlog
            have hs1_join : envSound st1.active st1.regs (uenvJoin env env1) :=
              envSound_mono_env (uenvLe_join_right env env1) hs1
            obtain ⟨st2, hex2, ha2, hs2, hlog2⟩ :=
              checkWhile_sound required checkBody execBody cond hBodyDiv hBodySound k .uniform
                (uenvJoin env env1) env' st1 hchk hs1_join (fun hc => Eq.trans ha1 (hctrl hc)) hlog1
            refine ⟨{ st2 with active := st.active }, ?_, rfl, ?_, hlog2⟩
            · simp only [execWhile, hmT_eq, hmT_ne, Bool.false_eq_true, ↓reduceIte, hex1, hex2]
            · have ha2' : st2.active = st.active := Eq.trans ha2 ha1
              exact ha2' ▸ hs2

/-- Main Inductive Soundness & Preservation Theorem for GPU PTX Barrier Uniformity Analysis:
    If `checkStmt ctrl env s = some env'`, `envSound st.active st.regs env`,
    `ctrl = .uniform → st.active = required`, and all prior barrier arrivals had mask `required`,
    then executing `s` from `st`:
      (1) succeeds without deadlock (`execStmt required s st = .ok st'`),
      (2) preserves the active lane mask (`st'.active = st.active`),
      (3) preserves uniformity environment soundness (`envSound st'.active st'.regs env'`), and
      (4) guarantees every barrier arrival in `st'.barLog` has full mask `required`. -/
theorem checkStmt_sound (required : WarpMask) :
    ∀ (s : PtxStmt) (ctrl : Uniformity) (env env' : UEnv) (st : WarpState),
      checkStmt ctrl env s = some env' →
      envSound st.active st.regs env →
      (ctrl = .uniform → st.active = required) →
      (∀ e ∈ st.barLog, e.2 = required) →
      ∃ st' : WarpState,
        execStmt required s st = .ok st' ∧
        st'.active = st.active ∧
        envSound st'.active st'.regs env' ∧
        (∀ e ∈ st'.barLog, e.2 = required)
  | .nop, _, env, env', st, hchk, hs, _, hlog => by
    simp only [checkStmt, Option.some.injEq] at hchk
    subst hchk
    exact ⟨st, rfl, rfl, hs, hlog⟩
  | .assign dst rhs, ctrl, env, env', st, hchk, hs, _, hlog => by
    cases ctrl with
    | divergent =>
      obtain ⟨hle, st', hex, ha, hlog', hreg⟩ :=
        checkStmt_divergent_invariant required (.assign dst rhs) env env' st hchk
      refine ⟨st', hex, ha, ?_, hlog' ▸ hlog⟩
      intro r hr l1 l2 h1 h2
      rw [hreg r hr l1, hreg r hr l2]
      exact hs r (Uniformity.eq_uniform_of_le_uniform (hle r) hr) l1 l2 (ha ▸ h1) (ha ▸ h2)
    | uniform =>
      simp only [checkStmt, Option.some.injEq] at hchk
      subst hchk
      refine ⟨{ st with regs := applyAssign st.active st.regs dst rhs }, rfl, rfl, ?_, hlog⟩
      intro r hr l1 l2 h1 h2
      simp only [uenvUpdate] at hr
      by_cases heq : (r == dst) = true
      · simp only [heq, ↓reduceIte] at hr
        simp only [applyAssign, h1, h2, heq, Bool.and_self, ↓reduceIte]
        exact analyzeExpr_sound hs rhs hr l1 l2 h1 h2
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr
        simp only [applyAssign, heq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hs r hr l1 l2 h1 h2
  | .seq s1 s2, ctrl, env, env', st, hchk, hs, hctrl, hlog => by
    simp only [checkStmt] at hchk
    cases h1 : checkStmt ctrl env s1 with
    | none => rw [h1] at hchk; cases hchk
    | some env1 =>
      rw [h1] at hchk
      obtain ⟨st1, hex1, ha1, hs1, hlog1⟩ :=
        checkStmt_sound required s1 ctrl env env1 st h1 hs hctrl hlog
      obtain ⟨st2, hex2, ha2, hs2, hlog2⟩ :=
        checkStmt_sound required s2 ctrl env1 env' st1 hchk hs1 (fun hc => Eq.trans ha1 (hctrl hc)) hlog1
      exact ⟨st2, by simp only [execStmt, hex1, hex2], Eq.trans ha2 ha1, hs2, hlog2⟩
  | .ite cond sThen sElse, ctrl, env, env', st, hchk, hs, hctrl, hlog => by
    cases hcu : Uniformity.join ctrl (analyzeExpr env cond) with
    | divergent =>
      have hchk_div : checkStmt .divergent env (.ite cond sThen sElse) = some env' := by
        simp only [checkStmt, Uniformity.join_divergent_left]
        simp only [checkStmt, hcu] at hchk
        exact hchk
      obtain ⟨hle, st', hex, ha, hlog', hreg⟩ :=
        checkStmt_divergent_invariant required (.ite cond sThen sElse) env env' st hchk_div
      refine ⟨st', hex, ha, ?_, hlog' ▸ hlog⟩
      intro r hr l1 l2 h1 h2
      rw [hreg r hr l1, hreg r hr l2]
      exact hs r (Uniformity.eq_uniform_of_le_uniform (hle r) hr) l1 l2 (ha ▸ h1) (ha ▸ h2)
    | uniform =>
      obtain ⟨hctrl_u, hcond_u⟩ := Uniformity.join_eq_uniform_iff.mp hcu
      subst hctrl_u
      simp only [checkStmt, hcu] at hchk
      cases hT : checkStmt .uniform env sThen with
      | none => rw [hT] at hchk; cases hchk
      | some envT =>
        cases hF : checkStmt .uniform env sElse with
        | none => rw [hT, hF] at hchk; cases hchk
        | some envF =>
          rw [hT, hF] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          have hcond : isUniformCond st.active st.regs cond :=
            analyzeExpr_cond_uniform hs hcond_u
          have hdich := splitMask_uniform_dichotomy hcond
          cases hdich with
          | inl hleft =>
            obtain ⟨hmT_eq, hmF_eq⟩ := hleft
            by_cases hempty : st.active = emptyMask
            · refine ⟨st, ?_, rfl, ?_, hlog⟩
              · simp only [execStmt]
                rw [hmT_eq, hmF_eq, hempty]
                simp [← hempty]
              · rw [hempty]; exact envSound_emptyMask _ _
            · have hmT_ne : (st.active == emptyMask) = false := beq_false_of_ne hempty
              obtain ⟨st1, hex1, ha1, hs1, hlog1⟩ :=
                checkStmt_sound required sThen .uniform env envT st hT hs hctrl hlog
              refine ⟨{ st1 with active := st.active }, ?_, rfl, ?_, hlog1⟩
              · simp only [execStmt, hmT_eq, hmF_eq, hmT_ne, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true]
                rw [hex1]
              · have hs1' : envSound st.active st1.regs envT := ha1 ▸ hs1
                exact envSound_mono_env (uenvLe_join_left envT envF) hs1'
          | inr hright =>
            obtain ⟨hmT_eq, hmF_eq⟩ := hright
            by_cases hempty : st.active = emptyMask
            · refine ⟨st, ?_, rfl, ?_, hlog⟩
              · simp only [execStmt]
                rw [hmT_eq, hmF_eq, hempty]
                simp [← hempty]
              · rw [hempty]; exact envSound_emptyMask _ _
            · have hmF_ne : (st.active == emptyMask) = false := beq_false_of_ne hempty
              obtain ⟨st2, hex2, ha2, hs2, hlog2⟩ :=
                checkStmt_sound required sElse .uniform env envF st hF hs hctrl hlog
              refine ⟨{ st2 with active := st.active }, ?_, rfl, ?_, hlog2⟩
              · simp only [execStmt, hmT_eq, hmF_eq, hmF_ne, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true]
                rw [hex2]
              · have hs2' : envSound st.active st2.regs envF := ha2 ▸ hs2
                exact envSound_mono_env (uenvLe_join_right envT envF) hs2'
  | .whileFuel fuel cond body, ctrl, env, env', st, hchk, hs, hctrl, hlog =>
    checkWhile_sound required (fun c e => checkStmt c e body) (execStmt required body) cond
      (checkStmt_divergent_invariant required body)
      (checkStmt_sound required body)
      fuel ctrl env env' st hchk hs hctrl hlog
  | .barSync barId, ctrl, env, env', st, hchk, hs, hctrl, hlog => by
    cases ctrl with
    | divergent =>
      simp only [checkStmt] at hchk
      cases hchk
    | uniform =>
      simp only [checkStmt, Option.some.injEq] at hchk
      subst hchk
      have ha_req : st.active = required := hctrl rfl
      refine ⟨{ st with barLog := st.barLog ++ [(barId, st.active)] }, ?_, rfl, hs, ?_⟩
      · simp only [execStmt, ha_req, beq_self_eq_true, ↓reduceIte]
      · intro e he
        rcases List.mem_append.mp he with hmem | hmem
        · exact hlog e hmem
        · simp only [List.mem_singleton] at hmem
          rw [hmem]
          exact ha_req

/-! ## Section 6: Top-Level Kernel Barrier Deadlock-Freedom & Reconvergence Theorems -/

/-- Top-level kernel soundness theorem: any PTX kernel accepted by `checkStmt .uniform env0 s`
    from a full 32-lane active warp (`st0.active = fullMask`, `st0.barLog = []`) executes
    without deadlock, preserves `fullMask`, and reaches every `bar.sync` with `fullMask`. -/
theorem ptx_uniform_barrier_deadlock_free
    (s : PtxStmt) (env0 env' : UEnv) (st0 : WarpState)
    (hactive : st0.active = fullMask)
    (hlog : st0.barLog = [])
    (hs0 : envSound fullMask st0.regs env0)
    (hchk : checkStmt .uniform env0 s = some env') :
    ∃ st' : WarpState,
      execStmt fullMask s st0 = .ok st' ∧
      st'.active = fullMask ∧
      envSound fullMask st'.regs env' ∧
      (∀ e ∈ st'.barLog, e.2 = fullMask) := by
  have hlog0 : ∀ e ∈ st0.barLog, e.2 = fullMask := by
    rw [hlog]; intro e he; cases he
  obtain ⟨st', hex, ha, hs', hlog'⟩ :=
    checkStmt_sound fullMask s .uniform env0 env' st0 hchk (hactive ▸ hs0) (fun _ => hactive) hlog0
  have ha' : st'.active = fullMask := Eq.trans ha hactive
  exact ⟨st', hex, ha', ha' ▸ hs', hlog'⟩

/-- Barrier arrival completeness: for every `bar.sync` reached by a verified kernel,
    ALL 32 warp lanes `l : Fin 32` are active at the barrier. -/
theorem ptx_uniform_barrier_all_lanes_arrive
    (s : PtxStmt) (env0 env' : UEnv) (st0 st' : WarpState)
    (hactive : st0.active = fullMask)
    (hlog : st0.barLog = [])
    (hs0 : envSound fullMask st0.regs env0)
    (hchk : checkStmt .uniform env0 s = some env')
    (hex : execStmt fullMask s st0 = .ok st') :
    ∀ e ∈ st'.barLog, ∀ l : Lane, laneActive e.2 l = true := by
  obtain ⟨st'', hex'', _, _, hlog''⟩ :=
    ptx_uniform_barrier_deadlock_free s env0 env' st0 hactive hlog hs0 hchk
  rw [hex] at hex''
  injection hex'' with hst
  subst hst
  intro e he l
  rw [hlog'' e he]
  exact laneActive_fullMask l

/-- Reconvergence Recovery Theorem: a divergent `ite` whose branches are barrier-free
    followed sequentially by `bar.sync barId` is accepted by `checkStmt` and executes
    the post-reconvergence `bar.sync` with all 32 lanes and zero deadlock. -/
theorem post_divergent_branch_barrier_safe
    (cond : Expr) (sThen sElse : PtxStmt) (barId : Nat)
    (env0 envT envF : UEnv) (st0 : WarpState)
    (hactive : st0.active = fullMask)
    (hlog : st0.barLog = [])
    (hT : checkStmt .divergent env0 sThen = some envT)
    (hF : checkStmt .divergent env0 sElse = some envF) :
    ∃ st' : WarpState,
      execStmt fullMask (.seq (.ite cond sThen sElse) (.barSync barId)) st0 = .ok st' ∧
      st'.barLog = [(barId, fullMask)] := by
  have hchk_ite : checkStmt .divergent env0 (.ite cond sThen sElse) = some (uenvJoin envT envF) := by
    simp [checkStmt, Uniformity.join_divergent_left, hT, hF]
  obtain ⟨_, st1, hex1, ha1, hlog1, _⟩ :=
    checkStmt_divergent_invariant fullMask (.ite cond sThen sElse) env0 (uenvJoin envT envF) st0 hchk_ite
  have ha1' : st1.active = fullMask := Eq.trans ha1 hactive
  refine ⟨{ st1 with barLog := st1.barLog ++ [(barId, st1.active)] }, ?_, ?_⟩
  · change (match execStmt fullMask (.ite cond sThen sElse) st0 with
      | ExecResult.deadlock b a r => ExecResult.deadlock b a r
      | ExecResult.ok s1 => execStmt fullMask (.barSync barId) s1) = _
    rw [hex1]
    simp only [execStmt, ha1', beq_self_eq_true, ↓reduceIte]
  · rw [hlog1, hlog, ha1']; rfl

/-! ## Section 7: Concrete Executable Witnesses & Negative Counterexamples (CE1–CE4) -/

/-- Uniform initial environment where every register starts uniform. -/
def uniformEnv0 : UEnv := fun _ => .uniform

/-- Concrete initial register file: `r0 = k` on all lanes, all other registers `0`. -/
def uniformRegs (r0Val : Int) : WarpRegs :=
  fun _ r => if r == 0 then r0Val else 0

theorem uniformRegs_envSound (r0Val : Int) :
    envSound fullMask (uniformRegs r0Val) uniformEnv0 := by
  intro r _ l1 l2 _ _
  rfl

/-- Concrete initial full-warp state with `r0 = r0Val`. -/
def initState (r0Val : Int) : WarpState :=
  { active := fullMask, regs := uniformRegs r0Val, barLog := [] }

/-- Mask of lower 16 lanes `0..15` (`0x0000FFFF`). -/
def halfLowMask : WarpMask := 0x0000FFFF#32

/-- Mask of lane 5 alone (`0x00000020`). -/
def lane5Mask : WarpMask := 0x00000020#32

/-- Mask of lanes `1..31` (`0xFFFFFFFE`). -/
def lanes1To31Mask : WarpMask := 0xFFFFFFFE#32

/-- Helper to extract the barrier log from a successful execution (for executable witnesses). -/
def execBarLog (required : WarpMask) (s : PtxStmt) (st : WarpState) : Option (List (Nat × WarpMask)) :=
  match execStmt required s st with
  | .ok st' => some st'.barLog
  | .deadlock _ _ _ => none

/-- Helper to extract the deadlock triple from a deadlocked execution. -/
def execDeadlockInfo (required : WarpMask) (s : PtxStmt) (st : WarpState) :
    Option (Nat × WarpMask × WarpMask) :=
  match execStmt required s st with
  | .ok _ => none
  | .deadlock b a r => some (b, a, r)

-- ---------------------------------------------------------------------------
-- Positive Executable Witness 1: Uniform branch with `bar.sync` in both arms
-- ---------------------------------------------------------------------------

def progUniformBranch : PtxStmt :=
  .ite (.reg 0) (.barSync 0) (.barSync 1)

theorem witness_uniform_branch_accepted :
    (checkStmt .uniform uniformEnv0 progUniformBranch).isSome = true := rfl

theorem witness_uniform_branch_then_exec :
    execBarLog fullMask progUniformBranch (initState 1) = some [(0, fullMask)] := by
  decide

theorem witness_uniform_branch_else_exec :
    execBarLog fullMask progUniformBranch (initState 0) = some [(1, fullMask)] := by
  decide

-- ---------------------------------------------------------------------------
-- Positive Executable Witness 2: Divergent branch, reconverge, then `bar.sync`
-- ---------------------------------------------------------------------------

def progDivergentReconvergeBarrier : PtxStmt :=
  .seq
    (.ite (.lt .tid (.const 16)) (.assign 1 (.const 42)) (.assign 1 (.const 99)))
    (.barSync 2)

theorem witness_reconverge_barrier_accepted :
    (checkStmt .uniform uniformEnv0 progDivergentReconvergeBarrier).isSome = true := rfl

theorem witness_reconverge_r1_degraded :
    (checkStmt .uniform uniformEnv0 progDivergentReconvergeBarrier).map (fun e => e 1) =
      some .divergent := rfl

theorem witness_reconverge_r0_preserved :
    (checkStmt .uniform uniformEnv0 progDivergentReconvergeBarrier).map (fun e => e 0) =
      some .uniform := rfl

theorem witness_reconverge_barrier_exec :
    execBarLog fullMask progDivergentReconvergeBarrier (initState 0) = some [(2, fullMask)] := by
  decide

-- ---------------------------------------------------------------------------
-- Positive Executable Witness 3: Uniform counted loop with `bar.sync`
-- ---------------------------------------------------------------------------

def progUniformLoopBarrier : PtxStmt :=
  .whileFuel 4 (.lt (.reg 0) (.const 3))
    (.seq (.barSync 7) (.assign 0 (.add (.reg 0) (.const 1))))

theorem witness_uniform_loop_accepted :
    (checkStmt .uniform uniformEnv0 progUniformLoopBarrier).isSome = true := rfl

theorem witness_uniform_loop_exec :
    execBarLog fullMask progUniformLoopBarrier (initState 0) =
      some [(7, fullMask), (7, fullMask), (7, fullMask)] := by
  decide

-- ---------------------------------------------------------------------------
-- Negative Counterexample CE1: Direct divergent `%tid.x < 16` branch with `bar.sync 0`
-- ---------------------------------------------------------------------------

def progDivergentDirectDeadlock : PtxStmt :=
  .ite (.lt .tid (.const 16)) (.barSync 0) .nop

theorem counterexample_ce1_rejected :
    checkStmt .uniform uniformEnv0 progDivergentDirectDeadlock = none := rfl

theorem counterexample_ce1_runtime_deadlock :
    execDeadlockInfo fullMask progDivergentDirectDeadlock (initState 0) =
      some (0, halfLowMask, fullMask) := by
  decide

theorem counterexample_ce1_half_mask_ne_full :
    halfLowMask ≠ fullMask := by
  decide

/-- CE1 Refutation: no successful execution exists for `progDivergentDirectDeadlock`. -/
theorem counterexample_ce1_no_ok_execution :
    ¬ ∃ st' : WarpState, execStmt fullMask progDivergentDirectDeadlock (initState 0) = .ok st' := by
  intro ⟨st', h⟩
  have hd := counterexample_ce1_runtime_deadlock
  simp only [execDeadlockInfo, h] at hd
  cases hd

-- ---------------------------------------------------------------------------
-- Negative Counterexample CE2: Data-tainted divergent condition (`r1 := r0 + %tid.x`)
-- ---------------------------------------------------------------------------

def progTaintedRegDeadlock : PtxStmt :=
  .seq
    (.assign 1 (.add (.reg 0) .tid))
    (.ite (.eq (.reg 1) (.const 5)) (.barSync 1) .nop)

theorem counterexample_ce2_rejected :
    checkStmt .uniform uniformEnv0 progTaintedRegDeadlock = none := rfl

theorem counterexample_ce2_runtime_deadlock :
    execDeadlockInfo fullMask progTaintedRegDeadlock (initState 0) =
      some (1, lane5Mask, fullMask) := by
  decide

theorem counterexample_ce2_no_ok_execution :
    ¬ ∃ st' : WarpState, execStmt fullMask progTaintedRegDeadlock (initState 0) = .ok st' := by
  intro ⟨st', h⟩
  have hd := counterexample_ce2_runtime_deadlock
  simp only [execDeadlockInfo, h] at hd
  cases hd

-- ---------------------------------------------------------------------------
-- Negative Counterexample CE3: Control-flow-induced data divergence
--   Writing a constant `1` to `r1` inside a divergent branch makes `r1` divergent
--   after reconvergence; branching on `r1` then deadlocks `bar.sync 2`.
-- ---------------------------------------------------------------------------

def progControlFlowTaintDeadlock : PtxStmt :=
  .seq
    (.ite (.lt .tid (.const 16)) (.assign 1 (.const 1)) .nop)
    (.ite (.reg 1) (.barSync 2) .nop)

theorem counterexample_ce3_rejected :
    checkStmt .uniform uniformEnv0 progControlFlowTaintDeadlock = none := rfl

theorem counterexample_ce3_runtime_deadlock :
    execDeadlockInfo fullMask progControlFlowTaintDeadlock (initState 0) =
      some (2, halfLowMask, fullMask) := by
  decide

theorem counterexample_ce3_no_ok_execution :
    ¬ ∃ st' : WarpState, execStmt fullMask progControlFlowTaintDeadlock (initState 0) = .ok st' := by
  intro ⟨st', h⟩
  have hd := counterexample_ce3_runtime_deadlock
  simp only [execDeadlockInfo, h] at hd
  cases hd

-- ---------------------------------------------------------------------------
-- Negative Counterexample CE4: Divergent loop with `bar.sync 3` inside body
--   Lanes `0..31` have `r1 = 0`, loop condition `r1 < %tid.x` is false for lane 0
--   on iteration 1, so only lanes `1..31` (`0xFFFFFFFE`) arrive at `bar.sync 3` -> deadlock!
-- ---------------------------------------------------------------------------

def progDivergentLoopDeadlock : PtxStmt :=
  .whileFuel 4 (.lt (.reg 1) .tid)
    (.seq (.barSync 3) (.assign 1 (.add (.reg 1) (.const 1))))

theorem counterexample_ce4_rejected :
    checkStmt .uniform uniformEnv0 progDivergentLoopDeadlock = none := rfl

theorem counterexample_ce4_runtime_deadlock :
    execDeadlockInfo fullMask progDivergentLoopDeadlock (initState 0) =
      some (3, lanes1To31Mask, fullMask) := by
  decide

theorem counterexample_ce4_no_ok_execution :
    ¬ ∃ st' : WarpState, execStmt fullMask progDivergentLoopDeadlock (initState 0) = .ok st' := by
  intro ⟨st', h⟩
  have hd := counterexample_ce4_runtime_deadlock
  simp only [execDeadlockInfo, h] at hd
  cases hd

/-! ## Section 8: Master Soundness Summary Theorem -/

/-- Master Theorem combining barrier deadlock-freedom, full-warp arrival completeness,
    reconvergence recovery, and divergent-branch refutation. -/
theorem gpu_ptx_barrier_uniform_control_master_sound :
    (∀ (s : PtxStmt) (env0 env' : UEnv) (st0 : WarpState),
      st0.active = fullMask →
      st0.barLog = [] →
      envSound fullMask st0.regs env0 →
      checkStmt .uniform env0 s = some env' →
      ∃ st' : WarpState,
        execStmt fullMask s st0 = .ok st' ∧
        st'.active = fullMask ∧
        (∀ e ∈ st'.barLog, e.2 = fullMask ∧ ∀ l : Lane, laneActive e.2 l = true)) ∧
    (checkStmt .uniform uniformEnv0 progDivergentDirectDeadlock = none ∧
      execDeadlockInfo fullMask progDivergentDirectDeadlock (initState 0) =
        some (0, halfLowMask, fullMask)) ∧
    (checkStmt .uniform uniformEnv0 progControlFlowTaintDeadlock = none ∧
      execDeadlockInfo fullMask progControlFlowTaintDeadlock (initState 0) =
        some (2, halfLowMask, fullMask)) := by
  refine ⟨?_, ⟨counterexample_ce1_rejected, counterexample_ce1_runtime_deadlock⟩,
    ⟨counterexample_ce3_rejected, counterexample_ce3_runtime_deadlock⟩⟩
  intro s env0 env' st0 hact hlog hs0 hchk
  obtain ⟨st', hex, ha, _, hlog'⟩ :=
    ptx_uniform_barrier_deadlock_free s env0 env' st0 hact hlog hs0 hchk
  refine ⟨st', hex, ha, ?_⟩
  intro e he
  have hm := hlog' e he
  exact ⟨hm, fun l => hm ▸ laneActive_fullMask l⟩

end ZedVerify.W91.GpuPtxBarrierUniformControlSound
