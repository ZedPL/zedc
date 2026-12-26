/-
  Interprocedural Escape-Analysis Lattice & Stack-Frame Promotion Soundness (ZedPL/zedc)
  Module: verify/lean/InterprocEscapeStackAllocSound.lean
  Task:   w95_lean_08_interproc_escape

  Formalizes Zed's fail-closed interprocedural escape-analysis lattice, function summary
  transfer & Kleene fixed-point convergence, and stack-frame promotion rewrite, proving:
    1. Complete bounded lattice laws for `EscapeLat` (`noEscape < argEscape < retEscape < globalEscape`)
       and monotonicity of the interprocedural call-site transfer function `callArgEffect`.
    2. Finite-height Kleene fixed-point termination (in at most `3 * n` iterations) and
       least-fixed-point optimality for any monotone interprocedural escape operator.
    3. Dual-world fuel-indexed interprocedural operational semantics:
       - Reference Heap Machine (`RefState`): all allocations go to the heap.
       - Promoted Stack+Heap Machine (`PromoState`): non-escaping allocations (`≤ argEscape`)
         are promoted to the current activation frame's stack arena and reclaimed in O(1) on return.
    4. Full interprocedural bisimulation (`StateRel`) proving:
       - Bit-identical observable output traces and return values across arbitrary call depths.
       - Zero dangling stack references upon frame pop (even with pass-through `retEscape` callees).
       - Strict heap conservation: non-escaping callees add exact zero live heap objects.
       - Master Theorem (`non_escaping_exact_zero_live_heap_at_return`): any program whose
         allocations are classified as non-escaping (`≤ argEscape`) terminates with exact
         `liveHeapCount = 0`, `totalHeapAllocs = 0`, and `frames = []`.
    5. Executable positive witnesses (local/borrowed `argEscape`, pass-through `retEscape`,
       3-deep call chain, Kleene fixed-point convergence) and negative-control counterexamples
       proving each escape guard is mandatory.

  Pure Lean 4 `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/InterprocEscapeStackAllocSound.lean
-/

namespace ZedVerify.InterprocEscapeStackAllocSound

/-! ## Section 1: Interprocedural Escape Lattice (`EscapeLat`) & Bounded Lattice Laws -/

/-- Four-point fail-closed interprocedural escape lattice.
    - `noEscape`     (⊥): allocation never leaves the allocating activation frame or its direct ops.
    - `argEscape`       : passed to callees that do not leak it to return/heap/globals; lifetime
                          remains strictly bounded by the allocating activation frame.
    - `retEscape`       : escapes via function return value; outlives the allocating frame.
    - `globalEscape` (⊤): escapes into an object field, global store, port, or unknown call. -/
inductive EscapeLat where
  | noEscape
  | argEscape
  | retEscape
  | globalEscape
  deriving DecidableEq, Repr

/-- Lattice height rank (`0..3`). -/
def EscapeLat.rank : EscapeLat → Nat
  | .noEscape     => 0
  | .argEscape    => 1
  | .retEscape    => 2
  | .globalEscape => 3

/-- Partial order `a ⊑ b` on `EscapeLat`. -/
def EscapeLat.le (a b : EscapeLat) : Prop :=
  a.rank ≤ b.rank

instance (a b : EscapeLat) : Decidable (a.le b) :=
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- Boolean decision procedure for `EscapeLat.le`. -/
def EscapeLat.leBool (a b : EscapeLat) : Bool :=
  decide (a.rank ≤ b.rank)

/-- Least upper bound (`a ⊔ b`). -/
def EscapeLat.join : EscapeLat → EscapeLat → EscapeLat
  | .globalEscape, _             => .globalEscape
  | _,             .globalEscape => .globalEscape
  | .retEscape,    _             => .retEscape
  | _,             .retEscape    => .retEscape
  | .argEscape,    _             => .argEscape
  | _,             .argEscape    => .argEscape
  | .noEscape,     .noEscape     => .noEscape

/-- Greatest lower bound (`a ⊓ b`). -/
def EscapeLat.meet : EscapeLat → EscapeLat → EscapeLat
  | .noEscape,     _             => .noEscape
  | _,             .noEscape     => .noEscape
  | .argEscape,    _             => .argEscape
  | _,             .argEscape    => .argEscape
  | .retEscape,    _             => .retEscape
  | _,             .retEscape    => .retEscape
  | .globalEscape, .globalEscape => .globalEscape

/-- Bottom (`⊥`) and top (`⊤`) elements. -/
def EscapeLat.bot : EscapeLat := .noEscape
def EscapeLat.top : EscapeLat := .globalEscape

/-- Fail-closed stack-frame promotion predicate: an allocation is eligible for stack-frame
    promotion iff its escape level is at most `argEscape` (never `retEscape` or `globalEscape`). -/
def EscapeLat.canStackPromote : EscapeLat → Bool
  | .noEscape     => true
  | .argEscape    => true
  | .retEscape    => false
  | .globalEscape => false

theorem EscapeLat.rank_le_three (a : EscapeLat) : a.rank ≤ 3 := by
  cases a <;> decide

theorem EscapeLat.rank_injective {a b : EscapeLat} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp [EscapeLat.rank] at h <;> rfl

theorem EscapeLat.le_refl (a : EscapeLat) : a.le a :=
  Nat.le_refl _

theorem EscapeLat.le_trans {a b c : EscapeLat} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  Nat.le_trans h1 h2

theorem EscapeLat.le_antisymm {a b : EscapeLat} (h1 : a.le b) (h2 : b.le a) : a = b :=
  EscapeLat.rank_injective (Nat.le_antisymm h1 h2)

theorem EscapeLat.le_total (a b : EscapeLat) : a.le b ∨ b.le a :=
  Nat.le_total a.rank b.rank

theorem EscapeLat.bot_le (a : EscapeLat) : EscapeLat.bot.le a := by
  cases a <;> decide

theorem EscapeLat.le_top (a : EscapeLat) : a.le EscapeLat.top := by
  cases a <;> decide

theorem EscapeLat.join_comm (a b : EscapeLat) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem EscapeLat.join_assoc (a b c : EscapeLat) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem EscapeLat.join_idem (a : EscapeLat) : a.join a = a := by
  cases a <;> rfl

theorem EscapeLat.le_join_left (a b : EscapeLat) : a.le (a.join b) := by
  cases a <;> cases b <;> decide

theorem EscapeLat.le_join_right (a b : EscapeLat) : b.le (a.join b) := by
  cases a <;> cases b <;> decide

theorem EscapeLat.join_le {a b c : EscapeLat} (ha : a.le c) (hb : b.le c) : (a.join b).le c := by
  cases a <;> cases b <;> cases c <;> simp_all [EscapeLat.le, EscapeLat.rank, EscapeLat.join]

theorem EscapeLat.join_mono {a b c d : EscapeLat} (h1 : a.le c) (h2 : b.le d) :
    (a.join b).le (c.join d) :=
  EscapeLat.join_le (EscapeLat.le_trans h1 (EscapeLat.le_join_left c d))
    (EscapeLat.le_trans h2 (EscapeLat.le_join_right c d))

theorem EscapeLat.meet_comm (a b : EscapeLat) : a.meet b = b.meet a := by
  cases a <;> cases b <;> rfl

theorem EscapeLat.meet_assoc (a b c : EscapeLat) : (a.meet b).meet c = a.meet (b.meet c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem EscapeLat.meet_idem (a : EscapeLat) : a.meet a = a := by
  cases a <;> rfl

theorem EscapeLat.meet_le_left (a b : EscapeLat) : (a.meet b).le a := by
  cases a <;> cases b <;> decide

theorem EscapeLat.meet_le_right (a b : EscapeLat) : (a.meet b).le b := by
  cases a <;> cases b <;> decide

theorem EscapeLat.le_meet {a b c : EscapeLat} (ha : c.le a) (hb : c.le b) : c.le (a.meet b) := by
  cases a <;> cases b <;> cases c <;> simp_all [EscapeLat.le, EscapeLat.rank, EscapeLat.meet]

theorem EscapeLat.canStackPromote_iff_le_argEscape (e : EscapeLat) :
    e.canStackPromote = true ↔ e.le .argEscape := by
  cases e <;> simp [EscapeLat.canStackPromote, EscapeLat.le, EscapeLat.rank]

theorem EscapeLat.canStackPromote_antitone {a b : EscapeLat}
    (hle : a.le b) (hb : b.canStackPromote = true) : a.canStackPromote = true := by
  rw [EscapeLat.canStackPromote_iff_le_argEscape] at hb ⊢
  exact EscapeLat.le_trans hle hb

theorem EscapeLat.not_global_of_canStackPromote {e : EscapeLat}
    (h : e.canStackPromote = true) : e ≠ .globalEscape := by
  cases e <;> simp [EscapeLat.canStackPromote] at h ⊢

theorem EscapeLat.not_ret_le_of_le_argEscape {e : EscapeLat}
    (h1 : EscapeLat.retEscape.le e) (h2 : e.le .argEscape) : False := by
  cases e <;> simp [EscapeLat.le, EscapeLat.rank] at h1 h2

/-! ## Section 2: Interprocedural Summaries, Call-Site Transfer & Kleene Fixed-Point Convergence -/

abbrev FuncId := Nat
abbrev Var := Nat
abbrev AllocSite := Nat
abbrev FieldIdx := Nat
abbrev GlobalSlot := Nat

/-- Interprocedural escape summary for a function:
    - `paramEscapes[i]` over-approximates how formal parameter `i` escapes inside the callee.
    - `retEscapes` records the escape level of the returned value. -/
structure FuncSummary where
  paramEscapes : List EscapeLat
  retEscapes   : EscapeLat
  deriving DecidableEq, Repr

/-- Default conservative summary for unknown/external functions: everything escapes globally. -/
def FuncSummary.unknown (arity : Nat) : FuncSummary :=
  { paramEscapes := List.replicate arity .globalEscape
    retEscapes   := .globalEscape }

/-- Lookup the summary escape level of formal parameter `i` (fail-closed to `globalEscape` if OOB). -/
def FuncSummary.paramAt (s : FuncSummary) (i : Nat) : EscapeLat :=
  s.paramEscapes[i]?.getD .globalEscape

/-- Interprocedural call-site transfer function: given a callee's summary escape level
    `calleeParamEsc` for formal parameter `i` and the caller's escape level `dstEsc` for the
    call's destination variable, returns the induced escape level on the caller's actual argument.
    - `noEscape`     → `noEscape` (callee never aliases or returns the parameter)
    - `argEscape`    → `argEscape` (callee only passes it down to non-leaking callees)
    - `retEscape`    → `argEscape ⊔ dstEsc` (callee may return it into `dst`, so it inherits `dstEsc`)
    - `globalEscape` → `globalEscape` (callee leaks it to heap/global/port) -/
def callArgEffect (calleeParamEsc : EscapeLat) (dstEsc : EscapeLat) : EscapeLat :=
  match calleeParamEsc with
  | .noEscape     => .noEscape
  | .argEscape    => .argEscape
  | .retEscape    => EscapeLat.argEscape.join dstEsc
  | .globalEscape => .globalEscape

theorem callArgEffect_mono {p1 p2 d1 d2 : EscapeLat}
    (hp : p1.le p2) (hd : d1.le d2) :
    (callArgEffect p1 d1).le (callArgEffect p2 d2) := by
  cases p1 <;> cases p2 <;> cases d1 <;> cases d2 <;>
    simp_all [EscapeLat.le, EscapeLat.rank, callArgEffect, EscapeLat.join]

theorem callArgEffect_frame_bounded {p d : EscapeLat} (hp : p.le .argEscape) :
    (callArgEffect p d).le .argEscape := by
  cases p <;> cases d <;> simp_all [EscapeLat.le, EscapeLat.rank, callArgEffect]

theorem callArgEffect_ret_bounded {d : EscapeLat} (hd : d.le .argEscape) :
    (callArgEffect .retEscape d).le .argEscape := by
  cases d <;> simp_all [EscapeLat.le, EscapeLat.rank, callArgEffect, EscapeLat.join]

theorem callArgEffect_global_of_global (d : EscapeLat) :
    callArgEffect .globalEscape d = .globalEscape := rfl

theorem dst_le_callArgEffect_of_ret_le {p d : EscapeLat} (hp : EscapeLat.retEscape.le p) :
    d.le (callArgEffect p d) := by
  cases p <;> cases d <;> simp_all [EscapeLat.le, EscapeLat.rank, callArgEffect, EscapeLat.join]

/-! ### Finite-Height Vector Lattice & Kleene Least-Fixed-Point Theorem -/

/-- Pointwise order on equal-length lattice vectors. -/
def VecLe : List EscapeLat → List EscapeLat → Prop
  | [], [] => True
  | a :: as, b :: bs => a.le b ∧ VecLe as bs
  | _, _ => False

/-- Sum of lattice ranks across a vector (strictly bounded by `3 * xs.length`). -/
def vecRankSum : List EscapeLat → Nat
  | [] => 0
  | x :: xs => x.rank + vecRankSum xs

/-- Bottom vector of length `n` (all `noEscape`). -/
def botVec (n : Nat) : List EscapeLat :=
  List.replicate n .noEscape

theorem vecLe_refl (xs : List EscapeLat) : VecLe xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨EscapeLat.le_refl x, ih⟩

theorem vecLe_trans {xs ys zs : List EscapeLat} (h1 : VecLe xs ys) (h2 : VecLe ys zs) :
    VecLe xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases zs with
      | nil => trivial
      | cons _ _ => exact False.elim h2
    | cons _ _ => exact False.elim h1
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h1
    | cons y ys =>
      cases zs with
      | nil => exact False.elim h2
      | cons z zs =>
        exact ⟨EscapeLat.le_trans h1.1 h2.1, ih h1.2 h2.2⟩

theorem vecLe_antisymm {xs ys : List EscapeLat} (h1 : VecLe xs ys) (h2 : VecLe ys xs) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim h1
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h1
    | cons y ys =>
      have hxy : x = y := EscapeLat.le_antisymm h1.1 h2.1
      have hxs : xs = ys := ih h1.2 h2.2
      rw [hxy, hxs]

theorem vecLe_length_eq {xs ys : List EscapeLat} (h : VecLe xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      simp [ih h.2]

theorem botVec_le {xs : List EscapeLat} : VecLe (botVec xs.length) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨EscapeLat.bot_le x, ih⟩

theorem vecRankSum_le_three_mul (xs : List EscapeLat) : vecRankSum xs ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [vecRankSum]
  | cons x xs ih =>
    have hx := EscapeLat.rank_le_three x
    simp only [vecRankSum, List.length_cons]
    omega

theorem vecRankSum_le_of_vecLe {xs ys : List EscapeLat} (h : VecLe xs ys) :
    vecRankSum xs ≤ vecRankSum ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl 0
    | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      have h1 : x.rank ≤ y.rank := h.1
      have h2 := ih h.2
      simp only [vecRankSum]
      omega

theorem vecRankSum_lt_of_vecLe_ne {xs ys : List EscapeLat}
    (hle : VecLe xs ys) (hne : xs ≠ ys) : vecRankSum xs < vecRankSum ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => exact False.elim hle
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim hle
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        have hne' : xs ≠ ys := fun h => hne (congrArg (List.cons x) h)
        have hlt := ih hle.2 hne'
        simp only [vecRankSum]
        omega
      · have h1 : x.rank ≤ y.rank := hle.1
        have hne_r : x.rank ≠ y.rank := fun hr => hxy (EscapeLat.rank_injective hr)
        have h2 : vecRankSum xs ≤ vecRankSum ys := vecRankSum_le_of_vecLe hle.2
        simp only [vecRankSum]
        omega

/-- Iterate an operator `F` `k` times starting from `x`. -/
def iterOp (F : List EscapeLat → List EscapeLat) : Nat → List EscapeLat → List EscapeLat
  | 0,     x => x
  | k + 1, x => iterOp F k (F x)

theorem iterOp_step (F : List EscapeLat → List EscapeLat) (k : Nat) (x : List EscapeLat) :
    iterOp F (k + 1) x = F (iterOp F k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterOp]
    exact ih (F x)

theorem iterOp_chain_mono
    (F : List EscapeLat → List EscapeLat)
    (hmono : ∀ a b, VecLe a b → VecLe (F a) (F b))
    (x : List EscapeLat) (hx : VecLe x (F x)) :
    ∀ k, VecLe (iterOp F k x) (iterOp F (k + 1) x) := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [iterOp_step, iterOp_step]
    exact hmono _ _ ih

theorem iterOp_fixpoint_stable
    (F : List EscapeLat → List EscapeLat)
    (x : List EscapeLat) (hfix : F x = x) :
    ∀ k, iterOp F k x = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterOp_step, ih, hfix]

private theorem ascending_reaches_fixpoint
    (F : List EscapeLat → List EscapeLat)
    (hmono : ∀ a b, VecLe a b → VecLe (F a) (F b))
    (n : Nat) (hlen : ∀ v, v.length = n → (F v).length = n) :
    ∀ (rem : Nat) (x : List EscapeLat),
      x.length = n →
      VecLe x (F x) →
      3 * n - vecRankSum x ≤ rem →
      F (iterOp F rem x) = iterOp F rem x := by
  intro rem
  induction rem with
  | zero =>
    intro x hxl hx hrem
    have hsum_le : vecRankSum x ≤ 3 * n := by
      rw [← hxl]; exact vecRankSum_le_three_mul x
    have hfx_le : vecRankSum (F x) ≤ 3 * n := by
      have hfxl : (F x).length = n := hlen x hxl
      rw [← hfxl]; exact vecRankSum_le_three_mul (F x)
    by_cases heq : x = F x
    · exact heq.symm
    · have hlt := vecRankSum_lt_of_vecLe_ne hx heq
      omega
  | succ rem ih =>
    intro x hxl hx hrem
    by_cases heq : x = F x
    · have hfix : F x = x := heq.symm
      rw [iterOp_fixpoint_stable F x hfix (rem + 1), hfix]
    · have hlt := vecRankSum_lt_of_vecLe_ne hx heq
      have hfx_len : (F x).length = n := hlen x hxl
      have hfx_le : VecLe (F x) (F (F x)) := hmono x (F x) hx
      have hrem' : 3 * n - vecRankSum (F x) ≤ rem := by omega
      simp only [iterOp]
      exact ih (F x) hfx_len hfx_le hrem'

/-- **Kleene Fixed-Point Convergence & Least-Fixed-Point Theorem**:
    For any length-preserving monotone interprocedural escape transfer operator `F` on `n`
    lattice slots, iterating `F` `3 * n` times from `botVec n` reaches an exact fixed point
    `F x* = x*`, and `x*` is the least post-fixed point (`VecLe x* y` for all `VecLe (F y) y`). -/
theorem kleene_lfp_converges
    (F : List EscapeLat → List EscapeLat) (n : Nat)
    (hlen : ∀ v, v.length = n → (F v).length = n)
    (hmono : ∀ a b, VecLe a b → VecLe (F a) (F b)) :
    let lfp := iterOp F (3 * n) (botVec n)
    F lfp = lfp ∧ (∀ y, y.length = n → VecLe (F y) y → VecLe lfp y) := by
  have hbotLen : (botVec n).length = n := List.length_replicate
  have hbotStep : VecLe (botVec n) (F (botVec n)) := by
    have hfl : (F (botVec n)).length = n := hlen (botVec n) hbotLen
    have hbl : VecLe (botVec (F (botVec n)).length) (F (botVec n)) := botVec_le
    rw [hfl] at hbl
    exact hbl
  have hfix : F (iterOp F (3 * n) (botVec n)) = iterOp F (3 * n) (botVec n) :=
    ascending_reaches_fixpoint F hmono n hlen (3 * n) (botVec n) hbotLen hbotStep (Nat.sub_le _ _)
  refine ⟨hfix, ?_⟩
  intro y hyl hy
  have hiter : ∀ k, VecLe (iterOp F k (botVec n)) y := by
    intro k
    induction k with
    | zero =>
      rw [← hyl]
      exact botVec_le
    | succ k ih =>
      rw [iterOp_step]
      exact vecLe_trans (hmono _ _ ih) hy
  exact hiter (3 * n)

/-! ## Section 3: Interprocedural IR, Escape Constraints & Stack Promotion Gate -/

/-- Interprocedural IR statements supporting allocation, aliasing, field loads/stores,
    global stores, scalar arithmetic, observable output, and direct function calls. -/
inductive Stmt where
  | alloc       (dst : Var) (site : AllocSite) (initFields : List Int)
  | assign      (dst : Var) (src : Var)
  | loadField   (dst : Var) (obj : Var) (idx : FieldIdx)
  | storeField  (obj : Var) (idx : FieldIdx) (val : Var)
  | storeGlobal (slot : GlobalSlot) (val : Var)
  | addInt      (dst : Var) (lhs : Var) (rhs : Var)
  | observe     (src : Var)
  | call        (dst : Var) (callee : FuncId) (args : List Var)
  deriving DecidableEq, Repr

/-- Function definition in the interprocedural IR. -/
structure FuncDef where
  params : List Var
  body   : List Stmt
  retVar : Var
  deriving DecidableEq, Repr

/-- Whole program mapping `FuncId` to optional `FuncDef`. -/
abbrev Program := FuncId → Option FuncDef

/-- Per-function variable escape assignment. -/
abbrev FnEscapeMap := FuncId → Var → EscapeLat

/-- Whole-program interprocedural summary table. -/
abbrev SummaryEnv := FuncId → FuncSummary

/-- Call-site argument constraints: for every `(i, argVar)` in `args`,
    `callArgEffect (calleeSummary.paramAt i) (fnEsc dst) ⊑ fnEsc argVar`. -/
def CallArgsEscapeValid (fnEsc : Var → EscapeLat) (calleeSumm : FuncSummary)
    (dst : Var) : Nat → List Var → Prop
  | _, [] => True
  | i, arg :: rest =>
      (callArgEffect (calleeSumm.paramAt i) (fnEsc dst)).le (fnEsc arg) ∧
      CallArgsEscapeValid fnEsc calleeSumm dst (i + 1) rest

/-- Fail-closed intraprocedural & interprocedural escape constraint for a single statement. -/
def StmtEscapeValid (fnEsc : Var → EscapeLat) (summ : SummaryEnv) : Stmt → Prop
  | .alloc _ _ _          => True
  | .assign dst src       => (fnEsc dst).le (fnEsc src)
  | .loadField _ _ _      => True
  | .storeField _ _ val   => fnEsc val = .globalEscape
  | .storeGlobal _ val    => fnEsc val = .globalEscape
  | .addInt _ _ _         => True
  | .observe _            => True
  | .call dst callee args => CallArgsEscapeValid fnEsc (summ callee) dst 0 args

/-- Statement list escape validity. -/
def StmtsEscapeValid (fnEsc : Var → EscapeLat) (summ : SummaryEnv) : List Stmt → Prop
  | []      => True
  | s :: ss => StmtEscapeValid fnEsc summ s ∧ StmtsEscapeValid fnEsc summ ss

/-- Parameter summary consistency: each formal parameter `p_i` has `fnEsc p_i ⊑ summ.paramAt i`. -/
def ParamsSummaryValid (fnEsc : Var → EscapeLat) (s : FuncSummary) : Nat → List Var → Prop
  | _, [] => True
  | i, p :: ps => (fnEsc p).le (s.paramAt i) ∧ ParamsSummaryValid fnEsc s (i + 1) ps

/-- A function's escape assignment is valid with respect to the summary environment iff:
    1. Every statement in `f.body` satisfies `StmtEscapeValid`.
    2. The return variable satisfies `retEscape ⊑ fnEsc f.retVar`.
    3. Every formal parameter `p_i` satisfies `fnEsc p_i ⊑ (summ fid).paramAt i`. -/
def FuncEscapeValid (fnEsc : Var → EscapeLat) (summ : SummaryEnv)
    (fid : FuncId) (fd : FuncDef) : Prop :=
  StmtsEscapeValid fnEsc summ fd.body ∧
  EscapeLat.retEscape.le (fnEsc fd.retVar) ∧
  ParamsSummaryValid fnEsc (summ fid) 0 fd.params

/-- Whole-program interprocedural escape solution validity. -/
def ProgramEscapeValid (prog : Program) (escMap : FnEscapeMap) (summ : SummaryEnv) : Prop :=
  ∀ fid fd, prog fid = some fd → FuncEscapeValid (escMap fid) summ fid fd

/-- Placement decision produced by the stack-frame promotion pass for an allocation. -/
inductive MemPlacement where
  | stackFrame
  | heapAlloc
  deriving DecidableEq, Repr

/-- Placement rule: promote to stack frame iff `canStackPromote (escMap fid dst) = true`. -/
def choosePlacement (escMap : FnEscapeMap) (fid : FuncId) (dst : Var) : MemPlacement :=
  if (escMap fid dst).canStackPromote then .stackFrame else .heapAlloc

/-- Predicate asserting that every allocation in a statement list is classified as non-escaping
    (`canStackPromote = true`). -/
def StmtsAllNonEscaping (fnEsc : Var → EscapeLat) : List Stmt → Prop
  | [] => True
  | .alloc dst _ _ :: ss => (fnEsc dst).canStackPromote = true ∧ StmtsAllNonEscaping fnEsc ss
  | _ :: ss => StmtsAllNonEscaping fnEsc ss

/-- Whole-program non-escaping predicate: every allocation in every defined function is
    classified as non-escaping (`≤ argEscape`). -/
def ProgramAllNonEscaping (prog : Program) (escMap : FnEscapeMap) : Prop :=
  ∀ fid fd, prog fid = some fd → StmtsAllNonEscaping (escMap fid) fd.body

/-! ## Section 4: Dual-World Operational Semantics (Reference Heap vs. Promoted Stack+Heap) -/

/-- Memory address: either a heap location or a stack slot `(frameDepth, slotIdx)`. -/
inductive Addr where
  | heap  (loc : Nat)
  | stack (depth : Nat) (slot : Nat)
  deriving DecidableEq, Repr

/-- Runtime values: 64-bit signed integers or object references. -/
inductive Val where
  | int (z : Int)
  | ptr (a : Addr)
  deriving DecidableEq, Repr

/-- Runtime object: flat list of field values. -/
abbrev Obj := List Val

/-- Local variable environment. -/
abbrev LocalEnv := Var → Option Val

def LocalEnv.empty : LocalEnv := fun _ => none

def LocalEnv.set (env : LocalEnv) (v : Var) (val : Val) : LocalEnv :=
  fun x => if x = v then some val else env x

/-- Global variable store. -/
abbrev GlobalStore := GlobalSlot → Option Val

def GlobalStore.empty : GlobalStore := fun _ => none

def GlobalStore.set (g : GlobalStore) (s : GlobalSlot) (val : Val) : GlobalStore :=
  fun x => if x = s then some val else g x

/-- List element update helper. -/
def listUpdate {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: tl, 0, v => v :: tl
  | hd :: tl, n + 1, v => hd :: listUpdate tl n v

theorem listUpdate_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listUpdate xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ n => simp [listUpdate, ih]

theorem listUpdate_getElem?_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) : (listUpdate xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => cases hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ hi)

theorem lt_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  Nat.lt_of_not_ge fun hge => by
    have hnone : xs[i]? = none := List.getElem?_eq_none hge
    rw [hnone] at h; cases h

theorem listUpdate_getElem?_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) : (listUpdate xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m => exact ih n m (fun h => hne (congrArg Nat.succ h))

/-- Bind formal parameter names to evaluated argument values. -/
def bindParams : List Var → List Val → Option LocalEnv
  | [], [] => some LocalEnv.empty
  | p :: ps, v :: vs =>
    match bindParams ps vs with
    | some env => some (env.set p v)
    | none => none
  | _, _ => none

/-- Evaluate a list of argument variable names in `env`. -/
def evalArgs (env : LocalEnv) : List Var → Option (List Val)
  | [] => some []
  | v :: vs =>
    match env v, evalArgs env vs with
    | some val, some rest => some (val :: rest)
    | _, _ => none

/-! ### 4.1 Reference Heap Machine (All Allocations on Heap) -/

/-- State of the unoptimized reference heap machine. -/
structure RefState where
  heap    : List Obj
  globals : GlobalStore
  trace   : List Int

def RefState.empty : RefState :=
  { heap := [], globals := GlobalStore.empty, trace := [] }

def RefState.readObj (st : RefState) : Addr → Option Obj
  | .heap loc => st.heap[loc]?
  | .stack _ _ => none

def RefState.writeField (st : RefState) (a : Addr) (idx : FieldIdx) (v : Val) : Option RefState :=
  match a with
  | .heap loc =>
    match st.heap[loc]? with
    | some obj =>
      if idx < obj.length then
        some { st with heap := listUpdate st.heap loc (listUpdate obj idx v) }
      else none
    | none => none
  | .stack _ _ => none

/- Fuel-indexed big-step semantics for the reference heap machine. -/
mutual
  def evalRefStmt (prog : Program) : Nat → RefState → LocalEnv → Stmt → Option (RefState × LocalEnv)
    | 0, _, _, _ => none
    | _ + 1, st, env, .alloc dst _ initFields =>
      let loc := st.heap.length
      let obj := initFields.map Val.int
      some ({ st with heap := st.heap ++ [obj] }, env.set dst (.ptr (.heap loc)))
    | _ + 1, st, env, .assign dst src =>
      match env src with
      | some v => some (st, env.set dst v)
      | none => none
    | _ + 1, st, env, .loadField dst obj idx =>
      match env obj with
      | some (.ptr a) =>
        match st.readObj a with
        | some o =>
          match o[idx]? with
          | some fv => some (st, env.set dst fv)
          | none => none
        | none => none
      | _ => none
    | _ + 1, st, env, .storeField obj idx val =>
      match env obj, env val with
      | some (.ptr a), some v =>
        match st.writeField a idx v with
        | some st' => some (st', env)
        | none => none
      | _, _ => none
    | _ + 1, st, env, .storeGlobal slot val =>
      match env val with
      | some v => some ({ st with globals := st.globals.set slot v }, env)
      | none => none
    | _ + 1, st, env, .addInt dst lhs rhs =>
      match env lhs, env rhs with
      | some (.int a), some (.int b) => some (st, env.set dst (.int (a + b)))
      | _, _ => none
    | _ + 1, st, env, .observe src =>
      match env src with
      | some (.int z) => some ({ st with trace := st.trace ++ [z] }, env)
      | _ => none
    | fuel + 1, st, env, .call dst callee args =>
      match prog callee, evalArgs env args with
      | some fd, some argVals =>
        match bindParams fd.params argVals with
        | some calleeEnv =>
          match evalRefStmts prog fuel st calleeEnv fd.body with
          | some (st', calleeEnv') =>
            match calleeEnv' fd.retVar with
            | some rv => some (st', env.set dst rv)
            | none => none
          | none => none
        | none => none
      | _, _ => none

  def evalRefStmts (prog : Program) : Nat → RefState → LocalEnv → List Stmt → Option (RefState × LocalEnv)
    | 0, _, _, _ => none
    | _ + 1, st, env, [] => some (st, env)
    | fuel + 1, st, env, s :: ss =>
      match evalRefStmt prog fuel st env s with
      | some (st', env') => evalRefStmts prog fuel st' env' ss
      | none => none
end

/-- Top-level entry call on the reference heap machine. -/
def evalRefCall (prog : Program) (fuel : Nat) (st : RefState)
    (fid : FuncId) (argVals : List Val) : Option (RefState × Val) :=
  match prog fid with
  | some fd =>
    match bindParams fd.params argVals with
    | some env0 =>
      match evalRefStmts prog fuel st env0 fd.body with
      | some (st', env') =>
        match env' fd.retVar with
        | some rv => some (st', rv)
        | none => none
      | none => none
    | none => none
  | none => none

/-! ### 4.2 Promoted Stack+Heap Machine (Non-Escaping Allocations on Activation Stack) -/

/-- State of the stack-promoted machine:
    - `heap` holds only escaping allocations (`liveHeapCount := heap.length`).
    - `frames` is the activation stack indexed from bottom (`0`) to top (`frames.length - 1`),
      so stack addresses `Addr.stack depth slot` remain stable across nested calls and are
      reclaimed in O(1) via `frames.dropLast` when a frame returns.
    - `totalHeapAllocs` tracks cumulative heap allocations performed. -/
structure PromoState where
  heap            : List Obj
  frames          : List (List Obj)
  globals         : GlobalStore
  trace           : List Int
  totalHeapAllocs : Nat

def PromoState.empty : PromoState :=
  { heap := [], frames := [], globals := GlobalStore.empty, trace := [], totalHeapAllocs := 0 }

def PromoState.liveHeapCount (st : PromoState) : Nat :=
  st.heap.length

def PromoState.readObj (st : PromoState) : Addr → Option Obj
  | .heap loc => st.heap[loc]?
  | .stack d s =>
    match st.frames[d]? with
    | some frame => frame[s]?
    | none => none

def PromoState.writeField (st : PromoState) (a : Addr) (idx : FieldIdx) (v : Val) : Option PromoState :=
  match a with
  | .heap loc =>
    match st.heap[loc]? with
    | some obj =>
      if idx < obj.length then
        some { st with heap := listUpdate st.heap loc (listUpdate obj idx v) }
      else none
    | none => none
  | .stack d s =>
    match st.frames[d]? with
    | some frame =>
      match frame[s]? with
      | some obj =>
        if idx < obj.length then
          let frame' := listUpdate frame s (listUpdate obj idx v)
          some { st with frames := listUpdate st.frames d frame' }
        else none
      | none => none
    | none => none

/-- Allocate an object in the active top stack frame (depth `curDepth`). -/
def PromoState.allocStack (st : PromoState) (curDepth : Nat) (obj : Obj) : Option (PromoState × Addr) :=
  match st.frames[curDepth]? with
  | some frame =>
    let slot := frame.length
    let frames' := listUpdate st.frames curDepth (frame ++ [obj])
    some ({ st with frames := frames' }, .stack curDepth slot)
  | none => none

/-- Allocate an object on the heap. -/
def PromoState.allocHeap (st : PromoState) (obj : Obj) : PromoState × Addr :=
  let loc := st.heap.length
  ({ st with heap := st.heap ++ [obj], totalHeapAllocs := st.totalHeapAllocs + 1 }, .heap loc)

/-- Push a fresh empty activation frame on function entry. -/
def PromoState.pushFrame (st : PromoState) : PromoState :=
  { st with frames := st.frames ++ [[]] }

/-- Pop the top activation frame in O(1) on function return. -/
def PromoState.popFrame (st : PromoState) : PromoState :=
  { st with frames := st.frames.dropLast }

/- Fuel-indexed big-step semantics for the stack-promoted machine. -/
mutual
  def evalPromoStmt (prog : Program) (escMap : FnEscapeMap) (fid : FuncId) (curDepth : Nat) :
      Nat → PromoState → LocalEnv → Stmt → Option (PromoState × LocalEnv)
    | 0, _, _, _ => none
    | _ + 1, st, env, .alloc dst _ initFields =>
      let obj := initFields.map Val.int
      match choosePlacement escMap fid dst with
      | .stackFrame =>
        match st.allocStack curDepth obj with
        | some (st', a) => some (st', env.set dst (.ptr a))
        | none => none
      | .heapAlloc =>
        let (st', a) := st.allocHeap obj
        some (st', env.set dst (.ptr a))
    | _ + 1, st, env, .assign dst src =>
      match env src with
      | some v => some (st, env.set dst v)
      | none => none
    | _ + 1, st, env, .loadField dst obj idx =>
      match env obj with
      | some (.ptr a) =>
        match st.readObj a with
        | some o =>
          match o[idx]? with
          | some fv => some (st, env.set dst fv)
          | none => none
        | none => none
      | _ => none
    | _ + 1, st, env, .storeField obj idx val =>
      match env obj, env val with
      | some (.ptr a), some v =>
        match st.writeField a idx v with
        | some st' => some (st', env)
        | none => none
      | _, _ => none
    | _ + 1, st, env, .storeGlobal slot val =>
      match env val with
      | some v => some ({ st with globals := st.globals.set slot v }, env)
      | none => none
    | _ + 1, st, env, .addInt dst lhs rhs =>
      match env lhs, env rhs with
      | some (.int a), some (.int b) => some (st, env.set dst (.int (a + b)))
      | _, _ => none
    | _ + 1, st, env, .observe src =>
      match env src with
      | some (.int z) => some ({ st with trace := st.trace ++ [z] }, env)
      | _ => none
    | fuel + 1, st, env, .call dst callee args =>
      match prog callee, evalArgs env args with
      | some fd, some argVals =>
        match bindParams fd.params argVals with
        | some calleeEnv =>
          let stIn := st.pushFrame
          match evalPromoStmts prog escMap callee (curDepth + 1) fuel stIn calleeEnv fd.body with
          | some (stOut, calleeEnv') =>
            match calleeEnv' fd.retVar with
            | some rv => some (stOut.popFrame, env.set dst rv)
            | none => none
          | none => none
        | none => none
      | _, _ => none

  def evalPromoStmts (prog : Program) (escMap : FnEscapeMap) (fid : FuncId) (curDepth : Nat) :
      Nat → PromoState → LocalEnv → List Stmt → Option (PromoState × LocalEnv)
    | 0, _, _, _ => none
    | _ + 1, st, env, [] => some (st, env)
    | fuel + 1, st, env, s :: ss =>
      match evalPromoStmt prog escMap fid curDepth fuel st env s with
      | some (st', env') => evalPromoStmts prog escMap fid curDepth fuel st' env' ss
      | none => none
end

/-- Top-level entry call on the stack-promoted machine (pushes frame 0, executes, pops frame 0). -/
def evalPromoCall (prog : Program) (escMap : FnEscapeMap) (fuel : Nat) (st : PromoState)
    (fid : FuncId) (argVals : List Val) : Option (PromoState × Val) :=
  match prog fid with
  | some fd =>
    match bindParams fd.params argVals with
    | some env0 =>
      let d := st.frames.length
      let stIn := st.pushFrame
      match evalPromoStmts prog escMap fid d fuel stIn env0 fd.body with
      | some (stOut, env') =>
        match env' fd.retVar with
        | some rv => some (stOut.popFrame, rv)
        | none => none
      | none => none
    | none => none
  | none => none

/-! ## Section 5: Memory & Escape Invariants and Bisimulation Lemmas -/

/-- A value is stack-free iff it is not a stack pointer. -/
def valStackFree : Val → Prop
  | .int _            => True
  | .ptr (.heap _)    => True
  | .ptr (.stack _ _) => False

/-- An object is stack-free iff all its fields are stack-free. -/
def objStackFree (o : Obj) : Prop :=
  ∀ (i : Nat) (v : Val), o[i]? = some v → valStackFree v

/-- Memory stack-freeness: no heap object, stack object, or global slot stores a stack pointer. -/
def NoStackInMem (ps : PromoState) : Prop :=
  (∀ (h : Nat) (o : Obj), ps.heap[h]? = some o → objStackFree o) ∧
  (∀ (d : Nat) (fr : List Obj) (s : Nat) (o : Obj),
    ps.frames[d]? = some fr → fr[s]? = some o → objStackFree o) ∧
  (∀ g (v : Val), ps.globals g = some v → valStackFree v)

/-- Address validity at depth `curDepth` for a variable with escape level `e`:
    - Heap pointers are always allowed.
    - Stack pointers `(d, s)` must satisfy `d ≤ curDepth`, `e ≠ globalEscape`, and
      if `d = curDepth` (current frame) then `e ≤ argEscape` (stack-promotable). -/
def AllowedAt (e : EscapeLat) (curDepth : Nat) : Addr → Prop
  | .heap _ => True
  | .stack d _ => d ≤ curDepth ∧ e ≠ .globalEscape ∧ (d = curDepth → e.le .argEscape)

theorem allowedAt_antitone {e1 e2 : EscapeLat} {curDepth : Nat} {a : Addr}
    (hle : e1.le e2) (h : AllowedAt e2 curDepth a) : AllowedAt e1 curDepth a := by
  cases a with
  | heap _ => trivial
  | stack d s =>
    refine ⟨h.1, ?_, ?_⟩
    · intro hg
      rw [hg] at hle
      have htop : e2 = .globalEscape := EscapeLat.le_antisymm (EscapeLat.le_top e2) hle
      exact h.2.1 htop
    · intro hd
      exact EscapeLat.le_trans hle (h.2.2 hd)

/-- Parametric environment invariant for interprocedural frame safety:
    Every pointer `a` held in local `v` satisfies `AllowedAt (fnEsc v) curDepth a`, and if `a`
    belongs to a strictly older frame (`d < curDepth`) and `v` can reach `retEscape`, then
    the caller-supplied obligation `P a` holds. -/
def EnvInv (fnEsc : Var → EscapeLat) (curDepth : Nat) (P : Addr → Prop) (env : LocalEnv) : Prop :=
  ∀ v a, env v = some (.ptr a) →
    AllowedAt (fnEsc v) curDepth a ∧
    (∀ d s, a = .stack d s → d < curDepth → EscapeLat.retEscape.le (fnEsc v) → P a)

/-- Ghost address mapping from Reference Machine heap locations to Promoted Machine addresses. -/
abbrev AddrMap := Nat → Option Addr

/-- Value correspondence under `rm`. -/
def ValRel (rm : AddrMap) : Val → Val → Prop
  | .int z1, .int z2 => z1 = z2
  | .ptr (.heap loc), .ptr pa => rm loc = some pa
  | _, _ => False

/-- Object correspondence under `rm`. -/
def ObjRel (rm : AddrMap) (o1 o2 : Obj) : Prop :=
  o1.length = o2.length ∧ ∀ (i : Nat) v1 v2, o1[i]? = some v1 → o2[i]? = some v2 → ValRel rm v1 v2

/-- Environment correspondence under `rm`. -/
def EnvRel (rm : AddrMap) (e1 e2 : LocalEnv) : Prop :=
  ∀ v, match e1 v, e2 v with
    | none, none => True
    | some v1, some v2 => ValRel rm v1 v2
    | _, _ => False

/-- Address validity in `PromoState`. -/
def AddrValid (ps : PromoState) : Addr → Prop
  | .heap h => h < ps.heap.length
  | .stack d s => ∃ fr, ps.frames[d]? = some fr ∧ s < fr.length

/-- Full dual-world state bisimulation relation between `RefState` and `PromoState`. -/
structure StateRel (rm : AddrMap) (rs : RefState) (ps : PromoState) : Prop where
  trace_eq   : rs.trace = ps.trace
  no_stack   : NoStackInMem ps
  dom_bound  : ∀ loc pa, rm loc = some pa → loc < rs.heap.length ∧ AddrValid ps pa
  inj        : ∀ l1 l2 pa, rm l1 = some pa → rm l2 = some pa → l1 = l2
  mem_rel    : ∀ loc pa o1, rm loc = some pa → rs.heap[loc]? = some o1 →
                 ∃ o2, ps.readObj pa = some o2 ∧ ObjRel rm o1 o2
  globals_rel : ∀ g, match rs.globals g, ps.globals g with
    | none, none => True
    | some v1, some v2 => ValRel rm v1 v2
    | _, _ => False

/-- Extension ordering on ghost address maps. -/
def AddrMapExt (rm rm' : AddrMap) : Prop :=
  ∀ loc pa, rm loc = some pa → rm' loc = some pa

theorem valRel_mono {rm rm' : AddrMap} (hext : AddrMapExt rm rm') {v1 v2 : Val}
    (h : ValRel rm v1 v2) : ValRel rm' v1 v2 := by
  cases v1 with
  | int _ => cases v2 <;> exact h
  | ptr a1 =>
    cases a1 with
    | heap loc =>
      cases v2 with
      | int _ => exact h
      | ptr pa => exact hext loc pa h
    | stack _ _ => exact h

theorem objRel_mono {rm rm' : AddrMap} (hext : AddrMapExt rm rm') {o1 o2 : Obj}
    (h : ObjRel rm o1 o2) : ObjRel rm' o1 o2 :=
  ⟨h.1, fun i v1 v2 h1 h2 => valRel_mono hext (h.2 i v1 v2 h1 h2)⟩

theorem envRel_mono {rm rm' : AddrMap} (hext : AddrMapExt rm rm') {e1 e2 : LocalEnv}
    (h : EnvRel rm e1 e2) : EnvRel rm' e1 e2 := by
  intro v
  have hv := h v
  cases he1 : e1 v <;> cases he2 : e2 v <;> simp [he1, he2] at hv ⊢
  exact valRel_mono hext hv

theorem obj_map_int_stackFree (xs : List Int) : objStackFree (xs.map Val.int) := by
  intro i v hv
  simp only [List.getElem?_map] at hv
  cases h : xs[i]? with
  | none => simp [h] at hv
  | some z =>
    simp [h] at hv
    subst hv
    trivial

theorem objRel_map_int (rm : AddrMap) (xs : List Int) :
    ObjRel rm (xs.map Val.int) (xs.map Val.int) := by
  refine ⟨rfl, ?_⟩
  intro i v1 v2 h1 h2
  have heq : v1 = v2 := Option.some.inj (h1.symm.trans h2)
  subst heq
  simp only [List.getElem?_map] at h1
  cases h : xs[i]? with
  | none => simp [h] at h1
  | some z =>
    simp [h] at h1
    subst h1
    rfl

theorem listUpdate_obj_stackFree {o : Obj} {idx : Nat} {v : Val}
    (ho : objStackFree o) (hv : valStackFree v) : objStackFree (listUpdate o idx v) := by
  intro i w hw
  by_cases hi : i = idx
  · subst hi
    by_cases hlt : i < o.length
    · rw [listUpdate_getElem?_eq o i v hlt] at hw
      cases hw
      exact hv
    · have hlen : (listUpdate o i v).length = o.length := listUpdate_length o i v
      have hnone : (listUpdate o i v)[i]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hw
      cases hw
  · rw [listUpdate_getElem?_ne o idx i v hi] at hw
    exact ho i w hw

theorem listUpdate_objRel {rm : AddrMap} {o1 o2 : Obj} {idx : Nat} {v1 v2 : Val}
    (ho : ObjRel rm o1 o2) (hv : ValRel rm v1 v2) :
    ObjRel rm (listUpdate o1 idx v1) (listUpdate o2 idx v2) := by
  refine ⟨by rw [listUpdate_length, listUpdate_length, ho.1], ?_⟩
  intro i w1 w2 h1 h2
  by_cases hi : i = idx
  · subst hi
    by_cases hlt : i < o1.length
    · have hleno := ho.1
      have hlt2 : i < o2.length := by omega
      rw [listUpdate_getElem?_eq o1 i v1 hlt] at h1
      rw [listUpdate_getElem?_eq o2 i v2 hlt2] at h2
      cases h1; cases h2
      exact hv
    · have hnone : (listUpdate o1 i v1)[i]? = none :=
        List.getElem?_eq_none (by rw [listUpdate_length]; omega)
      rw [hnone] at h1
      cases h1
  · rw [listUpdate_getElem?_ne o1 idx i v1 hi] at h1
    rw [listUpdate_getElem?_ne o2 idx i v2 hi] at h2
    exact ho.2 i w1 w2 h1 h2

theorem getElem?_append_left {α : Type} (xs ys : List α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  rw [List.getElem?_append_left hi]

theorem getElem?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  simp

theorem dropLast_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl2 =>
      simp only [List.cons_append]
      rw [List.dropLast_cons_of_ne_nil (by simp)]
      exact congrArg (List.cons a) ih

theorem getElem?_dropLast_of_lt {α : Type} (xs : List α) (i : Nat) (hi : i + 1 < xs.length) :
    xs.dropLast[i]? = xs[i]? := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    cases tl with
    | nil => simp at hi
    | cons b tl2 =>
      simp only [List.dropLast_cons_of_ne_nil (by simp : b :: tl2 ≠ [])]
      cases i with
      | zero => rfl
      | succ n =>
        simp only [List.getElem?_cons_succ]
        exact ih n (by simp only [List.length_cons] at hi ⊢; omega)

/-! ### Auxiliary Lemmas for Call Arguments & Parameter Binding -/

theorem evalArgs_rel {rm : AddrMap} {e1 e2 : LocalEnv} (hrel : EnvRel rm e1 e2)
    (args : List Var) {vs1 : List Val} (h1 : evalArgs e1 args = some vs1) :
    ∃ vs2, evalArgs e2 args = some vs2 ∧ vs1.length = vs2.length ∧
      ∀ (i : Nat) v1 v2, vs1[i]? = some v1 → vs2[i]? = some v2 → ValRel rm v1 v2 := by
  induction args generalizing vs1 with
  | nil =>
    simp [evalArgs] at h1
    subst h1
    exact ⟨[], rfl, rfl, fun i _ _ h => by simp at h⟩
  | cons a rest ih =>
    simp only [evalArgs] at h1
    cases ha1 : e1 a with
    | none => simp [ha1] at h1
    | some va1 =>
      cases hrest1 : evalArgs e1 rest with
      | none => simp [ha1, hrest1] at h1
      | some vrest1 =>
        simp [ha1, hrest1] at h1
        subst h1
        have hva := hrel a
        rw [ha1] at hva
        cases ha2 : e2 a with
        | none => simp [ha2] at hva
        | some va2 =>
          simp [ha2] at hva
          rcases ih hrest1 with ⟨vrest2, hrest2, hlen, hvals⟩
          refine ⟨va2 :: vrest2, by simp [evalArgs, ha2, hrest2], by simp [hlen], ?_⟩
          intro i w1 w2 hw1 hw2
          cases i with
          | zero =>
            simp at hw1 hw2
            subst hw1; subst hw2
            exact hva
          | succ n =>
            simp at hw1 hw2
            exact hvals n w1 w2 hw1 hw2

theorem evalArgs_envInv {env : LocalEnv}
    (args : List Var) {vs : List Val} (h : evalArgs env args = some vs) :
    args.length = vs.length ∧
    ∀ (i : Nat) arg v, args[i]? = some arg → vs[i]? = some v → env arg = some v := by
  induction args generalizing vs with
  | nil =>
    simp [evalArgs] at h
    subst h
    exact ⟨rfl, fun i _ _ ha => by simp at ha⟩
  | cons a rest ih =>
    simp only [evalArgs] at h
    cases ha : env a with
    | none => simp [ha] at h
    | some va =>
      cases hr : evalArgs env rest with
      | none => simp [ha, hr] at h
      | some vr =>
        simp [ha, hr] at h
        subst h
        rcases ih hr with ⟨hlen, hget⟩
        refine ⟨by simp [hlen], ?_⟩
        intro i arg v harg hv
        cases i with
        | zero =>
          simp at harg hv
          subst harg; subst hv
          exact ha
        | succ n =>
          simp at harg hv
          exact hget n arg v harg hv

theorem bindParams_rel {rm : AddrMap} (params : List Var) {vs1 vs2 : List Val}
    (hlen : vs1.length = vs2.length)
    (hvals : ∀ (i : Nat) v1 v2, vs1[i]? = some v1 → vs2[i]? = some v2 → ValRel rm v1 v2)
    {e1 : LocalEnv} (h1 : bindParams params vs1 = some e1) :
    ∃ e2, bindParams params vs2 = some e2 ∧ EnvRel rm e1 e2 := by
  induction params generalizing vs1 vs2 e1 with
  | nil =>
    cases vs1 with
    | nil =>
      cases vs2 with
      | nil =>
        simp [bindParams] at h1
        subst h1
        exact ⟨LocalEnv.empty, rfl, fun _ => trivial⟩
      | cons _ _ => simp at hlen
    | cons _ _ => simp [bindParams] at h1
  | cons p ps ih =>
    cases vs1 with
    | nil => simp [bindParams] at h1
    | cons v1 vt1 =>
      cases vs2 with
      | nil => simp at hlen
      | cons v2 vt2 =>
        simp only [bindParams] at h1
        cases hb1 : bindParams ps vt1 with
        | none => simp [hb1] at h1
        | some e1' =>
          simp [hb1] at h1
          subst h1
          have hlen' : vt1.length = vt2.length := by simp at hlen; omega
          have hvals' : ∀ (i : Nat) w1 w2, vt1[i]? = some w1 → vt2[i]? = some w2 → ValRel rm w1 w2 :=
            fun i w1 w2 hw1 hw2 => hvals (i + 1) w1 w2 hw1 hw2
          rcases ih hlen' hvals' hb1 with ⟨e2', hb2, hrel'⟩
          refine ⟨e2'.set p v2, by simp [bindParams, hb2], ?_⟩
          intro x
          by_cases hx : x = p
          · subst hx
            simp [LocalEnv.set]
            exact hvals 0 v1 v2 rfl rfl
          · simp [LocalEnv.set, hx]
            exact hrel' x

theorem callArgsEscapeValid_at {fnEsc : Var → EscapeLat} {s : FuncSummary} {dst : Var}
    {base : Nat} {args : List Var} (h : CallArgsEscapeValid fnEsc s dst base args) :
    ∀ k arg, args[k]? = some arg →
      (callArgEffect (s.paramAt (base + k)) (fnEsc dst)).le (fnEsc arg) := by
  induction args generalizing base with
  | nil => intro k _ hk; simp at hk
  | cons a rest ih =>
    intro k arg hk
    cases k with
    | zero =>
      simp at hk
      subst hk
      simpa using h.1
    | succ m =>
      simp at hk
      have hrec := ih h.2 m arg hk
      have heq : base + 1 + m = base + (m + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem paramsSummaryValid_at {fnEsc : Var → EscapeLat} {s : FuncSummary}
    {base : Nat} {ps : List Var} (h : ParamsSummaryValid fnEsc s base ps) :
    ∀ k p, ps[k]? = some p → (fnEsc p).le (s.paramAt (base + k)) := by
  induction ps generalizing base with
  | nil => intro k _ hk; simp at hk
  | cons p rest ih =>
    intro k q hk
    cases k with
    | zero =>
      simp at hk
      subst hk
      simpa using h.1
    | succ m =>
      simp at hk
      have hrec := ih h.2 m q hk
      have heq : base + 1 + m = base + (m + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem bindParams_envInv
    {callerEsc calleeEsc : Var → EscapeLat} {calleeSumm : FuncSummary}
    {curDepth : Nat} {dst : Var} {Pcaller : Addr → Prop}
    {callerEnv : LocalEnv}
    (hcallerInv : EnvInv callerEsc curDepth Pcaller callerEnv)
    (hparamsValid : ParamsSummaryValid calleeEsc calleeSumm 0 params)
    (hcallValid : CallArgsEscapeValid callerEsc calleeSumm dst 0 args)
    {vs : List Val} (heval : evalArgs callerEnv args = some vs)
    {calleeEnv : LocalEnv} (hbind : bindParams params vs = some calleeEnv) :
    EnvInv calleeEsc (curDepth + 1)
      (fun a => AllowedAt (callerEsc dst) curDepth a ∧
                (∀ d s, a = .stack d s → d < curDepth →
                  EscapeLat.retEscape.le (callerEsc dst) → Pcaller a))
      calleeEnv := by
  have hargsInfo := evalArgs_envInv args heval
  have haux : ∀ (base : Nat) (ps : List Var) (vals : List Val) (env : LocalEnv),
      ParamsSummaryValid calleeEsc calleeSumm base ps →
      (∀ k v, vals[k]? = some v →
        ∃ arg, args[base + k]? = some arg ∧ callerEnv arg = some v) →
      bindParams ps vals = some env →
      EnvInv calleeEsc (curDepth + 1)
        (fun a => AllowedAt (callerEsc dst) curDepth a ∧
                  (∀ d s, a = .stack d s → d < curDepth →
                    EscapeLat.retEscape.le (callerEsc dst) → Pcaller a))
        env := by
    intro base ps
    induction ps generalizing base with
    | nil =>
      intro vals env _ _ hb
      cases vals with
      | nil =>
        simp [bindParams] at hb
        subst hb
        intro v a hv; simp [LocalEnv.empty] at hv
      | cons _ _ => simp [bindParams] at hb
    | cons p ps' ih =>
      intro vals env hpv hvals hb
      cases vals with
      | nil => simp [bindParams] at hb
      | cons v vt =>
        simp only [bindParams] at hb
        cases hb' : bindParams ps' vt with
        | none => simp [hb'] at hb
        | some env' =>
          simp [hb'] at hb
          subst hb
          have hvals' : ∀ k w, vt[k]? = some w →
              ∃ arg, args[base + 1 + k]? = some arg ∧ callerEnv arg = some w := by
            intro k w hw
            have hstep := hvals (k + 1) w hw
            have heq : base + (k + 1) = base + 1 + k := by omega
            rw [heq] at hstep
            exact hstep
          have hinv' := ih (base + 1) vt env' hpv.2 hvals' hb'
          intro x a hx
          by_cases hxp : x = p
          · subst hxp
            simp [LocalEnv.set] at hx
            subst hx
            rcases hvals 0 (.ptr a) rfl with ⟨arg, hargIdx, hargVal⟩
            have hcallerA := hcallerInv arg a hargVal
            have hparamLe : (calleeEsc x).le (calleeSumm.paramAt base) := hpv.1
            have hcallLe : (callArgEffect (calleeSumm.paramAt base) (callerEsc dst)).le
                (callerEsc arg) := by
              have h0 := callArgsEscapeValid_at hcallValid (base + 0) arg hargIdx
              simpa using h0
            constructor
            · cases a with
              | heap _ => trivial
              | stack d s =>
                have hA := hcallerA.1
                have hA1 : d ≤ curDepth := hA.1
                refine ⟨by omega, ?_, ?_⟩
                · intro hglob
                  rw [hglob] at hparamLe
                  have hsGlob : calleeSumm.paramAt base = .globalEscape :=
                    EscapeLat.le_antisymm (EscapeLat.le_top _) hparamLe
                  rw [hsGlob, callArgEffect_global_of_global] at hcallLe
                  have hargGlob : callerEsc arg = .globalEscape :=
                    EscapeLat.le_antisymm (EscapeLat.le_top _) hcallLe
                  exact hA.2.1 hargGlob
                · intro hd
                  omega
            · intro d s ha _ hret
              subst ha
              have hretSumm : EscapeLat.retEscape.le (calleeSumm.paramAt base) :=
                EscapeLat.le_trans hret hparamLe
              have hdstLeEff : (callerEsc dst).le
                  (callArgEffect (calleeSumm.paramAt base) (callerEsc dst)) :=
                dst_le_callArgEffect_of_ret_le hretSumm
              have hdstLeArg : (callerEsc dst).le (callerEsc arg) :=
                EscapeLat.le_trans hdstLeEff hcallLe
              refine ⟨allowedAt_antitone hdstLeArg hcallerA.1, ?_⟩
              intro d' s' ha' hd' hdstRet
              cases ha'
              exact hcallerA.2 d s rfl hd' (EscapeLat.le_trans hdstRet hdstLeArg)
          · simp [LocalEnv.set, hxp] at hx
            exact hinv' x a hx
  exact haux 0 params vs calleeEnv hparamsValid
    (fun k v hv => by
      have hklt : k < vs.length := lt_of_getElem?_eq_some hv
      have hkargs : k < args.length := by omega
      cases harg : args[k]? with
      | none =>
        have hnone := List.getElem?_eq_none_iff.mp harg
        omega
      | some arg =>
        exact ⟨arg, by simpa using harg, hargsInfo.2 k arg v harg hv⟩)
    hbind

/-! ## Section 6: Single-Step & Multi-Step Interprocedural Bisimulation -/

/-- Restricting the ghost address map when popping stack frame `popDepth`. -/
def dropFrameMap (rm : AddrMap) (popDepth : Nat) : AddrMap :=
  fun loc =>
    match rm loc with
    | some (.stack d s) => if d = popDepth then none else some (.stack d s)
    | other => other

theorem dropFrameMap_eq_of_ne {rm : AddrMap} {popDepth loc : Nat} {a : Addr}
    (h : rm loc = some a) (hne : ∀ s, a ≠ .stack popDepth s) :
    dropFrameMap rm popDepth loc = some a := by
  simp only [dropFrameMap, h]
  cases a with
  | heap _ => rfl
  | stack d s =>
    by_cases hd : d = popDepth
    · subst hd; exact False.elim (hne s rfl)
    · simp [hd]

theorem valRel_dropFrame {rm : AddrMap} {popDepth : Nat} {v1 v2 : Val}
    (hrel : ValRel rm v1 v2) (hne : ∀ s, v2 ≠ .ptr (.stack popDepth s)) :
    ValRel (dropFrameMap rm popDepth) v1 v2 := by
  cases v1 with
  | int _ => cases v2 <;> exact hrel
  | ptr a1 =>
    cases a1 with
    | heap loc =>
      cases v2 with
      | int _ => exact hrel
      | ptr pa =>
        exact dropFrameMap_eq_of_ne hrel (fun s heq => hne s (congrArg Val.ptr heq))
    | stack _ _ => exact hrel

theorem objRel_dropFrame {rm : AddrMap} {popDepth : Nat} {o1 o2 : Obj}
    (hrel : ObjRel rm o1 o2) (hsf : objStackFree o2) :
    ObjRel (dropFrameMap rm popDepth) o1 o2 := by
  refine ⟨hrel.1, ?_⟩
  intro i v1 v2 h1 h2
  have hvsf := hsf i v2 h2
  refine valRel_dropFrame (hrel.2 i v1 v2 h1 h2) ?_
  intro s heq
  rw [heq] at hvsf
  exact hvsf

/- Master Interprocedural Bisimulation & Frame-Safety Theorem (mutual induction on fuel).
   For any valid interprocedural escape solution `(escMap, summ)`:
   - If the reference heap machine succeeds in `fuel` steps, then the stack-promoted machine
     succeeds with an extended ghost map `rm'`, preserving `StateRel`, `EnvRel`, `EnvInv`,
     exact `frames.length`, and exact `heap.length` / `totalHeapAllocs` conservation for
     non-escaping programs. -/
mutual
  theorem bisim_stmt
      (prog : Program) (escMap : FnEscapeMap) (summ : SummaryEnv)
      (hprogValid : ProgramEscapeValid prog escMap summ)
      (fid : FuncId) (curDepth : Nat) (P : Addr → Prop) :
      ∀ (fuel : Nat) (rm : AddrMap) (rs : RefState) (ps : PromoState)
        (e1 e2 : LocalEnv) (s : Stmt) (rs' : RefState) (e1' : LocalEnv),
        StateRel rm rs ps →
        EnvRel rm e1 e2 →
        EnvInv (escMap fid) curDepth P e2 →
        ps.frames.length = curDepth + 1 →
        StmtEscapeValid (escMap fid) summ s →
        evalRefStmt prog fuel rs e1 s = some (rs', e1') →
        ∃ rm' ps' e2',
          evalPromoStmt prog escMap fid curDepth fuel ps e2 s = some (ps', e2') ∧
          StateRel rm' rs' ps' ∧
          EnvRel rm' e1' e2' ∧
          EnvInv (escMap fid) curDepth P e2' ∧
          ps'.frames.length = curDepth + 1 ∧
          (∀ loc a, rm loc = some a →
            (∀ d s, a = .stack d s → d ≤ curDepth) → rm' loc = some a) ∧
          (ProgramAllNonEscaping prog escMap → StmtsAllNonEscaping (escMap fid) [s] →
            ps'.heap.length = ps.heap.length ∧ ps'.totalHeapAllocs = ps.totalHeapAllocs)
    | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, href => by
      simp [evalRefStmt] at href
    | fuel + 1, rm, rs, ps, e1, e2, .alloc dst site initFields, rs', e1',
      hsrel, herel, heinv, hflen, _, href => by
      simp only [evalRefStmt] at href
      cases href
      let obj := initFields.map Val.int
      have hsfObj : objStackFree obj := obj_map_int_stackFree initFields
      cases hplace : choosePlacement escMap fid dst with
      | stackFrame =>
        have hcan : (escMap fid dst).canStackPromote = true := by
          unfold choosePlacement at hplace
          cases hc : (escMap fid dst).canStackPromote <;> simp [hc] at hplace ⊢
        have hleArg : (escMap fid dst).le .argEscape :=
          (EscapeLat.canStackPromote_iff_le_argEscape _).mp hcan
        have hcurLt : curDepth < ps.frames.length := by omega
        cases hfr : ps.frames[curDepth]? with
        | none =>
          have hnone := List.getElem?_eq_none_iff.mp hfr
          omega
        | some frame =>
          let slot := frame.length
          let ps' : PromoState :=
            { ps with frames := listUpdate ps.frames curDepth (frame ++ [obj]) }
          let rm' : AddrMap := fun loc =>
            if loc = rs.heap.length then some (.stack curDepth slot) else rm loc
          have hext : AddrMapExt rm rm' := by
            intro loc pa hloc
            have hlt := (hsrel.dom_bound loc pa hloc).1
            have hne : loc ≠ rs.heap.length := by omega
            simp [rm', hne, hloc]
          refine ⟨rm', ps', e2.set dst (.ptr (.stack curDepth slot)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [evalPromoStmt, hplace, PromoState.allocStack, hfr, ps', obj, slot]
          · constructor
            · exact hsrel.trace_eq
            · refine ⟨hsrel.no_stack.1, ?_, hsrel.no_stack.2.2⟩
              intro d fr s' o hd hs'
              by_cases hdc : d = curDepth
              · subst hdc
                rw [listUpdate_getElem?_eq ps.frames d (frame ++ [obj]) hcurLt] at hd
                cases hd
                by_cases hlt : s' < frame.length
                · rw [getElem?_append_left frame [obj] s' hlt] at hs'
                  exact hsrel.no_stack.2.1 d frame s' o hfr hs'
                · by_cases heq : s' = frame.length
                  · subst heq
                    rw [getElem?_append_singleton frame obj] at hs'
                    cases hs'
                    exact hsfObj
                  · have hnone : (frame ++ [obj])[s']? = none :=
                      List.getElem?_eq_none (by simp; omega)
                    rw [hnone] at hs'; cases hs'
              · rw [listUpdate_getElem?_ne ps.frames curDepth d (frame ++ [obj]) hdc] at hd
                exact hsrel.no_stack.2.1 d fr s' o hd hs'
            · intro loc pa hloc
              by_cases hl : loc = rs.heap.length
              · subst hl
                simp [rm'] at hloc
                subst hloc
                refine ⟨by simp, ?_⟩
                refine ⟨frame ++ [obj],
                  listUpdate_getElem?_eq ps.frames curDepth (frame ++ [obj]) hcurLt,
                  by simp [slot]⟩
              · simp [rm', hl] at hloc
                rcases hsrel.dom_bound loc pa hloc with ⟨hlt, hval⟩
                refine ⟨by simp; omega, ?_⟩
                cases pa with
                | heap h => exact hval
                | stack d s' =>
                  rcases hval with ⟨fr, hfrd, hslt⟩
                  by_cases hdc : d = curDepth
                  · subst hdc
                    rw [hfr] at hfrd; cases hfrd
                    exact ⟨frame ++ [obj],
                      listUpdate_getElem?_eq ps.frames d (frame ++ [obj]) hcurLt,
                      by simp; omega⟩
                  · exact ⟨fr,
                      by rw [listUpdate_getElem?_ne ps.frames curDepth d (frame ++ [obj]) hdc]; exact hfrd,
                      hslt⟩
            · intro l1 l2 pa h1 h2
              by_cases hl1 : l1 = rs.heap.length <;> by_cases hl2 : l2 = rs.heap.length
              · omega
              · subst hl1
                simp [rm'] at h1
                subst h1
                simp [rm', hl2] at h2
                rcases (hsrel.dom_bound l2 _ h2).2 with ⟨fr, hfrd, hslt⟩
                rw [hfr] at hfrd; cases hfrd
                omega
              · subst hl2
                simp [rm'] at h2
                subst h2
                simp [rm', hl1] at h1
                rcases (hsrel.dom_bound l1 _ h1).2 with ⟨fr, hfrd, hslt⟩
                rw [hfr] at hfrd; cases hfrd
                omega
              · simp [rm', hl1] at h1
                simp [rm', hl2] at h2
                exact hsrel.inj l1 l2 pa h1 h2
            · intro loc pa o1 hloc ho1
              by_cases hl : loc = rs.heap.length
              · subst hl
                simp [rm'] at hloc
                subst hloc
                rw [getElem?_append_singleton] at ho1
                cases ho1
                refine ⟨obj, ?_, objRel_map_int rm' initFields⟩
                simp [PromoState.readObj, ps',
                  listUpdate_getElem?_eq ps.frames curDepth (frame ++ [obj]) hcurLt, slot]
              · simp [rm', hl] at hloc
                have hlt := (hsrel.dom_bound loc pa hloc).1
                rw [getElem?_append_left rs.heap [obj] loc hlt] at ho1
                rcases hsrel.mem_rel loc pa o1 hloc ho1 with ⟨o2, hread, horel⟩
                refine ⟨o2, ?_, objRel_mono hext horel⟩
                cases pa with
                | heap h => exact hread
                | stack d s' =>
                  simp only [PromoState.readObj, ps']
                  by_cases hdc : d = curDepth
                  · subst hdc
                    rw [listUpdate_getElem?_eq ps.frames d (frame ++ [obj]) hcurLt]
                    simp only [PromoState.readObj, hfr] at hread
                    have hslt : s' < frame.length := lt_of_getElem?_eq_some hread
                    simp only [getElem?_append_left frame [obj] s' hslt]
                    exact hread
                  · rw [listUpdate_getElem?_ne ps.frames curDepth d (frame ++ [obj]) hdc]
                    exact hread
            · intro g
              have hg := hsrel.globals_rel g
              cases hg1 : rs.globals g <;> cases hg2 : ps.globals g <;> simp [hg1, hg2] at hg ⊢
              exact valRel_mono hext hg
          · intro v
            by_cases hv : v = dst
            · subst hv
              simp [LocalEnv.set, ValRel, rm']
            · simp [LocalEnv.set, hv]
              exact envRel_mono hext herel v
          · intro v a hv
            by_cases hvd : v = dst
            · subst hvd
              simp [LocalEnv.set] at hv
              subst hv
              refine ⟨⟨Nat.le_refl _, EscapeLat.not_global_of_canStackPromote hcan,
                fun _ => hleArg⟩, ?_⟩
              intro d s ha hd _
              cases ha
              omega
            · simp [LocalEnv.set, hvd] at hv
              exact heinv v a hv
          · simp [ps', listUpdate_length, hflen]
          · intro loc a hloc _
            exact hext loc a hloc
          · intro _ _
            exact ⟨rfl, rfl⟩
      | heapAlloc =>
        have hnotCan : (escMap fid dst).canStackPromote = false := by
          unfold choosePlacement at hplace
          cases hc : (escMap fid dst).canStackPromote <;> simp [hc] at hplace ⊢
        let hloc := ps.heap.length
        let ps' : PromoState :=
          { ps with heap := ps.heap ++ [obj], totalHeapAllocs := ps.totalHeapAllocs + 1 }
        let rm' : AddrMap := fun loc =>
          if loc = rs.heap.length then some (.heap hloc) else rm loc
        have hext : AddrMapExt rm rm' := by
          intro loc pa hloc'
          have hlt := (hsrel.dom_bound loc pa hloc').1
          have hne : loc ≠ rs.heap.length := by omega
          simp [rm', hne, hloc']
        refine ⟨rm', ps', e2.set dst (.ptr (.heap hloc)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [evalPromoStmt, hplace, PromoState.allocHeap, ps', hloc, obj]
        · constructor
          · exact hsrel.trace_eq
          · refine ⟨?_, hsrel.no_stack.2.1, hsrel.no_stack.2.2⟩
            intro h o hh
            by_cases hlt : h < ps.heap.length
            · rw [getElem?_append_left ps.heap [obj] h hlt] at hh
              exact hsrel.no_stack.1 h o hh
            · by_cases heq : h = ps.heap.length
              · subst heq
                rw [getElem?_append_singleton] at hh
                cases hh
                exact hsfObj
              · have hnone : (ps.heap ++ [obj])[h]? = none :=
                  List.getElem?_eq_none (by simp; omega)
                rw [hnone] at hh; cases hh
          · intro loc pa hloc'
            by_cases hl : loc = rs.heap.length
            · subst hl
              simp [rm'] at hloc'
              subst hloc'
              exact ⟨by simp, by simp [AddrValid, ps', hloc]⟩
            · simp [rm', hl] at hloc'
              rcases hsrel.dom_bound loc pa hloc' with ⟨hlt, hval⟩
              refine ⟨by simp; omega, ?_⟩
              cases pa with
              | heap h => simp [AddrValid, ps'] at hval ⊢; omega
              | stack d s' => exact hval
          · intro l1 l2 pa h1 h2
            by_cases hl1 : l1 = rs.heap.length <;> by_cases hl2 : l2 = rs.heap.length
            · omega
            · subst hl1
              simp [rm'] at h1; subst h1
              simp [rm', hl2] at h2
              have hlt := (hsrel.dom_bound l2 _ h2).2
              simp [AddrValid, hloc] at hlt
            · subst hl2
              simp [rm'] at h2; subst h2
              simp [rm', hl1] at h1
              have hlt := (hsrel.dom_bound l1 _ h1).2
              simp [AddrValid, hloc] at hlt
            · simp [rm', hl1] at h1
              simp [rm', hl2] at h2
              exact hsrel.inj l1 l2 pa h1 h2
          · intro loc pa o1 hloc' ho1
            by_cases hl : loc = rs.heap.length
            · subst hl
              simp [rm'] at hloc'; subst hloc'
              rw [getElem?_append_singleton] at ho1; cases ho1
              refine ⟨obj, ?_, objRel_map_int rm' initFields⟩
              simp [PromoState.readObj, ps', hloc]
            · simp [rm', hl] at hloc'
              have hlt := (hsrel.dom_bound loc pa hloc').1
              rw [getElem?_append_left rs.heap [obj] loc hlt] at ho1
              rcases hsrel.mem_rel loc pa o1 hloc' ho1 with ⟨o2, hread, horel⟩
              refine ⟨o2, ?_, objRel_mono hext horel⟩
              cases pa with
              | heap h =>
                have hhlt := (hsrel.dom_bound loc (.heap h) hloc').2
                simp only [PromoState.readObj, ps'] at hread ⊢
                rw [getElem?_append_left ps.heap [obj] h hhlt]
                exact hread
              | stack d s' => exact hread
          · intro g
            have hg := hsrel.globals_rel g
            cases hg1 : rs.globals g <;> cases hg2 : ps.globals g <;> simp [hg1, hg2] at hg ⊢
            exact valRel_mono hext hg
        · intro v
          by_cases hv : v = dst
          · subst hv
            simp [LocalEnv.set, ValRel, rm']
          · simp [LocalEnv.set, hv]
            exact envRel_mono hext herel v
        · intro v a hv
          by_cases hvd : v = dst
          · subst hvd
            simp [LocalEnv.set] at hv
            subst hv
            exact ⟨trivial, fun _ _ hc _ _ => by cases hc⟩
          · simp [LocalEnv.set, hvd] at hv
            exact heinv v a hv
        · exact hflen
        · intro loc a hloc' _
          exact hext loc a hloc'
        · intro _ hne
          have hcan : (escMap fid dst).canStackPromote = true := hne.1
          rw [hnotCan] at hcan
          cases hcan
    | fuel + 1, rm, rs, ps, e1, e2, .assign dst src, rs', e1',
      hsrel, herel, heinv, hflen, hvalid, href => by
      simp only [evalRefStmt] at href
      cases hs1 : e1 src with
      | none => simp [hs1] at href
      | some v1 =>
        simp [hs1] at href
        rcases href with ⟨rfl, rfl⟩
        have hsrc := herel src
        rw [hs1] at hsrc
        cases hs2 : e2 src with
        | none => simp [hs2] at hsrc
        | some v2 =>
          simp [hs2] at hsrc
          refine ⟨rm, ps, e2.set dst v2, by simp [evalPromoStmt, hs2], hsrel, ?_, ?_, hflen,
            fun _ _ h _ => h, fun _ _ => ⟨rfl, rfl⟩⟩
          · intro v
            by_cases hv : v = dst
            · subst hv; simp [LocalEnv.set, hsrc]
            · simp [LocalEnv.set, hv]; exact herel v
          · intro v a hv
            by_cases hvd : v = dst
            · subst hvd
              simp [LocalEnv.set] at hv
              subst hv
              have hsrcInv := heinv src a hs2
              exact ⟨allowedAt_antitone hvalid hsrcInv.1,
                fun d s ha hd hret => hsrcInv.2 d s ha hd (EscapeLat.le_trans hret hvalid)⟩
            · simp [LocalEnv.set, hvd] at hv
              exact heinv v a hv
    | fuel + 1, rm, rs, ps, e1, e2, .loadField dst obj idx, rs', e1',
      hsrel, herel, heinv, hflen, _, href => by
      simp only [evalRefStmt] at href
      cases hobj1 : e1 obj with
      | none => simp [hobj1] at href
      | some vobj1 =>
        cases vobj1 with
        | int _ => simp [hobj1] at href
        | ptr a1 =>
          cases a1 with
          | stack _ _ => simp [hobj1, RefState.readObj] at href
          | heap loc =>
            simp only [hobj1, RefState.readObj] at href
            cases ho1 : rs.heap[loc]? with
            | none => simp [ho1] at href
            | some o1 =>
              simp only [ho1] at href
              cases hf1 : o1[idx]? with
              | none => simp [hf1] at href
              | some fv1 =>
                simp [hf1] at href
                rcases href with ⟨rfl, rfl⟩
                have hobjRel := herel obj
                rw [hobj1] at hobjRel
                cases hobj2 : e2 obj with
                | none => simp [hobj2] at hobjRel
                | some vobj2 =>
                  cases vobj2 with
                  | int _ => simp [hobj2, ValRel] at hobjRel
                  | ptr pa =>
                    simp only [hobj2, ValRel] at hobjRel
                    rcases hsrel.mem_rel loc pa o1 hobjRel ho1 with ⟨o2, hread2, horel⟩
                    have hidxLt : idx < o1.length := lt_of_getElem?_eq_some hf1
                    have hleno : o1.length = o2.length := horel.1
                    have hidxLt2 : idx < o2.length := by rw [← hleno]; exact hidxLt
                    cases hf2 : o2[idx]? with
                    | none =>
                      have hnone : o2.length ≤ idx := List.getElem?_eq_none_iff.mp hf2
                      exact False.elim (Nat.not_le_of_lt hidxLt2 hnone)
                    | some fv2 =>
                      have hfvRel := horel.2 idx fv1 fv2 hf1 hf2
                      have hfvSf : valStackFree fv2 := by
                        cases pa with
                        | heap h =>
                          simp only [PromoState.readObj] at hread2
                          exact hsrel.no_stack.1 h o2 hread2 idx fv2 hf2
                        | stack d s =>
                          simp only [PromoState.readObj] at hread2
                          cases hfr : ps.frames[d]? with
                          | none => simp [hfr] at hread2
                          | some fr =>
                            simp [hfr] at hread2
                            exact hsrel.no_stack.2.1 d fr s o2 hfr hread2 idx fv2 hf2
                      refine ⟨rm, ps, e2.set dst fv2,
                        by simp [evalPromoStmt, hobj2, hread2, hf2], hsrel, ?_, ?_, hflen,
                        fun _ _ h _ => h, fun _ _ => ⟨rfl, rfl⟩⟩
                      · intro v
                        by_cases hv : v = dst
                        · subst hv; simp [LocalEnv.set, hfvRel]
                        · simp [LocalEnv.set, hv]; exact herel v
                      · intro v a hv
                        by_cases hvd : v = dst
                        · subst hvd
                          simp [LocalEnv.set] at hv
                          subst hv
                          cases a with
                          | heap _ => exact ⟨trivial, fun _ _ hc _ _ => by cases hc⟩
                          | stack _ _ => exact False.elim hfvSf
                        · simp [LocalEnv.set, hvd] at hv
                          exact heinv v a hv
    | fuel + 1, rm, rs, ps, e1, e2, .storeField obj idx val, rs', e1',
      hsrel, herel, heinv, hflen, hvalid, href => by
      simp only [evalRefStmt] at href
      cases hobj1 : e1 obj with
      | none => simp [hobj1] at href
      | some vobj1 =>
        cases vobj1 with
        | int _ => simp [hobj1] at href
        | ptr a1 =>
          cases hval1 : e1 val with
          | none => simp [hobj1, hval1] at href
          | some vv1 =>
            simp only [hobj1, hval1] at href
            cases a1 with
            | stack _ _ => simp [RefState.writeField] at href
            | heap loc =>
              simp only [RefState.writeField] at href
              cases ho1 : rs.heap[loc]? with
              | none => simp [ho1] at href
              | some o1 =>
                simp only [ho1] at href
                by_cases hidx : idx < o1.length
                · simp [hidx] at href
                  rcases href with ⟨rfl, rfl⟩
                  have hobjRel := herel obj
                  rw [hobj1] at hobjRel
                  cases hobj2 : e2 obj with
                  | none => simp [hobj2] at hobjRel
                  | some vobj2 =>
                    cases vobj2 with
                    | int _ => simp [hobj2, ValRel] at hobjRel
                    | ptr pa =>
                      simp only [hobj2, ValRel] at hobjRel
                      have hvalRel := herel val
                      rw [hval1] at hvalRel
                      cases hval2 : e2 val with
                      | none => simp [hval2] at hvalRel
                      | some vv2 =>
                        simp only [hval2] at hvalRel
                        have hvv2Sf : valStackFree vv2 := by
                          cases vv2 with
                          | int _ => trivial
                          | ptr a =>
                            cases a with
                            | heap _ => trivial
                            | stack d s =>
                              have hinvVal := (heinv val (.stack d s) hval2).1
                              exact False.elim (hinvVal.2.1 hvalid)
                        rcases hsrel.mem_rel loc pa o1 hobjRel ho1 with ⟨o2, hread2, horel⟩
                        have hleno : o1.length = o2.length := horel.1
                        have hidx2 : idx < o2.length := by rw [← hleno]; exact hidx
                        cases pa with
                        | heap h =>
                          simp only [PromoState.readObj] at hread2
                          let ps' : PromoState :=
                            { ps with heap := listUpdate ps.heap h (listUpdate o2 idx vv2) }
                          have hwrite2 : ps.writeField (.heap h) idx vv2 = some ps' := by
                            simp [PromoState.writeField, hread2, hidx2, ps']
                          refine ⟨rm, ps', e2,
                            by simp [evalPromoStmt, hobj2, hval2, hwrite2], ?_, herel, heinv,
                            hflen, fun _ _ h' _ => h', fun _ _ => ⟨listUpdate_length _ _ _, rfl⟩⟩
                          · constructor
                            · exact hsrel.trace_eq
                            · refine ⟨?_, hsrel.no_stack.2.1, hsrel.no_stack.2.2⟩
                              intro h' o' hh'
                              by_cases hh : h' = h
                              · subst hh
                                have hhlt : h' < ps.heap.length :=
                                  (hsrel.dom_bound loc (.heap h') hobjRel).2
                                rw [listUpdate_getElem?_eq ps.heap h' _ hhlt] at hh'
                                cases hh'
                                exact listUpdate_obj_stackFree (hsrel.no_stack.1 h' o2 hread2) hvv2Sf
                              · rw [listUpdate_getElem?_ne ps.heap h h' _ hh] at hh'
                                exact hsrel.no_stack.1 h' o' hh'
                            · intro l' pa' hl'
                              rcases hsrel.dom_bound l' pa' hl' with ⟨hlt, hval'⟩
                              refine ⟨by rw [listUpdate_length]; exact hlt, ?_⟩
                              cases pa' with
                              | heap h' =>
                                simp only [AddrValid, ps'] at hval' ⊢
                                rw [listUpdate_length]; exact hval'
                              | stack d' s' => exact hval'
                            · exact hsrel.inj
                            · intro l' pa' o1' hl' ho1'
                              by_cases hll : l' = loc
                              · subst hll
                                have hpaeq : pa' = .heap h := Option.some.inj (hl'.symm.trans hobjRel)
                                subst hpaeq
                                have hlt : l' < rs.heap.length := (hsrel.dom_bound l' (.heap h) hl').1
                                rw [listUpdate_getElem?_eq rs.heap l' _ hlt] at ho1'
                                cases ho1'
                                have hhlt : h < ps.heap.length := (hsrel.dom_bound l' (.heap h) hl').2
                                refine ⟨listUpdate o2 idx vv2, ?_,
                                  listUpdate_objRel horel hvalRel⟩
                                simp [PromoState.readObj, ps',
                                  listUpdate_getElem?_eq ps.heap h _ hhlt]
                              · rw [listUpdate_getElem?_ne rs.heap loc l' _ hll] at ho1'
                                rcases hsrel.mem_rel l' pa' o1' hl' ho1' with ⟨o2', hread', horel'⟩
                                refine ⟨o2', ?_, horel'⟩
                                cases pa' with
                                | heap h' =>
                                  have hne : h' ≠ h := fun heq => by
                                    subst heq
                                    exact hll (hsrel.inj l' loc (.heap h') hl' hobjRel)
                                  simp only [PromoState.readObj, ps']
                                  rw [listUpdate_getElem?_ne ps.heap h h' _ hne]
                                  exact hread'
                                | stack d' s' => exact hread'
                            · exact hsrel.globals_rel
                        | stack d s =>
                          simp only [PromoState.readObj] at hread2
                          cases hfr : ps.frames[d]? with
                          | none => simp [hfr] at hread2
                          | some fr =>
                            simp only [hfr] at hread2
                            let fr' := listUpdate fr s (listUpdate o2 idx vv2)
                            let ps' : PromoState := { ps with frames := listUpdate ps.frames d fr' }
                            have hwrite2 : ps.writeField (.stack d s) idx vv2 = some ps' := by
                              simp [PromoState.writeField, hfr, hread2, hidx2, ps', fr']
                            have hdlt : d < ps.frames.length := lt_of_getElem?_eq_some hfr
                            have hslt : s < fr.length := lt_of_getElem?_eq_some hread2
                            refine ⟨rm, ps', e2,
                              by simp [evalPromoStmt, hobj2, hval2, hwrite2], ?_, herel, heinv,
                              by simp [ps', listUpdate_length, hflen],
                              fun _ _ h' _ => h', fun _ _ => ⟨rfl, rfl⟩⟩
                            · constructor
                              · exact hsrel.trace_eq
                              · refine ⟨hsrel.no_stack.1, ?_, hsrel.no_stack.2.2⟩
                                intro d' fr0 s' o' hd' hs'
                                by_cases hdd : d' = d
                                · subst hdd
                                  rw [listUpdate_getElem?_eq ps.frames d' fr' hdlt] at hd'
                                  cases hd'
                                  by_cases hss : s' = s
                                  · subst hss
                                    rw [listUpdate_getElem?_eq fr s' _ hslt] at hs'
                                    cases hs'
                                    exact listUpdate_obj_stackFree
                                      (hsrel.no_stack.2.1 d' fr s' o2 hfr hread2) hvv2Sf
                                  · rw [listUpdate_getElem?_ne fr s s' _ hss] at hs'
                                    exact hsrel.no_stack.2.1 d' fr s' o' hfr hs'
                                · rw [listUpdate_getElem?_ne ps.frames d d' fr' hdd] at hd'
                                  exact hsrel.no_stack.2.1 d' fr0 s' o' hd' hs'
                              · intro l' pa' hl'
                                rcases hsrel.dom_bound l' pa' hl' with ⟨hlt, hval'⟩
                                refine ⟨by rw [listUpdate_length]; exact hlt, ?_⟩
                                cases pa' with
                                | heap h' => exact hval'
                                | stack d' s' =>
                                  rcases hval' with ⟨fr0, hfr0, hs0⟩
                                  by_cases hdd : d' = d
                                  · subst hdd
                                    rw [hfr] at hfr0; cases hfr0
                                    exact ⟨fr', listUpdate_getElem?_eq ps.frames d' fr' hdlt,
                                      by rw [listUpdate_length]; exact hs0⟩
                                  · exact ⟨fr0,
                                      by rw [listUpdate_getElem?_ne ps.frames d d' fr' hdd]; exact hfr0,
                                      hs0⟩
                              · exact hsrel.inj
                              · intro l' pa' o1' hl' ho1'
                                by_cases hll : l' = loc
                                · subst hll
                                  have hpaeq : pa' = .stack d s := Option.some.inj (hl'.symm.trans hobjRel)
                                  subst hpaeq
                                  have hlt : l' < rs.heap.length := (hsrel.dom_bound l' _ hl').1
                                  rw [listUpdate_getElem?_eq rs.heap l' _ hlt] at ho1'
                                  cases ho1'
                                  refine ⟨listUpdate o2 idx vv2, ?_,
                                    listUpdate_objRel horel hvalRel⟩
                                  simp [PromoState.readObj, ps',
                                    listUpdate_getElem?_eq ps.frames d fr' hdlt, fr',
                                    listUpdate_getElem?_eq fr s _ hslt]
                                · rw [listUpdate_getElem?_ne rs.heap loc l' _ hll] at ho1'
                                  rcases hsrel.mem_rel l' pa' o1' hl' ho1' with ⟨o2', hread', horel'⟩
                                  refine ⟨o2', ?_, horel'⟩
                                  cases pa' with
                                  | heap h' => exact hread'
                                  | stack d' s' =>
                                    simp only [PromoState.readObj, ps']
                                    by_cases hdd : d' = d
                                    · subst hdd
                                      rw [listUpdate_getElem?_eq ps.frames d' fr' hdlt]
                                      have hss : s' ≠ s := fun heq => by
                                        subst heq
                                        exact hll (hsrel.inj l' loc (.stack d' s') hl' hobjRel)
                                      simp only [fr']
                                      rw [listUpdate_getElem?_ne fr s s' _ hss]
                                      simp only [PromoState.readObj, hfr] at hread'
                                      exact hread'
                                    · rw [listUpdate_getElem?_ne ps.frames d d' fr' hdd]
                                      exact hread'
                              · exact hsrel.globals_rel
                · simp [hidx] at href
    | fuel + 1, rm, rs, ps, e1, e2, .storeGlobal slot val, rs', e1',
      hsrel, herel, heinv, hflen, hvalid, href => by
      simp only [evalRefStmt] at href
      cases hval1 : e1 val with
      | none => simp [hval1] at href
      | some vv1 =>
        simp [hval1] at href
        rcases href with ⟨rfl, rfl⟩
        have hvalRel := herel val
        rw [hval1] at hvalRel
        cases hval2 : e2 val with
        | none => simp [hval2] at hvalRel
        | some vv2 =>
          simp only [hval2] at hvalRel
          have hvv2Sf : valStackFree vv2 := by
            cases vv2 with
            | int _ => trivial
            | ptr a =>
              cases a with
              | heap _ => trivial
              | stack d s =>
                have hinvVal := (heinv val (.stack d s) hval2).1
                exact False.elim (hinvVal.2.1 hvalid)
          let ps' : PromoState := { ps with globals := ps.globals.set slot vv2 }
          refine ⟨rm, ps', e2, by simp [evalPromoStmt, hval2, ps'], ?_, herel, heinv, hflen,
            fun _ _ h' _ => h', fun _ _ => ⟨rfl, rfl⟩⟩
          constructor
          · exact hsrel.trace_eq
          · refine ⟨hsrel.no_stack.1, hsrel.no_stack.2.1, ?_⟩
            intro g v hg
            by_cases hgs : g = slot
            · subst hgs; simp [ps', GlobalStore.set] at hg; subst hg; exact hvv2Sf
            · simp [ps', GlobalStore.set, hgs] at hg; exact hsrel.no_stack.2.2 g v hg
          · exact hsrel.dom_bound
          · exact hsrel.inj
          · exact hsrel.mem_rel
          · intro g
            by_cases hgs : g = slot
            · subst hgs; simp [ps', GlobalStore.set, hvalRel]
            · simp [ps', GlobalStore.set, hgs]; exact hsrel.globals_rel g
    | fuel + 1, rm, rs, ps, e1, e2, .addInt dst lhs rhs, rs', e1',
      hsrel, herel, heinv, hflen, _, href => by
      simp only [evalRefStmt] at href
      cases hl1 : e1 lhs with
      | none => simp [hl1] at href
      | some vl1 =>
        cases vl1 with
        | ptr _ => simp [hl1] at href
        | int a =>
          cases hr1 : e1 rhs with
          | none => simp [hl1, hr1] at href
          | some vr1 =>
            cases vr1 with
            | ptr _ => simp [hl1, hr1] at href
            | int b =>
              simp [hl1, hr1] at href
              rcases href with ⟨rfl, rfl⟩
              have hlr := herel lhs; rw [hl1] at hlr
              cases hl2 : e2 lhs with
              | none => simp [hl2] at hlr
              | some vl2 =>
                cases vl2 with
                | ptr _ => simp [hl2, ValRel] at hlr
                | int a2 =>
                  simp only [hl2, ValRel] at hlr; subst hlr
                  have hrr := herel rhs; rw [hr1] at hrr
                  cases hr2 : e2 rhs with
                  | none => simp [hr2] at hrr
                  | some vr2 =>
                    cases vr2 with
                    | ptr _ => simp [hr2, ValRel] at hrr
                    | int b2 =>
                      simp only [hr2, ValRel] at hrr; subst hrr
                      refine ⟨rm, ps, e2.set dst (.int (a + b)),
                        by simp [evalPromoStmt, hl2, hr2], hsrel, ?_, ?_, hflen,
                        fun _ _ h' _ => h', fun _ _ => ⟨rfl, rfl⟩⟩
                      · intro v
                        by_cases hv : v = dst
                        · subst hv; simp [LocalEnv.set, ValRel]
                        · simp [LocalEnv.set, hv]; exact herel v
                      · intro v a' hv
                        by_cases hvd : v = dst
                        · subst hvd; simp [LocalEnv.set] at hv
                        · simp [LocalEnv.set, hvd] at hv; exact heinv v a' hv
    | fuel + 1, rm, rs, ps, e1, e2, .observe src, rs', e1',
      hsrel, herel, heinv, hflen, _, href => by
      simp only [evalRefStmt] at href
      cases hs1 : e1 src with
      | none => simp [hs1] at href
      | some vs1 =>
        cases vs1 with
        | ptr _ => simp [hs1] at href
        | int z =>
          simp [hs1] at href
          rcases href with ⟨rfl, rfl⟩
          have hsr := herel src; rw [hs1] at hsr
          cases hs2 : e2 src with
          | none => simp [hs2] at hsr
          | some vs2 =>
            cases vs2 with
            | ptr _ => simp [hs2, ValRel] at hsr
            | int z2 =>
              simp only [hs2, ValRel] at hsr; subst hsr
              let ps' : PromoState := { ps with trace := ps.trace ++ [z] }
              refine ⟨rm, ps', e2, by simp [evalPromoStmt, hs2, ps'], ?_, herel, heinv, hflen,
                fun _ _ h' _ => h', fun _ _ => ⟨rfl, rfl⟩⟩
              exact { hsrel with trace_eq := by simp [ps', hsrel.trace_eq] }
    | fuel + 1, rm, rs, ps, e1, e2, .call dst callee args, rs', e1',
      hsrel, herel, heinv, hflen, hvalid, href => by
      simp only [evalRefStmt] at href
      cases hfd : prog callee with
      | none => simp [hfd] at href
      | some fd =>
        cases hargs1 : evalArgs e1 args with
        | none => simp [hfd, hargs1] at href
        | some argVals1 =>
          cases hbind1 : bindParams fd.params argVals1 with
          | none => simp [hfd, hargs1, hbind1] at href
          | some calleeEnv1 =>
            cases hbody1 : evalRefStmts prog fuel rs calleeEnv1 fd.body with
            | none => simp [hfd, hargs1, hbind1, hbody1] at href
            | some res1 =>
              rcases res1 with ⟨rsMid, calleeEnv1'⟩
              cases hret1 : calleeEnv1' fd.retVar with
              | none => simp [hfd, hargs1, hbind1, hbody1, hret1] at href
              | some rv1 =>
                simp [hfd, hargs1, hbind1, hbody1, hret1] at href
                rcases href with ⟨rfl, rfl⟩
                rcases evalArgs_rel herel args hargs1 with ⟨argVals2, hargs2, hlenArgs, hvalsRel⟩
                rcases bindParams_rel fd.params hlenArgs hvalsRel hbind1 with
                  ⟨calleeEnv2, hbind2, hcalleeRel⟩
                have hfdValid := hprogValid callee fd hfd
                have hcalleeInv := bindParams_envInv heinv hfdValid.2.2 hvalid hargs2 hbind2
                let psIn := ps.pushFrame
                have hpsInLen : psIn.frames.length = (curDepth + 1) + 1 := by
                  simp [psIn, PromoState.pushFrame, hflen]
                have hsrelIn : StateRel rm rs psIn := by
                  constructor
                  · exact hsrel.trace_eq
                  · refine ⟨hsrel.no_stack.1, ?_, hsrel.no_stack.2.2⟩
                    intro d fr s' o hd hs'
                    by_cases hlt : d < ps.frames.length
                    · simp only [psIn, PromoState.pushFrame] at hd
                      rw [getElem?_append_left ps.frames [[]] d hlt] at hd
                      exact hsrel.no_stack.2.1 d fr s' o hd hs'
                    · by_cases heq : d = ps.frames.length
                      · subst heq
                        simp only [psIn, PromoState.pushFrame] at hd
                        rw [getElem?_append_singleton] at hd
                        cases hd
                        simp at hs'
                      · simp only [psIn, PromoState.pushFrame] at hd
                        have hnone : (ps.frames ++ [[]])[d]? = none :=
                          List.getElem?_eq_none (by simp; omega)
                        rw [hnone] at hd; cases hd
                  · intro loc pa hloc
                    rcases hsrel.dom_bound loc pa hloc with ⟨hlt, hval⟩
                    refine ⟨hlt, ?_⟩
                    cases pa with
                    | heap h => exact hval
                    | stack d s' =>
                      rcases hval with ⟨fr, hfrd, hslt⟩
                      have hdlt : d < ps.frames.length := lt_of_getElem?_eq_some hfrd
                      exact ⟨fr, by simp [psIn, PromoState.pushFrame, getElem?_append_left _ _ _ hdlt, hfrd], hslt⟩
                  · exact hsrel.inj
                  · intro loc pa o1 hloc ho1
                    rcases hsrel.mem_rel loc pa o1 hloc ho1 with ⟨o2, hread, horel⟩
                    refine ⟨o2, ?_, horel⟩
                    cases pa with
                    | heap h => exact hread
                    | stack d s' =>
                      rcases (hsrel.dom_bound loc (.stack d s') hloc).2 with ⟨fr, hfrd, _⟩
                      have hdlt : d < ps.frames.length := lt_of_getElem?_eq_some hfrd
                      simp only [PromoState.readObj, psIn, PromoState.pushFrame]
                      rw [getElem?_append_left ps.frames [[]] d hdlt]
                      exact hread
                  · exact hsrel.globals_rel
                rcases bisim_stmts prog escMap summ hprogValid callee (curDepth + 1)
                  (fun a => AllowedAt (escMap fid dst) curDepth a ∧
                    (∀ d s, a = .stack d s → d < curDepth →
                      EscapeLat.retEscape.le (escMap fid dst) → P a))
                  fuel rm rs psIn calleeEnv1 calleeEnv2 fd.body rsMid calleeEnv1'
                  hsrelIn hcalleeRel hcalleeInv hpsInLen hfdValid.1 hbody1 with
                  ⟨rmMid, psOut, calleeEnv2', hbody2, hsrelOut, hcalleeRel', hcalleeInv',
                    hpsOutLen, hrmPres, hnonEscCallee⟩
                have hretRel := hcalleeRel' fd.retVar
                rw [hret1] at hretRel
                cases hret2 : calleeEnv2' fd.retVar with
                | none => simp [hret2] at hretRel
                | some rv2 =>
                  simp only [hret2] at hretRel
                  let psPop := psOut.popFrame
                  let rmPop := dropFrameMap rmMid (curDepth + 1)
                  have hpopLen : psPop.frames.length = curDepth + 1 := by
                    simp [psPop, PromoState.popFrame, List.length_dropLast, hpsOutLen]
                  have hrv2NotPop : ∀ s, rv2 ≠ .ptr (.stack (curDepth + 1) s) := by
                    intro s heq
                    rw [heq] at hret2
                    have hinvRet := (hcalleeInv' fd.retVar (.stack (curDepth + 1) s) hret2).1
                    exact EscapeLat.not_ret_le_of_le_argEscape hfdValid.2.1 (hinvRet.2.2 rfl)
                  refine ⟨rmPop, psPop, e2.set dst rv2,
                    by simp [evalPromoStmt, hfd, hargs2, hbind2, psIn, hbody2, hret2, psPop],
                    ?_, ?_, ?_, hpopLen, ?_, ?_⟩
                  · constructor
                    · exact hsrelOut.trace_eq
                    · refine ⟨hsrelOut.no_stack.1, ?_, hsrelOut.no_stack.2.2⟩
                      intro d fr s' o hd hs'
                      have hdlt : d < psPop.frames.length := lt_of_getElem?_eq_some hd
                      simp only [psPop, PromoState.popFrame] at hd
                      rw [getElem?_dropLast_of_lt psOut.frames d (by omega)] at hd
                      exact hsrelOut.no_stack.2.1 d fr s' o hd hs'
                    · intro loc pa hloc
                      simp only [rmPop, dropFrameMap] at hloc
                      cases hmid : rmMid loc with
                      | none => simp [hmid] at hloc
                      | some pa0 =>
                        simp only [hmid] at hloc
                        rcases hsrelOut.dom_bound loc pa0 hmid with ⟨hlt, hval⟩
                        cases pa0 with
                        | heap h =>
                          cases hloc
                          exact ⟨hlt, hval⟩
                        | stack d s' =>
                          by_cases hd : d = curDepth + 1
                          · simp [hd] at hloc
                          · simp [hd] at hloc
                            subst hloc
                            rcases hval with ⟨fr, hfrd, hslt⟩
                            have hdlt : d < psOut.frames.length := lt_of_getElem?_eq_some hfrd
                            have hdlt' : d + 1 < psOut.frames.length := by omega
                            exact ⟨hlt, ⟨fr, by
                              simp only [psPop, PromoState.popFrame]
                              rw [getElem?_dropLast_of_lt psOut.frames d hdlt']
                              exact hfrd, hslt⟩⟩
                    · intro l1 l2 pa h1 h2
                      simp only [rmPop, dropFrameMap] at h1 h2
                      cases hm1 : rmMid l1 with
                      | none => simp [hm1] at h1
                      | some pa1 =>
                        cases hm2 : rmMid l2 with
                        | none => simp [hm2] at h2
                        | some pa2 =>
                          simp only [hm1] at h1
                          simp only [hm2] at h2
                          have h1' : pa1 = pa := by
                            cases pa1 with
                            | heap _ => exact Option.some.inj h1
                            | stack d s' =>
                              by_cases hd : d = curDepth + 1
                              · simp [hd] at h1
                              · simp [hd] at h1; exact h1
                          have h2' : pa2 = pa := by
                            cases pa2 with
                            | heap _ => exact Option.some.inj h2
                            | stack d s' =>
                              by_cases hd : d = curDepth + 1
                              · simp [hd] at h2
                              · simp [hd] at h2; exact h2
                          subst h1'; subst h2'
                          exact hsrelOut.inj l1 l2 pa2 hm1 hm2
                    · intro loc pa o1 hloc ho1
                      have hmid : rmMid loc = some pa ∧ (∀ s', pa ≠ .stack (curDepth + 1) s') := by
                        simp only [rmPop, dropFrameMap] at hloc
                        cases hm : rmMid loc with
                        | none => simp [hm] at hloc
                        | some pa0 =>
                          simp only [hm] at hloc
                          cases pa0 with
                          | heap h =>
                            cases hloc
                            exact ⟨rfl, fun _ hc => by cases hc⟩
                          | stack d s' =>
                            by_cases hd : d = curDepth + 1
                            · simp [hd] at hloc
                            · simp [hd] at hloc; subst hloc
                              exact ⟨rfl, fun _ hc => by cases hc; exact hd rfl⟩
                      rcases hsrelOut.mem_rel loc pa o1 hmid.1 ho1 with ⟨o2, hread, horel⟩
                      have hsf2 : objStackFree o2 := by
                        cases pa with
                        | heap h =>
                          simp only [PromoState.readObj] at hread
                          exact hsrelOut.no_stack.1 h o2 hread
                        | stack d s' =>
                          simp only [PromoState.readObj] at hread
                          cases hfr : psOut.frames[d]? with
                          | none => simp [hfr] at hread
                          | some fr =>
                            simp only [hfr] at hread
                            exact hsrelOut.no_stack.2.1 d fr s' o2 hfr hread
                      refine ⟨o2, ?_, objRel_dropFrame horel hsf2⟩
                      cases pa with
                      | heap h => exact hread
                      | stack d s' =>
                        rcases (hsrelOut.dom_bound loc (.stack d s') hmid.1).2 with ⟨fr, hfrd, _⟩
                        have hdlt : d < psOut.frames.length := lt_of_getElem?_eq_some hfrd
                        have hdne : d ≠ curDepth + 1 := fun heq => hmid.2 s' (by rw [heq])
                        have hdlt' : d + 1 < psOut.frames.length := by omega
                        simp only [PromoState.readObj, psPop, PromoState.popFrame]
                        rw [getElem?_dropLast_of_lt psOut.frames d hdlt']
                        exact hread
                    · intro g
                      have hg := hsrelOut.globals_rel g
                      cases hg1 : rsMid.globals g with
                      | none =>
                        cases hg2 : psOut.globals g with
                        | none => simp [psPop, PromoState.popFrame, hg2]
                        | some _ => simp [hg1, hg2] at hg
                      | some v1 =>
                        cases hg2 : psOut.globals g with
                        | none => simp [hg1, hg2] at hg
                        | some v2 =>
                          simp only [hg1, hg2] at hg
                          simp only [psPop, PromoState.popFrame, hg2]
                          refine valRel_dropFrame hg ?_
                          intro s' heq
                          have hsf := hsrelOut.no_stack.2.2 g v2 hg2
                          rw [heq] at hsf
                          exact hsf
                  · intro v
                    by_cases hv : v = dst
                    · subst hv
                      simp only [LocalEnv.set]
                      exact valRel_dropFrame hretRel hrv2NotPop
                    · simp only [LocalEnv.set, hv]
                      have hvr := herel v
                      cases hv1 : e1 v <;> cases hv2 : e2 v <;> simp [hv1, hv2] at hvr ⊢
                      rename_i w1 w2
                      cases w1 with
                      | int _ => cases w2 <;> exact hvr
                      | ptr a1 =>
                        cases a1 with
                        | heap loc =>
                          cases w2 with
                          | int _ => exact hvr
                          | ptr pa =>
                            simp only [ValRel] at hvr ⊢
                            have hpaBound : ∀ d s', pa = .stack d s' → d ≤ curDepth := by
                              intro d s' heq
                              subst heq
                              exact (heinv v (.stack d s') hv2).1.1
                            have hmidEq : rmMid loc = some pa :=
                              hrmPres loc pa hvr (fun d s' heq => Nat.le_succ_of_le (hpaBound d s' heq))
                            refine dropFrameMap_eq_of_ne hmidEq ?_
                            intro s' heq
                            have hle := hpaBound (curDepth + 1) s' heq
                            omega
                        | stack _ _ => exact hvr
                  · intro v a hv
                    by_cases hvd : v = dst
                    · subst hvd
                      simp [LocalEnv.set] at hv
                      subst hv
                      cases a with
                      | heap _ => exact ⟨trivial, fun _ _ hc _ _ => by cases hc⟩
                      | stack d s =>
                        have hretInv := hcalleeInv' fd.retVar (.stack d s) hret2
                        have hdne : d ≠ curDepth + 1 := fun heq => hrv2NotPop s (by rw [heq])
                        have hdlt : d < curDepth + 1 := by
                          have hle := hretInv.1.1
                          omega
                        exact hretInv.2 d s rfl hdlt hfdValid.2.1
                    · simp [LocalEnv.set, hvd] at hv
                      exact heinv v a hv
                  · intro loc a hloc hbound
                    have hmidEq : rmMid loc = some a :=
                      hrmPres loc a hloc (fun d s' heq => Nat.le_succ_of_le (hbound d s' heq))
                    refine dropFrameMap_eq_of_ne hmidEq ?_
                    intro s' heq
                    have hle := hbound (curDepth + 1) s' heq
                    omega
                  · intro hprogNonEsc _
                    exact hnonEscCallee hprogNonEsc (hprogNonEsc callee fd hfd)

  theorem bisim_stmts
      (prog : Program) (escMap : FnEscapeMap) (summ : SummaryEnv)
      (hprogValid : ProgramEscapeValid prog escMap summ)
      (fid : FuncId) (curDepth : Nat) (P : Addr → Prop) :
      ∀ (fuel : Nat) (rm : AddrMap) (rs : RefState) (ps : PromoState)
        (e1 e2 : LocalEnv) (ss : List Stmt) (rs' : RefState) (e1' : LocalEnv),
        StateRel rm rs ps →
        EnvRel rm e1 e2 →
        EnvInv (escMap fid) curDepth P e2 →
        ps.frames.length = curDepth + 1 →
        StmtsEscapeValid (escMap fid) summ ss →
        evalRefStmts prog fuel rs e1 ss = some (rs', e1') →
        ∃ rm' ps' e2',
          evalPromoStmts prog escMap fid curDepth fuel ps e2 ss = some (ps', e2') ∧
          StateRel rm' rs' ps' ∧
          EnvRel rm' e1' e2' ∧
          EnvInv (escMap fid) curDepth P e2' ∧
          ps'.frames.length = curDepth + 1 ∧
          (∀ loc a, rm loc = some a →
            (∀ d s, a = .stack d s → d ≤ curDepth) → rm' loc = some a) ∧
          (ProgramAllNonEscaping prog escMap → StmtsAllNonEscaping (escMap fid) ss →
            ps'.heap.length = ps.heap.length ∧ ps'.totalHeapAllocs = ps.totalHeapAllocs)
    | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, href => by
      simp [evalRefStmts] at href
    | fuel + 1, rm, rs, ps, e1, e2, [], rs', e1',
      hsrel, herel, heinv, hflen, _, href => by
      simp [evalRefStmts] at href
      rcases href with ⟨rfl, rfl⟩
      exact ⟨rm, ps, e2, rfl, hsrel, herel, heinv, hflen, fun _ _ h _ => h, fun _ _ => ⟨rfl, rfl⟩⟩
    | fuel + 1, rm, rs, ps, e1, e2, s :: ss, rs', e1',
      hsrel, herel, heinv, hflen, hvalid, href => by
      simp only [evalRefStmts] at href
      cases hstep1 : evalRefStmt prog fuel rs e1 s with
      | none => simp [hstep1] at href
      | some mid =>
        rcases mid with ⟨rsMid, e1Mid⟩
        simp only [hstep1] at href
        rcases bisim_stmt prog escMap summ hprogValid fid curDepth P fuel rm rs ps e1 e2 s
          rsMid e1Mid hsrel herel heinv hflen hvalid.1 hstep1 with
          ⟨rmMid, psMid, e2Mid, hstep2, hsrelMid, herelMid, heinvMid, hflenMid, hpres1, hne1⟩
        rcases bisim_stmts prog escMap summ hprogValid fid curDepth P fuel rmMid rsMid psMid
          e1Mid e2Mid ss rs' e1' hsrelMid herelMid heinvMid hflenMid hvalid.2 href with
          ⟨rm', ps', e2', hrest2, hsrel', herel', heinv', hflen', hpres2, hne2⟩
        refine ⟨rm', ps', e2', by simp [evalPromoStmts, hstep2, hrest2],
          hsrel', herel', heinv', hflen',
          fun loc a hloc hbound => hpres2 loc a (hpres1 loc a hloc hbound) hbound, ?_⟩
        intro hprogNe hssNe
        have hsNe : StmtsAllNonEscaping (escMap fid) [s] := by
          cases s with
          | alloc _ _ _ => exact ⟨hssNe.1, trivial⟩
          | _ => trivial
        have htlNe : StmtsAllNonEscaping (escMap fid) ss := by
          cases s with
          | alloc _ _ _ => exact hssNe.2
          | _ => exact hssNe
        rcases hne1 hprogNe hsNe with ⟨hh1, ha1⟩
        rcases hne2 hprogNe htlNe with ⟨hh2, ha2⟩
        exact ⟨hh2.trans hh1, ha2.trans ha1⟩
end

/-! ## Section 7: Master Soundness Theorems (Zero Live Heap Objects at Return) -/

/-- **Master Theorem 1 (`interproc_stack_promotion_bisim_sound`)**:
    For any program with a valid interprocedural escape solution `(escMap, summ)`, running a
    top-level call on scalar arguments from an empty state on the stack-promoted machine produces:
    1. Exact identical observable output trace (`ps'.trace = rs'.trace`).
    2. Identical return value under the ghost address correspondence (`ValRel rm' rv1 rv2`).
    3. Exact zero live stack frames at return (`ps'.frames = []`).
    4. Zero dangling stack pointers anywhere in memory or the return value (`NoStackInMem ps'`
       and `valStackFree rv2`). -/
theorem interproc_stack_promotion_bisim_sound
    (prog : Program) (escMap : FnEscapeMap) (summ : SummaryEnv)
    (hprogValid : ProgramEscapeValid prog escMap summ)
    (fuel : Nat) (fid : FuncId) (argInts : List Int)
    (rs' : RefState) (rv1 : Val)
    (href : evalRefCall prog fuel RefState.empty fid (argInts.map Val.int) = some (rs', rv1)) :
    ∃ rm' ps' rv2,
      evalPromoCall prog escMap fuel PromoState.empty fid (argInts.map Val.int) = some (ps', rv2) ∧
      ps'.trace = rs'.trace ∧
      ValRel rm' rv1 rv2 ∧
      ps'.frames = [] ∧
      NoStackInMem ps' ∧
      valStackFree rv2 ∧
      (ProgramAllNonEscaping prog escMap →
        ps'.liveHeapCount = 0 ∧ ps'.totalHeapAllocs = 0) := by
  unfold evalRefCall at href
  cases hfd : prog fid with
  | none => simp [hfd] at href
  | some fd =>
    simp only [hfd] at href
    cases hbind : bindParams fd.params (argInts.map Val.int) with
    | none => simp [hbind] at href
    | some env0 =>
      simp only [hbind] at href
      cases hbody1 : evalRefStmts prog fuel RefState.empty env0 fd.body with
      | none => simp [hbody1] at href
      | some res1 =>
        rcases res1 with ⟨rsMid, env1'⟩
        simp only [hbody1] at href
        cases hret1 : env1' fd.retVar with
        | none => simp [hret1] at href
        | some vret1 =>
          simp [hret1] at href
          rcases href with ⟨rfl, rfl⟩
          let rm0 : AddrMap := fun _ => none
          let psIn := PromoState.empty.pushFrame
          have hsrel0 : StateRel rm0 RefState.empty psIn := by
            constructor
            · rfl
            · refine ⟨fun h _ hh => by simp [psIn, PromoState.pushFrame, PromoState.empty] at hh,
                ?_, fun _ _ hg => by simp [psIn, PromoState.pushFrame, PromoState.empty, GlobalStore.empty] at hg⟩
              intro d fr s' o hd hs'
              cases d with
              | zero =>
                simp [psIn, PromoState.pushFrame, PromoState.empty] at hd
                subst hd; simp at hs'
              | succ n =>
                simp [psIn, PromoState.pushFrame, PromoState.empty] at hd
            · intro _ _ h; cases h
            · intro _ _ _ h; cases h
            · intro _ _ _ h; cases h
            · intro _; simp [RefState.empty, psIn, PromoState.pushFrame, PromoState.empty, GlobalStore.empty]
          have herel0 : EnvRel rm0 env0 env0 := by
            have hallInt : ∀ v w, env0 v = some w → ∃ z, w = .int z := by
              have haux : ∀ (ps : List Var) (zs : List Int) (e : LocalEnv),
                  bindParams ps (zs.map Val.int) = some e →
                  ∀ v w, e v = some w → ∃ z, w = .int z := by
                intro ps
                induction ps with
                | nil =>
                  intro zs e hb v w hw
                  cases zs with
                  | nil => simp [bindParams] at hb; subst hb; simp [LocalEnv.empty] at hw
                  | cons _ _ => simp [bindParams] at hb
                | cons p tl ih =>
                  intro zs e hb v w hw
                  cases zs with
                  | nil => simp [bindParams] at hb
                  | cons z ztl =>
                    simp only [List.map_cons, bindParams] at hb
                    cases hb' : bindParams tl (ztl.map Val.int) with
                    | none => simp [hb'] at hb
                    | some e' =>
                      simp [hb'] at hb; subst hb
                      by_cases hv : v = p
                      · subst hv; simp [LocalEnv.set] at hw; exact ⟨z, hw.symm⟩
                      · simp [LocalEnv.set, hv] at hw; exact ih ztl e' hb' v w hw
              exact haux fd.params argInts env0 hbind
            intro v
            cases hv : env0 v with
            | none => trivial
            | some w =>
              rcases hallInt v w hv with ⟨z, rfl⟩
              rfl
          have heinv0 : EnvInv (escMap fid) 0 (fun _ => True) env0 := by
            intro v a hv
            have haux : ∀ (ps : List Var) (zs : List Int) (e : LocalEnv),
                bindParams ps (zs.map Val.int) = some e →
                ∀ v a, e v = some (.ptr a) → False := by
              intro ps
              induction ps with
              | nil =>
                intro zs e hb v a hv'
                cases zs with
                | nil => simp [bindParams] at hb; subst hb; simp [LocalEnv.empty] at hv'
                | cons _ _ => simp [bindParams] at hb
              | cons p tl ih =>
                intro zs e hb v a hv'
                cases zs with
                | nil => simp [bindParams] at hb
                | cons z ztl =>
                  simp only [List.map_cons, bindParams] at hb
                  cases hb' : bindParams tl (ztl.map Val.int) with
                  | none => simp [hb'] at hb
                  | some e' =>
                    simp [hb'] at hb; subst hb
                    by_cases hvp : v = p
                    · subst hvp; simp [LocalEnv.set] at hv'
                    · simp [LocalEnv.set, hvp] at hv'; exact ih ztl e' hb' v a hv'
            exact False.elim (haux fd.params argInts env0 hbind v a hv)
          have hfdValid := hprogValid fid fd hfd
          rcases bisim_stmts prog escMap summ hprogValid fid 0 (fun _ => True)
            fuel rm0 RefState.empty psIn env0 env0 fd.body rsMid env1'
            hsrel0 herel0 heinv0 rfl hfdValid.1 hbody1 with
            ⟨rmMid, psOut, env2', hbody2, hsrelOut, herel', heinv', hflenOut, _, hnonEsc⟩
          have hretRel := herel' fd.retVar
          rw [hret1] at hretRel
          cases hret2 : env2' fd.retVar with
          | none => simp [hret2] at hretRel
          | some rv2 =>
            simp only [hret2] at hretRel
            let psPop := psOut.popFrame
            let rmPop := dropFrameMap rmMid 0
            have hframesEmpty : psPop.frames = [] := by
              have hlen0 : psPop.frames.length = 0 := by
                simp [psPop, PromoState.popFrame, List.length_dropLast, hflenOut]
              exact List.eq_nil_of_length_eq_zero hlen0
            have hrv2Sf : valStackFree rv2 := by
              cases rv2 with
              | int _ => trivial
              | ptr a =>
                cases a with
                | heap _ => trivial
                | stack d s =>
                  have hinvRet := (heinv' fd.retVar (.stack d s) hret2).1
                  have hd0 : d = 0 := Nat.le_zero.mp hinvRet.1
                  exact False.elim
                    (EscapeLat.not_ret_le_of_le_argEscape hfdValid.2.1 (hinvRet.2.2 hd0))
            have hrv2Not0 : ∀ s, rv2 ≠ .ptr (.stack 0 s) := by
              intro s heq
              rw [heq] at hrv2Sf
              exact hrv2Sf
            refine ⟨rmPop, psPop, rv2,
              by unfold evalPromoCall; simp only [hfd, hbind]
                 rw [show PromoState.empty.frames.length = 0 from rfl,
                     show PromoState.empty.pushFrame = psIn from rfl]
                 simp only [hbody2, hret2]; rfl,
              hsrelOut.trace_eq.symm, valRel_dropFrame hretRel hrv2Not0, hframesEmpty, ?_, hrv2Sf, ?_⟩
            · refine ⟨hsrelOut.no_stack.1, ?_, hsrelOut.no_stack.2.2⟩
              intro d fr _ _ hd _
              rw [hframesEmpty] at hd
              simp at hd
            · intro hprogNe
              rcases hnonEsc hprogNe (hprogNe fid fd hfd) with ⟨hheap, hallocs⟩
              exact ⟨by simp [PromoState.liveHeapCount, psPop, PromoState.popFrame, hheap,
                psIn, PromoState.pushFrame, PromoState.empty],
                by simp [psPop, PromoState.popFrame, hallocs, psIn, PromoState.pushFrame, PromoState.empty]⟩

/-- **Master Theorem 2 (`non_escaping_exact_zero_live_heap_at_return`)**:
    If a program has a valid interprocedural escape solution in which every allocation is
    classified as non-escaping (`≤ argEscape`), then any terminating top-level execution
    under stack-frame promotion has:
    - **Exact zero live heap objects at return** (`ps'.liveHeapCount = 0`)
    - **Exact zero cumulative heap allocations** (`ps'.totalHeapAllocs = 0`)
    - **Exact zero live stack frames at return** (`ps'.frames = []`)
    - **Bit-identical observable trace** to the unoptimized reference heap machine. -/
theorem non_escaping_exact_zero_live_heap_at_return
    (prog : Program) (escMap : FnEscapeMap) (summ : SummaryEnv)
    (hprogValid : ProgramEscapeValid prog escMap summ)
    (hnonEsc : ProgramAllNonEscaping prog escMap)
    (fuel : Nat) (fid : FuncId) (argInts : List Int)
    (rs' : RefState) (rv1 : Val)
    (href : evalRefCall prog fuel RefState.empty fid (argInts.map Val.int) = some (rs', rv1)) :
    ∃ ps' rv2,
      evalPromoCall prog escMap fuel PromoState.empty fid (argInts.map Val.int) = some (ps', rv2) ∧
      ps'.liveHeapCount = 0 ∧
      ps'.totalHeapAllocs = 0 ∧
      ps'.frames = [] ∧
      ps'.trace = rs'.trace := by
  rcases interproc_stack_promotion_bisim_sound prog escMap summ hprogValid fuel fid argInts
    rs' rv1 href with ⟨_, ps', rv2, hpromo, htrace, _, hframes, _, _, hzero⟩
  rcases hzero hnonEsc with ⟨hlive, halloc⟩
  exact ⟨ps', rv2, hpromo, hlive, halloc, hframes, htrace⟩

/-- **Master Theorem 3 (`non_escaping_callee_preserves_caller_live_heap`)**:
    When a caller with `k` pre-existing live heap objects invokes any non-escaping statement
    sequence inside a non-escaping program, the live heap object count is preserved identically
    (`ps'.liveHeapCount = ps.liveHeapCount`) and zero fresh heap allocations occur. -/
theorem non_escaping_callee_preserves_caller_live_heap
    (prog : Program) (escMap : FnEscapeMap) (summ : SummaryEnv)
    (hprogValid : ProgramEscapeValid prog escMap summ)
    (hnonEsc : ProgramAllNonEscaping prog escMap)
    (fid : FuncId) (curDepth : Nat) (P : Addr → Prop)
    (fuel : Nat) (rm : AddrMap) (rs : RefState) (ps : PromoState)
    (e1 e2 : LocalEnv) (ss : List Stmt) (rs' : RefState) (e1' : LocalEnv)
    (hsrel : StateRel rm rs ps)
    (herel : EnvRel rm e1 e2)
    (heinv : EnvInv (escMap fid) curDepth P e2)
    (hflen : ps.frames.length = curDepth + 1)
    (hvalid : StmtsEscapeValid (escMap fid) summ ss)
    (hssNe : StmtsAllNonEscaping (escMap fid) ss)
    (href : evalRefStmts prog fuel rs e1 ss = some (rs', e1')) :
    ∃ ps' e2',
      evalPromoStmts prog escMap fid curDepth fuel ps e2 ss = some (ps', e2') ∧
      ps'.liveHeapCount = ps.liveHeapCount ∧
      ps'.totalHeapAllocs = ps.totalHeapAllocs ∧
      ps'.trace = rs'.trace := by
  rcases bisim_stmts prog escMap summ hprogValid fid curDepth P fuel rm rs ps e1 e2 ss
    rs' e1' hsrel herel heinv hflen hvalid href with
    ⟨_, ps', e2', hpromo, hsrel', _, _, _, _, hne⟩
  rcases hne hnonEsc hssNe with ⟨hheap, halloc⟩
  exact ⟨ps', e2', hpromo, by simp [PromoState.liveHeapCount, hheap], halloc, hsrel'.trace_eq.symm⟩

/-! ## Section 8: Executable Positive Witnesses & Negative-Control Counterexample Theorems -/

/-- Positive Witness 1: Interprocedural borrowed allocation (`argEscape`).
    - Function 0 (`main`): allocates a 2-field record `[10, 32]` in var `0`, calls Function 1
      (`sumPair`) passing var `0`, observes result var `1`, returns var `1`.
    - Function 1 (`sumPair`): borrows param `0` (`noEscape`), loads fields 0 and 1, adds them,
      returns the scalar sum.
    All allocations are promoted to stack frame 0; reference machine allocates 1 heap object
    while promoted machine has `liveHeapCount = 0`, `totalHeapAllocs = 0`, and identical trace `[42]`. -/
def fnSumPair : FuncDef :=
  { params := [0]
    body :=
      [ .loadField 1 0 0
      , .loadField 2 0 1
      , .addInt 3 1 2 ]
    retVar := 3 }

def fnMainBorrow : FuncDef :=
  { params := []
    body :=
      [ .alloc 0 100 [10, 32]
      , .call 1 1 [0]
      , .observe 1 ]
    retVar := 1 }

def progBorrow : Program
  | 0 => some fnMainBorrow
  | 1 => some fnSumPair
  | _ => none

def escBorrow : FnEscapeMap
  | 0, 0 => .argEscape
  | 0, 1 => .retEscape
  | 1, 0 => .noEscape
  | 1, 3 => .retEscape
  | _, _ => .noEscape

def summBorrow : SummaryEnv
  | 0 => { paramEscapes := [], retEscapes := .retEscape }
  | 1 => { paramEscapes := [.noEscape], retEscapes := .retEscape }
  | _ => FuncSummary.unknown 0

theorem pos_witness_1_interproc_borrow_zero_heap :
    ProgramEscapeValid progBorrow escBorrow summBorrow ∧
    ProgramAllNonEscaping progBorrow escBorrow ∧
    match evalRefCall progBorrow 20 RefState.empty 0 [],
          evalPromoCall progBorrow escBorrow 20 PromoState.empty 0 [] with
    | some (rs', rv1), some (ps', rv2) =>
        rs'.heap.length = 1 ∧
        ps'.liveHeapCount = 0 ∧
        ps'.totalHeapAllocs = 0 ∧
        ps'.frames = [] ∧
        rs'.trace = [42] ∧
        ps'.trace = [42] ∧
        rv1 = .int 42 ∧
        rv2 = .int 42
    | _, _ => False := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro fid fd hfd
    cases fid with
    | zero =>
      cases hfd
      exact ⟨⟨trivial, ⟨⟨EscapeLat.bot_le _, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
        EscapeLat.le_refl _, trivial⟩
    | succ n =>
      cases n with
      | zero =>
        cases hfd
        exact ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
          EscapeLat.le_refl _, ⟨EscapeLat.le_refl _, trivial⟩⟩
      | succ _ => cases hfd
  · intro fid fd hfd
    cases fid with
    | zero => cases hfd; exact ⟨rfl, trivial⟩
    | succ n =>
      cases n with
      | zero => cases hfd; trivial
      | succ _ => cases hfd

/-- Positive Witness 2: Interprocedural pass-through (`retEscape` callee, non-escaping caller `dst`).
    - Function 1 (`idRef`): returns its parameter (`paramEscapes = [.retEscape]`).
    - Function 0 (`main`): allocates `[7, 8]` in var `0`, calls `idRef(0)` into var `1`
      (`argEscape`), loads field 1 of var `1` into var `2` (`retEscape`), observes and returns `2`.
    Because `callArgEffect .retEscape .argEscape = .argEscape`, var `0` is STILL stack-promoted
    and `ps'.liveHeapCount = 0` at return! -/
def fnIdRef : FuncDef :=
  { params := [0]
    body := []
    retVar := 0 }

def fnMainPassThrough : FuncDef :=
  { params := []
    body :=
      [ .alloc 0 200 [7, 8]
      , .call 1 1 [0]
      , .loadField 2 1 1
      , .observe 2 ]
    retVar := 2 }

def progPassThrough : Program
  | 0 => some fnMainPassThrough
  | 1 => some fnIdRef
  | _ => none

def escPassThrough : FnEscapeMap
  | 0, 0 => .argEscape
  | 0, 1 => .argEscape
  | 0, 2 => .retEscape
  | 1, 0 => .retEscape
  | _, _ => .noEscape

def summPassThrough : SummaryEnv
  | 0 => { paramEscapes := [], retEscapes := .retEscape }
  | 1 => { paramEscapes := [.retEscape], retEscapes := .retEscape }
  | _ => FuncSummary.unknown 0

theorem pos_witness_2_passthrough_still_stack_promoted :
    ProgramEscapeValid progPassThrough escPassThrough summPassThrough ∧
    ProgramAllNonEscaping progPassThrough escPassThrough ∧
    match evalRefCall progPassThrough 20 RefState.empty 0 [],
          evalPromoCall progPassThrough escPassThrough 20 PromoState.empty 0 [] with
    | some (rs', rv1), some (ps', rv2) =>
        rs'.heap.length = 1 ∧
        ps'.liveHeapCount = 0 ∧
        ps'.totalHeapAllocs = 0 ∧
        ps'.frames = [] ∧
        ps'.trace = [8] ∧
        rv1 = .int 8 ∧
        rv2 = .int 8
    | _, _ => False := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro fid fd hfd
    cases fid with
    | zero =>
      cases hfd
      exact ⟨⟨trivial, ⟨⟨EscapeLat.le_refl _, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩,
        EscapeLat.le_refl _, trivial⟩
    | succ n =>
      cases n with
      | zero =>
        cases hfd
        exact ⟨trivial, EscapeLat.le_refl _, ⟨EscapeLat.le_refl _, trivial⟩⟩
      | succ _ => cases hfd
  · intro fid fd hfd
    cases fid with
    | zero => cases hfd; exact ⟨rfl, trivial⟩
    | succ n =>
      cases n with
      | zero => cases hfd; trivial
      | succ _ => cases hfd

/-- Positive Witness 3: Kleene fixed-point iteration on a 3-slot interprocedural transfer operator
    converges within `3 * 3 = 9` steps to `[noEscape, noEscape, retEscape]`. -/
def sampleInterprocOp : List EscapeLat → List EscapeLat
  | [a, b, c] =>
      [ a.join (callArgEffect b .noEscape)
      , b.join .noEscape
      , c.join .retEscape ]
  | xs => xs

theorem pos_witness_3_kleene_fixpoint_converges :
    iterOp sampleInterprocOp 9 (botVec 3) = [.noEscape, .noEscape, .retEscape] ∧
    sampleInterprocOp (iterOp sampleInterprocOp 9 (botVec 3)) =
      iterOp sampleInterprocOp 9 (botVec 3) :=
  ⟨rfl, rfl⟩

/-- **Negative Control 1 (`neg_ctrl_1_ret_escape_cannot_stack_promote`)**:
    Any function returning its local allocation (`retVar = 0`) forces `retEscape ⊑ esc(0)`,
    which makes `canStackPromote (esc 0) = false` (cannot be stack-promoted). -/
theorem neg_ctrl_1_ret_escape_cannot_stack_promote
    (fnEsc : Var → EscapeLat) (summ : SummaryEnv) (fid : FuncId)
    (hvalid : FuncEscapeValid fnEsc summ fid
      { params := [], body := [.alloc 0 1 [99]], retVar := 0 }) :
    (fnEsc 0).canStackPromote = false := by
  have hret : EscapeLat.retEscape.le (fnEsc 0) := hvalid.2.1
  cases h : fnEsc 0 <;> simp [h, EscapeLat.le, EscapeLat.rank, EscapeLat.canStackPromote] at hret ⊢

/-- **Negative Control 2 (`neg_ctrl_2_store_field_escape_cannot_stack_promote`)**:
    Storing a local allocation `val` into any object field forces `esc(val) = globalEscape`,
    making `canStackPromote (esc val) = false`. -/
theorem neg_ctrl_2_store_field_escape_cannot_stack_promote
    (fnEsc : Var → EscapeLat) (summ : SummaryEnv)
    (hvalid : StmtEscapeValid fnEsc summ (.storeField 0 0 1)) :
    (fnEsc 1).canStackPromote = false := by
  have hg : fnEsc 1 = .globalEscape := hvalid
  rw [hg]
  rfl

/-- **Negative Control 3 (`neg_ctrl_3_callee_global_leak_blocks_caller_promotion`)**:
    Passing a local allocation `0` to a callee whose parameter summary is `globalEscape`
    forces `esc(0) = globalEscape` in the caller, blocking stack-frame promotion even when
    the call's destination variable is `noEscape`. -/
theorem neg_ctrl_3_callee_global_leak_blocks_caller_promotion
    (fnEsc : Var → EscapeLat) (summ : SummaryEnv) (callee : FuncId)
    (hcallee : (summ callee).paramAt 0 = .globalEscape)
    (hvalid : StmtEscapeValid fnEsc summ (.call 1 callee [0])) :
    (fnEsc 0).canStackPromote = false := by
  have hle : (callArgEffect ((summ callee).paramAt 0) (fnEsc 1)).le (fnEsc 0) := hvalid.1
  rw [hcallee, callArgEffect_global_of_global] at hle
  have hg : fnEsc 0 = .globalEscape := EscapeLat.le_antisymm (EscapeLat.le_top _) hle
  rw [hg]
  rfl

/-- **Negative Control 4 (`neg_ctrl_4_passthrough_into_ret_blocks_promotion`)**:
    Passing a local allocation `0` to a pass-through callee (`paramAt 0 = retEscape`) whose
    return value flows into a `retEscape` destination `1` forces `retEscape ⊑ esc(0)`,
    blocking stack-frame promotion. -/
theorem neg_ctrl_4_passthrough_into_ret_blocks_promotion
    (fnEsc : Var → EscapeLat) (summ : SummaryEnv) (callee : FuncId)
    (hcallee : (summ callee).paramAt 0 = .retEscape)
    (hdst : EscapeLat.retEscape.le (fnEsc 1))
    (hvalid : StmtEscapeValid fnEsc summ (.call 1 callee [0])) :
    (fnEsc 0).canStackPromote = false := by
  have hle : (callArgEffect ((summ callee).paramAt 0) (fnEsc 1)).le (fnEsc 0) := hvalid.1
  rw [hcallee] at hle
  have hret : EscapeLat.retEscape.le (fnEsc 0) :=
    EscapeLat.le_trans hdst (EscapeLat.le_trans (dst_le_callArgEffect_of_ret_le (EscapeLat.le_refl _)) hle)
  cases h : fnEsc 0 <;> simp [h, EscapeLat.le, EscapeLat.rank, EscapeLat.canStackPromote] at hret ⊢

end ZedVerify.InterprocEscapeStackAllocSound
