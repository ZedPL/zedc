/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Dominance-Guarded GVN & Partial-Redundancy Hoisting (`ir_opt_v11_gvn_pre_hoist`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IrOptV11GvnPreHoistSound.lean

  Formalizes and machine-checks the soundness of `v11` Dominator-Tree GVN,
  Diamond PRE hoisting, Loop-Invariant PRE hoisting, and Memory-Epoch RLE/Forwarding
  matching `zed/selfhost/stage1_driver/ir_opt_v11_gvn_pre_hoist.zed` and
  `zed/selfhost/stage1_driver/ir_opt_v11_gvn_pre_hoist_helpers.zed`:

    Part 1 — Low-ZIR Opcode Classification, Purity, Trapping, & Deterministic Semantics
      * `hoistable_pure_total`                : hoistable pure ops never trap
      * `hoistable_pure_mem_independent`      : hoistable pure ops ignore memory state
      * `hoistable_pure_deterministic`        : operand agreement implies identical result
      * `hoistable_pure_implies_pure_gvn`     : hoistable pure ⊆ pure GVN
      * `div_trap_not_hoistable`              : integer div/rem excluded from unconditional hoist
      * `checked_imm_not_hoistable`           : checked BigInt / RC-guarded (`imm ≠ 0`) excluded
      * `comm_op_eval_symm`                   : commutative canonicalization preserves value

    Part 2 — Dominance Partial Order, DFS Intervals, Scoped GVN, & Algebraic Identities
      * `domInterval_refl`, `domInterval_trans`, `domInterval_antisymm`
      * `dominates_refl`, `dominates_trans`
      * `ssa_env_agreement_along_trace`       : SSA defs are invariant after their def block
      * `gvn_scope_pop_dominates`             : DFS scope-pop preserves strict dominance
      * `hoistable_pure_canonicalKey_eval_eq` : canonical-key + operand agreement ⇒ identical eval
      * `dom_gvn_pure_elim_sound`             : dominance-guarded GVN elimination soundness
      * `gvn_simplify_id_sound`               : algebraic identity & bitcast round-trip soundness

    Part 3 — Diamond PRE, Loop-Invariant PRE, Guarded Division Hoisting, & Memory Epochs
      * `diamond_pre_pure_hoist_sound`        : Diamond PRE preserves values & absence of traps
      * `diamond_pre_anticipatable_div_sound` : anticipatable div on both arms preserves exact trap/val
      * `guarded_div_hoist_preserves_val_and_no_trap` : proven div precondition preserves value & safety
      * `loop_pre_pure_hoist_sound`           : Loop-Invariant PRE sound for all trip counts `n : Nat` (incl. `n = 0`)
      * `loop_pre_safe_load_hoist_sound`      : clobber-free loop header load hoist sound for all `n : Nat`
      * `mem_epoch_load_rle_sound`            : same-epoch aligned load RLE soundness
      * `store_to_load_forward_sound`         : store-to-load forwarding soundness
      * `cryptosafe_fn_untouched`             : `@cryptosafe` functions skipped verbatim
      * `secret_inst_never_hoisted`           : secret/tainted instructions never hoisted or eliminated

    Part 4 — Negative-Control Counterexample Theorems (Guard Necessity)
      * `neg_speculative_div_hoist_introduces_spurious_trap`
      * `neg_signed_overflow_div_hoist_trap`
      * `neg_zero_trip_loop_div_hoist_unsound`
      * `neg_nondominating_gvn_unsound`
      * `neg_clobbered_load_hoist_unsound`
      * `neg_checked_bigint_hoist_unsound`
      * `neg_secret_tainted_hoist_rejected`

    Part 5 — Executable `decide` Witness Theorems (Positive & Negative Controls)

  Check with:
    cd verify/lean && lean --trust=0 -DwarningAsError=true IrOptV11GvnPreHoistSound.lean
-/

namespace ZedVerify.IrOptV11GvnPreHoistSound

/-! ============================================================================
    Part 1: Low-ZIR Opcodes, Purity/Trap Classification, & Deterministic Semantics
    ============================================================================ -/

/-- Minimum signed 64-bit integer (`-2^63`), where `sdiv INT64_MIN (-1)` overflows and traps. -/
def INT64_MIN : Int := -9223372036854775808

/-- Observable trap reasons modeled by the Low-ZIR operational semantics. -/
inductive TrapKind where
  | divByZero
  | signedOverflow
  | memFault
  | checkedBigIntTrap
  deriving DecidableEq, Repr

/-- Deterministic evaluation outcome of a single Low-ZIR instruction. -/
inductive Outcome where
  | val (v : Int)
  | trap (k : TrapKind)
  deriving DecidableEq, Repr

/-- Low-ZIR opcode subset relevant to `v11` GVN, Diamond PRE, Loop PRE, and Memory RLE. -/
inductive Opcode where
  -- Immediate / constant opcodes
  | constI64
  | rodataAddr
  -- Pure total integer arithmetic & selection
  | add
  | sub
  | mul
  | neg
  | bitAnd
  | bitOr
  | bitXor
  | select
  -- Pure bitcast round-trips (modeled over 64-bit carrier values)
  | f64ToBits
  | f64FromBits
  -- Potentially trapping integer division / remainder
  | sdiv
  | srem
  -- Memory & clobbering side effects
  | loadI64
  | storeI64
  | call
  | wipe
  deriving DecidableEq, Repr

/-- Register environment mapping SSA virtual register IDs to integer values. -/
abbrev Env := Nat → Int

/-- Abstract linear memory mapping `(base_addr, byte_offset)` to stored word value. -/
abbrev Mem := Nat → Nat → Int

/-- Low-ZIR SSA instruction modeled for `v11` GVN/PRE verification. -/
structure Inst where
  dst    : Nat
  op     : Opcode
  a0     : Nat
  a1     : Nat
  a2     : Nat
  imm    : Int
  secret : Bool := false
  taint  : Bool := false
  deriving DecidableEq, Repr

/-- Whether `op` carries its semantic identity in `imm` (mirrors `v11_gvn_is_imm_op`). -/
def isImmOp : Opcode → Bool
  | .constI64 | .rodataAddr => true
  | _ => false

/-- Whether `op` is commutative in `(a0, a1)` (mirrors `v11_gvn_is_comm`). -/
def isCommOp : Opcode → Bool
  | .add | .mul | .bitAnd | .bitOr | .bitXor => true
  | _ => false

/-- Whether `op` is a potentially trapping integer division/remainder opcode. -/
def isDivTrapOp : Opcode → Bool
  | .sdiv | .srem => true
  | _ => false

/-- Whether `op` may clobber memory or perform escaping side effects (mirrors `v11_gvn_is_clobber_op`). -/
def isClobberOp : Opcode → Bool
  | .storeI64 | .call | .wipe => true
  | _ => false

/-- Whether `op` is a 64-bit memory load (mirrors `v11_gvn_is_load_op`). -/
def isLoadOp : Opcode → Bool
  | .loadI64 => true
  | _ => false

/-- Whether `op` is a 64-bit memory store (mirrors `v11_gvn_is_store_op`). -/
def isStoreOp : Opcode → Bool
  | .storeI64 => true
  | _ => false

/-- Whether `(op, im)` is a pure, total, non-trapping hoistable instruction
    (mirrors `v11_gvn_is_hoistable_pure`: non-imm ops require `im == 0` so checked BigInt/RC
    guards are never hoisted, and `sdiv`/`srem`/memory/clobbers are strictly excluded). -/
def isHoistablePure (op : Opcode) (im : Int) : Bool :=
  if isImmOp op then
    true
  else if im != 0 then
    false
  else
    match op with
    | .add | .sub | .mul | .neg | .bitAnd | .bitOr | .bitXor | .select
    | .f64ToBits | .f64FromBits => true
    | _ => false

/-- Whether `(op, im)` is eligible for pure dominator-tree GVN (mirrors `v11_gvn_is_pure_gvn`). -/
def isPureGvn (op : Opcode) (im : Int) : Bool :=
  isHoistablePure op im

/-- Maximum safe static displacement for aligned word loads (mirrors `OP[#max_safe_disp] = 65536`). -/
def MAX_SAFE_DISP : Int := 65536

/-- Whether `inst` is a memory-safe, non-secret, word-aligned load (mirrors `v11_gvn_is_safe_load`). -/
def isSafeLoad (inst : Inst) : Bool :=
  isLoadOp inst.op &&
  !inst.secret &&
  !inst.taint &&
  decide (0 ≤ inst.imm) &&
  decide (inst.imm ≤ MAX_SAFE_DISP) &&
  decide (inst.imm % 8 = 0)

/-- Division/remainder trap-freedom precondition at runtime environment `env`:
    divisor is non-zero and not the signed 64-bit overflow corner `(INT64_MIN, -1)`. -/
def divSafe (a b : Int) : Prop :=
  b ≠ 0 ∧ ¬(a = INT64_MIN ∧ b = -1)

/-- Decidable Boolean check for `divSafe`. -/
def divSafeBool (a b : Int) : Bool :=
  (b != 0) && !((a == INT64_MIN) && (b == -1))

theorem divSafeBool_iff (a b : Int) : divSafeBool a b = true ↔ divSafe a b := by
  unfold divSafeBool divSafe
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    rintro ⟨ha, hb1⟩
    rcases h with hne | hne
    · exact hne ha
    · exact hne hb1
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    by_cases ha : a = INT64_MIN
    · right
      intro hb1
      exact h ⟨ha, hb1⟩
    · left
      exact ha

/-- Symmetric bitwise-like total combinators on `Int` (commutative by construction) for
    modeling pure deterministic bitwise ALU ops without relying on external libraries. -/
def bitAndModel (x y : Int) : Int :=
  if x ≤ y then x + y - (y - x) else y + x - (x - y)

def bitOrModel (x y : Int) : Int :=
  if x ≤ y then y else x

def bitXorModel (x y : Int) : Int :=
  (x - y) * (x - y)

theorem bitAndModel_comm (x y : Int) : bitAndModel x y = bitAndModel y x := by
  unfold bitAndModel
  split <;> split <;> omega

theorem bitOrModel_comm (x y : Int) : bitOrModel x y = bitOrModel y x := by
  unfold bitOrModel
  split <;> split <;> omega

theorem bitXorModel_comm (x y : Int) : bitXorModel x y = bitXorModel y x := by
  unfold bitXorModel
  have h1 : y - x = -(x - y) := by omega
  rw [h1, Int.neg_mul_neg]

/-- Deterministic operational semantics for a single instruction `inst` in `(env, mem)`.
    Note: non-immediate arithmetic with `imm ≠ 0` models checked BigInt / RC-guarded ops
    that may trap with `.checkedBigIntTrap`. -/
def evalInst (env : Env) (mem : Mem) (inst : Inst) : Outcome :=
  match inst.op with
  | .constI64 => .val inst.imm
  | .rodataAddr => .val inst.imm
  | .add =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (env inst.a0 + env inst.a1)
  | .sub =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (env inst.a0 - env inst.a1)
  | .mul =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (env inst.a0 * env inst.a1)
  | .neg =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (-(env inst.a0))
  | .bitAnd =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (bitAndModel (env inst.a0) (env inst.a1))
  | .bitOr =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (bitOrModel (env inst.a0) (env inst.a1))
  | .bitXor =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (bitXorModel (env inst.a0) (env inst.a1))
  | .select =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (if env inst.a0 != 0 then env inst.a1 else env inst.a2)
  | .f64ToBits =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (env inst.a0)
  | .f64FromBits =>
      if inst.imm != 0 then .trap .checkedBigIntTrap
      else .val (env inst.a0)
  | .sdiv =>
      let a := env inst.a0
      let b := env inst.a1
      if b == 0 then .trap .divByZero
      else if a == INT64_MIN && b == -1 then .trap .signedOverflow
      else .val (a / b)
  | .srem =>
      let a := env inst.a0
      let b := env inst.a1
      if b == 0 then .trap .divByZero
      else if a == INT64_MIN && b == -1 then .trap .signedOverflow
      else .val (a % b)
  | .loadI64 =>
      if decide (0 ≤ inst.imm) && decide (inst.imm ≤ MAX_SAFE_DISP) && decide (inst.imm % 8 = 0) then
        .val (mem (Int.toNat (env inst.a0)) (Int.toNat inst.imm))
      else
        .trap .memFault
  | .storeI64 => .val 0
  | .call => .trap .memFault
  | .wipe => .val 0

/-- Memory update induced by executing `inst` in `(env, mem)`. -/
def execMem (env : Env) (mem : Mem) (inst : Inst) : Mem :=
  match inst.op with
  | .storeI64 =>
      let base := Int.toNat (env inst.a0)
      let disp := Int.toNat inst.imm
      let v := env inst.a1
      fun b d => if b == base && d == disp then v else mem b d
  | .call => fun _ _ => 0
  | .wipe => fun _ _ => 0
  | _ => mem

/-- Register environment update `env[r ↦ v]`. -/
def envUpdate (env : Env) (r : Nat) (v : Int) : Env :=
  fun x => if x == r then v else env x

theorem envUpdate_same (env : Env) (r : Nat) (v : Int) :
    envUpdate env r v r = v := by
  simp [envUpdate]

theorem envUpdate_other (env : Env) (r x : Nat) (v : Int) (hne : x ≠ r) :
    envUpdate env r v x = env x := by
  have h : (x == r) = false := beq_false_of_ne hne
  simp [envUpdate, h]

/-- **Theorem 1.1 (`hoistable_pure_total`)**:
    Every instruction accepted by `isHoistablePure` is total and NEVER traps under any
    register environment or memory state. -/
theorem hoistable_pure_total (env : Env) (mem : Mem) (inst : Inst)
    (hp : isHoistablePure inst.op inst.imm = true) :
    ∃ v : Int, evalInst env mem inst = .val v := by
  cases hop : inst.op <;> simp [isHoistablePure, isImmOp, hop] at hp
  all_goals
    simp [evalInst, hop, hp]

/-- **Theorem 1.2 (`hoistable_pure_mem_independent`)**:
    Every instruction accepted by `isHoistablePure` produces the exact same outcome
    regardless of memory state (`mem₁` vs `mem₂`), and does not mutate memory. -/
theorem hoistable_pure_mem_independent (env : Env) (mem₁ mem₂ : Mem) (inst : Inst)
    (hp : isHoistablePure inst.op inst.imm = true) :
    evalInst env mem₁ inst = evalInst env mem₂ inst ∧ execMem env mem₁ inst = mem₁ := by
  cases hop : inst.op <;> simp [isHoistablePure, isImmOp, hop] at hp
  all_goals
    constructor
    · simp [evalInst, hop]
    · simp [execMem, hop]

/-- **Theorem 1.3 (`hoistable_pure_deterministic`)**:
    If two environments `env₁` and `env₂` agree on `inst.a0`, `inst.a1`, `inst.a2`, then
    any `isHoistablePure` instruction evaluates to the exact same value in both environments. -/
theorem hoistable_pure_deterministic (env₁ env₂ : Env) (mem₁ mem₂ : Mem) (inst : Inst)
    (hp : isHoistablePure inst.op inst.imm = true)
    (h0 : env₁ inst.a0 = env₂ inst.a0)
    (h1 : env₁ inst.a1 = env₂ inst.a1)
    (h2 : env₁ inst.a2 = env₂ inst.a2) :
    evalInst env₁ mem₁ inst = evalInst env₂ mem₂ inst := by
  cases hop : inst.op <;> simp [isHoistablePure, isImmOp, hop] at hp
  all_goals
    simp [evalInst, hop, h0, h1, h2]

/-- **Theorem 1.4 (`hoistable_pure_implies_pure_gvn`)**:
    Every hoistable pure instruction is also GVN-eligible. -/
theorem hoistable_pure_implies_pure_gvn (op : Opcode) (im : Int)
    (hp : isHoistablePure op im = true) :
    isPureGvn op im = true := hp

/-- **Theorem 1.5 (`div_trap_not_hoistable`)**:
    Integer division and remainder (`sdiv`, `srem`) are NEVER unconditionally hoistable. -/
theorem div_trap_not_hoistable (op : Opcode) (im : Int)
    (hd : isDivTrapOp op = true) :
    isHoistablePure op im = false := by
  cases op <;> simp [isDivTrapOp] at hd <;> simp [isHoistablePure, isImmOp]

/-- **Theorem 1.6 (`checked_imm_not_hoistable`)**:
    Any non-immediate instruction carrying a non-zero immediate flag (e.g., `IR_INT_CHECKED`
    or `IR_INT_RC_GUARD` in `S28`) is strictly rejected by `isHoistablePure`. -/
theorem checked_imm_not_hoistable (op : Opcode) (im : Int)
    (hni : isImmOp op = false) (hne : im ≠ 0) :
    isHoistablePure op im = false := by
  have hb : (im != 0) = true := bne_iff_ne.mpr hne
  simp [isHoistablePure, hni, hb]

/-- **Theorem 1.7 (`comm_op_eval_symm`)**:
    Swapping `(a0, a1)` on a commutative pure instruction preserves its exact semantics. -/
theorem comm_op_eval_symm (env : Env) (mem : Mem) (inst : Inst)
    (hc : isCommOp inst.op = true) :
    evalInst env mem { inst with a0 := inst.a1, a1 := inst.a0 } = evalInst env mem inst := by
  cases hop : inst.op <;> simp [isCommOp, hop] at hc
  · simp only [evalInst, hop]
    split
    · rfl
    · congr 1; exact Int.add_comm (env inst.a1) (env inst.a0)
  · simp only [evalInst, hop]
    split
    · rfl
    · congr 1; exact Int.mul_comm (env inst.a1) (env inst.a0)
  · simp only [evalInst, hop]
    split
    · rfl
    · congr 1; exact bitAndModel_comm (env inst.a1) (env inst.a0)
  · simp only [evalInst, hop]
    split
    · rfl
    · congr 1; exact bitOrModel_comm (env inst.a1) (env inst.a0)
  · simp only [evalInst, hop]
    split
    · rfl
    · congr 1; exact bitXorModel_comm (env inst.a1) (env inst.a0)

/-! ============================================================================
    Part 2: Dominance, DFS Intervals, Scoped GVN, & Algebraic Identities
    ============================================================================ -/

/-- Dominator-tree DFS entry/exit interval `(tin, tout)` mirroring `DomTree` in `ir_dom.zed`. -/
structure DomInterval where
  tin  : Nat
  tout : Nat
  deriving DecidableEq, Repr

/-- Interval dominance test: `d` dominates `u` iff `[u.tin, u.tout] ⊆ [d.tin, d.tout]`. -/
def domInterval (d u : DomInterval) : Bool :=
  decide (d.tin ≤ u.tin) && decide (u.tout ≤ d.tout)

/-- **Theorem 2.1 (`domInterval_refl`)**: Interval dominance is reflexive. -/
theorem domInterval_refl (d : DomInterval) : domInterval d d = true := by
  simp [domInterval]

/-- **Theorem 2.2 (`domInterval_trans`)**: Interval dominance is transitive. -/
theorem domInterval_trans (a b c : DomInterval)
    (hab : domInterval a b = true) (hbc : domInterval b c = true) :
    domInterval a c = true := by
  simp only [domInterval, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨Nat.le_trans hab.1 hbc.1, Nat.le_trans hbc.2 hab.2⟩

/-- **Theorem 2.3 (`domInterval_antisymm`)**: Mutual interval dominance implies identical intervals. -/
theorem domInterval_antisymm (a b : DomInterval)
    (hab : domInterval a b = true) (hba : domInterval b a = true) :
    a = b := by
  simp only [domInterval, Bool.and_eq_true, decide_eq_true_eq] at *
  cases a; cases b
  simp only [DomInterval.mk.injEq] at *
  exact ⟨Nat.le_antisymm hab.1 hba.1, Nat.le_antisymm hba.2 hab.2⟩

/-- Directed CFG edge relation and path-based dominance. -/
abbrev BlockId := Nat

/-- A valid execution path in `succ` from `src` to `dst` (as a non-empty list of visited blocks). -/
inductive CfgPath (succ : BlockId → BlockId → Prop) : BlockId → BlockId → List BlockId → Prop where
  | single (b : BlockId) : CfgPath succ b b [b]
  | step {a b c : BlockId} {p : List BlockId} :
      succ a b → CfgPath succ b c p → CfgPath succ a c (a :: p)

/-- Graph-theoretic dominance: `d` dominates `u` from `entry` iff every path `entry →* u` visits `d`. -/
def Dominates (succ : BlockId → BlockId → Prop) (entry d u : BlockId) : Prop :=
  ∀ p, CfgPath succ entry u p → d ∈ p

/-- **Theorem 2.4 (`dominates_refl`)**: Every block dominates itself. -/
theorem dominates_refl (succ : BlockId → BlockId → Prop) (entry b : BlockId) :
    Dominates succ entry b b := by
  intro p hp
  induction hp with
  | single _ => exact List.Mem.head _
  | step _ _ ih => exact List.Mem.tail _ ih

/-- Prefix extraction lemma: if `m ∈ p` along a `CfgPath entry u p`, there is a prefix path `entry →* m`
    whose nodes are a subset of `p`. -/
theorem cfgPath_prefix {succ : BlockId → BlockId → Prop} {entry u m : BlockId} {p : List BlockId}
    (hp : CfgPath succ entry u p) (hm : m ∈ p) :
    ∃ q, CfgPath succ entry m q ∧ ∀ x, x ∈ q → x ∈ p := by
  induction hp with
  | single b =>
      cases hm with
      | head => exact ⟨[m], CfgPath.single m, fun _ hx => hx⟩
      | tail _ h => cases h
  | @step a b c rest hstep hrest ih =>
      cases hm with
      | head =>
          refine ⟨[m], CfgPath.single m, fun x hx => ?_⟩
          cases hx with
          | head => exact List.Mem.head _
          | tail _ h => cases h
      | tail _ hmem =>
          obtain ⟨q, hq, hsub⟩ := ih hmem
          refine ⟨a :: q, CfgPath.step hstep hq, fun x hx => ?_⟩
          cases hx with
          | head => exact List.Mem.head _
          | tail _ hxq => exact List.Mem.tail _ (hsub x hxq)

/-- **Theorem 2.5 (`dominates_trans`)**: Graph-theoretic dominance is transitive. -/
theorem dominates_trans (succ : BlockId → BlockId → Prop) (entry a b c : BlockId)
    (hab : Dominates succ entry a b) (hbc : Dominates succ entry b c) :
    Dominates succ entry a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  obtain ⟨q, hq, hsub⟩ := cfgPath_prefix hp hb
  exact hsub a (hab q hq)

/-- Well-formed DFS tree nesting invariant for dominator-tree preorder walks (`pop_gvn_scopes`):
    any two intervals either nest (`domInterval a b` or `domInterval b a`) or are disjoint
    (`a.tout < b.tin ∨ b.tout < a.tin`). -/
def DfsTreeNested (iv : BlockId → DomInterval) : Prop :=
  ∀ a b, a ≠ b →
    domInterval (iv a) (iv b) = true ∨
    domInterval (iv b) (iv a) = true ∨
    (iv a).tout < (iv b).tin ∨
    (iv b).tout < (iv a).tin

/-- **Theorem 2.6 (`gvn_scope_pop_dominates`)**:
    In a well-formed dominator-tree DFS preorder walk (`pop_gvn_scopes` in
    `ir_opt_v11_gvn_pre_hoist.zed`), if block `s` was pushed earlier than `b`
    (`(iv s).tin < (iv b).tin`) and was NOT popped upon entering `b` (`¬ ((iv s).tout < (iv b).tin)`),
    then `s` dominates `b` (`domInterval (iv s) (iv b) = true`). -/
theorem gvn_scope_pop_dominates (iv : BlockId → DomInterval)
    (hwf : ∀ x, (iv x).tin ≤ (iv x).tout)
    (hnest : DfsTreeNested iv) (s b : BlockId)
    (hpre : (iv s).tin < (iv b).tin)
    (hnotpop : ¬ ((iv s).tout < (iv b).tin)) :
    domInterval (iv s) (iv b) = true := by
  have hne : s ≠ b := by
    intro heq; subst heq; exact Nat.lt_irrefl _ hpre
  rcases hnest s b hne with hdom | hrev | hdisj1 | hdisj2
  · exact hdom
  · simp only [domInterval, Bool.and_eq_true, decide_eq_true_eq] at hrev
    omega
  · exact absurd hdisj1 hnotpop
  · have hb : (iv b).tin ≤ (iv b).tout := hwf b
    omega

/-- Canonical GVN expression key (mirrors `v11_gvn_expr_key` with commutative sorting). -/
structure GvnKey where
  op  : Opcode
  a0  : Nat
  a1  : Nat
  a2  : Nat
  imm : Int
  deriving DecidableEq, Repr

/-- Computes the canonical GVN key for `inst`, sorting `(a0, a1)` on commutative ops. -/
def canonicalKey (inst : Inst) : GvnKey :=
  let (n0, n1) :=
    if isCommOp inst.op && decide (inst.a1 < inst.a0) then (inst.a1, inst.a0)
    else (inst.a0, inst.a1)
  let imk := if isImmOp inst.op then inst.imm else 0
  { op := inst.op, a0 := n0, a1 := n1, a2 := inst.a2, imm := imk }

/-- SSA preservation step: executing a list of instructions whose destinations are disjoint from
    a set of already-defined registers preserves the values of all those registers. -/
def execTracePure (env : Env) (mem : Mem) : List Inst → Option (Env × Mem)
  | [] => some (env, mem)
  | i :: rest =>
      match evalInst env mem i with
      | .trap _ => none
      | .val v => execTracePure (envUpdate env i.dst v) (execMem env mem i) rest

/-- **Theorem 2.7 (`ssa_env_agreement_along_trace`)**:
    In SSA form, if a register `r` is never overwritten by any instruction in `trace`
    (`∀ i ∈ trace, i.dst ≠ r`), then executing `trace` from `(env, mem)` to `(env', mem')`
    preserves `env' r = env r`. -/
theorem ssa_env_agreement_along_trace (r : Nat) (trace : List Inst)
    (env env' : Env) (mem mem' : Mem)
    (hfresh : ∀ i, i ∈ trace → i.dst ≠ r)
    (hexec : execTracePure env mem trace = some (env', mem')) :
    env' r = env r := by
  induction trace generalizing env mem with
  | nil =>
      simp [execTracePure] at hexec
      rcases hexec with ⟨rfl, _⟩
      rfl
  | cons hd tl ih =>
      simp only [execTracePure] at hexec
      cases hev : evalInst env mem hd with
      | trap k => simp [hev] at hexec
      | val v =>
          simp [hev] at hexec
          have hhd : hd.dst ≠ r := hfresh hd (List.Mem.head _)
          have htl : ∀ i, i ∈ tl → i.dst ≠ r := fun i hi => hfresh i (List.Mem.tail _ hi)
          have hrec := ih (envUpdate env hd.dst v) (execMem env mem hd) htl hexec
          rw [hrec, envUpdate_other env hd.dst r v (Ne.symm hhd)]

/-- **Theorem 2.8 (`hoistable_pure_canonicalKey_eval_eq`)**:
    If two `isHoistablePure` instructions `i₁` and `i₂` have the same `canonicalKey`
    (modulo commutative operand order) and environments `env_u`, `env_d` agree on their
    operands, then `evalInst env_u mem_u i₂ = evalInst env_d mem_d i₁`. -/
theorem hoistable_pure_canonicalKey_eval_eq (i₁ i₂ : Inst)
    (env_d env_u : Env) (mem_d mem_u : Mem)
    (hp1 : isHoistablePure i₁.op i₁.imm = true)
    (hp2 : isHoistablePure i₂.op i₂.imm = true)
    (hkey : canonicalKey i₁ = canonicalKey i₂)
    (hagree : ∀ r, (r = i₁.a0 ∨ r = i₁.a1 ∨ r = i₁.a2 ∨ r = i₂.a0 ∨ r = i₂.a1 ∨ r = i₂.a2) →
                   env_u r = env_d r) :
    evalInst env_u mem_u i₂ = evalInst env_d mem_d i₁ := by
  unfold canonicalKey at hkey
  simp only [GvnKey.mk.injEq] at hkey
  rcases hkey with ⟨hop, ha0, ha1, ha2, himm⟩
  have him_eq : i₂.imm = i₁.imm := by
    by_cases himop : isImmOp i₁.op = true
    · have himop2 : isImmOp i₂.op = true := by rw [← hop]; exact himop
      simp [himop, himop2] at himm
      exact himm.symm
    · have hni1 : isImmOp i₁.op = false := Bool.eq_false_iff.mpr himop
      have hni2 : isImmOp i₂.op = false := by rw [← hop]; exact hni1
      have hz1 : i₁.imm = 0 := by
        simp [isHoistablePure, hni1] at hp1
        exact hp1.1
      have hz2 : i₂.imm = 0 := by
        simp [isHoistablePure, hni2] at hp2
        exact hp2.1
      rw [hz1, hz2]
  by_cases hcomm : isCommOp i₁.op = true
  · have hcomm2 : isCommOp i₂.op = true := by rw [← hop]; exact hcomm
    simp only [hcomm, hcomm2, Bool.true_and] at ha0 ha1
    by_cases hlt1 : i₁.a1 < i₁.a0 <;> by_cases hlt2 : i₂.a1 < i₂.a0
    · simp [hlt1, hlt2] at ha0 ha1
      cases i₁; cases i₂
      simp only at hop him_eq ha0 ha1 ha2 hp1 hp2
      subst hop; subst him_eq; subst ha0; subst ha1; subst ha2
      exact hoistable_pure_deterministic env_u env_d mem_u mem_d _ hp1
        (hagree _ (Or.inl rfl)) (hagree _ (Or.inr (Or.inl rfl))) (hagree _ (Or.inr (Or.inr (Or.inl rfl))))
    · simp [hlt1, hlt2] at ha0 ha1
      have hsw := comm_op_eval_symm env_u mem_u i₂ hcomm2
      rw [← hsw]
      cases i₁; cases i₂
      simp only at hop him_eq ha0 ha1 ha2 hp1 hp2 hcomm2
      subst hop; subst him_eq; subst ha0; subst ha1; subst ha2
      exact hoistable_pure_deterministic env_u env_d mem_u mem_d _ hp1
        (hagree _ (Or.inl rfl)) (hagree _ (Or.inr (Or.inl rfl))) (hagree _ (Or.inr (Or.inr (Or.inl rfl))))
    · simp [hlt1, hlt2] at ha0 ha1
      have hsw := comm_op_eval_symm env_u mem_u i₂ hcomm2
      rw [← hsw]
      cases i₁; cases i₂
      simp only at hop him_eq ha0 ha1 ha2 hp1 hp2 hcomm2
      subst hop; subst him_eq; subst ha0; subst ha1; subst ha2
      exact hoistable_pure_deterministic env_u env_d mem_u mem_d _ hp1
        (hagree _ (Or.inl rfl)) (hagree _ (Or.inr (Or.inl rfl))) (hagree _ (Or.inr (Or.inr (Or.inl rfl))))
    · simp [hlt1, hlt2] at ha0 ha1
      cases i₁; cases i₂
      simp only at hop him_eq ha0 ha1 ha2 hp1 hp2
      subst hop; subst him_eq; subst ha0; subst ha1; subst ha2
      exact hoistable_pure_deterministic env_u env_d mem_u mem_d _ hp1
        (hagree _ (Or.inl rfl)) (hagree _ (Or.inr (Or.inl rfl))) (hagree _ (Or.inr (Or.inr (Or.inl rfl))))
  · have hnc1 : isCommOp i₁.op = false := Bool.eq_false_iff.mpr hcomm
    have hnc2 : isCommOp i₂.op = false := by rw [← hop]; exact hnc1
    simp only [hnc1, hnc2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ha0 ha1
    cases i₁; cases i₂
    simp only at hop him_eq ha0 ha1 ha2 hp1 hp2
    subst hop; subst him_eq; subst ha0; subst ha1; subst ha2
    exact hoistable_pure_deterministic env_u env_d mem_u mem_d _ hp1
      (hagree _ (Or.inl rfl)) (hagree _ (Or.inr (Or.inl rfl))) (hagree _ (Or.inr (Or.inr (Or.inl rfl))))

/-- **Theorem 2.9 (`dom_gvn_pure_elim_sound`)**:
    Core Dominator-Tree GVN Soundness:
    If pure instruction `i₁` executes at a dominating block `d` yielding `.val (env_u i₁.dst)`
    and `i₂` at dominated block `u` shares `canonicalKey i₁ = canonicalKey i₂` with SSA-invariant
    operands, then replacing `i₂` with an alias to `i₁.dst` preserves the exact observable value. -/
theorem dom_gvn_pure_elim_sound (i₁ i₂ : Inst)
    (env_d env_u : Env) (mem_d mem_u : Mem)
    (hp1 : isHoistablePure i₁.op i₁.imm = true)
    (hp2 : isHoistablePure i₂.op i₂.imm = true)
    (hkey : canonicalKey i₁ = canonicalKey i₂)
    (hagree : ∀ r, (r = i₁.a0 ∨ r = i₁.a1 ∨ r = i₁.a2 ∨ r = i₂.a0 ∨ r = i₂.a1 ∨ r = i₂.a2) →
                   env_u r = env_d r)
    (hdst : evalInst env_d mem_d i₁ = .val (env_u i₁.dst)) :
    evalInst env_u mem_u i₂ = .val (env_u i₁.dst) := by
  rw [← hdst]
  exact hoistable_pure_canonicalKey_eval_eq i₁ i₂ env_d env_u mem_d mem_u hp1 hp2 hkey hagree

/-- **Theorem 2.10 (`gvn_simplify_id_sound`)**:
    Algebraic identity simplifications matching `v11_gvn_simplify_id` preserve exact integer values:
    `x + 0 = x`, `0 + x = x`, `x - 0 = x`, `x - x = 0`, `x * 1 = x`, `1 * x = x`, `x * 0 = 0`,
    `0 * x = 0`, `-(-x) = x`, `select c x x = x`, `select 0 x y = y`, and `select c x y = x` (`c ≠ 0`). -/
theorem gvn_simplify_id_sound (x y c : Int) (hc : c ≠ 0) :
    (x + 0 = x) ∧
    (0 + x = x) ∧
    (x - 0 = x) ∧
    (x - x = 0) ∧
    (x * 1 = x) ∧
    (1 * x = x) ∧
    (x * 0 = 0) ∧
    (0 * x = 0) ∧
    (-(-x) = x) ∧
    ((if c != 0 then x else x) = x) ∧
    ((if (0 : Int) != 0 then x else y) = y) ∧
    ((if c != 0 then x else y) = x) := by
  have hcb : (c != 0) = true := bne_iff_ne.mpr hc
  refine ⟨Int.add_zero x, Int.zero_add x, Int.sub_zero x, Int.sub_self x,
          Int.mul_one x, Int.one_mul x, Int.mul_zero x, Int.zero_mul x,
          Int.neg_neg x, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [hcb]

/-! ============================================================================
    Part 3: Diamond PRE, Loop-Invariant PRE, Guarded Division Hoisting,
            Memory-Epoch RLE/Forwarding, & `@cryptosafe` Isolation
    ============================================================================ -/

/-- A diamond CFG fragment (`br_if cond b1 b2`) where header `p` branches to two arms `arm1`, `arm2`,
    each computing a candidate instruction `i1` / `i2` before merging into a continuation `cont`. -/
def evalDiamondOrig (env : Env) (mem : Mem) (cond : Int) (i1 i2 : Inst)
    (cont : Int → Outcome) : Outcome :=
  if cond != 0 then
    match evalInst env mem i1 with
    | .trap k => .trap k
    | .val v => cont v
  else
    match evalInst env mem i2 with
    | .trap k => .trap k
    | .val v => cont v

/-- Transformed diamond after Diamond PRE hoists `i1` into dominating header `p` before `br_if`,
    aliasing both arms to the hoisted result. -/
def evalDiamondHoisted (env : Env) (mem : Mem) (cond : Int) (iHoist : Inst)
    (cont : Int → Outcome) : Outcome :=
  match evalInst env mem iHoist with
  | .trap k => .trap k
  | .val v =>
      if cond != 0 then cont v else cont v

/-- **Theorem 3.1 (`diamond_pre_pure_hoist_sound`)**:
    Diamond PRE Soundness for Pure Expressions (`run_diamond_pre`):
    If `i1` and `i2` are `isHoistablePure` instructions with identical `canonicalKey` (modulo
    commutativity) whose operands are available in dominating header `p`, then hoisting `i1`
    above `br_if` preserves the exact observable `Outcome` (both value and trap behavior) on
    every branch outcome `cond : Int`. -/
theorem diamond_pre_pure_hoist_sound (env : Env) (mem : Mem) (cond : Int)
    (i1 i2 : Inst) (cont : Int → Outcome)
    (hp1 : isHoistablePure i1.op i1.imm = true)
    (hp2 : isHoistablePure i2.op i2.imm = true)
    (hkey : canonicalKey i1 = canonicalKey i2) :
    evalDiamondHoisted env mem cond i1 cont = evalDiamondOrig env mem cond i1 i2 cont := by
  obtain ⟨v1, hv1⟩ := hoistable_pure_total env mem i1 hp1
  have hv2 : evalInst env mem i2 = .val v1 := by
    rw [← hv1]
    exact hoistable_pure_canonicalKey_eval_eq i1 i2 env env mem mem hp1 hp2 hkey (fun _ _ => rfl)
  unfold evalDiamondHoisted evalDiamondOrig
  rw [hv1, hv2]

/-- **Theorem 3.2 (`diamond_pre_anticipatable_div_sound`)**:
    Anticipatable Division/Remainder Hoisting in a Diamond:
    If the exact same division/remainder instruction `iDiv` is the first potentially trapping
    operation on BOTH arms of `br_if` (with operands dominating `p`), then hoisting `iDiv`
    to `p` preserves BOTH normal values AND exact trap outcomes (`.trap .divByZero` or
    `.trap .signedOverflow`), because whichever arm `br_if` takes would immediately execute `iDiv`. -/
theorem diamond_pre_anticipatable_div_sound (env : Env) (mem : Mem) (cond : Int)
    (iDiv : Inst) (cont : Int → Outcome) :
    evalDiamondHoisted env mem cond iDiv cont = evalDiamondOrig env mem cond iDiv iDiv cont := by
  unfold evalDiamondHoisted evalDiamondOrig
  cases evalInst env mem iDiv <;> simp

/-- **Theorem 3.3 (`guarded_div_hoist_preserves_val_and_no_trap`)**:
    Trap/Division Precondition Preservation:
    If a dominating guard establishes `divSafe (env iDiv.a0) (env iDiv.a1)` (i.e., divisor `≠ 0`
    and not `(INT64_MIN, -1)`), then evaluating `sdiv` or `srem` at the dominating block `p`
    NEVER traps and returns the exact quotient/remainder value. -/
theorem guarded_div_hoist_preserves_val_and_no_trap (env : Env) (mem : Mem) (iDiv : Inst)
    (hd : isDivTrapOp iDiv.op = true)
    (hsafe : divSafe (env iDiv.a0) (env iDiv.a1)) :
    (iDiv.op = .sdiv ∧ evalInst env mem iDiv = .val (env iDiv.a0 / env iDiv.a1)) ∨
    (iDiv.op = .srem ∧ evalInst env mem iDiv = .val (env iDiv.a0 % env iDiv.a1)) := by
  rcases hsafe with ⟨hnez, hnoovf⟩
  have hbz : (env iDiv.a1 == 0) = false := beq_false_of_ne hnez
  have hbovf : ((env iDiv.a0 == INT64_MIN) && (env iDiv.a1 == -1)) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases h1 : env iDiv.a0 = INT64_MIN
    · right
      apply beq_false_of_ne
      intro h2
      exact hnoovf ⟨h1, h2⟩
    · left
      exact beq_false_of_ne h1
  cases hop : iDiv.op <;> simp [isDivTrapOp, hop] at hd
  · left
    refine ⟨rfl, ?_⟩
    simp [evalInst, hop, hbz, hbovf]
  · right
    refine ⟨rfl, ?_⟩
    simp [evalInst, hop, hbz, hbovf]

/-- Loop execution model for Loop-Invariant PRE (`run_loop_pre_round`):
    Executes `n` iterations of a loop body where each iteration evaluates loop-invariant
    instruction `inv` and accumulates its result into `acc` via pure step `step`. -/
def evalLoopOrig (env : Env) (mem : Mem) (inv : Inst) (step : Int → Int → Int) :
    Nat → Int → Outcome
  | 0, acc => .val acc
  | n + 1, acc =>
      match evalInst env mem inv with
      | .trap k => .trap k
      | .val v => evalLoopOrig env mem inv step n (step acc v)

/-- Transformed loop after Loop-Invariant PRE hoists `inv` into the dominating preheader `pre`,
    evaluating `inv` once before entering the `n`-iteration loop. -/
def evalLoopHoistedLoop (v : Int) (step : Int → Int → Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => evalLoopHoistedLoop v step n (step acc v)

def evalLoopHoisted (env : Env) (mem : Mem) (inv : Inst) (step : Int → Int → Int)
    (n : Nat) (acc : Int) : Outcome :=
  match evalInst env mem inv with
  | .trap k => .trap k
  | .val v => .val (evalLoopHoistedLoop v step n acc)

/-- **Theorem 3.4 (`loop_pre_pure_hoist_sound`)**:
    Loop-Invariant PRE Soundness for Pure Expressions (`run_loop_pre_round`):
    For ANY `isHoistablePure` loop-invariant instruction `inv` whose operands are outside the loop
    and dominate the preheader `pre`, hoisting `inv` into `pre` preserves the exact observable
    `Outcome` for EVERY trip count `n : Nat` — including `n = 0` (zero-trip loops)! -/
theorem loop_pre_pure_hoist_sound (env : Env) (mem : Mem) (inv : Inst)
    (step : Int → Int → Int) (n : Nat) (acc : Int)
    (hp : isHoistablePure inv.op inv.imm = true) :
    evalLoopHoisted env mem inv step n acc = evalLoopOrig env mem inv step n acc := by
  obtain ⟨v, hv⟩ := hoistable_pure_total env mem inv hp
  unfold evalLoopHoisted
  rw [hv]
  induction n generalizing acc with
  | zero =>
      simp [evalLoopHoistedLoop, evalLoopOrig]
  | succ k ih =>
      simp only [evalLoopHoistedLoop, evalLoopOrig, hv]
      exact ih (step acc v)

/-- **Theorem 3.5 (`loop_pre_safe_load_hoist_sound`)**:
    Loop-Invariant Safe Load Hoisting (`ld_ok` in `run_loop_pre_round`):
    If `inv` is a `isSafeLoad` in the loop header and the loop contains NO clobbers (`mem` is
    invariant across iterations), then hoisting `inv` into the preheader preserves the exact
    loaded value across all `n` iterations (even for `n = 0`, because `isSafeLoad` guarantees
    aligned in-bounds displacement so `evalInst` never returns `.trap .memFault`). -/
theorem loop_pre_safe_load_hoist_sound (env : Env) (mem : Mem) (inv : Inst)
    (step : Int → Int → Int) (n : Nat) (acc : Int)
    (hld : isSafeLoad inv = true) :
    evalLoopHoisted env mem inv step n acc = evalLoopOrig env mem inv step n acc := by
  unfold isSafeLoad at hld
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hld
  rcases hld with ⟨⟨⟨⟨⟨hop, _⟩, _⟩, hge⟩, hle⟩, hmod⟩
  cases h : inv.op <;> simp [isLoadOp, h] at hop
  have hev : evalInst env mem inv = .val (mem (Int.toNat (env inv.a0)) (Int.toNat inv.imm)) := by
    simp [evalInst, h, hge, hle, hmod]
  unfold evalLoopHoisted
  rw [hev]
  induction n generalizing acc with
  | zero =>
      simp [evalLoopHoistedLoop, evalLoopOrig]
  | succ k ih =>
      simp only [evalLoopHoistedLoop, evalLoopOrig, hev]
      exact ih (step acc (mem (Int.toNat (env inv.a0)) (Int.toNat inv.imm)))

/-- Executing a sequence of non-clobbering instructions preserves memory identically. -/
theorem non_clobber_trace_preserves_mem (trace : List Inst)
    (env env' : Env) (mem mem' : Mem)
    (hnoclob : ∀ i, i ∈ trace → isClobberOp i.op = false)
    (hexec : execTracePure env mem trace = some (env', mem')) :
    mem' = mem := by
  induction trace generalizing env mem with
  | nil =>
      simp [execTracePure] at hexec
      exact hexec.2.symm
  | cons hd tl ih =>
      simp only [execTracePure] at hexec
      cases hev : evalInst env mem hd with
      | trap k => simp [hev] at hexec
      | val v =>
          simp [hev] at hexec
          have hhd : isClobberOp hd.op = false := hnoclob hd (List.Mem.head _)
          have hmem_eq : execMem env mem hd = mem := by
            cases hop : hd.op <;> simp [isClobberOp, hop] at hhd <;> simp [execMem, hop]
          rw [hmem_eq] at hexec
          exact ih (envUpdate env hd.dst v) mem (fun i hi => hnoclob i (List.Mem.tail _ hi)) hexec

/-- **Theorem 3.6 (`mem_epoch_load_rle_sound`)**:
    Same-Epoch Load RLE Soundness (`step_gvn_mem` in `run_dom_gvn`):
    If two safe loads `l1` and `l2` read the same `(base, disp)` and every instruction executed
    between them is non-clobbering (same memory epoch `gen`), then `l2` returns the exact same
    value as `l1`. -/
theorem mem_epoch_load_rle_sound (l1 l2 : Inst) (trace : List Inst)
    (env1 env2 : Env) (mem1 mem2 : Mem)
    (hld1 : isSafeLoad l1 = true)
    (hld2 : isSafeLoad l2 = true)
    (hbase : env2 l2.a0 = env1 l1.a0)
    (hdisp : l2.imm = l1.imm)
    (hnoclob : ∀ i, i ∈ trace → isClobberOp i.op = false)
    (hexec : execTracePure env1 mem1 trace = some (env2, mem2)) :
    evalInst env2 mem2 l2 = evalInst env1 mem1 l1 := by
  have hmem : mem2 = mem1 := non_clobber_trace_preserves_mem trace env1 env2 mem1 mem2 hnoclob hexec
  rw [hmem]
  unfold isSafeLoad at hld1 hld2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hld1 hld2
  rcases hld1 with ⟨⟨⟨⟨⟨hop1, _⟩, _⟩, hge1⟩, hle1⟩, hmod1⟩
  rcases hld2 with ⟨⟨⟨⟨⟨hop2, _⟩, _⟩, _⟩, _⟩, _⟩
  cases h1 : l1.op <;> simp [isLoadOp, h1] at hop1
  cases h2 : l2.op <;> simp [isLoadOp, h2] at hop2
  simp [evalInst, h1, h2, hge1, hle1, hmod1, hbase, hdisp]

/-- **Theorem 3.7 (`store_to_load_forward_sound`)**:
    Store-to-Load Forwarding Soundness (`step_gvn_mem` in `run_dom_gvn`):
    Immediately after `storeI64` writes `env st.a1` to `(env st.a0, st.imm)`, a safe `loadI64`
    from the same `(base, disp)` in the updated memory `execMem env mem st` returns `.val (env st.a1)`. -/
theorem store_to_load_forward_sound (st ld : Inst) (env : Env) (mem : Mem)
    (hst : st.op = .storeI64)
    (hld : isSafeLoad ld = true)
    (hbase : env ld.a0 = env st.a0)
    (hdisp : ld.imm = st.imm) :
    evalInst env (execMem env mem st) ld = .val (env st.a1) := by
  unfold isSafeLoad at hld
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hld
  rcases hld with ⟨⟨⟨⟨⟨hop, _⟩, _⟩, hge⟩, hle⟩, hmod⟩
  cases h : ld.op <;> simp [isLoadOp, h] at hop
  have hev : evalInst env (execMem env mem st) ld =
      .val (execMem env mem st (Int.toNat (env ld.a0)) (Int.toNat ld.imm)) := by
    simp [evalInst, h, hge, hle, hmod]
  rw [hev, hbase, hdisp]
  simp [execMem, hst]

/-- Function-level eligibility guard mirroring `optimize_v11_gvn_pre_hoist_fn`. -/
structure FnMeta where
  cryptosafe : Bool
  insts      : List Inst
  deriving DecidableEq, Repr

/-- Eligibility predicate for hoisting or GVN-eliminating an instruction `inst`
    (mirrors `!sec && (isHoistablePure || isSafeLoad)` in `ir_opt_v11_gvn_pre_hoist.zed`). -/
def isPreGvnEligible (inst : Inst) : Bool :=
  !inst.secret && !inst.taint && (isHoistablePure inst.op inst.imm || isSafeLoad inst)

/-- Top-level pass wrapper: skips `@cryptosafe` functions verbatim. -/
def applyV11Pass (transform : List Inst → List Inst) (fn : FnMeta) : FnMeta :=
  if fn.cryptosafe then fn else { fn with insts := transform fn.insts }

/-- **Theorem 3.8 (`cryptosafe_fn_untouched`)**:
    Any `@cryptosafe` function is returned byte-for-byte unchanged by the `v11` GVN/PRE pass. -/
theorem cryptosafe_fn_untouched (transform : List Inst → List Inst) (fn : FnMeta)
    (hcs : fn.cryptosafe = true) :
    applyV11Pass transform fn = fn := by
  simp [applyV11Pass, hcs]

/-- **Theorem 3.9 (`secret_inst_never_hoisted`)**:
    Any secret or taint-marked instruction is strictly excluded from GVN/PRE hoisting. -/
theorem secret_inst_never_hoisted (inst : Inst)
    (hsec : inst.secret = true ∨ inst.taint = true) :
    isPreGvnEligible inst = false := by
  unfold isPreGvnEligible
  rcases hsec with hs | ht
  · simp [hs]
  · simp [ht]

/-! ============================================================================
    Part 4: Negative-Control Counterexample Theorems (Guard Necessity)
    ============================================================================ -/

/-- **Theorem 4.1 (`neg_speculative_div_hoist_introduces_spurious_trap`)**:
    Hoisting `sdiv x y` out of a guarded branch (`if y ≠ 0 then x / y else 0`) to the
    dominating header when `y = 0` turns a valid `.val 0` result into `.trap .divByZero`! -/
theorem neg_speculative_div_hoist_introduces_spurious_trap :
    ∃ (env : Env) (mem : Mem) (iDiv iZero : Inst),
      isDivTrapOp iDiv.op = true ∧
      isHoistablePure iDiv.op iDiv.imm = false ∧
      evalDiamondOrig env mem (env 1) iDiv iZero Outcome.val = .val 0 ∧
      evalDiamondHoisted env mem (env 1) iDiv Outcome.val = .trap .divByZero ∧
      evalDiamondHoisted env mem (env 1) iDiv Outcome.val ≠
        evalDiamondOrig env mem (env 1) iDiv iZero Outcome.val := by
  let env : Env := fun r => if r == 0 then 42 else 0
  let mem : Mem := fun _ _ => 0
  let iDiv : Inst := { dst := 2, op := .sdiv, a0 := 0, a1 := 1, a2 := 0, imm := 0 }
  let iZero : Inst := { dst := 3, op := .constI64, a0 := 0, a1 := 0, a2 := 0, imm := 0 }
  refine ⟨env, mem, iDiv, iZero, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- **Theorem 4.2 (`neg_signed_overflow_div_hoist_trap`)**:
    Hoisting `sdiv INT64_MIN (-1)` out of a guarded branch (`if b ≠ -1 then a / b else 0`)
    turns `.val 0` into `.trap .signedOverflow`! -/
theorem neg_signed_overflow_div_hoist_trap :
    ∃ (env : Env) (mem : Mem) (iDiv iZero : Inst),
      evalDiamondOrig env mem (if env 1 != -1 then 1 else 0) iDiv iZero Outcome.val = .val 0 ∧
      evalDiamondHoisted env mem (if env 1 != -1 then 1 else 0) iDiv Outcome.val = .trap .signedOverflow := by
  let env : Env := fun r => if r == 0 then INT64_MIN else -1
  let mem : Mem := fun _ _ => 0
  let iDiv : Inst := { dst := 2, op := .sdiv, a0 := 0, a1 := 1, a2 := 0, imm := 0 }
  let iZero : Inst := { dst := 3, op := .constI64, a0 := 0, a1 := 0, a2 := 0, imm := 0 }
  refine ⟨env, mem, iDiv, iZero, ?_, ?_⟩
  · decide
  · decide

/-- **Theorem 4.3 (`neg_zero_trip_loop_div_hoist_unsound`)**:
    Hoisting `sdiv x y` out of a 0-trip loop (`n = 0`) into the preheader when `y = 0`
    turns a normal `.val 7` return into `.trap .divByZero`! -/
theorem neg_zero_trip_loop_div_hoist_unsound :
    ∃ (env : Env) (mem : Mem) (iDiv : Inst),
      evalLoopOrig env mem iDiv (fun a v => a + v) 0 7 = .val 7 ∧
      evalLoopHoisted env mem iDiv (fun a v => a + v) 0 7 = .trap .divByZero ∧
      evalLoopHoisted env mem iDiv (fun a v => a + v) 0 7 ≠
        evalLoopOrig env mem iDiv (fun a v => a + v) 0 7 := by
  let env : Env := fun r => if r == 0 then 10 else 0
  let mem : Mem := fun _ _ => 0
  let iDiv : Inst := { dst := 2, op := .sdiv, a0 := 0, a1 := 1, a2 := 0, imm := 0 }
  refine ⟨env, mem, iDiv, rfl, ?_, ?_⟩
  · decide
  · decide

/-- **Theorem 4.4 (`neg_nondominating_gvn_unsound`)**:
    In a diamond CFG `0 → {1, 2} → 3`, sibling block `1` does NOT dominate merge block `3`
    (path `[0, 2, 3]` bypasses `1`), so reusing a value defined only in block `1` at block `3`
    violates dominance. -/
theorem neg_nondominating_gvn_unsound :
    let succ : BlockId → BlockId → Prop := fun a b =>
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)
    ¬ Dominates succ 0 1 3 := by
  intro succ hdom
  have hp : CfgPath succ 0 3 [0, 2, 3] :=
    CfgPath.step (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (CfgPath.step (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (CfgPath.single 3))
  have hmem := hdom [0, 2, 3] hp
  simp at hmem

/-- **Theorem 4.5 (`neg_clobbered_load_hoist_unsound`)**:
    Hoisting a `loadI64` past a `storeI64` to the same `(base, disp)` observes the stale
    pre-store value `11` instead of the post-store value `99`. -/
theorem neg_clobbered_load_hoist_unsound :
    ∃ (env : Env) (mem : Mem) (st ld : Inst),
      isClobberOp st.op = true ∧
      evalInst env mem ld = .val 11 ∧
      evalInst env (execMem env mem st) ld = .val 99 ∧
      evalInst env mem ld ≠ evalInst env (execMem env mem st) ld := by
  let env : Env := fun r => if r == 0 then 5 else 99
  let mem : Mem := fun b d => if b == 5 && d == 16 then 11 else 0
  let st : Inst := { dst := 2, op := .storeI64, a0 := 0, a1 := 1, a2 := 0, imm := 16 }
  let ld : Inst := { dst := 3, op := .loadI64, a0 := 0, a1 := 0, a2 := 0, imm := 16 }
  refine ⟨env, mem, st, ld, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- **Theorem 4.6 (`neg_checked_bigint_hoist_unsound`)**:
    A checked BigInt `add` carrying `imm = 1` (`IR_INT_CHECKED`) is rejected by `isHoistablePure`,
    because hoisting it above a branch can introduce `.trap .checkedBigIntTrap`. -/
theorem neg_checked_bigint_hoist_unsound :
    let iChecked : Inst := { dst := 2, op := .add, a0 := 0, a1 := 1, a2 := 0, imm := 1 }
    isHoistablePure iChecked.op iChecked.imm = false ∧
    evalInst (fun _ => 5) (fun _ _ => 0) iChecked = .trap .checkedBigIntTrap := by
  decide

/-- **Theorem 4.7 (`neg_secret_tainted_hoist_rejected`)**:
    A pure `add` marked `secret = true` or `taint = true` is rejected by `isPreGvnEligible`. -/
theorem neg_secret_tainted_hoist_rejected :
    let iSec : Inst := { dst := 2, op := .add, a0 := 0, a1 := 1, a2 := 0, imm := 0, secret := true }
    let iTnt : Inst := { dst := 3, op := .mul, a0 := 0, a1 := 1, a2 := 0, imm := 0, taint := true }
    isPreGvnEligible iSec = false ∧ isPreGvnEligible iTnt = false := by
  decide

/-! ============================================================================
    Part 5: Concrete Executable `decide` Witness Theorems (Kernel-Checked `decide` Only)
    ============================================================================ -/

/-- Decidable Diamond PRE eligibility checker for two arm instructions and a dominating header. -/
def checkDiamondPrePair (domHeader domArm1 domArm2 : DomInterval) (i1 i2 : Inst) : Bool :=
  domInterval domHeader domArm1 &&
  domInterval domHeader domArm2 &&
  isPreGvnEligible i1 &&
  isPreGvnEligible i2 &&
  isHoistablePure i1.op i1.imm &&
  isHoistablePure i2.op i2.imm &&
  (canonicalKey i1 == canonicalKey i2)

/-- Decidable Loop-Invariant PRE eligibility checker for preheader + loop header. -/
def checkLoopPreCandidate (domPre domBlk : DomInterval) (inst : Inst) (loopHasClobber : Bool) : Bool :=
  domInterval domPre domBlk &&
  !inst.secret &&
  !inst.taint &&
  (isHoistablePure inst.op inst.imm || (!loopHasClobber && isSafeLoad inst))

/-- Witness 1 (Positive): Diamond PRE accepts commutative `add(r0, r1)` vs `add(r1, r0)`
    under a dominating header `[1, 10]` over arms `[2, 4]` and `[5, 7]`. -/
theorem witness_diamond_pre_comm_add_accept :
    checkDiamondPrePair
      { tin := 1, tout := 10 } { tin := 2, tout := 4 } { tin := 5, tout := 7 }
      { dst := 10, op := .add, a0 := 0, a1 := 1, a2 := 0, imm := 0 }
      { dst := 11, op := .add, a0 := 1, a1 := 0, a2 := 0, imm := 0 } = true := by
  decide

/-- Witness 2 (Positive): Loop-Invariant PRE accepts pure `mul` and clobber-free aligned `loadI64`. -/
theorem witness_loop_pre_pure_and_safe_load_accept :
    checkLoopPreCandidate { tin := 1, tout := 8 } { tin := 2, tout := 6 }
      { dst := 10, op := .mul, a0 := 0, a1 := 1, a2 := 0, imm := 0 } true = true ∧
    checkLoopPreCandidate { tin := 1, tout := 8 } { tin := 2, tout := 6 }
      { dst := 11, op := .loadI64, a0 := 0, a1 := 0, a2 := 0, imm := 24 } false = true := by
  decide

/-- Witness 3 (Negative): Diamond PRE rejects unguarded `sdiv` even when both arms match. -/
theorem witness_diamond_pre_div_reject :
    checkDiamondPrePair
      { tin := 1, tout := 10 } { tin := 2, tout := 4 } { tin := 5, tout := 7 }
      { dst := 10, op := .sdiv, a0 := 0, a1 := 1, a2 := 0, imm := 0 }
      { dst := 11, op := .sdiv, a0 := 0, a1 := 1, a2 := 0, imm := 0 } = false := by
  decide

/-- Witness 4 (Negative): Loop-Invariant PRE rejects `loadI64` when `loopHasClobber = true`
    or when displacement is unaligned (`imm = 3`). -/
theorem witness_loop_pre_clobber_or_unaligned_reject :
    checkLoopPreCandidate { tin := 1, tout := 8 } { tin := 2, tout := 6 }
      { dst := 11, op := .loadI64, a0 := 0, a1 := 0, a2 := 0, imm := 24 } true = false ∧
    checkLoopPreCandidate { tin := 1, tout := 8 } { tin := 2, tout := 6 }
      { dst := 12, op := .loadI64, a0 := 0, a1 := 0, a2 := 0, imm := 3 } false = false := by
  decide

/-- Witness 5 (Negative): Non-dominating sibling interval `[2, 4]` does NOT dominate `[5, 7]`. -/
theorem witness_nondominating_interval_reject :
    domInterval { tin := 2, tout := 4 } { tin := 5, tout := 7 } = false := by
  decide

/-- Witness 6 (Positive/Negative): `divSafeBool` accepts `(42, 7)` and rejects `(42, 0)` and
    `(INT64_MIN, -1)`. -/
theorem witness_div_safe_preconditions :
    divSafeBool 42 7 = true ∧
    divSafeBool 42 0 = false ∧
    divSafeBool INT64_MIN (-1) = false := by
  decide

end ZedVerify.IrOptV11GvnPreHoistSound
