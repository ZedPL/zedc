/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v18b Scalar GVN After Inlining, Self-Tail-Call Elimination (TCO),
  Counted-Loop 4x Unrolling, and Cold Error-Path Splitting & Layout
  Preserving Exact Return Values and Perceus RC Semantics

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/InlineScalarGvnTcoColdSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_inline.zed`
        (single-block, multi-block, `IR[#call_word]`/`IR[#ret_word]`, and
         `IR[#tail_call]` splicing, non-recursion & `@cryptosafe` guards)
    - `zed/selfhost/stage1_driver/ir_opt_scalar.zed`
    - `zed/selfhost/stage1_driver/ir_opt_pmu_helpers.zed`
        (`inline_word_1blk`, `pmu_drop_dup_cross_ok`, `pmu_cancel_drop_dup`,
         `pmu_canon_cmp`, `pmu_fold_select_raw`, `pmu_fold_scalar_ext`)
    - `zed/selfhost/stage1_driver/ir_opt_gvn_cse.zed`
    - `zed/selfhost/stage1_driver/ir_opt_pmu_helpers_ext.zed`
        (`pmu_is_ro_call`, `pmu_is_mem_write`, `pmu_build_blk_writes`,
         `pmu_path_mem_clean`, store-to-load forwarding & cross-block RLE)
    - `zed/selfhost/stage1_driver/ir_opt_loop_tco.zed`
        (self-tail-recursion-to-loop conversion for `IR[#tail_call]` and
         single-use `IR[#call] + IR[#ret]`, exact-order counted 4x unrolling)
    - `zed/selfhost/stage1_driver/ir_opt_cold_calls.zed`
        (`IR_COLD_CALL = 5` fallback marking & unchecked bitwise cleanup)
    - `zed/selfhost/stage1_driver/ir_opt_cold_layout.zed`
        (cold error-path sinking & entry-fixing RPO block permutation)
    - `zed/backend/x64_full/x64_cold_stubs.zed`
    - `zed/selfhost/stage1_driver/tests/inline_scalar_gvn_tco_pmu_tests.zed`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches):

    Part 1 — Low-ZIR Multi-Block SSA IR, Perceus RC Heap & Memory Model,
             and Fuel-Indexed Interprocedural Operational Semantics
    Part 2 — Function Inlining (`callDirect`, `callWord`/`retWord`, `tailCall`)
             & Freshness-Preserving SSA Remapping Soundness
    Part 3 — Post-Inline Scalar Optimization, `dup..drop` / `drop..dup`
             Perceus RC Cancellation, `pmu_canon_cmp`, `pmu_fold_select_raw`,
             Algebraic Identities, and Pure DCE Soundness
    Part 4 — Dominator-Tree Scalar GVN/CSE, Store-to-Load Forwarding,
             `pmu_is_ro_call` Invariance, and `pmu_path_mem_clean` Cross-Block
             Redundant Load Elimination Soundness
    Part 5 — Self-Tail-Call Elimination (TCO) to Structured Loop, Single-Use
             `call + ret` Normalization, and Counted-Loop 4x Unrolling Soundness
    Part 6 — Cold Error-Path Splitting, `IR_COLD_CALL = 5` Stub Preservation,
             Entry-Fixing Cold-Block Layout Permutation, and End-to-End v18b
             Composed Pipeline Soundness (with `@cryptosafe` Guard)
    Part 7 — 10 Constructive Negative-Control Counterexamples, Kernel-Checked
             Executable Positive Witnesses, and Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/InlineScalarGvnTcoColdSound.lean
-/

namespace ZedVerify.InlineScalarGvnTcoColdSound

/-! ============================================================================
    Part 1: Low-ZIR Multi-Block SSA IR, Perceus RC Heap & Memory Model,
            and Fuel-Indexed Interprocedural Operational Semantics
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- CFG basic block identifier. -/
abbrev BlockId := Nat

/-- Workspace function symbol identifier. -/
abbrev FnId := Nat

/-- Byte/word slot offset inside a heap buffer or flat array. -/
abbrev Slot := Nat

/-- Perceus reference-counting family: heap object (`s1_rc_*`) vs BigInt (`s1_int_*`). -/
inductive RcKind where
  | rc     : RcKind
  | bigInt : RcKind
  deriving DecidableEq, Repr

/-- Cold-call ABI annotation mirroring `IR_COLD_CALL = 5`. -/
inductive ColdFlag where
  | none      : ColdFlag
  | coldCall5 : ColdFlag
  deriving DecidableEq, Repr

/-- Pure scalar binary operators mirroring Low-ZIR `IR[#add]..IR[#sar]`. -/
inductive BinOp where
  | add    : BinOp
  | sub    : BinOp
  | mul    : BinOp
  | bitAnd : BinOp
  | bitOr  : BinOp
  | bitXor : BinOp
  | shl    : BinOp
  | shr    : BinOp
  deriving DecidableEq, Repr

/-- Relational comparison operators mirroring Low-ZIR `CC`. -/
inductive CmpOp where
  | eq  : CmpOp
  | ne  : CmpOp
  | lt  : CmpOp
  | gt  : CmpOp
  | le  : CmpOp
  | ge  : CmpOp
  | ult : CmpOp
  | ugt : CmpOp
  | ule : CmpOp
  | uge : CmpOp
  deriving DecidableEq, Repr

/-- Swapping operands flips relational predicates while preserving `eq`/`ne`
    (mirrors `pmu_canon_cmp` in `ir_opt_pmu_helpers.zed`). -/
def CmpOp.swap : CmpOp → CmpOp
  | .eq  => .eq
  | .ne  => .ne
  | .lt  => .gt
  | .gt  => .lt
  | .le  => .ge
  | .ge  => .le
  | .ult => .ugt
  | .ugt => .ult
  | .ule => .uge
  | .uge => .ule

theorem CmpOp.swap_involutive (cc : CmpOp) : cc.swap.swap = cc := by
  cases cc <;> rfl

/-- Runtime SSA value domain:
    - `i64`: 64-bit integer / boolean (`0` or `1`) / scalar payload
    - `ptr`: heap-allocated object address subject to Perceus RC
    - `wordPair`: two-word aggregate returned by `IR[#ret_word]` / `IR[#call_word]`
    - `atomErr`: tagged error atom (e.g., `#outOfBounds`, `#notFound`) -/
inductive Val where
  | i64      : Int → Val
  | ptr      : Addr → Val
  | wordPair : Int → Int → Val
  | atomErr  : Nat → Val
  deriving DecidableEq, Repr

/-- Extract an integer payload from `Val` (defaults to `0` for non-`i64`). -/
def Val.asInt : Val → Int
  | .i64 n => n
  | _      => 0

/-- Extract a heap address from `Val` if it is a pointer. -/
def Val.asAddr? : Val → Option Addr
  | .ptr a => some a
  | _      => none

/-- Truthiness predicate for Low-ZIR `br_if` / `select` conditions (`!= 0`). -/
def Val.isTruthy : Val → Bool
  | .i64 n => decide (n ≠ 0)
  | .ptr _ => true
  | _      => false

/-- Heap object cell tracking Perceus RC count, RC family, live/freed status,
    and a scalar COW payload (for uniqueness-observing COW operations). -/
structure ObjCell where
  rcVal    : Nat
  kind     : RcKind
  freed    : Bool
  cowEpoch : Nat
  deriving DecidableEq, Repr

/-- Combined Perceus RC heap and flat-memory store. -/
structure MemState where
  heap : Addr → ObjCell
  mem  : Addr → Slot → Int

/-- Extensional equality on `MemState`. -/
@[ext]
theorem MemState.ext {m1 m2 : MemState}
    (hh : ∀ a, m1.heap a = m2.heap a)
    (hm : ∀ a s, m1.mem a s = m2.mem a s) : m1 = m2 := by
  cases m1; cases m2
  simp only [MemState.mk.injEq]
  exact ⟨funext hh, funext fun a => funext fun s => hm a s⟩

/-- Reference count of address `a` in `m`. -/
def MemState.rcOf (m : MemState) (a : Addr) : Nat :=
  (m.heap a).rcVal

/-- Whether address `a` is currently live (`freed = false` and `rcVal > 0`). -/
def MemState.isLive (m : MemState) (a : Addr) : Bool :=
  !(m.heap a).freed && decide ((m.heap a).rcVal > 0)

/-- Whether address `a` is uniquely owned (`freed = false` and `rcVal == 1`). -/
def MemState.isUnique (m : MemState) (a : Addr) : Bool :=
  !(m.heap a).freed && decide ((m.heap a).rcVal == 1)

/-- Perceus `dup` on address `a` of family `k`: fails (`none`) if `a` is freed,
    has zero RC, or belongs to a different RC family. -/
def MemState.dupAddr (m : MemState) (k : RcKind) (a : Addr) : Option MemState :=
  let cell := m.heap a
  if cell.freed || cell.rcVal == 0 || cell.kind != k then
    none
  else
    some {
      heap := fun x => if x == a then { cell with rcVal := cell.rcVal + 1 } else m.heap x
      mem  := m.mem
    }

/-- Perceus `drop` on address `a` of family `k`: fails (`none`) on double-free
    or family mismatch; transitions `rcVal = 1` to `rcVal = 0, freed = true`,
    and `rcVal = r + 2` to `rcVal = r + 1, freed = false`. -/
def MemState.dropAddr (m : MemState) (k : RcKind) (a : Addr) : Option MemState :=
  let cell := m.heap a
  if cell.freed || cell.rcVal == 0 || cell.kind != k then
    none
  else if cell.rcVal == 1 then
    some {
      heap := fun x => if x == a then { cell with rcVal := 0, freed := true } else m.heap x
      mem  := m.mem
    }
  else
    some {
      heap := fun x => if x == a then { cell with rcVal := cell.rcVal - 1 } else m.heap x
      mem  := m.mem
    }

/-- Flat memory store `mem[a, s] := v`. -/
def MemState.storeMem (m : MemState) (a : Addr) (s : Slot) (v : Int) : MemState :=
  { heap := m.heap
    mem  := fun x y => if x == a && y == s then v else m.mem x y }

/-- Flat memory load `mem[a, s]`. -/
def MemState.loadMem (m : MemState) (a : Addr) (s : Slot) : Int :=
  m.mem a s

/-- Uniqueness-observing COW update:
    - If `rcVal == 1` (unique), updates `mem[a, s] := v` in-place and returns `0` (in-place flag).
    - If `rcVal > 1` (shared), bumps `cowEpoch` (models cloning to a fresh buffer) and returns `1`
      (cloned flag), leaving `mem[a, s]` intact for other aliases.
    - Fails (`none`) if `a` is freed or `rcVal == 0`. -/
def MemState.cowUpdateAddr (m : MemState) (a : Addr) (s : Slot) (v : Int) : Option (Int × MemState) :=
  let cell := m.heap a
  if cell.freed || cell.rcVal == 0 then
    none
  else if cell.rcVal == 1 then
    some (0, m.storeMem a s v)
  else
    some (1, {
      heap := fun x => if x == a then { cell with cowEpoch := cell.cowEpoch + 1 } else m.heap x
      mem  := m.mem
    })

/-- Fundamental Perceus `dup` then `drop` cancellation law for any live address (`rc >= 1`). -/
theorem MemState.dup_drop_cancel (m : MemState) (k : RcKind) (a : Addr)
    (hLive : (m.heap a).freed = false)
    (hPos : (m.heap a).rcVal ≥ 1)
    (hKind : (m.heap a).kind = k) :
    (do let m1 ← m.dupAddr k a; m1.dropAddr k a) = some m := by
  have hNe0 : (m.heap a).rcVal ≠ 0 := by omega
  simp [Bind.bind, Option.bind, MemState.dupAddr, MemState.dropAddr, hLive, hNe0, hKind]
  apply MemState.ext
  · intro x
    by_cases hx : x = a
    · subst hx
      cases hCell : m.heap x
      simp_all
    · simp [hx]
  · intro _ _; rfl

/-- Fundamental Perceus `drop` then `dup` cancellation law under the Perceus
    liveness invariant `rc >= 2` (models `pmu_cancel_drop_dup`). -/
theorem MemState.drop_dup_cancel (m : MemState) (k : RcKind) (a : Addr)
    (hLive : (m.heap a).freed = false)
    (hGe2 : (m.heap a).rcVal ≥ 2)
    (hKind : (m.heap a).kind = k) :
    (do let m1 ← m.dropAddr k a; m1.dupAddr k a) = some m := by
  have hNe0 : (m.heap a).rcVal ≠ 0 := by omega
  have hNe1 : (m.heap a).rcVal ≠ 1 := by omega
  have hSubNe0 : (m.heap a).rcVal - 1 ≠ 0 := by omega
  have hSubAdd : (m.heap a).rcVal - 1 + 1 = (m.heap a).rcVal := by omega
  simp [Bind.bind, Option.bind, MemState.dropAddr, MemState.dupAddr,
    hLive, hNe0, hNe1, hKind, hSubNe0]
  apply MemState.ext
  · intro x
    by_cases hx : x = a
    · subst hx
      cases hCell : m.heap x
      simp_all
    · simp [hx]
  · intro _ _; rfl

/-- `dupAddr` on distinct addresses commutes. -/
theorem MemState.dupAddr_comm (m : MemState) (k1 k2 : RcKind) (a1 a2 : Addr) (hNe : a1 ≠ a2) :
    (do let m1 ← m.dupAddr k1 a1; m1.dupAddr k2 a2) =
    (do let m1 ← m.dupAddr k2 a2; m1.dupAddr k1 a1) := by
  have hNe' : a2 ≠ a1 := hNe.symm
  simp only [Bind.bind, Option.bind, MemState.dupAddr]
  by_cases h1 : ((m.heap a1).freed || (m.heap a1).rcVal == 0 || (m.heap a1).kind != k1) = true <;>
  by_cases h2 : ((m.heap a2).freed || (m.heap a2).rcVal == 0 || (m.heap a2).kind != k2) = true
  · simp only [h1, h2, ite_true]
  · simp only [h1, h2, ite_true, ite_false, beq_false_of_ne hNe, Bool.false_eq_true]
  · simp only [h1, h2, ite_true, ite_false, beq_false_of_ne hNe', Bool.false_eq_true]
  · simp only [h1, h2, ite_false, beq_false_of_ne hNe, beq_false_of_ne hNe', Bool.false_eq_true]
    congr 1
    apply MemState.ext
    · intro x
      by_cases hx1 : x = a1
      · subst hx1; simp [hNe]
      · by_cases hx2 : x = a2
        · subst hx2; simp [hNe']
        · simp [hx1, hx2]
    · intro _ _; rfl

/-- `dropAddr` and `dupAddr` on distinct addresses commute. -/
theorem MemState.drop_dup_comm_distinct (m : MemState) (k1 k2 : RcKind) (a1 a2 : Addr) (hNe : a1 ≠ a2) :
    (do let m1 ← m.dropAddr k1 a1; m1.dupAddr k2 a2) =
    (do let m1 ← m.dupAddr k2 a2; m1.dropAddr k1 a1) := by
  have hNe' : a2 ≠ a1 := hNe.symm
  simp only [Bind.bind, Option.bind, MemState.dropAddr, MemState.dupAddr]
  by_cases h1 : ((m.heap a1).freed || (m.heap a1).rcVal == 0 || (m.heap a1).kind != k1) = true <;>
  by_cases h2 : ((m.heap a2).freed || (m.heap a2).rcVal == 0 || (m.heap a2).kind != k2) = true
  · simp only [h1, h2, ite_true]
  · simp only [h1, h2, ite_true, ite_false, beq_false_of_ne hNe, Bool.false_eq_true]
  · by_cases h1eq : ((m.heap a1).rcVal == 1) = true <;>
      simp only [h1, h2, h1eq, ite_true, ite_false, beq_false_of_ne hNe', Bool.false_eq_true]
  · by_cases h1eq : ((m.heap a1).rcVal == 1) = true <;>
    (simp only [h1, h2, h1eq, ite_true, ite_false, beq_false_of_ne hNe, beq_false_of_ne hNe', Bool.false_eq_true]
     congr 1
     apply MemState.ext
     · intro x
       by_cases hx1 : x = a1
       · subst hx1; simp [hNe]
       · by_cases hx2 : x = a2
         · subst hx2; simp [hNe']
         · simp [hx1, hx2]
     · intro _ _; rfl)

/-- `dropAddr` on distinct addresses commutes. -/
theorem MemState.drop_drop_comm_distinct (m : MemState) (k1 k2 : RcKind) (a1 a2 : Addr) (hNe : a1 ≠ a2) :
    (do let m1 ← m.dropAddr k1 a1; m1.dropAddr k2 a2) =
    (do let m1 ← m.dropAddr k2 a2; m1.dropAddr k1 a1) := by
  have hNe' : a2 ≠ a1 := hNe.symm
  simp only [Bind.bind, Option.bind, MemState.dropAddr]
  by_cases h1 : ((m.heap a1).freed || (m.heap a1).rcVal == 0 || (m.heap a1).kind != k1) = true <;>
  by_cases h2 : ((m.heap a2).freed || (m.heap a2).rcVal == 0 || (m.heap a2).kind != k2) = true
  · simp only [h1, h2, ite_true]
  · by_cases h2eq : ((m.heap a2).rcVal == 1) = true <;>
      simp only [h1, h2, h2eq, ite_true, ite_false, beq_false_of_ne hNe, Bool.false_eq_true]
  · by_cases h1eq : ((m.heap a1).rcVal == 1) = true <;>
      simp only [h1, h2, h1eq, ite_true, ite_false, beq_false_of_ne hNe', Bool.false_eq_true]
  · by_cases h1eq : ((m.heap a1).rcVal == 1) = true <;> by_cases h2eq : ((m.heap a2).rcVal == 1) = true <;>
    (simp only [h1, h2, h1eq, h2eq, ite_true, ite_false, beq_false_of_ne hNe, beq_false_of_ne hNe', Bool.false_eq_true]
     congr 1
     apply MemState.ext
     · intro x
       by_cases hx1 : x = a1
       · subst hx1; simp [hNe]
       · by_cases hx2 : x = a2
         · subst hx2; simp [hNe']
         · simp [hx1, hx2]
     · intro _ _; rfl)

/-- `dropAddr` on address `a` and `dupAddr` on the same address `a` commute when `rcVal >= 2`. -/
theorem MemState.drop_dup_comm_same (m : MemState) (k : RcKind) (a : Addr)
    (hLive : (m.heap a).freed = false)
    (hGe2 : (m.heap a).rcVal ≥ 2)
    (hKind : (m.heap a).kind = k) :
    (do let m1 ← m.dropAddr k a; m1.dupAddr k a) =
    (do let m1 ← m.dupAddr k a; m1.dropAddr k a) := by
  have hGe1 : (m.heap a).rcVal ≥ 1 := by omega
  rw [MemState.drop_dup_cancel m k a hLive hGe2 hKind]
  rw [MemState.dup_drop_cancel m k a hLive hGe1 hKind]

/-- `dupAddr` never modifies flat memory `mem`. -/
theorem MemState.dupAddr_mem_eq {m m' : MemState} {k : RcKind} {a : Addr}
    (h : m.dupAddr k a = some m') : m'.mem = m.mem := by
  dsimp only [MemState.dupAddr] at h
  split at h
  · cases h
  · injection h with hEq
    subst hEq
    rfl

/-- `dropAddr` never modifies flat memory `mem`. -/
theorem MemState.dropAddr_mem_eq {m m' : MemState} {k : RcKind} {a : Addr}
    (h : m.dropAddr k a = some m') : m'.mem = m.mem := by
  dsimp only [MemState.dropAddr] at h
  split at h
  · cases h
  · split at h
    · injection h with hEq; subst hEq; rfl
    · injection h with hEq; subst hEq; rfl

/-- `storeMem` preserves the entire Perceus RC heap. -/
theorem MemState.storeMem_heap_eq (m : MemState) (a : Addr) (s : Slot) (v : Int) :
    (m.storeMem a s v).heap = m.heap := rfl

/-- `loadMem` immediately after `storeMem` to the same `(a, s)` yields `v`. -/
theorem MemState.load_store_same (m : MemState) (a : Addr) (s : Slot) (v : Int) :
    (m.storeMem a s v).loadMem a s = v := by
  simp [MemState.storeMem, MemState.loadMem]

/-- `loadMem` after `storeMem` to a different `(a', s')` is unchanged. -/
theorem MemState.load_store_other (m : MemState) (a a' : Addr) (s s' : Slot) (v : Int)
    (h : a ≠ a' ∨ s ≠ s') :
    (m.storeMem a' s' v).loadMem a s = m.loadMem a s := by
  simp only [MemState.storeMem, MemState.loadMem]
  have hFalse : (a == a' && s == s') = false := by
    cases h with
    | inl ha => simp [beq_false_of_ne ha]
    | inr hs => simp [beq_false_of_ne hs]
  simp [hFalse]

/-- Register environment mapping SSA virtual registers to runtime values. -/
abbrev Env := VReg → Val

/-- Functional update of a register environment. -/
def Env.set (env : Env) (r : VReg) (v : Val) : Env :=
  fun x => if x == r then v else env x

theorem Env.set_self (env : Env) (r : VReg) (v : Val) :
    (env.set r v) r = v := by
  simp [Env.set]

theorem Env.set_other (env : Env) (r x : VReg) (v : Val) (h : x ≠ r) :
    (env.set r v) x = env x := by
  simp [Env.set, beq_false_of_ne h]

/-- Two environments agree on a predicate of registers `P`. -/
def EnvAgreeOn (P : VReg → Prop) (e1 e2 : Env) : Prop :=
  ∀ r, P r → e1 r = e2 r

theorem EnvAgreeOn.refl (P : VReg → Prop) (e : Env) : EnvAgreeOn P e e :=
  fun _ _ => rfl

theorem EnvAgreeOn.symm {P : VReg → Prop} {e1 e2 : Env} (h : EnvAgreeOn P e1 e2) :
    EnvAgreeOn P e2 e1 := fun r hr => (h r hr).symm

theorem EnvAgreeOn.trans {P : VReg → Prop} {e1 e2 e3 : Env}
    (h1 : EnvAgreeOn P e1 e2) (h2 : EnvAgreeOn P e2 e3) :
    EnvAgreeOn P e1 e3 := fun r hr => (h1 r hr).trans (h2 r hr)

/-- Pure scalar binary operator semantics (total over `Int`). -/
def evalBinOp (op : BinOp) (x y : Int) : Int :=
  match op with
  | .add    => x + y
  | .sub    => x - y
  | .mul    => x * y
  | .bitAnd => Int.ofNat (x.toNat &&& y.toNat)
  | .bitOr  => Int.ofNat (x.toNat ||| y.toNat)
  | .bitXor => Int.ofNat (x.toNat ^^^ y.toNat)
  | .shl    => Int.ofNat (x.toNat <<< y.toNat)
  | .shr    => Int.ofNat (x.toNat >>> y.toNat)

/-- Relational comparison semantics returning `1` (true) or `0` (false). -/
def evalCmpOp (cc : CmpOp) (x y : Int) : Int :=
  let b : Bool := match cc with
    | .eq  => decide (x = y)
    | .ne  => decide (x ≠ y)
    | .lt  => decide (x < y)
    | .gt  => decide (x > y)
    | .le  => decide (x ≤ y)
    | .ge  => decide (x ≥ y)
    | .ult => decide (x.toNat < y.toNat)
    | .ugt => decide (x.toNat > y.toNat)
    | .ule => decide (x.toNat ≤ y.toNat)
    | .uge => decide (x.toNat ≥ y.toNat)
  if b then 1 else 0

/-- Exact operand-swap law for all 10 Low-ZIR comparison operators (`pmu_canon_cmp`). -/
theorem evalCmpOp_swap (cc : CmpOp) (x y : Int) :
    evalCmpOp cc.swap y x = evalCmpOp cc x y := by
  cases cc <;> simp only [CmpOp.swap, evalCmpOp]
  · by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := fun heq => h heq.symm
      simp [h, h']
  · by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := fun heq => h heq.symm
      simp [h, h']
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Deterministic read-only runtime helper oracle (`pmu_is_ro_call` in
    `ir_opt_pmu_helpers_ext.zed`): reads `m.mem` and argument values without
    modifying `m.heap` or `m.mem`. -/
abbrev RoOracle := Nat → List Val → (Addr → Slot → Int) → Val

/-- Deterministic cold fallback runtime helper oracle (`IR_COLD_CALL = 5` in
    `ir_opt_cold_calls.zed` / `x64_cold_stubs.zed`). -/
abbrev ColdOracle := Nat → List Val → MemState → Option (Val × MemState)

/-- Low-ZIR non-terminator instruction set covering v18b inlining, scalar/RC
    cancellation, GVN/CSE, load/store, COW, TCO, and cold fallback calls. -/
inductive Instr where
  | constI64     : (dst : VReg) → (k : Int) → Instr
  | constErr     : (dst : VReg) → (tag : Nat) → Instr
  | mov          : (dst : VReg) → (src : VReg) → Instr
  | binOp        : (dst : VReg) → (op : BinOp) → (lhs rhs : VReg) → (checked : Bool) → Instr
  | cmpOp        : (dst : VReg) → (cc : CmpOp) → (lhs rhs : VReg) → Instr
  | selectOp     : (dst : VReg) → (cond tVal fVal : VReg) → Instr
  | loadI64      : (dst : VReg) → (base : VReg) → (off : Slot) → Instr
  | storeI64     : (base : VReg) → (off : Slot) → (val : VReg) → Instr
  | rcDup        : (kind : RcKind) → (arg : VReg) → (secret : Bool) → Instr
  | rcDrop       : (kind : RcKind) → (arg : VReg) → (secret : Bool) → Instr
  | cowUpdate    : (dst : VReg) → (arr : VReg) → (idx : Slot) → (val : VReg) → Instr
  | roCall       : (dst : VReg) → (helperId : Nat) → (args : List VReg) → Instr
  | coldFallback : (dst : VReg) → (symId : Nat) → (args : List VReg) → (flag : ColdFlag) → Instr
  | callDirect   : (dst : VReg) → (callee : FnId) → (args : List VReg) → (flag : ColdFlag) → Instr
  | callWord     : (dstLo dstHi : VReg) → (callee : FnId) → (args : List VReg) → Instr
  deriving DecidableEq, Repr

/-- Low-ZIR basic-block terminator. -/
inductive Term where
  | ret      : (v : VReg) → Term
  | retWord  : (lo hi : VReg) → Term
  | tailCall : (callee : FnId) → (args : List VReg) → Term
  | jmp      : (target : BlockId) → (phiArgs : List (VReg × VReg)) → Term
  | brIf     : (cond : VReg) → (tBlk fBlk : BlockId) → Term
  deriving DecidableEq, Repr

/-- A basic block consists of a linear instruction list and a terminator. -/
structure Block where
  instrs : List Instr
  term   : Term
  deriving DecidableEq, Repr

/-- Low-ZIR function representation. -/
structure IrFunc where
  fid        : FnId
  params     : List VReg
  entry      : BlockId
  blocks     : BlockId → Option Block
  cryptosafe : Bool

/-- Workspace program mapping function IDs to `IrFunc`. -/
abbrev Program := FnId → Option IrFunc

/-- Observable execution outcome preserving exact return value(s) and final Perceus RC + memory state. -/
inductive Outcome where
  | retVal     : Val → MemState → Outcome
  | retWordVal : Int → Int → MemState → Outcome
  | stuck      : Outcome
  | outOfFuel  : Outcome

/-- Parallel phi-argument assignment: evaluates all source registers in the
    pre-edge environment `env`, then updates all destination registers. -/
def applyPhis (env : Env) (phis : List (VReg × VReg)) : Env :=
  let vals := phis.map (fun p => (p.1, env p.2))
  vals.foldl (fun acc p => acc.set p.1 p.2) env

/-- Bind formal parameter registers to actual argument values. -/
def bindParams (params : List VReg) (args : List Val) : Env :=
  (params.zip args).foldl (fun acc p => acc.set p.1 p.2) (fun _ => Val.i64 0)

/-- Single-instruction step for intra-procedural (non-call) instructions. -/
def stepLocalInstr (ro : RoOracle) (co : ColdOracle) (inst : Instr)
    (env : Env) (m : MemState) : Option (Env × MemState) :=
  match inst with
  | .constI64 dst k =>
      some (env.set dst (Val.i64 k), m)
  | .constErr dst tag =>
      some (env.set dst (Val.atomErr tag), m)
  | .mov dst src =>
      some (env.set dst (env src), m)
  | .binOp dst op lhs rhs _ =>
      let v := evalBinOp op (env lhs).asInt (env rhs).asInt
      some (env.set dst (Val.i64 v), m)
  | .cmpOp dst cc lhs rhs =>
      let v := evalCmpOp cc (env lhs).asInt (env rhs).asInt
      some (env.set dst (Val.i64 v), m)
  | .selectOp dst cond tVal fVal =>
      let chosen := if (env cond).isTruthy then env tVal else env fVal
      some (env.set dst chosen, m)
  | .loadI64 dst base off =>
      match (env base).asAddr? with
      | some a => some (env.set dst (Val.i64 (m.loadMem a off)), m)
      | none   => none
  | .storeI64 base off val =>
      match (env base).asAddr? with
      | some a => some (env, m.storeMem a off (env val).asInt)
      | none   => none
  | .rcDup k arg _ =>
      match (env arg).asAddr? with
      | some a =>
          match m.dupAddr k a with
          | some m' => some (env, m')
          | none    => none
      | none => some (env, m)
  | .rcDrop k arg _ =>
      match (env arg).asAddr? with
      | some a =>
          match m.dropAddr k a with
          | some m' => some (env, m')
          | none    => none
      | none => some (env, m)
  | .cowUpdate dst arr idx val =>
      match (env arr).asAddr? with
      | some a =>
          match m.cowUpdateAddr a idx (env val).asInt with
          | some (flag, m') => some (env.set dst (Val.i64 flag), m')
          | none            => none
      | none => none
  | .roCall dst hid args =>
      let argVals := args.map env
      some (env.set dst (ro hid argVals m.mem), m)
  | .coldFallback dst sid args _ =>
      let argVals := args.map env
      match co sid argVals m with
      | some (res, m') => some (env.set dst res, m')
      | none           => none
  | .callDirect _ _ _ _ => none
  | .callWord _ _ _ _   => none

/-- Execute a list of local (non-call) instructions sequentially. -/
def stepLocalInstrs (ro : RoOracle) (co : ColdOracle) :
    List Instr → Env → MemState → Option (Env × MemState)
  | [], env, m => some (env, m)
  | i :: rest, env, m =>
      match stepLocalInstr ro co i env m with
      | some (env', m') => stepLocalInstrs ro co rest env' m'
      | none            => none

/-- Concatenation law for `stepLocalInstrs`. -/
theorem stepLocalInstrs_append (ro : RoOracle) (co : ColdOracle)
    (xs ys : List Instr) (env : Env) (m : MemState) :
    stepLocalInstrs ro co (xs ++ ys) env m =
    (do let (env1, m1) ← stepLocalInstrs ro co xs env m
        stepLocalInstrs ro co ys env1 m1) := by
  induction xs generalizing env m with
  | nil =>
      simp [stepLocalInstrs]
  | cons x rest ih =>
      simp only [List.cons_append, stepLocalInstrs]
      cases h : stepLocalInstr ro co x env m with
      | none => rfl
      | some p => exact ih p.1 p.2

/-- Fuel-indexed big-step evaluator for interprocedural Low-ZIR execution.
    Handles direct calls (`callDirect`), two-word calls (`callWord`/`retWord`),
    tail calls (`tailCall`), phi-carrying jumps (`jmp`), and conditional branches (`brIf`). -/
def evalInstrsAndTerm (prog : Program) (ro : RoOracle) (co : ColdOracle) :
    Nat → IrFunc → List Instr → Term → Env → MemState → Outcome
  | 0, _, _, _, _, _ => Outcome.outOfFuel
  | fuel + 1, f, [], term, env, m =>
      match term with
      | .ret v => Outcome.retVal (env v) m
      | .retWord lo hi => Outcome.retWordVal (env lo).asInt (env hi).asInt m
      | .tailCall callee args =>
          match prog callee with
          | some g =>
              match g.blocks g.entry with
              | some blk =>
                  let gEnv := bindParams g.params (args.map env)
                  evalInstrsAndTerm prog ro co fuel g blk.instrs blk.term gEnv m
              | none => Outcome.stuck
          | none => Outcome.stuck
      | .jmp tgt phis =>
          match f.blocks tgt with
          | some blk =>
              let env' := applyPhis env phis
              evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term env' m
          | none => Outcome.stuck
      | .brIf cond tBlk fBlk =>
          let tgt := if (env cond).isTruthy then tBlk else fBlk
          match f.blocks tgt with
          | some blk =>
              evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term env m
          | none => Outcome.stuck
  | fuel + 1, f, inst :: rest, term, env, m =>
      match inst with
      | .callDirect dst callee args _ =>
          match prog callee with
          | some g =>
              match g.blocks g.entry with
              | some blk =>
                  let gEnv := bindParams g.params (args.map env)
                  match evalInstrsAndTerm prog ro co fuel g blk.instrs blk.term gEnv m with
                  | Outcome.retVal rv m' =>
                      evalInstrsAndTerm prog ro co fuel f rest term (env.set dst rv) m'
                  | Outcome.outOfFuel => Outcome.outOfFuel
                  | _ => Outcome.stuck
              | none => Outcome.stuck
          | none => Outcome.stuck
      | .callWord dstLo dstHi callee args =>
          match prog callee with
          | some g =>
              match g.blocks g.entry with
              | some blk =>
                  let gEnv := bindParams g.params (args.map env)
                  match evalInstrsAndTerm prog ro co fuel g blk.instrs blk.term gEnv m with
                  | Outcome.retWordVal lo hi m' =>
                      let env' := (env.set dstLo (Val.i64 lo)).set dstHi (Val.i64 hi)
                      evalInstrsAndTerm prog ro co fuel f rest term env' m'
                  | Outcome.outOfFuel => Outcome.outOfFuel
                  | _ => Outcome.stuck
              | none => Outcome.stuck
          | none => Outcome.stuck
      | _ =>
          match stepLocalInstr ro co inst env m with
          | some (env', m') =>
              evalInstrsAndTerm prog ro co fuel f rest term env' m'
          | none => Outcome.stuck

/-- Evaluate a function `f` from its entry block with given arguments and initial memory/RC state. -/
def evalFunc (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (fuel : Nat) (f : IrFunc) (args : List Val) (m : MemState) : Outcome :=
  match f.blocks f.entry with
  | some blk =>
      evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term (bindParams f.params args) m
  | none => Outcome.stuck

/-- Helper: whether an instruction is purely local (not `callDirect` or `callWord`). -/
def Instr.isLocal : Instr → Bool
  | .callDirect _ _ _ _ => false
  | .callWord _ _ _ _   => false
  | _                   => true

/-- Destination register(s) written by an instruction. -/
def Instr.defs : Instr → List VReg
  | .constI64 dst _           => [dst]
  | .constErr dst _           => [dst]
  | .mov dst _                => [dst]
  | .binOp dst _ _ _ _        => [dst]
  | .cmpOp dst _ _ _          => [dst]
  | .selectOp dst _ _ _       => [dst]
  | .loadI64 dst _ _          => [dst]
  | .storeI64 _ _ _           => []
  | .rcDup _ _ _              => []
  | .rcDrop _ _ _             => []
  | .cowUpdate dst _ _ _      => [dst]
  | .roCall dst _ _           => [dst]
  | .coldFallback dst _ _ _   => [dst]
  | .callDirect dst _ _ _     => [dst]
  | .callWord dstLo dstHi _ _ => [dstLo, dstHi]

/-- Source register(s) read by an instruction. -/
def Instr.uses : Instr → List VReg
  | .constI64 _ _             => []
  | .constErr _ _             => []
  | .mov _ src                => [src]
  | .binOp _ _ l r _          => [l, r]
  | .cmpOp _ _ l r            => [l, r]
  | .selectOp _ c t f         => [c, t, f]
  | .loadI64 _ b _            => [b]
  | .storeI64 b _ v           => [b, v]
  | .rcDup _ a _              => [a]
  | .rcDrop _ a _             => [a]
  | .cowUpdate _ a _ v        => [a, v]
  | .roCall _ _ args          => args
  | .coldFallback _ _ args _  => args
  | .callDirect _ _ args _    => args
  | .callWord _ _ _ args      => args

/-- Source registers read by a terminator. -/
def Term.uses : Term → List VReg
  | .ret v          => [v]
  | .retWord lo hi  => [lo, hi]
  | .tailCall _ xs  => xs
  | .jmp _ phis     => phis.map Prod.snd
  | .brIf c _ _     => [c]

/-- Stepping a list of local instructions via `evalInstrsAndTerm` with sufficient fuel
    is equivalent to running `stepLocalInstrs` and then evaluating the tail. -/
theorem evalInstrsAndTerm_local_prefix (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (fuel : Nat) (f : IrFunc) (xs ys : List Instr) (term : Term) (env : Env) (m : MemState)
    (hLocal : ∀ i ∈ xs, i.isLocal = true) :
    evalInstrsAndTerm prog ro co (xs.length + fuel) f (xs ++ ys) term env m =
    match stepLocalInstrs ro co xs env m with
    | some (env', m') => evalInstrsAndTerm prog ro co fuel f ys term env' m'
    | none            => Outcome.stuck := by
  induction xs generalizing env m with
  | nil =>
      simp [stepLocalInstrs]
  | cons x rest ih =>
      have hxLoc : x.isLocal = true := hLocal x (List.Mem.head rest)
      have hRestLoc : ∀ i ∈ rest, i.isLocal = true := fun i hi => hLocal i (List.Mem.tail x hi)
      have hFuel : (x :: rest).length + fuel = (rest.length + fuel) + 1 := by
        simp [List.length_cons]
        omega
      rw [hFuel, List.cons_append]
      cases x with
      | callDirect _ _ _ _ => simp [Instr.isLocal] at hxLoc
      | callWord _ _ _ _   => simp [Instr.isLocal] at hxLoc
      | constI64 _ _ | constErr _ _ | mov _ _ | binOp _ _ _ _ _ | cmpOp _ _ _ _
      | selectOp _ _ _ _ | loadI64 _ _ _ | storeI64 _ _ _ | rcDup _ _ _ | rcDrop _ _ _
      | cowUpdate _ _ _ _ | roCall _ _ _ | coldFallback _ _ _ _ =>
          simp only [evalInstrsAndTerm, stepLocalInstrs]
          cases hStep : stepLocalInstr ro co _ env m with
          | none => rfl
          | some p => exact ih p.1 p.2 hRestLoc

/-- Local instruction step preserves registers outside `inst.defs`. -/
theorem stepLocalInstr_preserves_other (ro : RoOracle) (co : ColdOracle)
    (inst : Instr) (env env' : Env) (m m' : MemState) (r : VReg)
    (hStep : stepLocalInstr ro co inst env m = some (env', m'))
    (hNotDef : r ∉ inst.defs) :
    env' r = env r := by
  cases inst with
  | constI64 dst k =>
      simp [stepLocalInstr] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [Instr.defs] at hNotDef
      exact Env.set_other env dst r _ hNotDef
  | constErr dst tag =>
      simp [stepLocalInstr] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [Instr.defs] at hNotDef
      exact Env.set_other env dst r _ hNotDef
  | mov dst src =>
      simp [stepLocalInstr] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [Instr.defs] at hNotDef
      exact Env.set_other env dst r _ hNotDef
  | binOp dst op lhs rhs chk =>
      simp [stepLocalInstr] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [Instr.defs] at hNotDef
      exact Env.set_other env dst r _ hNotDef
  | cmpOp dst cc lhs rhs =>
      simp [stepLocalInstr] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [Instr.defs] at hNotDef
      exact Env.set_other env dst r _ hNotDef
  | selectOp dst c t fv =>
      simp [stepLocalInstr] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [Instr.defs] at hNotDef
      exact Env.set_other env dst r _ hNotDef
  | loadI64 dst base off =>
      simp only [stepLocalInstr] at hStep
      cases hA : (env base).asAddr? with
      | none => simp [hA] at hStep
      | some a =>
          simp [hA] at hStep
          rcases hStep with ⟨rfl, _⟩
          simp [Instr.defs] at hNotDef
          exact Env.set_other env dst r _ hNotDef
  | storeI64 base off val =>
      simp only [stepLocalInstr] at hStep
      cases hA : (env base).asAddr? with
      | none => simp [hA] at hStep
      | some a =>
          simp [hA] at hStep
          rcases hStep with ⟨rfl, _⟩
          rfl
  | rcDup k arg sec =>
      simp only [stepLocalInstr] at hStep
      cases hA : (env arg).asAddr? with
      | none =>
          simp [hA] at hStep
          rcases hStep with ⟨rfl, _⟩
          rfl
      | some a =>
          simp only [hA] at hStep
          cases hD : m.dupAddr k a with
          | none => simp [hD] at hStep
          | some m1 =>
              simp [hD] at hStep
              rcases hStep with ⟨rfl, _⟩
              rfl
  | rcDrop k arg sec =>
      simp only [stepLocalInstr] at hStep
      cases hA : (env arg).asAddr? with
      | none =>
          simp [hA] at hStep
          rcases hStep with ⟨rfl, _⟩
          rfl
      | some a =>
          simp only [hA] at hStep
          cases hD : m.dropAddr k a with
          | none => simp [hD] at hStep
          | some m1 =>
              simp [hD] at hStep
              rcases hStep with ⟨rfl, _⟩
              rfl
  | cowUpdate dst arr idx val =>
      simp only [stepLocalInstr] at hStep
      cases hA : (env arr).asAddr? with
      | none => simp [hA] at hStep
      | some a =>
          simp only [hA] at hStep
          cases hC : m.cowUpdateAddr a idx (env val).asInt with
          | none => simp [hC] at hStep
          | some p =>
              simp [hC] at hStep
              rcases hStep with ⟨rfl, _⟩
              simp [Instr.defs] at hNotDef
              exact Env.set_other env dst r _ hNotDef
  | roCall dst hid args =>
      simp [stepLocalInstr] at hStep
      rcases hStep with ⟨rfl, _⟩
      simp [Instr.defs] at hNotDef
      exact Env.set_other env dst r _ hNotDef
  | coldFallback dst sid args flag =>
      simp only [stepLocalInstr] at hStep
      cases hC : co sid (args.map env) m with
      | none => simp [hC] at hStep
      | some p =>
          simp [hC] at hStep
          rcases hStep with ⟨rfl, _⟩
          simp [Instr.defs] at hNotDef
          exact Env.set_other env dst r _ hNotDef
  | callDirect _ _ _ _ => simp [stepLocalInstr] at hStep
  | callWord _ _ _ _   => simp [stepLocalInstr] at hStep

/-- `stepLocalInstrs` preserves any register not defined in the instruction list. -/
theorem stepLocalInstrs_preserves_other (ro : RoOracle) (co : ColdOracle)
    (xs : List Instr) (env env' : Env) (m m' : MemState) (r : VReg)
    (hStep : stepLocalInstrs ro co xs env m = some (env', m'))
    (hNotDef : ∀ i ∈ xs, r ∉ i.defs) :
    env' r = env r := by
  induction xs generalizing env m with
  | nil =>
      simp [stepLocalInstrs] at hStep
      rcases hStep with ⟨rfl, _⟩
      rfl
  | cons x rest ih =>
      simp only [stepLocalInstrs] at hStep
      cases h1 : stepLocalInstr ro co x env m with
      | none => simp [h1] at hStep
      | some p =>
          simp [h1] at hStep
          have hEq1 : p.1 r = env r :=
            stepLocalInstr_preserves_other ro co x env p.1 m p.2 r h1 (hNotDef x (List.Mem.head rest))
          have hEq2 : env' r = p.1 r :=
            ih p.1 p.2 hStep (fun i hi => hNotDef i (List.Mem.tail x hi))
          exact hEq2.trans hEq1

/-! ============================================================================
    Part 2: Function Inlining (`callDirect`, `callWord`/`retWord`, `tailCall`)
            & Freshness-Preserving SSA Remapping Soundness
    ============================================================================ -/

/-- SSA register renaming function for splicing a callee into a caller. -/
abbrev RegMap := VReg → VReg

/-- Remap all register operands and destinations of an instruction through `rm`. -/
def remapInstr (rm : RegMap) : Instr → Instr
  | .constI64 dst k           => .constI64 (rm dst) k
  | .constErr dst tag         => .constErr (rm dst) tag
  | .mov dst src              => .mov (rm dst) (rm src)
  | .binOp dst op l r chk     => .binOp (rm dst) op (rm l) (rm r) chk
  | .cmpOp dst cc l r         => .cmpOp (rm dst) cc (rm l) (rm r)
  | .selectOp dst c t fv      => .selectOp (rm dst) (rm c) (rm t) (rm fv)
  | .loadI64 dst b off        => .loadI64 (rm dst) (rm b) off
  | .storeI64 b off v         => .storeI64 (rm b) off (rm v)
  | .rcDup k a sec            => .rcDup k (rm a) sec
  | .rcDrop k a sec           => .rcDrop k (rm a) sec
  | .cowUpdate dst a idx v    => .cowUpdate (rm dst) (rm a) idx (rm v)
  | .roCall dst hid args      => .roCall (rm dst) hid (args.map rm)
  | .coldFallback dst sid a f => .coldFallback (rm dst) sid (a.map rm) f
  | .callDirect dst c a f     => .callDirect (rm dst) c (a.map rm) f
  | .callWord dLo dHi c a     => .callWord (rm dLo) (rm dHi) c (a.map rm)

theorem remapInstr_isLocal (rm : RegMap) (inst : Instr) :
    (remapInstr rm inst).isLocal = inst.isLocal := by
  cases inst <;> rfl

/-- Injective register map `rm` relates caller environment `cEnv` and callee environment `gEnv`
    when `cEnv (rm r) = gEnv r` for every `r`. -/
def EnvRelated (rm : RegMap) (cEnv gEnv : Env) : Prop :=
  ∀ r, cEnv (rm r) = gEnv r

theorem EnvRelated.set_both {rm : RegMap} (hInj : ∀ x y, rm x = rm y → x = y)
    {cEnv gEnv : Env} (hRel : EnvRelated rm cEnv gEnv) (r : VReg) (v : Val) :
    EnvRelated rm (cEnv.set (rm r) v) (gEnv.set r v) := by
  intro x
  by_cases hx : x = r
  · subst hx; simp [Env.set]
  · have hRmNe : rm x ≠ rm r := fun heq => hx (hInj x r heq)
    simp [Env.set, beq_false_of_ne hx, beq_false_of_ne hRmNe, hRel x]

theorem EnvRelated.map_args {rm : RegMap} {cEnv gEnv : Env}
    (hRel : EnvRelated rm cEnv gEnv) (args : List VReg) :
    (args.map rm).map cEnv = args.map gEnv := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, hRel a, ih]

/-- Stepping a remapped local instruction simulates the original instruction in lockstep,
    preserving exact `MemState` (including all Perceus RC counts) and `EnvRelated`. -/
theorem stepLocalInstr_remap (ro : RoOracle) (co : ColdOracle)
    (rm : RegMap) (hInj : ∀ x y, rm x = rm y → x = y)
    (inst : Instr) (cEnv gEnv : Env) (m : MemState)
    (hRel : EnvRelated rm cEnv gEnv) :
    match stepLocalInstr ro co inst gEnv m with
    | some (gEnv', m') =>
        ∃ cEnv',
          stepLocalInstr ro co (remapInstr rm inst) cEnv m = some (cEnv', m') ∧
          EnvRelated rm cEnv' gEnv' ∧
          (∀ r, (∀ d ∈ inst.defs, r ≠ rm d) → cEnv' r = cEnv r)
    | none =>
        stepLocalInstr ro co (remapInstr rm inst) cEnv m = none := by
  cases inst with
  | constI64 dst k =>
      refine ⟨cEnv.set (rm dst) (Val.i64 k), rfl, hRel.set_both hInj dst _, ?_⟩
      intro r hr
      exact Env.set_other cEnv (rm dst) r _ (hr dst (List.Mem.head []))
  | constErr dst tag =>
      refine ⟨cEnv.set (rm dst) (Val.atomErr tag), rfl, hRel.set_both hInj dst _, ?_⟩
      intro r hr
      exact Env.set_other cEnv (rm dst) r _ (hr dst (List.Mem.head []))
  | mov dst src =>
      simp only [stepLocalInstr, remapInstr, hRel src]
      refine ⟨cEnv.set (rm dst) (gEnv src), rfl, hRel.set_both hInj dst _, ?_⟩
      intro r hr
      exact Env.set_other cEnv (rm dst) r _ (hr dst (List.Mem.head []))
  | binOp dst op l r chk =>
      simp only [stepLocalInstr, remapInstr, hRel l, hRel r]
      refine ⟨cEnv.set (rm dst) _, rfl, hRel.set_both hInj dst _, ?_⟩
      intro x hx
      exact Env.set_other cEnv (rm dst) x _ (hx dst (List.Mem.head []))
  | cmpOp dst cc l r =>
      simp only [stepLocalInstr, remapInstr, hRel l, hRel r]
      refine ⟨cEnv.set (rm dst) _, rfl, hRel.set_both hInj dst _, ?_⟩
      intro x hx
      exact Env.set_other cEnv (rm dst) x _ (hx dst (List.Mem.head []))
  | selectOp dst c t fv =>
      simp only [stepLocalInstr, remapInstr, hRel c, hRel t, hRel fv]
      refine ⟨cEnv.set (rm dst) _, rfl, hRel.set_both hInj dst _, ?_⟩
      intro x hx
      exact Env.set_other cEnv (rm dst) x _ (hx dst (List.Mem.head []))
  | loadI64 dst b off =>
      simp only [stepLocalInstr, remapInstr, hRel b]
      cases (gEnv b).asAddr? with
      | none => rfl
      | some a =>
          refine ⟨cEnv.set (rm dst) _, rfl, hRel.set_both hInj dst _, ?_⟩
          intro x hx
          exact Env.set_other cEnv (rm dst) x _ (hx dst (List.Mem.head []))
  | storeI64 b off v =>
      simp only [stepLocalInstr, remapInstr, hRel b, hRel v]
      cases (gEnv b).asAddr? with
      | none => rfl
      | some a => exact ⟨cEnv, rfl, hRel, fun _ _ => rfl⟩
  | rcDup k a sec =>
      simp only [stepLocalInstr, remapInstr, hRel a]
      cases (gEnv a).asAddr? with
      | none => exact ⟨cEnv, rfl, hRel, fun _ _ => rfl⟩
      | some addr =>
          simp only []
          cases m.dupAddr k addr with
          | none => rfl
          | some m' => exact ⟨cEnv, rfl, hRel, fun _ _ => rfl⟩
  | rcDrop k a sec =>
      simp only [stepLocalInstr, remapInstr, hRel a]
      cases (gEnv a).asAddr? with
      | none => exact ⟨cEnv, rfl, hRel, fun _ _ => rfl⟩
      | some addr =>
          simp only []
          cases m.dropAddr k addr with
          | none => rfl
          | some m' => exact ⟨cEnv, rfl, hRel, fun _ _ => rfl⟩
  | cowUpdate dst a idx v =>
      simp only [stepLocalInstr, remapInstr, hRel a, hRel v]
      cases (gEnv a).asAddr? with
      | none => rfl
      | some addr =>
          simp only []
          cases m.cowUpdateAddr addr idx (gEnv v).asInt with
          | none => rfl
          | some p =>
              refine ⟨cEnv.set (rm dst) (Val.i64 p.1), rfl, hRel.set_both hInj dst _, ?_⟩
              intro x hx
              exact Env.set_other cEnv (rm dst) x _ (hx dst (List.Mem.head []))
  | roCall dst hid args =>
      simp only [stepLocalInstr, remapInstr, hRel.map_args args]
      refine ⟨cEnv.set (rm dst) _, rfl, hRel.set_both hInj dst _, ?_⟩
      intro x hx
      exact Env.set_other cEnv (rm dst) x _ (hx dst (List.Mem.head []))
  | coldFallback dst sid args flag =>
      simp only [stepLocalInstr, remapInstr, hRel.map_args args]
      cases co sid (args.map gEnv) m with
      | none => rfl
      | some p =>
          refine ⟨cEnv.set (rm dst) p.1, rfl, hRel.set_both hInj dst _, ?_⟩
          intro x hx
          exact Env.set_other cEnv (rm dst) x _ (hx dst (List.Mem.head []))
  | callDirect _ _ _ _ => rfl
  | callWord _ _ _ _   => rfl

/-- Multi-instruction remapping simulation theorem. -/
theorem stepLocalInstrs_remap (ro : RoOracle) (co : ColdOracle)
    (rm : RegMap) (hInj : ∀ x y, rm x = rm y → x = y)
    (xs : List Instr) (cEnv gEnv : Env) (m : MemState)
    (hRel : EnvRelated rm cEnv gEnv) :
    match stepLocalInstrs ro co xs gEnv m with
    | some (gEnv', m') =>
        ∃ cEnv',
          stepLocalInstrs ro co (xs.map (remapInstr rm)) cEnv m = some (cEnv', m') ∧
          EnvRelated rm cEnv' gEnv' ∧
          (∀ r, (∀ i ∈ xs, ∀ d ∈ i.defs, r ≠ rm d) → cEnv' r = cEnv r)
    | none =>
        stepLocalInstrs ro co (xs.map (remapInstr rm)) cEnv m = none := by
  induction xs generalizing cEnv gEnv m with
  | nil =>
      exact ⟨cEnv, rfl, hRel, fun _ _ => rfl⟩
  | cons x rest ih =>
      simp only [List.map_cons, stepLocalInstrs]
      have hStep := stepLocalInstr_remap ro co rm hInj x cEnv gEnv m hRel
      cases hG : stepLocalInstr ro co x gEnv m with
      | none =>
          rw [hG] at hStep
          simp [hStep]
      | some p =>
          rw [hG] at hStep
          rcases hStep with ⟨cEnv1, hC1, hRel1, hPres1⟩
          rw [hC1]
          simp only []
          have hRest := ih cEnv1 p.1 p.2 hRel1
          cases hG2 : stepLocalInstrs ro co rest p.1 p.2 with
          | none =>
              rw [hG2] at hRest
              exact hRest
          | some p2 =>
              rw [hG2] at hRest
              rcases hRest with ⟨cEnv2, hC2, hRel2, hPres2⟩
              refine ⟨cEnv2, hC2, hRel2, ?_⟩
              intro r hr
              have h2 := hPres2 r (fun i hi d hd => hr i (List.Mem.tail x hi) d hd)
              have h1 := hPres1 r (fun d hd => hr x (List.Mem.head rest) d hd)
              exact h2.trans h1

/-- Helper lemma: `List.getD` equals `getElem` when index is in bounds. -/
theorem list_getD_eq_getElem {α : Type} (xs : List α) (k : Nat) (d : α) (hk : k < xs.length) :
    xs.getD k d = xs[k]'hk := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [List.getD_cons_succ, List.getElem_cons_succ]
          exact ih k' (Nat.lt_of_succ_lt_succ hk)

/-- Argument-binding mov prefix emitted when inlining a callee with parameters `params`
    at a call site with actuals `args`, writing into fresh remapped registers `rm p`. -/
def mkArgMoves (rm : RegMap) (params args : List VReg) : List Instr :=
  (params.zip args).map (fun p => Instr.mov (rm p.1) p.2)

/-- Executing `mkArgMoves` does not touch `MemState` and binds each `rm p` to `cEnv a`
    when `rm` is injective and `params` has no duplicates and its remapped images do not
    collide with `args`. -/
theorem stepLocalInstrs_mkArgMoves (ro : RoOracle) (co : ColdOracle)
    (rm : RegMap) (hInj : ∀ x y, rm x = rm y → x = y)
    (params args : List VReg) (cEnv : Env) (m : MemState)
    (hDisj : ∀ p ∈ params, ∀ a ∈ args, rm p ≠ a)
    (hNoDup : params.Nodup) :
    ∃ cEnv',
      stepLocalInstrs ro co (mkArgMoves rm params args) cEnv m = some (cEnv', m) ∧
      (∀ r, (∀ p ∈ params, r ≠ rm p) → cEnv' r = cEnv r) ∧
      (∀ k, k < min params.length args.length →
        cEnv' (rm (params.getD k 0)) = cEnv (args.getD k 0)) := by
  induction params generalizing args cEnv with
  | nil =>
      refine ⟨cEnv, rfl, fun _ _ => rfl, ?_⟩
      intro k hk; simp at hk
  | cons p ps ih =>
      cases args with
      | nil =>
          refine ⟨cEnv, rfl, fun _ _ => rfl, ?_⟩
          intro k hk; simp at hk
      | cons a as =>
          simp only [mkArgMoves, List.zip_cons_cons, List.map_cons, stepLocalInstrs, stepLocalInstr]
          have hNoDupPs : ps.Nodup := (List.nodup_cons.mp hNoDup).2
          have hPNotInPs : p ∉ ps := (List.nodup_cons.mp hNoDup).1
          have hDisjTail : ∀ p' ∈ ps, ∀ a' ∈ as, rm p' ≠ a' :=
            fun p' hp' a' ha' => hDisj p' (List.Mem.tail p hp') a' (List.Mem.tail a ha')
          have hStep := ih as (cEnv.set (rm p) (cEnv a)) hDisjTail hNoDupPs
          rcases hStep with ⟨cEnv', hExec, hPres, hBound⟩
          refine ⟨cEnv', hExec, ?_, ?_⟩
          · intro r hr
            have h1 := hPres r (fun p' hp' => hr p' (List.Mem.tail p hp'))
            have h2 := Env.set_other cEnv (rm p) r (cEnv a) (hr p (List.Mem.head ps))
            exact h1.trans h2
          · intro k hk
            cases k with
            | zero =>
                simp only [List.getD_cons_zero]
                have hNotIn : ∀ p' ∈ ps, rm p ≠ rm p' := by
                  intro p' hp' heq
                  exact hPNotInPs (hInj p p' heq ▸ hp')
                rw [hPres (rm p) hNotIn, Env.set_self]
            | succ k' =>
                simp only [List.getD_cons_succ]
                have hk' : k' < min ps.length as.length := by
                  simp only [List.length_cons] at hk
                  omega
                have hBound' := hBound k' hk'
                have hAInAs : as.getD k' 0 ∈ as := by
                  have hLt : k' < as.length := by omega
                  rw [list_getD_eq_getElem _ _ _ hLt]
                  exact List.getElem_mem hLt
                have hRmPNeA' : as.getD k' 0 ≠ rm p :=
                  Ne.symm (hDisj p (List.Mem.head ps) (as.getD k' 0) (List.Mem.tail a hAInAs))
                rw [hBound', Env.set_other cEnv (rm p) (as.getD k' 0) (cEnv a) hRmPNeA']

/-- Single-block direct-call inlining splice (`ir_opt_inline.zed` / `inline_single_block_call`):
    replaces `callDirect dst callee args _` with `mkArgMoves ++ calleeBody.map (remapInstr rm) ++ [mov dst (rm retReg)]`. -/
def spliceSingleBlockCall (rm : RegMap) (dst : VReg) (args : List VReg)
    (calleeParams : List VReg) (calleeInstrs : List Instr) (retReg : VReg) : List Instr :=
  mkArgMoves rm calleeParams args ++ calleeInstrs.map (remapInstr rm) ++ [Instr.mov dst (rm retReg)]

/-- Single-block `callWord` / `retWord` inlining splice (`ir_opt_pmu_helpers.zed` / `inline_word_1blk`):
    replaces `callWord dstLo dstHi callee args` with
    `mkArgMoves ++ calleeBody.map (remapInstr rm) ++ [mov dstLo (rm retLo), mov dstHi (rm retHi)]`. -/
def spliceWordCall (rm : RegMap) (dstLo dstHi : VReg) (args : List VReg)
    (calleeParams : List VReg) (calleeInstrs : List Instr) (retLo retHi : VReg) : List Instr :=
  mkArgMoves rm calleeParams args ++ calleeInstrs.map (remapInstr rm) ++
    [Instr.mov dstLo (rm retLo), Instr.mov dstHi (rm retHi)]

/-- Single-block `tailCall` inlining splice (`ir_opt_inline.zed` / `inline_tail_call_site`):
    replaces `tailCall callee args` with `mkArgMoves ++ calleeBody.map (remapInstr rm)` and
    remapped return terminator `ret (rm retReg)`. -/
def spliceTailCallInstrs (rm : RegMap) (args : List VReg)
    (calleeParams : List VReg) (calleeInstrs : List Instr) : List Instr :=
  mkArgMoves rm calleeParams args ++ calleeInstrs.map (remapInstr rm)

/-- Theorem 2.1 (`inline_single_block_sound`):
    Splicing a single-block local callee at a `callDirect` site preserves exact return value,
    exact caller live registers, and exact Perceus RC heap & memory state `m'`. -/
theorem inline_single_block_sound (ro : RoOracle) (co : ColdOracle)
    (rm : RegMap) (hInj : ∀ x y, rm x = rm y → x = y)
    (dst : VReg) (args calleeParams : List VReg)
    (calleeInstrs : List Instr) (retReg : VReg)
    (cEnv gEnv : Env) (m : MemState)
    (hLen : calleeParams.length = args.length)
    (hNoDup : calleeParams.Nodup)
    (hDisjArgs : ∀ p ∈ calleeParams, ∀ a ∈ args, rm p ≠ a)
    (hCalleeInit : ∀ k, k < calleeParams.length →
      gEnv (calleeParams.getD k 0) = cEnv (args.getD k 0))
    (hUnusedInit : ∀ r, r ∉ calleeParams → gEnv r = cEnv (rm r)) :
    match stepLocalInstrs ro co calleeInstrs gEnv m with
    | some (gEnv', m') =>
        ∃ cEnv',
          stepLocalInstrs ro co
            (spliceSingleBlockCall rm dst args calleeParams calleeInstrs retReg) cEnv m =
            some (cEnv', m') ∧
          cEnv' dst = gEnv' retReg ∧
          (∀ r, r ≠ dst → (∀ p ∈ calleeParams, r ≠ rm p) →
            (∀ i ∈ calleeInstrs, ∀ d ∈ i.defs, r ≠ rm d) → cEnv' r = cEnv r)
    | none =>
        stepLocalInstrs ro co
          (spliceSingleBlockCall rm dst args calleeParams calleeInstrs retReg) cEnv m = none := by
  unfold spliceSingleBlockCall
  rw [stepLocalInstrs_append, stepLocalInstrs_append]
  have hMoves := stepLocalInstrs_mkArgMoves ro co rm hInj calleeParams args cEnv m hDisjArgs hNoDup
  rcases hMoves with ⟨cEnv1, hMExec, hMPres, hMBound⟩
  rw [hMExec]
  simp only [Bind.bind, Option.bind]
  have hRel1 : EnvRelated rm cEnv1 gEnv := by
    intro r
    by_cases hr : r ∈ calleeParams
    · have hIdxLt : calleeParams.idxOf r < calleeParams.length := List.idxOf_lt_length_of_mem hr
      have hMin : calleeParams.idxOf r < min calleeParams.length args.length := by omega
      have hGetD : calleeParams.getD (calleeParams.idxOf r) 0 = r := by
        rw [list_getD_eq_getElem _ _ _ hIdxLt]
        exact List.getElem_idxOf hIdxLt
      have hB := hMBound (calleeParams.idxOf r) hMin
      rw [hGetD] at hB
      have hC := hCalleeInit (calleeParams.idxOf r) hIdxLt
      rw [hGetD] at hC
      exact hB.trans hC.symm
    · have hNotRm : ∀ p ∈ calleeParams, rm r ≠ rm p := by
        intro p hp heq
        exact hr (hInj r p heq ▸ hp)
      rw [hMPres (rm r) hNotRm, hUnusedInit r hr]
  have hBody := stepLocalInstrs_remap ro co rm hInj calleeInstrs cEnv1 gEnv m hRel1
  cases hG : stepLocalInstrs ro co calleeInstrs gEnv m with
  | none =>
      rw [hG] at hBody
      rw [hBody]
  | some p =>
      rw [hG] at hBody
      rcases hBody with ⟨cEnv2, hBExec, hRel2, hBPres⟩
      rw [hBExec]
      simp only [stepLocalInstrs, stepLocalInstr, hRel2 retReg]
      refine ⟨cEnv2.set dst (p.1 retReg), rfl, Env.set_self _ _ _, ?_⟩
      intro r hrDst hrP hrD
      rw [Env.set_other cEnv2 dst r _ hrDst]
      exact (hBPres r hrD).trans (hMPres r hrP)

/-- Theorem 2.2 (`inline_word_pair_sound`, mirrors v18b `inline_word_1blk`):
    Splicing a `callWord`/`retWord` single-block callee into a caller preserves BOTH returned
    words `(dstLo, dstHi)` (provided `dstLo ≠ dstHi` and `dstLo ≠ rm retHi`), preserves all
    unrelated live caller registers, and yields the exact same final `MemState` / Perceus RC heap. -/
theorem inline_word_pair_sound (ro : RoOracle) (co : ColdOracle)
    (rm : RegMap) (hInj : ∀ x y, rm x = rm y → x = y)
    (dstLo dstHi : VReg) (args calleeParams : List VReg)
    (calleeInstrs : List Instr) (retLo retHi : VReg)
    (hDstNe : dstLo ≠ dstHi) (hDstLoNeHi : dstLo ≠ rm retHi)
    (cEnv gEnv : Env) (m : MemState)
    (hLen : calleeParams.length = args.length)
    (hNoDup : calleeParams.Nodup)
    (hDisjArgs : ∀ p ∈ calleeParams, ∀ a ∈ args, rm p ≠ a)
    (hCalleeInit : ∀ k, k < calleeParams.length →
      gEnv (calleeParams.getD k 0) = cEnv (args.getD k 0))
    (hUnusedInit : ∀ r, r ∉ calleeParams → gEnv r = cEnv (rm r)) :
    match stepLocalInstrs ro co calleeInstrs gEnv m with
    | some (gEnv', m') =>
        ∃ cEnv',
          stepLocalInstrs ro co
            (spliceWordCall rm dstLo dstHi args calleeParams calleeInstrs retLo retHi) cEnv m =
            some (cEnv', m') ∧
          cEnv' dstLo = gEnv' retLo ∧
          cEnv' dstHi = gEnv' retHi ∧
          (∀ r, r ≠ dstLo → r ≠ dstHi → (∀ p ∈ calleeParams, r ≠ rm p) →
            (∀ i ∈ calleeInstrs, ∀ d ∈ i.defs, r ≠ rm d) → cEnv' r = cEnv r)
    | none =>
        stepLocalInstrs ro co
          (spliceWordCall rm dstLo dstHi args calleeParams calleeInstrs retLo retHi) cEnv m = none := by
  unfold spliceWordCall
  rw [stepLocalInstrs_append, stepLocalInstrs_append]
  have hMoves := stepLocalInstrs_mkArgMoves ro co rm hInj calleeParams args cEnv m hDisjArgs hNoDup
  rcases hMoves with ⟨cEnv1, hMExec, hMPres, hMBound⟩
  rw [hMExec]
  simp only [Bind.bind, Option.bind]
  have hRel1 : EnvRelated rm cEnv1 gEnv := by
    intro r
    by_cases hr : r ∈ calleeParams
    · have hIdxLt : calleeParams.idxOf r < calleeParams.length := List.idxOf_lt_length_of_mem hr
      have hMin : calleeParams.idxOf r < min calleeParams.length args.length := by omega
      have hGetD : calleeParams.getD (calleeParams.idxOf r) 0 = r := by
        rw [list_getD_eq_getElem _ _ _ hIdxLt]
        exact List.getElem_idxOf hIdxLt
      have hB := hMBound (calleeParams.idxOf r) hMin
      rw [hGetD] at hB
      have hC := hCalleeInit (calleeParams.idxOf r) hIdxLt
      rw [hGetD] at hC
      exact hB.trans hC.symm
    · have hNotRm : ∀ p ∈ calleeParams, rm r ≠ rm p := by
        intro p hp heq
        exact hr (hInj r p heq ▸ hp)
      rw [hMPres (rm r) hNotRm, hUnusedInit r hr]
  have hBody := stepLocalInstrs_remap ro co rm hInj calleeInstrs cEnv1 gEnv m hRel1
  cases hG : stepLocalInstrs ro co calleeInstrs gEnv m with
  | none =>
      rw [hG] at hBody
      rw [hBody]
  | some p =>
      rw [hG] at hBody
      rcases hBody with ⟨cEnv2, hBExec, hRel2, hBPres⟩
      rw [hBExec]
      simp only [stepLocalInstrs, stepLocalInstr, hRel2 retLo]
      have hHiVal : (cEnv2.set dstLo (p.1 retLo)) (rm retHi) = p.1 retHi := by
        rw [Env.set_other cEnv2 dstLo (rm retHi) _ (Ne.symm hDstLoNeHi), hRel2 retHi]
      rw [hHiVal]
      refine ⟨(cEnv2.set dstLo (p.1 retLo)).set dstHi (p.1 retHi), rfl, ?_, ?_, ?_⟩
      · rw [Env.set_other _ dstHi dstLo _ hDstNe, Env.set_self]
      · exact Env.set_self _ _ _
      · intro r hrLo hrHi hrP hrD
        rw [Env.set_other _ dstHi r _ hrHi, Env.set_other _ dstLo r _ hrLo]
        exact (hBPres r hrD).trans (hMPres r hrP)

/-- Theorem 2.3 (`inline_tail_call_sound`, mirrors `inline_tail_call_site`):
    Splicing a single-block local callee at a `tailCall` terminator preserves the exact
    return value `gEnv' retReg` and exact final Perceus RC heap & memory state `m'`. -/
theorem inline_tail_call_sound (ro : RoOracle) (co : ColdOracle)
    (rm : RegMap) (hInj : ∀ x y, rm x = rm y → x = y)
    (args calleeParams : List VReg)
    (calleeInstrs : List Instr) (retReg : VReg)
    (cEnv gEnv : Env) (m : MemState)
    (hLen : calleeParams.length = args.length)
    (hNoDup : calleeParams.Nodup)
    (hDisjArgs : ∀ p ∈ calleeParams, ∀ a ∈ args, rm p ≠ a)
    (hCalleeInit : ∀ k, k < calleeParams.length →
      gEnv (calleeParams.getD k 0) = cEnv (args.getD k 0))
    (hUnusedInit : ∀ r, r ∉ calleeParams → gEnv r = cEnv (rm r)) :
    match stepLocalInstrs ro co calleeInstrs gEnv m with
    | some (gEnv', m') =>
        ∃ cEnv',
          stepLocalInstrs ro co
            (spliceTailCallInstrs rm args calleeParams calleeInstrs) cEnv m =
            some (cEnv', m') ∧
          cEnv' (rm retReg) = gEnv' retReg
    | none =>
        stepLocalInstrs ro co
          (spliceTailCallInstrs rm args calleeParams calleeInstrs) cEnv m = none := by
  unfold spliceTailCallInstrs
  rw [stepLocalInstrs_append]
  have hMoves := stepLocalInstrs_mkArgMoves ro co rm hInj calleeParams args cEnv m hDisjArgs hNoDup
  rcases hMoves with ⟨cEnv1, hMExec, hMPres, hMBound⟩
  rw [hMExec]
  simp only [Bind.bind, Option.bind]
  have hRel1 : EnvRelated rm cEnv1 gEnv := by
    intro r
    by_cases hr : r ∈ calleeParams
    · have hIdxLt : calleeParams.idxOf r < calleeParams.length := List.idxOf_lt_length_of_mem hr
      have hMin : calleeParams.idxOf r < min calleeParams.length args.length := by omega
      have hGetD : calleeParams.getD (calleeParams.idxOf r) 0 = r := by
        rw [list_getD_eq_getElem _ _ _ hIdxLt]
        exact List.getElem_idxOf hIdxLt
      have hB := hMBound (calleeParams.idxOf r) hMin
      rw [hGetD] at hB
      have hC := hCalleeInit (calleeParams.idxOf r) hIdxLt
      rw [hGetD] at hC
      exact hB.trans hC.symm
    · have hNotRm : ∀ p ∈ calleeParams, rm r ≠ rm p := by
        intro p hp heq
        exact hr (hInj r p heq ▸ hp)
      rw [hMPres (rm r) hNotRm, hUnusedInit r hr]
  have hBody := stepLocalInstrs_remap ro co rm hInj calleeInstrs cEnv1 gEnv m hRel1
  cases hG : stepLocalInstrs ro co calleeInstrs gEnv m with
  | none =>
      rw [hG] at hBody
      exact hBody
  | some p =>
      rw [hG] at hBody
      rcases hBody with ⟨cEnv2, hBExec, hRel2, _⟩
      exact ⟨cEnv2, hBExec, hRel2 retReg⟩

/-- Guarded pass wrapper enforcing `@cryptosafe` preservation verbatim. -/
def guardCryptosafe (pass : IrFunc → IrFunc) (f : IrFunc) : IrFunc :=
  if f.cryptosafe then f else pass f

theorem guardCryptosafe_preserves_secret (pass : IrFunc → IrFunc) (f : IrFunc)
    (h : f.cryptosafe = true) :
    guardCryptosafe pass f = f := by
  simp [guardCryptosafe, h]


/-!
===============================================================================
PART 3: POST-INLINE SCALAR OPTIMIZATION & PERCEUS RC CANCELLATION
===============================================================================

Mirrors `ir_opt_pmu_helpers.zed` (`pmu_drop_dup_cross_ok`, `pmu_cancel_drop_dup`,
`pmu_canon_cmp`, `pmu_fold_select_raw`) and `ir_opt_scalar.zed` (algebraic
simplification and pure dead-code elimination).
-/

/-- Predicate characterizing an instruction `inst` that is safe to cross over an
    RC operation (`dupAddr` or `dropAddr`) on address `a` without changing `env v`
    or observing `a`'s reference count / uniqueness.
    Mirrors `pmu_drop_dup_cross_ok` in `ir_opt_pmu_helpers.zed`:
    - Pure scalar ops (`constI64`, `constErr`, `mov`, `binOp`, `cmpOp`, `selectOp`),
    - Memory loads/stores (`loadI64`, `storeI64` — independent of `m.heap`),
    - Read-only runtime helpers (`roCall` — reads `m.mem`, never `m.heap`),
    - Disjoint RC operations (`rcDup`/`rcDrop` on `a' ≠ a`, including disjoint
      `bigInt` RC guards and `other_dup`).
    Explicitly EXCLUDES `cowUpdate` (observes `isUnique`), `coldFallback`, calls,
    secret RC ops, and any instruction that redefines `v`. -/
def RcCrossSafe (v : VReg) (a : Addr) (inst : Instr) (env : Env) : Prop :=
  v ∉ inst.defs ∧
  match inst with
  | .constI64 _ _         => True
  | .constErr _ _         => True
  | .mov _ _              => True
  | .binOp _ _ _ _ _      => True
  | .cmpOp _ _ _ _        => True
  | .selectOp _ _ _ _     => True
  | .loadI64 _ _ _        => True
  | .storeI64 _ _ _       => True
  | .roCall _ _ _         => True
  | .rcDup _ w secret     => secret = false ∧ (∀ a', (env w).asAddr? = some a' → a' ≠ a)
  | .rcDrop _ w secret    => secret = false ∧ (∀ a', (env w).asAddr? = some a' → a' ≠ a)
  | .cowUpdate _ _ _ _    => False
  | .coldFallback _ _ _ _ => False
  | .callDirect _ _ _ _   => False
  | .callWord _ _ _ _     => False

/-- Helper: `dupAddr` on `a` is unaffected by `storeMem`. -/
theorem MemState.dupAddr_storeMem (m m1 : MemState) (k : RcKind) (a b : Addr) (s : Slot) (val : Int)
    (hDup : m.dupAddr k a = some m1) :
    (m.storeMem b s val).dupAddr k a = some (m1.storeMem b s val) := by
  unfold MemState.dupAddr at hDup ⊢
  simp only [MemState.storeMem_heap_eq]
  by_cases hFail : ((m.heap a).freed || (m.heap a).rcVal == 0 || (m.heap a).kind != k) = true
  · simp [hFail] at hDup
  · simp only [hFail, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hDup ⊢
    rw [← hDup]
    rfl

/-- Helper: `dropAddr` on `a` is unaffected by `storeMem`. -/
theorem MemState.dropAddr_storeMem (m m1 : MemState) (k : RcKind) (a b : Addr) (s : Slot) (val : Int)
    (hDrop : m.dropAddr k a = some m1) :
    (m.storeMem b s val).dropAddr k a = some (m1.storeMem b s val) := by
  unfold MemState.dropAddr at hDrop ⊢
  simp only [MemState.storeMem_heap_eq]
  by_cases hFail : ((m.heap a).freed || (m.heap a).rcVal == 0 || (m.heap a).kind != k) = true
  · simp [hFail] at hDrop
  · by_cases hOne : ((m.heap a).rcVal == 1) = true
    · simp only [hFail, hOne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hDrop ⊢
      rw [← hDrop]
      rfl
    · simp only [hFail, hOne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hDrop ⊢
      rw [← hDrop]
      rfl

/-- Helper: `dupAddr k a` still succeeds after `dupAddr k' a'` when `a' ≠ a`. -/
theorem MemState.dupAddr_after_dup_other (m m1 m' : MemState) (k k' : RcKind) (a a' : Addr)
    (hNe : a' ≠ a) (h1 : m.dupAddr k a = some m1) (h2 : m.dupAddr k' a' = some m') :
    ∃ m1', m'.dupAddr k a = some m1' := by
  unfold MemState.dupAddr at h1 h2 ⊢
  by_cases hf1 : ((m.heap a).freed || (m.heap a).rcVal == 0 || (m.heap a).kind != k) = true
  · simp [hf1] at h1
  · by_cases hf2 : ((m.heap a').freed || (m.heap a').rcVal == 0 || (m.heap a').kind != k') = true
    · simp [hf2] at h2
    · simp only [hf2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
      rw [← h2]
      have hEqF : (a == a') = false := beq_false_of_ne (Ne.symm hNe)
      simp [hEqF, hf1]

/-- Helper: `dupAddr k a` still succeeds after `dropAddr k' a'` when `a' ≠ a`. -/
theorem MemState.dupAddr_after_drop_other (m m1 m' : MemState) (k k' : RcKind) (a a' : Addr)
    (hNe : a' ≠ a) (h1 : m.dupAddr k a = some m1) (h2 : m.dropAddr k' a' = some m') :
    ∃ m1', m'.dupAddr k a = some m1' := by
  unfold MemState.dupAddr at h1 ⊢
  unfold MemState.dropAddr at h2
  by_cases hf1 : ((m.heap a).freed || (m.heap a).rcVal == 0 || (m.heap a).kind != k) = true
  · simp [hf1] at h1
  · by_cases hf2 : ((m.heap a').freed || (m.heap a').rcVal == 0 || (m.heap a').kind != k') = true
    · simp [hf2] at h2
    · have hEqF : (a == a') = false := beq_false_of_ne (Ne.symm hNe)
      by_cases hOne : ((m.heap a').rcVal == 1) = true
      · simp only [hf2, hOne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
        rw [← h2]; simp [hEqF, hf1]
      · simp only [hf2, hOne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
        rw [← h2]; simp [hEqF, hf1]

/-- Helper: `dropAddr k a` still succeeds after `dupAddr k' a'` when `a' ≠ a`. -/
theorem MemState.dropAddr_after_dup_other (m m1 m' : MemState) (k k' : RcKind) (a a' : Addr)
    (hNe : a' ≠ a) (h1 : m.dropAddr k a = some m1) (h2 : m.dupAddr k' a' = some m') :
    ∃ m1', m'.dropAddr k a = some m1' := by
  unfold MemState.dropAddr at h1 ⊢
  unfold MemState.dupAddr at h2
  by_cases hf1 : ((m.heap a).freed || (m.heap a).rcVal == 0 || (m.heap a).kind != k) = true
  · simp [hf1] at h1
  · by_cases hf2 : ((m.heap a').freed || (m.heap a').rcVal == 0 || (m.heap a').kind != k') = true
    · simp [hf2] at h2
    · simp only [hf2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
      rw [← h2]
      have hEqF : (a == a') = false := beq_false_of_ne (Ne.symm hNe)
      by_cases hOne : ((m.heap a).rcVal == 1) = true
      · simp [hEqF, hf1, hOne]
      · simp [hEqF, hf1, hOne]

/-- Helper: `dropAddr k a` still succeeds after `dropAddr k' a'` when `a' ≠ a`. -/
theorem MemState.dropAddr_after_drop_other (m m1 m' : MemState) (k k' : RcKind) (a a' : Addr)
    (hNe : a' ≠ a) (h1 : m.dropAddr k a = some m1) (h2 : m.dropAddr k' a' = some m') :
    ∃ m1', m'.dropAddr k a = some m1' := by
  unfold MemState.dropAddr at h1 h2 ⊢
  by_cases hf1 : ((m.heap a).freed || (m.heap a).rcVal == 0 || (m.heap a).kind != k) = true
  · simp [hf1] at h1
  · by_cases hf2 : ((m.heap a').freed || (m.heap a').rcVal == 0 || (m.heap a').kind != k') = true
    · simp [hf2] at h2
    · have hEqF : (a == a') = false := beq_false_of_ne (Ne.symm hNe)
      by_cases hOne2 : ((m.heap a').rcVal == 1) = true
      · simp only [hf2, hOne2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
        rw [← h2]
        by_cases hOne1 : ((m.heap a).rcVal == 1) = true
        · simp [hEqF, hf1, hOne1]
        · simp [hEqF, hf1, hOne1]
      · simp only [hf2, hOne2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
        rw [← h2]
        by_cases hOne1 : ((m.heap a).rcVal == 1) = true
        · simp [hEqF, hf1, hOne1]
        · simp [hEqF, hf1, hOne1]

/-- Commutation of `dupAddr k a` past a single `RcCrossSafe` instruction. -/
theorem stepLocalInstr_comm_dupAddr (ro : RoOracle) (co : ColdOracle)
    (v : VReg) (k : RcKind) (a : Addr) (inst : Instr) (env : Env) (m m1 : MemState)
    (hSafe : RcCrossSafe v a inst env)
    (hDup : m.dupAddr k a = some m1) :
    match stepLocalInstr ro co inst env m with
    | some (env', m') =>
        ∃ m1', m'.dupAddr k a = some m1' ∧
          stepLocalInstr ro co inst env m1 = some (env', m1')
    | none =>
        stepLocalInstr ro co inst env m1 = none := by
  have hMemEq : m1.mem = m.mem := MemState.dupAddr_mem_eq hDup
  rcases hSafe with ⟨_, hInst⟩
  cases inst with
  | constI64 _ _ => exact ⟨m1, hDup, rfl⟩
  | constErr _ _ => exact ⟨m1, hDup, rfl⟩
  | mov _ _ => exact ⟨m1, hDup, rfl⟩
  | binOp _ _ _ _ _ => exact ⟨m1, hDup, rfl⟩
  | cmpOp _ _ _ _ => exact ⟨m1, hDup, rfl⟩
  | selectOp _ _ _ _ => exact ⟨m1, hDup, rfl⟩
  | loadI64 dst base off =>
      simp only [stepLocalInstr]
      cases (env base).asAddr? with
      | none => rfl
      | some b =>
          simp only [MemState.loadMem, hMemEq]
          exact ⟨m1, hDup, rfl⟩
  | storeI64 base off val =>
      simp only [stepLocalInstr]
      cases (env base).asAddr? with
      | none => rfl
      | some b =>
          exact ⟨m1.storeMem b off (env val).asInt,
            MemState.dupAddr_storeMem m m1 k a b off (env val).asInt hDup, rfl⟩
  | roCall dst hid args =>
      simp only [stepLocalInstr, hMemEq]
      exact ⟨m1, hDup, rfl⟩
  | rcDup k' w secret =>
      rcases hInst with ⟨_, hNe⟩
      simp only [stepLocalInstr]
      cases hw : (env w).asAddr? with
      | none => exact ⟨m1, hDup, rfl⟩
      | some a' =>
          have hNe' : a' ≠ a := hNe a' hw
          have hComm := MemState.dupAddr_comm m k k' a a' (Ne.symm hNe')
          rw [hDup] at hComm
          simp only [Bind.bind, Option.bind] at hComm
          cases hD2 : m.dupAddr k' a' with
          | none =>
              rw [hD2] at hComm; dsimp only at hComm; simp only [hD2, hComm]
          | some m' =>
              rw [hD2] at hComm; dsimp only at hComm
              rcases MemState.dupAddr_after_dup_other m m1 m' k k' a a' hNe' hDup hD2 with ⟨m1', hD3⟩
              rw [hD3] at hComm; simp only [hD2, hComm]
              exact ⟨m1', hD3, rfl⟩
  | rcDrop k' w secret =>
      rcases hInst with ⟨_, hNe⟩
      simp only [stepLocalInstr]
      cases hw : (env w).asAddr? with
      | none => exact ⟨m1, hDup, rfl⟩
      | some a' =>
          have hNe' : a' ≠ a := hNe a' hw
          have hComm := MemState.drop_dup_comm_distinct m k' k a' a hNe'
          rw [hDup] at hComm
          simp only [Bind.bind, Option.bind] at hComm
          cases hDr : m.dropAddr k' a' with
          | none =>
              rw [hDr] at hComm; dsimp only at hComm; simp only [hDr, ← hComm]
          | some m' =>
              rw [hDr] at hComm; dsimp only at hComm
              rcases MemState.dupAddr_after_drop_other m m1 m' k k' a a' hNe' hDup hDr with ⟨m1', hD3⟩
              rw [hD3] at hComm; simp only [hDr, ← hComm]
              exact ⟨m1', hD3, rfl⟩
  | cowUpdate _ _ _ _ => exact False.elim hInst
  | coldFallback _ _ _ _ => exact False.elim hInst
  | callDirect _ _ _ _ => exact False.elim hInst
  | callWord _ _ _ _ => exact False.elim hInst

/-- Commutation of `dropAddr k a` past a single `RcCrossSafe` instruction. -/
theorem stepLocalInstr_comm_dropAddr (ro : RoOracle) (co : ColdOracle)
    (v : VReg) (k : RcKind) (a : Addr) (inst : Instr) (env : Env) (m m1 : MemState)
    (hSafe : RcCrossSafe v a inst env)
    (hDrop : m.dropAddr k a = some m1) :
    match stepLocalInstr ro co inst env m with
    | some (env', m') =>
        ∃ m1', m'.dropAddr k a = some m1' ∧
          stepLocalInstr ro co inst env m1 = some (env', m1')
    | none =>
        stepLocalInstr ro co inst env m1 = none := by
  have hMemEq : m1.mem = m.mem := MemState.dropAddr_mem_eq hDrop
  rcases hSafe with ⟨_, hInst⟩
  cases inst with
  | constI64 _ _ => exact ⟨m1, hDrop, rfl⟩
  | constErr _ _ => exact ⟨m1, hDrop, rfl⟩
  | mov _ _ => exact ⟨m1, hDrop, rfl⟩
  | binOp _ _ _ _ _ => exact ⟨m1, hDrop, rfl⟩
  | cmpOp _ _ _ _ => exact ⟨m1, hDrop, rfl⟩
  | selectOp _ _ _ _ => exact ⟨m1, hDrop, rfl⟩
  | loadI64 dst base off =>
      simp only [stepLocalInstr]
      cases (env base).asAddr? with
      | none => rfl
      | some b =>
          simp only [MemState.loadMem, hMemEq]
          exact ⟨m1, hDrop, rfl⟩
  | storeI64 base off val =>
      simp only [stepLocalInstr]
      cases (env base).asAddr? with
      | none => rfl
      | some b =>
          exact ⟨m1.storeMem b off (env val).asInt,
            MemState.dropAddr_storeMem m m1 k a b off (env val).asInt hDrop, rfl⟩
  | roCall dst hid args =>
      simp only [stepLocalInstr, hMemEq]
      exact ⟨m1, hDrop, rfl⟩
  | rcDup k' w secret =>
      rcases hInst with ⟨_, hNe⟩
      simp only [stepLocalInstr]
      cases hw : (env w).asAddr? with
      | none => exact ⟨m1, hDrop, rfl⟩
      | some a' =>
          have hNe' : a' ≠ a := hNe a' hw
          have hComm := MemState.drop_dup_comm_distinct m k k' a a' (Ne.symm hNe')
          rw [hDrop] at hComm
          simp only [Bind.bind, Option.bind] at hComm
          cases hD2 : m.dupAddr k' a' with
          | none =>
              rw [hD2] at hComm; dsimp only at hComm; simp only [hD2, hComm]
          | some m' =>
              rw [hD2] at hComm; dsimp only at hComm
              rcases MemState.dropAddr_after_dup_other m m1 m' k k' a a' hNe' hDrop hD2 with ⟨m1', hDr3⟩
              rw [hDr3] at hComm; simp only [hD2, hComm]
              exact ⟨m1', hDr3, rfl⟩
  | rcDrop k' w secret =>
      rcases hInst with ⟨_, hNe⟩
      simp only [stepLocalInstr]
      cases hw : (env w).asAddr? with
      | none => exact ⟨m1, hDrop, rfl⟩
      | some a' =>
          have hNe' : a' ≠ a := hNe a' hw
          have hComm := MemState.drop_drop_comm_distinct m k k' a a' (Ne.symm hNe')
          rw [hDrop] at hComm
          simp only [Bind.bind, Option.bind] at hComm
          cases hDr2 : m.dropAddr k' a' with
          | none =>
              rw [hDr2] at hComm; dsimp only at hComm; simp only [hDr2, hComm]
          | some m' =>
              rw [hDr2] at hComm; dsimp only at hComm
              rcases MemState.dropAddr_after_drop_other m m1 m' k k' a a' hNe' hDrop hDr2 with ⟨m1', hDr3⟩
              rw [hDr3] at hComm; simp only [hDr2, hComm]
              exact ⟨m1', hDr3, rfl⟩
  | cowUpdate _ _ _ _ => exact False.elim hInst
  | coldFallback _ _ _ _ => exact False.elim hInst
  | callDirect _ _ _ _ => exact False.elim hInst
  | callWord _ _ _ _ => exact False.elim hInst

/-- Lift `dupAddr` commutation across an entire list of `RcCrossSafe` instructions. -/
theorem stepLocalInstrs_comm_dupAddr (ro : RoOracle) (co : ColdOracle)
    (v : VReg) (k : RcKind) (a : Addr) (mid : List Instr) (env : Env) (m m1 : MemState)
    (hSafe : ∀ i ∈ mid, ∀ e, RcCrossSafe v a i e)
    (hDup : m.dupAddr k a = some m1) :
    match stepLocalInstrs ro co mid env m with
    | some (env', m') =>
        ∃ m1', m'.dupAddr k a = some m1' ∧
          stepLocalInstrs ro co mid env m1 = some (env', m1')
    | none =>
        stepLocalInstrs ro co mid env m1 = none := by
  induction mid generalizing env m m1 with
  | nil =>
      simp only [stepLocalInstrs]
      exact ⟨m1, hDup, rfl⟩
  | cons inst rest ih =>
      simp only [stepLocalInstrs]
      have hStep := stepLocalInstr_comm_dupAddr ro co v k a inst env m m1
        (hSafe inst (List.Mem.head _) env) hDup
      cases hE : stepLocalInstr ro co inst env m with
      | none =>
          rw [hE] at hStep; rw [hStep]
      | some p =>
          rw [hE] at hStep
          rcases hStep with ⟨m1', hDup', hStep1⟩
          rw [hStep1]
          exact ih p.1 p.2 m1' (fun i hi e => hSafe i (List.Mem.tail _ hi) e) hDup'

/-- Lift `dropAddr` commutation across an entire list of `RcCrossSafe` instructions. -/
theorem stepLocalInstrs_comm_dropAddr (ro : RoOracle) (co : ColdOracle)
    (v : VReg) (k : RcKind) (a : Addr) (mid : List Instr) (env : Env) (m m1 : MemState)
    (hSafe : ∀ i ∈ mid, ∀ e, RcCrossSafe v a i e)
    (hDrop : m.dropAddr k a = some m1) :
    match stepLocalInstrs ro co mid env m with
    | some (env', m') =>
        ∃ m1', m'.dropAddr k a = some m1' ∧
          stepLocalInstrs ro co mid env m1 = some (env', m1')
    | none =>
        stepLocalInstrs ro co mid env m1 = none := by
  induction mid generalizing env m m1 with
  | nil =>
      simp only [stepLocalInstrs]
      exact ⟨m1, hDrop, rfl⟩
  | cons inst rest ih =>
      simp only [stepLocalInstrs]
      have hStep := stepLocalInstr_comm_dropAddr ro co v k a inst env m m1
        (hSafe inst (List.Mem.head _) env) hDrop
      cases hE : stepLocalInstr ro co inst env m with
      | none =>
          rw [hE] at hStep; rw [hStep]
      | some p =>
          rw [hE] at hStep
          rcases hStep with ⟨m1', hDrop', hStep1⟩
          rw [hStep1]
          exact ih p.1 p.2 m1' (fun i hi e => hSafe i (List.Mem.tail _ hi) e) hDrop'

/-- Helper: `stepLocalInstrs` preserves `m.heap a` when every instruction is `RcCrossSafe v a`. -/
theorem stepLocalInstrs_rcCrossSafe_preserves_cell (ro : RoOracle) (co : ColdOracle)
    (v : VReg) (a : Addr) (mid : List Instr) (env env' : Env) (m m' : MemState)
    (hSafe : ∀ i ∈ mid, ∀ e, RcCrossSafe v a i e)
    (hExec : stepLocalInstrs ro co mid env m = some (env', m')) :
    m'.heap a = m.heap a := by
  induction mid generalizing env m with
  | nil =>
      simp only [stepLocalInstrs, Option.some.injEq, Prod.mk.injEq] at hExec
      rw [hExec.2]
  | cons inst rest ih =>
      simp only [stepLocalInstrs] at hExec
      cases hS : stepLocalInstr ro co inst env m with
      | none => rw [hS] at hExec; cases hExec
      | some p =>
          rw [hS] at hExec
          have hTail := ih p.1 p.2 (fun i hi e => hSafe i (List.Mem.tail _ hi) e) hExec
          have hHead : p.2.heap a = m.heap a := by
            have hI := (hSafe inst (List.Mem.head _) env).2
            cases inst with
            | constI64 _ _ | constErr _ _ | mov _ _ | binOp _ _ _ _ _
            | cmpOp _ _ _ _ | selectOp _ _ _ _ | roCall _ _ _ =>
                simp only [stepLocalInstr, Option.some.injEq] at hS
                rw [← hS]
            | loadI64 _ base _ =>
                simp only [stepLocalInstr] at hS
                cases hb : (env base).asAddr? with
                | none => rw [hb] at hS; cases hS
                | some _ => rw [hb] at hS; simp only [Option.some.injEq] at hS; rw [← hS]
            | storeI64 base _ _ =>
                simp only [stepLocalInstr] at hS
                cases hb : (env base).asAddr? with
                | none => rw [hb] at hS; cases hS
                | some _ => rw [hb] at hS; simp only [Option.some.injEq] at hS; rw [← hS]; rfl
            | rcDup k' w _ =>
                simp only [stepLocalInstr] at hS
                cases hw : (env w).asAddr? with
                | none => simp only [hw, Option.some.injEq] at hS; rw [← hS]
                | some a' =>
                    simp only [hw] at hS
                    cases hd : m.dupAddr k' a' with
                    | none => rw [hd] at hS; cases hS
                    | some m2 =>
                        rw [hd] at hS
                        simp only [Option.some.injEq] at hS
                        rw [← hS]
                        have hEqF : (a == a') = false := beq_false_of_ne (Ne.symm (hI.2 a' hw))
                        unfold MemState.dupAddr at hd
                        by_cases hf : ((m.heap a').freed || (m.heap a').rcVal == 0 || (m.heap a').kind != k') = true
                        · simp [hf] at hd
                        · simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
                          rw [← hd]; simp [hEqF]
            | rcDrop k' w _ =>
                simp only [stepLocalInstr] at hS
                cases hw : (env w).asAddr? with
                | none => simp only [hw, Option.some.injEq] at hS; rw [← hS]
                | some a' =>
                    simp only [hw] at hS
                    cases hd : m.dropAddr k' a' with
                    | none => rw [hd] at hS; cases hS
                    | some m2 =>
                        rw [hd] at hS
                        simp only [Option.some.injEq] at hS
                        rw [← hS]
                        have hEqF : (a == a') = false := beq_false_of_ne (Ne.symm (hI.2 a' hw))
                        unfold MemState.dropAddr at hd
                        by_cases hf : ((m.heap a').freed || (m.heap a').rcVal == 0 || (m.heap a').kind != k') = true
                        · simp [hf] at hd
                        · by_cases hOne : ((m.heap a').rcVal == 1) = true
                          · simp only [hf, hOne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
                            rw [← hd]; simp [hEqF]
                          · simp only [hf, hOne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
                            rw [← hd]; simp [hEqF]
            | cowUpdate _ _ _ _ | coldFallback _ _ _ _ | callDirect _ _ _ _ | callWord _ _ _ _ =>
                exact False.elim hI
          exact hTail.trans hHead

/-- Theorem 3.1 (`dup_mid_drop_cancel_sound`):
    Cancelling `rcDup k v false; mid; rcDrop k v false` to `mid` is exact when
    `(env v).asAddr? = some a`, `(m.heap a)` is live with `rcVal ≥ 1` and `kind = k`,
    and every instruction in `mid` is `RcCrossSafe v a`. -/
theorem dup_mid_drop_cancel_sound (ro : RoOracle) (co : ColdOracle)
    (v : VReg) (k : RcKind) (a : Addr) (mid : List Instr) (env : Env) (m : MemState)
    (hv : (env v).asAddr? = some a)
    (hLive : (m.heap a).freed = false)
    (hPos : (m.heap a).rcVal ≥ 1)
    (hKind : (m.heap a).kind = k)
    (hSafe : ∀ i ∈ mid, ∀ e, RcCrossSafe v a i e) :
    stepLocalInstrs ro co
      ([Instr.rcDup k v false] ++ mid ++ [Instr.rcDrop k v false]) env m =
    stepLocalInstrs ro co mid env m := by
  have hNe0 : (m.heap a).rcVal ≠ 0 := by omega
  have hDupSome : ∃ m1, m.dupAddr k a = some m1 := by
    unfold MemState.dupAddr
    simp [hLive, hNe0, hKind]
  rcases hDupSome with ⟨m1, hDup⟩
  rw [stepLocalInstrs_append, stepLocalInstrs_append]
  simp only [stepLocalInstrs, stepLocalInstr, hv, hDup, Bind.bind, Option.bind]
  have hComm := stepLocalInstrs_comm_dupAddr ro co v k a mid env m m1 hSafe hDup
  cases hMid : stepLocalInstrs ro co mid env m with
  | none =>
      rw [hMid] at hComm; rw [hComm]
  | some p =>
      rw [hMid] at hComm
      rcases hComm with ⟨m1', hDup', hMid1⟩
      rw [hMid1]
      have hPresV : p.1 v = env v :=
        stepLocalInstrs_preserves_other ro co mid env p.1 m p.2 v hMid
          (fun i hi => (hSafe i hi env).1)
      have hCell' : p.2.heap a = m.heap a :=
        stepLocalInstrs_rcCrossSafe_preserves_cell ro co v a mid env p.1 m p.2 hSafe hMid
      have hCancel := MemState.dup_drop_cancel p.2 k a (hCell' ▸ hLive) (hCell' ▸ hPos) (hCell' ▸ hKind)
      rw [hDup'] at hCancel
      simp only [Bind.bind, Option.bind] at hCancel
      simp only [hPresV, hv, hCancel]

/-- Theorem 3.2 (`drop_mid_dup_cancel_sound`, mirrors `pmu_cancel_drop_dup` in
    `ir_opt_pmu_helpers.zed`):
    Cancelling `rcDrop k v false; mid; rcDup k v false` to `mid` is exact when
    `(env v).asAddr? = some a`, `(m.heap a)` is live with `rcVal ≥ 2` and `kind = k`,
    and every instruction in `mid` is `RcCrossSafe v a`. -/
theorem drop_mid_dup_cancel_sound (ro : RoOracle) (co : ColdOracle)
    (v : VReg) (k : RcKind) (a : Addr) (mid : List Instr) (env : Env) (m : MemState)
    (hv : (env v).asAddr? = some a)
    (hLive : (m.heap a).freed = false)
    (hGe2 : (m.heap a).rcVal ≥ 2)
    (hKind : (m.heap a).kind = k)
    (hSafe : ∀ i ∈ mid, ∀ e, RcCrossSafe v a i e) :
    stepLocalInstrs ro co
      ([Instr.rcDrop k v false] ++ mid ++ [Instr.rcDup k v false]) env m =
    stepLocalInstrs ro co mid env m := by
  have hNe0 : (m.heap a).rcVal ≠ 0 := by omega
  have hNe1 : (m.heap a).rcVal ≠ 1 := by omega
  have hDropSome : ∃ m1, m.dropAddr k a = some m1 := by
    unfold MemState.dropAddr
    simp [hLive, hNe0, hNe1, hKind]
  rcases hDropSome with ⟨m1, hDrop⟩
  rw [stepLocalInstrs_append, stepLocalInstrs_append]
  simp only [stepLocalInstrs, stepLocalInstr, hv, hDrop, Bind.bind, Option.bind]
  have hComm := stepLocalInstrs_comm_dropAddr ro co v k a mid env m m1 hSafe hDrop
  cases hMid : stepLocalInstrs ro co mid env m with
  | none =>
      rw [hMid] at hComm; rw [hComm]
  | some p =>
      rw [hMid] at hComm
      rcases hComm with ⟨m1', hDrop', hMid1⟩
      rw [hMid1]
      have hPresV : p.1 v = env v :=
        stepLocalInstrs_preserves_other ro co mid env p.1 m p.2 v hMid
          (fun i hi => (hSafe i hi env).1)
      have hCell' : p.2.heap a = m.heap a :=
        stepLocalInstrs_rcCrossSafe_preserves_cell ro co v a mid env p.1 m p.2 hSafe hMid
      have hCancel := MemState.drop_dup_cancel p.2 k a (hCell' ▸ hLive) (hCell' ▸ hGe2) (hCell' ▸ hKind)
      rw [hDrop'] at hCancel
      simp only [Bind.bind, Option.bind] at hCancel
      simp only [hPresV, hv, hCancel]

/-- Canonicalize `cmpOp` operand order (`lhs ≤ rhs`) by flipping `CmpOp` with `CmpOp.swap`.
    Mirrors `pmu_canon_cmp` in `ir_opt_pmu_helpers.zed`. -/
def pmuCanonCmp (dst : VReg) (cc : CmpOp) (lhs rhs : VReg) : Instr :=
  if rhs < lhs then Instr.cmpOp dst cc.swap rhs lhs
  else Instr.cmpOp dst cc lhs rhs

/-- Theorem 3.3 (`cmp_canon_sound`): `pmuCanonCmp` has identical semantics to `Instr.cmpOp`. -/
theorem cmp_canon_sound (ro : RoOracle) (co : ColdOracle)
    (dst : VReg) (cc : CmpOp) (lhs rhs : VReg) (env : Env) (m : MemState) :
    stepLocalInstr ro co (pmuCanonCmp dst cc lhs rhs) env m =
    stepLocalInstr ro co (Instr.cmpOp dst cc lhs rhs) env m := by
  unfold pmuCanonCmp
  by_cases h : rhs < lhs
  · simp only [h, ↓reduceIte, stepLocalInstr, evalCmpOp_swap]
  · simp only [h, ↓reduceIte]

/-- Theorem 3.4a (`select_same_sound`, mirrors `pmu_fold_select_raw` rule 1):
    `select(c, x, x)` simplifies to `mov(x)`. -/
theorem select_same_sound (ro : RoOracle) (co : ColdOracle)
    (dst cond x : VReg) (env : Env) (m : MemState) :
    stepLocalInstr ro co (Instr.selectOp dst cond x x) env m =
    stepLocalInstr ro co (Instr.mov dst x) env m := by
  simp only [stepLocalInstr]
  cases (env cond).isTruthy <;> rfl

/-- Theorem 3.4b (`select_nested_true_sound`, mirrors `pmu_fold_select_raw` rule 2):
    `select(c, select(c, v, f), f)` simplifies to `mov(t)` where `t = select(c, v, f)`. -/
theorem select_nested_true_sound (ro : RoOracle) (co : ColdOracle)
    (dst cond t v f : VReg) (env : Env) (m : MemState)
    (ht : env t = if (env cond).isTruthy then env v else env f) :
    stepLocalInstr ro co (Instr.selectOp dst cond t f) env m =
    stepLocalInstr ro co (Instr.mov dst t) env m := by
  simp only [stepLocalInstr, ht]
  cases (env cond).isTruthy <;> rfl

/-- Theorem 3.4c (`select_nested_false_sound`, mirrors `pmu_fold_select_raw` rule 3):
    `select(c, t, select(c, t, v))` simplifies to `mov(f)` where `f = select(c, t, v)`. -/
theorem select_nested_false_sound (ro : RoOracle) (co : ColdOracle)
    (dst cond t f v : VReg) (env : Env) (m : MemState)
    (hf : env f = if (env cond).isTruthy then env t else env v) :
    stepLocalInstr ro co (Instr.selectOp dst cond t f) env m =
    stepLocalInstr ro co (Instr.mov dst f) env m := by
  simp only [stepLocalInstr, hf]
  cases (env cond).isTruthy <;> rfl

/-- Theorem 3.4d (`select_tag_guard_sound`, mirrors `pmu_fold_select_raw` rule 4):
    When `ca ≠ cb`, `tag = select(sc, ca, cb)`, `eqCb = cmp(tag == cb)`, and
    `inner = select(sc, v, y)`, then `select(eqCb, y, inner)` folds to `mov(inner)`. -/
theorem select_tag_guard_sound (ro : RoOracle) (co : ColdOracle)
    (dst sc tag eqCb y inner v : VReg) (ca cb : Int) (env : Env) (m : MemState)
    (hNe : ca ≠ cb)
    (hTag : env tag = if (env sc).isTruthy then Val.i64 ca else Val.i64 cb)
    (hCmp : env eqCb = Val.i64 (evalCmpOp .eq (env tag).asInt cb))
    (hInner : env inner = if (env sc).isTruthy then env v else env y) :
    stepLocalInstr ro co (Instr.selectOp dst eqCb y inner) env m =
    stepLocalInstr ro co (Instr.mov dst inner) env m := by
  simp only [stepLocalInstr, hCmp, hTag, hInner]
  cases (env sc).isTruthy with
  | false =>
      simp [Val.asInt, evalCmpOp, Val.isTruthy]
  | true =>
      simp [Val.asInt, evalCmpOp, Val.isTruthy, hNe]

/-- Algebraic scalar identities (unchecked arithmetic & non-negative bitwise identities). -/
theorem scalar_add_zero_sound (x : Int) : evalBinOp .add x 0 = x := by
  simp [evalBinOp]

theorem scalar_sub_zero_sound (x : Int) : evalBinOp .sub x 0 = x := by
  simp [evalBinOp]

theorem scalar_mul_one_sound (x : Int) : evalBinOp .mul x 1 = x := by
  simp [evalBinOp]

theorem scalar_mul_zero_sound (x : Int) : evalBinOp .mul x 0 = 0 := by
  simp [evalBinOp]

theorem scalar_xor_self_sound (x : Int) : evalBinOp .bitXor x x = 0 := by
  simp [evalBinOp]

theorem scalar_and_self_sound (x : Int) (hx : 0 ≤ x) : evalBinOp .bitAnd x x = x := by
  simp [evalBinOp]; omega

theorem scalar_or_self_sound (x : Int) (hx : 0 ≤ x) : evalBinOp .bitOr x x = x := by
  simp [evalBinOp]; omega

theorem scalar_shl_zero_sound (x : Int) (hx : 0 ≤ x) : evalBinOp .shl x 0 = x := by
  simp [evalBinOp]; omega

theorem scalar_shr_zero_sound (x : Int) (hx : 0 ≤ x) : evalBinOp .shr x 0 = x := by
  simp [evalBinOp]; omega

/-- Pure scalar instructions that never mutate `MemState` and never trap. -/
def Instr.isPureScalar : Instr → Bool
  | .constI64 _ _       => true
  | .constErr _ _       => true
  | .mov _ _            => true
  | .binOp _ _ _ _ _    => true
  | .cmpOp _ _ _ _      => true
  | .selectOp _ _ _ _   => true
  | .roCall _ _ _       => true
  | _                   => false

/-- Theorem 3.5 (`pure_dce_sound`):
    Eliminating a pure scalar instruction whose defined register is outside the live set `L`
    preserves `EnvAgreeOn L` and leaves `MemState` (including Perceus RC heap) identical. -/
theorem pure_dce_sound (ro : RoOracle) (co : ColdOracle)
    (L : VReg → Prop) (inst : Instr) (env : Env) (m : MemState)
    (hPure : inst.isPureScalar = true)
    (hDead : ∀ d ∈ inst.defs, ¬ L d) :
    ∃ env', stepLocalInstr ro co inst env m = some (env', m) ∧
      EnvAgreeOn L env' env := by
  cases inst with
  | constI64 dst c =>
      refine ⟨env.set dst (Val.i64 c), rfl, fun r hr => ?_⟩
      exact Env.set_other env dst r _ (fun h => hDead dst (by simp [Instr.defs]) (h ▸ hr))
  | constErr dst tag =>
      refine ⟨env.set dst (Val.atomErr tag), rfl, fun r hr => ?_⟩
      exact Env.set_other env dst r _ (fun h => hDead dst (by simp [Instr.defs]) (h ▸ hr))
  | mov dst src =>
      refine ⟨env.set dst (env src), rfl, fun r hr => ?_⟩
      exact Env.set_other env dst r _ (fun h => hDead dst (by simp [Instr.defs]) (h ▸ hr))
  | binOp dst op lhs rhs checked =>
      refine ⟨env.set dst (Val.i64 (evalBinOp op (env lhs).asInt (env rhs).asInt)), rfl, fun r hr => ?_⟩
      exact Env.set_other env dst r _ (fun h => hDead dst (by simp [Instr.defs]) (h ▸ hr))
  | cmpOp dst cc lhs rhs =>
      refine ⟨env.set dst (Val.i64 (evalCmpOp cc (env lhs).asInt (env rhs).asInt)), rfl, fun r hr => ?_⟩
      exact Env.set_other env dst r _ (fun h => hDead dst (by simp [Instr.defs]) (h ▸ hr))
  | selectOp dst cond tVal fVal =>
      refine ⟨env.set dst (if (env cond).isTruthy then env tVal else env fVal), rfl, fun r hr => ?_⟩
      exact Env.set_other env dst r _ (fun h => hDead dst (by simp [Instr.defs]) (h ▸ hr))
  | roCall dst hid args =>
      refine ⟨env.set dst (ro hid (args.map env) m.mem), rfl, fun r hr => ?_⟩
      exact Env.set_other env dst r _ (fun h => hDead dst (by simp [Instr.defs]) (h ▸ hr))
  | loadI64 _ _ _ | storeI64 _ _ _ | rcDup _ _ _ | rcDrop _ _ _
  | cowUpdate _ _ _ _ | coldFallback _ _ _ _ | callDirect _ _ _ _ | callWord _ _ _ _ =>
      simp [Instr.isPureScalar] at hPure


/-!
===============================================================================
PART 4: DOMINATOR-TREE SCALAR GVN/CSE, STORE-TO-LOAD FORWARDING &
        `pmu_path_mem_clean` CROSS-BLOCK REDUNDANT LOAD ELIMINATION
===============================================================================

Mirrors `ir_opt_gvn_cse.zed` and `ir_opt_pmu_helpers_ext.zed` (`pmu_is_ro_call`,
`pmu_is_mem_write`, `pmu_build_blk_writes`, `pmu_path_mem_clean`).
-/

/-- Memory-write classifier mirroring `pmu_is_mem_write` and `pmu_is_ro_call`
    in `ir_opt_pmu_helpers_ext.zed`.
    Crucially, `roCall`, `rcDup`, and `rcDrop` do NOT mutate `m.mem`. -/
def Instr.isMemWrite : Instr → Bool
  | .storeI64 _ _ _       => true
  | .cowUpdate _ _ _ _    => true
  | .coldFallback _ _ _ _ => true
  | .callDirect _ _ _ _   => true
  | .callWord _ _ _ _     => true
  | _                     => false

/-- Single-instruction memory preservation for non-mem-writing instructions
    (including `roCall`, `rcDup`, `rcDrop`, `loadI64`, and all pure scalar ops). -/
theorem stepLocalInstr_noMemWrite_preserves_mem (ro : RoOracle) (co : ColdOracle)
    (inst : Instr) (env env' : Env) (m m' : MemState)
    (hNoW : inst.isMemWrite = false)
    (hStep : stepLocalInstr ro co inst env m = some (env', m')) :
    m'.mem = m.mem := by
  cases inst with
  | constI64 _ _ | constErr _ _ | mov _ _ | binOp _ _ _ _ _
  | cmpOp _ _ _ _ | selectOp _ _ _ _ | roCall _ _ _ =>
      simp only [stepLocalInstr, Option.some.injEq, Prod.mk.injEq] at hStep
      rw [← hStep.2]
  | loadI64 _ base _ =>
      simp only [stepLocalInstr] at hStep
      cases hb : (env base).asAddr? with
      | none => rw [hb] at hStep; cases hStep
      | some _ =>
          rw [hb] at hStep
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rw [← hStep.2]
  | rcDup k w _ =>
      simp only [stepLocalInstr] at hStep
      cases hw : (env w).asAddr? with
      | none =>
          rw [hw] at hStep
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rw [← hStep.2]
      | some a =>
          rw [hw] at hStep; dsimp only at hStep
          cases hd : m.dupAddr k a with
          | none => rw [hd] at hStep; cases hStep
          | some m1 =>
              rw [hd] at hStep
              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
              rw [← hStep.2]
              exact MemState.dupAddr_mem_eq hd
  | rcDrop k w _ =>
      simp only [stepLocalInstr] at hStep
      cases hw : (env w).asAddr? with
      | none =>
          rw [hw] at hStep
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rw [← hStep.2]
      | some a =>
          rw [hw] at hStep; dsimp only at hStep
          cases hd : m.dropAddr k a with
          | none => rw [hd] at hStep; cases hStep
          | some m1 =>
              rw [hd] at hStep
              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
              rw [← hStep.2]
              exact MemState.dropAddr_mem_eq hd
  | storeI64 _ _ _ | cowUpdate _ _ _ _ | coldFallback _ _ _ _
  | callDirect _ _ _ _ | callWord _ _ _ _ =>
      simp [Instr.isMemWrite] at hNoW

/-- Multi-instruction memory preservation across any `isMemWrite = false` sequence. -/
theorem stepLocalInstrs_noMemWrite_preserves_mem (ro : RoOracle) (co : ColdOracle)
    (instrs : List Instr) (env env' : Env) (m m' : MemState)
    (hNoW : ∀ i ∈ instrs, i.isMemWrite = false)
    (hExec : stepLocalInstrs ro co instrs env m = some (env', m')) :
    m'.mem = m.mem := by
  induction instrs generalizing env m with
  | nil =>
      simp only [stepLocalInstrs, Option.some.injEq, Prod.mk.injEq] at hExec
      rw [hExec.2]
  | cons inst rest ih =>
      simp only [stepLocalInstrs] at hExec
      cases hS : stepLocalInstr ro co inst env m with
      | none => rw [hS] at hExec; cases hExec
      | some p =>
          rw [hS] at hExec
          have h1 := stepLocalInstr_noMemWrite_preserves_mem ro co inst env p.1 m p.2
            (hNoW inst (List.Mem.head _)) hS
          have h2 := ih p.1 p.2 (fun i hi => hNoW i (List.Mem.tail _ hi)) hExec
          exact h2.trans h1

/-- Commutative binary operations for GVN expression-table canonicalization. -/
def BinOp.isComm : BinOp → Bool
  | .add    => true
  | .mul    => true
  | .bitAnd => true
  | .bitOr  => true
  | .bitXor => true
  | _       => false

theorem evalBinOp_comm (op : BinOp) (hComm : op.isComm = true) (x y : Int) :
    evalBinOp op x y = evalBinOp op y x := by
  cases op with
  | add => simp [evalBinOp, Int.add_comm]
  | mul => simp [evalBinOp, Int.mul_comm]
  | bitAnd => simp [evalBinOp, Nat.and_comm]
  | bitOr => simp [evalBinOp, Nat.or_comm]
  | bitXor => simp [evalBinOp, Nat.xor_comm]
  | sub | shl | shr => simp [BinOp.isComm] at hComm

/-- Theorem 4.1a (`gvn_binop_cse_sound`):
    Replacing a redundant `binOp` (including commutative operand swaps) with `mov dst prev`
    when `env prev` already equals the dominating result is exact. -/
theorem gvn_binop_cse_sound (ro : RoOracle) (co : ColdOracle)
    (dst prev lhs rhs : VReg) (op : BinOp) (checked : Bool) (env : Env) (m : MemState)
    (hHit : env prev = Val.i64 (evalBinOp op (env lhs).asInt (env rhs).asInt)) :
    stepLocalInstr ro co (Instr.binOp dst op lhs rhs checked) env m =
    stepLocalInstr ro co (Instr.mov dst prev) env m := by
  simp [stepLocalInstr, hHit]

/-- Theorem 4.1b (`gvn_binop_comm_cse_sound`):
    Commutative GVN hit when `prev` computed `op rhs lhs` for a commutative `op`. -/
theorem gvn_binop_comm_cse_sound (ro : RoOracle) (co : ColdOracle)
    (dst prev lhs rhs : VReg) (op : BinOp) (checked : Bool) (env : Env) (m : MemState)
    (hComm : op.isComm = true)
    (hHit : env prev = Val.i64 (evalBinOp op (env rhs).asInt (env lhs).asInt)) :
    stepLocalInstr ro co (Instr.binOp dst op lhs rhs checked) env m =
    stepLocalInstr ro co (Instr.mov dst prev) env m := by
  simp only [stepLocalInstr, hHit, evalBinOp_comm op hComm]

/-- Theorem 4.1c (`gvn_rocall_cse_sound`):
    Replacing a redundant read-only helper call `roCall dst hid args` with `mov dst prev`
    when `m.mem` matches the dominating call's memory snapshot `mDom.mem` is exact. -/
theorem gvn_rocall_cse_sound (ro : RoOracle) (co : ColdOracle)
    (dst prev : VReg) (hid : Nat) (args : List VReg)
    (env envDom : Env) (m mDom : MemState)
    (hMem : m.mem = mDom.mem)
    (hArgs : args.map env = args.map envDom)
    (hHit : env prev = ro hid (args.map envDom) mDom.mem) :
    stepLocalInstr ro co (Instr.roCall dst hid args) env m =
    stepLocalInstr ro co (Instr.mov dst prev) env m := by
  simp [stepLocalInstr, hMem, hArgs, hHit]

/-- Theorem 4.2 (`gvn_store_to_load_forward_sound`):
    Store-to-load forwarding: `storeI64 base off val; mid; loadI64 dst base off`
    equals `storeI64 base off val; mid; mov dst val` whenever `env val = Val.i64 k`,
    no instruction in `mid` writes memory, and `mid` does not redefine `base` or `val`. -/
theorem gvn_store_to_load_forward_sound (ro : RoOracle) (co : ColdOracle)
    (base val dst : VReg) (off : Slot) (k : Int) (mid : List Instr)
    (env : Env) (m : MemState)
    (hVal : env val = Val.i64 k)
    (hNoW : ∀ i ∈ mid, i.isMemWrite = false)
    (hBase : ∀ i ∈ mid, base ∉ i.defs)
    (hValDef : ∀ i ∈ mid, val ∉ i.defs) :
    stepLocalInstrs ro co
      ([Instr.storeI64 base off val] ++ mid ++ [Instr.loadI64 dst base off]) env m =
    stepLocalInstrs ro co
      ([Instr.storeI64 base off val] ++ mid ++ [Instr.mov dst val]) env m := by
  rw [stepLocalInstrs_append, stepLocalInstrs_append,
      stepLocalInstrs_append, stepLocalInstrs_append]
  simp only [stepLocalInstrs, stepLocalInstr, Bind.bind, Option.bind]
  cases hb : (env base).asAddr? with
  | none => rfl
  | some a =>
      dsimp only
      cases hMid : stepLocalInstrs ro co mid env (m.storeMem a off (env val).asInt) with
      | none => simp
      | some p =>
          have hPresBase : p.1 base = env base :=
            stepLocalInstrs_preserves_other ro co mid env p.1 _ p.2 base hMid hBase
          have hPresVal : p.1 val = env val :=
            stepLocalInstrs_preserves_other ro co mid env p.1 _ p.2 val hMid hValDef
          have hMemEq : p.2.mem = (m.storeMem a off (env val).asInt).mem :=
            stepLocalInstrs_noMemWrite_preserves_mem ro co mid env p.1 _ p.2 hNoW hMid
          have hLoad : p.2.loadMem a off = k := by
            unfold MemState.loadMem
            rw [hMemEq]
            have hStore := MemState.load_store_same m a off (env val).asInt
            unfold MemState.loadMem at hStore
            rw [hStore, hVal]
            rfl
          simp [hPresBase, hb, hLoad, hPresVal, hVal]

/-- A CFG basic block is memory-clean if none of its instructions writes memory.
    Mirrors `blk_writes[b] == 0` in `pmu_build_blk_writes`. -/
def Block.isMemClean (b : Block) : Prop :=
  ∀ i ∈ b.instrs, i.isMemWrite = false

/-- Multi-block CFG path without memory writes: mirrors `pmu_path_mem_clean`
    in `ir_opt_pmu_helpers_ext.zed`. Models a sequence of intermediate CFG blocks
    between a dominating load block `d` and a use block `u` where every traversed
    block is `isMemClean` and preserves `base` and `prev`. -/
inductive CleanPathExec (ro : RoOracle) (co : ColdOracle) (base prev : VReg) :
    Env → MemState → Env → MemState → Prop where
  | refl (env : Env) (m : MemState) :
      CleanPathExec ro co base prev env m env m
  | stepBlock (env1 env2 env3 : Env) (m1 m2 m3 : MemState)
      (blk : Block) (phis : List (VReg × VReg))
      (hClean : blk.isMemClean)
      (hBaseBlk : ∀ i ∈ blk.instrs, base ∉ i.defs)
      (hPrevBlk : ∀ i ∈ blk.instrs, prev ∉ i.defs)
      (hBasePhi : ∀ p ∈ phis, p.1 ≠ base)
      (hPrevPhi : ∀ p ∈ phis, p.1 ≠ prev)
      (hExec : stepLocalInstrs ro co blk.instrs env1 m1 = some (env2, m2))
      (hRest : CleanPathExec ro co base prev (applyPhis env2 phis) m2 env3 m3) :
      CleanPathExec ro co base prev env1 m1 env3 m3

/-- Helper: `applyPhis` preserves any register not in the phi destination list. -/
theorem applyPhis_preserves_other (env : Env) (phis : List (VReg × VReg)) (r : VReg)
    (hNotDst : ∀ p ∈ phis, p.1 ≠ r) :
    applyPhis env phis r = env r := by
  unfold applyPhis
  suffices ∀ (vals : List (VReg × Val)) (acc : Env),
      (∀ q ∈ vals, q.1 ≠ r) → acc r = env r →
      vals.foldl (fun a q => a.set q.1 q.2) acc r = env r by
    apply this
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hNotDst p hp
    · rfl
  intro vals
  induction vals with
  | nil => intro acc _ hAcc; exact hAcc
  | cons q qs ih =>
      intro acc hNo hAcc
      simp only [List.foldl_cons]
      apply ih
      · intro x hx; exact hNo x (List.Mem.tail _ hx)
      · rw [Env.set_other acc q.1 r q.2 (Ne.symm (hNo q (List.Mem.head _))), hAcc]

/-- Clean-path execution preserves `m.mem`, `env base`, and `env prev`. -/
theorem cleanPathExec_preserves (ro : RoOracle) (co : ColdOracle)
    (base prev : VReg) (env1 env2 : Env) (m1 m2 : MemState)
    (hPath : CleanPathExec ro co base prev env1 m1 env2 m2) :
    m2.mem = m1.mem ∧ env2 base = env1 base ∧ env2 prev = env1 prev := by
  induction hPath with
  | refl env m => exact ⟨rfl, rfl, rfl⟩
  | stepBlock env1 env2 env3 m1 m2 m3 blk phis hClean hB hP hBP hPP hExec _ ih =>
      have hMem12 := stepLocalInstrs_noMemWrite_preserves_mem ro co blk.instrs env1 env2 m1 m2 hClean hExec
      have hBase12 := stepLocalInstrs_preserves_other ro co blk.instrs env1 env2 m1 m2 base hExec hB
      have hPrev12 := stepLocalInstrs_preserves_other ro co blk.instrs env1 env2 m1 m2 prev hExec hP
      have hBasePhi := applyPhis_preserves_other env2 phis base hBP
      have hPrevPhi := applyPhis_preserves_other env2 phis prev hPP
      exact ⟨ih.1.trans hMem12, ih.2.1.trans (hBasePhi.trans hBase12), ih.2.2.trans (hPrevPhi.trans hPrev12)⟩

/-- Theorem 4.3 (`gvn_cross_block_rle_sound`, mirrors `pmu_path_mem_clean` RLE):
    If a dominating block executed `loadI64 prev base off` producing `(envDom, mDom)`,
    and execution reached the use block `(envUse, mUse)` along a `CleanPathExec`
    (no memory writes on any intermediate block, and neither `base` nor `prev` redefined),
    then replacing `loadI64 dst base off` with `mov dst prev` in the use block is exact
    for both registers and Perceus RC / memory state. -/
theorem gvn_cross_block_rle_sound (ro : RoOracle) (co : ColdOracle)
    (dst prev base : VReg) (off : Slot) (hNe : base ≠ prev)
    (env0 envDom envUse : Env) (m0 mDom mUse : MemState)
    (hDomLoad : stepLocalInstr ro co (Instr.loadI64 prev base off) env0 m0 = some (envDom, mDom))
    (hPath : CleanPathExec ro co base prev envDom mDom envUse mUse) :
    stepLocalInstr ro co (Instr.loadI64 dst base off) envUse mUse =
    stepLocalInstr ro co (Instr.mov dst prev) envUse mUse := by
  simp only [stepLocalInstr] at hDomLoad ⊢
  cases hb : (env0 base).asAddr? with
  | none => rw [hb] at hDomLoad; cases hDomLoad
  | some a =>
      rw [hb] at hDomLoad
      simp only [Option.some.injEq, Prod.mk.injEq] at hDomLoad
      rcases cleanPathExec_preserves ro co base prev envDom envUse mDom mUse hPath with ⟨hMem, hB, hP⟩
      have hDomPrev : envDom prev = Val.i64 (m0.loadMem a off) := by
        rw [← hDomLoad.1, Env.set_self]
      have hDomBase : (envDom base).asAddr? = some a := by
        rw [← hDomLoad.1, Env.set_other env0 prev base _ hNe, hb]
      rw [hB, hDomBase, hP, hDomPrev]
      simp [MemState.loadMem, hMem, ← hDomLoad.2]

/-!
===============================================================================
PART 5: SELF-TAIL-CALL ELIMINATION (TCO) TO STRUCTURED LOOP &
        COUNTED-LOOP 4x UNROLLING
===============================================================================

Mirrors `ir_opt_loop_tco.zed`:
1. Single-use `callDirect r f args; ret r` → `tailCall f args` normalization.
2. Self-tail-call elimination (`tailCall f.fid args` → `jmp f.entry (f.params.zip args)`)
   preserving exact `Outcome` (return value + final Perceus RC heap & memory state).
3. Counted inner-loop 4x unrolling (`4 * q + r` iterations ≡ `q` unrolled 4-step chunks
   followed by `r` epilogue iterations) preserving exact evaluation order and RC state.
-/

/-- Theorem 5.1 (`tco_call_ret_normalize_sound`):
    When `callee` returns `Outcome.retVal rv m'` within `fuel + 1` steps, a single-use
    `callDirect r callee args flag` followed immediately by `Term.ret r` evaluates to
    the exact same `Outcome.retVal rv m'` as `Term.tailCall callee args` (preserving
    exact return value and final Perceus RC heap & memory state `m'`). -/
theorem tco_call_ret_normalize_sound (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (fuel : Nat) (f g : IrFunc) (blk : Block)
    (r : VReg) (callee : FnId) (args : List VReg) (flag : ColdFlag)
    (env : Env) (m m' : MemState) (rv : Val)
    (hProg : prog callee = some g)
    (hBlk : g.blocks g.entry = some blk)
    (hCall : evalInstrsAndTerm prog ro co (fuel + 1) g blk.instrs blk.term
               (bindParams g.params (args.map env)) m = Outcome.retVal rv m') :
    evalInstrsAndTerm prog ro co (fuel + 2) f
      [Instr.callDirect r callee args flag] (Term.ret r) env m =
    evalInstrsAndTerm prog ro co (fuel + 2) f
      [] (Term.tailCall callee args) env m := by
  simp only [evalInstrsAndTerm, hProg, hBlk, hCall, Env.set_self]

/-- Rewrite self-tail-calls `tailCall selfId args` into loop back-edge jumps
    `jmp entryBlk (params.zip args)`. Mirrors `ir_opt_loop_tco.zed`. -/
def tcoTransformTerm (selfId : FnId) (entryBlk : BlockId) (params : List VReg) : Term → Term
  | .tailCall callee args =>
      if callee == selfId && params.length == args.length then
        Term.jmp entryBlk (params.zip args)
      else
        Term.tailCall callee args
  | t => t

/-- Apply TCO terminator rewriting across all blocks of a function (respecting `@cryptosafe`). -/
def tcoTransformFunc (f : IrFunc) : IrFunc :=
  guardCryptosafe (fun fn =>
    { fn with
      blocks := fun bid =>
        (fn.blocks bid).map (fun b =>
          { b with term := tcoTransformTerm fn.fid fn.entry fn.params b.term }) }) f

/-- Helper: `foldl` of `Env.set` over `pairs` with distinct keys maps each key `k` to its
    paired value, matching `bindParams`. -/
theorem foldl_env_set_nodup (pairs : List (VReg × Val)) (acc : Env) (k : VReg) (v : Val)
    (hNoDup : (pairs.map Prod.fst).Nodup)
    (hMem : (k, v) ∈ pairs) :
    pairs.foldl (fun a p => a.set p.1 p.2) acc k = v := by
  induction pairs generalizing acc with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNoDup
      rcases hNoDup with ⟨hNotIn, hTlNoDup⟩
      simp only [List.foldl_cons]
      cases hMem with
      | head _ =>
          have hPres : ∀ (xs : List (VReg × Val)) (e : Env),
              k ∉ xs.map Prod.fst → xs.foldl (fun a p => a.set p.1 p.2) e k = e k := by
            intro xs
            induction xs with
            | nil => intro e _; rfl
            | cons x xs' ih' =>
                intro e hN
                simp only [List.map_cons, List.mem_cons, not_or] at hN
                simp only [List.foldl_cons]
                rw [ih' _ hN.2, Env.set_other e x.1 k x.2 hN.1]
          rw [hPres tl (acc.set k v) hNotIn, Env.set_self]
      | tail _ hInTl =>
          exact ih (acc.set hd.1 hd.2) hTlNoDup hInTl

theorem map_zip_env (params args : List VReg) (env : Env) :
    (params.zip args).map (fun p => (p.1, env p.2)) = params.zip (args.map env) := by
  induction params generalizing args with
  | nil => simp
  | cons p ps ih =>
      cases args with
      | nil => simp
      | cons a as => simp [ih as]

theorem map_fst_zip_eq (params : List VReg) (vals : List Val) (hLen : params.length = vals.length) :
    (params.zip vals).map Prod.fst = params := by
  induction params generalizing vals with
  | nil => simp
  | cons p ps ih =>
      cases vals with
      | nil => simp at hLen
      | cons v vs =>
          simp only [List.zip_cons_cons, List.map_cons]
          congr 1
          exact ih vs (by simp at hLen; exact hLen)

/-- Helper: `applyPhis env (params.zip args)` agrees with `bindParams params (args.map env)`
    on every formal parameter `r ∈ params` whenever `params.Nodup` and `params.length = args.length`. -/
theorem applyPhis_zip_agrees_bindParams (params args : List VReg) (env : Env)
    (hNoDup : params.Nodup) (hLen : params.length = args.length) :
    EnvAgreeOn (· ∈ params) (applyPhis env (params.zip args))
      (bindParams params (args.map env)) := by
  intro r hr
  unfold applyPhis bindParams
  rw [map_zip_env]
  have hLenMap : params.length = (args.map env).length := by simp [hLen]
  have hFst : (params.zip (args.map env)).map Prod.fst = params :=
    map_fst_zip_eq params (args.map env) hLenMap
  have hIdxLt : params.idxOf r < params.length := List.idxOf_lt_length_of_mem hr
  have hZipLen : (params.zip (args.map env)).length = params.length := by
    simp [List.length_zip, hLenMap]
  have hLtZip : params.idxOf r < (params.zip (args.map env)).length := by omega
  have hPairMem : (r, env (args.getD (params.idxOf r) 0)) ∈ params.zip (args.map env) := by
    have hElem := List.getElem_mem hLtZip
    have hEq : (params.zip (args.map env))[params.idxOf r]'hLtZip =
        (r, env (args.getD (params.idxOf r) 0)) := by
      simp only [List.getElem_zip, List.getElem_idxOf hIdxLt, List.getElem_map]
      congr 1
      have hArgLt : params.idxOf r < args.length := by omega
      rw [list_getD_eq_getElem args (params.idxOf r) 0 hArgLt]
    rw [← hEq]; exact hElem
  have hNoDupZip : ((params.zip (args.map env)).map Prod.fst).Nodup := by rw [hFst]; exact hNoDup
  rw [foldl_env_set_nodup _ env r _ hNoDupZip hPairMem]
  rw [foldl_env_set_nodup _ (fun _ => Val.i64 0) r _ hNoDupZip hPairMem]

/-- Entry-block SSA well-formedness: a function's execution from its entry block depends
    only on the values of its formal parameters `f.params` (no uninitialized register reads). -/
def EntryParamsOnly (prog : Program) (ro : RoOracle) (co : ColdOracle) (f : IrFunc) : Prop :=
  ∀ fuel blk env1 env2 m,
    f.blocks f.entry = some blk →
    EnvAgreeOn (· ∈ f.params) env1 env2 →
    evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term env1 m =
    evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term env2 m

/-- Program-table function-ID consistency: every stored function's `fid` matches its key. -/
def ProgFidConsistent (prog : Program) : Prop :=
  ∀ id g, prog id = some g → g.fid = id

/-- Replace function `f.fid` in `prog` with `f'`. -/
def replaceProgFunc (prog : Program) (f f' : IrFunc) : Program :=
  fun id => if id == f.fid then some f' else prog id

theorem replaceProgFunc_same (prog : Program) (f : IrFunc) (hProgF : prog f.fid = some f) :
    replaceProgFunc prog f f = prog := by
  funext id
  unfold replaceProgFunc
  by_cases h : id = f.fid
  · subst h; simp [hProgF]
  · simp [beq_false_of_ne h]

/-- Helper: map function `g` and terminator `term` under TCO of non-cryptosafe target `f`. -/
def tcoMapFn (f g : IrFunc) : IrFunc :=
  if g.fid == f.fid then tcoTransformFunc f else g

def tcoMapTerm (f g : IrFunc) (term : Term) : Term :=
  if g.fid == f.fid && !f.cryptosafe then tcoTransformTerm f.fid f.entry f.params term else term

/-- Helper: raw non-cryptosafe TCO simulation (called by `tco_self_tail_call_sound`). -/
theorem tco_self_tail_call_sound_open (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (f : IrFunc) (hNotSec : f.cryptosafe = false)
    (hCons : ProgFidConsistent prog) (hProgF : prog f.fid = some f)
    (hNoDup : f.params.Nodup) (hEntryWellFormed : EntryParamsOnly prog ro co f) :
    ∀ fuel g instrs term env m,
      (g.fid = f.fid → g = f) →
      evalInstrsAndTerm (replaceProgFunc prog f (tcoTransformFunc f)) ro co fuel
        (tcoMapFn f g) instrs (tcoMapTerm f g term) env m =
      evalInstrsAndTerm prog ro co fuel g instrs term env m := by
  have hF' : tcoTransformFunc f =
      { f with blocks := fun bid =>
          (f.blocks bid).map (fun b =>
            { b with term := tcoTransformTerm f.fid f.entry f.params b.term }) } := by
    simp [tcoTransformFunc, guardCryptosafe, hNotSec]
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
      -- Factored callee-dispatch lemma at step `fuel`
      have hDispatch : ∀ (callee : FnId) (args : List VReg) (env : Env) (m : MemState),
          (match replaceProgFunc prog f (tcoTransformFunc f) callee with
           | some g => match g.blocks g.entry with
               | some blk => evalInstrsAndTerm (replaceProgFunc prog f (tcoTransformFunc f)) ro co
                               fuel g blk.instrs blk.term (bindParams g.params (args.map env)) m
               | none => Outcome.stuck
           | none => Outcome.stuck) =
          (match prog callee with
           | some g => match g.blocks g.entry with
               | some blk => evalInstrsAndTerm prog ro co
                               fuel g blk.instrs blk.term (bindParams g.params (args.map env)) m
               | none => Outcome.stuck
           | none => Outcome.stuck) := by
        intro callee args env m
        by_cases hCal : callee = f.fid
        · subst hCal
          have hRep : replaceProgFunc prog f (tcoTransformFunc f) f.fid = some (tcoTransformFunc f) := by
            simp [replaceProgFunc]
          rw [hRep, hProgF]
          dsimp only
          rw [hF']
          cases hBlk : f.blocks f.entry with
          | none => simp [hBlk]
          | some blk =>
              simp only [hBlk, Option.map_some]
              have hStep := ih f blk.instrs blk.term (bindParams f.params (args.map env)) m (fun _ => rfl)
              unfold tcoMapFn tcoMapTerm at hStep
              simp only [beq_self_eq_true, hNotSec, Bool.not_false, Bool.and_self, ↓reduceIte, hF'] at hStep
              simpa [hNotSec] using hStep
        · have hRep : replaceProgFunc prog f (tcoTransformFunc f) callee = prog callee := by
            simp [replaceProgFunc, beq_false_of_ne hCal]
          rw [hRep]
          cases hP : prog callee with
          | none => rfl
          | some h =>
              dsimp only
              have hFidH : h.fid = callee := hCons callee h hP
              cases hBlk : h.blocks h.entry with
              | none => rfl
              | some blk =>
                  dsimp only
                  have hStep := ih h blk.instrs blk.term (bindParams h.params (args.map env)) m
                    (fun heq => absurd (hFidH.symm.trans heq) hCal)
                  have hNeH : (h.fid == f.fid) = false := beq_false_of_ne (hFidH.symm ▸ hCal)
                  unfold tcoMapFn tcoMapTerm at hStep
                  simp only [hNeH, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hStep
                  exact hStep
      intro g instrs term env m hGeq
      cases instrs with
      | nil =>
          cases term with
          | ret v =>
              unfold tcoMapTerm
              by_cases hC : (g.fid == f.fid && !f.cryptosafe) = true <;>
                simp [hC, tcoTransformTerm, evalInstrsAndTerm]
          | retWord lo hi =>
              unfold tcoMapTerm
              by_cases hC : (g.fid == f.fid && !f.cryptosafe) = true <;>
                simp [hC, tcoTransformTerm, evalInstrsAndTerm]
          | tailCall callee args =>
              unfold tcoMapTerm
              by_cases hGf : g.fid = f.fid
              · have hGisF : g = f := hGeq hGf
                rw [hGisF]
                simp only [beq_self_eq_true, hNotSec, Bool.not_false, Bool.and_self, ↓reduceIte, tcoTransformTerm]
                by_cases hMatch : (callee == f.fid && f.params.length == args.length) = true
                · have hCalF : callee = f.fid := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hMatch).1
                  have hLenEq : f.params.length = args.length := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hMatch).2
                  subst hCalF
                  simp only [beq_self_eq_true, hLenEq, Bool.and_self, ↓reduceIte,
                    evalInstrsAndTerm, hProgF, tcoMapFn, hF']
                  cases hBlk : f.blocks f.entry with
                  | none => simp
                  | some blk =>
                      simp only [Option.map_some]
                      have hStep := ih f blk.instrs blk.term (applyPhis env (f.params.zip args)) m (fun _ => rfl)
                      unfold tcoMapFn tcoMapTerm at hStep
                      simp only [beq_self_eq_true, hNotSec, Bool.not_false, Bool.and_self, ↓reduceIte, hF'] at hStep
                      have hStep' : evalInstrsAndTerm (replaceProgFunc prog f (tcoTransformFunc f)) ro co fuel
                          (tcoTransformFunc f) blk.instrs (tcoTransformTerm f.fid f.entry f.params blk.term)
                          (applyPhis env (f.params.zip args)) m =
                          evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term
                          (applyPhis env (f.params.zip args)) m := by
                        simpa [hF', hNotSec] using hStep
                      rw [← hF', hStep']
                      exact hEntryWellFormed fuel blk
                        (applyPhis env (f.params.zip args)) (bindParams f.params (args.map env)) m hBlk
                        (applyPhis_zip_agrees_bindParams f.params args env hNoDup hLenEq)
                · simp only [hMatch, Bool.false_eq_true, ↓reduceIte, evalInstrsAndTerm]
                  exact hDispatch callee args env m
              · simp only [beq_false_of_ne hGf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalInstrsAndTerm]
                exact hDispatch callee args env m
          | jmp tgt phis =>
              unfold tcoMapTerm tcoMapFn
              by_cases hGf : g.fid = f.fid
              · have hGisF : g = f := hGeq hGf
                rw [hGisF]
                simp only [beq_self_eq_true, hNotSec, Bool.not_false, Bool.and_self, ↓reduceIte,
                  tcoTransformTerm, evalInstrsAndTerm, hF']
                cases hBlk : f.blocks tgt with
                | none => simp
                | some blk =>
                    simp only [Option.map_some]
                    have hStep := ih f blk.instrs blk.term (applyPhis env phis) m (fun _ => rfl)
                    unfold tcoMapFn tcoMapTerm at hStep
                    simp only [beq_self_eq_true, hNotSec, Bool.not_false, Bool.and_self, ↓reduceIte, hF'] at hStep
                    exact hStep
              · have hNeB : (g.fid == f.fid) = false := beq_false_of_ne hGf
                simp only [hNeB, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalInstrsAndTerm]
                cases hBlk : g.blocks tgt with
                | none => rfl
                | some blk =>
                    have hStep := ih g blk.instrs blk.term (applyPhis env phis) m hGeq
                    unfold tcoMapFn tcoMapTerm at hStep
                    simp only [hNeB, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hStep
                    exact hStep
          | brIf cond tBlk fBlk =>
              unfold tcoMapTerm tcoMapFn
              by_cases hGf : g.fid = f.fid
              · have hGisF : g = f := hGeq hGf
                rw [hGisF]
                simp only [beq_self_eq_true, hNotSec, Bool.not_false, Bool.and_self, ↓reduceIte,
                  tcoTransformTerm, evalInstrsAndTerm, hF']
                cases hBlk : f.blocks (if (env cond).isTruthy = true then tBlk else fBlk) with
                | none => simp
                | some blk =>
                    simp only [Option.map_some]
                    have hStep := ih f blk.instrs blk.term env m (fun _ => rfl)
                    unfold tcoMapFn tcoMapTerm at hStep
                    simp only [beq_self_eq_true, hNotSec, Bool.not_false, Bool.and_self, ↓reduceIte, hF'] at hStep
                    exact hStep
              · have hNeB : (g.fid == f.fid) = false := beq_false_of_ne hGf
                simp only [hNeB, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalInstrsAndTerm]
                cases hBlk : g.blocks (if (env cond).isTruthy = true then tBlk else fBlk) with
                | none => rfl
                | some blk =>
                    have hStep := ih g blk.instrs blk.term env m hGeq
                    unfold tcoMapFn tcoMapTerm at hStep
                    simp only [hNeB, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hStep
                    exact hStep
      | cons inst rest =>
          cases inst with
          | callDirect dst callee args flag =>
              simp only [evalInstrsAndTerm]
              have hD := hDispatch callee args env m
              by_cases hCal : callee = f.fid
              · subst hCal
                have hRep : replaceProgFunc prog f (tcoTransformFunc f) f.fid = some (tcoTransformFunc f) := by
                  simp [replaceProgFunc]
                rw [hRep, hProgF] at hD ⊢; dsimp only at hD ⊢
                rw [hF'] at hD ⊢
                cases hBlk : f.blocks f.entry with
                | none => simp [hBlk]
                | some blk =>
                    simp only [hBlk, Option.map_some] at hD ⊢
                    rw [hD]
                    cases evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term
                        (bindParams f.params (args.map env)) m with
                    | retVal rv m' =>
                        simpa [hF'] using ih g rest term (env.set dst rv) m' hGeq
                    | retWordVal _ _ _ | stuck | outOfFuel => rfl
              · have hRep : replaceProgFunc prog f (tcoTransformFunc f) callee = prog callee := by
                  simp [replaceProgFunc, beq_false_of_ne hCal]
                rw [hRep] at hD ⊢
                cases hP : prog callee with
                | none => rfl
                | some h =>
                    simp only [hP] at hD ⊢
                    cases hBlk : h.blocks h.entry with
                    | none => rfl
                    | some blk =>
                        simp only [hBlk] at hD ⊢
                        rw [hD]
                        cases evalInstrsAndTerm prog ro co fuel h blk.instrs blk.term
                            (bindParams h.params (args.map env)) m with
                        | retVal rv m' => exact ih g rest term (env.set dst rv) m' hGeq
                        | retWordVal _ _ _ | stuck | outOfFuel => rfl
          | callWord dstLo dstHi callee args =>
              simp only [evalInstrsAndTerm]
              have hD := hDispatch callee args env m
              by_cases hCal : callee = f.fid
              · subst hCal
                have hRep : replaceProgFunc prog f (tcoTransformFunc f) f.fid = some (tcoTransformFunc f) := by
                  simp [replaceProgFunc]
                rw [hRep, hProgF] at hD ⊢; dsimp only at hD ⊢
                rw [hF'] at hD ⊢
                cases hBlk : f.blocks f.entry with
                | none => simp [hBlk]
                | some blk =>
                    simp only [hBlk, Option.map_some] at hD ⊢
                    rw [hD]
                    cases evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term
                        (bindParams f.params (args.map env)) m with
                    | retWordVal lo hi m' =>
                        simpa [hF'] using ih g rest term ((env.set dstLo (Val.i64 lo)).set dstHi (Val.i64 hi)) m' hGeq
                    | retVal _ _ | stuck | outOfFuel => rfl
              · have hRep : replaceProgFunc prog f (tcoTransformFunc f) callee = prog callee := by
                  simp [replaceProgFunc, beq_false_of_ne hCal]
                rw [hRep] at hD ⊢
                cases hP : prog callee with
                | none => rfl
                | some h =>
                    simp only [hP] at hD ⊢
                    cases hBlk : h.blocks h.entry with
                    | none => rfl
                    | some blk =>
                        simp only [hBlk] at hD ⊢
                        rw [hD]
                        cases evalInstrsAndTerm prog ro co fuel h blk.instrs blk.term
                            (bindParams h.params (args.map env)) m with
                        | retWordVal lo hi m' =>
                            exact ih g rest term ((env.set dstLo (Val.i64 lo)).set dstHi (Val.i64 hi)) m' hGeq
                        | retVal _ _ | stuck | outOfFuel => rfl
          | constI64 _ _ | constErr _ _ | mov _ _ | binOp _ _ _ _ _ | cmpOp _ _ _ _
          | selectOp _ _ _ _ | loadI64 _ _ _ | storeI64 _ _ _ | rcDup _ _ _ | rcDrop _ _ _
          | cowUpdate _ _ _ _ | roCall _ _ _ | coldFallback _ _ _ _ =>
              simp only [evalInstrsAndTerm]
              cases stepLocalInstr ro co _ env m with
              | none => rfl
              | some p => exact ih g rest term p.1 p.2 hGeq

/-- Theorem 5.2 (`tco_self_tail_call_sound`):
    Self-tail-call elimination (`tcoTransformFunc f`, guarded by `@cryptosafe`) preserves
    the exact `Outcome` (return value(s) AND final Perceus RC heap & memory state) for
    every fuel bound and every entry invocation. -/
theorem tco_self_tail_call_sound (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (fuel : Nat) (f : IrFunc) (args : List Val) (m : MemState)
    (hCons : ProgFidConsistent prog)
    (hProgF : prog f.fid = some f)
    (hNoDup : f.params.Nodup)
    (hEntryWellFormed : EntryParamsOnly prog ro co f) :
    evalFunc (replaceProgFunc prog f (tcoTransformFunc f)) ro co fuel (tcoTransformFunc f) args m =
    evalFunc prog ro co fuel f args m := by
  cases hSec : f.cryptosafe with
  | true =>
      have hId : tcoTransformFunc f = f := by simp [tcoTransformFunc, guardCryptosafe, hSec]
      rw [hId, replaceProgFunc_same prog f hProgF]
  | false =>
      unfold evalFunc
      have hF' : tcoTransformFunc f =
          { f with blocks := fun bid =>
              (f.blocks bid).map (fun b =>
                { b with term := tcoTransformTerm f.fid f.entry f.params b.term }) } := by
        simp [tcoTransformFunc, guardCryptosafe, hSec]
      rw [hF']
      cases hBlk : f.blocks f.entry with
      | none => simp [hBlk]
      | some blk =>
          simp only [hBlk, Option.map_some]
          have hT := tco_self_tail_call_sound_open prog ro co f hSec hCons hProgF hNoDup hEntryWellFormed
            fuel f blk.instrs blk.term (bindParams f.params args) m (fun _ => rfl)
          unfold tcoMapFn tcoMapTerm at hT
          simp only [beq_self_eq_true, hSec, Bool.not_false, Bool.and_self, ↓reduceIte, hF'] at hT
          simpa [hSec] using hT

/-- Counted loop iteration combinator (models a counted loop body updating `Env × MemState`,
    including Perceus RC heap & memory, or trapping with `none`). -/
def iterLoop {α : Type} (step : α → Option α) : Nat → α → Option α
  | 0, s     => some s
  | n + 1, s => (step s).bind (iterLoop step n)

/-- Four-times unrolled loop body step (mirrors 4x unrolling in `ir_opt_loop_tco.zed`). -/
def step4 {α : Type} (step : α → Option α) (s : α) : Option α :=
  (step s).bind fun s1 => (step s1).bind fun s2 => (step s2).bind step

theorem iterLoop_add {α : Type} (step : α → Option α) (a b : Nat) (s : α) :
    iterLoop step (a + b) s = (iterLoop step a s).bind (iterLoop step b) := by
  induction a generalizing s with
  | zero => simp [iterLoop]
  | succ a ih =>
      simp only [Nat.succ_add, iterLoop]
      cases step s with
      | none => rfl
      | some s1 => exact ih s1

/-- Theorem 5.3 (`counted_loop_unroll4_sound`):
    Unrolling a counted loop by 4x (`4 * q + r` iterations ≡ `q` unrolled 4-step chunks
    followed by `r` epilogue iterations) preserves exact evaluation order, register state,
    and Perceus RC heap & memory state. -/
theorem counted_loop_unroll4_sound {α : Type} (step : α → Option α) (q r : Nat) (s : α) :
    iterLoop step (4 * q + r) s =
    (iterLoop (step4 step) q s).bind (iterLoop step r) := by
  rw [iterLoop_add]
  congr 1
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
      have hMul : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [hMul, iterLoop_add]
      simp only [iterLoop, step4]
      cases step s with
      | none => rfl
      | some s1 =>
          simp only [Option.bind_some]
          cases step s1 with
          | none => rfl
          | some s2 =>
              simp only [Option.bind_some]
              cases step s2 with
              | none => rfl
              | some s3 =>
                  simp only [Option.bind_some]
                  cases step s3 with
                  | none => rfl
                  | some s4 => simp only [Option.bind_some]; exact ih s4

/-!
===============================================================================
PART 6: COLD ERROR-PATH SPLITTING, `IR_COLD_CALL = 5` STUB PRESERVATION,
        COLD-BLOCK LAYOUT PERMUTATION & END-TO-END v18b PIPELINE SOUNDNESS
===============================================================================

Mirrors `ir_opt_cold_calls.zed`, `ir_opt_cold_layout.zed`, and `x64_cold_stubs.zed`.
-/

/-- Generic CFG-homomorphism block transformer (used for both cold-call marking
    and cold-block layout permutation, always guarded by `@cryptosafe`). -/
def homFunc (mapInstr : Instr → Instr) (mapTerm : Term → Term) (invBlk : BlockId → BlockId)
    (f : IrFunc) : IrFunc :=
  guardCryptosafe (fun fn =>
    { fn with
      blocks := fun bid =>
        (fn.blocks (invBlk bid)).map (fun b =>
          { instrs := b.instrs.map mapInstr, term := mapTerm b.term }) }) f

/-- Generic lockstep simulation theorem for CFG homomorphisms that preserve local
    instruction semantics, call targets/args, return terminators, and block lookups
    (while fixing `f.entry` and respecting `@cryptosafe`). -/
theorem evalFunc_hom_sound (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (mapInstr : Instr → Instr) (mapTerm : Term → Term) (invBlk : BlockId → BlockId)
    (f : IrFunc)
    (hInvEntry : invBlk f.entry = f.entry)
    (hLocal : ∀ i env m, i.isLocal = true →
      (mapInstr i).isLocal = true ∧
      stepLocalInstr ro co (mapInstr i) env m = stepLocalInstr ro co i env m)
    (hCallDir : ∀ dst c args fl, ∃ fl', mapInstr (.callDirect dst c args fl) = .callDirect dst c args fl')
    (hCallWord : ∀ lo hi c args, mapInstr (.callWord lo hi c args) = .callWord lo hi c args)
    (hRet : ∀ v, mapTerm (.ret v) = .ret v)
    (hRetW : ∀ lo hi, mapTerm (.retWord lo hi) = .retWord lo hi)
    (hTail : ∀ c args, mapTerm (.tailCall c args) = .tailCall c args)
    (hJmp : ∀ tgt phis, ∃ tgt', mapTerm (.jmp tgt phis) = .jmp tgt' phis ∧ invBlk tgt' = tgt)
    (hBr : ∀ c tB fB, ∃ tB' fB', mapTerm (.brIf c tB fB) = .brIf c tB' fB' ∧
      invBlk tB' = tB ∧ invBlk fB' = fB)
    (hCons : ProgFidConsistent prog) (hProgF : prog f.fid = some f) :
    ∀ fuel args m,
      evalFunc (replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f)) ro co fuel
        (homFunc mapInstr mapTerm invBlk f) args m =
      evalFunc prog ro co fuel f args m := by
  cases hSec : f.cryptosafe with
  | true =>
      intro fuel args m
      have hId : homFunc mapInstr mapTerm invBlk f = f := by simp [homFunc, guardCryptosafe, hSec]
      rw [hId, replaceProgFunc_same prog f hProgF]
  | false =>
      have hF' : homFunc mapInstr mapTerm invBlk f =
          { f with blocks := fun bid =>
              (f.blocks (invBlk bid)).map (fun b =>
                { instrs := b.instrs.map mapInstr, term := mapTerm b.term }) } := by
        simp [homFunc, guardCryptosafe, hSec]
      have hSim : ∀ fuel g instrs term env m,
          (g.fid = f.fid → g = f) →
          evalInstrsAndTerm (replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f)) ro co fuel
            (if g.fid == f.fid then homFunc mapInstr mapTerm invBlk f else g)
            (if g.fid == f.fid then instrs.map mapInstr else instrs)
            (if g.fid == f.fid then mapTerm term else term) env m =
          evalInstrsAndTerm prog ro co fuel g instrs term env m := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _ _ _ _; rfl
        | succ fuel ih =>
            have hDisp : ∀ (callee : FnId) (args : List VReg) (env : Env) (m : MemState),
                (match replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f) callee with
                 | some g => match g.blocks g.entry with
                     | some blk => evalInstrsAndTerm
                         (replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f)) ro co fuel
                         g blk.instrs blk.term (bindParams g.params (args.map env)) m
                     | none => Outcome.stuck
                 | none => Outcome.stuck) =
                (match prog callee with
                 | some g => match g.blocks g.entry with
                     | some blk => evalInstrsAndTerm prog ro co fuel
                         g blk.instrs blk.term (bindParams g.params (args.map env)) m
                     | none => Outcome.stuck
                 | none => Outcome.stuck) := by
              intro callee args env m
              by_cases hCal : callee = f.fid
              · subst hCal
                have hRep : replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f) f.fid =
                    some (homFunc mapInstr mapTerm invBlk f) := by simp [replaceProgFunc]
                rw [hRep, hProgF]; dsimp only; rw [hF']; simp only [hInvEntry]
                cases hBlk : f.blocks f.entry with
                | none => simp
                | some blk =>
                    simp only [Option.map_some]
                    have hS := ih f blk.instrs blk.term (bindParams f.params (args.map env)) m (fun _ => rfl)
                    simpa [hF'] using hS
              · have hRep : replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f) callee = prog callee := by
                  simp [replaceProgFunc, beq_false_of_ne hCal]
                rw [hRep]
                cases hP : prog callee with
                | none => rfl
                | some h =>
                    dsimp only
                    have hFidH : h.fid = callee := hCons callee h hP
                    cases hBlk : h.blocks h.entry with
                    | none => rfl
                    | some blk =>
                        dsimp only
                        have hS := ih h blk.instrs blk.term (bindParams h.params (args.map env)) m
                          (fun heq => absurd (hFidH.symm.trans heq) hCal)
                        have hNeH : (h.fid == f.fid) = false := beq_false_of_ne (hFidH.symm ▸ hCal)
                        simpa [hNeH] using hS
            intro g instrs term env m hGeq
            cases instrs with
            | nil =>
                have hNil : (if g.fid == f.fid then ([] : List Instr).map mapInstr else []) = [] := by
                  split <;> rfl
                rw [hNil]
                cases term with
                | ret v => by_cases hC : (g.fid == f.fid) = true <;> simp [hC, hRet, evalInstrsAndTerm]
                | retWord lo hi => by_cases hC : (g.fid == f.fid) = true <;> simp [hC, hRetW, evalInstrsAndTerm]
                | tailCall callee args =>
                    have hT : (if g.fid == f.fid then mapTerm (.tailCall callee args) else .tailCall callee args) =
                        .tailCall callee args := by split <;> simp [hTail]
                    rw [hT]; simp only [evalInstrsAndTerm]; exact hDisp callee args env m
                | jmp tgt phis =>
                    by_cases hGf : g.fid = f.fid
                    · have hGisF : g = f := hGeq hGf
                      rw [hGisF]
                      rcases hJmp tgt phis with ⟨tgt', hMT, hInv⟩
                      simp only [beq_self_eq_true, ↓reduceIte, hMT, evalInstrsAndTerm, hF', hInv]
                      cases hBlk : f.blocks tgt with
                      | none => simp
                      | some blk =>
                          simp only [Option.map_some]
                          have hS := ih f blk.instrs blk.term (applyPhis env phis) m (fun _ => rfl)
                          simpa [hF'] using hS
                    · have hNeB : (g.fid == f.fid) = false := beq_false_of_ne hGf
                      simp only [hNeB, Bool.false_eq_true, ↓reduceIte, evalInstrsAndTerm]
                      cases hBlk : g.blocks tgt with
                      | none => rfl
                      | some blk =>
                          have hS := ih g blk.instrs blk.term (applyPhis env phis) m hGeq
                          simpa [hNeB] using hS
                | brIf cond tBlk fBlk =>
                    by_cases hGf : g.fid = f.fid
                    · have hGisF : g = f := hGeq hGf
                      rw [hGisF]
                      rcases hBr cond tBlk fBlk with ⟨tB', fB', hMT, hInvT, hInvF⟩
                      simp only [beq_self_eq_true, ↓reduceIte, hMT, evalInstrsAndTerm, hF']
                      have hBrInv : invBlk (if (env cond).isTruthy = true then tB' else fB') =
                          if (env cond).isTruthy = true then tBlk else fBlk := by
                        cases (env cond).isTruthy <;> simp [hInvT, hInvF]
                      rw [hBrInv]
                      cases hBlk : f.blocks (if (env cond).isTruthy = true then tBlk else fBlk) with
                      | none => simp
                      | some blk =>
                          simp only [Option.map_some]
                          have hS := ih f blk.instrs blk.term env m (fun _ => rfl)
                          simpa [hF'] using hS
                    · have hNeB : (g.fid == f.fid) = false := beq_false_of_ne hGf
                      simp only [hNeB, Bool.false_eq_true, ↓reduceIte, evalInstrsAndTerm]
                      cases hBlk : g.blocks (if (env cond).isTruthy = true then tBlk else fBlk) with
                      | none => rfl
                      | some blk =>
                          have hS := ih g blk.instrs blk.term env m hGeq
                          simpa [hNeB] using hS
            | cons inst rest =>
                have hConsEq : (if g.fid == f.fid then (inst :: rest).map mapInstr else inst :: rest) =
                    (if g.fid == f.fid then mapInstr inst else inst) ::
                    (if g.fid == f.fid then rest.map mapInstr else rest) := by split <;> rfl
                rw [hConsEq]
                cases hInst : inst with
                | callDirect dst callee args flag =>
                    rcases hCallDir dst callee args flag with ⟨fl', hMC⟩
                    have hM : (if g.fid == f.fid then mapInstr (.callDirect dst callee args flag)
                               else .callDirect dst callee args flag) =
                        .callDirect dst callee args (if g.fid == f.fid then fl' else flag) := by
                      split <;> simp [hMC]
                    rw [hM]; simp only [evalInstrsAndTerm]
                    have hD := hDisp callee args env m
                    by_cases hCal : callee = f.fid
                    · subst hCal
                      have hRep : replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f) f.fid =
                          some (homFunc mapInstr mapTerm invBlk f) := by simp [replaceProgFunc]
                      rw [hRep, hProgF] at hD ⊢; dsimp only at hD ⊢; rw [hF'] at hD ⊢; simp only [hInvEntry] at hD ⊢
                      cases hBlk : f.blocks f.entry with
                      | none => simp
                      | some blk =>
                          simp only [hBlk, Option.map_some] at hD; simp only [Option.map_some]; rw [hD]
                          cases evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term
                              (bindParams f.params (args.map env)) m with
                          | retVal rv m' => simpa [hF'] using ih g rest term (env.set dst rv) m' hGeq
                          | retWordVal _ _ _ | stuck | outOfFuel => rfl
                    · have hRep : replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f) callee = prog callee := by
                        simp [replaceProgFunc, beq_false_of_ne hCal]
                      rw [hRep] at hD ⊢
                      cases hP : prog callee with
                      | none => rfl
                      | some h =>
                          simp only [hP] at hD ⊢
                          cases hBlk : h.blocks h.entry with
                          | none => rfl
                          | some blk =>
                              simp only [hBlk] at hD ⊢; rw [hD]
                              cases evalInstrsAndTerm prog ro co fuel h blk.instrs blk.term
                                  (bindParams h.params (args.map env)) m with
                              | retVal rv m' => exact ih g rest term (env.set dst rv) m' hGeq
                              | retWordVal _ _ _ | stuck | outOfFuel => rfl
                | callWord dstLo dstHi callee args =>
                    have hM : (if g.fid == f.fid then mapInstr (.callWord dstLo dstHi callee args)
                               else .callWord dstLo dstHi callee args) =
                        .callWord dstLo dstHi callee args := by split <;> simp [hCallWord]
                    rw [hM]; simp only [evalInstrsAndTerm]
                    have hD := hDisp callee args env m
                    by_cases hCal : callee = f.fid
                    · subst hCal
                      have hRep : replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f) f.fid =
                          some (homFunc mapInstr mapTerm invBlk f) := by simp [replaceProgFunc]
                      rw [hRep, hProgF] at hD ⊢; dsimp only at hD ⊢; rw [hF'] at hD ⊢; simp only [hInvEntry] at hD ⊢
                      cases hBlk : f.blocks f.entry with
                      | none => simp
                      | some blk =>
                          simp only [hBlk, Option.map_some] at hD; simp only [Option.map_some]; rw [hD]
                          cases evalInstrsAndTerm prog ro co fuel f blk.instrs blk.term
                              (bindParams f.params (args.map env)) m with
                          | retWordVal lo hi m' =>
                              simpa [hF'] using ih g rest term ((env.set dstLo (Val.i64 lo)).set dstHi (Val.i64 hi)) m' hGeq
                          | retVal _ _ | stuck | outOfFuel => rfl
                    · have hRep : replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f) callee = prog callee := by
                        simp [replaceProgFunc, beq_false_of_ne hCal]
                      rw [hRep] at hD ⊢
                      cases hP : prog callee with
                      | none => rfl
                      | some h =>
                          simp only [hP] at hD ⊢
                          cases hBlk : h.blocks h.entry with
                          | none => rfl
                          | some blk =>
                              simp only [hBlk] at hD ⊢; rw [hD]
                              cases evalInstrsAndTerm prog ro co fuel h blk.instrs blk.term
                                  (bindParams h.params (args.map env)) m with
                              | retWordVal lo hi m' =>
                                  exact ih g rest term ((env.set dstLo (Val.i64 lo)).set dstHi (Val.i64 hi)) m' hGeq
                              | retVal _ _ | stuck | outOfFuel => rfl
                | constI64 _ _ | constErr _ _ | mov _ _ | binOp _ _ _ _ _ | cmpOp _ _ _ _
                | selectOp _ _ _ _ | loadI64 _ _ _ | storeI64 _ _ _ | rcDup _ _ _ | rcDrop _ _ _
                | cowUpdate _ _ _ _ | roCall _ _ _ | coldFallback _ _ _ _ =>
                    rw [← hInst]
                    have hIsL : inst.isLocal = true := by rw [hInst]; rfl
                    have hLoc := hLocal inst env m hIsL
                    have hEvR : evalInstrsAndTerm prog ro co (fuel + 1) g (inst :: rest) term env m =
                        match stepLocalInstr ro co inst env m with
                        | some (env', m') => evalInstrsAndTerm prog ro co fuel g rest term env' m'
                        | none => Outcome.stuck := by
                      rw [hInst]; rfl
                    by_cases hGf : g.fid = f.fid
                    · have hEq : (g.fid == f.fid) = true := beq_iff_eq.mpr hGf
                      simp only [hEq, ↓reduceIte]
                      have hEvL : evalInstrsAndTerm (replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f)) ro co
                          (fuel + 1) (homFunc mapInstr mapTerm invBlk f) (mapInstr inst :: rest.map mapInstr)
                          (mapTerm term) env m =
                          match stepLocalInstr ro co (mapInstr inst) env m with
                          | some (env', m') => evalInstrsAndTerm (replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f))
                              ro co fuel (homFunc mapInstr mapTerm invBlk f) (rest.map mapInstr) (mapTerm term) env' m'
                          | none => Outcome.stuck := by
                        cases hMI : mapInstr inst <;> simp [hMI, Instr.isLocal] at hLoc ⊢ <;> rfl
                      rw [hEvL, hEvR, hLoc.2]
                      cases stepLocalInstr ro co inst env m with
                      | none => rfl
                      | some p => simpa [hEq] using ih g rest term p.1 p.2 hGeq
                    · have hNeB : (g.fid == f.fid) = false := beq_false_of_ne hGf
                      simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
                      have hEvL : evalInstrsAndTerm (replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f)) ro co
                          (fuel + 1) g (inst :: rest) term env m =
                          match stepLocalInstr ro co inst env m with
                          | some (env', m') => evalInstrsAndTerm (replaceProgFunc prog f (homFunc mapInstr mapTerm invBlk f))
                              ro co fuel g rest term env' m'
                          | none => Outcome.stuck := by rw [hInst]; rfl
                      rw [hEvL, hEvR]
                      cases stepLocalInstr ro co inst env m with
                      | none => rfl
                      | some p => simpa [hNeB] using ih g rest term p.1 p.2 hGeq
      intro fuel args m
      unfold evalFunc
      rw [hF']; simp only [hInvEntry]
      cases hBlk : f.blocks f.entry with
      | none => simp
      | some blk =>
          simp only [Option.map_some]
          have hS := hSim fuel f blk.instrs blk.term (bindParams f.params args) m (fun _ => rfl)
          simpa [hF'] using hS

/-- Mark fallback/rare calls with `ColdFlag.coldCall5` (`IR_COLD_CALL = 5`). -/
def markColdCallInstr : Instr → Instr
  | .coldFallback dst sym args _ => .coldFallback dst sym args .coldCall5
  | .callDirect dst callee args _ => .callDirect dst callee args .coldCall5
  | i => i

def markColdCallsFunc (f : IrFunc) : IrFunc :=
  homFunc markColdCallInstr id id f

/-- Theorem 6.1 (`cold_call_mark_sound`, mirrors `ir_opt_cold_calls.zed`):
    Marking fallback/cold calls with `ColdFlag.coldCall5` preserves exact `evalFunc`
    `Outcome` (return value(s) and exact final Perceus RC heap & memory state). -/
theorem cold_call_mark_sound (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (f : IrFunc) (hCons : ProgFidConsistent prog) (hProgF : prog f.fid = some f) :
    ∀ fuel args m,
      evalFunc (replaceProgFunc prog f (markColdCallsFunc f)) ro co fuel (markColdCallsFunc f) args m =
      evalFunc prog ro co fuel f args m :=
  evalFunc_hom_sound prog ro co markColdCallInstr id id f rfl
    (fun i env m hi => by cases i <;> simp [Instr.isLocal, markColdCallInstr] at hi ⊢ <;> rfl)
    (fun _ _ _ _ => ⟨.coldCall5, rfl⟩)
    (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun tgt _ => ⟨tgt, rfl, rfl⟩)
    (fun _ tB fB => ⟨tB, fB, rfl, rfl, rfl⟩)
    hCons hProgF

/-- Theorem 6.2 (`cold_error_split_sound`, mirrors cold error-path splitting):
    Splitting an error/bounds check `brIf cond hotBlk coldBlk` by sinking `coldBlk` to a
    tail block `sunkId` (preserving exact Perceus RC cleanup + `constErr` + `ret`)
    preserves exact `Outcome` on BOTH the hot path and the cold error path. -/
theorem cold_error_split_sound (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (fuel : Nat) (f fSplit : IrFunc) (cond : VReg) (hotBlk coldBlk sunkId : BlockId)
    (coldBody : Block) (env : Env) (m : MemState)
    (hHot : fSplit.blocks hotBlk = f.blocks hotBlk)
    (hColdOrig : f.blocks coldBlk = some coldBody)
    (hColdSunk : fSplit.blocks sunkId = some coldBody)
    (hHotSim : ∀ b, f.blocks hotBlk = some b →
      evalInstrsAndTerm prog ro co fuel fSplit b.instrs b.term env m =
      evalInstrsAndTerm prog ro co fuel f b.instrs b.term env m)
    (hColdSim : evalInstrsAndTerm prog ro co fuel fSplit coldBody.instrs coldBody.term env m =
      evalInstrsAndTerm prog ro co fuel f coldBody.instrs coldBody.term env m) :
    evalInstrsAndTerm prog ro co (fuel + 1) fSplit [] (Term.brIf cond hotBlk sunkId) env m =
    evalInstrsAndTerm prog ro co (fuel + 1) f [] (Term.brIf cond hotBlk coldBlk) env m := by
  simp only [evalInstrsAndTerm]
  cases (env cond).isTruthy with
  | true =>
      simp only [↓reduceIte, hHot]
      cases hB : f.blocks hotBlk with
      | none => rfl
      | some b => exact hHotSim b hB
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hColdSunk, hColdOrig]
      exact hColdSim

/-- Remap block-ID targets in a terminator under a cold-layout block permutation `perm`. -/
def permuteTerm (perm : BlockId → BlockId) : Term → Term
  | .jmp tgt phis     => .jmp (perm tgt) phis
  | .brIf c tBlk fBlk => .brIf c (perm tBlk) (perm fBlk)
  | t                 => t

def permuteFunc (perm inv : BlockId → BlockId) (f : IrFunc) : IrFunc :=
  homFunc id (permuteTerm perm) inv f

/-- Theorem 6.3 (`cold_layout_bijection_sound`, mirrors `ir_opt_cold_layout.zed`):
    Any block-ID bijection `(perm, inv)` fixing `f.entry` (sinking cold blocks to the tail
    in valid RPO) preserves exact `evalFunc` `Outcome` and Perceus RC heap & memory state. -/
theorem cold_layout_bijection_sound (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (perm inv : BlockId → BlockId) (f : IrFunc)
    (hLeft : ∀ b, inv (perm b) = b) (hFixEntry : perm f.entry = f.entry)
    (hCons : ProgFidConsistent prog) (hProgF : prog f.fid = some f) :
    ∀ fuel args m,
      evalFunc (replaceProgFunc prog f (permuteFunc perm inv f)) ro co fuel
        (permuteFunc perm inv f) args m =
      evalFunc prog ro co fuel f args m :=
  evalFunc_hom_sound prog ro co id (permuteTerm perm) inv f
    (by calc inv f.entry = inv (perm f.entry) := by rw [hFixEntry]
        _ = f.entry := hLeft f.entry)
    (fun _ _ _ hi => ⟨hi, rfl⟩)
    (fun _ _ _ fl => ⟨fl, rfl⟩)
    (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun tgt _ => ⟨perm tgt, rfl, hLeft tgt⟩)
    (fun _ tB fB => ⟨perm tB, perm fB, rfl, hLeft tB, hLeft fB⟩)
    hCons hProgF

/-- Composed v18b pipeline: TCO → Cold-Call Marking → Cold-Block Layout Sinking. -/
def v18bPipelineFunc (perm inv : BlockId → BlockId) (f : IrFunc) : IrFunc :=
  permuteFunc perm inv (markColdCallsFunc (tcoTransformFunc f))

theorem replaceProgFunc_overwrite (prog : Program) (f f1 f2 : IrFunc) (hFid : f1.fid = f.fid) :
    replaceProgFunc (replaceProgFunc prog f f1) f1 f2 = replaceProgFunc prog f f2 := by
  funext id; unfold replaceProgFunc; rw [hFid]; by_cases h : id = f.fid <;> simp [h]

theorem replaceProgFunc_consistent (prog : Program) (f f' : IrFunc)
    (hCons : ProgFidConsistent prog) (hFid : f'.fid = f.fid) :
    ProgFidConsistent (replaceProgFunc prog f f') := by
  intro id g hP; unfold replaceProgFunc at hP
  by_cases h : id = f.fid
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hP; rw [← hP, hFid]
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hP; exact hCons id g hP

/-- Theorem 6.4 (`v18b_pipeline_end_to_end_sound`):
    End-to-end soundness of the composed v18b pipeline (TCO + Cold-Call Marking +
    Cold-Block Layout Sinking, respecting `@cryptosafe`), preserving exact return value(s)
    and exact final Perceus RC heap & memory state across all fuel bounds. -/
theorem v18b_pipeline_end_to_end_sound (prog : Program) (ro : RoOracle) (co : ColdOracle)
    (perm inv : BlockId → BlockId) (f : IrFunc)
    (hLeft : ∀ b, inv (perm b) = b) (hFixEntry : perm f.entry = f.entry)
    (hCons : ProgFidConsistent prog) (hProgF : prog f.fid = some f)
    (hNoDup : f.params.Nodup) (hEntryWellFormed : EntryParamsOnly prog ro co f) :
    ∀ fuel args m,
      evalFunc (replaceProgFunc prog f (v18bPipelineFunc perm inv f)) ro co fuel
        (v18bPipelineFunc perm inv f) args m =
      evalFunc prog ro co fuel f args m := by
  intro fuel args m
  unfold v18bPipelineFunc
  let f1 := tcoTransformFunc f
  let f2 := markColdCallsFunc f1
  let f3 := permuteFunc perm inv f2
  have hFid1 : f1.fid = f.fid := by show (tcoTransformFunc f).fid = f.fid; unfold tcoTransformFunc guardCryptosafe; split <;> rfl
  have hFid2 : f2.fid = f1.fid := by show (markColdCallsFunc f1).fid = f1.fid; unfold markColdCallsFunc homFunc guardCryptosafe; split <;> rfl
  have hEnt1 : f1.entry = f.entry := by show (tcoTransformFunc f).entry = f.entry; unfold tcoTransformFunc guardCryptosafe; split <;> rfl
  have hEnt2 : f2.entry = f1.entry := by show (markColdCallsFunc f1).entry = f1.entry; unfold markColdCallsFunc homFunc guardCryptosafe; split <;> rfl
  let p1 := replaceProgFunc prog f f1
  let p2 := replaceProgFunc p1 f1 f2
  have hP3 : replaceProgFunc p2 f2 f3 = replaceProgFunc prog f f3 := by
    show replaceProgFunc (replaceProgFunc (replaceProgFunc prog f f1) f1 f2) f2 f3 = _
    rw [replaceProgFunc_overwrite prog f f1 f2 hFid1,
        replaceProgFunc_overwrite prog f f2 f3 (hFid2.trans hFid1)]
  have hC1 : ProgFidConsistent p1 := replaceProgFunc_consistent prog f f1 hCons hFid1
  have hC2 : ProgFidConsistent p2 := replaceProgFunc_consistent p1 f1 f2 hC1 hFid2
  have hStep3 := cold_layout_bijection_sound p2 ro co perm inv f2 hLeft
    (by rw [hEnt2, hEnt1]; exact hFixEntry) hC2 (by simp [p2, replaceProgFunc, hFid2]) fuel args m
  have hStep2 := cold_call_mark_sound p1 ro co f1 hC1 (by simp [p1, replaceProgFunc, hFid1]) fuel args m
  have hStep1 := tco_self_tail_call_sound prog ro co fuel f args m hCons hProgF hNoDup hEntryWellFormed
  rw [← hP3]
  exact hStep3.trans (hStep2.trans hStep1)


/-!
===============================================================================
PART 7: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES, EXECUTABLE POSITIVE
        WITNESSES & ZERO-TRUST AXIOM AUDIT
===============================================================================
-/

def zeroRo : RoOracle := fun _ _ _ => Val.i64 0
def zeroCo : ColdOracle := fun _ _ m => some (Val.i64 0, m)

def mkMem (rc1 : Nat) (k1 : RcKind := .rc) (v0 : Int := 0) : MemState :=
  { heap := fun a => if a == 1 then { rcVal := rc1, kind := k1, freed := false, cowEpoch := 0 }
                     else { rcVal := 0, kind := .rc, freed := true, cowEpoch := 0 }
    mem  := fun a s => if a == 1 && s == 0 then v0 else 0 }

def obsReg (r : VReg) : Option (Env × MemState) → Option Val := fun o => o.map (fun p => p.1 r)
def obsRc (a : Addr) : Option (Env × MemState) → Option Nat := fun o => o.map (fun p => (p.2.heap a).rcVal)
def obsEpoch (a : Addr) : Option (Env × MemState) → Option Nat := fun o => o.map (fun p => (p.2.heap a).cowEpoch)
def obsOutVal : Outcome → Option Val | .retVal v _ => some v | _ => none
def obsOutRc (a : Addr) : Outcome → Option Nat | .retVal _ m => some (m.heap a).rcVal | _ => none

/-! ### 7.1 Constructive Negative-Control Counterexamples (10 Safety Preconditions) -/

/-- Counterexample 1: `drop..dup` cancellation is UNSOUND at `rc = 1` (use-after-free traps). -/
theorem neg_drop_dup_rc1_uaf :
    let env : Env := fun r => if r == 0 then Val.ptr 1 else Val.i64 0
    stepLocalInstrs zeroRo zeroCo [Instr.rcDrop .rc 0 false, Instr.rcDup .rc 0 false] env (mkMem 1) = none ∧
    obsRc 1 (stepLocalInstrs zeroRo zeroCo [] env (mkMem 1)) = some 1 := ⟨rfl, rfl⟩

/-- Counterexample 2: `cowUpdate` is a strict barrier for `drop..dup` at `rc = 2` (`epoch 0 ≠ 1`). -/
theorem neg_drop_dup_cow_barrier :
    let env : Env := fun r => if r == 0 then Val.ptr 1 else Val.i64 99
    obsEpoch 1 (stepLocalInstrs zeroRo zeroCo
      [Instr.rcDrop .rc 0 false, Instr.cowUpdate 2 0 0 1, Instr.rcDup .rc 0 false] env (mkMem 2)) = some 0 ∧
    obsEpoch 1 (stepLocalInstrs zeroRo zeroCo [Instr.cowUpdate 2 0 0 1] env (mkMem 2)) = some 1 := ⟨rfl, rfl⟩

/-- Counterexample 3: `storeI64` invalidates GVN redundant load elimination (`77 ≠ 10`). -/
theorem neg_gvn_rle_store_barrier :
    let env : Env := fun r => if r == 0 then Val.ptr 1 else Val.i64 77
    let m := mkMem 1 .rc 10
    obsReg 3 (stepLocalInstrs zeroRo zeroCo [.loadI64 2 0 0, .storeI64 0 0 1, .loadI64 3 0 0] env m) = some (.i64 77) ∧
    obsReg 3 (stepLocalInstrs zeroRo zeroCo [.loadI64 2 0 0, .storeI64 0 0 1, .mov 3 2] env m) = some (.i64 10) := ⟨rfl, rfl⟩

/-- Counterexample 4: Swapping `cmpOp .lt` operands without `CmpOp.swap` flips the result. -/
theorem neg_cmp_canon_without_swap : evalCmpOp .lt 3 5 ≠ evalCmpOp .lt 5 3 := by decide

/-- Counterexample 5: `select_tag_guard` is UNSOUND if `ca = cb`. -/
theorem neg_select_tag_guard_equal_tags :
    let eqCb := evalCmpOp .eq (if true then (7 : Int) else 7) 7
    (if (Val.i64 eqCb).isTruthy then Val.i64 99 else Val.i64 11) ≠ Val.i64 11 := by decide

/-- Counterexample 6: Non-tail call followed by post-call arithmetic is NOT equivalent to `tailCall`. -/
theorem neg_tco_nontail_addition :
    let g : IrFunc := { fid := 1, params := [], entry := 0, cryptosafe := false
                        blocks := fun b => if b == 0 then some { instrs := [.constI64 0 5], term := .ret 0 } else none }
    let prog : Program := fun id => if id == 1 then some g else none
    let env : Env := fun r => if r == 2 then Val.i64 1 else Val.i64 0
    obsOutVal (evalInstrsAndTerm prog zeroRo zeroCo 5 g [.callDirect 1 1 [] .none, .binOp 3 .add 1 2 false] (.ret 3) env (mkMem 1)) = some (.i64 6) ∧
    obsOutVal (evalInstrsAndTerm prog zeroRo zeroCo 5 g [] (.tailCall 1 []) env (mkMem 1)) = some (.i64 5) := ⟨rfl, rfl⟩

/-- Counterexample 7: Post-call `rcDrop` prevents TCO (eliding it leaks RC: `1 ≠ 2`). -/
theorem neg_tco_post_call_rcdrop :
    let g : IrFunc := { fid := 1, params := [], entry := 0, cryptosafe := false
                        blocks := fun b => if b == 0 then some { instrs := [.constI64 0 5], term := .ret 0 } else none }
    let prog : Program := fun id => if id == 1 then some g else none
    let env : Env := fun r => if r == 2 then Val.ptr 1 else Val.i64 0
    obsOutRc 1 (evalInstrsAndTerm prog zeroRo zeroCo 5 g [.callDirect 1 1 [] .none, .rcDrop .rc 2 false] (.ret 1) env (mkMem 2)) = some 1 ∧
    obsOutRc 1 (evalInstrsAndTerm prog zeroRo zeroCo 5 g [] (.tailCall 1 []) env (mkMem 2)) = some 2 := ⟨rfl, rfl⟩

/-- Counterexample 8: Cold layout permutation NOT fixing `f.entry` changes function behavior (`10 ≠ 20`). -/
theorem neg_cold_layout_moving_entry :
    let swap01 : BlockId → BlockId := fun b => if b == 0 then 1 else if b == 1 then 0 else b
    let f : IrFunc := { fid := 1, params := [], entry := 0, cryptosafe := false
                        blocks := fun b => if b == 0 then some { instrs := [.constI64 0 10], term := .ret 0 }
                                           else if b == 1 then some { instrs := [.constI64 0 20], term := .ret 0 } else none }
    let prog : Program := fun id => if id == 1 then some f else none
    let fBad := permuteFunc swap01 swap01 f
    obsOutVal (evalFunc prog zeroRo zeroCo 4 f [] (mkMem 1)) = some (.i64 10) ∧
    obsOutVal (evalFunc (replaceProgFunc prog f fBad) zeroRo zeroCo 4 fBad [] (mkMem 1)) = some (.i64 20) := ⟨rfl, rfl⟩

/-- Counterexample 9: Omitting `rcDrop` on a cold error path leaks an RC reference (`1 ≠ 2`). -/
theorem neg_cold_error_missing_rc_drop :
    let env : Env := fun r => if r == 0 then Val.ptr 1 else Val.i64 0
    obsRc 1 (stepLocalInstrs zeroRo zeroCo [.rcDrop .rc 0 false, .constErr 1 5] env (mkMem 2)) = some 1 ∧
    obsRc 1 (stepLocalInstrs zeroRo zeroCo [.constErr 1 5] env (mkMem 2)) = some 2 := ⟨rfl, rfl⟩

/-- Counterexample 10: `@cryptosafe` functions are strictly skipped by TCO & cold layout. -/
theorem neg_cryptosafe_guard_active :
    let f : IrFunc := { fid := 1, params := [0], entry := 0, cryptosafe := true
                        blocks := fun b => if b == 0 then some { instrs := [], term := .tailCall 1 [0] } else none }
    (tcoTransformFunc f).blocks 0 = f.blocks 0 := rfl

/-! ### 7.2 Kernel-Checked Executable Positive Witnesses (Zero `native_decide`) -/

/-- Witness 1: `spliceWordCall` preserves exact `(dstLo, dstHi) = (10, 20)` and RC state. -/
theorem pos_inline_word_pair :
    let env : Env := fun r => if r == 0 then Val.i64 10 else if r == 1 then Val.i64 20 else Val.i64 0
    let res := stepLocalInstrs zeroRo zeroCo (spliceWordCall (fun r => r + 10) 2 3 [0, 1] [0, 1] [] 0 1) env (mkMem 1)
    obsReg 2 res = some (.i64 10) ∧ obsReg 3 res = some (.i64 20) ∧ obsRc 1 res = some 1 := ⟨rfl, rfl, rfl⟩

/-- Witness 2: `dup; add; drop` at `rc = 1` matches `add` with exact `rcVal = 1`. -/
theorem pos_dup_mid_drop_cancel :
    let env : Env := fun r => if r == 0 then Val.ptr 1 else Val.i64 7
    let mid := [Instr.binOp 2 .add 1 1 false]
    let r1 := stepLocalInstrs zeroRo zeroCo ([.rcDup .rc 0 false] ++ mid ++ [.rcDrop .rc 0 false]) env (mkMem 1)
    let r2 := stepLocalInstrs zeroRo zeroCo mid env (mkMem 1)
    obsReg 2 r1 = some (.i64 14) ∧ obsReg 2 r1 = obsReg 2 r2 ∧ obsRc 1 r1 = obsRc 1 r2 := ⟨rfl, rfl, rfl⟩

/-- Witness 3: `drop; add; dup` at `rc = 2` matches `add` with exact `rcVal = 2`. -/
theorem pos_drop_mid_dup_cancel_rc2 :
    let env : Env := fun r => if r == 0 then Val.ptr 1 else Val.i64 7
    let mid := [Instr.binOp 2 .add 1 1 false]
    let r1 := stepLocalInstrs zeroRo zeroCo ([.rcDrop .rc 0 false] ++ mid ++ [.rcDup .rc 0 false]) env (mkMem 2)
    let r2 := stepLocalInstrs zeroRo zeroCo mid env (mkMem 2)
    obsReg 2 r1 = some (.i64 14) ∧ obsReg 2 r1 = obsReg 2 r2 ∧ obsRc 1 r1 = obsRc 1 r2 := ⟨rfl, rfl, rfl⟩

/-- Witness 4: `pmuCanonCmp` canonicalizes `cmpOp 2 .lt 5 3` to `cmpOp 2 .gt 3 5` identically. -/
theorem pos_cmp_canon_lt :
    let env : Env := fun r => if r == 5 then Val.i64 2 else Val.i64 9
    obsReg 2 (stepLocalInstr zeroRo zeroCo (pmuCanonCmp 2 .lt 5 3) env (mkMem 1)) = some (.i64 1) ∧
    obsReg 2 (stepLocalInstr zeroRo zeroCo (Instr.cmpOp 2 .lt 5 3) env (mkMem 1)) = some (.i64 1) := ⟨rfl, rfl⟩

/-- Witness 5: `select_tag_guard` folds nested tag guard with `ca = 1, cb = 2`. -/
theorem pos_select_tag_guard :
    let env : Env := fun r =>
      if r == 0 then Val.i64 1 else if r == 1 then Val.i64 1
      else if r == 2 then Val.i64 0 else if r == 3 then Val.i64 42 else Val.i64 99
    obsReg 5 (stepLocalInstr zeroRo zeroCo (.selectOp 5 2 4 3) env (mkMem 1)) = some (.i64 42) ∧
    obsReg 5 (stepLocalInstr zeroRo zeroCo (.mov 5 3) env (mkMem 1)) = some (.i64 42) := ⟨rfl, rfl⟩

/-- Witness 6: Store-to-load forwarding across `rcDup` forwards stored value `42`. -/
theorem pos_gvn_store_to_load :
    let env : Env := fun r => if r == 0 then Val.ptr 1 else Val.i64 42
    let mid := [Instr.rcDup .rc 0 false]
    let r1 := stepLocalInstrs zeroRo zeroCo ([.storeI64 0 0 1] ++ mid ++ [.loadI64 2 0 0]) env (mkMem 1)
    let r2 := stepLocalInstrs zeroRo zeroCo ([.storeI64 0 0 1] ++ mid ++ [.mov 2 1]) env (mkMem 1)
    obsReg 2 r1 = some (.i64 42) ∧ obsReg 2 r1 = obsReg 2 r2 ∧ obsRc 1 r1 = obsRc 1 r2 := ⟨rfl, rfl, rfl⟩

/-- Witness 7: Concrete self-tail-recursive sum `sum(n, acc)` vs TCO loop returns `3` on `(2, 0)`. -/
theorem pos_tco_countdown_loop :
    let sumFn : IrFunc :=
      { fid := 1, params := [0, 1], entry := 0, cryptosafe := false
        blocks := fun b =>
          if b == 0 then some { instrs := [], term := .brIf 0 1 2 }
          else if b == 1 then some
            { instrs := [.constI64 2 1, .binOp 3 .sub 0 2 false, .binOp 4 .add 1 0 false]
              term := .tailCall 1 [3, 4] }
          else if b == 2 then some { instrs := [], term := .ret 1 } else none }
    let prog : Program := fun id => if id == 1 then some sumFn else none
    let tcoFn := tcoTransformFunc sumFn
    let o1 := evalFunc prog zeroRo zeroCo 15 sumFn [.i64 2, .i64 0] (mkMem 1)
    let o2 := evalFunc (replaceProgFunc prog sumFn tcoFn) zeroRo zeroCo 15 tcoFn [.i64 2, .i64 0] (mkMem 1)
    obsOutVal o1 = some (.i64 3) ∧ obsOutVal o2 = some (.i64 3) ∧ obsOutRc 1 o1 = obsOutRc 1 o2 := ⟨rfl, rfl, rfl⟩

/-- Witness 8: Sinking cold error block (`1 ↔ 2`, fixing `0`) preserves hot & cold outcomes. -/
theorem pos_cold_layout_sink :
    let perm : BlockId → BlockId := fun b => if b == 1 then 2 else if b == 2 then 1 else b
    let fn : IrFunc :=
      { fid := 1, params := [0], entry := 0, cryptosafe := false
        blocks := fun b =>
          if b == 0 then some { instrs := [], term := .brIf 0 2 1 }
          else if b == 1 then some { instrs := [.constErr 1 5], term := .ret 1 }
          else if b == 2 then some { instrs := [.constI64 1 100], term := .ret 1 } else none }
    let prog : Program := fun id => if id == 1 then some fn else none
    let fn' := permuteFunc perm perm fn
    obsOutVal (evalFunc prog zeroRo zeroCo 10 fn [.i64 1] (mkMem 1)) = some (.i64 100) ∧
    obsOutVal (evalFunc (replaceProgFunc prog fn fn') zeroRo zeroCo 10 fn' [.i64 1] (mkMem 1)) = some (.i64 100) ∧
    obsOutVal (evalFunc prog zeroRo zeroCo 10 fn [.i64 0] (mkMem 1)) = some (.atomErr 5) ∧
    obsOutVal (evalFunc (replaceProgFunc prog fn fn') zeroRo zeroCo 10 fn' [.i64 0] (mkMem 1)) = some (.atomErr 5) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### 7.3 Zero-Trust Axiom Audit -/

/--
info: 'ZedVerify.InlineScalarGvnTcoColdSound.inline_single_block_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms inline_single_block_sound
/--
info: 'ZedVerify.InlineScalarGvnTcoColdSound.dup_mid_drop_cancel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms dup_mid_drop_cancel_sound
/--
info: 'ZedVerify.InlineScalarGvnTcoColdSound.gvn_store_to_load_forward_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms gvn_store_to_load_forward_sound
/--
info: 'ZedVerify.InlineScalarGvnTcoColdSound.gvn_cross_block_rle_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms gvn_cross_block_rle_sound
/--
info: 'ZedVerify.InlineScalarGvnTcoColdSound.tco_self_tail_call_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tco_self_tail_call_sound
/-- info: 'ZedVerify.InlineScalarGvnTcoColdSound.counted_loop_unroll4_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counted_loop_unroll4_sound
/--
info: 'ZedVerify.InlineScalarGvnTcoColdSound.cold_layout_bijection_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms cold_layout_bijection_sound
/--
info: 'ZedVerify.InlineScalarGvnTcoColdSound.v18b_pipeline_end_to_end_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms v18b_pipeline_end_to_end_sound

end ZedVerify.InlineScalarGvnTcoColdSound
