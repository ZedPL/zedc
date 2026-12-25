/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  WebAssembly `local.set; local.get -> local.tee` Peephole Fusion,
  Single-Use Stack Forwarding, and Constant `i32.add` Folding into
  `load`/`store offset=K` with Explicit 32-Bit Overflow & Wrap Guards

  Compiler modules formalized:
    - `zed/backend/wasm_full/superopt_peephole.zed` (`superopt_zir_func`, 2-to-1
      `local.set k; local.get k -> local.tee k` fusion, `@cryptosafe` preservation)
    - `zed/backend/wasm_full/lower_ops.zed` (`lower_mem_op`, static `u32` memory
      offset bounds `0 <= offset <= 2^32 - 1`)
    - WebAssembly Core Specification §4.4.7 (unbounded unsigned effective address
      `ea = i.toNat + offset.toNat`, byte-width bounds checking, and non-wrapping
      vs. modulo-`2^32` `i32.add` semantics)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WasmStackTeeMemOffsetSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (zero `sorry`, zero custom `axiom`, zero
  `native_decide`, zero `unsafe`, zero warnings) covering:

    Part 1 — WebAssembly 32-Bit Machine Model, Linear Memory & Operational Semantics
      - 32-bit (`Word32 := BitVec 32`) and 64-bit (`Word64 := BitVec 64`) values
      - Byte-addressed `LinearMem` with exact unbounded effective address
        `effAddr base offset = base.toNat + offset.toNat` and exact byte-width
        bounds check `ea + width <= mem.size` (`w1`, `w2`, `w4`, `w8`)
      - Big-step deterministic interpreter `step` and `exec` over `Instr` streams
      - Live-local observational equivalence (`EqOnLive`, `ResEqOnLive`) with
        reflexivity, symmetry, transitivity, and liveness monotonicity

    Part 2 — `local.set; local.get -> local.tee` & Local-Stack Peephole Soundness
      - Exact full-state equivalence `local.set x; local.get x = local.tee x`
        across ALL states (including empty-stack underflow traps)
      - Exact equivalences for `local.tee x; drop = local.set x`,
        `local.tee x; local.set x = local.set x`, and chained `tee` sequences
      - Executable whole-program peephole pass `optTeePass` with inductive
        full-state soundness (`optTeePass_sound`)

    Part 3 — Single-Use Stack Forwarding Soundness
      - Executable static liveness / dead-before-use checker `deadBeforeUse`
        and inductive soundness (`deadBeforeUse_sound`)
      - Immediate single-use local elision (`local.set x; local.get x -> []`
        when `x` is dead after the single use)
      - Dead `local.tee x -> []` elision when `x` is dead after use
      - Deferred single-use stack forwarding across stack-neutral, non-interfering
        instruction sequences `mid` (both semantic `StackNeutralFrame` and syntactic
        executable verifier `isStackNeutralNoTouch`)
      - Commutative single-use stack forwarding across a 1-push operand producer
        into commutative binary operators (`add`, `mul`, `and`, `or`, `xor`, `eq`, `ne`)
      - Executable whole-program forwarding pass `optSingleUseForwardPass` with
        inductive soundness (`optSingleUseForwardPass_sound`)

    Part 4 — Constant `i32.add` Folding into `load`/`store offset=K` (Overflow/Wrap Guards!)
      - Exact 32-bit unsigned no-wrap & `u32` offset no-overflow algebra
        (`base.toNat + c.toNat < 2^32` and `k.toNat + c.toNat < 2^32`)
      - Exact full-state (result AND trap) equivalence for `i32.load` (all widths),
        `i64.load`, `i32.store` across arbitrary 0->1 value producers, and `i64.store`
      - Unconditional zero-constant folding (`c = 0`, zero range guard needed)
      - Chained constant `i32.add` folding (`+ c1; + c2; load offset=k -> load offset=k+c1+c2`)
      - Static upper-bound range guard (`StaticRangeBound`, `i32.const`, `i32.and` mask)
        and guarded executable rewriter `tryFoldConstAddLoad` / `tryFoldConstAddStore`

    Part 5 — Master Combined Pipeline Soundness Theorem (`wasm_stack_tee_mem_offset_master_sound`)

    Part 6 — Explicit Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - 11 constructive counterexamples proving strict necessity of every guard:
        (1) `local.set x; local.get y` (`x ≠ y`) not equal to `local.tee x`,
        (2) single-use elision when `x` is live after use,
        (3) `local.tee x` elision when `x` is live after use,
        (4) deferred forwarding when `mid` writes `x`,
        (5) deferred forwarding when `mid` reads `x`,
        (6) commutative forwarding applied to non-commutative `i32.sub`,
        (7) `i32.add` 32-bit wrap on `base = 0xFFFFFFFC, c = 4` turning valid load into trap,
        (8) negative two's-complement immediate `c = 0xFFFFFFFC (-4)` at `base = 8`,
        (9) static `u32` offset overflow `(2^32 - 8) + 16` turning trap into bogus load,
        (10) `i32.store` folding wrap turning valid store at address 0 into trap,
        (11) exact byte-width upper boundary (`ea + width = size` vs `size + 1`)

    Part 7 — Kernel-Checked Executable Positive Witnesses (`rfl`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WasmStackTeeMemOffsetSound.lean
-/

namespace ZedVerify.WasmStackTeeMemOffsetSound

/-! ============================================================================
    Part 1: WebAssembly 32-Bit Machine Model, Linear Memory & Operational Semantics
    ============================================================================ -/

/-- 32-bit WebAssembly integer (`i32`). -/
abbrev Word32 := BitVec 32

/-- 64-bit WebAssembly integer (`i64`). -/
abbrev Word64 := BitVec 64

/-- Constant `2^32`, the modulus of `i32` arithmetic and upper bound of `u32` offsets. -/
def U32_MOD : Nat := 4294967296

theorem u32_mod_eq_pow : U32_MOD = 2 ^ 32 := rfl

/-- Tagged WebAssembly stack / local value. -/
inductive Val where
  | i32 (v : Word32)
  | i64 (v : Word64)
  deriving DecidableEq, Repr

/-- Memory access byte width for WebAssembly load/store instructions. -/
inductive MemWidth where
  | w1  -- 1 byte  (`i32.load8_u`, `i32.store8`)
  | w2  -- 2 bytes (`i32.load16_u`, `i32.store16`)
  | w4  -- 4 bytes (`i32.load`, `i32.store`)
  | w8  -- 8 bytes (`i64.load`, `i64.store`)
  deriving DecidableEq, Repr

/-- Exact byte width of a `MemWidth`. -/
def MemWidth.bytes : MemWidth → Nat
  | .w1 => 1
  | .w2 => 2
  | .w4 => 4
  | .w8 => 8

/-- `i32` binary operators. -/
inductive BinOp where
  | add
  | sub
  | mul
  | and
  | or
  | xor
  | eq
  | ne
  deriving DecidableEq, Repr

/-- Evaluates a 32-bit binary operator with standard WebAssembly wrap-around semantics. -/
def evalBinOp : BinOp → Word32 → Word32 → Word32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .eq,  a, b => if a == b then 1#32 else 0#32
  | .ne,  a, b => if a != b then 1#32 else 0#32

/-- Decidable commutativity predicate for `BinOp`. -/
def BinOp.isCommutative : BinOp → Bool
  | .add => true
  | .sub => false
  | .mul => true
  | .and => true
  | .or  => true
  | .xor => true
  | .eq  => true
  | .ne  => true

theorem evalBinOp_comm (op : BinOp) (hcomm : op.isCommutative = true) (a b : Word32) :
    evalBinOp op a b = evalBinOp op b a := by
  cases op with
  | add => exact BitVec.add_comm a b
  | sub => simp [BinOp.isCommutative] at hcomm
  | mul => exact BitVec.mul_comm a b
  | and => exact BitVec.and_comm a b
  | or  => exact BitVec.or_comm a b
  | xor => exact BitVec.xor_comm a b
  | eq  =>
    simp only [evalBinOp, beq_iff_eq]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']
  | ne  =>
    simp only [evalBinOp, bne_iff_ne]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']

/-- WebAssembly linear memory: explicit byte size and total byte map. -/
structure LinearMem where
  size  : Nat
  bytes : Nat → UInt8

/-- Exact WebAssembly effective address: unbounded natural-number sum `base.toNat + offset.toNat`.
    Per WebAssembly Core Spec §4.4.7, `base + offset` does NOT wrap modulo `2^32`. -/
def effAddr (base offset : Word32) : Nat :=
  base.toNat + offset.toNat

/-- Little-endian read of `n` bytes starting at unbounded address `ea`. -/
def readBytesLE (mem : LinearMem) (ea : Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => (mem.bytes ea).toNat + 256 * readBytesLE mem (ea + 1) n

/-- Little-endian write of `n` bytes of `v` starting at unbounded address `ea`. -/
def writeBytesLE (mem : LinearMem) (ea : Nat) (v : Nat) : Nat → LinearMem
  | 0     => mem
  | n + 1 =>
    let b : UInt8 := UInt8.ofNat (v % 256)
    let mem' : LinearMem :=
      { size := mem.size
      , bytes := fun addr => if addr == ea then b else mem.bytes addr }
    writeBytesLE mem' (ea + 1) (v / 256) n

theorem writeBytesLE_size (mem : LinearMem) (ea v n : Nat) :
    (writeBytesLE mem ea v n).size = mem.size := by
  induction n generalizing mem ea v with
  | zero => rfl
  | succ k ih => exact ih _ _ _

/-- Checked WebAssembly `i32` load (zero-extended for `w1`/`w2`, full 32-bit for `w4`). -/
def loadI32Mem (mem : LinearMem) (w : MemWidth) (base offset : Word32) : Option Word32 :=
  let ea := effAddr base offset
  if ea + w.bytes ≤ mem.size then
    some (BitVec.ofNat 32 (readBytesLE mem ea w.bytes))
  else
    none

/-- Checked WebAssembly `i64` load (8 bytes). -/
def loadI64Mem (mem : LinearMem) (base offset : Word32) : Option Word64 :=
  let ea := effAddr base offset
  if ea + 8 ≤ mem.size then
    some (BitVec.ofNat 64 (readBytesLE mem ea 8))
  else
    none

/-- Checked WebAssembly `i32` store of `w.bytes` low bytes. -/
def storeI32Mem (mem : LinearMem) (w : MemWidth) (base offset v : Word32) : Option LinearMem :=
  let ea := effAddr base offset
  if ea + w.bytes ≤ mem.size then
    some (writeBytesLE mem ea v.toNat w.bytes)
  else
    none

/-- Checked WebAssembly `i64` store (8 bytes). -/
def storeI64Mem (mem : LinearMem) (base offset : Word32) (v : Word64) : Option LinearMem :=
  let ea := effAddr base offset
  if ea + 8 ≤ mem.size then
    some (writeBytesLE mem ea v.toNat 8)
  else
    none

/-- Core WebAssembly instruction subset covering locals, stack, `i32` ALU, and linear memory. -/
inductive Instr where
  | nop
  | drop
  | i32Const (c : Word32)
  | i64Const (c : Word64)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | i32Bin   (op : BinOp)
  | i32Load  (w : MemWidth) (offset : Word32)
  | i32Store (w : MemWidth) (offset : Word32)
  | i64Load  (offset : Word32)
  | i64Store (offset : Word32)
  | trap
  deriving DecidableEq, Repr

/-- Local variable store (total function from local index to `Val`). -/
abbrev LocalEnv := Nat → Val

/-- Functional update of a single local variable. -/
def LocalEnv.set (env : LocalEnv) (idx : Nat) (v : Val) : LocalEnv :=
  fun j => if j = idx then v else env j

@[simp]
theorem LocalEnv.set_eq (env : LocalEnv) (idx : Nat) (v : Val) :
    (env.set idx v) idx = v := by
  simp [LocalEnv.set]

@[simp]
theorem LocalEnv.set_ne (env : LocalEnv) (idx j : Nat) (v : Val) (h : j ≠ idx) :
    (env.set idx v) j = env j := by
  simp [LocalEnv.set, h]

@[simp]
theorem LocalEnv.set_set_same (env : LocalEnv) (idx : Nat) (v1 v2 : Val) :
    (env.set idx v1).set idx v2 = env.set idx v2 := by
  funext j
  by_cases h : j = idx
  · subst h; simp [LocalEnv.set]
  · simp [LocalEnv.set, h]

/-- Full WebAssembly execution state: operand stack, local environment, and linear memory. -/
structure WasmState where
  stack  : List Val
  locals : LocalEnv
  mem    : LinearMem

/-- Distinct trap / fault kinds. -/
inductive TrapKind where
  | memOob
  | stackUnderflow
  | typeMismatch
  | explicitTrap
  deriving DecidableEq, Repr

/-- Deterministic execution outcome: normal state or trap. -/
inductive ExecResult where
  | ok   (st : WasmState)
  | trap (kind : TrapKind)

/-- Single-instruction deterministic operational semantics. -/
def step (ins : Instr) (st : WasmState) : ExecResult :=
  match ins with
  | .nop => .ok st
  | .drop =>
    match st.stack with
    | _ :: rest => .ok { st with stack := rest }
    | []        => .trap .stackUnderflow
  | .i32Const c =>
    .ok { st with stack := .i32 c :: st.stack }
  | .i64Const c =>
    .ok { st with stack := .i64 c :: st.stack }
  | .localGet idx =>
    .ok { st with stack := st.locals idx :: st.stack }
  | .localSet idx =>
    match st.stack with
    | v :: rest => .ok { st with stack := rest, locals := st.locals.set idx v }
    | []        => .trap .stackUnderflow
  | .localTee idx =>
    match st.stack with
    | v :: rest => .ok { st with stack := v :: rest, locals := st.locals.set idx v }
    | []        => .trap .stackUnderflow
  | .i32Bin op =>
    match st.stack with
    | .i32 rhs :: .i32 lhs :: rest =>
      .ok { st with stack := .i32 (evalBinOp op lhs rhs) :: rest }
    | _ :: _ :: _ => .trap .typeMismatch
    | _           => .trap .stackUnderflow
  | .i32Load w offset =>
    match st.stack with
    | .i32 base :: rest =>
      match loadI32Mem st.mem w base offset with
      | some v => .ok { st with stack := .i32 v :: rest }
      | none   => .trap .memOob
    | _ :: _ => .trap .typeMismatch
    | []     => .trap .stackUnderflow
  | .i32Store w offset =>
    match st.stack with
    | .i32 val :: .i32 base :: rest =>
      match storeI32Mem st.mem w base offset val with
      | some mem' => .ok { st with stack := rest, mem := mem' }
      | none      => .trap .memOob
    | _ :: _ :: _ => .trap .typeMismatch
    | _           => .trap .stackUnderflow
  | .i64Load offset =>
    match st.stack with
    | .i32 base :: rest =>
      match loadI64Mem st.mem base offset with
      | some v => .ok { st with stack := .i64 v :: rest }
      | none   => .trap .memOob
    | _ :: _ => .trap .typeMismatch
    | []     => .trap .stackUnderflow
  | .i64Store offset =>
    match st.stack with
    | .i64 val :: .i32 base :: rest =>
      match storeI64Mem st.mem base offset val with
      | some mem' => .ok { st with stack := rest, mem := mem' }
      | none      => .trap .memOob
    | _ :: _ :: _ => .trap .typeMismatch
    | _           => .trap .stackUnderflow
  | .trap => .trap .explicitTrap

/-- Multi-instruction sequential execution semantics. -/
def exec : List Instr → WasmState → ExecResult
  | [], st => .ok st
  | ins :: rest, st =>
    match step ins st with
    | .ok st'  => exec rest st'
    | .trap tk => .trap tk

@[simp]
theorem exec_nil (st : WasmState) : exec [] st = .ok st := rfl

@[simp]
theorem exec_cons (ins : Instr) (rest : List Instr) (st : WasmState) :
    exec (ins :: rest) st =
      match step ins st with
      | .ok st'  => exec rest st'
      | .trap tk => .trap tk := rfl

theorem exec_singleton (ins : Instr) (st : WasmState) :
    exec [ins] st = step ins st := by
  cases h : step ins st <;> simp [exec, h]

theorem exec_append (p1 p2 : List Instr) (st : WasmState) :
    exec (p1 ++ p2) st =
      match exec p1 st with
      | .ok st'  => exec p2 st'
      | .trap tk => .trap tk := by
  induction p1 generalizing st with
  | nil => simp [exec]
  | cons ins rest ih =>
    simp only [List.cons_append, exec_cons]
    cases h : step ins st with
    | ok st'  => exact ih st'
    | trap tk => rfl

/-- Live-local observational equivalence between two `WasmState`s:
    exact equality on operand stack and linear memory, and agreement on all `live` locals. -/
def EqOnLive (live : Nat → Prop) (s1 s2 : WasmState) : Prop :=
  s1.stack = s2.stack ∧
  s1.mem = s2.mem ∧
  ∀ idx, live idx → s1.locals idx = s2.locals idx

/-- Live-local observational equivalence lifted to `ExecResult` (preserving exact trap kinds). -/
def ResEqOnLive (live : Nat → Prop) : ExecResult → ExecResult → Prop
  | .ok s1,   .ok s2   => EqOnLive live s1 s2
  | .trap t1, .trap t2 => t1 = t2
  | _,        _        => False

theorem eqOnLive_refl (live : Nat → Prop) (s : WasmState) : EqOnLive live s s :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem eqOnLive_symm {live : Nat → Prop} {s1 s2 : WasmState}
    (h : EqOnLive live s1 s2) : EqOnLive live s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, fun idx hl => (h.2.2 idx hl).symm⟩

theorem eqOnLive_trans {live : Nat → Prop} {s1 s2 s3 : WasmState}
    (h12 : EqOnLive live s1 s2) (h23 : EqOnLive live s2 s3) : EqOnLive live s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, fun idx hl => (h12.2.2 idx hl).trans (h23.2.2 idx hl)⟩

theorem eqOnLive_mono {live1 live2 : Nat → Prop} {s1 s2 : WasmState}
    (hsub : ∀ idx, live1 idx → live2 idx) (h : EqOnLive live2 s1 s2) : EqOnLive live1 s1 s2 :=
  ⟨h.1, h.2.1, fun idx hl => h.2.2 idx (hsub idx hl)⟩

theorem resEqOnLive_refl (live : Nat → Prop) (r : ExecResult) : ResEqOnLive live r r := by
  cases r with
  | ok s    => exact eqOnLive_refl live s
  | trap tk => rfl

theorem resEqOnLive_symm {live : Nat → Prop} {r1 r2 : ExecResult}
    (h : ResEqOnLive live r1 r2) : ResEqOnLive live r2 r1 := by
  cases r1 <;> cases r2
  · exact eqOnLive_symm h
  · exact False.elim h
  · exact False.elim h
  · exact h.symm

theorem resEqOnLive_trans {live : Nat → Prop} {r1 r2 r3 : ExecResult}
    (h12 : ResEqOnLive live r1 r2) (h23 : ResEqOnLive live r2 r3) : ResEqOnLive live r1 r3 := by
  cases r1 <;> cases r2 <;> cases r3
  · exact eqOnLive_trans h12 h23
  · exact False.elim h23
  · exact False.elim h12
  · exact False.elim h12
  · exact False.elim h12
  · exact False.elim h12
  · exact False.elim h23
  · exact h12.trans h23

theorem eq_implies_resEqOnLive {live : Nat → Prop} {r1 r2 : ExecResult}
    (h : r1 = r2) : ResEqOnLive live r1 r2 := by
  subst h
  exact resEqOnLive_refl live r1


/-! ============================================================================
    Part 2: `local.set; local.get -> local.tee` & Local-Stack Peephole Soundness
    ============================================================================ -/

/-- Exact full-state equivalence: `local.set x; local.get x` is semantically identical
    to `local.tee x` on EVERY WebAssembly state (including empty-stack underflow traps). -/
theorem local_set_get_eq_local_tee (x : Nat) (st : WasmState) :
    exec [.localSet x, .localGet x] st = exec [.localTee x] st := by
  cases hst : st.stack with
  | nil =>
    simp [exec, step, hst]
  | cons v rest =>
    simp [exec, step, hst, LocalEnv.set]

/-- Exact full-state equivalence: `local.tee x; drop` is semantically identical
    to `local.set x` on EVERY WebAssembly state. -/
theorem local_tee_drop_eq_local_set (x : Nat) (st : WasmState) :
    exec [.localTee x, .drop] st = exec [.localSet x] st := by
  cases hst : st.stack with
  | nil =>
    simp [exec, step, hst]
  | cons v rest =>
    simp [exec, step, hst]

/-- Exact full-state equivalence: `local.tee x; local.set x` is semantically identical
    to `local.set x` on EVERY WebAssembly state. -/
theorem local_tee_set_same_eq_local_set (x : Nat) (st : WasmState) :
    exec [.localTee x, .localSet x] st = exec [.localSet x] st := by
  cases hst : st.stack with
  | nil =>
    simp [exec, step, hst]
  | cons v rest =>
    simp [exec, step, hst, LocalEnv.set_set_same]

/-- Exact full-state equivalence for chained `set/get` pairs into chained `tee`s:
    `local.set x; local.get x; local.set y; local.get y = local.tee x; local.tee y`. -/
theorem local_set_get_chain_eq_tee_chain (x y : Nat) (st : WasmState) :
    exec [.localSet x, .localGet x, .localSet y, .localGet y] st =
      exec [.localTee x, .localTee y] st := by
  have h1 :
      exec ([.localSet x, .localGet x] ++ [.localSet y, .localGet y]) st =
      match exec [.localSet x, .localGet x] st with
      | .ok st'  => exec [.localSet y, .localGet y] st'
      | .trap tk => .trap tk :=
    exec_append [.localSet x, .localGet x] [.localSet y, .localGet y] st
  have h2 :
      exec ([.localTee x] ++ [.localTee y]) st =
      match exec [.localTee x] st with
      | .ok st'  => exec [.localTee y] st'
      | .trap tk => .trap tk :=
    exec_append [.localTee x] [.localTee y] st
  change exec ([.localSet x, .localGet x] ++ [.localSet y, .localGet y]) st =
         exec ([.localTee x] ++ [.localTee y]) st
  rw [h1, h2, local_set_get_eq_local_tee x st]
  cases exec [.localTee x] st with
  | ok st'  => exact local_set_get_eq_local_tee y st'
  | trap tk => rfl

/-- Deterministic linear-time peephole pass mirroring `zed/backend/wasm_full/superopt_peephole.zed`:
    - `local.set x; local.get x` -> `local.tee x`
    - `local.tee x; drop`        -> `local.set x`
    - `local.tee x; local.set x` -> `local.set x` -/
def optTeePass : List Instr → List Instr
  | [] => []
  | .localSet x :: .localGet y :: rest =>
    if x == y then
      .localTee x :: optTeePass rest
    else
      .localSet x :: optTeePass (.localGet y :: rest)
  | .localTee x :: .drop :: rest =>
    .localSet x :: optTeePass rest
  | .localTee x :: .localSet y :: rest =>
    if x == y then
      .localSet x :: optTeePass rest
    else
      .localTee x :: optTeePass (.localSet y :: rest)
  | ins :: rest => ins :: optTeePass rest

/-- Inductive whole-program exact full-state soundness of `optTeePass`:
    preserves exact stack, locals, linear memory, and trap behavior on EVERY input state. -/
theorem optTeePass_sound (prog : List Instr) :
    ∀ st : WasmState, exec (optTeePass prog) st = exec prog st := by
  induction prog using optTeePass.induct with
  | case1 =>
    intro st; rfl
  | case2 x y rest hxy ih =>
    intro st
    have hEq : x = y := beq_iff_eq.mp hxy
    subst hEq
    simp only [optTeePass, beq_self_eq_true, ↓reduceIte]
    have hL : exec (.localTee x :: optTeePass rest) st =
        match exec [.localTee x] st with
        | .ok st'  => exec (optTeePass rest) st'
        | .trap tk => .trap tk := by
      simpa using exec_append [.localTee x] (optTeePass rest) st
    have hR : exec (.localSet x :: .localGet x :: rest) st =
        match exec [.localSet x, .localGet x] st with
        | .ok st'  => exec rest st'
        | .trap tk => .trap tk := by
      simpa using exec_append [.localSet x, .localGet x] rest st
    rw [hL, hR, local_set_get_eq_local_tee x st]
    cases exec [.localTee x] st with
    | ok st'  => exact ih st'
    | trap tk => rfl
  | case3 x y rest hxy ih =>
    intro st
    simp only [optTeePass, hxy, Bool.false_eq_true, ↓reduceIte, exec_cons]
    cases step (.localSet x) st with
    | ok st'  => exact ih st'
    | trap tk => rfl
  | case4 x rest ih =>
    intro st
    simp only [optTeePass]
    have hL : exec (.localSet x :: optTeePass rest) st =
        match exec [.localSet x] st with
        | .ok st'  => exec (optTeePass rest) st'
        | .trap tk => .trap tk := by
      simpa using exec_append [.localSet x] (optTeePass rest) st
    have hR : exec (.localTee x :: .drop :: rest) st =
        match exec [.localTee x, .drop] st with
        | .ok st'  => exec rest st'
        | .trap tk => .trap tk := by
      simpa using exec_append [.localTee x, .drop] rest st
    rw [hL, hR, local_tee_drop_eq_local_set x st]
    cases exec [.localSet x] st with
    | ok st'  => exact ih st'
    | trap tk => rfl
  | case5 x y rest hxy ih =>
    intro st
    have hEq : x = y := beq_iff_eq.mp hxy
    subst hEq
    simp only [optTeePass, beq_self_eq_true, ↓reduceIte]
    have hL : exec (.localSet x :: optTeePass rest) st =
        match exec [.localSet x] st with
        | .ok st'  => exec (optTeePass rest) st'
        | .trap tk => .trap tk := by
      simpa using exec_append [.localSet x] (optTeePass rest) st
    have hR : exec (.localTee x :: .localSet x :: rest) st =
        match exec [.localTee x, .localSet x] st with
        | .ok st'  => exec rest st'
        | .trap tk => .trap tk := by
      simpa using exec_append [.localTee x, .localSet x] rest st
    rw [hL, hR, local_tee_set_same_eq_local_set x st]
    cases exec [.localSet x] st with
    | ok st'  => exact ih st'
    | trap tk => rfl
  | case6 x y rest hxy ih =>
    intro st
    simp only [optTeePass, hxy, Bool.false_eq_true, ↓reduceIte, exec_cons]
    cases step (.localTee x) st with
    | ok st'  => exact ih st'
    | trap tk => rfl
  | case7 ins rest h1 h2 h3 ih =>
    intro st
    have hdef : optTeePass (ins :: rest) = ins :: optTeePass rest := by
      cases ins with
      | localSet x =>
        cases rest with
        | nil => rfl
        | cons i2 r2 =>
          cases i2 with
          | localGet y => exact False.elim (h1 x y r2 rfl rfl)
          | _ => rfl
      | localTee x =>
        cases rest with
        | nil => rfl
        | cons i2 r2 =>
          cases i2 with
          | drop => exact False.elim (h2 x r2 rfl rfl)
          | localSet y => exact False.elim (h3 x y r2 rfl rfl)
          | _ => rfl
      | _ => rfl
    rw [hdef]
    simp only [exec_cons]
    cases step ins st with
    | ok st'  => exact ih st'
    | trap tk => rfl


/-! ============================================================================
    Part 3: Single-Use Stack Forwarding Soundness
    ============================================================================ -/

/-- Decidable check: local `x` is dead before any read in `prog` (either never read,
    or definitely overwritten by `local.set x` or `local.tee x` before any `local.get x`). -/
def deadBeforeUse (x : Nat) : List Instr → Bool
  | [] => true
  | .localGet y :: rest => if x == y then false else deadBeforeUse x rest
  | .localSet y :: rest => if x == y then true  else deadBeforeUse x rest
  | .localTee y :: rest => if x == y then true  else deadBeforeUse x rest
  | _           :: rest => deadBeforeUse x rest

/-- Decidable check: local `x` is neither read nor written anywhere in `prog`. -/
def noTouchLocal (x : Nat) : List Instr → Bool
  | [] => true
  | .localGet y :: rest => if x == y then false else noTouchLocal x rest
  | .localSet y :: rest => if x == y then false else noTouchLocal x rest
  | .localTee y :: rest => if x == y then false else noTouchLocal x rest
  | _           :: rest => noTouchLocal x rest

/-- Two states agree everywhere except possibly at local `x`. -/
def AgreeExcept (x : Nat) (s1 s2 : WasmState) : Prop :=
  EqOnLive (fun j => j ≠ x) s1 s2

theorem agreeExcept_set_x (x : Nat) (st : WasmState) (v : Val) :
    AgreeExcept x { st with locals := st.locals.set x v } st := by
  refine ⟨rfl, rfl, fun j hj => ?_⟩
  exact LocalEnv.set_ne st.locals x j v hj

theorem agreeExcept_overwrite_x_eq {x : Nat} {s1 s2 : WasmState}
    (h : AgreeExcept x s1 s2) (v : Val) (stk : List Val) :
    WasmState.mk stk (s1.locals.set x v) s1.mem =
    WasmState.mk stk (s2.locals.set x v) s2.mem := by
  rcases s1 with ⟨stk1, loc1, mem1⟩
  rcases s2 with ⟨stk2, loc2, mem2⟩
  rcases h with ⟨_, hmem, hloc⟩
  dsimp only at hmem hloc
  subst hmem
  congr 1
  funext j
  by_cases hjx : j = x
  · subst hjx; simp [LocalEnv.set]
  · simp [LocalEnv.set, hjx]
    exact hloc j hjx

/-- Single-step preservation of `AgreeExcept x` for any instruction that does not read `x`. -/
theorem step_agreeExcept {x : Nat} (ins : Instr) {s1 s2 : WasmState}
    (h : AgreeExcept x s1 s2)
    (hnoRead : ins ≠ .localGet x) :
    ResEqOnLive (fun j => j ≠ x) (step ins s1) (step ins s2) := by
  rcases h with ⟨hstk, hmem, hloc⟩
  cases ins with
  | nop =>
    exact ⟨hstk, hmem, hloc⟩
  | drop =>
    simp only [step, hstk]
    cases s2.stack with
    | nil => rfl
    | cons _ rest => exact ⟨rfl, hmem, hloc⟩
  | i32Const c =>
    exact ⟨by simp [hstk], hmem, hloc⟩
  | i64Const c =>
    exact ⟨by simp [hstk], hmem, hloc⟩
  | localGet y =>
    have hyx : y ≠ x := fun hy => hnoRead (by rw [hy])
    exact ⟨by simp [hstk, hloc y hyx], hmem, hloc⟩
  | localSet y =>
    simp only [step, hstk]
    cases s2.stack with
    | nil => rfl
    | cons v rest =>
      refine ⟨rfl, hmem, fun j hj => ?_⟩
      by_cases hjy : j = y
      · subst hjy; simp [LocalEnv.set]
      · simp [LocalEnv.set, hjy]
        exact hloc j hj
  | localTee y =>
    simp only [step, hstk]
    cases s2.stack with
    | nil => rfl
    | cons v rest =>
      refine ⟨rfl, hmem, fun j hj => ?_⟩
      by_cases hjy : j = y
      · subst hjy; simp [LocalEnv.set]
      · simp [LocalEnv.set, hjy]
        exact hloc j hj
  | i32Bin op =>
    simp only [step, hstk]
    cases s2.stack with
    | nil => rfl
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [ResEqOnLive]
      | cons v2 t2 =>
        cases v1 <;> cases v2
        · exact ⟨rfl, hmem, hloc⟩
        · dsimp only; rfl
        · dsimp only; rfl
        · dsimp only; rfl
  | i32Load w offset =>
    simp only [step, hstk, hmem]
    cases s2.stack with
    | nil => rfl
    | cons v1 t1 =>
      cases v1 with
      | i32 base =>
        dsimp only
        cases hm : loadI32Mem s2.mem w base offset with
        | none => rfl
        | some v => exact ⟨rfl, rfl, hloc⟩
      | i64 _ => dsimp only; rfl
  | i32Store w offset =>
    simp only [step, hstk, hmem]
    cases s2.stack with
    | nil => rfl
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [ResEqOnLive]
      | cons v2 t2 =>
        cases v1 with
        | i32 val =>
          cases v2 with
          | i32 base =>
            dsimp only
            cases hm : storeI32Mem s2.mem w base offset val with
            | none => rfl
            | some mem' => exact ⟨rfl, rfl, hloc⟩
          | i64 _ => dsimp only; rfl
        | i64 _ => dsimp only; rfl
  | i64Load offset =>
    simp only [step, hstk, hmem]
    cases s2.stack with
    | nil => rfl
    | cons v1 t1 =>
      cases v1 with
      | i32 base =>
        dsimp only
        cases hm : loadI64Mem s2.mem base offset with
        | none => rfl
        | some v => exact ⟨rfl, rfl, hloc⟩
      | i64 _ => dsimp only; rfl
  | i64Store offset =>
    simp only [step, hstk, hmem]
    cases s2.stack with
    | nil => rfl
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [ResEqOnLive]
      | cons v2 t2 =>
        cases v1 with
        | i64 val =>
          cases v2 with
          | i32 base =>
            dsimp only
            cases hm : storeI64Mem s2.mem base offset val with
            | none => rfl
            | some mem' => exact ⟨rfl, rfl, hloc⟩
          | i64 _ => dsimp only; rfl
        | i32 _ => dsimp only; rfl
  | trap => rfl

/-- Core inductive soundness of `deadBeforeUse`:
    if `deadBeforeUse x prog = true` and `s1`, `s2` agree everywhere except possibly `locals x`,
    then `exec prog s1` and `exec prog s2` are observationally equivalent on any `liveOut`
    that does not require `x` (and in fact are *identically* equal once `x` is overwritten!). -/
theorem deadBeforeUse_sound (x : Nat) (prog : List Instr) (liveOut : Nat → Prop)
    (hdead : deadBeforeUse x prog = true)
    (hnotLive : ¬ liveOut x) :
    ∀ s1 s2 : WasmState, AgreeExcept x s1 s2 →
      ResEqOnLive liveOut (exec prog s1) (exec prog s2) := by
  induction prog with
  | nil =>
    intro s1 s2 hag
    exact eqOnLive_mono (fun j hj hjx => by subst hjx; exact hnotLive hj) hag
  | cons ins rest ih =>
    intro s1 s2 hag
    simp only [exec_cons]
    by_cases hset : ins = .localSet x
    · subst hset
      have hstk : s1.stack = s2.stack := hag.1
      simp only [step, hstk]
      cases s2.stack with
      | nil => rfl
      | cons v tl =>
        dsimp only
        have hstEq : WasmState.mk tl (s1.locals.set x v) s1.mem =
                     WasmState.mk tl (s2.locals.set x v) s2.mem :=
          agreeExcept_overwrite_x_eq hag v tl
        rw [hstEq]
        exact resEqOnLive_refl liveOut _
    · by_cases htee : ins = .localTee x
      · subst htee
        have hstk : s1.stack = s2.stack := hag.1
        simp only [step, hstk]
        cases s2.stack with
        | nil => rfl
        | cons v tl =>
          dsimp only
          have hstEq : WasmState.mk (v :: tl) (s1.locals.set x v) s1.mem =
                       WasmState.mk (v :: tl) (s2.locals.set x v) s2.mem :=
            agreeExcept_overwrite_x_eq hag v (v :: tl)
          rw [hstEq]
          exact resEqOnLive_refl liveOut _
      · have hnoRead : ins ≠ .localGet x := by
          intro hget; subst hget; simp [deadBeforeUse] at hdead
        have hdeadRest : deadBeforeUse x rest = true := by
          cases ins with
          | localGet y =>
            simp only [deadBeforeUse] at hdead
            by_cases hxy : x == y
            · simp [hxy] at hdead
            · simpa [hxy] using hdead
          | localSet y =>
            have hxy : (x == y) = false := beq_false_of_ne (fun h => hset (by rw [h]))
            simpa [deadBeforeUse, hxy] using hdead
          | localTee y =>
            have hxy : (x == y) = false := beq_false_of_ne (fun h => htee (by rw [h]))
            simpa [deadBeforeUse, hxy] using hdead
          | _ => simpa [deadBeforeUse] using hdead
        have hstep := step_agreeExcept ins hag hnoRead
        cases hs1 : step ins s1 <;> cases hs2 : step ins s2 <;>
          simp only [hs1, hs2, ResEqOnLive] at hstep ⊢
        all_goals first | exact ih hdeadRest _ _ hstep | exact False.elim hstep | exact hstep

/-- Theorem 3.1 (Immediate Single-Use Stack Forwarding / Local Elision):
    When `x` is dead after the single `local.get x` (`deadBeforeUse x rest = true`,
    `¬ liveOut x`) and the operand stack is non-empty, eliding `local.set x; local.get x`
    entirely preserves exact stack, memory, traps, and all live locals. -/
theorem single_use_set_get_elision_sound (x : Nat) (rest : List Instr)
    (liveOut : Nat → Prop) (v : Val) (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hdead : deadBeforeUse x rest = true)
    (hnotLive : ¬ liveOut x) :
    ResEqOnLive liveOut
      (exec (.localSet x :: .localGet x :: rest) ⟨v :: s, loc, mem⟩)
      (exec rest ⟨v :: s, loc, mem⟩) := by
  simp only [exec_cons, step, LocalEnv.set_eq]
  exact deadBeforeUse_sound x rest liveOut hdead hnotLive
    ⟨v :: s, loc.set x v, mem⟩ ⟨v :: s, loc, mem⟩
    (agreeExcept_set_x x ⟨v :: s, loc, mem⟩ v)

/-- Theorem 3.2 (Dead `local.tee x` Elision):
    When `x` is dead after `local.tee x` and the stack is non-empty,
    eliding `local.tee x` preserves exact stack, memory, traps, and all live locals. -/
theorem dead_local_tee_elision_sound (x : Nat) (rest : List Instr)
    (liveOut : Nat → Prop) (v : Val) (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hdead : deadBeforeUse x rest = true)
    (hnotLive : ¬ liveOut x) :
    ResEqOnLive liveOut
      (exec (.localTee x :: rest) ⟨v :: s, loc, mem⟩)
      (exec rest ⟨v :: s, loc, mem⟩) := by
  simp only [exec_cons, step]
  exact deadBeforeUse_sound x rest liveOut hdead hnotLive
    ⟨v :: s, loc.set x v, mem⟩ ⟨v :: s, loc, mem⟩
    (agreeExcept_set_x x ⟨v :: s, loc, mem⟩ v)

/-- Semantic characterization of a stack-frame-independent sequence `mid` with net stack
    effect `0 -> 0`: executing `mid` on `s` vs. `v :: s` produces the same trap or
    appends `v` back to the top of the resulting stack with identical locals and memory. -/
def StackNeutralFrame (mid : List Instr) : Prop :=
  ∀ (v : Val) (s : List Val) (loc : LocalEnv) (mem : LinearMem),
    match exec mid ⟨s, loc, mem⟩, exec mid ⟨v :: s, loc, mem⟩ with
    | .ok ⟨s', loc', mem'⟩, .ok ⟨s2', loc2', mem2'⟩ =>
      s2' = v :: s' ∧ loc2' = loc' ∧ mem2' = mem'
    | .trap t1, .trap t2 => t1 = t2
    | _, _ => False

/-- Semantic characterization of a 1-push (`0 -> 1`) stack-frame-independent producer `mid`
    that produces an `i32` value above the incoming stack without inspecting or consuming it. -/
def PushOneI32Frame (mid : List Instr) : Prop :=
  ∀ (v : Val) (s : List Val) (loc : LocalEnv) (mem : LinearMem),
    match exec mid ⟨s, loc, mem⟩, exec mid ⟨v :: s, loc, mem⟩ with
    | .ok ⟨.i32 w :: s', loc', mem'⟩, .ok ⟨s2', loc2', mem2'⟩ =>
      s' = s ∧ s2' = .i32 w :: v :: s ∧ loc2' = loc' ∧ mem2' = mem'
    | .trap t1, .trap t2 => t1 = t2
    | _, _ => False

/-- Decomposition of `noTouchLocal x (ins :: rest) = true`. -/
theorem noTouchLocal_cons (x : Nat) (ins : Instr) (rest : List Instr)
    (h : noTouchLocal x (ins :: rest) = true) :
    ins ≠ .localGet x ∧ ins ≠ .localSet x ∧ ins ≠ .localTee x ∧ noTouchLocal x rest = true := by
  cases ins with
  | localGet y =>
    simp only [noTouchLocal] at h
    by_cases hxy : x == y
    · simp [hxy] at h
    · simp [hxy] at h
      refine ⟨?_, by simp, by simp, h⟩
      intro he; injection he with hyx; exact hxy (beq_iff_eq.mpr hyx.symm)
  | localSet y =>
    simp only [noTouchLocal] at h
    by_cases hxy : x == y
    · simp [hxy] at h
    · simp [hxy] at h
      refine ⟨by simp, ?_, by simp, h⟩
      intro he; injection he with hyx; exact hxy (beq_iff_eq.mpr hyx.symm)
  | localTee y =>
    simp only [noTouchLocal] at h
    by_cases hxy : x == y
    · simp [hxy] at h
    · simp [hxy] at h
      refine ⟨by simp, by simp, ?_, h⟩
      intro he; injection he with hyx; exact hxy (beq_iff_eq.mpr hyx.symm)
  | _ =>
    simp only [noTouchLocal] at h
    exact ⟨by simp, by simp, by simp, h⟩

/-- Any instruction that is neither `local.set x` nor `local.tee x` preserves `locals x`. -/
theorem step_preserves_local_of_noWrite (x : Nat) (ins : Instr) (st st' : WasmState)
    (hnoSet : ins ≠ .localSet x) (hnoTee : ins ≠ .localTee x)
    (hst : step ins st = .ok st') :
    st'.locals x = st.locals x := by
  cases ins with
  | nop => simp [step] at hst; subst hst; rfl
  | drop =>
    cases h : st.stack <;> simp [step, h] at hst
    subst hst; rfl
  | i32Const c => simp [step] at hst; subst hst; rfl
  | i64Const c => simp [step] at hst; subst hst; rfl
  | localGet y => simp [step] at hst; subst hst; rfl
  | localSet y =>
    have hxy : x ≠ y := fun h => hnoSet (by rw [h])
    cases h : st.stack <;> simp [step, h] at hst
    subst hst; exact LocalEnv.set_ne st.locals y x _ hxy
  | localTee y =>
    have hxy : x ≠ y := fun h => hnoTee (by rw [h])
    cases h : st.stack <;> simp [step, h] at hst
    subst hst; exact LocalEnv.set_ne st.locals y x _ hxy
  | i32Bin op =>
    cases h : st.stack with
    | nil => simp [step, h] at hst
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [step, h] at hst
      | cons v2 t2 =>
        cases v1 <;> cases v2 <;> simp [step, h] at hst
        subst hst; rfl
  | i32Load w off =>
    cases h : st.stack with
    | nil => simp [step, h] at hst
    | cons v1 t1 =>
      cases v1 with
      | i32 base =>
        cases hm : loadI32Mem st.mem w base off <;> simp [step, h, hm] at hst
        subst hst; rfl
      | i64 _ => simp [step, h] at hst
  | i32Store w off =>
    cases h : st.stack with
    | nil => simp [step, h] at hst
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [step, h] at hst
      | cons v2 t2 =>
        cases v1 <;> cases v2 <;> simp [step, h] at hst
        rename_i val base
        cases hm : storeI32Mem st.mem w base off val <;> simp [hm] at hst
        subst hst; rfl
  | i64Load off =>
    cases h : st.stack with
    | nil => simp [step, h] at hst
    | cons v1 t1 =>
      cases v1 with
      | i32 base =>
        cases hm : loadI64Mem st.mem base off <;> simp [step, h, hm] at hst
        subst hst; rfl
      | i64 _ => simp [step, h] at hst
  | i64Store off =>
    cases h : st.stack with
    | nil => simp [step, h] at hst
    | cons v1 t1 =>
      cases t1 with
      | nil => simp [step, h] at hst
      | cons v2 t2 =>
        cases v1 <;> cases v2 <;> simp [step, h] at hst
        rename_i val base
        cases hm : storeI64Mem st.mem base off val <;> simp [hm] at hst
        subst hst; rfl
  | trap => simp [step] at hst

/-- `noTouchLocal x mid = true` implies `mid` never reads `x` and never modifies `locals x`. -/
theorem noTouchLocal_preserves_agreeExcept (x : Nat) (mid : List Instr)
    (hnt : noTouchLocal x mid = true) :
    ∀ s1 s2 : WasmState, AgreeExcept x s1 s2 →
      match exec mid s1, exec mid s2 with
      | .ok s1', .ok s2' =>
        AgreeExcept x s1' s2' ∧ s1'.locals x = s1.locals x ∧ s2'.locals x = s2.locals x
      | .trap t1, .trap t2 => t1 = t2
      | _, _ => False := by
  induction mid with
  | nil =>
    intro s1 s2 hag
    exact ⟨hag, rfl, rfl⟩
  | cons ins rest ih =>
    intro s1 s2 hag
    rcases noTouchLocal_cons x ins rest hnt with ⟨hnoRead, hnoSet, hnoTee, hntRest⟩
    have hstep := step_agreeExcept ins hag hnoRead
    simp only [exec_cons]
    cases hs1 : step ins s1 <;> cases hs2 : step ins s2 <;>
      simp only [hs1, hs2, ResEqOnLive] at hstep ⊢
    · rename_i s1' s2'
      have hrec := ih hntRest s1' s2' hstep
      cases he1 : exec rest s1' <;> cases he2 : exec rest s2' <;>
        simp only [he1, he2] at hrec ⊢
      · rcases hrec with ⟨hag', hx1, hx2⟩
        exact ⟨hag',
               hx1.trans (step_preserves_local_of_noWrite x ins s1 s1' hnoSet hnoTee hs1),
               hx2.trans (step_preserves_local_of_noWrite x ins s2 s2' hnoSet hnoTee hs2)⟩
      all_goals first | exact False.elim hrec | exact hrec
    all_goals first | exact False.elim hstep | exact hstep

/-- Theorem 3.3 (Deferred Single-Use Stack Forwarding Across Stack-Neutral `mid`):
    If `mid` is stack-neutral (`StackNeutralFrame mid`), neither reads nor writes `x`
    (`noTouchLocal x mid = true`), and `x` is dead in `rest` (`deadBeforeUse x rest = true`,
    `¬ liveOut x`), then `local.set x; mid; local.get x; rest` is observationally
    equivalent to `mid; rest` (keeping `v` directly on the stack underneath `mid`). -/
theorem deferred_single_use_forward_sound (x : Nat) (mid rest : List Instr)
    (liveOut : Nat → Prop) (v : Val) (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hneutral : StackNeutralFrame mid)
    (hnt : noTouchLocal x mid = true)
    (hdead : deadBeforeUse x rest = true)
    (hnotLive : ¬ liveOut x) :
    ResEqOnLive liveOut
      (exec ([.localSet x] ++ mid ++ [.localGet x] ++ rest) ⟨v :: s, loc, mem⟩)
      (exec (mid ++ rest) ⟨v :: s, loc, mem⟩) := by
  have hLHS :
      exec ([.localSet x] ++ mid ++ [.localGet x] ++ rest) ⟨v :: s, loc, mem⟩ =
      match exec mid ⟨s, loc.set x v, mem⟩ with
      | .ok st' => exec rest ⟨st'.locals x :: st'.stack, st'.locals, st'.mem⟩
      | .trap tk => .trap tk := by
    simp only [List.append_assoc, exec_append, exec_cons, exec_nil, step]
  have hRHS :
      exec (mid ++ rest) ⟨v :: s, loc, mem⟩ =
      match exec mid ⟨v :: s, loc, mem⟩ with
      | .ok st' => exec rest st'
      | .trap tk => .trap tk :=
    exec_append mid rest ⟨v :: s, loc, mem⟩
  rw [hLHS, hRHS]
  have hntPres := noTouchLocal_preserves_agreeExcept x mid hnt
    ⟨s, loc.set x v, mem⟩ ⟨s, loc, mem⟩ (agreeExcept_set_x x ⟨s, loc, mem⟩ v)
  have hframe := hneutral v s loc mem
  cases hm1 : exec mid ⟨s, loc.set x v, mem⟩ <;>
  cases hm2 : exec mid ⟨s, loc, mem⟩ <;>
  cases hm3 : exec mid ⟨v :: s, loc, mem⟩ <;>
  simp only [hm1, hm2, hm3] at hntPres hframe ⊢
  · rename_i st1 st2 st3
    rcases st1 with ⟨stk1, loc1, mem1⟩
    rcases st2 with ⟨stk2, loc2, mem2⟩
    rcases st3 with ⟨stk3, loc3, mem3⟩
    rcases hntPres with ⟨hag12, hloc1x, _⟩
    rcases hframe with ⟨hstk3, hloc3, hmem3⟩
    dsimp only at hloc1x hstk3 hloc3 hmem3 ⊢
    have hv : loc1 x = v := by
      simpa [LocalEnv.set_eq] using hloc1x
    rw [hv]
    have hag13 : AgreeExcept x ⟨v :: stk1, loc1, mem1⟩ ⟨stk3, loc3, mem3⟩ := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only; rw [hstk3]; exact congrArg (v :: ·) hag12.1
      · dsimp only; rw [hmem3]; exact hag12.2.1
      · intro j hj
        dsimp only
        rw [hloc3]
        exact hag12.2.2 j hj
    exact deadBeforeUse_sound x rest liveOut hdead hnotLive _ _ hag13
  all_goals first | exact False.elim hframe | exact False.elim hntPres | exact hntPres.trans hframe

/-- Concrete syntactic verifier for stack-neutral sequences that never touch `x`:
    e.g., `nop`, or `i32.const c; local.set y` (`y ≠ x`), or `local.get z; local.set y` (`y, z ≠ x`). -/
def isStackNeutralNoTouch (x : Nat) : List Instr → Bool
  | [] => true
  | .nop :: rest => isStackNeutralNoTouch x rest
  | .i32Const _ :: .localSet y :: rest => (x != y) && isStackNeutralNoTouch x rest
  | .i64Const _ :: .localSet y :: rest => (x != y) && isStackNeutralNoTouch x rest
  | .localGet z :: .localSet y :: rest => (x != z) && (x != y) && isStackNeutralNoTouch x rest
  | _ => false

theorem isStackNeutralNoTouch_implies_noTouch (x : Nat) (mid : List Instr)
    (h : isStackNeutralNoTouch x mid = true) : noTouchLocal x mid = true := by
  induction mid using isStackNeutralNoTouch.induct with
  | case1 => rfl
  | case2 rest ih =>
    simp only [isStackNeutralNoTouch] at h
    exact ih h
  | case3 c y rest ih =>
    simp only [isStackNeutralNoTouch, Bool.and_eq_true, bne_iff_ne] at h
    have hxy : (x == y) = false := beq_false_of_ne h.1
    simp [noTouchLocal, hxy, ih h.2]
  | case4 c y rest ih =>
    simp only [isStackNeutralNoTouch, Bool.and_eq_true, bne_iff_ne] at h
    have hxy : (x == y) = false := beq_false_of_ne h.1
    simp [noTouchLocal, hxy, ih h.2]
  | case5 z y rest ih =>
    simp only [isStackNeutralNoTouch, Bool.and_eq_true, bne_iff_ne] at h
    have hxz : (x == z) = false := beq_false_of_ne h.1.1
    have hxy : (x == y) = false := beq_false_of_ne h.1.2
    simp [noTouchLocal, hxz, hxy, ih h.2]
  | case6 _ _ _ _ _ _ =>
    simp [isStackNeutralNoTouch] at h

theorem isStackNeutralNoTouch_implies_frame (x : Nat) (mid : List Instr)
    (h : isStackNeutralNoTouch x mid = true) : StackNeutralFrame mid := by
  induction mid using isStackNeutralNoTouch.induct with
  | case1 =>
    intro v s loc mem; exact ⟨rfl, rfl, rfl⟩
  | case2 rest ih =>
    simp only [isStackNeutralNoTouch] at h
    intro v s loc mem
    exact ih h v s loc mem
  | case3 c y rest ih =>
    simp only [isStackNeutralNoTouch, Bool.and_eq_true] at h
    intro v s loc mem
    simp only [exec_cons, step]
    exact ih h.2 v s (loc.set y (.i32 c)) mem
  | case4 c y rest ih =>
    simp only [isStackNeutralNoTouch, Bool.and_eq_true] at h
    intro v s loc mem
    simp only [exec_cons, step]
    exact ih h.2 v s (loc.set y (.i64 c)) mem
  | case5 z y rest ih =>
    simp only [isStackNeutralNoTouch, Bool.and_eq_true] at h
    intro v s loc mem
    simp only [exec_cons, step]
    exact ih h.2 v s (loc.set y (loc z)) mem
  | case6 _ _ _ _ _ _ =>
    simp [isStackNeutralNoTouch] at h

/-- Theorem 3.4 (Commutative Single-Use Stack Forwarding Across a 1-Push `i32` Producer):
    When `mid` pushes one `i32` value above the stack (`PushOneI32Frame mid`) without touching `x`,
    `op` is commutative (`op.isCommutative = true`), and `x` is dead in `rest`, then
    `local.set x; mid; local.get x; i32.bin op; rest` is observationally equivalent to
    `mid; i32.bin op; rest`. -/
theorem commutative_single_use_forward_sound (x : Nat) (mid rest : List Instr)
    (op : BinOp) (liveOut : Nat → Prop)
    (v : Word32) (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hcomm : op.isCommutative = true)
    (hpush : PushOneI32Frame mid)
    (hnt : noTouchLocal x mid = true)
    (hdead : deadBeforeUse x rest = true)
    (hnotLive : ¬ liveOut x) :
    ResEqOnLive liveOut
      (exec ([.localSet x] ++ mid ++ [.localGet x, .i32Bin op] ++ rest) ⟨.i32 v :: s, loc, mem⟩)
      (exec (mid ++ [.i32Bin op] ++ rest) ⟨.i32 v :: s, loc, mem⟩) := by
  have hLHS :
      exec ([.localSet x] ++ mid ++ [.localGet x, .i32Bin op] ++ rest) ⟨.i32 v :: s, loc, mem⟩ =
      match exec mid ⟨s, loc.set x (.i32 v), mem⟩ with
      | .ok st' => exec (.localGet x :: .i32Bin op :: rest) st'
      | .trap tk => .trap tk := by
    rw [List.append_assoc, List.append_assoc, exec_append]
    simp only [exec_cons, exec_nil, step]
    rw [exec_append]
    cases exec mid ⟨s, loc.set x (.i32 v), mem⟩ with
    | ok st' => rfl
    | trap tk => rfl
  have hRHS :
      exec (mid ++ [.i32Bin op] ++ rest) ⟨.i32 v :: s, loc, mem⟩ =
      match exec mid ⟨.i32 v :: s, loc, mem⟩ with
      | .ok st' => exec (.i32Bin op :: rest) st'
      | .trap tk => .trap tk := by
    simp only [List.append_assoc, exec_append]
    cases exec mid ⟨.i32 v :: s, loc, mem⟩ with
    | ok st' =>
      simp only [exec_cons, exec_nil]
      cases step (.i32Bin op) st' <;> rfl
    | trap tk => rfl
  rw [hLHS, hRHS]
  have hntPres := noTouchLocal_preserves_agreeExcept x mid hnt
    ⟨s, loc.set x (.i32 v), mem⟩ ⟨s, loc, mem⟩ (agreeExcept_set_x x ⟨s, loc, mem⟩ (.i32 v))
  have hframe := hpush (.i32 v) s loc mem
  cases hm1 : exec mid ⟨s, loc.set x (.i32 v), mem⟩ <;>
  cases hm2 : exec mid ⟨s, loc, mem⟩ <;>
  cases hm3 : exec mid ⟨.i32 v :: s, loc, mem⟩ <;>
  simp only [hm1, hm2, hm3] at hntPres hframe ⊢
  · rename_i st1 st2 st3
    rcases st1 with ⟨stk1, loc1, mem1⟩
    rcases st2 with ⟨stk2, loc2, mem2⟩
    rcases st3 with ⟨stk3, loc3, mem3⟩
    rcases hntPres with ⟨hag12, hloc1x, _⟩
    dsimp only at hloc1x
    cases stk2 with
    | nil => exact False.elim hframe
    | cons top2 tl2 =>
      cases top2 with
      | i64 _ => exact False.elim hframe
      | i32 w =>
        rcases hframe with ⟨htl2, hstk3, hloc3, hmem3⟩
        have hstk1 : stk1 = .i32 w :: s := by
          have h1 : stk1 = .i32 w :: tl2 := hag12.1
          rw [h1, htl2]
        have hv : loc1 x = .i32 v := by simpa [LocalEnv.set_eq] using hloc1x
        rw [hstk1, hstk3]
        simp only [exec_cons, step, hv]
        rw [evalBinOp_comm op hcomm w v]
        have hag13 : AgreeExcept x
            ⟨.i32 (evalBinOp op v w) :: s, loc1, mem1⟩
            ⟨.i32 (evalBinOp op v w) :: s, loc3, mem3⟩ := by
          refine ⟨rfl, ?_, ?_⟩
          · dsimp only; rw [hmem3]; exact hag12.2.1
          · intro j hj
            dsimp only
            rw [hloc3]
            exact hag12.2.2 j hj
        exact deadBeforeUse_sound x rest liveOut hdead hnotLive _ _ hag13
  all_goals first | exact False.elim hframe | exact False.elim hntPres | exact hntPres.trans hframe

/-- Concrete `PushOneI32Frame` witness: `i32.const c`. -/
theorem pushOneI32Frame_i32Const (c : Word32) : PushOneI32Frame [.i32Const c] := by
  intro v s loc mem
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Executable single-use stack forwarding pass (given a decidable `isLiveOut : Nat → Bool`):
    - elides `local.set x; local.get x` when `x` is dead in the remainder and not live-out,
    - elides `local.tee x` when `x` is dead in the remainder and not live-out. -/
def optSingleUseForwardPass (isLiveOut : Nat → Bool) : List Instr → List Instr
  | [] => []
  | .localSet x :: .localGet y :: rest =>
    if x == y && !isLiveOut x && deadBeforeUse x rest then
      optSingleUseForwardPass isLiveOut rest
    else
      .localSet x :: optSingleUseForwardPass isLiveOut (.localGet y :: rest)
  | .localTee x :: rest =>
    if !isLiveOut x && deadBeforeUse x rest then
      optSingleUseForwardPass isLiveOut rest
    else
      .localTee x :: optSingleUseForwardPass isLiveOut rest
  | ins :: rest => ins :: optSingleUseForwardPass isLiveOut rest

/-- Well-stackedness invariant for `optSingleUseForwardPass`: whenever the pass elides
    a `local.set x; local.get x` or `local.tee x`, the stack is non-empty (always true
    for WebAssembly-validated functions, since `local.set` and `local.tee` require stack
    depth `>= 1`). -/
def StackNonEmptyAtElision (isLiveOut : Nat → Bool) : List Instr → WasmState → Prop
  | [], _ => True
  | .localSet x :: .localGet y :: rest, st =>
    if x == y && !isLiveOut x && deadBeforeUse x rest then
      st.stack ≠ [] ∧ StackNonEmptyAtElision isLiveOut rest st
    else
      match step (.localSet x) st with
      | .ok st'  => StackNonEmptyAtElision isLiveOut (.localGet y :: rest) st'
      | .trap _  => True
  | .localTee x :: rest, st =>
    if !isLiveOut x && deadBeforeUse x rest then
      st.stack ≠ [] ∧ StackNonEmptyAtElision isLiveOut rest st
    else
      match step (.localTee x) st with
      | .ok st'  => StackNonEmptyAtElision isLiveOut rest st'
      | .trap _  => True
  | ins :: rest, st =>
    match step ins st with
    | .ok st'  => StackNonEmptyAtElision isLiveOut rest st'
    | .trap _  => True

/-- Theorem 3.5: Whole-program inductive soundness of `optSingleUseForwardPass`
    under `StackNonEmptyAtElision`. -/
theorem optSingleUseForwardPass_sound (isLiveOut : Nat → Bool) (prog : List Instr) :
    ∀ st : WasmState,
      StackNonEmptyAtElision isLiveOut prog st →
      ResEqOnLive (fun j => isLiveOut j = true)
        (exec (optSingleUseForwardPass isLiveOut prog) st)
        (exec prog st) := by
  induction prog using optSingleUseForwardPass.induct (isLiveOut := isLiveOut) with
  | case1 =>
    intro st _
    exact eqOnLive_refl _ st
  | case2 x y rest hcond ih =>
    intro st hwf
    simp only [optSingleUseForwardPass, hcond, ↓reduceIte]
    simp only [StackNonEmptyAtElision, hcond, ↓reduceIte] at hwf
    rcases hwf with ⟨hne, hwfRest⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hxy, hnotLive⟩, hdead⟩
    have hEq : x = y := beq_iff_eq.mp hxy
    subst hEq
    rcases st with ⟨stk, loc, mem⟩
    cases stk with
    | nil => exact False.elim (hne rfl)
    | cons v tl =>
      have h1 := ih ⟨v :: tl, loc, mem⟩ hwfRest
      have h2 := single_use_set_get_elision_sound x rest (fun j => isLiveOut j = true)
        v tl loc mem hdead (by simp [hnotLive])
      exact resEqOnLive_trans h1 (resEqOnLive_symm h2)
  | case3 x y rest hcond ih =>
    intro st hwf
    have hf : (x == y && !isLiveOut x && deadBeforeUse x rest) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [optSingleUseForwardPass, hf, Bool.false_eq_true, ↓reduceIte, exec_cons]
    simp only [StackNonEmptyAtElision, hf, Bool.false_eq_true, ↓reduceIte] at hwf
    cases hs : step (.localSet x) st with
    | ok st' =>
      simp only [hs] at hwf
      exact ih st' hwf
    | trap tk => rfl
  | case4 x rest hcond ih =>
    intro st hwf
    simp only [optSingleUseForwardPass, hcond, ↓reduceIte]
    simp only [StackNonEmptyAtElision, hcond, ↓reduceIte] at hwf
    rcases hwf with ⟨hne, hwfRest⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hnotLive, hdead⟩
    rcases st with ⟨stk, loc, mem⟩
    cases stk with
    | nil => exact False.elim (hne rfl)
    | cons v tl =>
      have h1 := ih ⟨v :: tl, loc, mem⟩ hwfRest
      have h2 := dead_local_tee_elision_sound x rest (fun j => isLiveOut j = true)
        v tl loc mem hdead (by simp [hnotLive])
      exact resEqOnLive_trans h1 (resEqOnLive_symm h2)
  | case5 x rest hcond ih =>
    intro st hwf
    have hf : (!isLiveOut x && deadBeforeUse x rest) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [optSingleUseForwardPass, hf, Bool.false_eq_true, ↓reduceIte, exec_cons]
    simp only [StackNonEmptyAtElision, hf, Bool.false_eq_true, ↓reduceIte] at hwf
    cases hs : step (.localTee x) st with
    | ok st' =>
      simp only [hs] at hwf
      exact ih st' hwf
    | trap tk => rfl
  | case6 ins rest h1 h2 ih =>
    intro st hwf
    have hdef : optSingleUseForwardPass isLiveOut (ins :: rest) =
                ins :: optSingleUseForwardPass isLiveOut rest := by
      cases ins with
      | localSet x =>
        cases rest with
        | nil => rfl
        | cons i2 r2 =>
          cases i2 with
          | localGet y => exact False.elim (h1 x y r2 rfl rfl)
          | _ => rfl
      | localTee x => exact False.elim (h2 x rfl)
      | _ => rfl
    have hwfDef : StackNonEmptyAtElision isLiveOut (ins :: rest) st =
        match step ins st with
        | .ok st' => StackNonEmptyAtElision isLiveOut rest st'
        | .trap _ => True := by
      cases ins with
      | localSet x =>
        cases rest with
        | nil => rfl
        | cons i2 r2 =>
          cases i2 with
          | localGet y => exact False.elim (h1 x y r2 rfl rfl)
          | _ => rfl
      | localTee x => exact False.elim (h2 x rfl)
      | _ => rfl
    rw [hdef]
    rw [hwfDef] at hwf
    simp only [exec_cons]
    cases hs : step ins st with
    | ok st' =>
      simp only [hs] at hwf
      exact ih st' hwf
    | trap tk => rfl


/-! ============================================================================
    Part 4: Constant `i32.add` Folding into `load`/`store offset=K`
            (with Explicit 32-Bit Overflow & Wrap Guards!)
    ============================================================================ -/

/-- No-unsigned-wrap (`nuw`) lemma for 32-bit `BitVec` addition:
    when `a.toNat + b.toNat < 2^32`, `(a + b).toNat = a.toNat + b.toNat`. -/
theorem u32_add_no_wrap_toNat (a b : Word32) (h : a.toNat + b.toNat < U32_MOD) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

/-- Core WebAssembly effective-address folding identity under BOTH overflow/wrap guards:
    1. `base.toNat + c.toNat < 2^32` (no 32-bit unsigned wrap on `i32.add`), AND
    2. `k.toNat + c.toNat < 2^32` (no 32-bit unsigned overflow on folded `memarg.offset`). -/
theorem effAddr_fold_exact (base c k : Word32)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    effAddr (base + c) k = effAddr base (k + c) := by
  simp only [effAddr]
  rw [u32_add_no_wrap_toNat base c hNoWrapBase]
  rw [u32_add_no_wrap_toNat k c hNoWrapOff]
  omega

/-- Unconditional zero-constant effective-address identity (no wrap guard required!). -/
theorem effAddr_zero_const_unconditional (base k : Word32) :
    effAddr (base + 0#32) k = effAddr base k := by
  simp [effAddr]

/-- `loadI32Mem` exact preservation (both values AND out-of-bounds traps) under both guards. -/
theorem loadI32Mem_fold_exact (mem : LinearMem) (w : MemWidth) (base c k : Word32)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    loadI32Mem mem w (base + c) k = loadI32Mem mem w base (k + c) := by
  simp only [loadI32Mem, effAddr_fold_exact base c k hNoWrapBase hNoWrapOff]

/-- `loadI64Mem` exact preservation (both values AND out-of-bounds traps) under both guards. -/
theorem loadI64Mem_fold_exact (mem : LinearMem) (base c k : Word32)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    loadI64Mem mem (base + c) k = loadI64Mem mem base (k + c) := by
  simp only [loadI64Mem, effAddr_fold_exact base c k hNoWrapBase hNoWrapOff]

/-- `storeI32Mem` exact preservation (both resulting memory AND traps) under both guards. -/
theorem storeI32Mem_fold_exact (mem : LinearMem) (w : MemWidth) (base c k val : Word32)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    storeI32Mem mem w (base + c) k val = storeI32Mem mem w base (k + c) val := by
  simp only [storeI32Mem, effAddr_fold_exact base c k hNoWrapBase hNoWrapOff]

/-- `storeI64Mem` exact preservation (both resulting memory AND traps) under both guards. -/
theorem storeI64Mem_fold_exact (mem : LinearMem) (base c k : Word32) (val : Word64)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    storeI64Mem mem (base + c) k val = storeI64Mem mem base (k + c) val := by
  simp only [storeI64Mem, effAddr_fold_exact base c k hNoWrapBase hNoWrapOff]

/-- Theorem 4.1 (`i32.load` Constant `i32.add` Folding — All Widths `w1`/`w2`/`w4`/`w8`):
    `i32.const c; i32.add; i32.load[w] offset=k` is identically equal to
    `i32.load[w] offset=(k + c)` under both overflow/wrap guards, preserving exact
    loaded value and exact `memOob` trap behavior. -/
theorem const_add_fold_i32Load_sound (w : MemWidth) (base c k : Word32)
    (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    exec [.i32Const c, .i32Bin .add, .i32Load w k] ⟨.i32 base :: s, loc, mem⟩ =
      exec [.i32Load w (k + c)] ⟨.i32 base :: s, loc, mem⟩ := by
  simp only [exec_cons, exec_nil, step, evalBinOp]
  rw [loadI32Mem_fold_exact mem w base c k hNoWrapBase hNoWrapOff]

/-- Theorem 4.2 (`i64.load` Constant `i32.add` Folding):
    `i32.const c; i32.add; i64.load offset=k` = `i64.load offset=(k + c)` under both guards. -/
theorem const_add_fold_i64Load_sound (base c k : Word32)
    (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    exec [.i32Const c, .i32Bin .add, .i64Load k] ⟨.i32 base :: s, loc, mem⟩ =
      exec [.i64Load (k + c)] ⟨.i32 base :: s, loc, mem⟩ := by
  simp only [exec_cons, exec_nil, step, evalBinOp]
  rw [loadI64Mem_fold_exact mem base c k hNoWrapBase hNoWrapOff]

/-- Semantic characterization of a store-value producer `valProg` that evaluates above the
    address slot on the operand stack without inspecting or modifying it, producing one
    value (either `i32` or `i64`) or trapping identically regardless of the address value below. -/
def StoreValProducer (valProg : List Instr) : Prop :=
  ∀ (a1 a2 : Word32) (s : List Val) (loc : LocalEnv) (mem : LinearMem),
    match exec valProg ⟨.i32 a1 :: s, loc, mem⟩, exec valProg ⟨.i32 a2 :: s, loc, mem⟩ with
    | .ok ⟨v1 :: .i32 a1' :: s1', loc1', mem1'⟩,
      .ok ⟨v2 :: .i32 a2' :: s2', loc2', mem2'⟩ =>
      v1 = v2 ∧ a1' = a1 ∧ a2' = a2 ∧ s1' = s2' ∧ loc1' = loc2' ∧ mem1' = mem2'
    | .trap t1, .trap t2 => t1 = t2
    | _, _ => False

theorem storeValProducer_i32Const (v : Word32) : StoreValProducer [.i32Const v] := by
  intro a1 a2 s loc mem
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem storeValProducer_i64Const (v : Word64) : StoreValProducer [.i64Const v] := by
  intro a1 a2 s loc mem
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem storeValProducer_localGet (y : Nat) : StoreValProducer [.localGet y] := by
  intro a1 a2 s loc mem
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 4.3 (`i32.store` Constant `i32.add` Folding Across Value Producer):
    `i32.const c; i32.add; valProg; i32.store[w] offset=k` =
    `valProg; i32.store[w] offset=(k + c)` under both overflow/wrap guards, for any
    `StoreValProducer valProg` (including `i32.const v`, `local.get y`, etc.). -/
theorem const_add_fold_i32Store_sound (w : MemWidth) (valProg : List Instr)
    (base c k : Word32) (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hvp : StoreValProducer valProg)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    exec ([.i32Const c, .i32Bin .add] ++ valProg ++ [.i32Store w k]) ⟨.i32 base :: s, loc, mem⟩ =
      exec (valProg ++ [.i32Store w (k + c)]) ⟨.i32 base :: s, loc, mem⟩ := by
  have hLHS :
      exec ([.i32Const c, .i32Bin .add] ++ valProg ++ [.i32Store w k]) ⟨.i32 base :: s, loc, mem⟩ =
      match exec valProg ⟨.i32 (base + c) :: s, loc, mem⟩ with
      | .ok st'  => step (.i32Store w k) st'
      | .trap tk => .trap tk := by
    simp only [List.append_assoc, exec_append, exec_cons, exec_nil, step, evalBinOp]
    cases exec valProg ⟨.i32 (base + c) :: s, loc, mem⟩ with
    | ok st'  => exact exec_singleton (.i32Store w k) st'
    | trap tk => rfl
  have hRHS :
      exec (valProg ++ [.i32Store w (k + c)]) ⟨.i32 base :: s, loc, mem⟩ =
      match exec valProg ⟨.i32 base :: s, loc, mem⟩ with
      | .ok st'  => step (.i32Store w (k + c)) st'
      | .trap tk => .trap tk := by
    rw [exec_append]
    cases exec valProg ⟨.i32 base :: s, loc, mem⟩ with
    | ok st'  => exact exec_singleton (.i32Store w (k + c)) st'
    | trap tk => rfl
  rw [hLHS, hRHS]
  have hspec := hvp (base + c) base s loc mem
  cases hv1 : exec valProg ⟨.i32 (base + c) :: s, loc, mem⟩ <;>
  cases hv2 : exec valProg ⟨.i32 base :: s, loc, mem⟩ <;>
  simp only [hv1, hv2] at hspec ⊢
  · rename_i st1 st2
    rcases st1 with ⟨stk1, loc1, mem1⟩
    rcases st2 with ⟨stk2, loc2, mem2⟩
    cases stk1 with
    | nil => exact False.elim hspec
    | cons v1 t1 =>
      cases t1 with
      | nil => exact False.elim hspec
      | cons a1 t1' =>
        cases a1 with
        | i64 _ => exact False.elim hspec
        | i32 a1w =>
          cases stk2 with
          | nil => exact False.elim hspec
          | cons v2 t2 =>
            cases t2 with
            | nil => exact False.elim hspec
            | cons a2 t2' =>
              cases a2 with
              | i64 _ => exact False.elim hspec
              | i32 a2w =>
                rcases hspec with ⟨hvEq, ha1, ha2, htEq, hlocEq, hmemEq⟩
                subst hvEq htEq hlocEq hmemEq
                rw [ha1, ha2]
                cases v1 with
                | i32 val =>
                  simp only [step]
                  rw [storeI32Mem_fold_exact mem1 w base c k val hNoWrapBase hNoWrapOff]
                | i64 _ => rfl
  all_goals first | exact False.elim hspec | exact congrArg ExecResult.trap hspec

/-- Theorem 4.4 (`i64.store` Constant `i32.add` Folding Across Value Producer):
    `i32.const c; i32.add; valProg; i64.store offset=k` =
    `valProg; i64.store offset=(k + c)` under both overflow/wrap guards. -/
theorem const_add_fold_i64Store_sound (valProg : List Instr)
    (base c k : Word32) (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hvp : StoreValProducer valProg)
    (hNoWrapBase : base.toNat + c.toNat < U32_MOD)
    (hNoWrapOff  : k.toNat + c.toNat < U32_MOD) :
    exec ([.i32Const c, .i32Bin .add] ++ valProg ++ [.i64Store k]) ⟨.i32 base :: s, loc, mem⟩ =
      exec (valProg ++ [.i64Store (k + c)]) ⟨.i32 base :: s, loc, mem⟩ := by
  have hLHS :
      exec ([.i32Const c, .i32Bin .add] ++ valProg ++ [.i64Store k]) ⟨.i32 base :: s, loc, mem⟩ =
      match exec valProg ⟨.i32 (base + c) :: s, loc, mem⟩ with
      | .ok st'  => step (.i64Store k) st'
      | .trap tk => .trap tk := by
    simp only [List.append_assoc, exec_append, exec_cons, exec_nil, step, evalBinOp]
    cases exec valProg ⟨.i32 (base + c) :: s, loc, mem⟩ with
    | ok st'  => exact exec_singleton (.i64Store k) st'
    | trap tk => rfl
  have hRHS :
      exec (valProg ++ [.i64Store (k + c)]) ⟨.i32 base :: s, loc, mem⟩ =
      match exec valProg ⟨.i32 base :: s, loc, mem⟩ with
      | .ok st'  => step (.i64Store (k + c)) st'
      | .trap tk => .trap tk := by
    rw [exec_append]
    cases exec valProg ⟨.i32 base :: s, loc, mem⟩ with
    | ok st'  => exact exec_singleton (.i64Store (k + c)) st'
    | trap tk => rfl
  rw [hLHS, hRHS]
  have hspec := hvp (base + c) base s loc mem
  cases hv1 : exec valProg ⟨.i32 (base + c) :: s, loc, mem⟩ <;>
  cases hv2 : exec valProg ⟨.i32 base :: s, loc, mem⟩ <;>
  simp only [hv1, hv2] at hspec ⊢
  · rename_i st1 st2
    rcases st1 with ⟨stk1, loc1, mem1⟩
    rcases st2 with ⟨stk2, loc2, mem2⟩
    cases stk1 with
    | nil => exact False.elim hspec
    | cons v1 t1 =>
      cases t1 with
      | nil => exact False.elim hspec
      | cons a1 t1' =>
        cases a1 with
        | i64 _ => exact False.elim hspec
        | i32 a1w =>
          cases stk2 with
          | nil => exact False.elim hspec
          | cons v2 t2 =>
            cases t2 with
            | nil => exact False.elim hspec
            | cons a2 t2' =>
              cases a2 with
              | i64 _ => exact False.elim hspec
              | i32 a2w =>
                rcases hspec with ⟨hvEq, ha1, ha2, htEq, hlocEq, hmemEq⟩
                subst hvEq htEq hlocEq hmemEq
                rw [ha1, ha2]
                cases v1 with
                | i64 val =>
                  simp only [step]
                  rw [storeI64Mem_fold_exact mem1 base c k val hNoWrapBase hNoWrapOff]
                | i32 _ => rfl
  all_goals first | exact False.elim hspec | exact congrArg ExecResult.trap hspec

/-- Theorem 4.5 (Unconditional Zero-Constant Folding):
    `i32.const 0; i32.add; i32.load[w] offset=k` = `i32.load[w] offset=k` with NO
    range or overflow guards required. -/
theorem const_add_zero_fold_i32Load_unconditional (w : MemWidth) (base k : Word32)
    (s : List Val) (loc : LocalEnv) (mem : LinearMem) :
    exec [.i32Const 0#32, .i32Bin .add, .i32Load w k] ⟨.i32 base :: s, loc, mem⟩ =
      exec [.i32Load w k] ⟨.i32 base :: s, loc, mem⟩ := by
  have h1 : base.toNat + (0#32 : Word32).toNat < U32_MOD := by
    simpa [U32_MOD] using base.isLt
  have h2 : k.toNat + (0#32 : Word32).toNat < U32_MOD := by
    simpa [U32_MOD] using k.isLt
  simpa using const_add_fold_i32Load_sound w base 0#32 k s loc mem h1 h2

/-- Theorem 4.6 (Chained Constant `i32.add` Folding):
    `i32.const c1; i32.add; i32.const c2; i32.add; i32.load[w] offset=k` =
    `i32.load[w] offset=(k + c1 + c2)` when neither base additions nor offset sum wraps `2^32`. -/
theorem chained_const_add_fold_i32Load_sound (w : MemWidth) (base c1 c2 k : Word32)
    (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hBase : base.toNat + c1.toNat + c2.toNat < U32_MOD)
    (hOff  : k.toNat + c1.toNat + c2.toNat < U32_MOD) :
    exec [.i32Const c1, .i32Bin .add, .i32Const c2, .i32Bin .add, .i32Load w k]
        ⟨.i32 base :: s, loc, mem⟩ =
      exec [.i32Load w (k + c1 + c2)] ⟨.i32 base :: s, loc, mem⟩ := by
  have hB1 : base.toNat + c1.toNat < U32_MOD := by omega
  have hB2 : (base + c1).toNat + c2.toNat < U32_MOD := by
    rw [u32_add_no_wrap_toNat base c1 hB1]
    exact hBase
  have hO2 : k.toNat + c2.toNat < U32_MOD := by omega
  have hO12 : (k + c2).toNat + c1.toNat < U32_MOD := by
    rw [u32_add_no_wrap_toNat k c2 hO2]
    omega
  simp only [exec_cons, exec_nil, step, evalBinOp]
  rw [loadI32Mem_fold_exact mem w (base + c1) c2 k hB2 hO2]
  rw [loadI32Mem_fold_exact mem w base c1 (k + c2) hB1 hO12]
  have hcomm : k + c2 + c1 = k + c1 + c2 := by
    rw [BitVec.add_assoc, BitVec.add_comm c2 c1, ← BitVec.add_assoc]
  rw [hcomm]

/-- Static upper-bound range invariant on an `i32` base pointer: `base.toNat <= hi`. -/
def StaticRangeBound (base : Word32) (hi : Nat) : Prop :=
  base.toNat ≤ hi

/-- Constant `i32.const b` satisfies `StaticRangeBound b b.toNat`. -/
theorem staticRangeBound_const (b : Word32) : StaticRangeBound b b.toNat :=
  Nat.le_refl _

/-- Bitwise masking `x &&& mask` satisfies `StaticRangeBound (x &&& mask) mask.toNat`. -/
theorem staticRangeBound_and_mask (x mask : Word32) :
    StaticRangeBound (x &&& mask) mask.toNat := by
  simp only [StaticRangeBound, BitVec.toNat_and]
  exact Nat.and_le_right

/-- Decidable compile-time overflow & wrap guard for folding constant `c` into `offset = k`
    given a static upper bound `hi` on the base pointer. -/
def memOffsetFoldGuard (hi : Nat) (c k : Word32) : Bool :=
  decide (hi + c.toNat < U32_MOD ∧ k.toNat + c.toNat < U32_MOD)

/-- Guarded executable rewriter for `i32.const c; i32.add; i32.load[w] offset=k`. -/
def tryFoldConstAddLoad (hi : Nat) (c k : Word32) (w : MemWidth) : List Instr :=
  if memOffsetFoldGuard hi c k then
    [.i32Load w (k + c)]
  else
    [.i32Const c, .i32Bin .add, .i32Load w k]

/-- Guarded executable rewriter for `i32.const c; i32.add; valProg; i32.store[w] offset=k`. -/
def tryFoldConstAddStore (hi : Nat) (c k : Word32) (w : MemWidth) (valProg : List Instr) :
    List Instr :=
  if memOffsetFoldGuard hi c k then
    valProg ++ [.i32Store w (k + c)]
  else
    [.i32Const c, .i32Bin .add] ++ valProg ++ [.i32Store w k]

/-- Theorem 4.7: Soundness of the guarded executable load-offset rewriter `tryFoldConstAddLoad`. -/
theorem tryFoldConstAddLoad_sound (hi : Nat) (base c k : Word32) (w : MemWidth)
    (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hbound : StaticRangeBound base hi) :
    exec (tryFoldConstAddLoad hi c k w) ⟨.i32 base :: s, loc, mem⟩ =
      exec [.i32Const c, .i32Bin .add, .i32Load w k] ⟨.i32 base :: s, loc, mem⟩ := by
  unfold tryFoldConstAddLoad
  split
  · rename_i hg
    simp only [memOffsetFoldGuard, decide_eq_true_eq] at hg
    have hB : base.toNat + c.toNat < U32_MOD := Nat.lt_of_le_of_lt (Nat.add_le_add_right hbound _) hg.1
    exact (const_add_fold_i32Load_sound w base c k s loc mem hB hg.2).symm
  · rfl

/-- Theorem 4.8: Soundness of the guarded executable store-offset rewriter `tryFoldConstAddStore`. -/
theorem tryFoldConstAddStore_sound (hi : Nat) (base c k : Word32) (w : MemWidth)
    (valProg : List Instr) (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hvp : StoreValProducer valProg)
    (hbound : StaticRangeBound base hi) :
    exec (tryFoldConstAddStore hi c k w valProg) ⟨.i32 base :: s, loc, mem⟩ =
      exec ([.i32Const c, .i32Bin .add] ++ valProg ++ [.i32Store w k]) ⟨.i32 base :: s, loc, mem⟩ := by
  unfold tryFoldConstAddStore
  split
  · rename_i hg
    simp only [memOffsetFoldGuard, decide_eq_true_eq] at hg
    have hB : base.toNat + c.toNat < U32_MOD := Nat.lt_of_le_of_lt (Nat.add_le_add_right hbound _) hg.1
    exact (const_add_fold_i32Store_sound w valProg base c k s loc mem hvp hB hg.2).symm
  · rfl


/-! ============================================================================
    Part 5: Master Combined Pipeline Soundness Theorem
    ============================================================================ -/

/-- Combined optimization pipeline: `optTeePass` followed by `optSingleUseForwardPass`. -/
def optWasmStackPipeline (isLiveOut : Nat → Bool) (prog : List Instr) : List Instr :=
  optSingleUseForwardPass isLiveOut (optTeePass prog)

/-- Master Combined Soundness Theorem (`wasm_stack_tee_mem_offset_master_sound`):
    Establishes end-to-end soundness of all three Wasm optimizations in one theorem:
    1. `optWasmStackPipeline` (`local.set; local.get -> local.tee` + single-use stack
       forwarding) preserves exact stack, linear memory, traps, and all live locals;
    2. Guarded constant `i32.add` folding into `i32.load` (`tryFoldConstAddLoad`)
       preserves exact loaded values and out-of-bounds traps;
    3. Guarded constant `i32.add` folding into `i32.store` (`tryFoldConstAddStore`)
       preserves exact updated linear memory and out-of-bounds traps. -/
theorem wasm_stack_tee_mem_offset_master_sound
    (isLiveOut : Nat → Bool) (prog : List Instr) (st : WasmState)
    (hwf : StackNonEmptyAtElision isLiveOut (optTeePass prog) st)
    (hi : Nat) (base c k : Word32) (w : MemWidth) (valProg : List Instr)
    (s : List Val) (loc : LocalEnv) (mem : LinearMem)
    (hvp : StoreValProducer valProg)
    (hbound : StaticRangeBound base hi) :
    ResEqOnLive (fun j => isLiveOut j = true)
      (exec (optWasmStackPipeline isLiveOut prog) st)
      (exec prog st) ∧
    exec (tryFoldConstAddLoad hi c k w) ⟨.i32 base :: s, loc, mem⟩ =
      exec [.i32Const c, .i32Bin .add, .i32Load w k] ⟨.i32 base :: s, loc, mem⟩ ∧
    exec (tryFoldConstAddStore hi c k w valProg) ⟨.i32 base :: s, loc, mem⟩ =
      exec ([.i32Const c, .i32Bin .add] ++ valProg ++ [.i32Store w k]) ⟨.i32 base :: s, loc, mem⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold optWasmStackPipeline
    have h1 := optSingleUseForwardPass_sound isLiveOut (optTeePass prog) st hwf
    have h2 := optTeePass_sound prog st
    rw [h2] at h1
    exact h1
  · exact tryFoldConstAddLoad_sound hi base c k w s loc mem hbound
  · exact tryFoldConstAddStore_sound hi base c k w valProg s loc mem hvp hbound


/-! ============================================================================
    Part 6: Explicit Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper zeroed linear memory of a given byte size. -/
def zeroMem (sz : Nat) : LinearMem :=
  { size := sz, bytes := fun _ => 0 }

/-- Helper zeroed local environment. -/
def zeroLocals : LocalEnv :=
  fun _ => .i32 0#32

/-- Negative Control 1: `local.set x; local.get y` with `x ≠ y` is NOT equivalent
    to `local.tee x` (the stack top receives `locals[y]`, not the written value). -/
theorem neg_ctrl_set_get_mismatch_not_tee :
    ¬ (∀ (x y : Nat) (st : WasmState),
        exec [.localSet x, .localGet y] st = exec [.localTee x] st) := by
  intro h
  have hspec := h 0 1 ⟨[.i32 42#32], zeroLocals, zeroMem 0⟩
  simp [exec, step, zeroLocals, LocalEnv.set] at hspec

/-- Negative Control 2: Eliding `local.set x; local.get x` when `x` IS live after the use
    breaks observational equivalence (`locals[x]` retains its stale value). -/
theorem neg_ctrl_single_use_forward_live_local_unsound :
    ¬ (∀ (x : Nat) (st : WasmState),
        ResEqOnLive (fun j => j = x)
          (exec [.localSet x, .localGet x] st)
          (exec [] st)) := by
  intro h
  have hspec := h 0 ⟨[.i32 99#32], zeroLocals, zeroMem 0⟩
  simp [exec, step, ResEqOnLive, EqOnLive, zeroLocals, LocalEnv.set] at hspec

/-- Negative Control 3: Eliding `local.tee x` when `x` IS live after the use
    breaks observational equivalence. -/
theorem neg_ctrl_tee_elision_live_local_unsound :
    ¬ (∀ (x : Nat) (st : WasmState),
        ResEqOnLive (fun j => j = x)
          (exec [.localTee x] st)
          (exec [] st)) := by
  intro h
  have hspec := h 0 ⟨[.i32 77#32], zeroLocals, zeroMem 0⟩
  simp [exec, step, ResEqOnLive, EqOnLive, zeroLocals, LocalEnv.set] at hspec

/-- Negative Control 4: Deferred single-use forwarding across `mid` that WRITES `x`
    is unsound (the original `local.get x` observes the value written by `mid`, not `v`). -/
theorem neg_ctrl_deferred_forward_mid_writes_x_unsound :
    ¬ ResEqOnLive (fun j => j ≠ 0)
        (exec ([.localSet 0] ++ [.i32Const 5#32, .localSet 0] ++ [.localGet 0])
          ⟨[.i32 10#32], zeroLocals, zeroMem 0⟩)
        (exec [.i32Const 5#32, .localSet 0]
          ⟨[.i32 10#32], zeroLocals, zeroMem 0⟩) := by
  intro h
  simp [exec, step, ResEqOnLive, EqOnLive, zeroLocals, LocalEnv.set] at h

/-- Negative Control 5: Deferred single-use forwarding across `mid` that READS `x`
    is unsound (`mid` reads the newly stored `v` in the unoptimized program, but reads
    the stale `locals[x]` when `local.set x` is elided). -/
theorem neg_ctrl_deferred_forward_mid_reads_x_unsound :
    ¬ ResEqOnLive (fun j => j = 1)
        (exec ([.localSet 0] ++ [.localGet 0, .localSet 1] ++ [.localGet 0])
          ⟨[.i32 10#32], zeroLocals, zeroMem 0⟩)
        (exec [.localGet 0, .localSet 1]
          ⟨[.i32 10#32], zeroLocals, zeroMem 0⟩) := by
  intro h
  simp [exec, step, ResEqOnLive, EqOnLive, zeroLocals, LocalEnv.set] at h

/-- Negative Control 6: Commutative single-use stack forwarding applied to non-commutative
    `i32.sub` swaps operands (`v - w` vs `w - v`) and produces the wrong result. -/
theorem neg_ctrl_commutative_forward_noncomm_sub_unsound :
    ¬ ResEqOnLive (fun j => j ≠ 0)
        (exec ([.localSet 0] ++ [.i32Const 3#32] ++ [.localGet 0, .i32Bin .sub])
          ⟨[.i32 10#32], zeroLocals, zeroMem 0⟩)
        (exec ([.i32Const 3#32] ++ [.i32Bin .sub])
          ⟨[.i32 10#32], zeroLocals, zeroMem 0⟩) := by
  intro h
  simp [exec, step, evalBinOp, ResEqOnLive, EqOnLive, zeroLocals, LocalEnv.set] at h

/-- Negative Control 7 (`i32.add` 32-Bit Unsigned Wrap Trap Mismatch!):
    At `base = 0xFFFFFFFC` (`2^32 - 4`) and `c = 4`, `k = 0`, in a 64-byte linear memory:
    - Unoptimized `i32.const 4; i32.add; i32.load offset=0` wraps `(2^32 - 4 + 4) mod 2^32 = 0`
      and SUCCEEDS with `ea = 0`!
    - Folded `i32.load offset=4` computes unbounded `ea = 2^32 - 4 + 4 = 2^32 > 64` and TRAPS!
    Proves strict necessity of the `base.toNat + c.toNat < 2^32` wrap guard. -/
theorem neg_ctrl_mem_offset_fold_i32_add_wrap_trap_mismatch :
    exec [.i32Const 4#32, .i32Bin .add, .i32Load .w4 0#32]
        ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ ≠
      exec [.i32Load .w4 (0#32 + 4#32)]
        ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ := by
  intro h
  have h1 : exec [.i32Const 4#32, .i32Bin .add, .i32Load .w4 0#32]
      ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ =
      .ok ⟨[.i32 0#32], zeroLocals, zeroMem 64⟩ := rfl
  have h2 : exec [.i32Load .w4 (0#32 + 4#32)]
      ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ =
      .trap .memOob := rfl
  rw [h1, h2] at h
  cases h

/-- Negative Control 8 (Two's-Complement Negative Immediate Wrap Trap Mismatch!):
    At `base = 8`, `c = 0xFFFFFFFC` (`-4` in `i32`), `k = 0`, in a 64-byte memory:
    - Unoptimized `i32.const -4; i32.add; i32.load offset=0` wraps to `ea = 4` and SUCCEEDS!
    - Folded `i32.load offset=0xFFFFFFFC` computes unbounded `ea = 8 + (2^32 - 4) = 2^32 + 4`
      and TRAPS with `memOob`! -/
theorem neg_ctrl_mem_offset_fold_negative_imm_wrap_unsound :
    exec [.i32Const 0xFFFFFFFC#32, .i32Bin .add, .i32Load .w4 0#32]
        ⟨[.i32 8#32], zeroLocals, zeroMem 64⟩ ≠
      exec [.i32Load .w4 (0#32 + 0xFFFFFFFC#32)]
        ⟨[.i32 8#32], zeroLocals, zeroMem 64⟩ := by
  intro h
  have h1 : exec [.i32Const 0xFFFFFFFC#32, .i32Bin .add, .i32Load .w4 0#32]
      ⟨[.i32 8#32], zeroLocals, zeroMem 64⟩ =
      .ok ⟨[.i32 0#32], zeroLocals, zeroMem 64⟩ := rfl
  have h2 : exec [.i32Load .w4 (0#32 + 0xFFFFFFFC#32)]
      ⟨[.i32 8#32], zeroLocals, zeroMem 64⟩ =
      .trap .memOob := rfl
  rw [h1, h2] at h
  cases h

/-- Negative Control 9 (Static `u32` Offset Overflow Trap Suppression!):
    At `base = 0`, `c = 16`, `k = 0xFFFFFFF8` (`2^32 - 8`), in a 64-byte memory:
    - `base + c = 16` does NOT wrap, so unoptimized `ea = 16 + (2^32 - 8) = 2^32 + 8` TRAPS!
    - Wrapping `k + c = (2^32 - 8 + 16) mod 2^32 = 8` computes `ea = 0 + 8 = 8 <= 60` and SUCCEEDS!
    Proves strict necessity of the `k.toNat + c.toNat < 2^32` offset-overflow guard even when
    `base + c` does NOT wrap! -/
theorem neg_ctrl_mem_offset_fold_u32_offset_overflow_unsound :
    exec [.i32Const 16#32, .i32Bin .add, .i32Load .w4 0xFFFFFFF8#32]
        ⟨[.i32 0#32], zeroLocals, zeroMem 64⟩ ≠
      exec [.i32Load .w4 (0xFFFFFFF8#32 + 16#32)]
        ⟨[.i32 0#32], zeroLocals, zeroMem 64⟩ := by
  intro h
  have h1 : exec [.i32Const 16#32, .i32Bin .add, .i32Load .w4 0xFFFFFFF8#32]
      ⟨[.i32 0#32], zeroLocals, zeroMem 64⟩ =
      .trap .memOob := rfl
  have h2 : exec [.i32Load .w4 (0xFFFFFFF8#32 + 16#32)]
      ⟨[.i32 0#32], zeroLocals, zeroMem 64⟩ =
      .ok ⟨[.i32 0#32], zeroLocals, zeroMem 64⟩ := rfl
  rw [h1, h2] at h
  cases h

/-- Negative Control 10 (`i32.store` Wrap Trap Mismatch!):
    At `base = 0xFFFFFFFC`, `c = 4`, `k = 0`, `val = 99`, in a 64-byte memory:
    - Unoptimized `i32.const 4; i32.add; i32.const 99; i32.store offset=0` wraps to `ea = 0`
      and SUCCEEDS!
    - Folded `i32.const 99; i32.store offset=4` computes `ea = 2^32` and TRAPS with `memOob`! -/
theorem neg_ctrl_mem_offset_fold_store_wrap_unsound :
    exec [.i32Const 4#32, .i32Bin .add, .i32Const 99#32, .i32Store .w4 0#32]
        ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ ≠
      exec [.i32Const 99#32, .i32Store .w4 (0#32 + 4#32)]
        ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ := by
  intro h
  have h1 : exec [.i32Const 4#32, .i32Bin .add, .i32Const 99#32, .i32Store .w4 0#32]
      ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ =
      .ok ⟨[], zeroLocals, writeBytesLE (zeroMem 64) 0 99 4⟩ := rfl
  have h2 : exec [.i32Const 99#32, .i32Store .w4 (0#32 + 4#32)]
      ⟨[.i32 0xFFFFFFFC#32], zeroLocals, zeroMem 64⟩ =
      .trap .memOob := rfl
  rw [h1, h2] at h
  cases h

/-- Negative Control 11 (Exact Byte-Width Bounds Tightness):
    For a 4-byte load (`w4`) in a 64-byte memory:
    `ea = 60` (`60 + 4 = 64 <= 64`) succeeds, while `ea = 61` (`61 + 4 = 65 > 64`) traps. -/
theorem neg_ctrl_mem_width_boundary_tight :
    loadI32Mem (zeroMem 64) .w4 60#32 0#32 = some 0#32 ∧
    loadI32Mem (zeroMem 64) .w4 61#32 0#32 = none := by
  constructor <;> rfl


/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`rfl`) &
            Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Witness 1: `optTeePass` rewrites `local.set 0; local.get 0` to `local.tee 0`
    and `local.tee 1; drop` to `local.set 1`. -/
theorem witness_optTeePass_rewrite :
    optTeePass [.i32Const 7#32, .localSet 0, .localGet 0, .localTee 1, .drop] =
      [.i32Const 7#32, .localTee 0, .localSet 1] := rfl

/-- Witness 2: `optSingleUseForwardPass` elides dead single-use `local.set 2; local.get 2`. -/
theorem witness_optSingleUseForwardPass_elide :
    optSingleUseForwardPass (fun j => j == 0)
      [.i32Const 12#32, .localSet 2, .localGet 2, .localSet 0] =
      [.i32Const 12#32, .localSet 0] := rfl

/-- Witness 3: `tryFoldConstAddLoad` folds when `hi + c < 2^32` and `k + c < 2^32`,
    and refuses to fold when either guard fails. -/
theorem witness_tryFoldConstAddLoad_guarded :
    tryFoldConstAddLoad 65536 16#32 8#32 .w4 = [.i32Load .w4 24#32] ∧
    tryFoldConstAddLoad 0xFFFFFFFC 16#32 8#32 .w4 = [.i32Const 16#32, .i32Bin .add, .i32Load .w4 8#32] ∧
    tryFoldConstAddLoad 65536 16#32 0xFFFFFFF8#32 .w4 =
      [.i32Const 16#32, .i32Bin .add, .i32Load .w4 0xFFFFFFF8#32] :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 4: `isStackNeutralNoTouch` accepts a non-interfering `local.set 1` sequence. -/
theorem witness_stack_neutral_no_touch :
    isStackNeutralNoTouch 0 [.nop, .i32Const 5#32, .localSet 1] = true := rfl

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.local_set_get_eq_local_tee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.local_set_get_eq_local_tee

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.optTeePass_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.optTeePass_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.single_use_set_get_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.single_use_set_get_elision_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.deferred_single_use_forward_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.deferred_single_use_forward_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.commutative_single_use_forward_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.commutative_single_use_forward_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.optSingleUseForwardPass_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.optSingleUseForwardPass_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.const_add_fold_i32Load_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.const_add_fold_i32Load_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.const_add_fold_i32Store_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.const_add_fold_i32Store_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.chained_const_add_fold_i32Load_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.chained_const_add_fold_i32Load_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.wasm_stack_tee_mem_offset_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.wasm_stack_tee_mem_offset_master_sound

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.neg_ctrl_mem_offset_fold_i32_add_wrap_trap_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.neg_ctrl_mem_offset_fold_i32_add_wrap_trap_mismatch

/-- info: 'ZedVerify.WasmStackTeeMemOffsetSound.neg_ctrl_mem_offset_fold_u32_offset_overflow_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmStackTeeMemOffsetSound.neg_ctrl_mem_offset_fold_u32_offset_overflow_unsound

end ZedVerify.WasmStackTeeMemOffsetSound
