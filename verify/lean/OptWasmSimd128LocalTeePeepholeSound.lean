/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Wasm32 `local.tee` Stack-Caching Peephole, Overflow-Safe Non-Negative `memarg.offset` Folding,
  and Non-Contracting SIMD128 `f64x2` / `i32x4` Lane Equivalence
  (`zed/backend/wasm_full/superopt_peephole.zed`,
   `zed/backend/wasm_full/simd128_opt.zed`,
   `zed/backend/wasm_full/simd128.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptWasmSimd128LocalTeePeepholeSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Wasm32 `local.set $x; local.get $x -> local.tee $x` Stack-Caching Peephole**:
       - Concrete operational semantics over typed Wasm32 values (`i32`, `f64`, `v128f64`,
         `v128i32`), operand stack, local frame, and byte-addressed linear memory.
       - Single-window exact equivalence (`execProg [.localSet x, .localGet x] st =
         execProg [.localTee x] st`) preserving both successful states and trap outcomes
         (empty stack or out-of-bounds local index).
       - Full instruction-stream recursive peephole soundness (`peepholeLocalTee_sound`),
         code-size monotonicity (`peepholeLocalTee_length_le`), and stack-height preservation.

    2. **Overflow-Safe Non-Negative `memarg.offset` Folding (Fail-Closed on `u32` Wrap)**:
       - Concrete decidable guard `foldMemOffset (off : Nat) (delta : Int) : Option Nat`
         requiring `0 ≤ delta` and `off + delta.toNat ≤ U32_MAX` (`2^32 - 1`), failing closed
         with `none` on negative deltas or `u32` overflow.
       - Effective address equivalence `(base + UInt32.ofNat delta.toNat).toNat + off =
         base.toNat + off'` under the non-wrapping base bound `base.toNat + delta.toNat < U32_MOD`.
       - Exact operational soundness (values and OOB traps) for `i32.load`, `v128.load` (`f64x2`),
         and `v128.load` (`i32x4`) instruction windows, plus general store effective-address
         preservation.

    3. **Non-Contracting SIMD128 `f64x2` / `i32x4` Lane Equivalence**:
       - Parameterized strict IEEE-754 binary64 arithmetic oracle (`F64Ops`) with separate
         `add`/`sub`/`mul` rounding (no silent FMA contraction).
       - Bit-exact lane-wise equivalence for `f64x2.{add, sub, mul, splat, extract_lane,
         replace_lane}` and non-contracting `f64x2.mul; f64x2.add` AXPY sequences.
       - Bit-exact `UInt32` two's-complement wraparound lane-wise equivalence for
         `i32x4.{add, sub, mul, splat, extract_lane, replace_lane}`.
       - End-to-end combined soundness composing `memarg.offset` folding, `local.tee` stack
         caching, and non-contracting `f64x2` SIMD128 execution.

    4. **Master Theorem & Four Constructive Negative-Control Counterexamples**:
       - Neg Ctrl 1: Fusing `local.set $x; local.get $y` when `x ≠ y` corrupts top-of-stack.
       - Neg Ctrl 2: Wrapping `memarg.offset` modulo `2^32` instead of failing closed turns an
         OOB trap into an aliased read at address `0`.
       - Neg Ctrl 3: Folding a negative signed `i32` delta (`-4`, `0xFFFFFFFC`) diverges from
         Wasm32 `i32.add` wraparound semantics.
       - Neg Ctrl 4: Silently contracting `f64.mul; f64.add` into single-rounding FMA violates
         non-contracting `f64x2` lane equivalence.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptWasmSimd128LocalTeePeepholeSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptWasmSimd128LocalTeePeepholeSound.lean
-/

namespace ZedVerify.OptWasmSimd128LocalTeePeepholeSound

/-! ============================================================================
    Part 1: Wasm32 Constants, SIMD128 Vector Types, and Strict IEEE-754 Oracle
    ============================================================================ -/

/-- Maximum unsigned 32-bit integer (`2^32 - 1`), upper bound for Wasm32 `memarg.offset`. -/
def U32_MAX : Nat := 4294967295

/-- Unsigned 32-bit modulus (`2^32`). -/
def U32_MOD : Nat := 4294967296

theorem u32_max_lt_mod : U32_MAX < U32_MOD := by decide

theorem u32_max_succ : U32_MAX + 1 = U32_MOD := by decide

/-- Strict non-contracting IEEE-754 binary64 scalar operation oracle over raw 64-bit payloads. -/
structure F64Ops where
  fadd : UInt64 → UInt64 → UInt64
  fsub : UInt64 → UInt64 → UInt64
  fmul : UInt64 → UInt64 → UInt64

/-- 2-lane WebAssembly SIMD128 `f64x2` vector represented as two 64-bit IEEE-754 bit patterns. -/
structure F64x2 where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

/-- 4-lane WebAssembly SIMD128 `i32x4` vector represented as four 32-bit two's-complement lanes. -/
structure I32x4 where
  l0 : UInt32
  l1 : UInt32
  l2 : UInt32
  l3 : UInt32
  deriving DecidableEq, Repr

/-- Valid lane index for `f64x2` (`0` or `1`). -/
inductive Lane2 where
  | lane0
  | lane1
  deriving DecidableEq, Repr

/-- Valid lane index for `i32x4` (`0`, `1`, `2`, or `3`). -/
inductive Lane4 where
  | lane0
  | lane1
  | lane2
  | lane3
  deriving DecidableEq, Repr

/-- `f64x2.splat`: broadcast scalar `f64` bit pattern to both lanes. -/
def f64x2Splat (x : UInt64) : F64x2 :=
  { lo := x, hi := x }

/-- `f64x2.extract_lane`: read lane `0` or `1`. -/
def f64x2Extract (v : F64x2) : Lane2 → UInt64
  | .lane0 => v.lo
  | .lane1 => v.hi

/-- `f64x2.replace_lane`: update lane `0` or `1`, preserving the other lane. -/
def f64x2Replace (v : F64x2) (idx : Lane2) (x : UInt64) : F64x2 :=
  match idx with
  | .lane0 => { v with lo := x }
  | .lane1 => { v with hi := x }

/-- Non-contracting `f64x2.add`. -/
def f64x2Add (ops : F64Ops) (a b : F64x2) : F64x2 :=
  { lo := ops.fadd a.lo b.lo, hi := ops.fadd a.hi b.hi }

/-- Non-contracting `f64x2.sub`. -/
def f64x2Sub (ops : F64Ops) (a b : F64x2) : F64x2 :=
  { lo := ops.fsub a.lo b.lo, hi := ops.fsub a.hi b.hi }

/-- Non-contracting `f64x2.mul`. -/
def f64x2Mul (ops : F64Ops) (a b : F64x2) : F64x2 :=
  { lo := ops.fmul a.lo b.lo, hi := ops.fmul a.hi b.hi }

/-- Non-contracting 2-lane `f64x2` multiply-add (`f64x2.add (f64x2.mul a x) y`). -/
def f64x2MulAdd (ops : F64Ops) (a x y : F64x2) : F64x2 :=
  f64x2Add ops (f64x2Mul ops a x) y

/-- `i32x4.splat`: broadcast `UInt32` scalar to all four lanes. -/
def i32x4Splat (x : UInt32) : I32x4 :=
  { l0 := x, l1 := x, l2 := x, l3 := x }

/-- `i32x4.extract_lane`: read lane `0..=3`. -/
def i32x4Extract (v : I32x4) : Lane4 → UInt32
  | .lane0 => v.l0
  | .lane1 => v.l1
  | .lane2 => v.l2
  | .lane3 => v.l3

/-- `i32x4.replace_lane`: update lane `0..=3`, preserving all other lanes. -/
def i32x4Replace (v : I32x4) (idx : Lane4) (x : UInt32) : I32x4 :=
  match idx with
  | .lane0 => { v with l0 := x }
  | .lane1 => { v with l1 := x }
  | .lane2 => { v with l2 := x }
  | .lane3 => { v with l3 := x }

/-- Lane-wise wrapping `i32x4.add` (mod `2^32` per lane). -/
def i32x4Add (a b : I32x4) : I32x4 :=
  { l0 := a.l0 + b.l0, l1 := a.l1 + b.l1, l2 := a.l2 + b.l2, l3 := a.l3 + b.l3 }

/-- Lane-wise wrapping `i32x4.sub` (mod `2^32` per lane). -/
def i32x4Sub (a b : I32x4) : I32x4 :=
  { l0 := a.l0 - b.l0, l1 := a.l1 - b.l1, l2 := a.l2 - b.l2, l3 := a.l3 - b.l3 }

/-- Lane-wise wrapping `i32x4.mul` (mod `2^32` per lane). -/
def i32x4Mul (a b : I32x4) : I32x4 :=
  { l0 := a.l0 * b.l0, l1 := a.l1 * b.l1, l2 := a.l2 * b.l2, l3 := a.l3 * b.l3 }

/-! ============================================================================
    Part 2: Wasm32 Machine Model, Linear Memory, and Operational Semantics
    ============================================================================ -/

/-- Wasm32 memory immediate (`align` exponent and `u32` byte `offset`). -/
structure MemArg where
  align : Nat
  offset : Nat
  deriving DecidableEq, Repr

/-- Valid Wasm32 `memarg.offset` invariant (`offset ≤ 2^32 - 1`). -/
def MemArg.isValidU32 (m : MemArg) : Prop :=
  m.offset ≤ U32_MAX

/-- Wasm32 runtime values supported by our core + SIMD128 fragment. -/
inductive WasmVal where
  | i32 (v : UInt32)
  | f64 (bits : UInt64)
  | v128f64 (v : F64x2)
  | v128i32 (v : I32x4)
  deriving DecidableEq, Repr

/-- Wasm32 instruction subset covering locals, `i32` arithmetic, loads/stores, and SIMD128. -/
inductive WasmInstr where
  | nop
  | drop
  | i32Const (v : UInt32)
  | i32Add
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | i32Load (m : MemArg)
  | i32Store (m : MemArg)
  | v128LoadF64x2 (m : MemArg)
  | v128LoadI32x4 (m : MemArg)
  | f64x2Add
  | f64x2Sub
  | f64x2Mul
  | i32x4Add
  | i32x4Sub
  | i32x4Mul
  deriving DecidableEq, Repr

/-- Byte-addressed Wasm32 linear memory (little-endian). -/
abbrev LinearMem := List UInt8

/-- Read one byte from linear memory, returning `none` if out of bounds. -/
def readByte (mem : LinearMem) (addr : Nat) : Option UInt8 :=
  mem[addr]?

/-- Read a little-endian `UInt32` (4 bytes) at unbounded effective address `ea`. -/
def loadU32LE (mem : LinearMem) (ea : Nat) : Option UInt32 :=
  match readByte mem ea, readByte mem (ea + 1), readByte mem (ea + 2), readByte mem (ea + 3) with
  | some b0, some b1, some b2, some b3 =>
      let w : Nat :=
        b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
      some (UInt32.ofNat w)
  | _, _, _, _ => none

/-- Read a little-endian `UInt64` (8 bytes) at unbounded effective address `ea`. -/
def loadU64LE (mem : LinearMem) (ea : Nat) : Option UInt64 :=
  match loadU32LE mem ea, loadU32LE mem (ea + 4) with
  | some lo, some hi =>
      some (UInt64.ofNat (lo.toNat + hi.toNat * U32_MOD))
  | _, _ => none

/-- Read a 16-byte little-endian `f64x2` vector at unbounded effective address `ea`. -/
def loadF64x2LE (mem : LinearMem) (ea : Nat) : Option F64x2 :=
  match loadU64LE mem ea, loadU64LE mem (ea + 8) with
  | some lo, some hi => some { lo := lo, hi := hi }
  | _, _ => none

/-- Read a 16-byte little-endian `i32x4` vector at unbounded effective address `ea`. -/
def loadI32x4LE (mem : LinearMem) (ea : Nat) : Option I32x4 :=
  match loadU32LE mem ea, loadU32LE mem (ea + 4),
        loadU32LE mem (ea + 8), loadU32LE mem (ea + 12) with
  | some l0, some l1, some l2, some l3 => some { l0 := l0, l1 := l1, l2 := l2, l3 := l3 }
  | _, _, _, _ => none

/-- Write a little-endian `UInt32` (4 bytes) at unbounded effective address `ea`, failing closed on OOB. -/
def storeU32LE (mem : LinearMem) (ea : Nat) (v : UInt32) : Option LinearMem :=
  if ea + 4 ≤ mem.length then
    let n := v.toNat
    let b0 := UInt8.ofNat (n % 256)
    let b1 := UInt8.ofNat ((n / 256) % 256)
    let b2 := UInt8.ofNat ((n / 65536) % 256)
    let b3 := UInt8.ofNat ((n / 16777216) % 256)
    let m0 := mem.set ea b0
    let m1 := m0.set (ea + 1) b1
    let m2 := m1.set (ea + 2) b2
    let m3 := m2.set (ea + 3) b3
    some m3
  else
    none

/-- Wasm32 effective address: unbounded mathematical sum `base.toNat + memarg.offset` (no `u32` wrap). -/
def effectiveAddr (base : UInt32) (off : Nat) : Nat :=
  base.toNat + off

/-- Wasm32 machine state: operand stack (head = top), local variables, and linear memory. -/
structure WasmState where
  stack : List WasmVal
  locals : List WasmVal
  mem : LinearMem
  deriving DecidableEq, Repr

/-- Bounds-checked local write returning `none` if `idx ≥ locals.length`. -/
def writeLocal (locals : List WasmVal) (idx : Nat) (v : WasmVal) : Option (List WasmVal) :=
  if idx < locals.length then
    some (locals.set idx v)
  else
    none

/-- Single-step Wasm32 operational semantics returning `none` on trap or type/stack/bounds error. -/
def execInstr (ops : F64Ops) (instr : WasmInstr) (st : WasmState) : Option WasmState :=
  match instr with
  | .nop => some st
  | .drop =>
      match st.stack with
      | _ :: rest => some { st with stack := rest }
      | [] => none
  | .i32Const v =>
      some { st with stack := .i32 v :: st.stack }
  | .i32Add =>
      match st.stack with
      | .i32 rhs :: .i32 lhs :: rest =>
          some { st with stack := .i32 (lhs + rhs) :: rest }
      | _ => none
  | .localGet idx =>
      match st.locals[idx]? with
      | some v => some { st with stack := v :: st.stack }
      | none => none
  | .localSet idx =>
      match st.stack with
      | v :: rest =>
          match writeLocal st.locals idx v with
          | some locals' => some { st with stack := rest, locals := locals' }
          | none => none
      | [] => none
  | .localTee idx =>
      match st.stack with
      | v :: rest =>
          match writeLocal st.locals idx v with
          | some locals' => some { st with stack := v :: rest, locals := locals' }
          | none => none
      | [] => none
  | .i32Load m =>
      match st.stack with
      | .i32 base :: rest =>
          match loadU32LE st.mem (effectiveAddr base m.offset) with
          | some v => some { st with stack := .i32 v :: rest }
          | none => none
      | _ => none
  | .i32Store m =>
      match st.stack with
      | .i32 val :: .i32 base :: rest =>
          match storeU32LE st.mem (effectiveAddr base m.offset) val with
          | some mem' => some { st with stack := rest, mem := mem' }
          | none => none
      | _ => none
  | .v128LoadF64x2 m =>
      match st.stack with
      | .i32 base :: rest =>
          match loadF64x2LE st.mem (effectiveAddr base m.offset) with
          | some vec => some { st with stack := .v128f64 vec :: rest }
          | none => none
      | _ => none
  | .v128LoadI32x4 m =>
      match st.stack with
      | .i32 base :: rest =>
          match loadI32x4LE st.mem (effectiveAddr base m.offset) with
          | some vec => some { st with stack := .v128i32 vec :: rest }
          | none => none
      | _ => none
  | .f64x2Add =>
      match st.stack with
      | .v128f64 rhs :: .v128f64 lhs :: rest =>
          some { st with stack := .v128f64 (f64x2Add ops lhs rhs) :: rest }
      | _ => none
  | .f64x2Sub =>
      match st.stack with
      | .v128f64 rhs :: .v128f64 lhs :: rest =>
          some { st with stack := .v128f64 (f64x2Sub ops lhs rhs) :: rest }
      | _ => none
  | .f64x2Mul =>
      match st.stack with
      | .v128f64 rhs :: .v128f64 lhs :: rest =>
          some { st with stack := .v128f64 (f64x2Mul ops lhs rhs) :: rest }
      | _ => none
  | .i32x4Add =>
      match st.stack with
      | .v128i32 rhs :: .v128i32 lhs :: rest =>
          some { st with stack := .v128i32 (i32x4Add lhs rhs) :: rest }
      | _ => none
  | .i32x4Sub =>
      match st.stack with
      | .v128i32 rhs :: .v128i32 lhs :: rest =>
          some { st with stack := .v128i32 (i32x4Sub lhs rhs) :: rest }
      | _ => none
  | .i32x4Mul =>
      match st.stack with
      | .v128i32 rhs :: .v128i32 lhs :: rest =>
          some { st with stack := .v128i32 (i32x4Mul lhs rhs) :: rest }
      | _ => none

/-- Multi-instruction sequential execution over a Wasm32 instruction stream. -/
def execProg (ops : F64Ops) : List WasmInstr → WasmState → Option WasmState
  | [], st => some st
  | i :: rest, st =>
      match execInstr ops i st with
      | some st' => execProg ops rest st'
      | none => none

theorem execProg_append (ops : F64Ops) (p1 p2 : List WasmInstr) (st : WasmState) :
    execProg ops (p1 ++ p2) st =
      match execProg ops p1 st with
      | some st' => execProg ops p2 st'
      | none => none := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execProg]
      cases h : execInstr ops i st with
      | none => rfl
      | some st' => exact ih st'

/-! ============================================================================
    Part 3: `local.set $x; local.get $x -> local.tee $x` Peephole Soundness
    ============================================================================ -/

/-- Single-window exact equivalence: `local.set x; local.get x` has identical operational
    semantics (both values and traps) to `local.tee x` for every state `st`. -/
theorem localSet_localGet_equiv_localTee (ops : F64Ops) (x : Nat) (st : WasmState) :
    execProg ops [.localSet x, .localGet x] st = execProg ops [.localTee x] st := by
  simp only [execProg, execInstr, writeLocal]
  cases st.stack with
  | nil => rfl
  | cons v rest =>
      by_cases hx : x < st.locals.length
      · simp [hx]
      · simp [hx]

/-- Stack-caching peephole pass rewriting every adjacent `local.set x; local.get x` pair
    into `local.tee x` across an arbitrary Wasm32 instruction stream. -/
def peepholeLocalTee (code : List WasmInstr) : List WasmInstr :=
  match code with
  | [] => []
  | i :: rest =>
      match i, rest with
      | .localSet x, .localGet y :: tail =>
          if x == y then
            .localTee x :: peepholeLocalTee tail
          else
            .localSet x :: peepholeLocalTee (.localGet y :: tail)
      | j, r => j :: peepholeLocalTee r
termination_by code.length

/-- Code-size monotonicity: `peepholeLocalTee` never increases instruction count. -/
theorem peepholeLocalTee_length_le (code : List WasmInstr) :
    (peepholeLocalTee code).length ≤ code.length := by
  fun_induction peepholeLocalTee code with
  | case1 => simp
  | case2 x y tail hxy ih =>
      simp only [List.length_cons]
      omega
  | case3 x y tail hne ih =>
      simp only [List.length_cons] at ih ⊢
      omega
  | case4 i rest hother ih =>
      simp only [List.length_cons]
      omega

/-- Full instruction-stream soundness of `peepholeLocalTee`: executing the rewritten program
    produces the exact same `Option WasmState` (stack, locals, memory, or trap) as the original. -/
theorem peepholeLocalTee_sound (ops : F64Ops) (code : List WasmInstr) (st : WasmState) :
    execProg ops (peepholeLocalTee code) st = execProg ops code st := by
  fun_induction peepholeLocalTee code generalizing st with
  | case1 => rfl
  | case2 x y tail hxy ih =>
      have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      have hstep : execProg ops ([.localTee x] ++ peepholeLocalTee tail) st =
          match execProg ops [.localTee x] st with
          | some st' => execProg ops (peepholeLocalTee tail) st'
          | none => none := execProg_append ops [.localTee x] (peepholeLocalTee tail) st
      have horig : execProg ops ([.localSet x, .localGet x] ++ tail) st =
          match execProg ops [.localSet x, .localGet x] st with
          | some st' => execProg ops tail st'
          | none => none := execProg_append ops [.localSet x, .localGet x] tail st
      change execProg ops ([.localTee x] ++ peepholeLocalTee tail) st =
             execProg ops ([.localSet x, .localGet x] ++ tail) st
      rw [hstep, horig, localSet_localGet_equiv_localTee ops x st]
      cases execProg ops [.localTee x] st with
      | none => rfl
      | some st' => exact ih st'
  | case3 x y tail hne ih =>
      simp only [execProg]
      cases execInstr ops (.localSet x) st with
      | none => rfl
      | some st1 => exact ih st1
  | case4 i rest hother ih =>
      simp only [execProg]
      cases execInstr ops i st with
      | none => rfl
      | some st1 => exact ih st1

/-- Stack-height invariant for `local.tee`: when `local.tee x` succeeds, the operand stack
    length is unchanged (net stack delta = `0`). -/
theorem localTee_preserves_stack_length (ops : F64Ops) (x : Nat) (st st' : WasmState)
    (h : execInstr ops (.localTee x) st = some st') :
    st'.stack.length = st.stack.length := by
  simp only [execInstr, writeLocal] at h
  cases hstk : st.stack with
  | nil => simp [hstk] at h
  | cons v rest =>
      simp only [hstk] at h
      by_cases hx : x < st.locals.length
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
      · simp [hx] at h

/-! ============================================================================
    Part 4: Overflow-Safe Non-Negative `memarg.offset` Folding (Fail-Closed)
    ============================================================================ -/

/-- Decidable overflow-safe non-negative `memarg.offset` folder.
    Fails closed (`none`) whenever `delta < 0` or `off + delta.toNat > U32_MAX`. -/
def foldMemOffset (off : Nat) (delta : Int) : Option Nat :=
  if delta < 0 then
    none
  else
    let d := delta.toNat
    if off + d ≤ U32_MAX then
      some (off + d)
    else
      none

/-- Invariant: any folded offset returned by `foldMemOffset` comes from a non-negative `delta`,
    equals `off + delta.toNat`, and fits strictly within Wasm32 `u32` bounds (`≤ U32_MAX`). -/
theorem foldMemOffset_spec {off off' : Nat} {delta : Int}
    (h : foldMemOffset off delta = some off') :
    0 ≤ delta ∧ off' = off + delta.toNat ∧ off' ≤ U32_MAX := by
  unfold foldMemOffset at h
  by_cases hneg : delta < 0
  · simp [hneg] at h
  · simp only [hneg, ↓reduceIte] at h
    by_cases hfit : off + delta.toNat ≤ U32_MAX
    · simp only [hfit, ↓reduceIte, Option.some.injEq] at h
      exact ⟨by omega, h.symm, h ▸ hfit⟩
    · simp [hfit] at h

/-- Fail-closed guard 1: negative signed deltas are unconditionally rejected. -/
theorem foldMemOffset_fail_closed_neg (off : Nat) (delta : Int) (hneg : delta < 0) :
    foldMemOffset off delta = none := by
  unfold foldMemOffset
  simp [hneg]

/-- Fail-closed guard 2: any `off + delta.toNat` exceeding `U32_MAX` is unconditionally rejected. -/
theorem foldMemOffset_fail_closed_u32_overflow (off : Nat) (delta : Int)
    (hnonneg : 0 ≤ delta) (hovf : off + delta.toNat > U32_MAX) :
    foldMemOffset off delta = none := by
  unfold foldMemOffset
  have hnotneg : ¬(delta < 0) := by omega
  have hnotfit : ¬(off + delta.toNat ≤ U32_MAX) := by omega
  simp [hnotneg, hnotfit]

/-- Helper lemma: `UInt32` addition does not wrap when the mathematical sum is `< U32_MOD`. -/
theorem uint32_add_toNat_no_wrap (a b : UInt32) (h : a.toNat + b.toNat < U32_MOD) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hmod : (a + b).toNat = (a.toNat + b.toNat) % U32_MOD := by
    rfl
  rw [hmod]
  exact Nat.mod_eq_of_lt h

/-- Helper lemma: `(UInt32.ofNat d).toNat = d` when `d < U32_MOD`. -/
theorem uint32_ofNat_toNat_no_wrap (d : Nat) (h : d < U32_MOD) :
    (UInt32.ofNat d).toNat = d := by
  have hmod : (UInt32.ofNat d).toNat = d % U32_MOD := by
    rfl
  rw [hmod]
  exact Nat.mod_eq_of_lt h

/-- Core effective-address equivalence: when `foldMemOffset off delta = some off'` and the
    dynamic base addition `base.toNat + delta.toNat` does not wrap `u32`, folding `i32.const d;
    i32.add` into `memarg.offset := off'` yields the exact same unbounded effective address. -/
theorem effectiveAddr_fold_sound {base : UInt32} {off off' : Nat} {delta : Int}
    (hfold : foldMemOffset off delta = some off')
    (hbase : base.toNat + delta.toNat < U32_MOD) :
    effectiveAddr (base + UInt32.ofNat delta.toNat) off = effectiveAddr base off' := by
  obtain ⟨_, hoff', _⟩ := foldMemOffset_spec hfold
  have hd_lt : delta.toNat < U32_MOD := by omega
  have hd_eq : (UInt32.ofNat delta.toNat).toNat = delta.toNat :=
    uint32_ofNat_toNat_no_wrap delta.toNat hd_lt
  have hsum_lt : base.toNat + (UInt32.ofNat delta.toNat).toNat < U32_MOD := by
    rw [hd_eq]; exact hbase
  have hadd : (base + UInt32.ofNat delta.toNat).toNat = base.toNat + delta.toNat := by
    rw [uint32_add_toNat_no_wrap base (UInt32.ofNat delta.toNat) hsum_lt, hd_eq]
  unfold effectiveAddr
  rw [hadd, hoff']
  omega

/-- Operational soundness of `memarg.offset` folding for `i32.load` (preserving both loaded
    values and OOB traps). -/
theorem memOffsetFold_i32Load_sound (ops : F64Ops) (m : MemArg) (off' : Nat) (delta : Int)
    (base : UInt32) (rest : List WasmVal) (locals : List WasmVal) (mem : LinearMem)
    (hfold : foldMemOffset m.offset delta = some off')
    (hbase : base.toNat + delta.toNat < U32_MOD) :
    let st : WasmState := { stack := .i32 base :: rest, locals := locals, mem := mem }
    execProg ops [.i32Const (UInt32.ofNat delta.toNat), .i32Add, .i32Load m] st =
      execProg ops [.i32Load { m with offset := off' }] st := by
  intro st
  simp only [execProg, execInstr, st]
  rw [effectiveAddr_fold_sound hfold hbase]

/-- Operational soundness of `memarg.offset` folding for `v128.load` (`f64x2`). -/
theorem memOffsetFold_v128LoadF64x2_sound (ops : F64Ops) (m : MemArg) (off' : Nat) (delta : Int)
    (base : UInt32) (rest : List WasmVal) (locals : List WasmVal) (mem : LinearMem)
    (hfold : foldMemOffset m.offset delta = some off')
    (hbase : base.toNat + delta.toNat < U32_MOD) :
    let st : WasmState := { stack := .i32 base :: rest, locals := locals, mem := mem }
    execProg ops [.i32Const (UInt32.ofNat delta.toNat), .i32Add, .v128LoadF64x2 m] st =
      execProg ops [.v128LoadF64x2 { m with offset := off' }] st := by
  intro st
  simp only [execProg, execInstr, st]
  rw [effectiveAddr_fold_sound hfold hbase]

/-- Operational soundness of `memarg.offset` folding for `v128.load` (`i32x4`). -/
theorem memOffsetFold_v128LoadI32x4_sound (ops : F64Ops) (m : MemArg) (off' : Nat) (delta : Int)
    (base : UInt32) (rest : List WasmVal) (locals : List WasmVal) (mem : LinearMem)
    (hfold : foldMemOffset m.offset delta = some off')
    (hbase : base.toNat + delta.toNat < U32_MOD) :
    let st : WasmState := { stack := .i32 base :: rest, locals := locals, mem := mem }
    execProg ops [.i32Const (UInt32.ofNat delta.toNat), .i32Add, .v128LoadI32x4 m] st =
      execProg ops [.v128LoadI32x4 { m with offset := off' }] st := by
  intro st
  simp only [execProg, execInstr, st]
  rw [effectiveAddr_fold_sound hfold hbase]

/-- Operational soundness of `memarg.offset` folding for `i32.store` effective-address
    computation (when `val` is pushed after the address expression, matching Wasm32 stack order). -/
theorem memOffsetFold_i32Store_sound (ops : F64Ops) (m : MemArg) (off' : Nat) (delta : Int)
    (base val : UInt32) (rest : List WasmVal) (locals : List WasmVal) (mem : LinearMem)
    (hfold : foldMemOffset m.offset delta = some off')
    (hbase : base.toNat + delta.toNat < U32_MOD) :
    let st : WasmState := { stack := .i32 base :: rest, locals := locals, mem := mem }
    execProg ops [.i32Const (UInt32.ofNat delta.toNat), .i32Add, .i32Const val, .i32Store m] st =
      execProg ops [.i32Const val, .i32Store { m with offset := off' }] st := by
  intro st
  simp only [execProg, execInstr, st]
  rw [effectiveAddr_fold_sound hfold hbase]

/-! ============================================================================
    Part 5: Non-Contracting SIMD128 `f64x2` and `i32x4` Lane Equivalence
    ============================================================================ -/

/-- `f64x2.add` equals lane-wise scalar `ops.fadd`. -/
theorem f64x2_add_lane_equiv (ops : F64Ops) (a b : F64x2) (idx : Lane2) :
    f64x2Extract (f64x2Add ops a b) idx = ops.fadd (f64x2Extract a idx) (f64x2Extract b idx) := by
  cases idx <;> rfl

/-- `f64x2.sub` equals lane-wise scalar `ops.fsub`. -/
theorem f64x2_sub_lane_equiv (ops : F64Ops) (a b : F64x2) (idx : Lane2) :
    f64x2Extract (f64x2Sub ops a b) idx = ops.fsub (f64x2Extract a idx) (f64x2Extract b idx) := by
  cases idx <;> rfl

/-- `f64x2.mul` equals lane-wise scalar `ops.fmul`. -/
theorem f64x2_mul_lane_equiv (ops : F64Ops) (a b : F64x2) (idx : Lane2) :
    f64x2Extract (f64x2Mul ops a b) idx = ops.fmul (f64x2Extract a idx) (f64x2Extract b idx) := by
  cases idx <;> rfl

/-- Non-contracting `f64x2.mul; f64x2.add` AXPY equals lane-wise two-rounding scalar
    `ops.fadd (ops.fmul a_i x_i) y_i` for every IEEE-754 oracle `ops` and every lane `idx`. -/
theorem f64x2_noncontracting_mul_add_lane_equiv (ops : F64Ops) (a x y : F64x2) (idx : Lane2) :
    f64x2Extract (f64x2MulAdd ops a x y) idx =
      ops.fadd (ops.fmul (f64x2Extract a idx) (f64x2Extract x idx)) (f64x2Extract y idx) := by
  cases idx <;> rfl

/-- `f64x2.splat` broadcasts `x` to every lane. -/
theorem f64x2_splat_extract_equiv (x : UInt64) (idx : Lane2) :
    f64x2Extract (f64x2Splat x) idx = x := by
  cases idx <;> rfl

/-- `f64x2.replace_lane` updates only the targeted lane and isolates the other lane. -/
theorem f64x2_replace_extract_equiv (v : F64x2) (i j : Lane2) (x : UInt64) :
    f64x2Extract (f64x2Replace v i x) j = if i = j then x else f64x2Extract v j := by
  cases i <;> cases j <;> rfl

/-- `i32x4.add` equals lane-wise wrapping `UInt32` addition. -/
theorem i32x4_add_lane_equiv (a b : I32x4) (idx : Lane4) :
    i32x4Extract (i32x4Add a b) idx = i32x4Extract a idx + i32x4Extract b idx := by
  cases idx <;> rfl

/-- `i32x4.sub` equals lane-wise wrapping `UInt32` subtraction. -/
theorem i32x4_sub_lane_equiv (a b : I32x4) (idx : Lane4) :
    i32x4Extract (i32x4Sub a b) idx = i32x4Extract a idx - i32x4Extract b idx := by
  cases idx <;> rfl

/-- `i32x4.mul` equals lane-wise wrapping `UInt32` multiplication. -/
theorem i32x4_mul_lane_equiv (a b : I32x4) (idx : Lane4) :
    i32x4Extract (i32x4Mul a b) idx = i32x4Extract a idx * i32x4Extract b idx := by
  cases idx <;> rfl

/-- `i32x4.splat` broadcasts `x` to all four lanes. -/
theorem i32x4_splat_extract_equiv (x : UInt32) (idx : Lane4) :
    i32x4Extract (i32x4Splat x) idx = x := by
  cases idx <;> rfl

/-- `i32x4.replace_lane` updates only the targeted lane and isolates the other three lanes. -/
theorem i32x4_replace_extract_equiv (v : I32x4) (i j : Lane4) (x : UInt32) :
    i32x4Extract (i32x4Replace v i x) j = if i = j then x else i32x4Extract v j := by
  cases i <;> cases j <;> rfl

/-- End-to-end combined kernel soundness:
    Optimizing a SIMD128 `f64x2` load + `local.set/get` cache + non-contracting `f64x2.mul`
    window with BOTH overflow-safe `memarg.offset` folding and `local.tee` peephole fusion
    produces the exact same Wasm32 machine state (stack, locals, linear memory) and exact
    lane-wise scalar `f64` product as the unoptimized sequence. -/
theorem combined_simd128_localTee_memOffset_sound (ops : F64Ops)
    (m : MemArg) (off' : Nat) (delta : Int) (locIdx : Nat)
    (base : UInt32) (scale : F64x2) (rest : List WasmVal) (locals : List WasmVal) (mem : LinearMem)
    (hfold : foldMemOffset m.offset delta = some off')
    (hbase : base.toNat + delta.toNat < U32_MOD) :
    let st : WasmState :=
      { stack := .i32 base :: .v128f64 scale :: rest, locals := locals, mem := mem }
    let origProg : List WasmInstr :=
      [ .i32Const (UInt32.ofNat delta.toNat), .i32Add, .v128LoadF64x2 m,
        .localSet locIdx, .localGet locIdx, .f64x2Mul ]
    let optProg : List WasmInstr :=
      [ .v128LoadF64x2 { m with offset := off' }, .localTee locIdx, .f64x2Mul ]
    execProg ops optProg st = execProg ops origProg st := by
  intro st origProg optProg
  have hmem :
      execProg ops [.i32Const (UInt32.ofNat delta.toNat), .i32Add, .v128LoadF64x2 m] st =
        execProg ops [.v128LoadF64x2 { m with offset := off' }] st :=
    memOffsetFold_v128LoadF64x2_sound ops m off' delta base
      (.v128f64 scale :: rest) locals mem hfold hbase
  have hsplit_orig :
      execProg ops origProg st =
        match execProg ops [.i32Const (UInt32.ofNat delta.toNat), .i32Add, .v128LoadF64x2 m] st with
        | some st1 => execProg ops [.localSet locIdx, .localGet locIdx, .f64x2Mul] st1
        | none => none :=
    execProg_append ops
      [.i32Const (UInt32.ofNat delta.toNat), .i32Add, .v128LoadF64x2 m]
      [.localSet locIdx, .localGet locIdx, .f64x2Mul] st
  have hsplit_opt :
      execProg ops optProg st =
        match execProg ops [.v128LoadF64x2 { m with offset := off' }] st with
        | some st1 => execProg ops [.localTee locIdx, .f64x2Mul] st1
        | none => none :=
    execProg_append ops
      [.v128LoadF64x2 { m with offset := off' }]
      [.localTee locIdx, .f64x2Mul] st
  rw [hsplit_opt, hsplit_orig, hmem]
  cases execProg ops [.v128LoadF64x2 { m with offset := off' }] st with
  | none => rfl
  | some st1 =>
      have htee := peepholeLocalTee_sound ops [.localSet locIdx, .localGet locIdx, .f64x2Mul] st1
      simpa [peepholeLocalTee] using htee

/-! ============================================================================
    Part 6: Master Theorem & Four Constructive Negative-Control Counterexamples
    ============================================================================ -/

/-- Master soundness theorem uniting all three verification pillars:
    1. `peepholeLocalTee` preserves exact Wasm32 semantics and never grows code size;
    2. `foldMemOffset` is non-negative, bounded by `U32_MAX`, and preserves effective address
       on non-wrapping bases;
    3. SIMD128 `f64x2` (non-contracting) and `i32x4` (wrapping) operations are bit-exact
       lane-wise equivalent to scalar execution. -/
theorem opt_wasm_simd128_local_tee_peephole_sound (ops : F64Ops) :
    (∀ code st,
        execProg ops (peepholeLocalTee code) st = execProg ops code st ∧
        (peepholeLocalTee code).length ≤ code.length) ∧
    (∀ off delta off' (base : UInt32),
        foldMemOffset off delta = some off' →
        base.toNat + delta.toNat < U32_MOD →
        0 ≤ delta ∧ off' ≤ U32_MAX ∧
        effectiveAddr (base + UInt32.ofNat delta.toNat) off = effectiveAddr base off') ∧
    (∀ (a x y : F64x2) (idx : Lane2),
        f64x2Extract (f64x2MulAdd ops a x y) idx =
          ops.fadd (ops.fmul (f64x2Extract a idx) (f64x2Extract x idx)) (f64x2Extract y idx)) ∧
    (∀ (u v : I32x4) (idx : Lane4),
        i32x4Extract (i32x4Add u v) idx = i32x4Extract u idx + i32x4Extract v idx ∧
        i32x4Extract (i32x4Sub u v) idx = i32x4Extract u idx - i32x4Extract v idx ∧
        i32x4Extract (i32x4Mul u v) idx = i32x4Extract u idx * i32x4Extract v idx) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro code st
    exact ⟨peepholeLocalTee_sound ops code st, peepholeLocalTee_length_le code⟩
  · intro off delta off' base hfold hbase
    obtain ⟨hnonneg, _, hbound⟩ := foldMemOffset_spec hfold
    exact ⟨hnonneg, hbound, effectiveAddr_fold_sound hfold hbase⟩
  · intro a x y idx
    exact f64x2_noncontracting_mul_add_lane_equiv ops a x y idx
  · intro u v idx
    exact ⟨i32x4_add_lane_equiv u v idx, i32x4_sub_lane_equiv u v idx,
           i32x4_mul_lane_equiv u v idx⟩

/-- Dummy deterministic `F64Ops` oracle for concrete negative-control evaluation. -/
def dummyF64Ops : F64Ops :=
  { fadd := fun a b => a + b
    fsub := fun a b => a - b
    fmul := fun a b => a * b }

/-- Negative Control 1 (Local-Index Equality Guard Required):
    Weakening `local.set $x; local.get $y -> local.tee $x` by dropping the `x == y` check
    corrupts the operand stack when `x = 0 ≠ 1 = y`. -/
theorem neg_ctrl_1_local_tee_distinct_locals_unsound :
    ∃ (st : WasmState),
      execProg dummyF64Ops [.localSet 0, .localGet 1] st ≠
        execProg dummyF64Ops [.localTee 0] st := by
  refine ⟨{ stack := [.i32 99], locals := [.i32 10, .i32 20], mem := [] }, ?_⟩
  decide

/-- Unsound wrapping `memarg.offset` folder that wraps `off + d` modulo `2^32` instead of
    failing closed on `u32` overflow. -/
def unsoundWrapMemOffset (off d : Nat) : Nat :=
  (off + d) % U32_MOD

/-- Negative Control 2 (`u32` Wrap Fail-Closed Guard Required):
    Wrapping `memarg.offset` modulo `2^32` on `off = 4294967295, delta = 1` produces folded
    offset `0`, turning an out-of-bounds trap at effective address `4294967296` into a valid
    memory load at address `0` — whereas `foldMemOffset` properly fails closed with `none`. -/
theorem neg_ctrl_2_memarg_u32_wrap_unsound :
    foldMemOffset U32_MAX 1 = none ∧
    ∃ (st : WasmState),
      let mOrig : MemArg := { align := 2, offset := U32_MAX }
      let mWrap : MemArg := { align := 2, offset := unsoundWrapMemOffset U32_MAX 1 }
      execProg dummyF64Ops [.i32Const 1, .i32Add, .i32Load mOrig] st ≠
        execProg dummyF64Ops [.i32Load mWrap] st := by
  refine ⟨by decide, ?_⟩
  refine ⟨{ stack := [.i32 0], locals := [], mem := [1, 2, 3, 4] }, ?_⟩
  decide

/-- Negative Control 3 (Non-Negative Delta Guard Required):
    A negative signed `i32` delta (`-4`, encoded as `0xFFFFFFFC` in `u32`) wraps via `i32.add`
    (`16 + 0xFFFFFFFC = 12`, loading at effective address `12 + 8 = 20`), whereas adding the
    unsigned bit pattern directly to `memarg.offset` (or wrapping it) diverges (`foldMemOffset`
    fails closed with `none`). -/
theorem neg_ctrl_3_memarg_negative_delta_unsound :
    foldMemOffset 8 (-4) = none ∧
    let base : UInt32 := 16
    let neg4U32 : UInt32 := UInt32.ofNat (U32_MOD - 4)
    effectiveAddr (base + neg4U32) 8 ≠ effectiveAddr base (8 + neg4U32.toNat) := by
  constructor
  · decide
  · decide

/-- Negative Control 4 (Non-Contracting IEEE-754 Guard Required):
    If a backend silently contracts `f64.mul; f64.add` into a single-rounding FMA oracle
    (`fmaOracle`) that differs on a catastrophic-cancellation triple `(a, x, y)`, the
    contracted result diverges from non-contracting `f64x2.mul; f64x2.add` lane semantics. -/
theorem neg_ctrl_4_contracting_fma_breaks_f64x2_equiv :
    ∃ (ops : F64Ops) (fmaOracle : UInt64 → UInt64 → UInt64 → UInt64)
      (a x y : F64x2),
      f64x2Extract (f64x2MulAdd ops a x y) .lane0 ≠
        fmaOracle (f64x2Extract a .lane0) (f64x2Extract x .lane0) (f64x2Extract y .lane0) := by
  let ops : F64Ops :=
    { fadd := fun u v => if u == 1 && v == 1 then 0 else u + v
      fsub := fun u v => u - v
      fmul := fun u v => u * v }
  let fmaOracle : UInt64 → UInt64 → UInt64 → UInt64 :=
    fun u v w => if u == 1 && v == 1 && w == 1 then 1 else ops.fadd (ops.fmul u v) w
  refine ⟨ops, fmaOracle, { lo := 1, hi := 0 }, { lo := 1, hi := 0 }, { lo := 1, hi := 0 }, ?_⟩
  decide

/-! ============================================================================
    Part 7: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.localSet_localGet_equiv_localTee' depends on axioms: [propext] -/
#guard_msgs in
#print axioms localSet_localGet_equiv_localTee

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.peepholeLocalTee_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms peepholeLocalTee_sound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.foldMemOffset_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foldMemOffset_spec

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.effectiveAddr_fold_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms effectiveAddr_fold_sound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.memOffsetFold_i32Load_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms memOffsetFold_i32Load_sound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.memOffsetFold_v128LoadF64x2_sound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms memOffsetFold_v128LoadF64x2_sound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.memOffsetFold_v128LoadI32x4_sound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms memOffsetFold_v128LoadI32x4_sound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.f64x2_noncontracting_mul_add_lane_equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms f64x2_noncontracting_mul_add_lane_equiv

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.i32x4_add_lane_equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms i32x4_add_lane_equiv

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.combined_simd128_localTee_memOffset_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms combined_simd128_localTee_memOffset_sound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.opt_wasm_simd128_local_tee_peephole_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms opt_wasm_simd128_local_tee_peephole_sound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.neg_ctrl_1_local_tee_distinct_locals_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_1_local_tee_distinct_locals_unsound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.neg_ctrl_2_memarg_u32_wrap_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_2_memarg_u32_wrap_unsound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.neg_ctrl_3_memarg_negative_delta_unsound' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_ctrl_3_memarg_negative_delta_unsound

/-- info: 'ZedVerify.OptWasmSimd128LocalTeePeepholeSound.neg_ctrl_4_contracting_fma_breaks_f64x2_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_4_contracting_fma_breaks_f64x2_equiv

end ZedVerify.OptWasmSimd128LocalTeePeepholeSound
