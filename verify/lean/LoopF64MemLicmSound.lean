/-
  Wave O21 Zero-Trust Lean 4.36.0 Formal Soundness Proofs (`w21_lean_loopf64memlicmsound`):
  Loop-Invariant `f64` Array Load & Address Hoisting Under Zero-Value-Aliasing,
  Bit-Exact IEEE-754 Preservation, and `@cryptosafe` Guard Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LoopF64MemLicmSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_f64_mem.zed`
        (`rw_calls`, `cancel_rt`, `fuse_mem`, `opt_fn_ip`, `optimize_f64_mem_fn`,
         `optimize_f64_mem_workspace`)
    - `zed/selfhost/stage1_driver/ir_opt_f64_mem_ext.zed`
        (`f64_compute_raw`, `f64_init_ip`, `prop_ip_chunk`, `f64_prop_ip`)
    - `zed/selfhost/stage1_driver/ir_opt_mem_licm_helpers.zed`
        (`licm_is_readonly`, `licm_prederef_max_off`, `licm_apply_hoist`,
         `find_ro_loops`, `hoist_ro_flat_and_loads`)
    - `zed/selfhost/stage1_driver/ir_opt_fp_licm.zed`
        (`is_non_snan`, `hoist_kind`, `mark_hoistable`, `promote_f64_phis`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero holes, zero custom postulates, zero trust-bypassing
  primitives) establishing that:

    Part 1 — Bit-Exact IEEE-754 `F64Bits`, Tagged vs. Raw Word Algebra & Zero-Value-Aliasing Heap
      - 64-bit IEEE-754 bit patterns (`F64Bits := BitVec 64`) preserving `+0.0`, `-0.0`,
        subnormals, `±∞`, signaling NaN (`sNaN`), quiet NaN (`qNaN`), and arbitrary NaN payloads
      - Exact bitcast bijections (`f64ToBits`, `f64FromBits`) and roundtrip theorems
      - Tagged vs. raw value model (`Val`, `isRawVal`, `s1IntToU64Bits`, `s1F64FromBits`,
        `s1F64ToBits`) matching `f64_compute_raw` (with `s1_f64_to_bits`/`s1_f64_from_bits` inlined to `movq`)
      - Zero-value-aliasing multi-region flat `f64` array heap (`MemRegion`, `MemState`,
        `MemWf`, `ZeroAliasDisjoint`) with non-overlapping region bounds and 8-byte element stride

    Part 2 — Low-ZIR Loop IR, `@cryptosafe` / `#secret` Trace Model & Operational Semantics
      - Parameterized `F64Alu` (soundness holds for every IEEE-754 rounding mode)
      - Architectural `LeakEvent` side-channel trace (`memLoad`, `memStore`, `branch`, `callExt`, `trap`)
      - Fuel-free exact-step instruction, block, and `n`-iteration loop operational semantics
      - `@cryptosafe` verbatim preservation contract and `#secret` taint non-hoisting policy

    Part 3 — Bitcast Lowering, Roundtrip Cancellation & Direct `load_f64`/`store_f64` Fusion
      - Soundness of `s1_f64_from_bits -> f64_from_bits`, `s1_int_to_u64_bits` elision,
        and `s1_f64_to_bits -> f64_to_bits` under raw-value and raw-safe-use invariants
      - Bit-exact roundtrip cancellation (`f64_from_bits (f64_to_bits x) = x` and dual)
      - Direct `load_f64` fusion (`load_i64 + clean window + f64_from_bits -> load_f64`)
        and `store_f64` fusion (`f64_to_bits + store_i64 -> store_f64`) with secret-tag join

    Part 4 — Read-Only Loop & Zero-Value-Aliasing Disjoint-Write Invariance
      - Read-only instruction and body memory-preservation theorems
      - Zero-value-aliasing disjoint-write region invariance across arbitrary iterations
      - Loop-invariant register preservation across arbitrary loop bodies

    Part 5 — Pre-Dereferenced & Header-Dominated `load_f64` & Address Hoisting Soundness
      - Exact `CanHoistF64Load` and `CanHoistAddr` guards (`!cryptosafe`, `!sec`, `off ≠ -16`,
        loop-invariant base/index, read-only or zero-alias disjoint, pre-deref or header safety)
      - Zero-trip trap-freedom theorem for pre-dereferenced loads (`0 ≤ off ≤ prederefMaxOff`)
      - Bit-exact hoisted address and hoisted `f64` load equivalence on every iteration

    Part 6 — End-to-End Multi-Iteration Simulation, Preservation, Progress & `@cryptosafe` Soundness
      - Unified `optLoopF64MemLicm` pass driver with `@cryptosafe` short-circuit
      - Lockstep simulation relation (`LoopSimRel`), preservation, and progress lemmas
      - Master multi-iteration soundness theorem (covering `n = 0` and all `n ≥ 1`)
      - Master `@cryptosafe` state + `LeakEvent` trace exact-preservation theorem
      - `#secret` taint non-hoisting trace-preservation theorem

    Part 7 — Explicit Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
      - 10 concrete counterexamples proving necessity of every guard and side-condition

    Part 8 — Kernel-Checked Executable End-to-End Witnesses (`decide` / `rfl`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LoopF64MemLicmSound.lean
-/

namespace ZedVerify.LoopF64MemLicmSound

/-! ============================================================================
    Part 1: Bit-Exact IEEE-754 `F64Bits`, Tagged vs. Raw Word Algebra &
            Zero-Value-Aliasing Flat `f64` Array Heap Model
    ============================================================================ -/

/-- 64-bit architectural integer word. -/
abbrev Word64 := BitVec 64

/-- 64-bit IEEE-754 binary64 bit pattern (exact representation: sign, 11-bit biased
    exponent, and 52-bit significand payload). -/
abbrev F64Bits := BitVec 64

/-- Virtual register index (0-indexed into a finite register file). -/
abbrev Reg := Nat

/-- Heap memory region identifier (distinct live values occupy distinct regions
    under Zed's zero-value-aliasing invariant). -/
abbrev RegionId := Nat

/-- 64-bit linear byte address. -/
abbrev Addr := BitVec 64

/-- Canonical IEEE-754 binary64 bit constants. -/
def F64_POS_ZERO   : F64Bits := 0x0000000000000000#64
def F64_NEG_ZERO   : F64Bits := 0x8000000000000000#64
def F64_ONE        : F64Bits := 0x3FF0000000000000#64
def F64_NEG_ONE    : F64Bits := 0xBFF0000000000000#64
def F64_POS_INF    : F64Bits := 0x7FF0000000000000#64
def F64_NEG_INF    : F64Bits := 0xFFF0000000000000#64
def F64_QNAN_CANON : F64Bits := 0x7FF8000000000000#64
def F64_SNAN_LOW   : F64Bits := 0x7FF0000000000001#64
def F64_NEG_SNAN   : F64Bits := 0xFFF0000000000042#64
def F64_MIN_SUBN   : F64Bits := 0x0000000000000001#64

/-- IEEE-754 binary64 bitfield constants matching `FK` in `ir_opt_fp_licm.zed`. -/
def F64_EXP_MASK   : Nat := 0x7FF
def F64_MANT_MASK  : Nat := (1 <<< 52) - 1
def F64_QNAN_BIT   : Nat := 1 <<< 51

/-- Extracts the sign bit (bit 63) of an IEEE-754 binary64 pattern. -/
def f64Sign (x : F64Bits) : Bool :=
  (x.toNat >>> 63) % 2 == 1

/-- Extracts the 11-bit biased exponent (bits 62..52) of an IEEE-754 binary64 pattern. -/
def f64Exp (x : F64Bits) : Nat :=
  (x.toNat >>> 52) &&& F64_EXP_MASK

/-- Extracts the 52-bit trailing significand (bits 51..0) of an IEEE-754 binary64 pattern. -/
def f64Mant (x : F64Bits) : Nat :=
  x.toNat &&& F64_MANT_MASK

/-- True iff `x` is `+0.0`. -/
def f64IsPosZero (x : F64Bits) : Bool :=
  x == F64_POS_ZERO

/-- True iff `x` is `-0.0`. -/
def f64IsNegZero (x : F64Bits) : Bool :=
  x == F64_NEG_ZERO

/-- True iff `x` is either `+0.0` or `-0.0`. -/
def f64IsZero (x : F64Bits) : Bool :=
  f64Exp x == 0 && f64Mant x == 0

/-- True iff `x` is `±∞`. -/
def f64IsInf (x : F64Bits) : Bool :=
  f64Exp x == 2047 && f64Mant x == 0

/-- True iff `x` is any NaN (signaling or quiet, positive or negative). -/
def f64IsNaN (x : F64Bits) : Bool :=
  f64Exp x == 2047 && f64Mant x != 0

/-- True iff `x` is an IEEE-754 signaling NaN (`exp = 2047`, `mant ≠ 0`, quiet bit 51 = 0).
    Matches `!(e == 2047 && m != 0 && m < FK[#qnan])` in `ir_opt_fp_licm.zed`. -/
def f64IsSNaN (x : F64Bits) : Bool :=
  f64Exp x == 2047 && f64Mant x != 0 && f64Mant x < F64_QNAN_BIT

/-- True iff `x` is an IEEE-754 quiet NaN (`exp = 2047`, quiet bit 51 = 1). -/
def f64IsQNaN (x : F64Bits) : Bool :=
  f64Exp x == 2047 && f64Mant x >= F64_QNAN_BIT

/-- True iff `x` is subnormal (`exp = 0`, `mant ≠ 0`). -/
def f64IsSubnormal (x : F64Bits) : Bool :=
  f64Exp x == 0 && f64Mant x != 0

/-- True iff `x` is finite (`exp < 2047`). -/
def f64IsFinite (x : F64Bits) : Bool :=
  f64Exp x < 2047

/-- `+0.0` and `-0.0` have distinct 64-bit patterns. -/
theorem f64_posZero_ne_negZero : F64_POS_ZERO ≠ F64_NEG_ZERO := by
  decide

/-- Every signaling NaN is a NaN. -/
theorem f64_snan_is_nan (x : F64Bits) (h : f64IsSNaN x = true) : f64IsNaN x = true := by
  unfold f64IsSNaN at h
  unfold f64IsNaN
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.1.2⟩

/-- Signaling NaNs and quiet NaNs are disjoint. -/
theorem f64_snan_not_qnan (x : F64Bits) (h : f64IsSNaN x = true) : f64IsQNaN x = false := by
  unfold f64IsSNaN at h
  unfold f64IsQNaN
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- Concrete classification sanity checks for canonical IEEE-754 patterns. -/
theorem f64_canonical_classifications :
    f64IsPosZero F64_POS_ZERO = true ∧
    f64IsNegZero F64_NEG_ZERO = true ∧
    f64IsZero F64_NEG_ZERO = true ∧
    f64IsInf F64_POS_INF = true ∧
    f64IsInf F64_NEG_INF = true ∧
    f64IsQNaN F64_QNAN_CANON = true ∧
    f64IsSNaN F64_SNAN_LOW = true ∧
    f64IsSNaN F64_NEG_SNAN = true ∧
    f64IsSubnormal F64_MIN_SUBN = true := by
  decide

/-- Bit-exact `IR_F64_TO_BITS`: reinterprets an `f64` bit pattern as a raw 64-bit word
    without canonicalizing `-0.0`, quietening `sNaN`, or altering NaN payloads. -/
def f64ToBits (x : F64Bits) : Word64 := x

/-- Bit-exact `IR_F64_FROM_BITS`: reinterprets a raw 64-bit word as an `f64` bit pattern
    without canonicalizing `-0.0`, quietening `sNaN`, or altering NaN payloads. -/
def f64FromBits (w : Word64) : F64Bits := w

theorem f64FromBits_toBits (x : F64Bits) : f64FromBits (f64ToBits x) = x := rfl
theorem f64ToBits_fromBits (w : Word64) : f64ToBits (f64FromBits w) = w := rfl

theorem f64FromBits_injective : ∀ w1 w2 : Word64, f64FromBits w1 = f64FromBits w2 → w1 = w2 := by
  intro w1 w2 h
  exact h

theorem f64ToBits_injective : ∀ x1 x2 : F64Bits, f64ToBits x1 = f64ToBits x2 → x1 = x2 := by
  intro x1 x2 h
  exact h

/-- Roundtrip preserves signaling NaN status, sign bit, and exact payload. -/
theorem f64_roundtrip_preserves_snan (x : F64Bits) :
    f64IsSNaN (f64FromBits (f64ToBits x)) = f64IsSNaN x ∧
    f64Sign (f64FromBits (f64ToBits x)) = f64Sign x ∧
    f64Mant (f64FromBits (f64ToBits x)) = f64Mant x := by
  exact ⟨rfl, rfl, rfl⟩

/-- Roundtrip preserves `-0.0` distinctly from `+0.0`. -/
theorem f64_roundtrip_preserves_negZero :
    f64FromBits (f64ToBits F64_NEG_ZERO) = F64_NEG_ZERO ∧
    f64FromBits (f64ToBits F64_NEG_ZERO) ≠ F64_POS_ZERO := by
  decide

/-! ### Tagged vs. Raw Values (`f64_compute_raw` / `compute_safe` Semantics) -/

/-- Low-ZIR value type tag mirroring `TY[#i64]` and `TY[#f64]` in `ir_opt_f64_mem.zed`. -/
inductive IrType where
  | tI64
  | tF64
  | tPtr
  deriving DecidableEq, Repr

/-- Runtime Low-ZIR value distinguishing raw 64-bit integer words (`.vRaw64`) from
    boxed/tagged integer handles (`.vBoxedInt`), unboxed IEEE-754 floats (`.vF64`),
    and heap pointers (`.vPtr`).

    In `ir_opt_f64_mem_ext.zed` / `ir_opt_f64_mem.zed`:
    - `f64_compute_raw` tracks SSA values guaranteed to hold `.vRaw64 w` (raw unboxed 64-bit
      words from `load_i64`, `const_i64`, `f64_to_bits`, `s1_f64_to_bits`, `s1_arr_get`, etc.).
    - `compute_safe` tracks SSA values whose uses only ever inspect raw 64-bit bits
      (`f64_from_bits`, `store_i64`, `select`, raw-safe calls/returns), allowing
      `s1_f64_to_bits` to lower directly to raw `IR_F64_TO_BITS`. -/
inductive Val where
  | vRaw64 (w : Word64)
  | vBoxedInt (w : Word64)
  | vF64 (f : F64Bits)
  | vPtr (a : Addr)
  deriving DecidableEq, Repr

/-- Predicate: `v` is an unboxed raw 64-bit word. -/
def Val.isRaw64 : Val → Bool
  | .vRaw64 _ => true
  | _ => false

/-- Predicate: `v` is an unboxed IEEE-754 `f64`. -/
def Val.isF64 : Val → Bool
  | .vF64 _ => true
  | _ => false

/-- Extracts raw 64-bit word from `.vRaw64`. -/
def Val.asRaw64? : Val → Option Word64
  | .vRaw64 w => some w
  | _ => none

/-- Extracts IEEE-754 `f64` bits from `.vF64`. -/
def Val.asF64? : Val → Option F64Bits
  | .vF64 f => some f
  | _ => none

/-- Extracts pointer address from `.vPtr` or raw address `.vRaw64`. -/
def Val.asAddr? : Val → Option Addr
  | .vPtr a => some a
  | .vRaw64 w => some w
  | _ => none

/-- Runtime `s1_int_to_u64_bits`: strips boxing from `.vBoxedInt` (applying a tag/unbox
    transform modeled by `unboxBits`) and is the identity on `.vRaw64`.
    Here we model `unboxBits w := w >>> 1` (1-bit tag strip) so `.vBoxedInt w` and
    `.vRaw64 w` are observably distinct when `w` is non-zero! -/
def unboxIntBits (w : Word64) : Word64 := w >>> 1

def evalS1IntToU64Bits : Val → Option Word64
  | .vRaw64 w => some w
  | .vBoxedInt w => some (unboxIntBits w)
  | _ => none

/-- Runtime `s1_f64_from_bits`: interprets a raw 64-bit word directly or unboxes a
    boxed integer before reinterpreting as `F64Bits`. -/
def evalS1F64FromBits : Val → Option F64Bits
  | .vRaw64 w => some (f64FromBits w)
  | .vBoxedInt w => some (f64FromBits (unboxIntBits w))
  | _ => none

/-- Runtime `s1_f64_to_bits`: returns a raw 64-bit word (in Zed's runtime, `s1_f64_to_bits`
    returns raw `u64` bits when `compute_safe` holds, or boxes into a tagged int otherwise;
    we model the runtime call as returning `.vRaw64 (f64ToBits f)` under raw-safe uses and
    `.vBoxedInt (f64ToBits f)` in general boxed context). -/
def evalS1F64ToBitsBoxed (f : F64Bits) : Val := .vBoxedInt (f64ToBits f)
def evalF64ToBitsRaw (f : F64Bits) : Val := .vRaw64 (f64ToBits f)

/-- Raw-value observation equivalence: two values are raw-use equivalent if they are identical
    or if one is `.vBoxedInt w` and the other is `.vRaw64 w` at a raw-safe consumer that
    only reads the underlying 64-bit payload. -/
def RawUseEq : Val → Val → Prop
  | .vRaw64 w1, .vRaw64 w2 => w1 = w2
  | .vBoxedInt w1, .vRaw64 w2 => w1 = w2
  | .vRaw64 w1, .vBoxedInt w2 => w1 = w2
  | v1, v2 => v1 = v2

theorem rawUseEq_refl (v : Val) : RawUseEq v v := by
  cases v <;> simp [RawUseEq]

theorem evalS1IntToU64Bits_raw (w : Word64) :
    evalS1IntToU64Bits (.vRaw64 w) = some w := rfl

theorem evalS1F64FromBits_raw (w : Word64) :
    evalS1F64FromBits (.vRaw64 w) = some (f64FromBits w) := rfl

theorem evalS1F64ToBits_rawUseEq (f : F64Bits) :
    RawUseEq (evalS1F64ToBitsBoxed f) (evalF64ToBitsRaw f) := by
  simp [evalS1F64ToBitsBoxed, evalF64ToBitsRaw, RawUseEq]

/-! ### Register File -/

/-- Finite register file defaulting to `.vRaw64 0#64` for uninitialized registers. -/
abbrev RegFile := List Val

def RegFile.get (rf : RegFile) (r : Reg) : Val :=
  rf.getD r (.vRaw64 0#64)

def RegFile.set (rf : RegFile) (r : Reg) (v : Val) : RegFile :=
  if r < rf.length then
    List.set rf r v
  else
    rf ++ List.replicate (r - rf.length) (.vRaw64 0#64) ++ [v]

theorem RegFile.get_set_same (rf : RegFile) (r : Reg) (v : Val) :
    RegFile.get (RegFile.set rf r v) r = v := by
  unfold RegFile.set
  split
  · rename_i hlt
    simp [RegFile.get, List.getD_eq_getElem?_getD, hlt]
  · rename_i hge
    have hle : rf.length ≤ r := Nat.le_of_not_lt hge
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    have hlen : (rf ++ List.replicate (r - rf.length) (Val.vRaw64 0#64)).length = r := by
      simp [List.length_append, List.length_replicate]
      omega
    rw [List.getElem?_append_right (by omega)]
    rw [hlen]
    simp

theorem RegFile.get_set_other (rf : RegFile) (r1 r2 : Reg) (v : Val) (hne : r1 ≠ r2) :
    RegFile.get (RegFile.set rf r1 v) r2 = RegFile.get rf r2 := by
  unfold RegFile.set
  split
  · rename_i hlt
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega)]
  · rename_i hge
    have hle : rf.length ≤ r1 := Nat.le_of_not_lt hge
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    by_cases h2 : r2 < rf.length
    · rw [List.append_assoc]
      rw [List.getElem?_append_left h2]
    · have hge2 : rf.length ≤ r2 := Nat.le_of_not_lt h2
      have hnone : rf[r2]? = none := List.getElem?_eq_none hge2
      rw [hnone]
      have hlen : (rf ++ List.replicate (r1 - rf.length) (Val.vRaw64 0#64)).length = r1 := by
        simp [List.length_append, List.length_replicate]
        omega
      by_cases hlt1 : r2 < r1
      · have hlt_len : r2 < (rf ++ List.replicate (r1 - rf.length) (Val.vRaw64 0#64)).length := by
          rw [hlen]; exact hlt1
        rw [List.getElem?_append_left hlt_len]
        rw [List.getElem?_append_right hge2]
        have hsub : r2 - rf.length < r1 - rf.length := Nat.sub_lt_sub_right hge2 hlt1
        simp [hsub]
      · have hgt1 : r1 < r2 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt1) hne
        have hge_tot : (rf ++ List.replicate (r1 - rf.length) (Val.vRaw64 0#64) ++ [v]).length ≤ r2 := by
          rw [List.length_append, hlen, List.length_singleton]
          exact hgt1
        rw [List.getElem?_eq_none hge_tot]

/-! ### Flat `f64` Array ABI & Zero-Value-Aliasing Heap Model -/

/-- Flat contiguous `S1Arr` metadata flag: bit 14 (`16384 = 1 << 14`). -/
def FLAT_META_BIT : Word64 := BitVec.ofNat 64 16384

/-- Flat-array header byte offsets matching `ir_opt_mem_licm_helpers.zed`. -/
def FLAT_OFF_RC   : Int := -16
def FLAT_OFF_META : Int := -8
def FLAT_OFF_LEN  : Int := 0
def FLAT_OFF_CAP  : Int := 8
def FLAT_OFF_DATA : Int := 16

/-- Element stride for 64-bit `f64` / `i64` array elements (8 bytes). -/
def ELEM_STRIDE : Nat := 8

/-- Null pointer sentinel. -/
def NULL_ADDR : Addr := 0#64

/-- Word modulus `2^64`. -/
def WORD64_MOD : Nat := 2 ^ 64

/-- Byte-offset address calculation `base + off` in 64-bit two's complement arithmetic. -/
def addOffset (base : Addr) (off : Int) : Addr :=
  base + BitVec.ofInt 64 off

/-- Flat element byte address `dataPtr + idx * 8`. -/
def elemAddr (dataPtr : Addr) (idx : Nat) : Addr :=
  dataPtr + BitVec.ofNat 64 (idx * ELEM_STRIDE)

/-- Predicate testing whether a metadata word marks a flat contiguous `S1Arr`. -/
def metaIsFlat (metaWord : Word64) : Bool :=
  (metaWord &&& FLAT_META_BIT) != 0#64

/-- A single allocated flat `f64` array region in Zed's zero-value-aliasing heap.
    Header lives at `[hdrAddr - 16, hdrAddr + 24)` (`rc` at `-16`, `meta` at `-8`,
    `len` at `0`, `cap` at `8`, `dataPtr` at `16`).
    Element payload lives at `[dataPtr, dataPtr + cap * 8)`. -/
structure ArrayRegion where
  regionId : RegionId
  hdrAddr  : Addr
  rc       : Word64
  metaWord : Word64
  len      : Nat
  cap      : Nat
  dataPtr  : Addr
  elems    : Nat → Word64

/-- Predicate: address `a` belongs to the header word range of region `reg`. -/
def ArrayRegion.ownsHeaderAddr (reg : ArrayRegion) (a : Addr) : Prop :=
  a = addOffset reg.hdrAddr FLAT_OFF_RC ∨
  a = addOffset reg.hdrAddr FLAT_OFF_META ∨
  a = addOffset reg.hdrAddr FLAT_OFF_LEN ∨
  a = addOffset reg.hdrAddr FLAT_OFF_CAP ∨
  a = addOffset reg.hdrAddr FLAT_OFF_DATA

/-- Predicate: address `a` belongs to the flat element buffer of region `reg`. -/
def ArrayRegion.ownsDataAddr (reg : ArrayRegion) (a : Addr) : Prop :=
  ∃ i : Nat, i < reg.cap ∧ a = elemAddr reg.dataPtr i

/-- Predicate: address `a` belongs to region `reg` (header or element buffer). -/
def ArrayRegion.ownsAddr (reg : ArrayRegion) (a : Addr) : Prop :=
  reg.ownsHeaderAddr a ∨ reg.ownsDataAddr a

/-- Heap memory state: byte-addressed 64-bit word store `rawMem` together with
    a region ownership table `regions` enforcing Zed's zero-value-aliasing invariant. -/
structure MemState where
  rawMem  : Addr → Option Word64
  regions : RegionId → Option ArrayRegion

/-- Reads a 64-bit word from linear memory. -/
def MemState.loadWord (m : MemState) (addr : Addr) : Option Word64 :=
  m.rawMem addr

/-- Reads a 64-bit word at `base + off`. -/
def MemState.loadAt (m : MemState) (base : Addr) (off : Int) : Option Word64 :=
  m.rawMem (addOffset base off)

/-- Writes a 64-bit word at `addr` (succeeds iff `addr` is currently mapped). -/
def MemState.storeWord (m : MemState) (addr : Addr) (w : Word64) : Option MemState :=
  match m.rawMem addr with
  | none => none
  | some _ =>
      some { m with rawMem := fun a => if a == addr then some w else m.rawMem a }

/-- Writes a 64-bit word at `base + off`. -/
def MemState.storeAt (m : MemState) (base : Addr) (off : Int) (w : Word64) : Option MemState :=
  m.storeWord (addOffset base off) w

/-- Wipes (zeroes) the 64-bit word at `addr` (modeling `IR_WIPE`). -/
def MemState.wipeWord (m : MemState) (addr : Addr) : Option MemState :=
  m.storeWord addr 0#64

/-- Zed's Zero-Value-Aliasing Invariant:
    1. Distinct live regions `id1 ≠ id2` own strictly disjoint sets of addresses
       (neither headers nor data buffers overlap).
    2. For every live region `reg`, its header is non-null, `len ≤ cap`, header offsets
       don't wrap around, data buffer doesn't wrap around, and `rawMem` agrees with
       every header field (`rc`, `meta`, `len`, `cap`, `dataPtr`) and every flat element
       `elems i` for `i < cap`.
    3. Header and data buffer within a single region are also disjoint. -/
structure MemWf (m : MemState) : Prop where
  zeroAliasDisjoint :
    ∀ id1 id2 r1 r2 a,
      id1 ≠ id2 →
      m.regions id1 = some r1 →
      m.regions id2 = some r2 →
      r1.ownsAddr a →
      ¬ r2.ownsAddr a
  regionSelfDisjoint :
    ∀ id r a,
      m.regions id = some r →
      r.ownsHeaderAddr a →
      ¬ r.ownsDataAddr a
  regionValid :
    ∀ id r,
      m.regions id = some r →
      r.regionId = id ∧
      r.hdrAddr ≠ NULL_ADDR ∧
      r.hdrAddr.toNat ≥ 16 ∧
      r.hdrAddr.toNat + 24 < WORD64_MOD ∧
      r.len ≤ r.cap ∧
      r.dataPtr.toNat + r.cap * ELEM_STRIDE < WORD64_MOD ∧
      m.rawMem (addOffset r.hdrAddr FLAT_OFF_RC) = some r.rc ∧
      m.rawMem (addOffset r.hdrAddr FLAT_OFF_META) = some r.metaWord ∧
      m.rawMem (addOffset r.hdrAddr FLAT_OFF_LEN) = some (BitVec.ofNat 64 r.len) ∧
      m.rawMem (addOffset r.hdrAddr FLAT_OFF_CAP) = some (BitVec.ofNat 64 r.cap) ∧
      m.rawMem (addOffset r.hdrAddr FLAT_OFF_DATA) = some r.dataPtr ∧
      (metaIsFlat r.metaWord = true →
        ∀ i, i < r.cap → m.rawMem (elemAddr r.dataPtr i) = some (r.elems i))

/-- Element address arithmetic has no 64-bit wraparound when `dataPtr + cap * 8 < 2^64`. -/
theorem elemAddr_no_wrap (dataPtr : Addr) (cap idx : Nat)
    (hcap : dataPtr.toNat + cap * ELEM_STRIDE < WORD64_MOD)
    (hidx : idx < cap) :
    (elemAddr dataPtr idx).toNat = dataPtr.toNat + idx * ELEM_STRIDE := by
  unfold elemAddr ELEM_STRIDE WORD64_MOD at *
  have h1 : idx * 8 < cap * 8 := Nat.mul_lt_mul_of_pos_right hidx (by omega)
  have h2 : dataPtr.toNat + idx * 8 < 2 ^ 64 := by omega
  have h3 : idx * 8 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h3]
  exact Nat.mod_eq_of_lt h2

/-- Distinct indices in `[0, cap)` map to distinct 64-bit addresses. -/
theorem elemAddr_injective (dataPtr : Addr) (cap i j : Nat)
    (hcap : dataPtr.toNat + cap * ELEM_STRIDE < WORD64_MOD)
    (hi : i < cap) (hj : j < cap)
    (heq : elemAddr dataPtr i = elemAddr dataPtr j) :
    i = j := by
  have h1 := elemAddr_no_wrap dataPtr cap i hcap hi
  have h2 := elemAddr_no_wrap dataPtr cap j hcap hj
  have hnat : (elemAddr dataPtr i).toNat = (elemAddr dataPtr j).toNat := by
    rw [heq]
  rw [h1, h2] at hnat
  unfold ELEM_STRIDE at hnat
  omega

/-- Storing to an address `a2 ≠ a1` leaves `loadWord a1` bit-identical. -/
theorem mem_storeWord_preserves_other (m m' : MemState) (a1 a2 : Addr) (w : Word64)
    (hstore : m.storeWord a2 w = some m') (hne : a1 ≠ a2) :
    m'.loadWord a1 = m.loadWord a1 := by
  unfold MemState.storeWord at hstore
  cases hcur : m.rawMem a2 with
  | none =>
      rw [hcur] at hstore
      contradiction
  | some old =>
      rw [hcur] at hstore
      cases hstore
      simp [MemState.loadWord, hne]

/-- Storing to `a` and immediately loading from `a` returns the exact stored word `w`. -/
theorem mem_storeWord_load_same (m m' : MemState) (a : Addr) (w : Word64)
    (hstore : m.storeWord a w = some m') :
    m'.loadWord a = some w := by
  unfold MemState.storeWord at hstore
  cases hcur : m.rawMem a with
  | none =>
      rw [hcur] at hstore
      contradiction
  | some old =>
      rw [hcur] at hstore
      cases hstore
      simp [MemState.loadWord]

/-- Under Zed's Zero-Value-Aliasing Invariant (`MemWf`), storing to ANY address owned by
    region `id2` leaves EVERY address owned by a distinct region `id1 ≠ id2` bit-identical. -/
theorem zero_alias_store_preserves_other_region
    (m m' : MemState) (hwf : MemWf m)
    (id1 id2 : RegionId) (r1 r2 : ArrayRegion) (a1 a2 : Addr) (w : Word64)
    (hne : id1 ≠ id2)
    (hr1 : m.regions id1 = some r1)
    (hr2 : m.regions id2 = some r2)
    (ho1 : r1.ownsAddr a1)
    (ho2 : r2.ownsAddr a2)
    (hstore : m.storeWord a2 w = some m') :
    m'.loadWord a1 = m.loadWord a1 := by
  have haddr_ne : a1 ≠ a2 := by
    intro heq
    subst heq
    exact hwf.zeroAliasDisjoint id1 id2 r1 r2 a1 hne hr1 hr2 ho1 ho2
  exact mem_storeWord_preserves_other m m' a1 a2 w hstore haddr_ne

/-- Under `MemWf`, storing to an element of region `id2` preserves every flat element
    of a distinct region `id1 ≠ id2`. -/
theorem zero_alias_store_preserves_other_elem
    (m m' : MemState) (hwf : MemWf m)
    (id1 id2 : RegionId) (r1 r2 : ArrayRegion) (i1 i2 : Nat) (w : Word64)
    (hne : id1 ≠ id2)
    (hr1 : m.regions id1 = some r1)
    (hr2 : m.regions id2 = some r2)
    (hi1 : i1 < r1.cap)
    (hi2 : i2 < r2.cap)
    (hstore : m.storeWord (elemAddr r2.dataPtr i2) w = some m') :
    m'.loadWord (elemAddr r1.dataPtr i1) = m.loadWord (elemAddr r1.dataPtr i1) := by
  apply zero_alias_store_preserves_other_region m m' hwf id1 id2 r1 r2
    (elemAddr r1.dataPtr i1) (elemAddr r2.dataPtr i2) w hne hr1 hr2
  · exact Or.inr ⟨i1, hi1, rfl⟩
  · exact Or.inr ⟨i2, hi2, rfl⟩
  · exact hstore

/-- Under `MemWf`, storing to an element of region `id2` preserves the header (`meta`,
    `len`, `dataPtr`) of a distinct region `id1 ≠ id2`. -/
theorem zero_alias_store_preserves_other_header
    (m m' : MemState) (hwf : MemWf m)
    (id1 id2 : RegionId) (r1 r2 : ArrayRegion) (i2 : Nat) (w : Word64)
    (hne : id1 ≠ id2)
    (hr1 : m.regions id1 = some r1)
    (hr2 : m.regions id2 = some r2)
    (hi2 : i2 < r2.cap)
    (hstore : m.storeWord (elemAddr r2.dataPtr i2) w = some m') :
    m'.loadAt r1.hdrAddr FLAT_OFF_META = m.loadAt r1.hdrAddr FLAT_OFF_META ∧
    m'.loadAt r1.hdrAddr FLAT_OFF_LEN  = m.loadAt r1.hdrAddr FLAT_OFF_LEN  ∧
    m'.loadAt r1.hdrAddr FLAT_OFF_DATA = m.loadAt r1.hdrAddr FLAT_OFF_DATA := by
  have hho : ∀ off, (off = FLAT_OFF_META ∨ off = FLAT_OFF_LEN ∨ off = FLAT_OFF_DATA) →
      r1.ownsAddr (addOffset r1.hdrAddr off) := by
    intro off hoff
    rcases hoff with rfl | rfl | rfl
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨?_, ?_, ?_⟩
  · exact zero_alias_store_preserves_other_region m m' hwf id1 id2 r1 r2
      (addOffset r1.hdrAddr FLAT_OFF_META) (elemAddr r2.dataPtr i2) w hne hr1 hr2
      (hho FLAT_OFF_META (Or.inl rfl)) (Or.inr ⟨i2, hi2, rfl⟩) hstore
  · exact zero_alias_store_preserves_other_region m m' hwf id1 id2 r1 r2
      (addOffset r1.hdrAddr FLAT_OFF_LEN) (elemAddr r2.dataPtr i2) w hne hr1 hr2
      (hho FLAT_OFF_LEN (Or.inr (Or.inl rfl))) (Or.inr ⟨i2, hi2, rfl⟩) hstore
  · exact zero_alias_store_preserves_other_region m m' hwf id1 id2 r1 r2
      (addOffset r1.hdrAddr FLAT_OFF_DATA) (elemAddr r2.dataPtr i2) w hne hr1 hr2
      (hho FLAT_OFF_DATA (Or.inr (Or.inr rfl))) (Or.inr ⟨i2, hi2, rfl⟩) hstore

/-! ============================================================================
    Part 2: Low-ZIR Loop IR, `@cryptosafe` / `#secret` Trace Model &
            Operational Semantics
    ============================================================================ -/

/-- Parameterized IEEE-754 binary64 arithmetic unit.
    Parameterizing over `F64Alu` makes every bit-exactness theorem hold universally
    for ANY IEEE-754 compliant arithmetic implementation and rounding mode. -/
structure F64Alu where
  fadd : F64Bits → F64Bits → F64Bits
  fsub : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits

/-- Secret taint flag matching `IrFunc.secret` in `ir_opt_f64_mem.zed` and
    `ir_opt_mem_licm_helpers.zed`. -/
abbrev SecretTag := Bool

/-- Function-level security metadata matching `IrFunc.cryptosafe`. -/
structure FuncMeta where
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Microarchitectural side-channel observation event for `@cryptosafe` (DOIT /
    constant-time) trace equivalence. Any change in memory-access addresses, access
    counts, branch outcomes, external call sequence, or trap behavior is observable. -/
inductive LeakEvent where
  | memLoad (addr : Addr)
  | memStore (addr : Addr)
  | memWipe (addr : Addr)
  | callExt (sym : Nat)
  | trap
  deriving DecidableEq, Repr

/-- External runtime call model for read-only vs. mutating calls. -/
structure ExtEnv where
  evalRO  : Nat → Val → Option Val
  evalMut : Nat → Val → MemState → Option (Val × MemState)

/-- Low-ZIR instruction subset faithfully modeling `ir_opt_f64_mem.zed` and
    `ir_opt_mem_licm_helpers.zed`. -/
inductive IrOp where
  | constI64 (dst : Reg) (imm : Word64)
  | constF64 (dst : Reg) (bits : F64Bits)
  | mov (dst : Reg) (src : Reg)
  | addI64 (dst : Reg) (a : Reg) (b : Reg)
  | addrElem (dst : Reg) (dataPtr : Reg) (idx : Reg)
  | fadd (dst : Reg) (a : Reg) (b : Reg)
  | fsub (dst : Reg) (a : Reg) (b : Reg)
  | fmul (dst : Reg) (a : Reg) (b : Reg)
  | f64FromBits (dst : Reg) (src : Reg)
  | f64ToBits (dst : Reg) (src : Reg)
  | callS1F64FromBits (dst : Reg) (src : Reg)
  | callS1F64ToBits (dst : Reg) (src : Reg)
  | callS1IntToU64Bits (dst : Reg) (src : Reg)
  | loadI64 (dst : Reg) (base : Reg) (off : Int)
  | loadF64 (dst : Reg) (base : Reg) (off : Int)
  | storeI64 (base : Reg) (off : Int) (val : Reg)
  | storeF64 (base : Reg) (off : Int) (val : Reg)
  | wipe (base : Reg) (off : Int)
  | callRO (dst : Reg) (sym : Nat) (arg : Reg)
  | callMut (dst : Reg) (sym : Nat) (arg : Reg)
  | rcDup (arr : Reg)
  deriving DecidableEq, Repr

/-- A Low-ZIR instruction annotated with its `#secret` taint bit. -/
structure TaggedInst where
  op  : IrOp
  sec : SecretTag
  deriving DecidableEq, Repr

/-- Returns the destination register written by `op`, if any. -/
def IrOp.dstReg? : IrOp → Option Reg
  | .constI64 d _ => some d
  | .constF64 d _ => some d
  | .mov d _ => some d
  | .addI64 d _ _ => some d
  | .addrElem d _ _ => some d
  | .fadd d _ _ => some d
  | .fsub d _ _ => some d
  | .fmul d _ _ => some d
  | .f64FromBits d _ => some d
  | .f64ToBits d _ => some d
  | .callS1F64FromBits d _ => some d
  | .callS1F64ToBits d _ => some d
  | .callS1IntToU64Bits d _ => some d
  | .loadI64 d _ _ => some d
  | .loadF64 d _ _ => some d
  | .storeI64 _ _ _ => none
  | .storeF64 _ _ _ => none
  | .wipe _ _ => none
  | .callRO d _ _ => some d
  | .callMut d _ _ => some d
  | .rcDup _ => none

/-- Returns the list of source registers read by `op`. -/
def IrOp.srcRegs : IrOp → List Reg
  | .constI64 _ _ => []
  | .constF64 _ _ => []
  | .mov _ s => [s]
  | .addI64 _ a b => [a, b]
  | .addrElem _ p i => [p, i]
  | .fadd _ a b => [a, b]
  | .fsub _ a b => [a, b]
  | .fmul _ a b => [a, b]
  | .f64FromBits _ s => [s]
  | .f64ToBits _ s => [s]
  | .callS1F64FromBits _ s => [s]
  | .callS1F64ToBits _ s => [s]
  | .callS1IntToU64Bits _ s => [s]
  | .loadI64 _ b _ => [b]
  | .loadF64 _ b _ => [b]
  | .storeI64 b _ v => [b, v]
  | .storeF64 b _ v => [b, v]
  | .wipe b _ => [b]
  | .callRO _ _ a => [a]
  | .callMut _ _ a => [a]
  | .rcDup a => [a]

/-- Execution state: register file, linear + region memory, and microarchitectural leak trace. -/
structure ExecState where
  regs  : RegFile
  mem   : MemState
  trace : List LeakEvent

/-- Execution outcome: normal completion with updated state, or trap with trace up to trap. -/
inductive ExecOutcome where
  | ok (st : ExecState)
  | trap (trace : List LeakEvent)

/-- Single-instruction operational semantics.
    Note: `rcDup arr` increments the refcount word at `arr - 16` (`FLAT_OFF_RC`) without
    touching any other address — matching why `ir_opt_mem_licm_helpers.zed` line 477
    forbids hoisting loads at offset `-16` (`gi(cf.imm, i, 0) != -16`) even in read-only
    loops that allow `s1_rc_dup`! -/
def stepInst (alu : F64Alu) (env : ExtEnv) (inst : TaggedInst) (st : ExecState) : ExecOutcome :=
  match inst.op with
  | .constI64 d imm =>
      .ok { st with regs := st.regs.set d (.vRaw64 imm) }
  | .constF64 d bits =>
      .ok { st with regs := st.regs.set d (.vF64 bits) }
  | .mov d s =>
      .ok { st with regs := st.regs.set d (st.regs.get s) }
  | .addI64 d a b =>
      match st.regs.get a, st.regs.get b with
      | .vRaw64 wa, .vRaw64 wb => .ok { st with regs := st.regs.set d (.vRaw64 (wa + wb)) }
      | _, _ => .trap (st.trace ++ [.trap])
  | .addrElem d p i =>
      match (st.regs.get p).asAddr?, st.regs.get i with
      | some base, .vRaw64 idx =>
          .ok { st with regs := st.regs.set d (.vPtr (elemAddr base idx.toNat)) }
      | _, _ => .trap (st.trace ++ [.trap])
  | .fadd d a b =>
      match st.regs.get a, st.regs.get b with
      | .vF64 fa, .vF64 fb => .ok { st with regs := st.regs.set d (.vF64 (alu.fadd fa fb)) }
      | _, _ => .trap (st.trace ++ [.trap])
  | .fsub d a b =>
      match st.regs.get a, st.regs.get b with
      | .vF64 fa, .vF64 fb => .ok { st with regs := st.regs.set d (.vF64 (alu.fsub fa fb)) }
      | _, _ => .trap (st.trace ++ [.trap])
  | .fmul d a b =>
      match st.regs.get a, st.regs.get b with
      | .vF64 fa, .vF64 fb => .ok { st with regs := st.regs.set d (.vF64 (alu.fmul fa fb)) }
      | _, _ => .trap (st.trace ++ [.trap])
  | .f64FromBits d s =>
      match st.regs.get s with
      | .vRaw64 w => .ok { st with regs := st.regs.set d (.vF64 (f64FromBits w)) }
      | _ => .trap (st.trace ++ [.trap])
  | .f64ToBits d s =>
      match st.regs.get s with
      | .vF64 f => .ok { st with regs := st.regs.set d (.vRaw64 (f64ToBits f)) }
      | _ => .trap (st.trace ++ [.trap])
  | .callS1F64FromBits d s =>
      match evalS1F64FromBits (st.regs.get s) with
      | some f => .ok { st with regs := st.regs.set d (.vF64 f) }
      | none => .trap (st.trace ++ [.trap])
  | .callS1F64ToBits d s =>
      match st.regs.get s with
      | .vF64 f => .ok { st with regs := st.regs.set d (evalS1F64ToBitsBoxed f) }
      | _ => .trap (st.trace ++ [.trap])
  | .callS1IntToU64Bits d s =>
      match evalS1IntToU64Bits (st.regs.get s) with
      | some w => .ok { st with regs := st.regs.set d (.vRaw64 w) }
      | none => .trap (st.trace ++ [.trap])
  | .loadI64 d b off =>
      match (st.regs.get b).asAddr? with
      | some base =>
          let addr := addOffset base off
          match st.mem.loadWord addr with
          | some w =>
              .ok { regs := st.regs.set d (.vRaw64 w),
                    mem := st.mem,
                    trace := st.trace ++ [.memLoad addr] }
          | none => .trap (st.trace ++ [.memLoad addr, .trap])
      | none => .trap (st.trace ++ [.trap])
  | .loadF64 d b off =>
      match (st.regs.get b).asAddr? with
      | some base =>
          let addr := addOffset base off
          match st.mem.loadWord addr with
          | some w =>
              .ok { regs := st.regs.set d (.vF64 (f64FromBits w)),
                    mem := st.mem,
                    trace := st.trace ++ [.memLoad addr] }
          | none => .trap (st.trace ++ [.memLoad addr, .trap])
      | none => .trap (st.trace ++ [.trap])
  | .storeI64 b off v =>
      match (st.regs.get b).asAddr?, st.regs.get v with
      | some base, .vRaw64 w =>
          let addr := addOffset base off
          match st.mem.storeWord addr w with
          | some m' =>
              .ok { regs := st.regs,
                    mem := m',
                    trace := st.trace ++ [.memStore addr] }
          | none => .trap (st.trace ++ [.memStore addr, .trap])
      | _, _ => .trap (st.trace ++ [.trap])
  | .storeF64 b off v =>
      match (st.regs.get b).asAddr?, st.regs.get v with
      | some base, .vF64 f =>
          let addr := addOffset base off
          match st.mem.storeWord addr (f64ToBits f) with
          | some m' =>
              .ok { regs := st.regs,
                    mem := m',
                    trace := st.trace ++ [.memStore addr] }
          | none => .trap (st.trace ++ [.memStore addr, .trap])
      | _, _ => .trap (st.trace ++ [.trap])
  | .wipe b off =>
      match (st.regs.get b).asAddr? with
      | some base =>
          let addr := addOffset base off
          match st.mem.wipeWord addr with
          | some m' =>
              .ok { regs := st.regs,
                    mem := m',
                    trace := st.trace ++ [.memWipe addr] }
          | none => .trap (st.trace ++ [.memWipe addr, .trap])
      | none => .trap (st.trace ++ [.trap])
  | .callRO d sym a =>
      match env.evalRO sym (st.regs.get a) with
      | some v =>
          .ok { regs := st.regs.set d v,
                mem := st.mem,
                trace := st.trace ++ [.callExt sym] }
      | none => .trap (st.trace ++ [.callExt sym, .trap])
  | .callMut d sym a =>
      match env.evalMut sym (st.regs.get a) st.mem with
      | some (v, m') =>
          .ok { regs := st.regs.set d v,
                mem := m',
                trace := st.trace ++ [.callExt sym] }
      | none => .trap (st.trace ++ [.callExt sym, .trap])
  | .rcDup a =>
      match (st.regs.get a).asAddr? with
      | some base =>
          let rcAddr := addOffset base FLAT_OFF_RC
          match st.mem.loadWord rcAddr with
          | some curRc =>
              match st.mem.storeWord rcAddr (curRc + 1#64) with
              | some m' =>
                  .ok { regs := st.regs,
                        mem := m',
                        trace := st.trace ++ [.memLoad rcAddr, .memStore rcAddr] }
              | none => .trap (st.trace ++ [.memLoad rcAddr, .trap])
          | none => .trap (st.trace ++ [.memLoad rcAddr, .trap])
      | none => .trap (st.trace ++ [.trap])

/-- Executes a sequential list of tagged instructions. -/
def execSeq (alu : F64Alu) (env : ExtEnv) : List TaggedInst → ExecState → ExecOutcome
  | [], st => .ok st
  | i :: rest, st =>
      match stepInst alu env i st with
      | .ok st' => execSeq alu env rest st'
      | .trap tr => .trap tr

/-- Executes a loop body `n` times sequentially. -/
def execLoopN (alu : F64Alu) (env : ExtEnv) (body : List TaggedInst) :
    Nat → ExecState → ExecOutcome
  | 0, st => .ok st
  | n + 1, st =>
      match execSeq alu env body st with
      | .ok st' => execLoopN alu env body n st'
      | .trap tr => .trap tr

/-- A structured loop with a unique dominating `IR_JMP` preheader and body. -/
structure LoopFunc where
  metaInfo  : FuncMeta
  preheader : List TaggedInst
  body      : List TaggedInst
  deriving DecidableEq, Repr

/-- Executes a structured loop function for `n` iterations: preheader followed by `n` body runs. -/
def execLoopFunc (alu : F64Alu) (env : ExtEnv) (fn : LoopFunc) (n : Nat) (st : ExecState) :
    ExecOutcome :=
  match execSeq alu env fn.preheader st with
  | .ok stPre => execLoopN alu env fn.body n stPre
  | .trap tr => .trap tr

theorem execSeq_append (alu : F64Alu) (env : ExtEnv) (xs ys : List TaggedInst) (st : ExecState) :
    execSeq alu env (xs ++ ys) st =
      match execSeq alu env xs st with
      | .ok st' => execSeq alu env ys st'
      | .trap tr => .trap tr := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, execSeq]
      cases h : stepInst alu env x st with
      | ok st' => exact ih st'
      | trap tr => rfl

theorem execLoopN_zero (alu : F64Alu) (env : ExtEnv) (body : List TaggedInst) (st : ExecState) :
    execLoopN alu env body 0 st = .ok st := rfl

theorem execLoopN_succ (alu : F64Alu) (env : ExtEnv) (body : List TaggedInst) (n : Nat)
    (st : ExecState) :
    execLoopN alu env body (n + 1) st =
      match execSeq alu env body st with
      | .ok st' => execLoopN alu env body n st'
      | .trap tr => .trap tr := rfl

/-! ============================================================================
    Part 3: Bitcast Lowering, Roundtrip Cancellation & Direct `load_f64`/`store_f64`
            Fusion Soundness (`ir_opt_f64_mem.zed`)
    ============================================================================ -/

/-- Register-file equivalence up to a dead temporary register `tmp` (whose single use
    was eliminated by fusion or roundtrip cancellation). -/
def RegsEqExcept (tmp : Reg) (rf1 rf2 : RegFile) : Prop :=
  ∀ r, r ≠ tmp → rf1.get r = rf2.get r

/-- Execution-state equivalence up to a dead temporary register `tmp` (preserving
    exact memory and all other registers). -/
def StateEqExcept (tmp : Reg) (s1 s2 : ExecState) : Prop :=
  s1.mem = s2.mem ∧ RegsEqExcept tmp s1.regs s2.regs

/-- Strict state + trace equivalence up to a dead temporary register `tmp`. -/
def StateTraceEqExcept (tmp : Reg) (s1 s2 : ExecState) : Prop :=
  s1.mem = s2.mem ∧ s1.trace = s2.trace ∧ RegsEqExcept tmp s1.regs s2.regs

theorem regsEqExcept_refl (tmp : Reg) (rf : RegFile) : RegsEqExcept tmp rf rf := by
  intro r _
  rfl

theorem regsEqExcept_set_both (tmp d : Reg) (rf1 rf2 : RegFile) (v : Val)
    (heq : RegsEqExcept tmp rf1 rf2) :
    RegsEqExcept tmp (rf1.set d v) (rf2.set d v) := by
  intro r hr
  by_cases hd : d = r
  · subst hd
    simp [RegFile.get_set_same]
  · rw [RegFile.get_set_other rf1 d r v hd, RegFile.get_set_other rf2 d r v hd]
    exact heq r hr

theorem regsEqExcept_set_tmp_left (tmp : Reg) (rf1 rf2 : RegFile) (v : Val)
    (heq : RegsEqExcept tmp rf1 rf2) :
    RegsEqExcept tmp (rf1.set tmp v) rf2 := by
  intro r hr
  rw [RegFile.get_set_other rf1 tmp r v (Ne.symm hr)]
  exact heq r hr

/-! ### 3.1 `rw_calls` Soundness (`s1_f64_from_bits`, `s1_int_to_u64_bits`, `s1_f64_to_bits`) -/

/-- Rewriting `callS1F64FromBits dst src` to `f64FromBits dst src` is bit-exact and
    trace-identical whenever `src` holds a raw 64-bit word (justified by `f64_compute_raw`). -/
theorem rw_s1_f64_from_bits_sound (alu : F64Alu) (env : ExtEnv)
    (dst src : Reg) (sec : SecretTag) (st : ExecState) (w : Word64)
    (hraw : st.regs.get src = .vRaw64 w) :
    stepInst alu env ⟨.callS1F64FromBits dst src, sec⟩ st =
    stepInst alu env ⟨.f64FromBits dst src, sec⟩ st := by
  simp [stepInst, hraw, evalS1F64FromBits]

/-- Eliding `callS1IntToU64Bits dst src` to `mov dst src` (or aliasing `dst -> src`)
    is bit-exact and trace-identical whenever `src` already holds a raw 64-bit word. -/
theorem rw_s1_int_to_u64_bits_elide_sound (alu : F64Alu) (env : ExtEnv)
    (dst src : Reg) (sec : SecretTag) (st : ExecState) (w : Word64)
    (hraw : st.regs.get src = .vRaw64 w) :
    stepInst alu env ⟨.callS1IntToU64Bits dst src, sec⟩ st =
    stepInst alu env ⟨.mov dst src, sec⟩ st := by
  simp [stepInst, hraw, evalS1IntToU64Bits]

/-- Rewriting `callS1F64ToBits dst src` to `f64ToBits dst src` produces a `RawUseEq`
    value at `dst` and leaves all other registers, memory, and trace identical. -/
theorem rw_s1_f64_to_bits_raw_safe_sound (alu : F64Alu) (env : ExtEnv)
    (dst src : Reg) (sec : SecretTag) (st : ExecState) (f : F64Bits)
    (hf64 : st.regs.get src = .vF64 f) :
    ∃ s1 s2,
      stepInst alu env ⟨.callS1F64ToBits dst src, sec⟩ st = .ok s1 ∧
      stepInst alu env ⟨.f64ToBits dst src, sec⟩ st = .ok s2 ∧
      s1.mem = s2.mem ∧
      s1.trace = s2.trace ∧
      RawUseEq (s1.regs.get dst) (s2.regs.get dst) ∧
      RegsEqExcept dst s1.regs s2.regs := by
  refine ⟨{ st with regs := st.regs.set dst (evalS1F64ToBitsBoxed f) },
          { st with regs := st.regs.set dst (.vRaw64 (f64ToBits f)) }, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp [stepInst, hf64]
  · simp [stepInst, hf64]
  · rw [RegFile.get_set_same, RegFile.get_set_same]
    exact evalS1F64ToBits_rawUseEq f
  · intro r hr
    rw [RegFile.get_set_other _ dst r _ (Ne.symm hr), RegFile.get_set_other _ dst r _ (Ne.symm hr)]

/-! ### 3.2 Bit-Exact Roundtrip Cancellation (`cancel_rt`) -/

/-- `f64ToBits tmp x; f64FromBits dst tmp` cancels to `mov dst x` bit-for-bit for every
    IEEE-754 `f64` pattern `x` (including `-0.0`, subnormals, `sNaN`, `qNaN`, payloads). -/
theorem cancel_from_to_roundtrip_exec (alu : F64Alu) (env : ExtEnv)
    (tmp dst src : Reg) (sec1 sec2 : SecretTag) (st : ExecState) (f : F64Bits)
    (hf64 : st.regs.get src = .vF64 f) :
    ∃ sOrig sOpt,
      execSeq alu env [⟨.f64ToBits tmp src, sec1⟩, ⟨.f64FromBits dst tmp, sec2⟩] st = .ok sOrig ∧
      execSeq alu env [⟨.mov dst src, sec1 || sec2⟩] st = .ok sOpt ∧
      StateTraceEqExcept tmp sOrig sOpt ∧
      sOrig.regs.get dst = .vF64 f ∧
      sOpt.regs.get dst = .vF64 f := by
  refine ⟨{ st with regs := (st.regs.set tmp (.vRaw64 (f64ToBits f))).set dst (.vF64 (f64FromBits (f64ToBits f))) },
          { st with regs := st.regs.set dst (.vF64 f) }, ?_, ?_, ?_, ?_, ?_⟩
  · simp [execSeq, stepInst, hf64, RegFile.get_set_same]
  · simp [execSeq, stepInst, hf64]
  · refine ⟨rfl, rfl, ?_⟩
    intro r hr
    by_cases hdr : dst = r
    · subst hdr
      rw [RegFile.get_set_same, RegFile.get_set_same, f64FromBits_toBits]
    · rw [RegFile.get_set_other _ dst r _ hdr, RegFile.get_set_other _ tmp r _ (Ne.symm hr),
          RegFile.get_set_other _ dst r _ hdr]
  · rw [RegFile.get_set_same, f64FromBits_toBits]
  · rw [RegFile.get_set_same]

/-- Dual roundtrip: `f64FromBits tmp w; f64ToBits dst tmp` cancels to `mov dst w`
    bit-for-bit for every 64-bit word `w`. -/
theorem cancel_to_from_roundtrip_exec (alu : F64Alu) (env : ExtEnv)
    (tmp dst src : Reg) (sec1 sec2 : SecretTag) (st : ExecState) (w : Word64)
    (hraw : st.regs.get src = .vRaw64 w) :
    ∃ sOrig sOpt,
      execSeq alu env [⟨.f64FromBits tmp src, sec1⟩, ⟨.f64ToBits dst tmp, sec2⟩] st = .ok sOrig ∧
      execSeq alu env [⟨.mov dst src, sec1 || sec2⟩] st = .ok sOpt ∧
      StateTraceEqExcept tmp sOrig sOpt ∧
      sOrig.regs.get dst = .vRaw64 w ∧
      sOpt.regs.get dst = .vRaw64 w := by
  refine ⟨{ st with regs := (st.regs.set tmp (.vF64 (f64FromBits w))).set dst (.vRaw64 (f64ToBits (f64FromBits w))) },
          { st with regs := st.regs.set dst (.vRaw64 w) }, ?_, ?_, ?_, ?_, ?_⟩
  · simp [execSeq, stepInst, hraw, RegFile.get_set_same]
  · simp [execSeq, stepInst, hraw]
  · refine ⟨rfl, rfl, ?_⟩
    intro r hr
    by_cases hdr : dst = r
    · subst hdr
      rw [RegFile.get_set_same, RegFile.get_set_same, f64ToBits_fromBits]
    · rw [RegFile.get_set_other _ dst r _ hdr, RegFile.get_set_other _ tmp r _ (Ne.symm hr),
          RegFile.get_set_other _ dst r _ hdr]
  · rw [RegFile.get_set_same, f64ToBits_fromBits]
  · rw [RegFile.get_set_same]

/-! ### 3.3 Direct `load_f64` & `store_f64` Fusion (`fuse_mem`) -/

/-- Predicate: instruction `op` does not write to register `r`. -/
def OpNotWritesReg (r : Reg) (op : IrOp) : Prop :=
  op.dstReg? ≠ some r

/-- Predicate: instruction `op` does not read register `r`. -/
def OpNotReadsReg (r : Reg) (op : IrOp) : Prop :=
  r ∉ op.srcRegs

/-- Predicate: instruction `op` is pure memory-read-only (never mutates `MemState`).
    Matches `o != store_i64 && o != store_f64 && o != wipe && !ir_is_call(o)` in `fuse_mem`. -/
def IsPureMemReadOnlyOp : IrOp → Bool
  | .storeI64 _ _ _ => false
  | .storeF64 _ _ _ => false
  | .wipe _ _ => false
  | .callRO _ _ _ => false
  | .callMut _ _ _ => false
  | .rcDup _ => false
  | _ => true

/-- Clean intervening window between `loadI64 w base off` and `f64FromBits dst w` in `fuse_mem`:
    every intervening instruction is memory-read-only, does not overwrite `base` or `w`,
    and does not read `w` (single-use `uses[w] == 1`). -/
def IsCleanFuseWindow (w base : Reg) (mid : List TaggedInst) : Prop :=
  ∀ inst ∈ mid,
    IsPureMemReadOnlyOp inst.op = true ∧
    OpNotWritesReg base inst.op ∧
    OpNotWritesReg w inst.op ∧
    OpNotReadsReg w inst.op

/-- Any pure memory-read-only instruction preserves `st.mem` identically. -/
theorem pureMemRO_step_preserves_mem (alu : F64Alu) (env : ExtEnv)
    (inst : TaggedInst) (st st' : ExecState)
    (hro : IsPureMemReadOnlyOp inst.op = true)
    (hstep : stepInst alu env inst st = .ok st') :
    st'.mem = st.mem := by
  rcases inst with ⟨op, sec⟩
  cases op <;> simp [IsPureMemReadOnlyOp] at hro
  all_goals
    unfold stepInst at hstep
    dsimp only at hstep
    repeat (split at hstep <;> try contradiction)
    cases hstep
    rfl

/-- Any instruction not writing register `r` preserves `st.regs.get r`. -/
theorem step_preserves_unwritten_reg (alu : F64Alu) (env : ExtEnv)
    (inst : TaggedInst) (st st' : ExecState) (r : Reg)
    (hnw : OpNotWritesReg r inst.op)
    (hstep : stepInst alu env inst st = .ok st') :
    st'.regs.get r = st.regs.get r := by
  rcases inst with ⟨op, sec⟩
  cases op <;> unfold OpNotWritesReg IrOp.dstReg? at hnw
  all_goals
    unfold stepInst at hstep
    dsimp only at hstep
    repeat (split at hstep <;> try contradiction)
    cases hstep
    try rfl
    try (apply RegFile.get_set_other; intro heq; apply hnw; simp [heq])

/-- Any instruction not reading `tmp` and not writing `tmp` commutes with `StateEqExcept tmp`. -/
theorem step_respects_stateEqExcept (alu : F64Alu) (env : ExtEnv)
    (inst : TaggedInst) (tmp : Reg) (s1 s2 : ExecState)
    (hsim : StateEqExcept tmp s1 s2)
    (hnr : OpNotReadsReg tmp inst.op)
    (_hnw : OpNotWritesReg tmp inst.op) :
    (∀ s1', stepInst alu env inst s1 = .ok s1' →
      ∃ s2', stepInst alu env inst s2 = .ok s2' ∧ StateEqExcept tmp s1' s2') ∧
    (∀ tr1, stepInst alu env inst s1 = .trap tr1 →
      ∃ tr2, stepInst alu env inst s2 = .trap tr2) := by
  rcases hsim with ⟨hmem, hregs⟩
  rcases inst with ⟨op, sec⟩
  have hget : ∀ r, r ∈ op.srcRegs → s1.regs.get r = s2.regs.get r := by
    intro r hr
    apply hregs
    intro heq
    subst heq
    exact hnr hr
  cases op
  case constI64 d imm =>
    exact ⟨fun _ h => by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩,
           fun _ h => by cases h⟩
  case constF64 d bits =>
    exact ⟨fun _ h => by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩,
           fun _ h => by cases h⟩
  case mov d s =>
    have hs := hget s (by simp [IrOp.srcRegs])
    simp only [stepInst, hs]
    exact ⟨fun _ h => by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩,
           fun _ h => by cases h⟩
  case addI64 d a b =>
    have ha := hget a (by simp [IrOp.srcRegs])
    have hb := hget b (by simp [IrOp.srcRegs])
    simp only [stepInst, ha, hb]
    cases s2.regs.get a <;> cases s2.regs.get b <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case addrElem d p i =>
    have hp := hget p (by simp [IrOp.srcRegs])
    have hi := hget i (by simp [IrOp.srcRegs])
    simp only [stepInst, hp, hi]
    cases (s2.regs.get p).asAddr? <;> cases s2.regs.get i <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case fadd d a b =>
    have ha := hget a (by simp [IrOp.srcRegs])
    have hb := hget b (by simp [IrOp.srcRegs])
    simp only [stepInst, ha, hb]
    cases s2.regs.get a <;> cases s2.regs.get b <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case fsub d a b =>
    have ha := hget a (by simp [IrOp.srcRegs])
    have hb := hget b (by simp [IrOp.srcRegs])
    simp only [stepInst, ha, hb]
    cases s2.regs.get a <;> cases s2.regs.get b <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case fmul d a b =>
    have ha := hget a (by simp [IrOp.srcRegs])
    have hb := hget b (by simp [IrOp.srcRegs])
    simp only [stepInst, ha, hb]
    cases s2.regs.get a <;> cases s2.regs.get b <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case f64FromBits d s =>
    have hs := hget s (by simp [IrOp.srcRegs])
    simp only [stepInst, hs]
    cases s2.regs.get s <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case f64ToBits d s =>
    have hs := hget s (by simp [IrOp.srcRegs])
    simp only [stepInst, hs]
    cases s2.regs.get s <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case callS1F64FromBits d s =>
    have hs := hget s (by simp [IrOp.srcRegs])
    simp only [stepInst, hs]
    cases evalS1F64FromBits (s2.regs.get s) <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case callS1F64ToBits d s =>
    have hs := hget s (by simp [IrOp.srcRegs])
    simp only [stepInst, hs]
    cases s2.regs.get s <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case callS1IntToU64Bits d s =>
    have hs := hget s (by simp [IrOp.srcRegs])
    simp only [stepInst, hs]
    cases evalS1IntToU64Bits (s2.regs.get s) <;> dsimp only
    all_goals first
      | exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, hmem, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
      | exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
  case loadI64 d b off =>
    have hb := hget b (by simp [IrOp.srcRegs])
    simp only [stepInst, hb, hmem]
    cases (s2.regs.get b).asAddr? with
    | none => dsimp only; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    | some base =>
      dsimp only
      cases s2.mem.loadWord (addOffset base off) <;> dsimp only
      · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
      · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
  case loadF64 d b off =>
    have hb := hget b (by simp [IrOp.srcRegs])
    simp only [stepInst, hb, hmem]
    cases (s2.regs.get b).asAddr? with
    | none => dsimp only; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    | some base =>
      dsimp only
      cases s2.mem.loadWord (addOffset base off) <;> dsimp only
      · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
      · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
  case storeI64 b off v =>
    have hb := hget b (by simp [IrOp.srcRegs])
    have hv := hget v (by simp [IrOp.srcRegs])
    simp only [stepInst, hb, hv, hmem]
    cases (s2.regs.get b).asAddr? <;> cases s2.regs.get v <;> dsimp only
    all_goals try exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    rename_i base w
    cases s2.mem.storeWord (addOffset base off) w <;> dsimp only
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, hregs⟩), fun _ h => (by cases h)⟩
  case storeF64 b off v =>
    have hb := hget b (by simp [IrOp.srcRegs])
    have hv := hget v (by simp [IrOp.srcRegs])
    simp only [stepInst, hb, hv, hmem]
    cases (s2.regs.get b).asAddr? <;> cases s2.regs.get v <;> dsimp only
    all_goals try exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    rename_i base f
    cases s2.mem.storeWord (addOffset base off) (f64ToBits f) <;> dsimp only
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, hregs⟩), fun _ h => (by cases h)⟩
  case wipe b off =>
    have hb := hget b (by simp [IrOp.srcRegs])
    simp only [stepInst, hb, hmem]
    cases (s2.regs.get b).asAddr? with
    | none => dsimp only; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    | some base =>
      dsimp only
      cases s2.mem.wipeWord (addOffset base off) <;> dsimp only
      · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
      · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, hregs⟩), fun _ h => (by cases h)⟩
  case callRO d sym a =>
    have ha := hget a (by simp [IrOp.srcRegs])
    simp only [stepInst, ha, hmem]
    cases env.evalRO sym (s2.regs.get a) <;> dsimp only
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
  case callMut d sym a =>
    have ha := hget a (by simp [IrOp.srcRegs])
    simp only [stepInst, ha, hmem]
    cases env.evalMut sym (s2.regs.get a) s2.mem <;> dsimp only
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, regsEqExcept_set_both tmp d _ _ _ hregs⟩), fun _ h => (by cases h)⟩
  case rcDup a =>
    have ha := hget a (by simp [IrOp.srcRegs])
    simp only [stepInst, ha, hmem]
    cases (s2.regs.get a).asAddr? with
    | none => dsimp only; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
    | some base =>
      dsimp only
      cases s2.mem.loadWord (addOffset base FLAT_OFF_RC) with
      | none => dsimp only; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
      | some curRc =>
        dsimp only
        cases s2.mem.storeWord (addOffset base FLAT_OFF_RC) (curRc + 1#64) <;> dsimp only
        · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl⟩)⟩
        · exact ⟨fun _ h => (by cases h; exact ⟨_, rfl, rfl, hregs⟩), fun _ h => (by cases h)⟩

/-- Lifting `step_respects_stateEqExcept` to an entire clean instruction window. -/
theorem clean_window_respects_stateEqExcept (alu : F64Alu) (env : ExtEnv)
    (w base : Reg) (mid : List TaggedInst) (s1 s2 : ExecState)
    (hclean : IsCleanFuseWindow w base mid)
    (hsim : StateEqExcept w s1 s2) :
    (∀ s1', execSeq alu env mid s1 = .ok s1' →
      ∃ s2', execSeq alu env mid s2 = .ok s2' ∧
        StateEqExcept w s1' s2' ∧
        s1'.mem = s1.mem ∧ s2'.mem = s2.mem ∧
        s1'.regs.get base = s1.regs.get base ∧
        s1'.regs.get w = s1.regs.get w) ∧
    (∀ tr1, execSeq alu env mid s1 = .trap tr1 →
      ∃ tr2, execSeq alu env mid s2 = .trap tr2) := by
  induction mid generalizing s1 s2 with
  | nil =>
      constructor
      · intro s1' hs1
        cases hs1
        exact ⟨s2, rfl, hsim, rfl, rfl, rfl, rfl⟩
      · intro tr1 hs1
        cases hs1
  | cons inst rest ih =>
      have hhd := hclean inst (List.mem_cons_self ..)
      have htl : IsCleanFuseWindow w base rest := fun x hx => hclean x (List.mem_cons_of_mem _ hx)
      have hstep := step_respects_stateEqExcept alu env inst w s1 s2 hsim hhd.2.2.2 hhd.2.2.1
      constructor
      · intro s1' hs1
        simp only [execSeq] at hs1 ⊢
        cases h1 : stepInst alu env inst s1 with
        | trap tr =>
            rw [h1] at hs1
            contradiction
        | ok s1m =>
            rw [h1] at hs1
            rcases hstep.1 s1m h1 with ⟨s2m, h2, hsimM⟩
            rw [h2]
            rcases (ih s1m s2m htl hsimM).1 s1' hs1 with ⟨s2', hs2, hsim', hm1, hm2, hb1, hw1⟩
            have hm1m := pureMemRO_step_preserves_mem alu env inst s1 s1m hhd.1 h1
            have hm2m := pureMemRO_step_preserves_mem alu env inst s2 s2m hhd.1 h2
            have hb1m := step_preserves_unwritten_reg alu env inst s1 s1m base hhd.2.1 h1
            have hw1m := step_preserves_unwritten_reg alu env inst s1 s1m w hhd.2.2.1 h1
            exact ⟨s2', hs2, hsim', hm1.trans hm1m, hm2.trans hm2m, hb1.trans hb1m, hw1.trans hw1m⟩
      · intro tr1 hs1
        simp only [execSeq] at hs1 ⊢
        cases h1 : stepInst alu env inst s1 with
        | trap tr =>
            rw [h1] at hs1
            rcases hstep.2 tr h1 with ⟨tr2, h2⟩
            rw [h2]
            exact ⟨tr2, rfl⟩
        | ok s1m =>
            rw [h1] at hs1
            rcases hstep.1 s1m h1 with ⟨s2m, h2, hsimM⟩
            rw [h2]
            exact (ih s1m s2m htl hsimM).2 tr1 hs1

/-- **Direct `load_f64` Fusion Soundness (`fuse_mem` lines 257-276)**:
    Fusing `[loadI64 w base off] ++ mid ++ [f64FromBits dst w]` into
    `mid ++ [loadF64 dst base off]` (with joined secret tag `secL || secC`) is bit-exact
    on `mem` and every register `r ≠ w` (including `dst` holding the exact `F64Bits`)
    whenever `mid` is a clean fuse window and the load succeeds. -/
theorem fuse_load_f64_sound (alu : F64Alu) (env : ExtEnv)
    (w dst base : Reg) (off : Int) (secL secC : SecretTag)
    (mid : List TaggedInst) (st : ExecState)
    (addrBase : Addr) (word : Word64)
    (hbase : (st.regs.get base).asAddr? = some addrBase)
    (hload : st.mem.loadWord (addOffset addrBase off) = some word)
    (hclean : IsCleanFuseWindow w base mid)
    (hwb : w ≠ base) :
    ∀ sOrig,
      execSeq alu env ([⟨.loadI64 w base off, secL⟩] ++ mid ++ [⟨.f64FromBits dst w, secC⟩]) st = .ok sOrig →
      ∃ sOpt,
        execSeq alu env (mid ++ [⟨.loadF64 dst base off, secL || secC⟩]) st = .ok sOpt ∧
        StateEqExcept w sOrig sOpt ∧
        sOrig.regs.get dst = .vF64 (f64FromBits word) ∧
        sOpt.regs.get dst = .vF64 (f64FromBits word) := by
  intro sOrig hOrig
  rw [List.append_assoc, execSeq_append] at hOrig
  simp only [execSeq, stepInst, hbase, hload] at hOrig
  let st1 : ExecState := ⟨st.regs.set w (.vRaw64 word), st.mem, st.trace ++ [.memLoad (addOffset addrBase off)]⟩
  change execSeq alu env (mid ++ [⟨.f64FromBits dst w, secC⟩]) st1 = .ok sOrig at hOrig
  rw [execSeq_append] at hOrig
  cases hmid1 : execSeq alu env mid st1 with
  | trap tr =>
      rw [hmid1] at hOrig
      contradiction
  | ok s1m =>
      rw [hmid1] at hOrig
      have hsim0 : StateEqExcept w st1 st := by
        refine ⟨rfl, ?_⟩
        exact regsEqExcept_set_tmp_left w st.regs st.regs (.vRaw64 word) (regsEqExcept_refl w st.regs)
      rcases (clean_window_respects_stateEqExcept alu env w base mid st1 st hclean hsim0).1 s1m hmid1 with
        ⟨s2m, hmid2, hsimM, hm1, hm2, hb1, hw1⟩
      have hwVal : s1m.regs.get w = .vRaw64 word := by
        rw [hw1]
        exact RegFile.get_set_same st.regs w (.vRaw64 word)
      simp only [execSeq, stepInst, hwVal] at hOrig
      cases hOrig
      have hbase2 : (s2m.regs.get base).asAddr? = some addrBase := by
        have hgb : s1m.regs.get base = s2m.regs.get base := hsimM.2 base (Ne.symm hwb)
        rw [← hgb, hb1]
        have hst1b : st1.regs.get base = st.regs.get base :=
          RegFile.get_set_other st.regs w base (.vRaw64 word) hwb
        rw [hst1b]
        exact hbase
      have hload2 : s2m.mem.loadWord (addOffset addrBase off) = some word := by
        rw [hm2]
        exact hload
      rw [execSeq_append, hmid2]
      simp only [execSeq, stepInst, hbase2, hload2]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · refine ⟨hsimM.1, ?_⟩
        exact regsEqExcept_set_both w dst s1m.regs s2m.regs (.vF64 (f64FromBits word)) hsimM.2
      · exact RegFile.get_set_same s1m.regs dst (.vF64 (f64FromBits word))
      · exact RegFile.get_set_same s2m.regs dst (.vF64 (f64FromBits word))

/-- **Direct `store_f64` Fusion Soundness (`fuse_mem` lines 278-290)**:
    Fusing `[f64ToBits bv src, storeI64 base off bv]` into `[storeF64 base off src]`
    (when `base ≠ bv` and `src ≠ bv`) produces bit-identical `mem`, identical `trace`,
    and identical registers on all `r ≠ bv`. -/
theorem fuse_store_f64_sound (alu : F64Alu) (env : ExtEnv)
    (bv base src : Reg) (off : Int) (secC secS : SecretTag) (st : ExecState)
    (addrBase : Addr) (f : F64Bits) (m' : MemState)
    (hbase : (st.regs.get base).asAddr? = some addrBase)
    (hsrc : st.regs.get src = .vF64 f)
    (hstore : st.mem.storeWord (addOffset addrBase off) (f64ToBits f) = some m')
    (hneBase : bv ≠ base) :
    ∃ sOrig sOpt,
      execSeq alu env [⟨.f64ToBits bv src, secC⟩, ⟨.storeI64 base off bv, secS⟩] st = .ok sOrig ∧
      execSeq alu env [⟨.storeF64 base off src, secC || secS⟩] st = .ok sOpt ∧
      StateTraceEqExcept bv sOrig sOpt ∧
      sOrig.mem = m' ∧
      sOpt.mem = m' := by
  have hbAfter : ((st.regs.set bv (.vRaw64 (f64ToBits f))).get base).asAddr? = some addrBase := by
    rw [RegFile.get_set_other st.regs bv base (.vRaw64 (f64ToBits f)) hneBase]
    exact hbase
  refine ⟨{ regs := st.regs.set bv (.vRaw64 (f64ToBits f)),
            mem := m',
            trace := st.trace ++ [.memStore (addOffset addrBase off)] },
          { regs := st.regs,
            mem := m',
            trace := st.trace ++ [.memStore (addOffset addrBase off)] },
          ?_, ?_, ?_, rfl, rfl⟩
  · simp [execSeq, stepInst, hsrc, hbAfter, RegFile.get_set_same, hstore]
  · simp [execSeq, stepInst, hbase, hsrc, hstore]
  · refine ⟨rfl, rfl, ?_⟩
    exact regsEqExcept_set_tmp_left bv st.regs st.regs (.vRaw64 (f64ToBits f)) (regsEqExcept_refl bv st.regs)

/-- Secret-tag join preserves secret taint: if either fused instruction is `#secret`,
    the fused instruction is `#secret`. -/
theorem fuse_secret_join_preserves_taint (sec1 sec2 : SecretTag) :
    (sec1 = true ∨ sec2 = true) → (sec1 || sec2) = true := by
  intro h
  rcases h with rfl | rfl <;> simp

/-! ============================================================================
    Part 4: Read-Only Loop & Zero-Value-Aliasing Disjoint-Write Invariance
    ============================================================================ -/

/-- Strictly read-only instruction predicate (matching `licm_is_readonly` in
    `ir_opt_mem_licm_helpers.zed` — zero stores, zero wipes, zero mutating calls,
    zero RC mutations; read-only calls like `s1_arr_len` are allowed). -/
def IsStrictROOp : IrOp → Bool
  | .storeI64 _ _ _ => false
  | .storeF64 _ _ _ => false
  | .wipe _ _ => false
  | .callMut _ _ _ => false
  | .rcDup _ => false
  | _ => true

/-- Read-only loop instruction predicate matching `find_ro_loops` in
    `ir_opt_mem_licm_helpers.zed` lines 301-304: allows `s1_rc_dup` (`rcDup`) and
    read-only external calls (`callRO`), forbidding `store_i64`, `store_f64`, `wipe`,
    and mutating calls. -/
def IsRoLoopOp : IrOp → Bool
  | .storeI64 _ _ _ => false
  | .storeF64 _ _ _ => false
  | .wipe _ _ => false
  | .callMut _ _ _ => false
  | _ => true

/-- A sequence of instructions is strictly read-only. -/
def IsStrictROSeq (xs : List TaggedInst) : Prop :=
  ∀ inst ∈ xs, IsStrictROOp inst.op = true

/-- A sequence of instructions is a `find_ro_loops` read-only loop body (may contain `rcDup`). -/
def IsRoLoopSeq (xs : List TaggedInst) : Prop :=
  ∀ inst ∈ xs, IsRoLoopOp inst.op = true

/-- Register `r` is never written by any instruction in `xs`. -/
def SeqNotWritesReg (r : Reg) (xs : List TaggedInst) : Prop :=
  ∀ inst ∈ xs, OpNotWritesReg r inst.op

/-- Every strictly read-only instruction preserves `st.mem` identically. -/
theorem strictRO_step_preserves_mem (alu : F64Alu) (env : ExtEnv)
    (inst : TaggedInst) (st st' : ExecState)
    (hro : IsStrictROOp inst.op = true)
    (hstep : stepInst alu env inst st = .ok st') :
    st'.mem = st.mem := by
  rcases inst with ⟨op, sec⟩
  cases op <;> simp [IsStrictROOp] at hro
  all_goals
    unfold stepInst at hstep
    dsimp only at hstep
    repeat (split at hstep <;> try contradiction)
    cases hstep
    rfl

/-- Every strictly read-only sequence preserves `st.mem` identically. -/
theorem strictRO_seq_preserves_mem (alu : F64Alu) (env : ExtEnv)
    (xs : List TaggedInst) (st st' : ExecState)
    (hro : IsStrictROSeq xs)
    (hexec : execSeq alu env xs st = .ok st') :
    st'.mem = st.mem := by
  induction xs generalizing st with
  | nil =>
      cases hexec
      rfl
  | cons inst rest ih =>
      simp only [execSeq] at hexec
      cases h1 : stepInst alu env inst st with
      | trap tr =>
          rw [h1] at hexec
          contradiction
      | ok stm =>
          rw [h1] at hexec
          have hm1 := strictRO_step_preserves_mem alu env inst st stm (hro inst (List.mem_cons_self ..)) h1
          have hm2 := ih stm (fun x hx => hro x (List.mem_cons_of_mem _ hx)) hexec
          exact hm2.trans hm1

/-- Every strictly read-only loop preserves `st.mem` across arbitrary iteration count `n`. -/
theorem strictRO_loopN_preserves_mem (alu : F64Alu) (env : ExtEnv)
    (body : List TaggedInst) (n : Nat) (st st' : ExecState)
    (hro : IsStrictROSeq body)
    (hexec : execLoopN alu env body n st = .ok st') :
    st'.mem = st.mem := by
  induction n generalizing st with
  | zero =>
      cases hexec
      rfl
  | succ k ih =>
      simp only [execLoopN] at hexec
      cases h1 : execSeq alu env body st with
      | trap tr =>
          rw [h1] at hexec
          contradiction
      | ok stm =>
          rw [h1] at hexec
          have hm1 := strictRO_seq_preserves_mem alu env body st stm hro h1
          have hm2 := ih stm hexec
          exact hm2.trans hm1

/-- Any sequence not writing `r` preserves `st.regs.get r`. -/
theorem seq_preserves_unwritten_reg (alu : F64Alu) (env : ExtEnv)
    (xs : List TaggedInst) (st st' : ExecState) (r : Reg)
    (hnw : SeqNotWritesReg r xs)
    (hexec : execSeq alu env xs st = .ok st') :
    st'.regs.get r = st.regs.get r := by
  induction xs generalizing st with
  | nil =>
      cases hexec
      rfl
  | cons inst rest ih =>
      simp only [execSeq] at hexec
      cases h1 : stepInst alu env inst st with
      | trap tr =>
          rw [h1] at hexec
          contradiction
      | ok stm =>
          rw [h1] at hexec
          have hr1 := step_preserves_unwritten_reg alu env inst st stm r (hnw inst (List.mem_cons_self ..)) h1
          have hr2 := ih stm (fun x hx => hnw x (List.mem_cons_of_mem _ hx)) hexec
          exact hr2.trans hr1

/-- Any loop body not writing `r` preserves `st.regs.get r` across arbitrary `n` iterations. -/
theorem loopN_preserves_unwritten_reg (alu : F64Alu) (env : ExtEnv)
    (body : List TaggedInst) (n : Nat) (st st' : ExecState) (r : Reg)
    (hnw : SeqNotWritesReg r body)
    (hexec : execLoopN alu env body n st = .ok st') :
    st'.regs.get r = st.regs.get r := by
  induction n generalizing st with
  | zero =>
      cases hexec
      rfl
  | succ k ih =>
      simp only [execLoopN] at hexec
      cases h1 : execSeq alu env body st with
      | trap tr =>
          rw [h1] at hexec
          contradiction
      | ok stm =>
          rw [h1] at hexec
          have hr1 := seq_preserves_unwritten_reg alu env body st stm r hnw h1
          have hr2 := ih stm hexec
          exact hr2.trans hr1

/-! ### 4.1 Non-RC Address Preservation Under `find_ro_loops` (`rcDup` Allowed, `off ≠ -16`) -/

/-- Predicate: address `targetAddr` is never modified by `inst` at state `st`.
    This holds for every `IsRoLoopOp` when `targetAddr` is not the `-16` RC word of
    any `rcDup` target, AND also holds for `storeI64`/`storeF64`/`wipe` when the written
    address is disjoint from `targetAddr` (Zed's zero-value-aliasing invariant!). -/
def AddrInvariantStep (targetAddr : Addr) (alu : F64Alu) (env : ExtEnv)
    (inst : TaggedInst) : Prop :=
  ∀ st st', stepInst alu env inst st = .ok st' →
    st'.mem.loadWord targetAddr = st.mem.loadWord targetAddr

/-- A loop body preserves `targetAddr` if every instruction in the body preserves it. -/
def AddrInvariantSeq (targetAddr : Addr) (alu : F64Alu) (env : ExtEnv)
    (xs : List TaggedInst) : Prop :=
  ∀ inst ∈ xs, AddrInvariantStep targetAddr alu env inst

theorem addrInvariant_seq_preserves_load (targetAddr : Addr) (alu : F64Alu) (env : ExtEnv)
    (xs : List TaggedInst) (st st' : ExecState)
    (hinv : AddrInvariantSeq targetAddr alu env xs)
    (hexec : execSeq alu env xs st = .ok st') :
    st'.mem.loadWord targetAddr = st.mem.loadWord targetAddr := by
  induction xs generalizing st with
  | nil =>
      cases hexec
      rfl
  | cons inst rest ih =>
      simp only [execSeq] at hexec
      cases h1 : stepInst alu env inst st with
      | trap tr =>
          rw [h1] at hexec
          contradiction
      | ok stm =>
          rw [h1] at hexec
          have hm1 := hinv inst (List.mem_cons_self ..) st stm h1
          have hm2 := ih stm (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hexec
          exact hm2.trans hm1

theorem addrInvariant_loopN_preserves_load (targetAddr : Addr) (alu : F64Alu) (env : ExtEnv)
    (body : List TaggedInst) (n : Nat) (st st' : ExecState)
    (hinv : AddrInvariantSeq targetAddr alu env body)
    (hexec : execLoopN alu env body n st = .ok st') :
    st'.mem.loadWord targetAddr = st.mem.loadWord targetAddr := by
  induction n generalizing st with
  | zero =>
      cases hexec
      rfl
  | succ k ih =>
      simp only [execLoopN] at hexec
      cases h1 : execSeq alu env body st with
      | trap tr =>
          rw [h1] at hexec
          contradiction
      | ok stm =>
          rw [h1] at hexec
          have hm1 := addrInvariant_seq_preserves_load targetAddr alu env body st stm hinv h1
          have hm2 := ih stm hexec
          exact hm2.trans hm1

/-- Any `IsStrictROOp` satisfies `AddrInvariantStep` for every address `targetAddr`. -/
theorem strictRO_addrInvariantStep (targetAddr : Addr) (alu : F64Alu) (env : ExtEnv)
    (inst : TaggedInst) (hro : IsStrictROOp inst.op = true) :
    AddrInvariantStep targetAddr alu env inst := by
  intro st st' hstep
  have hm := strictRO_step_preserves_mem alu env inst st st' hro hstep
  rw [hm]

/-- `rcDup arr` preserves `targetAddr` whenever `targetAddr` is not the `-16` RC word of `arr`
    (explaining why `ir_opt_mem_licm_helpers.zed` line 477 requires `imm != -16`!). -/
theorem rcDup_preserves_nonRc_addr (targetAddr : Addr) (alu : F64Alu) (env : ExtEnv)
    (arr : Reg) (sec : SecretTag) (st st' : ExecState)
    (hne : ∀ base, (st.regs.get arr).asAddr? = some base → targetAddr ≠ addOffset base FLAT_OFF_RC)
    (hstep : stepInst alu env ⟨.rcDup arr, sec⟩ st = .ok st') :
    st'.mem.loadWord targetAddr = st.mem.loadWord targetAddr := by
  unfold stepInst at hstep
  dsimp only at hstep
  cases ha : (st.regs.get arr).asAddr? with
  | none =>
      rw [ha] at hstep
      contradiction
  | some base =>
      rw [ha] at hstep
      dsimp only at hstep
      cases hl : st.mem.loadWord (addOffset base FLAT_OFF_RC) with
      | none =>
          rw [hl] at hstep
          contradiction
      | some curRc =>
          rw [hl] at hstep
          dsimp only at hstep
          cases hs : st.mem.storeWord (addOffset base FLAT_OFF_RC) (curRc + 1#64) with
          | none =>
              rw [hs] at hstep
              contradiction
          | some m' =>
              rw [hs] at hstep
              cases hstep
              exact mem_storeWord_preserves_other st.mem m' targetAddr
                (addOffset base FLAT_OFF_RC) (curRc + 1#64) hs (hne base ha)

/-- Under Zed's Zero-Value-Aliasing Invariant (`MemWf`), a `storeF64` or `storeI64` targeting
    any address owned by region `dstId ≠ srcId` preserves every address owned by `srcId`! -/
theorem zero_alias_storeF64_preserves_src_region
    (alu : F64Alu) (env : ExtEnv)
    (base valReg : Reg) (off : Int) (sec : SecretTag)
    (st st' : ExecState) (hwf : MemWf st.mem)
    (srcId dstId : RegionId) (rSrc rDst : ArrayRegion) (targetAddr : Addr)
    (hne : srcId ≠ dstId)
    (hSrc : st.mem.regions srcId = some rSrc)
    (hDst : st.mem.regions dstId = some rDst)
    (hOwnsSrc : rSrc.ownsAddr targetAddr)
    (hWriteInDst : ∀ b, (st.regs.get base).asAddr? = some b → rDst.ownsAddr (addOffset b off))
    (hstep : stepInst alu env ⟨.storeF64 base off valReg, sec⟩ st = .ok st') :
    st'.mem.loadWord targetAddr = st.mem.loadWord targetAddr := by
  unfold stepInst at hstep
  dsimp only at hstep
  cases ha : (st.regs.get base).asAddr? with
  | none =>
      rw [ha] at hstep
      contradiction
  | some b =>
      rw [ha] at hstep
      cases hv : st.regs.get valReg with
      | vRaw64 _ => rw [hv] at hstep; contradiction
      | vBoxedInt _ => rw [hv] at hstep; contradiction
      | vPtr _ => rw [hv] at hstep; contradiction
      | vF64 f =>
          rw [hv] at hstep
          dsimp only at hstep
          cases hs : st.mem.storeWord (addOffset b off) (f64ToBits f) with
          | none =>
              rw [hs] at hstep
              contradiction
          | some m' =>
              rw [hs] at hstep
              cases hstep
              exact zero_alias_store_preserves_other_region st.mem m' hwf srcId dstId rSrc rDst
                targetAddr (addOffset b off) (f64ToBits f) hne hSrc hDst hOwnsSrc (hWriteInDst b ha) hs

/-! ============================================================================
    Part 5: Pre-Dereferenced & Header-Dominated `load_f64` and Address Hoisting
            Soundness (`hoist_ro_flat_and_loads`, `licm_prederef_max_off`)
    ============================================================================ -/

/-- Pre-dereference safety witness matching `licm_prederef_max_off` in
    `ir_opt_mem_licm_helpers.zed` (lines 119-126 & 468-480):
    a dominating load at offset `maxOff ≥ off ≥ 0` from `base` has already succeeded
    in or before the preheader, guaranteeing `[base, base + maxOff + 8)` is mapped
    and non-trapping even when the loop executes 0 iterations. -/
def PreDerefMapped (m : MemState) (base : Addr) (maxOff : Int) : Prop :=
  ∀ off : Int, 0 ≤ off → off ≤ maxOff → ∃ w : Word64, m.loadWord (addOffset base off) = some w

/-- Specification of a candidate `loadF64` instruction for loop-invariant hoisting. -/
structure HoistLoadSpec where
  dst         : Reg
  base        : Reg
  off         : Int
  sec         : SecretTag
  inHeader    : Bool
  prederefMax : Option Int
  deriving DecidableEq, Repr

/-- Specification of a candidate `addrElem` instruction for loop-invariant address hoisting. -/
structure HoistAddrSpec where
  dst     : Reg
  dataPtr : Reg
  idx     : Reg
  sec     : SecretTag
  deriving DecidableEq, Repr

/-- Pre-dereference guard predicate: `0 ≤ off ≤ maxOff` for a verified dominating max offset. -/
def HasPreDerefGuard (spec : HoistLoadSpec) : Prop :=
  ∃ maxOff : Int, spec.prederefMax = some maxOff ∧ 0 ≤ spec.off ∧ spec.off ≤ maxOff

/-- Complete fail-closed hoisting eligibility predicate for `loadF64` matching
    `hoist_ro_flat_and_loads` (lines 449 & 474-480 of `ir_opt_mem_licm_helpers.zed`):
    1. Function is NOT `@cryptosafe` (`meta.cryptosafe = false`).
    2. Instruction is NOT `#secret`-tainted (`spec.sec = false`).
    3. Offset is NOT `-16` (`spec.off ≠ FLAT_OFF_RC`, protecting against `s1_rc_dup`).
    4. Base register is loop-invariant (`SeqNotWritesReg spec.base body`).
    5. Destination register is distinct from `base` and not written elsewhere in the hoisted body.
    6. Either pre-dereference-guarded (`HasPreDerefGuard spec`) or unconditionally in the loop header. -/
structure CanHoistF64Load (metaInfo : FuncMeta) (spec : HoistLoadSpec)
    (bodyAfterHoist : List TaggedInst) : Prop where
  notCryptosafe : metaInfo.cryptosafe = false
  notSecret     : spec.sec = false
  notRcOffset   : spec.off ≠ FLAT_OFF_RC
  baseInv       : SeqNotWritesReg spec.base bodyAfterHoist
  dstInv        : SeqNotWritesReg spec.dst bodyAfterHoist
  dstNeBase     : spec.dst ≠ spec.base
  trapSafe      : HasPreDerefGuard spec ∨ spec.inHeader = true

/-- Complete fail-closed hoisting eligibility predicate for `addrElem dst dataPtr idx`. -/
structure CanHoistAddr (metaInfo : FuncMeta) (spec : HoistAddrSpec)
    (bodyAfterHoist : List TaggedInst) : Prop where
  notCryptosafe : metaInfo.cryptosafe = false
  notSecret     : spec.sec = false
  ptrInv        : SeqNotWritesReg spec.dataPtr bodyAfterHoist
  idxInv        : SeqNotWritesReg spec.idx bodyAfterHoist
  dstInv        : SeqNotWritesReg spec.dst bodyAfterHoist
  dstNePtr      : spec.dst ≠ spec.dataPtr
  dstNeIdx      : spec.dst ≠ spec.idx

/-- **Zero-Trip Pre-Dereference Trap-Freedom**:
    If `PreDerefMapped` holds for `base` up to `maxOff` and `0 ≤ off ≤ maxOff`,
    then executing `loadF64 dst base off` in the preheader ALWAYS succeeds (never traps)
    and loads the exact 64-bit IEEE-754 word from memory — even when the loop runs 0 times. -/
theorem prederef_load_never_traps (alu : F64Alu) (env : ExtEnv)
    (dst base : Reg) (off maxOff : Int) (st : ExecState) (addrBase : Addr)
    (hbase : (st.regs.get base).asAddr? = some addrBase)
    (hmap : PreDerefMapped st.mem addrBase maxOff)
    (hlo : 0 ≤ off) (hhi : off ≤ maxOff) :
    ∃ w st',
      st.mem.loadWord (addOffset addrBase off) = some w ∧
      stepInst alu env ⟨.loadF64 dst base off, false⟩ st = .ok st' ∧
      st'.mem = st.mem ∧
      st'.regs.get dst = .vF64 (f64FromBits w) := by
  rcases hmap off hlo hhi with ⟨w, hw⟩
  refine ⟨w,
    { regs := st.regs.set dst (.vF64 (f64FromBits w)),
      mem := st.mem,
      trace := st.trace ++ [.memLoad (addOffset addrBase off)] },
    hw, ?_, rfl, ?_⟩
  · simp [stepInst, hbase, hw]
  · exact RegFile.get_set_same st.regs dst (.vF64 (f64FromBits w))

/-- On a well-formed flat `ArrayRegion` (`MemWf m`), every in-bounds element `i < r.cap`
    is guaranteed mapped at `elemAddr r.dataPtr i` and loading it via `loadF64` yields
    bit-exact `f64FromBits (r.elems i)` without trapping. -/
theorem flat_region_elem_load_never_traps (alu : F64Alu) (env : ExtEnv)
    (dst elemPtrReg : Reg) (st : ExecState)
    (hwf : MemWf st.mem) (id : RegionId) (r : ArrayRegion) (i : Nat)
    (hreg : st.mem.regions id = some r)
    (hflat : metaIsFlat r.metaWord = true)
    (hi : i < r.cap)
    (hptr : (st.regs.get elemPtrReg).asAddr? = some (elemAddr r.dataPtr i)) :
    ∃ st',
      stepInst alu env ⟨.loadF64 dst elemPtrReg 0, false⟩ st = .ok st' ∧
      st'.mem = st.mem ∧
      st'.regs.get dst = .vF64 (f64FromBits (r.elems i)) := by
  have hv := hwf.regionValid id r hreg
  have hmemElem : st.mem.rawMem (elemAddr r.dataPtr i) = some (r.elems i) :=
    hv.2.2.2.2.2.2.2.2.2.2.2 hflat i hi
  have hzero : addOffset (elemAddr r.dataPtr i) 0 = elemAddr r.dataPtr i := by
    unfold addOffset
    simp
  have hload : st.mem.loadWord (addOffset (elemAddr r.dataPtr i) 0) = some (r.elems i) := by
    rw [hzero]
    exact hmemElem
  refine ⟨{ regs := st.regs.set dst (.vF64 (f64FromBits (r.elems i))),
            mem := st.mem,
            trace := st.trace ++ [.memLoad (addOffset (elemAddr r.dataPtr i) 0)] },
          ?_, rfl, ?_⟩
  · simp [stepInst, hptr, hload]
  · exact RegFile.get_set_same st.regs dst (.vF64 (f64FromBits (r.elems i)))

/-- Executing `addrElem dst dataPtr idx` in the preheader succeeds whenever `dataPtr` holds
    a valid address and `idx` holds a raw 64-bit integer, producing the exact element pointer
    `.vPtr (elemAddr base idxWord.toNat)`. -/
theorem hoisted_addrElem_progress (alu : F64Alu) (env : ExtEnv)
    (dst dataPtr idx : Reg) (st : ExecState) (base : Addr) (idxWord : Word64)
    (hptr : (st.regs.get dataPtr).asAddr? = some base)
    (hidx : st.regs.get idx = .vRaw64 idxWord) :
    ∃ st',
      stepInst alu env ⟨.addrElem dst dataPtr idx, false⟩ st = .ok st' ∧
      st'.mem = st.mem ∧
      st'.regs.get dst = .vPtr (elemAddr base idxWord.toNat) := by
  refine ⟨{ st with regs := st.regs.set dst (.vPtr (elemAddr base idxWord.toNat)) }, ?_, rfl, ?_⟩
  · simp [stepInst, hptr, hidx]
  · exact RegFile.get_set_same st.regs dst (.vPtr (elemAddr base idxWord.toNat))

/-! ============================================================================
    Part 6: End-to-End Multi-Iteration Loop Simulation, Preservation, Progress &
            `@cryptosafe` Guard Soundness
    ============================================================================ -/

/-- Removes non-secret occurrences of `⟨.loadF64 dst base off, false⟩` from a loop body.
    Crucially, `#secret`-tagged loads (`sec = true`) are NEVER removed! -/
def hoistLoadFromBody (dst base : Reg) (off : Int) : List TaggedInst → List TaggedInst
  | [] => []
  | inst :: rest =>
      if inst == ⟨.loadF64 dst base off, false⟩ then
        hoistLoadFromBody dst base off rest
      else
        inst :: hoistLoadFromBody dst base off rest

/-- Removes non-secret occurrences of `⟨.addrElem dst dataPtr idx, false⟩` from a loop body.
    Crucially, `#secret`-tagged address computations (`sec = true`) are NEVER removed! -/
def hoistAddrFromBody (dst dataPtr idx : Reg) : List TaggedInst → List TaggedInst
  | [] => []
  | inst :: rest =>
      if inst == ⟨.addrElem dst dataPtr idx, false⟩ then
        hoistAddrFromBody dst dataPtr idx rest
      else
        inst :: hoistAddrFromBody dst dataPtr idx rest

/-- Fail-closed `load_f64` LICM pass on a `LoopFunc`:
    - If `fn.metaInfo.cryptosafe = true`: returns `fn` **syntactically verbatim**!
    - Else if `guardOk = true`: appends `⟨.loadF64 dst base off, false⟩` to `fn.preheader`
      and removes matching non-secret loads from `fn.body`.
    - Else: returns `fn` verbatim. -/
def optHoistF64Load (fn : LoopFunc) (dst base : Reg) (off : Int) (guardOk : Bool) : LoopFunc :=
  if fn.metaInfo.cryptosafe then
    fn
  else if guardOk then
    { metaInfo  := fn.metaInfo,
      preheader := fn.preheader ++ [⟨.loadF64 dst base off, false⟩],
      body      := hoistLoadFromBody dst base off fn.body }
  else
    fn

/-- Fail-closed `addrElem` LICM pass on a `LoopFunc`:
    - If `fn.metaInfo.cryptosafe = true`: returns `fn` **syntactically verbatim**!
    - Else if `guardOk = true`: appends `⟨.addrElem dst dataPtr idx, false⟩` to `fn.preheader`
      and removes matching non-secret address instructions from `fn.body`.
    - Else: returns `fn` verbatim. -/
def optHoistAddrElem (fn : LoopFunc) (dst dataPtr idx : Reg) (guardOk : Bool) : LoopFunc :=
  if fn.metaInfo.cryptosafe then
    fn
  else if guardOk then
    { metaInfo  := fn.metaInfo,
      preheader := fn.preheader ++ [⟨.addrElem dst dataPtr idx, false⟩],
      body      := hoistAddrFromBody dst dataPtr idx fn.body }
  else
    fn

/-- Simulation invariant connecting original and hoisted executions:
    1. Memory states are bit-identical (`sOrig.mem = sOpt.mem`).
    2. All registers other than `hoistDst` are bit-identical (`RegsEqExcept hoistDst`).
    3. In the optimized state, `hoistDst` holds the exact hoisted value `hoistVal`. -/
structure LoopSimRel (hoistDst : Reg) (hoistVal : Val) (sOrig sOpt : ExecState) : Prop where
  memEq    : sOrig.mem = sOpt.mem
  regsEq   : RegsEqExcept hoistDst sOrig.regs sOpt.regs
  hoistEq  : sOpt.regs.get hoistDst = hoistVal

/-- Exact register-file agreement after a hoisted instruction has also executed in the
    original loop body (`sOrig.regs.get hoistDst = hoistVal` too!). -/
def LoopExactRegEq (sOrig sOpt : ExecState) : Prop :=
  sOrig.mem = sOpt.mem ∧ ∀ r, sOrig.regs.get r = sOpt.regs.get r

theorem loopSimRel_to_exact (hoistDst : Reg) (hoistVal : Val) (sOrig sOpt : ExecState)
    (hsim : LoopSimRel hoistDst hoistVal sOrig sOpt)
    (hOrigDst : sOrig.regs.get hoistDst = hoistVal) :
    LoopExactRegEq sOrig sOpt := by
  refine ⟨hsim.memEq, ?_⟩
  intro r
  by_cases hr : r = hoistDst
  · subst hr
    rw [hOrigDst, hsim.hoistEq]
  · exact hsim.regsEq r hr

/-- Helper: if an instruction `inst` writes to `dst` (not `hoistDst`) or writes nothing,
    and `sOrig.regs` agrees with `sOpt.regs` on every register read by `inst`, then
    stepping `inst` preserves `LoopSimRel hoistDst hoistVal`! -/
theorem step_preserves_loopSimRel (alu : F64Alu) (env : ExtEnv)
    (inst : TaggedInst) (hoistDst : Reg) (hoistVal : Val) (sOrig sOpt : ExecState)
    (hsim : LoopSimRel hoistDst hoistVal sOrig sOpt)
    (hnw : OpNotWritesReg hoistDst inst.op)
    (hread : ∀ r, r ∈ inst.op.srcRegs → sOrig.regs.get r = sOpt.regs.get r) :
    (∀ sOrig', stepInst alu env inst sOrig = .ok sOrig' →
      ∃ sOpt', stepInst alu env inst sOpt = .ok sOpt' ∧
        LoopSimRel hoistDst hoistVal sOrig' sOpt') ∧
    (∀ tr1, stepInst alu env inst sOrig = .trap tr1 →
      ∃ tr2, stepInst alu env inst sOpt = .trap tr2) := by
  have hmem := hsim.memEq
  have hregs := hsim.regsEq
  have hhoist := hsim.hoistEq
  rcases inst with ⟨op, sec⟩
  have hstep_same :
      (∀ sOrig', stepInst alu env ⟨op, sec⟩ sOrig = .ok sOrig' →
        ∃ sOpt', stepInst alu env ⟨op, sec⟩ sOpt = .ok sOpt' ∧
          StateEqExcept hoistDst sOrig' sOpt') ∧
      (∀ tr1, stepInst alu env ⟨op, sec⟩ sOrig = .trap tr1 →
        ∃ tr2, stepInst alu env ⟨op, sec⟩ sOpt = .trap tr2) := by
    by_cases hnr : OpNotReadsReg hoistDst op
    · exact step_respects_stateEqExcept alu env ⟨op, sec⟩ hoistDst sOrig sOpt ⟨hmem, hregs⟩ hnr hnw
    · have hall : ∀ r, sOrig.regs.get r = sOpt.regs.get r := by
        intro r
        by_cases hr : r = hoistDst
        · rw [hr]
          have hmem_src : hoistDst ∈ op.srcRegs := by
            unfold OpNotReadsReg at hnr
            exact Classical.byContradiction (fun hnot => hnr hnot)
          exact hread hoistDst hmem_src
        · exact hregs r hr
      let fresh : Nat := hoistDst + 1 + op.srcRegs.foldr Nat.max 0 + op.dstReg?.getD 0
      have hregs_fresh : RegsEqExcept fresh sOrig.regs sOpt.regs := fun r _ => hall r
      have hnr_fresh : OpNotReadsReg fresh op := by
        unfold OpNotReadsReg
        intro hmem_r
        have hle : ∀ xs : List Reg, ∀ x ∈ xs, x ≤ xs.foldr Nat.max 0 := by
          intro xs
          induction xs with
          | nil => intro x hx; cases hx
          | cons y ys ih =>
              intro x hx
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hx with rfl | htl
              · exact Nat.le_max_left ..
              · exact Nat.le_trans (ih x htl) (Nat.le_max_right ..)
        have hbound := hle op.srcRegs fresh hmem_r
        have hlt : op.srcRegs.foldr Nat.max 0 < hoistDst + 1 + op.srcRegs.foldr Nat.max 0 + op.dstReg?.getD 0 := by
          generalize (op.srcRegs.foldr Nat.max 0 : Nat) = m
          generalize (op.dstReg?.getD 0 : Nat) = k
          generalize (hoistDst : Nat) = d
          omega
        exact Nat.not_le_of_gt hlt hbound
      have hnw_fresh : OpNotWritesReg fresh op := by
        unfold OpNotWritesReg
        intro heq
        have hd : op.dstReg?.getD 0 = fresh := by rw [heq]; rfl
        have hne_d : ∀ d m k : Nat, k ≠ d + 1 + m + k := fun d m k => by omega
        exact hne_d hoistDst (op.srcRegs.foldr Nat.max 0) (op.dstReg?.getD 0) hd
      have hres := step_respects_stateEqExcept alu env ⟨op, sec⟩ fresh sOrig sOpt
        ⟨hmem, hregs_fresh⟩ hnr_fresh hnw_fresh
      constructor
      · intro sOrig' h1
        rcases hres.1 sOrig' h1 with ⟨sOpt', h2, hmem', hregs'⟩
        refine ⟨sOpt', h2, hmem', ?_⟩
        intro r hr
        by_cases hrf : r = fresh
        · subst hrf
          rw [step_preserves_unwritten_reg alu env ⟨op, sec⟩ sOrig sOrig' fresh hnw_fresh h1]
          rw [step_preserves_unwritten_reg alu env ⟨op, sec⟩ sOpt sOpt' fresh hnw_fresh h2]
          exact hall fresh
        · exact hregs' r hrf
      · exact hres.2
  constructor
  · intro sOrig' h1
    rcases hstep_same.1 sOrig' h1 with ⟨sOpt', h2, hstEq⟩
    have hhoist' : sOpt'.regs.get hoistDst = hoistVal := by
      rw [step_preserves_unwritten_reg alu env ⟨op, sec⟩ sOpt sOpt' hoistDst hnw h2]
      exact hhoist
    exact ⟨sOpt', h2, ⟨hstEq.1, hstEq.2, hhoist'⟩⟩
  · exact hstep_same.2

/-- A body satisfies `DefBeforeUse hoistDst targetInst body` if no instruction in `body`
    reads `hoistDst` before `targetInst` has executed at least once in `body` (standard SSA
    dominance of the hoisted definition over its in-loop uses). -/
inductive DefBeforeUse (hoistDst : Reg) (targetInst : TaggedInst) : List TaggedInst → Prop where
  | nil : DefBeforeUse hoistDst targetInst []
  | hit (rest : List TaggedInst) : DefBeforeUse hoistDst targetInst (targetInst :: rest)
  | step (inst : TaggedInst) (rest : List TaggedInst)
      (hnr : OpNotReadsReg hoistDst inst.op)
      (hrest : DefBeforeUse hoistDst targetInst rest) :
      DefBeforeUse hoistDst targetInst (inst :: rest)

/-- Helper: once `sOrig.regs.get hoistDst = hoistVal`, stepping any tail sequence where
    every instruction is either `⟨.loadF64 dst base off, false⟩` (which re-loads the exact
    same `hoistVal`) or any other instruction not writing `dst` preserves BOTH `LoopSimRel`
    and `sOrig.regs.get dst = hoistVal`! -/
theorem hoist_f64_load_tail_sim (alu : F64Alu) (env : ExtEnv)
    (dst base : Reg) (off : Int) (addrBase : Addr) (word : Word64)
    (xs : List TaggedInst) (sOrig sOpt : ExecState)
    (hne : dst ≠ base)
    (hsim : LoopSimRel dst (.vF64 (f64FromBits word)) sOrig sOpt)
    (hOrigDst : sOrig.regs.get dst = .vF64 (f64FromBits word))
    (hbase : (sOrig.regs.get base).asAddr? = some addrBase)
    (hmemVal : sOrig.mem.loadWord (addOffset addrBase off) = some word)
    (hmemInv : AddrInvariantSeq (addOffset addrBase off) alu env xs)
    (hbaseInv : SeqNotWritesReg base xs)
    (hdstInv : SeqNotWritesReg dst (hoistLoadFromBody dst base off xs)) :
    (∀ sOrig', execSeq alu env xs sOrig = .ok sOrig' →
      ∃ sOpt', execSeq alu env (hoistLoadFromBody dst base off xs) sOpt = .ok sOpt' ∧
        LoopSimRel dst (.vF64 (f64FromBits word)) sOrig' sOpt' ∧
        sOrig'.regs.get dst = .vF64 (f64FromBits word) ∧
        (sOrig'.regs.get base).asAddr? = some addrBase ∧
        sOrig'.mem.loadWord (addOffset addrBase off) = some word) ∧
    (∀ tr1, execSeq alu env xs sOrig = .trap tr1 →
      ∃ tr2, execSeq alu env (hoistLoadFromBody dst base off xs) sOpt = .trap tr2) := by
  induction xs generalizing sOrig sOpt with
  | nil =>
      constructor
      · intro sOrig' h1
        cases h1
        exact ⟨sOpt, rfl, hsim, hOrigDst, hbase, hmemVal⟩
      · intro tr1 h1
        cases h1
  | cons inst rest ih =>
      have hmemInv_hd := hmemInv inst (List.mem_cons_self ..)
      have hmemInv_tl : AddrInvariantSeq (addOffset addrBase off) alu env rest :=
        fun x hx => hmemInv x (List.mem_cons_of_mem _ hx)
      have hbaseInv_hd := hbaseInv inst (List.mem_cons_self ..)
      have hbaseInv_tl : SeqNotWritesReg base rest :=
        fun x hx => hbaseInv x (List.mem_cons_of_mem _ hx)
      by_cases hmatch : inst == ⟨.loadF64 dst base off, false⟩
      · have heq : inst = ⟨.loadF64 dst base off, false⟩ := beq_iff_eq.mp hmatch
        subst heq
        simp only [hoistLoadFromBody, beq_self_eq_true, ↓reduceIte] at hdstInv ⊢
        let sOrigM : ExecState :=
          { regs := sOrig.regs.set dst (.vF64 (f64FromBits word)),
            mem := sOrig.mem,
            trace := sOrig.trace ++ [.memLoad (addOffset addrBase off)] }
        have hstepOrig : stepInst alu env ⟨.loadF64 dst base off, false⟩ sOrig = .ok sOrigM := by
          simp [stepInst, hbase, hmemVal, sOrigM]
        have hsimM : LoopSimRel dst (.vF64 (f64FromBits word)) sOrigM sOpt := by
          refine ⟨hsim.memEq, ?_, hsim.hoistEq⟩
          exact regsEqExcept_set_tmp_left dst sOrig.regs sOpt.regs (.vF64 (f64FromBits word)) hsim.regsEq
        have hOrigDstM : sOrigM.regs.get dst = .vF64 (f64FromBits word) :=
          RegFile.get_set_same sOrig.regs dst (.vF64 (f64FromBits word))
        have hbaseM : (sOrigM.regs.get base).asAddr? = some addrBase := by
          change ((sOrig.regs.set dst (.vF64 (f64FromBits word))).get base).asAddr? = some addrBase
          rw [RegFile.get_set_other sOrig.regs dst base _ hne]
          exact hbase
        have hmemValM : sOrigM.mem.loadWord (addOffset addrBase off) = some word := hmemVal
        constructor
        · intro sOrig' h1
          simp only [execSeq, hstepOrig] at h1
          exact (ih sOrigM sOpt hsimM hOrigDstM hbaseM hmemValM hmemInv_tl hbaseInv_tl hdstInv).1 sOrig' h1
        · intro tr1 h1
          simp only [execSeq, hstepOrig] at h1
          exact (ih sOrigM sOpt hsimM hOrigDstM hbaseM hmemValM hmemInv_tl hbaseInv_tl hdstInv).2 tr1 h1
      · simp only [hoistLoadFromBody, hmatch, Bool.false_eq_true, ↓reduceIte] at hdstInv ⊢
        have hdst_hd := hdstInv inst (List.mem_cons_self ..)
        have hdst_tl : SeqNotWritesReg dst (hoistLoadFromBody dst base off rest) :=
          fun x hx => hdstInv x (List.mem_cons_of_mem _ hx)
        have hread : ∀ r, r ∈ inst.op.srcRegs → sOrig.regs.get r = sOpt.regs.get r := by
          intro r _
          by_cases hr : r = dst
          · subst hr; rw [hOrigDst, hsim.hoistEq]
          · exact hsim.regsEq r hr
        have hstep := step_preserves_loopSimRel alu env inst dst (.vF64 (f64FromBits word))
          sOrig sOpt hsim hdst_hd hread
        constructor
        · intro sOrig' h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr =>
              rw [hs1] at h1
              contradiction
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hOrigDstM : sOrigM.regs.get dst = .vF64 (f64FromBits word) := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dst hdst_hd hs1]
                exact hOrigDst
              have hbaseM : (sOrigM.regs.get base).asAddr? = some addrBase := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM base hbaseInv_hd hs1]
                exact hbase
              have hmemValM : sOrigM.mem.loadWord (addOffset addrBase off) = some word := by
                rw [hmemInv_hd sOrig sOrigM hs1]
                exact hmemVal
              exact (ih sOrigM sOptM hsimM hOrigDstM hbaseM hmemValM hmemInv_tl hbaseInv_tl hdst_tl).1 sOrig' h1
        · intro tr1 h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr =>
              rw [hs1] at h1
              rcases hstep.2 tr hs1 with ⟨tr2, hs2⟩
              rw [hs2]
              exact ⟨tr2, rfl⟩
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hOrigDstM : sOrigM.regs.get dst = .vF64 (f64FromBits word) := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dst hdst_hd hs1]
                exact hOrigDst
              have hbaseM : (sOrigM.regs.get base).asAddr? = some addrBase := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM base hbaseInv_hd hs1]
                exact hbase
              have hmemValM : sOrigM.mem.loadWord (addOffset addrBase off) = some word := by
                rw [hmemInv_hd sOrig sOrigM hs1]
                exact hmemVal
              exact (ih sOrigM sOptM hsimM hOrigDstM hbaseM hmemValM hmemInv_tl hbaseInv_tl hdst_tl).2 tr1 h1

/-- **Single-Iteration Body Preservation Theorem for `load_f64` Hoisting**:
    Under `DefBeforeUse dst ⟨.loadF64 dst base off, false⟩ body`, `AddrInvariantSeq`,
    and base/dst invariance, executing one full iteration of `body` vs.
    `hoistLoadFromBody dst base off body` preserves `LoopSimRel` and traps in lockstep. -/
theorem hoist_f64_load_body_preservation (alu : F64Alu) (env : ExtEnv)
    (dst base : Reg) (off : Int) (addrBase : Addr) (word : Word64)
    (body : List TaggedInst) (sOrig sOpt : ExecState)
    (hne : dst ≠ base)
    (hdbu : DefBeforeUse dst ⟨.loadF64 dst base off, false⟩ body)
    (hsim : LoopSimRel dst (.vF64 (f64FromBits word)) sOrig sOpt)
    (hbase : (sOrig.regs.get base).asAddr? = some addrBase)
    (hmemVal : sOrig.mem.loadWord (addOffset addrBase off) = some word)
    (hmemInv : AddrInvariantSeq (addOffset addrBase off) alu env body)
    (hbaseInv : SeqNotWritesReg base body)
    (hdstInv : SeqNotWritesReg dst (hoistLoadFromBody dst base off body)) :
    (∀ sOrig', execSeq alu env body sOrig = .ok sOrig' →
      ∃ sOpt', execSeq alu env (hoistLoadFromBody dst base off body) sOpt = .ok sOpt' ∧
        LoopSimRel dst (.vF64 (f64FromBits word)) sOrig' sOpt' ∧
        (sOrig'.regs.get base).asAddr? = some addrBase ∧
        sOrig'.mem.loadWord (addOffset addrBase off) = some word) ∧
    (∀ tr1, execSeq alu env body sOrig = .trap tr1 →
      ∃ tr2, execSeq alu env (hoistLoadFromBody dst base off body) sOpt = .trap tr2) := by
  induction hdbu generalizing sOrig sOpt with
  | nil =>
      constructor
      · intro sOrig' h1
        cases h1
        exact ⟨sOpt, rfl, hsim, hbase, hmemVal⟩
      · intro tr1 h1
        cases h1
  | hit rest =>
      have hmemInv_tl : AddrInvariantSeq (addOffset addrBase off) alu env rest :=
        fun x hx => hmemInv x (List.mem_cons_of_mem _ hx)
      have hbaseInv_tl : SeqNotWritesReg base rest :=
        fun x hx => hbaseInv x (List.mem_cons_of_mem _ hx)
      simp only [hoistLoadFromBody, beq_self_eq_true, ↓reduceIte] at hdstInv ⊢
      let sOrigM : ExecState :=
        { regs := sOrig.regs.set dst (.vF64 (f64FromBits word)),
          mem := sOrig.mem,
          trace := sOrig.trace ++ [.memLoad (addOffset addrBase off)] }
      have hstepOrig : stepInst alu env ⟨.loadF64 dst base off, false⟩ sOrig = .ok sOrigM := by
        simp [stepInst, hbase, hmemVal, sOrigM]
      have hsimM : LoopSimRel dst (.vF64 (f64FromBits word)) sOrigM sOpt := by
        refine ⟨hsim.memEq, ?_, hsim.hoistEq⟩
        exact regsEqExcept_set_tmp_left dst sOrig.regs sOpt.regs (.vF64 (f64FromBits word)) hsim.regsEq
      have hOrigDstM : sOrigM.regs.get dst = .vF64 (f64FromBits word) :=
        RegFile.get_set_same sOrig.regs dst (.vF64 (f64FromBits word))
      have hbaseM : (sOrigM.regs.get base).asAddr? = some addrBase := by
        change ((sOrig.regs.set dst (.vF64 (f64FromBits word))).get base).asAddr? = some addrBase
        rw [RegFile.get_set_other sOrig.regs dst base _ hne]
        exact hbase
      have htail := hoist_f64_load_tail_sim alu env dst base off addrBase word rest sOrigM sOpt
        hne hsimM hOrigDstM hbaseM hmemVal hmemInv_tl hbaseInv_tl hdstInv
      constructor
      · intro sOrig' h1
        simp only [execSeq, hstepOrig] at h1
        rcases htail.1 sOrig' h1 with ⟨sOpt', h2, hsim', _, hb', hm'⟩
        exact ⟨sOpt', h2, hsim', hb', hm'⟩
      · intro tr1 h1
        simp only [execSeq, hstepOrig] at h1
        exact htail.2 tr1 h1
  | step inst rest hnr hrest ih =>
      have hmemInv_hd := hmemInv inst (List.mem_cons_self ..)
      have hmemInv_tl : AddrInvariantSeq (addOffset addrBase off) alu env rest :=
        fun x hx => hmemInv x (List.mem_cons_of_mem _ hx)
      have hbaseInv_hd := hbaseInv inst (List.mem_cons_self ..)
      have hbaseInv_tl : SeqNotWritesReg base rest :=
        fun x hx => hbaseInv x (List.mem_cons_of_mem _ hx)
      by_cases hmatch : inst == ⟨.loadF64 dst base off, false⟩
      · have heq : inst = ⟨.loadF64 dst base off, false⟩ := beq_iff_eq.mp hmatch
        subst heq
        simp only [hoistLoadFromBody, beq_self_eq_true, ↓reduceIte] at hdstInv ⊢
        let sOrigM : ExecState :=
          { regs := sOrig.regs.set dst (.vF64 (f64FromBits word)),
            mem := sOrig.mem,
            trace := sOrig.trace ++ [.memLoad (addOffset addrBase off)] }
        have hstepOrig : stepInst alu env ⟨.loadF64 dst base off, false⟩ sOrig = .ok sOrigM := by
          simp [stepInst, hbase, hmemVal, sOrigM]
        have hsimM : LoopSimRel dst (.vF64 (f64FromBits word)) sOrigM sOpt := by
          refine ⟨hsim.memEq, ?_, hsim.hoistEq⟩
          exact regsEqExcept_set_tmp_left dst sOrig.regs sOpt.regs (.vF64 (f64FromBits word)) hsim.regsEq
        have hOrigDstM : sOrigM.regs.get dst = .vF64 (f64FromBits word) :=
          RegFile.get_set_same sOrig.regs dst (.vF64 (f64FromBits word))
        have hbaseM : (sOrigM.regs.get base).asAddr? = some addrBase := by
          change ((sOrig.regs.set dst (.vF64 (f64FromBits word))).get base).asAddr? = some addrBase
          rw [RegFile.get_set_other sOrig.regs dst base _ hne]
          exact hbase
        have htail := hoist_f64_load_tail_sim alu env dst base off addrBase word rest sOrigM sOpt
          hne hsimM hOrigDstM hbaseM hmemVal hmemInv_tl hbaseInv_tl hdstInv
        constructor
        · intro sOrig' h1
          simp only [execSeq, hstepOrig] at h1
          rcases htail.1 sOrig' h1 with ⟨sOpt', h2, hsim', _, hb', hm'⟩
          exact ⟨sOpt', h2, hsim', hb', hm'⟩
        · intro tr1 h1
          simp only [execSeq, hstepOrig] at h1
          exact htail.2 tr1 h1
      · simp only [hoistLoadFromBody, hmatch, Bool.false_eq_true, ↓reduceIte] at hdstInv ⊢
        have hdst_hd := hdstInv inst (List.mem_cons_self ..)
        have hdst_tl : SeqNotWritesReg dst (hoistLoadFromBody dst base off rest) :=
          fun x hx => hdstInv x (List.mem_cons_of_mem _ hx)
        have hread : ∀ r, r ∈ inst.op.srcRegs → sOrig.regs.get r = sOpt.regs.get r := by
          intro r hr
          apply hsim.regsEq
          intro heq
          subst heq
          exact hnr hr
        have hstep := step_preserves_loopSimRel alu env inst dst (.vF64 (f64FromBits word))
          sOrig sOpt hsim hdst_hd hread
        constructor
        · intro sOrig' h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr =>
              rw [hs1] at h1
              contradiction
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hbaseM : (sOrigM.regs.get base).asAddr? = some addrBase := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM base hbaseInv_hd hs1]
                exact hbase
              have hmemValM : sOrigM.mem.loadWord (addOffset addrBase off) = some word := by
                rw [hmemInv_hd sOrig sOrigM hs1]
                exact hmemVal
              exact (ih sOrigM sOptM hsimM hbaseM hmemValM hmemInv_tl hbaseInv_tl hdst_tl).1 sOrig' h1
        · intro tr1 h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr =>
              rw [hs1] at h1
              rcases hstep.2 tr hs1 with ⟨tr2, hs2⟩
              rw [hs2]
              exact ⟨tr2, rfl⟩
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hbaseM : (sOrigM.regs.get base).asAddr? = some addrBase := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM base hbaseInv_hd hs1]
                exact hbase
              have hmemValM : sOrigM.mem.loadWord (addOffset addrBase off) = some word := by
                rw [hmemInv_hd sOrig sOrigM hs1]
                exact hmemVal
              exact (ih sOrigM sOptM hsimM hbaseM hmemValM hmemInv_tl hbaseInv_tl hdst_tl).2 tr1 h1

/-- Multi-iteration loop body simulation lifting `hoist_f64_load_body_preservation` to any `n : Nat`. -/
theorem hoist_f64_load_loopN_sim (alu : F64Alu) (env : ExtEnv)
    (dst base : Reg) (off : Int) (addrBase : Addr) (word : Word64)
    (body : List TaggedInst) (n : Nat) (sOrig sOpt : ExecState)
    (hne : dst ≠ base)
    (hdbu : DefBeforeUse dst ⟨.loadF64 dst base off, false⟩ body)
    (hsim : LoopSimRel dst (.vF64 (f64FromBits word)) sOrig sOpt)
    (hbase : (sOrig.regs.get base).asAddr? = some addrBase)
    (hmemVal : sOrig.mem.loadWord (addOffset addrBase off) = some word)
    (hmemInv : AddrInvariantSeq (addOffset addrBase off) alu env body)
    (hbaseInv : SeqNotWritesReg base body)
    (hdstInv : SeqNotWritesReg dst (hoistLoadFromBody dst base off body)) :
    (∀ sOrig', execLoopN alu env body n sOrig = .ok sOrig' →
      ∃ sOpt', execLoopN alu env (hoistLoadFromBody dst base off body) n sOpt = .ok sOpt' ∧
        LoopSimRel dst (.vF64 (f64FromBits word)) sOrig' sOpt') ∧
    (∀ tr1, execLoopN alu env body n sOrig = .trap tr1 →
      ∃ tr2, execLoopN alu env (hoistLoadFromBody dst base off body) n sOpt = .trap tr2) := by
  induction n generalizing sOrig sOpt with
  | zero =>
      constructor
      · intro sOrig' h1
        cases h1
        exact ⟨sOpt, rfl, hsim⟩
      · intro tr1 h1
        cases h1
  | succ k ih =>
      have hbody := hoist_f64_load_body_preservation alu env dst base off addrBase word body
        sOrig sOpt hne hdbu hsim hbase hmemVal hmemInv hbaseInv hdstInv
      constructor
      · intro sOrig' h1
        simp only [execLoopN] at h1 ⊢
        cases hb1 : execSeq alu env body sOrig with
        | trap tr =>
            rw [hb1] at h1
            contradiction
        | ok sOrigM =>
            rw [hb1] at h1
            rcases hbody.1 sOrigM hb1 with ⟨sOptM, hb2, hsimM, hbaseM, hmemValM⟩
            rw [hb2]
            exact (ih sOrigM sOptM hsimM hbaseM hmemValM).1 sOrig' h1
      · intro tr1 h1
        simp only [execLoopN] at h1 ⊢
        cases hb1 : execSeq alu env body sOrig with
        | trap tr =>
            rw [hb1] at h1
            rcases hbody.2 tr hb1 with ⟨tr2, hb2⟩
            rw [hb2]
            exact ⟨tr2, rfl⟩
        | ok sOrigM =>
            rw [hb1] at h1
            rcases hbody.1 sOrigM hb1 with ⟨sOptM, hb2, hsimM, hbaseM, hmemValM⟩
            rw [hb2]
            exact (ih sOrigM sOptM hsimM hbaseM hmemValM).2 tr1 h1

/-- **MASTER THEOREM 1 — End-to-End Multi-Iteration `load_f64` LICM Soundness**:
    For ANY non-`@cryptosafe` `LoopFunc`, ANY IEEE-754 `F64Alu`, ANY iteration count `n : Nat`
    (including `n = 0`!), and ANY initial state `st` whose preheader establishes a mapped
    base+offset (via `PreDerefMapped` or `MemWf`), hoisting `loadF64 dst base off` into the
    preheader preserves exact memory and bit-exact IEEE-754 register values on all `r ≠ dst`
    (and exact `f64FromBits word` in `dst`) and preserves trapping behavior identically! -/
theorem loop_f64_mem_licm_multi_iter_sound (alu : F64Alu) (env : ExtEnv)
    (fn : LoopFunc) (dst base : Reg) (off : Int) (n : Nat)
    (st stPre : ExecState) (addrBase : Addr) (word : Word64)
    (hNotCrypto : fn.metaInfo.cryptosafe = false)
    (hne : dst ≠ base)
    (hpre : execSeq alu env fn.preheader st = .ok stPre)
    (hbase : (stPre.regs.get base).asAddr? = some addrBase)
    (hmemVal : stPre.mem.loadWord (addOffset addrBase off) = some word)
    (hdbu : DefBeforeUse dst ⟨.loadF64 dst base off, false⟩ fn.body)
    (hmemInv : AddrInvariantSeq (addOffset addrBase off) alu env fn.body)
    (hbaseInv : SeqNotWritesReg base fn.body)
    (hdstInv : SeqNotWritesReg dst (hoistLoadFromBody dst base off fn.body)) :
    (∀ sOrig, execLoopFunc alu env fn n st = .ok sOrig →
      ∃ sOpt, execLoopFunc alu env (optHoistF64Load fn dst base off true) n st = .ok sOpt ∧
        LoopSimRel dst (.vF64 (f64FromBits word)) sOrig sOpt) ∧
    (∀ tr1, execLoopFunc alu env fn n st = .trap tr1 →
      ∃ tr2, execLoopFunc alu env (optHoistF64Load fn dst base off true) n st = .trap tr2) := by
  have hopt : optHoistF64Load fn dst base off true =
      { metaInfo  := fn.metaInfo,
        preheader := fn.preheader ++ [⟨.loadF64 dst base off, false⟩],
        body      := hoistLoadFromBody dst base off fn.body } := by
    simp [optHoistF64Load, hNotCrypto]
  let stPreOpt : ExecState :=
    { regs  := stPre.regs.set dst (.vF64 (f64FromBits word)),
      mem   := stPre.mem,
      trace := stPre.trace ++ [.memLoad (addOffset addrBase off)] }
  have hpreOpt : execSeq alu env (fn.preheader ++ [⟨.loadF64 dst base off, false⟩]) st = .ok stPreOpt := by
    rw [execSeq_append, hpre]
    simp [execSeq, stepInst, hbase, hmemVal, stPreOpt]
  have hsim0 : LoopSimRel dst (.vF64 (f64FromBits word)) stPre stPreOpt := by
    refine ⟨rfl, ?_, RegFile.get_set_same stPre.regs dst (.vF64 (f64FromBits word))⟩
    intro r hr
    rw [RegFile.get_set_other stPre.regs dst r _ (Ne.symm hr)]
  have hloop := hoist_f64_load_loopN_sim alu env dst base off addrBase word fn.body n
    stPre stPreOpt hne hdbu hsim0 hbase hmemVal hmemInv hbaseInv hdstInv
  constructor
  · intro sOrig h1
    unfold execLoopFunc at h1 ⊢
    rw [hpre] at h1
    rw [hopt]
    dsimp only
    rw [hpreOpt]
    exact hloop.1 sOrig h1
  · intro tr1 h1
    unfold execLoopFunc at h1 ⊢
    rw [hpre] at h1
    rw [hopt]
    dsimp only
    rw [hpreOpt]
    exact hloop.2 tr1 h1

/-! ### 6.1 Loop-Invariant Address Hoisting (`addrElem`) Multi-Iteration Soundness -/

theorem hoist_addr_tail_sim (alu : F64Alu) (env : ExtEnv)
    (dst dataPtr idx : Reg) (base : Addr) (idxWord : Word64)
    (xs : List TaggedInst) (sOrig sOpt : ExecState)
    (hnePtr : dst ≠ dataPtr) (hneIdx : dst ≠ idx)
    (hsim : LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrig sOpt)
    (hOrigDst : sOrig.regs.get dst = .vPtr (elemAddr base idxWord.toNat))
    (hptr : (sOrig.regs.get dataPtr).asAddr? = some base)
    (hidx : sOrig.regs.get idx = .vRaw64 idxWord)
    (hptrInv : SeqNotWritesReg dataPtr xs)
    (hidxInv : SeqNotWritesReg idx xs)
    (hdstInv : SeqNotWritesReg dst (hoistAddrFromBody dst dataPtr idx xs)) :
    (∀ sOrig', execSeq alu env xs sOrig = .ok sOrig' →
      ∃ sOpt', execSeq alu env (hoistAddrFromBody dst dataPtr idx xs) sOpt = .ok sOpt' ∧
        LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrig' sOpt' ∧
        sOrig'.regs.get dst = .vPtr (elemAddr base idxWord.toNat) ∧
        (sOrig'.regs.get dataPtr).asAddr? = some base ∧
        sOrig'.regs.get idx = .vRaw64 idxWord) ∧
    (∀ tr1, execSeq alu env xs sOrig = .trap tr1 →
      ∃ tr2, execSeq alu env (hoistAddrFromBody dst dataPtr idx xs) sOpt = .trap tr2) := by
  induction xs generalizing sOrig sOpt with
  | nil =>
      constructor
      · intro sOrig' h1; cases h1; exact ⟨sOpt, rfl, hsim, hOrigDst, hptr, hidx⟩
      · intro tr1 h1; cases h1
  | cons inst rest ih =>
      have hptr_hd := hptrInv inst (List.mem_cons_self ..)
      have hptr_tl : SeqNotWritesReg dataPtr rest := fun x hx => hptrInv x (List.mem_cons_of_mem _ hx)
      have hidx_hd := hidxInv inst (List.mem_cons_self ..)
      have hidx_tl : SeqNotWritesReg idx rest := fun x hx => hidxInv x (List.mem_cons_of_mem _ hx)
      by_cases hmatch : inst == ⟨.addrElem dst dataPtr idx, false⟩
      · have heq : inst = ⟨.addrElem dst dataPtr idx, false⟩ := beq_iff_eq.mp hmatch
        subst heq
        simp only [hoistAddrFromBody, beq_self_eq_true, ↓reduceIte] at hdstInv ⊢
        let sOrigM : ExecState :=
          { sOrig with regs := sOrig.regs.set dst (.vPtr (elemAddr base idxWord.toNat)) }
        have hstepOrig : stepInst alu env ⟨.addrElem dst dataPtr idx, false⟩ sOrig = .ok sOrigM := by
          simp [stepInst, hptr, hidx, sOrigM]
        have hsimM : LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrigM sOpt := by
          refine ⟨hsim.memEq, ?_, hsim.hoistEq⟩
          exact regsEqExcept_set_tmp_left dst sOrig.regs sOpt.regs _ hsim.regsEq
        have hOrigDstM : sOrigM.regs.get dst = .vPtr (elemAddr base idxWord.toNat) :=
          RegFile.get_set_same sOrig.regs dst _
        have hptrM : (sOrigM.regs.get dataPtr).asAddr? = some base := by
          change ((sOrig.regs.set dst _).get dataPtr).asAddr? = some base
          rw [RegFile.get_set_other sOrig.regs dst dataPtr _ hnePtr]
          exact hptr
        have hidxM : sOrigM.regs.get idx = .vRaw64 idxWord := by
          change (sOrig.regs.set dst _).get idx = .vRaw64 idxWord
          rw [RegFile.get_set_other sOrig.regs dst idx _ hneIdx]
          exact hidx
        constructor
        · intro sOrig' h1
          simp only [execSeq, hstepOrig] at h1
          exact (ih sOrigM sOpt hsimM hOrigDstM hptrM hidxM hptr_tl hidx_tl hdstInv).1 sOrig' h1
        · intro tr1 h1
          simp only [execSeq, hstepOrig] at h1
          exact (ih sOrigM sOpt hsimM hOrigDstM hptrM hidxM hptr_tl hidx_tl hdstInv).2 tr1 h1
      · simp only [hoistAddrFromBody, hmatch, Bool.false_eq_true, ↓reduceIte] at hdstInv ⊢
        have hdst_hd := hdstInv inst (List.mem_cons_self ..)
        have hdst_tl : SeqNotWritesReg dst (hoistAddrFromBody dst dataPtr idx rest) :=
          fun x hx => hdstInv x (List.mem_cons_of_mem _ hx)
        have hread : ∀ r, r ∈ inst.op.srcRegs → sOrig.regs.get r = sOpt.regs.get r := by
          intro r _
          by_cases hr : r = dst
          · subst hr; rw [hOrigDst, hsim.hoistEq]
          · exact hsim.regsEq r hr
        have hstep := step_preserves_loopSimRel alu env inst dst (.vPtr (elemAddr base idxWord.toNat))
          sOrig sOpt hsim hdst_hd hread
        constructor
        · intro sOrig' h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr => rw [hs1] at h1; contradiction
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hOrigDstM : sOrigM.regs.get dst = .vPtr (elemAddr base idxWord.toNat) := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dst hdst_hd hs1]; exact hOrigDst
              have hptrM : (sOrigM.regs.get dataPtr).asAddr? = some base := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dataPtr hptr_hd hs1]; exact hptr
              have hidxM : sOrigM.regs.get idx = .vRaw64 idxWord := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM idx hidx_hd hs1]; exact hidx
              exact (ih sOrigM sOptM hsimM hOrigDstM hptrM hidxM hptr_tl hidx_tl hdst_tl).1 sOrig' h1
        · intro tr1 h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr =>
              rw [hs1] at h1
              rcases hstep.2 tr hs1 with ⟨tr2, hs2⟩
              rw [hs2]; exact ⟨tr2, rfl⟩
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hOrigDstM : sOrigM.regs.get dst = .vPtr (elemAddr base idxWord.toNat) := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dst hdst_hd hs1]; exact hOrigDst
              have hptrM : (sOrigM.regs.get dataPtr).asAddr? = some base := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dataPtr hptr_hd hs1]; exact hptr
              have hidxM : sOrigM.regs.get idx = .vRaw64 idxWord := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM idx hidx_hd hs1]; exact hidx
              exact (ih sOrigM sOptM hsimM hOrigDstM hptrM hidxM hptr_tl hidx_tl hdst_tl).2 tr1 h1

theorem hoist_addr_body_preservation (alu : F64Alu) (env : ExtEnv)
    (dst dataPtr idx : Reg) (base : Addr) (idxWord : Word64)
    (body : List TaggedInst) (sOrig sOpt : ExecState)
    (hnePtr : dst ≠ dataPtr) (hneIdx : dst ≠ idx)
    (hdbu : DefBeforeUse dst ⟨.addrElem dst dataPtr idx, false⟩ body)
    (hsim : LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrig sOpt)
    (hptr : (sOrig.regs.get dataPtr).asAddr? = some base)
    (hidx : sOrig.regs.get idx = .vRaw64 idxWord)
    (hptrInv : SeqNotWritesReg dataPtr body)
    (hidxInv : SeqNotWritesReg idx body)
    (hdstInv : SeqNotWritesReg dst (hoistAddrFromBody dst dataPtr idx body)) :
    (∀ sOrig', execSeq alu env body sOrig = .ok sOrig' →
      ∃ sOpt', execSeq alu env (hoistAddrFromBody dst dataPtr idx body) sOpt = .ok sOpt' ∧
        LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrig' sOpt' ∧
        (sOrig'.regs.get dataPtr).asAddr? = some base ∧
        sOrig'.regs.get idx = .vRaw64 idxWord) ∧
    (∀ tr1, execSeq alu env body sOrig = .trap tr1 →
      ∃ tr2, execSeq alu env (hoistAddrFromBody dst dataPtr idx body) sOpt = .trap tr2) := by
  induction hdbu generalizing sOrig sOpt with
  | nil =>
      constructor
      · intro sOrig' h1; cases h1; exact ⟨sOpt, rfl, hsim, hptr, hidx⟩
      · intro tr1 h1; cases h1
  | hit rest =>
      have hptr_tl : SeqNotWritesReg dataPtr rest := fun x hx => hptrInv x (List.mem_cons_of_mem _ hx)
      have hidx_tl : SeqNotWritesReg idx rest := fun x hx => hidxInv x (List.mem_cons_of_mem _ hx)
      simp only [hoistAddrFromBody, beq_self_eq_true, ↓reduceIte] at hdstInv ⊢
      let sOrigM : ExecState :=
        { sOrig with regs := sOrig.regs.set dst (.vPtr (elemAddr base idxWord.toNat)) }
      have hstepOrig : stepInst alu env ⟨.addrElem dst dataPtr idx, false⟩ sOrig = .ok sOrigM := by
        simp [stepInst, hptr, hidx, sOrigM]
      have hsimM : LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrigM sOpt := by
        refine ⟨hsim.memEq, ?_, hsim.hoistEq⟩
        exact regsEqExcept_set_tmp_left dst sOrig.regs sOpt.regs _ hsim.regsEq
      have hOrigDstM : sOrigM.regs.get dst = .vPtr (elemAddr base idxWord.toNat) :=
        RegFile.get_set_same sOrig.regs dst _
      have hptrM : (sOrigM.regs.get dataPtr).asAddr? = some base := by
        change ((sOrig.regs.set dst _).get dataPtr).asAddr? = some base
        rw [RegFile.get_set_other sOrig.regs dst dataPtr _ hnePtr]; exact hptr
      have hidxM : sOrigM.regs.get idx = .vRaw64 idxWord := by
        change (sOrig.regs.set dst _).get idx = .vRaw64 idxWord
        rw [RegFile.get_set_other sOrig.regs dst idx _ hneIdx]; exact hidx
      have htail := hoist_addr_tail_sim alu env dst dataPtr idx base idxWord rest sOrigM sOpt
        hnePtr hneIdx hsimM hOrigDstM hptrM hidxM hptr_tl hidx_tl hdstInv
      constructor
      · intro sOrig' h1
        simp only [execSeq, hstepOrig] at h1
        rcases htail.1 sOrig' h1 with ⟨sOpt', h2, hsim', _, hp', hi'⟩
        exact ⟨sOpt', h2, hsim', hp', hi'⟩
      · intro tr1 h1
        simp only [execSeq, hstepOrig] at h1
        exact htail.2 tr1 h1
  | step inst rest hnr hrest ih =>
      have hptr_hd := hptrInv inst (List.mem_cons_self ..)
      have hptr_tl : SeqNotWritesReg dataPtr rest := fun x hx => hptrInv x (List.mem_cons_of_mem _ hx)
      have hidx_hd := hidxInv inst (List.mem_cons_self ..)
      have hidx_tl : SeqNotWritesReg idx rest := fun x hx => hidxInv x (List.mem_cons_of_mem _ hx)
      by_cases hmatch : inst == ⟨.addrElem dst dataPtr idx, false⟩
      · have heq : inst = ⟨.addrElem dst dataPtr idx, false⟩ := beq_iff_eq.mp hmatch
        subst heq
        simp only [hoistAddrFromBody, beq_self_eq_true, ↓reduceIte] at hdstInv ⊢
        let sOrigM : ExecState :=
          { sOrig with regs := sOrig.regs.set dst (.vPtr (elemAddr base idxWord.toNat)) }
        have hstepOrig : stepInst alu env ⟨.addrElem dst dataPtr idx, false⟩ sOrig = .ok sOrigM := by
          simp [stepInst, hptr, hidx, sOrigM]
        have hsimM : LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrigM sOpt := by
          refine ⟨hsim.memEq, ?_, hsim.hoistEq⟩
          exact regsEqExcept_set_tmp_left dst sOrig.regs sOpt.regs _ hsim.regsEq
        have hOrigDstM : sOrigM.regs.get dst = .vPtr (elemAddr base idxWord.toNat) :=
          RegFile.get_set_same sOrig.regs dst _
        have hptrM : (sOrigM.regs.get dataPtr).asAddr? = some base := by
          change ((sOrig.regs.set dst _).get dataPtr).asAddr? = some base
          rw [RegFile.get_set_other sOrig.regs dst dataPtr _ hnePtr]; exact hptr
        have hidxM : sOrigM.regs.get idx = .vRaw64 idxWord := by
          change (sOrig.regs.set dst _).get idx = .vRaw64 idxWord
          rw [RegFile.get_set_other sOrig.regs dst idx _ hneIdx]; exact hidx
        have htail := hoist_addr_tail_sim alu env dst dataPtr idx base idxWord rest sOrigM sOpt
          hnePtr hneIdx hsimM hOrigDstM hptrM hidxM hptr_tl hidx_tl hdstInv
        constructor
        · intro sOrig' h1
          simp only [execSeq, hstepOrig] at h1
          rcases htail.1 sOrig' h1 with ⟨sOpt', h2, hsim', _, hp', hi'⟩
          exact ⟨sOpt', h2, hsim', hp', hi'⟩
        · intro tr1 h1
          simp only [execSeq, hstepOrig] at h1
          exact htail.2 tr1 h1
      · simp only [hoistAddrFromBody, hmatch, Bool.false_eq_true, ↓reduceIte] at hdstInv ⊢
        have hdst_hd := hdstInv inst (List.mem_cons_self ..)
        have hdst_tl : SeqNotWritesReg dst (hoistAddrFromBody dst dataPtr idx rest) :=
          fun x hx => hdstInv x (List.mem_cons_of_mem _ hx)
        have hread : ∀ r, r ∈ inst.op.srcRegs → sOrig.regs.get r = sOpt.regs.get r := by
          intro r hr; apply hsim.regsEq; intro heq; subst heq; exact hnr hr
        have hstep := step_preserves_loopSimRel alu env inst dst (.vPtr (elemAddr base idxWord.toNat))
          sOrig sOpt hsim hdst_hd hread
        constructor
        · intro sOrig' h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr => rw [hs1] at h1; contradiction
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hptrM : (sOrigM.regs.get dataPtr).asAddr? = some base := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dataPtr hptr_hd hs1]; exact hptr
              have hidxM : sOrigM.regs.get idx = .vRaw64 idxWord := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM idx hidx_hd hs1]; exact hidx
              exact (ih sOrigM sOptM hsimM hptrM hidxM hptr_tl hidx_tl hdst_tl).1 sOrig' h1
        · intro tr1 h1
          simp only [execSeq] at h1 ⊢
          cases hs1 : stepInst alu env inst sOrig with
          | trap tr =>
              rw [hs1] at h1
              rcases hstep.2 tr hs1 with ⟨tr2, hs2⟩
              rw [hs2]; exact ⟨tr2, rfl⟩
          | ok sOrigM =>
              rw [hs1] at h1
              rcases hstep.1 sOrigM hs1 with ⟨sOptM, hs2, hsimM⟩
              rw [hs2]
              have hptrM : (sOrigM.regs.get dataPtr).asAddr? = some base := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM dataPtr hptr_hd hs1]; exact hptr
              have hidxM : sOrigM.regs.get idx = .vRaw64 idxWord := by
                rw [step_preserves_unwritten_reg alu env inst sOrig sOrigM idx hidx_hd hs1]; exact hidx
              exact (ih sOrigM sOptM hsimM hptrM hidxM hptr_tl hidx_tl hdst_tl).2 tr1 h1

/-- **MASTER THEOREM 2 — End-to-End Multi-Iteration Address Hoisting Soundness**:
    Hoisting loop-invariant `addrElem dst dataPtr idx` into the preheader preserves exact
    memory and all registers `r ≠ dst` (and exact `elemAddr base idxWord.toNat` in `dst`)
    for every `n : Nat`, even when the loop mutates memory! -/
theorem loop_addr_hoist_multi_iter_sound (alu : F64Alu) (env : ExtEnv)
    (fn : LoopFunc) (dst dataPtr idx : Reg) (n : Nat)
    (st stPre : ExecState) (base : Addr) (idxWord : Word64)
    (hNotCrypto : fn.metaInfo.cryptosafe = false)
    (hnePtr : dst ≠ dataPtr) (hneIdx : dst ≠ idx)
    (hpre : execSeq alu env fn.preheader st = .ok stPre)
    (hptr : (stPre.regs.get dataPtr).asAddr? = some base)
    (hidx : stPre.regs.get idx = .vRaw64 idxWord)
    (hdbu : DefBeforeUse dst ⟨.addrElem dst dataPtr idx, false⟩ fn.body)
    (hptrInv : SeqNotWritesReg dataPtr fn.body)
    (hidxInv : SeqNotWritesReg idx fn.body)
    (hdstInv : SeqNotWritesReg dst (hoistAddrFromBody dst dataPtr idx fn.body)) :
    (∀ sOrig, execLoopFunc alu env fn n st = .ok sOrig →
      ∃ sOpt, execLoopFunc alu env (optHoistAddrElem fn dst dataPtr idx true) n st = .ok sOpt ∧
        LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrig sOpt) ∧
    (∀ tr1, execLoopFunc alu env fn n st = .trap tr1 →
      ∃ tr2, execLoopFunc alu env (optHoistAddrElem fn dst dataPtr idx true) n st = .trap tr2) := by
  have hopt : optHoistAddrElem fn dst dataPtr idx true =
      { metaInfo  := fn.metaInfo,
        preheader := fn.preheader ++ [⟨.addrElem dst dataPtr idx, false⟩],
        body      := hoistAddrFromBody dst dataPtr idx fn.body } := by
    simp [optHoistAddrElem, hNotCrypto]
  let stPreOpt : ExecState :=
    { stPre with regs := stPre.regs.set dst (.vPtr (elemAddr base idxWord.toNat)) }
  have hpreOpt : execSeq alu env (fn.preheader ++ [⟨.addrElem dst dataPtr idx, false⟩]) st = .ok stPreOpt := by
    rw [execSeq_append, hpre]
    simp [execSeq, stepInst, hptr, hidx, stPreOpt]
  have hsim0 : LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) stPre stPreOpt := by
    refine ⟨rfl, ?_, RegFile.get_set_same stPre.regs dst _⟩
    intro r hr
    rw [RegFile.get_set_other stPre.regs dst r _ (Ne.symm hr)]
  have hloop : ∀ k sO sP,
      LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sO sP →
      (sO.regs.get dataPtr).asAddr? = some base →
      sO.regs.get idx = .vRaw64 idxWord →
      (∀ sOrig', execLoopN alu env fn.body k sO = .ok sOrig' →
        ∃ sOpt', execLoopN alu env (hoistAddrFromBody dst dataPtr idx fn.body) k sP = .ok sOpt' ∧
          LoopSimRel dst (.vPtr (elemAddr base idxWord.toNat)) sOrig' sOpt') ∧
      (∀ tr1, execLoopN alu env fn.body k sO = .trap tr1 →
        ∃ tr2, execLoopN alu env (hoistAddrFromBody dst dataPtr idx fn.body) k sP = .trap tr2) := by
    intro k
    induction k with
    | zero =>
        intro sO sP hsim _ _
        exact ⟨fun _ h => by cases h; exact ⟨sP, rfl, hsim⟩, fun _ h => by cases h⟩
    | succ m ih =>
        intro sO sP hsim hp hi
        have hbody := hoist_addr_body_preservation alu env dst dataPtr idx base idxWord fn.body
          sO sP hnePtr hneIdx hdbu hsim hp hi hptrInv hidxInv hdstInv
        constructor
        · intro sOrig' h1
          simp only [execLoopN] at h1 ⊢
          cases hb1 : execSeq alu env fn.body sO with
          | trap tr => rw [hb1] at h1; contradiction
          | ok sOM =>
              rw [hb1] at h1
              rcases hbody.1 sOM hb1 with ⟨sPM, hb2, hsimM, hpM, hiM⟩
              rw [hb2]
              exact (ih sOM sPM hsimM hpM hiM).1 sOrig' h1
        · intro tr1 h1
          simp only [execLoopN] at h1 ⊢
          cases hb1 : execSeq alu env fn.body sO with
          | trap tr =>
              rw [hb1] at h1
              rcases hbody.2 tr hb1 with ⟨tr2, hb2⟩
              rw [hb2]; exact ⟨tr2, rfl⟩
          | ok sOM =>
              rw [hb1] at h1
              rcases hbody.1 sOM hb1 with ⟨sPM, hb2, hsimM, hpM, hiM⟩
              rw [hb2]
              exact (ih sOM sPM hsimM hpM hiM).2 tr1 h1
  have hl := hloop n stPre stPreOpt hsim0 hptr hidx
  constructor
  · intro sOrig h1
    unfold execLoopFunc at h1 ⊢
    rw [hpre] at h1
    rw [hopt]; dsimp only; rw [hpreOpt]
    exact hl.1 sOrig h1
  · intro tr1 h1
    unfold execLoopFunc at h1 ⊢
    rw [hpre] at h1
    rw [hopt]; dsimp only; rw [hpreOpt]
    exact hl.2 tr1 h1

/-! ### 6.2 `@cryptosafe` & `#secret` Guard Soundness Theorems -/

/-- **MASTER THEOREM 3 — `@cryptosafe` Verbatim State & Side-Channel Trace Preservation**:
    When `fn.metaInfo.cryptosafe = true`, BOTH `optHoistF64Load` and `optHoistAddrElem`
    return `fn` syntactically unchanged — guaranteeing bit-identical registers, memory,
    AND exact microarchitectural `LeakEvent` traces for ALL iteration counts `n : Nat`
    and ALL initial states `st`! -/
theorem cryptosafe_opt_preserves_state_and_trace (alu : F64Alu) (env : ExtEnv)
    (fn : LoopFunc) (dst base idx : Reg) (off : Int) (guardOk : Bool)
    (n : Nat) (st : ExecState)
    (hCrypto : fn.metaInfo.cryptosafe = true) :
    optHoistF64Load fn dst base off guardOk = fn ∧
    optHoistAddrElem fn dst base idx guardOk = fn ∧
    execLoopFunc alu env (optHoistF64Load fn dst base off guardOk) n st =
      execLoopFunc alu env fn n st ∧
    execLoopFunc alu env (optHoistAddrElem fn dst base idx guardOk) n st =
      execLoopFunc alu env fn n st := by
  have h1 : optHoistF64Load fn dst base off guardOk = fn := by
    simp [optHoistF64Load, hCrypto]
  have h2 : optHoistAddrElem fn dst base idx guardOk = fn := by
    simp [optHoistAddrElem, hCrypto]
  exact ⟨h1, h2, by rw [h1], by rw [h2]⟩

/-- **MASTER THEOREM 4 — `#secret` Taint Non-Hoisting Preservation**:
    Even in a non-`@cryptosafe` function, any `#secret`-tagged instruction (`inst.sec = true`)
    is NEVER removed from the loop body by `hoistLoadFromBody` or `hoistAddrFromBody`,
    preserving its exact in-loop execution count and memory-access trace. -/
theorem secret_inst_never_removed_by_hoist (dst base idx : Reg) (off : Int)
    (body : List TaggedInst) (inst : TaggedInst)
    (hmem : inst ∈ body) (hsec : inst.sec = true) :
    inst ∈ hoistLoadFromBody dst base off body ∧
    inst ∈ hoistAddrFromBody dst base idx body := by
  induction body with
  | nil => cases hmem
  | cons x xs ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hne1 : (inst == ⟨.loadF64 dst base off, false⟩) = false := by
          cases hcmp : (inst == ⟨.loadF64 dst base off, false⟩) with
          | false => rfl
          | true =>
              have heq := beq_iff_eq.mp hcmp
              have : inst.sec = false := by rw [heq]
              rw [hsec] at this
              contradiction
        have hne2 : (inst == ⟨.addrElem dst base idx, false⟩) = false := by
          cases hcmp : (inst == ⟨.addrElem dst base idx, false⟩) with
          | false => rfl
          | true =>
              have heq := beq_iff_eq.mp hcmp
              have : inst.sec = false := by rw [heq]
              rw [hsec] at this
              contradiction
        constructor
        · simp [hoistLoadFromBody, hne1]
        · simp [hoistAddrFromBody, hne2]
      · rcases ih htl with ⟨ih1, ih2⟩
        constructor
        · unfold hoistLoadFromBody
          split
          · exact ih1
          · exact List.mem_cons_of_mem _ ih1
        · unfold hoistAddrFromBody
          split
          · exact ih2
          · exact List.mem_cons_of_mem _ ih2

/-! ============================================================================
    Part 7: Explicit Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Concrete deterministic `F64Alu` for counterexample and witness evaluation:
    XOR-mixes bits for `fadd`, bitwise-difference for `fsub`, and preserves exact
    64-bit sensitivity to every sign, exponent, and NaN payload bit. -/
def concreteAlu : F64Alu where
  fadd a b := a ^^^ b
  fsub a b := a - b
  fmul a b := a + b

/-- Empty external call environment for self-contained counterexamples. -/
def emptyExtEnv : ExtEnv where
  evalRO  _ _   := none
  evalMut _ _ _ := none

/-- Helper: single-address linear memory mapping `addr ↦ some w`, everything else `none`. -/
def singleWordMem (addr : Addr) (w : Word64) : MemState where
  rawMem  a := if a == addr then some w else none
  regions _ := none

/-- Helper: two-address linear memory mapping `a1 ↦ some w1`, `a2 ↦ some w2`. -/
def twoWordMem (a1 : Addr) (w1 : Word64) (a2 : Addr) (w2 : Word64) : MemState where
  rawMem  a := if a == a1 then some w1 else if a == a2 then some w2 else none
  regions _ := none

/-- Helper: completely unmapped memory (simulating null / unmapped pointer dereference). -/
def emptyMem : MemState where
  rawMem  _ := none
  regions _ := none

/-- **Negative Control 7.1 (Aliased Store Breaks `load_f64` Hoisting)**:
    Dropping Zed's zero-value-aliasing / read-only invariance allows an in-loop
    `storeF64` to the same address to make the hoisted `loadF64` return stale bits
    (`F64_ONE` instead of `F64_NEG_ZERO`) on iteration 2. -/
theorem neg_ctrl_aliased_store_breaks_f64_load_hoist :
    let baseAddr : Addr := 0x1000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vF64 F64_NEG_ZERO, .vF64 F64_POS_ZERO],
      mem   := singleWordMem baseAddr F64_ONE,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 2 0 0, false⟩, ⟨.storeF64 0 0 1, false⟩]
    }
    let fnBadOpt := optHoistF64Load fn 2 0 0 true
    ¬ (∃ sOrig sOpt,
        execLoopFunc concreteAlu emptyExtEnv fn 2 st0 = .ok sOrig ∧
        execLoopFunc concreteAlu emptyExtEnv fnBadOpt 2 st0 = .ok sOpt ∧
        sOrig.regs.get 2 = sOpt.regs.get 2) := by
  dsimp only
  rintro ⟨sOrig, sOpt, h1, h2, heq⟩
  cases h1
  cases h2
  have hne : (Val.vF64 F64_NEG_ZERO) ≠ (Val.vF64 F64_ONE) := by decide
  exact hne heq

/-- **Negative Control 7.2 (Hoisting RC Offset `-16` Across `rcDup` Is Unsound)**:
    Dropping `off ≠ -16` (`FLAT_OFF_RC`) in `hoist_ro_flat_and_loads` allows hoisting
    a load of the refcount word across an in-loop `s1_rc_dup` (`rcDup`), reading stale
    refcount `1#64` instead of updated `2#64` on iteration 2. -/
theorem neg_ctrl_rc_offset_neg16_hoist_unsound :
    let hdrAddr : Addr := 0x2000#64
    let rcAddr  : Addr := addOffset hdrAddr FLAT_OFF_RC
    let st0 : ExecState := {
      regs  := [.vPtr hdrAddr, .vF64 F64_POS_ZERO],
      mem   := singleWordMem rcAddr 1#64,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 1 0 FLAT_OFF_RC, false⟩, ⟨.rcDup 0, false⟩]
    }
    let fnBadOpt := optHoistF64Load fn 1 0 FLAT_OFF_RC true
    ¬ (∃ sOrig sOpt,
        execLoopFunc concreteAlu emptyExtEnv fn 2 st0 = .ok sOrig ∧
        execLoopFunc concreteAlu emptyExtEnv fnBadOpt 2 st0 = .ok sOpt ∧
        sOrig.regs.get 1 = sOpt.regs.get 1) := by
  dsimp only
  rintro ⟨sOrig, sOpt, h1, h2, heq⟩
  cases h1
  cases h2
  have hne : (Val.vF64 2#64) ≠ (Val.vF64 1#64) := by decide
  exact hne heq

/-- **Negative Control 7.3 (Zero-Trip Un-Pre-Dereferenced Load Hoist Introduces Spurious Trap)**:
    Dropping the `PreDerefMapped` (`prederefMaxOff`) guard allows hoisting a `loadF64`
    into the preheader on a 0-iteration loop (`n = 0`) with an unmapped / null pointer:
    the original 0-trip loop succeeds with `.ok`, while the hoisted version traps! -/
theorem neg_ctrl_zero_trip_unprederef_load_hoist_traps :
    let st0 : ExecState := {
      regs  := [.vPtr NULL_ADDR, .vF64 F64_POS_ZERO],
      mem   := emptyMem,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 1 0 0, false⟩]
    }
    let fnBadOpt := optHoistF64Load fn 1 0 0 true
    (∃ sOrig, execLoopFunc concreteAlu emptyExtEnv fn 0 st0 = .ok sOrig) ∧
    ¬ (∃ sOpt, execLoopFunc concreteAlu emptyExtEnv fnBadOpt 0 st0 = .ok sOpt) := by
  dsimp only
  constructor
  · exact ⟨{ regs := [.vPtr NULL_ADDR, .vF64 F64_POS_ZERO], mem := emptyMem, trace := [] }, rfl⟩
  · rintro ⟨sOpt, h2⟩
    cases h2

/-- **Negative Control 7.4 (Intervening `storeF64` Breaks Direct `load_f64` Fusion)**:
    Dropping the `clean` (no intervening store) check in `fuse_mem` changes the loaded
    `f64` value from `F64_ONE` (pre-store) to `F64_NEG_ONE` (post-store). -/
theorem neg_ctrl_intervening_store_breaks_load_f64_fusion :
    let baseAddr : Addr := 0x3000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vF64 F64_NEG_ONE, .vRaw64 0#64, .vF64 F64_POS_ZERO],
      mem   := singleWordMem baseAddr F64_ONE,
      trace := []
    }
    let origSeq : List TaggedInst :=
      [⟨.loadI64 2 0 0, false⟩, ⟨.storeF64 0 0 1, false⟩, ⟨.f64FromBits 3 2, false⟩]
    let badFusedSeq : List TaggedInst :=
      [⟨.storeF64 0 0 1, false⟩, ⟨.loadF64 3 0 0, false⟩]
    ¬ (∃ sOrig sOpt,
        execSeq concreteAlu emptyExtEnv origSeq st0 = .ok sOrig ∧
        execSeq concreteAlu emptyExtEnv badFusedSeq st0 = .ok sOpt ∧
        sOrig.regs.get 3 = sOpt.regs.get 3) := by
  dsimp only
  rintro ⟨sOrig, sOpt, h1, h2, heq⟩
  cases h1
  cases h2
  have hne : (Val.vF64 F64_ONE) ≠ (Val.vF64 F64_NEG_ONE) := by decide
  exact hne heq

/-- **Negative Control 7.5 (Intervening `wipe` Breaks Direct `load_f64` Fusion)**:
    Dropping the `o != IR[#wipe]` guard in `fuse_mem` (line 266 of `ir_opt_f64_mem.zed`)
    reads wiped zeroes (`F64_POS_ZERO`) instead of pre-wipe `F64_ONE`. -/
theorem neg_ctrl_intervening_wipe_breaks_load_f64_fusion :
    let baseAddr : Addr := 0x3000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vRaw64 0#64, .vF64 F64_POS_ZERO],
      mem   := singleWordMem baseAddr F64_ONE,
      trace := []
    }
    let origSeq : List TaggedInst :=
      [⟨.loadI64 1 0 0, false⟩, ⟨.wipe 0 0, false⟩, ⟨.f64FromBits 2 1, false⟩]
    let badFusedSeq : List TaggedInst :=
      [⟨.wipe 0 0, false⟩, ⟨.loadF64 2 0 0, false⟩]
    ¬ (∃ sOrig sOpt,
        execSeq concreteAlu emptyExtEnv origSeq st0 = .ok sOrig ∧
        execSeq concreteAlu emptyExtEnv badFusedSeq st0 = .ok sOpt ∧
        sOrig.regs.get 2 = sOpt.regs.get 2) := by
  dsimp only
  rintro ⟨sOrig, sOpt, h1, h2, heq⟩
  cases h1
  cases h2
  have hne : (Val.vF64 F64_ONE) ≠ (Val.vF64 F64_POS_ZERO) := by decide
  exact hne heq

/-- **Negative Control 7.6 (Non-Raw Boxed Int Breaks `s1_f64_from_bits` Rewrite)**:
    Dropping `f64_compute_raw` (`isRawVal`) and rewriting `callS1F64FromBits` to `f64FromBits`
    on a `.vBoxedInt` causes `.trap` while `callS1F64FromBits` succeeds! -/
theorem neg_ctrl_non_raw_arg_breaks_s1_f64_from_bits_rewrite :
    let st0 : ExecState := {
      regs  := [.vBoxedInt (F64_ONE <<< 1), .vF64 F64_POS_ZERO],
      mem   := emptyMem,
      trace := []
    }
    (∃ sOrig, stepInst concreteAlu emptyExtEnv ⟨.callS1F64FromBits 1 0, false⟩ st0 = .ok sOrig) ∧
    ¬ (∃ sOpt, stepInst concreteAlu emptyExtEnv ⟨.f64FromBits 1 0, false⟩ st0 = .ok sOpt) := by
  dsimp only
  constructor
  · exact ⟨{ regs := [.vBoxedInt (F64_ONE <<< 1), .vF64 (f64FromBits (unboxIntBits (F64_ONE <<< 1)))],
             mem := emptyMem, trace := [] }, rfl⟩
  · rintro ⟨sOpt, h2⟩
    cases h2

/-- **Negative Control 7.7 (Naive IEEE-754 Canonicalization Breaks Bit-Exactness)**:
    Any transform that quietens signaling NaNs (`sNaN -> qNaN`) or normalizes `-0.0 -> +0.0`
    fails bit-exact IEEE-754 preservation on `F64_SNAN_LOW` and `F64_NEG_ZERO`, whereas
    Zed's `f64FromBits ∘ f64ToBits` preserves both bit-for-bit. -/
theorem neg_ctrl_snan_quietening_breaks_bit_exact_roundtrip :
    let quieten : F64Bits → F64Bits := fun x =>
      if f64IsSNaN x then x ||| BitVec.ofNat 64 F64_QNAN_BIT
      else if f64IsNegZero x then F64_POS_ZERO
      else x
    ¬ (quieten F64_SNAN_LOW = f64FromBits (f64ToBits F64_SNAN_LOW)) ∧
    ¬ (quieten F64_NEG_ZERO = f64FromBits (f64ToBits F64_NEG_ZERO)) := by
  decide

/-- **Negative Control 7.8 (Dropping `@cryptosafe` Guard Leaks Loop Trip Count in Trace)**:
    Hoisting a `loadF64` out of a 2-iteration loop reduces the microarchitectural
    `LeakEvent` trace from 2 `.memLoad` events to 1 `.memLoad` event — violating
    `@cryptosafe` constant-time trace equivalence. -/
theorem neg_ctrl_cryptosafe_hoist_leaks_trace :
    let baseAddr : Addr := 0x4000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vF64 F64_POS_ZERO],
      mem   := singleWordMem baseAddr F64_ONE,
      trace := []
    }
    let fnUnprotected : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 1 0 0, false⟩]
    }
    let fnHoisted := optHoistF64Load fnUnprotected 1 0 0 true
    ¬ (∃ sOrig sOpt,
        execLoopFunc concreteAlu emptyExtEnv fnUnprotected 2 st0 = .ok sOrig ∧
        execLoopFunc concreteAlu emptyExtEnv fnHoisted 2 st0 = .ok sOpt ∧
        sOrig.trace = sOpt.trace) := by
  dsimp only
  rintro ⟨sOrig, sOpt, h1, h2, heq⟩
  cases h1
  cases h2
  have hlen : ([LeakEvent.memLoad (addOffset 0x4000#64 0), LeakEvent.memLoad (addOffset 0x4000#64 0)] : List LeakEvent) ≠
              [LeakEvent.memLoad (addOffset 0x4000#64 0)] := by decide
  exact hlen heq

/-- **Negative Control 7.9 (Hoisting `#secret` Load Leaks Trace on 0-Trip Loop)**:
    If a `#secret`-tagged load were speculatively hoisted into the preheader, a 0-trip
    loop would emit `[.memLoad addr]` in the trace when the original emits `[]`! -/
theorem neg_ctrl_secret_load_hoist_leaks_zero_trip_trace :
    let baseAddr : Addr := 0x5000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vF64 F64_POS_ZERO],
      mem   := singleWordMem baseAddr F64_ONE,
      trace := []
    }
    let fnOrig : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 1 0 0, true⟩]
    }
    let fnBuggyHoist : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [⟨.loadF64 1 0 0, true⟩],
      body      := []
    }
    ¬ (∃ sOrig sOpt,
        execLoopFunc concreteAlu emptyExtEnv fnOrig 0 st0 = .ok sOrig ∧
        execLoopFunc concreteAlu emptyExtEnv fnBuggyHoist 0 st0 = .ok sOpt ∧
        sOrig.trace = sOpt.trace) := by
  dsimp only
  rintro ⟨sOrig, sOpt, h1, h2, heq⟩
  cases h1
  cases h2
  cases heq

/-- **Negative Control 7.10 (Loop-Variant Index Breaks `addrElem` Hoisting)**:
    Dropping `SeqNotWritesReg idx body` allows hoisting `addrElem dst dataPtr idx` when
    `idx` is incremented each iteration (`idx := idx + 1`), producing stale address
    `elemAddr base 0` instead of `elemAddr base 1` on iteration 2. -/
theorem neg_ctrl_loop_variant_idx_breaks_addr_hoist :
    let dataBase : Addr := 0x6000#64
    let st0 : ExecState := {
      regs  := [.vPtr dataBase, .vRaw64 0#64, .vRaw64 1#64, .vPtr NULL_ADDR],
      mem   := emptyMem,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.addrElem 3 0 1, false⟩, ⟨.addI64 1 1 2, false⟩]
    }
    let fnBadOpt := optHoistAddrElem fn 3 0 1 true
    ¬ (∃ sOrig sOpt,
        execLoopFunc concreteAlu emptyExtEnv fn 2 st0 = .ok sOrig ∧
        execLoopFunc concreteAlu emptyExtEnv fnBadOpt 2 st0 = .ok sOpt ∧
        sOrig.regs.get 3 = sOpt.regs.get 3) := by
  dsimp only
  rintro ⟨sOrig, sOpt, h1, h2, heq⟩
  cases h1
  cases h2
  have hne : (Val.vPtr (elemAddr 0x6000#64 1)) ≠ (Val.vPtr (elemAddr 0x6000#64 0)) := by decide
  exact hne heq

/-! ============================================================================
    Part 8: Kernel-Checked Executable End-to-End Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- **Witness 8.1 (4-Iteration Bit-Exact `f64` Load Hoisting Including `sNaN`)**:
    Hoisting an invariant `loadF64` holding `F64_NEG_SNAN` out of a 4-iteration
    accumulation loop yields bit-identical accumulator `r2` and loaded `r1` while
    reducing `.memLoad` count from 4 to 1! -/
theorem witness_4iter_f64_load_hoist_snan_bit_exact :
    let baseAddr : Addr := 0x8000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vF64 F64_POS_ZERO, .vF64 F64_NEG_ZERO],
      mem   := singleWordMem baseAddr F64_NEG_SNAN,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 1 0 0, false⟩, ⟨.fmul 2 2 1, false⟩]
    }
    let fnOpt := optHoistF64Load fn 1 0 0 true
    match execLoopFunc concreteAlu emptyExtEnv fn 4 st0,
          execLoopFunc concreteAlu emptyExtEnv fnOpt 4 st0 with
    | .ok sOrig, .ok sOpt =>
        sOrig.regs.get 1 = sOpt.regs.get 1 ∧
        sOrig.regs.get 2 = sOpt.regs.get 2 ∧
        sOrig.regs.get 1 = .vF64 F64_NEG_SNAN ∧
        sOrig.trace.length = 4 ∧
        sOpt.trace.length = 1
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Witness 8.2 (Zero-Trip Pre-Dereferenced Loop Safety)**:
    When `baseAddr` is pre-dereferenced (mapped), hoisting `loadF64` into the preheader
    on a 0-iteration loop (`n = 0`) succeeds without trapping and leaves all non-hoisted
    registers bit-identical. -/
theorem witness_zero_trip_prederef_safe :
    let baseAddr : Addr := 0x8000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vF64 F64_POS_ZERO, .vF64 F64_ONE],
      mem   := singleWordMem baseAddr F64_NEG_ZERO,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 1 0 0, false⟩, ⟨.fadd 2 2 1, false⟩]
    }
    let fnOpt := optHoistF64Load fn 1 0 0 true
    match execLoopFunc concreteAlu emptyExtEnv fn 0 st0,
          execLoopFunc concreteAlu emptyExtEnv fnOpt 0 st0 with
    | .ok sOrig, .ok sOpt =>
        sOrig.regs.get 0 = sOpt.regs.get 0 ∧
        sOrig.regs.get 2 = sOpt.regs.get 2 ∧
        sOpt.regs.get 1 = .vF64 F64_NEG_ZERO
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Witness 8.3 (Zero-Value-Aliasing Disjoint-Region Write + Hoisted `f64` Load)**:
    Loop reads hoisted `src` (`0x9000`) while storing updated `f64` accumulator into
    disjoint `dst` (`0xA000`) for 3 iterations: both memory at `dst` and registers are
    bit-identical! -/
theorem witness_zero_alias_disjoint_write_3iter :
    let srcAddr : Addr := 0x9000#64
    let dstAddr : Addr := 0xA000#64
    let st0 : ExecState := {
      regs  := [.vPtr srcAddr, .vPtr dstAddr, .vF64 F64_POS_ZERO, .vF64 F64_ONE],
      mem   := twoWordMem srcAddr F64_SNAN_LOW dstAddr F64_POS_ZERO,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨false⟩,
      preheader := [],
      body      := [⟨.loadF64 2 0 0, false⟩, ⟨.fmul 3 3 2, false⟩, ⟨.storeF64 1 0 3, false⟩]
    }
    let fnOpt := optHoistF64Load fn 2 0 0 true
    match execLoopFunc concreteAlu emptyExtEnv fn 3 st0,
          execLoopFunc concreteAlu emptyExtEnv fnOpt 3 st0 with
    | .ok sOrig, .ok sOpt =>
        sOrig.regs.get 2 = sOpt.regs.get 2 ∧
        sOrig.regs.get 3 = sOpt.regs.get 3 ∧
        sOrig.mem.loadWord dstAddr = sOpt.mem.loadWord dstAddr ∧
        sOrig.mem.loadWord srcAddr = some F64_SNAN_LOW
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Witness 8.4 (`@cryptosafe` Verbatim Preservation of State & 3-Load Trace)**:
    When `metaInfo.cryptosafe = true`, `optHoistF64Load` leaves the loop verbatim,
    preserving registers, memory, AND the exact 3-event `.memLoad` trace. -/
theorem witness_cryptosafe_verbatim_3iter :
    let baseAddr : Addr := 0xB000#64
    let st0 : ExecState := {
      regs  := [.vPtr baseAddr, .vF64 F64_POS_ZERO],
      mem   := singleWordMem baseAddr F64_NEG_ZERO,
      trace := []
    }
    let fn : LoopFunc := {
      metaInfo  := ⟨true⟩,
      preheader := [],
      body      := [⟨.loadF64 1 0 0, false⟩]
    }
    let fnOpt := optHoistF64Load fn 1 0 0 true
    match execLoopFunc concreteAlu emptyExtEnv fn 3 st0,
          execLoopFunc concreteAlu emptyExtEnv fnOpt 3 st0 with
    | .ok sOrig, .ok sOpt =>
        fnOpt = fn ∧
        sOrig.regs.get 1 = sOpt.regs.get 1 ∧
        sOrig.trace = sOpt.trace ∧
        sOpt.trace.length = 3
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Witness 8.5 (Direct `load_f64` & `store_f64` Fusion Preserving `F64_NEG_SNAN`)**:
    End-to-end kernel check of `loadI64 + f64FromBits -> loadF64` followed by
    `f64ToBits + storeI64 -> storeF64` copying `F64_NEG_SNAN` bit-for-bit across regions. -/
theorem witness_load_and_store_f64_fusion_bit_exact :
    let srcAddr : Addr := 0xC000#64
    let dstAddr : Addr := 0xD000#64
    let st0 : ExecState := {
      regs  := [.vPtr srcAddr, .vPtr dstAddr, .vRaw64 0#64, .vF64 F64_POS_ZERO, .vRaw64 0#64],
      mem   := twoWordMem srcAddr F64_NEG_SNAN dstAddr F64_POS_ZERO,
      trace := []
    }
    let origSeq : List TaggedInst :=
      [⟨.loadI64 2 0 0, false⟩, ⟨.f64FromBits 3 2, false⟩,
       ⟨.f64ToBits 4 3, false⟩, ⟨.storeI64 1 0 4, false⟩]
    let fusedSeq : List TaggedInst :=
      [⟨.loadF64 3 0 0, false⟩, ⟨.storeF64 1 0 3, false⟩]
    match execSeq concreteAlu emptyExtEnv origSeq st0,
          execSeq concreteAlu emptyExtEnv fusedSeq st0 with
    | .ok sOrig, .ok sOpt =>
        sOrig.regs.get 3 = .vF64 F64_NEG_SNAN ∧
        sOpt.regs.get 3 = .vF64 F64_NEG_SNAN ∧
        sOrig.mem.loadWord dstAddr = some F64_NEG_SNAN ∧
        sOpt.mem.loadWord dstAddr = some F64_NEG_SNAN ∧
        sOrig.trace = sOpt.trace
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.LoopF64MemLicmSound
