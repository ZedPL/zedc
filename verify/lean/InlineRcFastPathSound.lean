/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Inline x64 Perceus Reference-Count Fast Paths (`s1_rc_dup` / `s1_rc_drop`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/InlineRcFastPathSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) proving exact operational bisimulation
  between the inline x64 fast paths emitted by `zed/backend/x64_full/x64_cold_stubs.zed`
  (`fast_emit_rc_dup_inline`, `fast_emit_rc_drop_inline`, `lower_call_fast`) and the
  full C runtime Perceus reference-counting operations in
  `zed/selfhost/stage1_driver/rt_shim.c` (`s1_rc_dup`, `s1_rc_drop`):

    Part 1 — 64-Bit Machine Words (`BitVec 64`), Perceus Header Constants & x64 RFLAGS
      - `RC_IMMORTAL` (`UINT64_MAX = 0xFFFFFFFFFFFFFFFF = -1`), `RC_UNIQUE`, `RC_STEP`,
        `RC_HDR_DISP` (`-16 = -sizeof(S1RcHdr)`), `RC_HALF` (`2^63`)
      - Exact x64 flag semantics (`Flags`, `flagsTest`, `flagsAdd1`, `flagsCmp1`) and
        condition codes (`ccE`, `ccBE`, `ccB`, `ccL`, `ccLE`)
      - `flagsTest_ccE_iff`: `test rp, rp; je done` iff `rp = 0`
      - `flagsAdd1_ccE_iff`: `add r10, 1; je done` iff `r10 = RC_IMMORTAL` (1-op immortal check)
      - `flagsCmp1_ccBE_iff`: `cmp r10, 1; jbe cold` iff `r10 = 0 ∨ r10 = 1` (unsigned `≤ 1`)
      - `flagsCmp1_ccL_iff`: `cmp r10, 1; jl done` iff `r10.toInt < 1` (exact signed `< 1`,
        including `r10 = I64_MIN = 2^63` where `SF = false, OF = true`)
      - `flagsCmp1_partition`: Complete 3-way partition of `BitVec 64` under
        `cmp r10, 1; jbe cold; jl done`

    Part 2 — Perceus Heap Model, Valid-RC Invariants & Full Runtime Semantics (`rt_shim.c`)
      - `HeapObj` (`rc`, `hdrMeta`, `children`), `RtState` (`heap`, `strictMode`, `bigintActive`,
        `auditCount`, `slowDropCount`, `freedAddrs`, `faulted`)
      - `ValidRc` (`rc.toNat < 2^63 ∨ rc = RC_IMMORTAL`), `NoDupOverflow`, `HeapValidRc`
      - Full runtime `rtRcDup` and `rtRcDrop` parameterized by an arbitrary zero-drop
        deallocator `DropZeroFn`, plus a concrete recursive Perceus child-dropper `perceusDropZero`
      - Runtime structural lemmas (null skip, immortal immutability, `HeapValidRc` preservation)

    Part 3 — x64 Machine State, Register File, Lowering Gates & Inline Fast-Path Semantics
      - 16-register x64 GPR file (`X64Reg`), callee-saved & scratch classification (`r10`, `r11`)
      - Header-offset memory access (`readRcHdr`, `writeRcHdr` at `[rp + hdrDisp]`)
      - Exact instruction-level `execInlineRcDup` (`test; je; load; add 1; je; store`)
      - Exact instruction-level `execInlineRcDrop` (`test; je; load; cmp 1; jbe cold; jl done; sub 1; store`)
        with out-of-line `ColdStub` slow-path handoff to `rtRcDrop`
      - `LowerGateCfg`, `inlDupOk`, `voidInlDropOk` modeling `lower_call_fast`

    Part 4 — Single-Step Exact Bisimulation & Register/Heap Frame Preservation
      - `inline_rc_dup_null_bisim`, `inline_rc_dup_immortal_bisim`, `inline_rc_dup_mortal_bisim`
      - `inline_rc_dup_full_bisim` (universal single-step bisimulation for all `p : BitVec 64`)
      - `inline_rc_drop_null_bisim`, `inline_rc_drop_immortal_bisim`, `inline_rc_drop_shared_bisim`,
        `inline_rc_drop_unique_cold_bisim`, `inline_rc_drop_zero_cold_bisim`
      - `inline_rc_drop_full_bisim` (universal single-step bisimulation under `HeapValidRc`)
      - `inline_rc_drop_fast_path_no_cold_call` (zero cold calls on null, immortal, and `rc ≥ 2`)
      - `inline_rc_dup_preserves_non_scratch`, `inline_rc_drop_preserves_callee_saved`,
        `inline_rc_dup_frame_other_addr`, `inline_rc_drop_shared_frame_other_addr`

    Part 5 — Multi-Step Program Trace Bisimulation, Perceus Cancellation & Gate Soundness
      - Straight-line RC trace language `RcOp` (`dup`, `drop`, `loadConst`)
      - `evalInlineProg` vs `evalRtProg` with step-by-step invariant preservation
      - `inline_rc_prog_bisim` (strong multi-step bisimulation over arbitrary `List RcOp`)
      - Perceus algebraic cancellation: `inline_rc_dup_drop_cancel_mortal`,
        `inline_rc_dup_drop_cancel_immortal`, `inline_rc_dup_drop_cancel_null`
      - `lower_call_fast_dup_sound`, `lower_call_fast_drop_sound` (unconditional gate soundness)

    Part 6 — Concrete Executable / Decidable Negative-Control Counterexamples (`¬ ...`)
      - 10 kernel-checked negative-control theorems proving that dropping ANY key precondition
        or altering ANY critical x64 branch/displacement breaks soundness:
        1. `neg_ctrl_dup_missing_null_skip` (null dereference fault on `p = 0`)
        2. `neg_ctrl_drop_missing_null_skip` (null dereference fault on `p = 0`)
        3. `neg_ctrl_dup_missing_immortal_je` (`RC_IMMORTAL + 1` wraps to `0`)
        4. `neg_ctrl_drop_missing_immortal_jl` (`RC_IMMORTAL - 1` corrupts immortal to `2^64 - 2`)
        5. `neg_ctrl_drop_jb_instead_of_jbe` (`rc = 1` falls through to `0`, leaks without cold free)
        6. `neg_ctrl_drop_jle_instead_of_jbe` (`RC_IMMORTAL` wrongly branches to cold path)
        7. `neg_ctrl_drop_missing_valid_rc_bound` (`rc = 2^63` falsely skipped by `jl done`)
        8. `neg_ctrl_strict_mode_breaks_bisim` (`g_s1_rt_strict ≠ 0` misses `s1_strict_audit_ptr`)
        9. `neg_ctrl_wrong_hdr_disp_breaks_bisim` (`hdrDisp = 0` corrupts `hdrMeta` instead of `rc`)
       10. `neg_ctrl_dup_overflow_breaks_valid_rc` (`rc = 2^63 - 1` dup overflows into `2^63`)

    Part 7 — Executable Kernel-Checked Boundary Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/InlineRcFastPathSound.lean
-/

namespace ZedVerify.InlineRcFastPathSound

/-! ============================================================================
    Part 1: 64-Bit Machine Words (`BitVec 64`), Perceus Constants & x64 RFLAGS
    ============================================================================ -/

/-- Perceus immortal reference-count sentinel (`S1_RC_IMMORTAL = UINT64_MAX = -1`). -/
def RC_IMMORTAL : BitVec 64 := BitVec.ofInt 64 (-1)

/-- Perceus unique ownership reference count (`FAST_K[#rc_unique] = 1`). -/
def RC_UNIQUE : BitVec 64 := BitVec.ofNat 64 1

/-- Perceus unit reference-count increment/decrement step (`FAST_K[#rc_step] = 1`). -/
def RC_STEP : BitVec 64 := BitVec.ofNat 64 1

/-- Byte displacement from payload pointer `p` to `S1RcHdr.rc` (`FAST_K[#rc_hdr_disp] = -16`). -/
def RC_HDR_DISP : Int := -16

/-- Signed 64-bit sign-bit threshold `2^63` (`0x8000000000000000`). -/
def RC_HALF : Nat := 2 ^ 63

/-- Modulus `2^64` of 64-bit unsigned machine words. -/
def WORD64_MOD : Nat := 2 ^ 64

/-- `RC_IMMORTAL` has unsigned value `2^64 - 1`. -/
theorem rc_immortal_toNat : RC_IMMORTAL.toNat = 2 ^ 64 - 1 := by decide

/-- `RC_IMMORTAL` has signed value `-1`. -/
theorem rc_immortal_toInt : RC_IMMORTAL.toInt = -1 := by decide

/-- `RC_UNIQUE` has unsigned value `1`. -/
theorem rc_unique_toNat : RC_UNIQUE.toNat = 1 := by decide

/-- `RC_STEP` has unsigned value `1`. -/
theorem rc_step_toNat : RC_STEP.toNat = 1 := by decide

/-- `RC_IMMORTAL + 1 = 0` in 64-bit two's-complement wrap-around arithmetic. -/
theorem rc_immortal_add_one : RC_IMMORTAL + RC_STEP = 0 := by decide

/-- `RC_IMMORTAL` is distinct from `0` and `1`. -/
theorem rc_immortal_ne_zero_one : RC_IMMORTAL ≠ 0 ∧ RC_IMMORTAL ≠ 1 := by decide

/-- Exact characterization of `x = 0` via `toNat`. -/
theorem bv64_eq_zero_iff (x : BitVec 64) : x = 0 ↔ x.toNat = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact BitVec.eq_of_toNat_eq h

/-- Exact characterization of `x = 1` via `toNat`. -/
theorem bv64_eq_one_iff (x : BitVec 64) : x = 1 ↔ x.toNat = 1 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact BitVec.eq_of_toNat_eq h

/-- Exact characterization of `x = RC_IMMORTAL` via `toNat`. -/
theorem bv64_eq_immortal_iff (x : BitVec 64) : x = RC_IMMORTAL ↔ x.toNat = 2 ^ 64 - 1 := by
  constructor
  · intro h; subst h; exact rc_immortal_toNat
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, rc_immortal_toNat]

/-- Exact characterization of `x.msb = true` via `2^63 ≤ x.toNat`. -/
theorem bv64_msb_true_iff (x : BitVec 64) : x.msb = true ↔ 2 ^ 63 ≤ x.toNat := by
  rw [BitVec.msb_eq_decide]; simp

/-- Exact characterization of `x.msb = false` via `x.toNat < 2^63`. -/
theorem bv64_msb_false_iff (x : BitVec 64) : x.msb = false ↔ x.toNat < 2 ^ 63 := by
  rw [BitVec.msb_eq_decide]; simp

/-- Exact signed interpretation of `BitVec 64` in terms of `toNat`. -/
theorem bv64_toInt_eq (x : BitVec 64) :
    x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rename_i h; have hlt : x.toNat < 2 ^ 63 := by omega
    simp [hlt]
  · rename_i h; have hge : ¬ (x.toNat < 2 ^ 63) := by omega
    simp [hge]

/-- `x.toInt < 1` iff `x.toNat = 0 ∨ 2^63 ≤ x.toNat`. -/
theorem bv64_toInt_lt_one_iff (x : BitVec 64) :
    x.toInt < 1 ↔ x.toNat = 0 ∨ 2 ^ 63 ≤ x.toNat := by
  rw [bv64_toInt_eq]
  have hlt := x.isLt
  split <;> omega

/-- Adding `1` to `x : BitVec 64` produces `0` iff `x = RC_IMMORTAL`. -/
theorem bv64_add_one_eq_zero_iff (x : BitVec 64) :
    x + 1 = 0 ↔ x = RC_IMMORTAL := by
  rw [bv64_eq_zero_iff, bv64_eq_immortal_iff, BitVec.toNat_add]
  have h1 : (1 : BitVec 64).toNat = 1 := by decide
  rw [h1]
  have hlt := x.isLt
  omega

/-- Subtracting `1` from `x : BitVec 64` with `x.toNat ≥ 1` gives `x.toNat - 1`. -/
theorem bv64_sub_one_toNat (x : BitVec 64) (hge : 1 ≤ x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub]
  have h1 : (1 : BitVec 64).toNat = 1 := by decide
  rw [h1]
  have hlt := x.isLt
  omega

/-- Subtracting `1` from `0 : BitVec 64` wraps to `RC_IMMORTAL` (`2^64 - 1`). -/
theorem bv64_zero_sub_one : (0 : BitVec 64) - 1 = RC_IMMORTAL := by decide

/-- Subtracting `1` from `x : BitVec 64` yields `0` iff `x = 1`. -/
theorem bv64_sub_one_eq_zero_iff (x : BitVec 64) :
    x - 1 = 0 ↔ x = 1 := by
  rw [bv64_eq_zero_iff, bv64_eq_one_iff, BitVec.toNat_sub]
  have h1 : (1 : BitVec 64).toNat = 1 := by decide
  rw [h1]
  have hlt := x.isLt
  omega

/-- Adding `1` to `x : BitVec 64` with `x.toNat + 1 < 2^64` does not wrap. -/
theorem bv64_add_one_toNat (x : BitVec 64) (hlt : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  have h1 : (1 : BitVec 64).toNat = 1 := by decide
  rw [h1]
  omega

/-- x64 architectural status flags (`RFLAGS`) updated by `test`, `add`, and `cmp`. -/
structure Flags where
  zf : Bool
  cf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Default cleared flags. -/
def Flags.empty : Flags := { zf := false, cf := false, sf := false, of := false }

/-- Exact x64 `test r, r` flag update (`r & r`): clears `CF` and `OF`, sets `ZF`/`SF`. -/
def flagsTest (x : BitVec 64) : Flags :=
  { zf := x == 0
    cf := false
    sf := x.msb
    of := false }

/-- Exact x64 `add r, 1` flag update on 64-bit `x`. -/
def flagsAdd1 (x : BitVec 64) : Flags :=
  let res := x + 1
  { zf := res == 0
    cf := decide (2 ^ 64 ≤ x.toNat + 1)
    sf := res.msb
    of := (!x.msb) && res.msb }

/-- Exact x64 `cmp r, 1` flag update (computes `x - 1`).
    - `ZF`: `x - 1 == 0`
    - `CF`: unsigned borrow (`x.toNat < 1`)
    - `SF`: sign bit of `x - 1`
    - `OF`: signed overflow when subtracting positive `1` from negative `x` (`x.msb && !(x - 1).msb`),
            which occurs precisely at `x = I64_MIN = 2^63`. -/
def flagsCmp1 (x : BitVec 64) : Flags :=
  let res := x - 1
  { zf := res == 0
    cf := decide (x.toNat < 1)
    sf := res.msb
    of := x.msb && (!res.msb) }

/-- x64 `je` / `jz` (`CC[#e]`): jump if `ZF = 1`. -/
def ccE (f : Flags) : Bool := f.zf

/-- x64 `jbe` / `jna` (`CC[#be]`): unsigned `≤` (`CF = 1 ∨ ZF = 1`). -/
def ccBE (f : Flags) : Bool := f.cf || f.zf

/-- x64 `jb` / `jc` (`CC[#b]`): unsigned `<` (`CF = 1`). -/
def ccB (f : Flags) : Bool := f.cf

/-- x64 `jl` / `jnge` (`CC[#l]`): signed `<` (`SF ≠ OF`). -/
def ccL (f : Flags) : Bool := f.sf != f.of

/-- x64 `jle` / `jng` (`CC[#le]`): signed `≤` (`ZF = 1 ∨ SF ≠ OF`). -/
def ccLE (f : Flags) : Bool := f.zf || (f.sf != f.of)

/-- Theorem 1.1: `test rp, rp; je done` is taken iff `rp = 0`. -/
theorem flagsTest_ccE_iff (x : BitVec 64) :
    ccE (flagsTest x) = true ↔ x = 0 := by
  unfold ccE flagsTest
  simp

/-- Theorem 1.2: `add r10, 1; je done` is taken iff `r10 = RC_IMMORTAL` (`0xFFFFFFFFFFFFFFFF`).
    This certifies the 1-instruction immortal check in `fast_emit_rc_dup_inline`. -/
theorem flagsAdd1_ccE_iff (x : BitVec 64) :
    ccE (flagsAdd1 x) = true ↔ x = RC_IMMORTAL := by
  unfold ccE flagsAdd1
  dsimp only
  simp only [beq_iff_eq]
  exact bv64_add_one_eq_zero_iff x

/-- Theorem 1.3: `cmp r10, 1; jbe cold` is taken iff `r10 = 0 ∨ r10 = 1` (unsigned `≤ 1`). -/
theorem flagsCmp1_ccBE_iff (x : BitVec 64) :
    ccBE (flagsCmp1 x) = true ↔ x = 0 ∨ x = 1 := by
  unfold ccBE flagsCmp1
  dsimp only
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [bv64_sub_one_eq_zero_iff, bv64_eq_zero_iff, bv64_eq_one_iff]
  omega

/-- Theorem 1.4: `cmp r10, 1; jb cold` is taken iff `r10 = 0` (unsigned `< 1`, misses `r10 = 1`). -/
theorem flagsCmp1_ccB_iff (x : BitVec 64) :
    ccB (flagsCmp1 x) = true ↔ x = 0 := by
  unfold ccB flagsCmp1
  dsimp only
  simp only [decide_eq_true_eq]
  rw [bv64_eq_zero_iff]
  omega

/-- Theorem 1.5: `cmp r10, 1; jl done` is taken iff `r10.toInt < 1` (exact signed `< 1`),
    including the signed-overflow corner case `r10 = 2^63` (`I64_MIN`) where
    `(2^63 - 1).msb = false` and `OF = true`, so `SF ≠ OF = true`. -/
theorem flagsCmp1_ccL_iff (x : BitVec 64) :
    ccL (flagsCmp1 x) = true ↔ x.toInt < 1 := by
  unfold ccL flagsCmp1
  dsimp only
  rw [bv64_toInt_lt_one_iff]
  have hlt := x.isLt
  by_cases h0 : x.toNat = 0
  · have hx0 : x = 0 := (bv64_eq_zero_iff x).mpr h0
    subst hx0
    decide
  · have hge1 : 1 ≤ x.toNat := by omega
    have hsub : (x - 1).toNat = x.toNat - 1 := bv64_sub_one_toNat x hge1
    have hmsb_x : x.msb = decide (2 ^ 63 ≤ x.toNat) := BitVec.msb_eq_decide x
    have hmsb_s : (x - 1).msb = decide (2 ^ 63 ≤ x.toNat - 1) := by
      rw [BitVec.msb_eq_decide, hsub]
    rw [hmsb_x, hmsb_s]
    by_cases hmid : x.toNat < 2 ^ 63
    · have h1 : ¬ (2 ^ 63 ≤ x.toNat) := by omega
      have h2 : ¬ (2 ^ 63 ≤ x.toNat - 1) := by omega
      simp [h1, h2, h0]
    · by_cases heq : x.toNat = 2 ^ 63
      · have h1 : 2 ^ 63 ≤ x.toNat := by omega
        have h2 : ¬ (2 ^ 63 ≤ x.toNat - 1) := by omega
        simp [h1, h2]
      · have h1 : 2 ^ 63 ≤ x.toNat := by omega
        have h2 : 2 ^ 63 ≤ x.toNat - 1 := by omega
        simp [h1, h2]

/-- Theorem 1.6: When `cmp r10, 1; jbe cold` is NOT taken (`x ≠ 0 ∧ x ≠ 1`),
    `jl done` is taken iff `2^63 ≤ x.toNat` (i.e. signed negative `x.toInt < 0`). -/
theorem flagsCmp1_ccL_of_not_ccBE (x : BitVec 64) (hnbe : ccBE (flagsCmp1 x) = false) :
    ccL (flagsCmp1 x) = true ↔ 2 ^ 63 ≤ x.toNat := by
  have hne : x ≠ 0 ∧ x ≠ 1 := by
    constructor
    · intro h0; have hbe := (flagsCmp1_ccBE_iff x).mpr (Or.inl h0); rw [hnbe] at hbe; cases hbe
    · intro h1; have hbe := (flagsCmp1_ccBE_iff x).mpr (Or.inr h1); rw [hnbe] at hbe; cases hbe
  have hne0 : x.toNat ≠ 0 := fun h => hne.1 ((bv64_eq_zero_iff x).mpr h)
  rw [flagsCmp1_ccL_iff, bv64_toInt_lt_one_iff]
  omega

/-- Theorem 1.7: Complete 3-way branch partition of `BitVec 64` under `cmp r10, 1; jbe cold; jl done`:
    1. `x = 0 ∨ x = 1` → `jbe` taken (`cold` slow path)
    2. `2^63 ≤ x.toNat` (includes `RC_IMMORTAL`) → `jbe` not taken, `jl` taken (`done` skip)
    3. `2 ≤ x.toNat ∧ x.toNat < 2^63` → neither taken (inline `sub r10, 1; store`). -/
theorem flagsCmp1_partition (x : BitVec 64) :
    (ccBE (flagsCmp1 x) = true ∧ (x = 0 ∨ x = 1)) ∨
    (ccBE (flagsCmp1 x) = false ∧ ccL (flagsCmp1 x) = true ∧ 2 ^ 63 ≤ x.toNat) ∨
    (ccBE (flagsCmp1 x) = false ∧ ccL (flagsCmp1 x) = false ∧ 2 ≤ x.toNat ∧ x.toNat < 2 ^ 63) := by
  cases hbe : ccBE (flagsCmp1 x)
  · cases hl : ccL (flagsCmp1 x)
    · right; right
      have hne01 : ¬ (x = 0 ∨ x = 1) := by
        intro h; have ht := (flagsCmp1_ccBE_iff x).mpr h; rw [hbe] at ht; cases ht
      have hlt_half : ¬ (2 ^ 63 ≤ x.toNat) := by
        intro hge; have ht := (flagsCmp1_ccL_of_not_ccBE x hbe).mpr hge; rw [hl] at ht; cases ht
      have hx0 : x.toNat ≠ 0 := fun h => hne01 (Or.inl ((bv64_eq_zero_iff x).mpr h))
      have hx1 : x.toNat ≠ 1 := fun h => hne01 (Or.inr ((bv64_eq_one_iff x).mpr h))
      exact ⟨rfl, rfl, by omega, by omega⟩
    · right; left
      exact ⟨rfl, rfl, (flagsCmp1_ccL_of_not_ccBE x hbe).mp hl⟩
  · left
    exact ⟨rfl, (flagsCmp1_ccBE_iff x).mp hbe⟩

/-- Corollary 1.8: For `RC_IMMORTAL`, `jbe` is NOT taken and `jl` IS taken. -/
theorem flagsCmp1_immortal :
    ccBE (flagsCmp1 RC_IMMORTAL) = false ∧ ccL (flagsCmp1 RC_IMMORTAL) = true := by decide

/-- Corollary 1.9: For `RC_UNIQUE = 1`, `jbe` IS taken (routes to cold slow path). -/
theorem flagsCmp1_unique : ccBE (flagsCmp1 RC_UNIQUE) = true := by decide

/-- Corollary 1.10: For `0`, `jbe` IS taken (routes to cold slow path). -/
theorem flagsCmp1_zero : ccBE (flagsCmp1 0) = true := by decide

/-- Corollary 1.11: For `jle` (signed `≤ 1`), `RC_IMMORTAL` WOULD wrongly be taken. -/
theorem flagsCmp1_jle_immortal_taken : ccLE (flagsCmp1 RC_IMMORTAL) = true := by decide

/-! ============================================================================
    Part 2: Perceus Heap Model, Valid-RC Invariants & Full Runtime (`rt_shim.c`)
    ============================================================================ -/

/-- A Perceus heap or `.rodata` object with its 16-byte `S1RcHdr` (`rc`, `hdrMeta`)
    and optional child references traversed on zero-drop deallocation. -/
structure HeapObj where
  rc : BitVec 64
  hdrMeta : BitVec 64
  children : List (BitVec 64)
  deriving DecidableEq, Repr

/-- Perceus valid-RC invariant: every allocated object has either a non-negative signed
    64-bit reference count `rc < 2^63` or the immortal sentinel `RC_IMMORTAL` (`2^64 - 1`).
    This invariant excludes the unreachable negative non-immortal range `[2^63, 2^64 - 2]`. -/
def ValidRc (rc : BitVec 64) : Prop :=
  rc.toNat < RC_HALF ∨ rc = RC_IMMORTAL

/-- Stronger dup-safe RC invariant: incrementing a mortal count stays strictly below `2^63`. -/
def NoDupOverflow (rc : BitVec 64) : Prop :=
  rc.toNat + 1 < RC_HALF ∨ rc = RC_IMMORTAL

/-- Every `NoDupOverflow` count is a `ValidRc` count. -/
theorem validRc_of_noDupOverflow {rc : BitVec 64} (h : NoDupOverflow rc) : ValidRc rc := by
  rcases h with hlt | himm
  · left; unfold RC_HALF at *; omega
  · right; exact himm

theorem validRc_immortal : ValidRc RC_IMMORTAL := Or.inr rfl
theorem noDupOverflow_immortal : NoDupOverflow RC_IMMORTAL := Or.inr rfl
theorem validRc_unique : ValidRc RC_UNIQUE := by left; unfold RC_HALF; decide
theorem noDupOverflow_unique : NoDupOverflow RC_UNIQUE := by left; unfold RC_HALF; decide

/-- Key structural bridge: under `ValidRc rc`, `2^63 ≤ rc.toNat` iff `rc = RC_IMMORTAL`.
    This is the exact arithmetic reason `jl done` after `cmp r10, 1; jbe cold`
    matches `h->rc == S1_RC_IMMORTAL` in `rt_shim.c`. -/
theorem validRc_ge_half_iff_immortal {rc : BitVec 64} (hv : ValidRc rc) :
    2 ^ 63 ≤ rc.toNat ↔ rc = RC_IMMORTAL := by
  constructor
  · intro hge
    rcases hv with hlt | himm
    · unfold RC_HALF at hlt; omega
    · exact himm
  · intro himm; subst himm; rw [rc_immortal_toNat]; omega

/-- Under `ValidRc rc`, `2 ≤ rc.toNat ∧ rc.toNat < 2^63` implies `rc ≠ RC_IMMORTAL`,
    `rc - 1 ≠ 0`, `ValidRc (rc - 1)`, and `1 ≤ (rc - 1).toNat`. -/
theorem validRc_shared_dec_props {rc : BitVec 64} (hge2 : 2 ≤ rc.toNat) (hlt : rc.toNat < 2 ^ 63) :
    rc ≠ RC_IMMORTAL ∧ rc - 1 ≠ 0 ∧ ValidRc (rc - 1) ∧ 1 ≤ (rc - 1).toNat := by
  have hsub : (rc - 1).toNat = rc.toNat - 1 := bv64_sub_one_toNat rc (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro himm; rw [himm, rc_immortal_toNat] at hlt; omega
  · intro h0; rw [bv64_eq_zero_iff, hsub] at h0; omega
  · left; unfold RC_HALF; omega
  · omega

/-- Under `NoDupOverflow rc` and `rc ≠ RC_IMMORTAL`, `rc + 1` preserves `ValidRc`. -/
theorem noDupOverflow_inc_validRc {rc : BitVec 64}
    (hnd : NoDupOverflow rc) (hne : rc ≠ RC_IMMORTAL) :
    ValidRc (rc + 1) := by
  rcases hnd with hlt | himm
  · left; unfold RC_HALF at *
    have hadd : (rc + 1).toNat = rc.toNat + 1 := bv64_add_one_toNat rc (by omega)
    omega
  · exact absurd himm hne

/-- Runtime Perceus state modeling `rt_shim.c` globals and heap. -/
structure RtState where
  heap : BitVec 64 → Option HeapObj
  strictMode : Bool
  bigintActive : Bool
  auditCount : Nat
  slowDropCount : Nat
  freedAddrs : List (BitVec 64)
  faulted : Bool

/-- Pointwise heap update at address `p`. -/
def heapSet (h : BitVec 64 → Option HeapObj) (p : BitVec 64) (v : Option HeapObj) :
    BitVec 64 → Option HeapObj :=
  fun q => if q == p then v else h q

theorem heapSet_self (h : BitVec 64 → Option HeapObj) (p : BitVec 64) (v : Option HeapObj) :
    heapSet h p v p = v := by
  unfold heapSet; simp

theorem heapSet_other (h : BitVec 64 → Option HeapObj) (p q : BitVec 64)
    (v : Option HeapObj) (hne : q ≠ p) :
    heapSet h p v q = h q := by
  unfold heapSet
  have hbeq : (q == p) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Heap-wide `ValidRc` invariant: every live heap object satisfies `ValidRc`. -/
def HeapValidRc (h : BitVec 64 → Option HeapObj) : Prop :=
  ∀ p obj, h p = some obj → ValidRc obj.rc

/-- Heap-wide `NoDupOverflow` invariant: every live heap object satisfies `NoDupOverflow`. -/
def HeapNoDupOverflow (h : BitVec 64 → Option HeapObj) : Prop :=
  ∀ p obj, h p = some obj → NoDupOverflow obj.rc

theorem heapValidRc_set_rc {h : BitVec 64 → Option HeapObj} (hv : HeapValidRc h)
    (p : BitVec 64) (obj : HeapObj) (rc' : BitVec 64) (hrc' : ValidRc rc') :
    HeapValidRc (heapSet h p (some { obj with rc := rc' })) := by
  intro q o hq
  by_cases hqp : q = p
  · subst hqp; rw [heapSet_self] at hq; cases hq; exact hrc'
  · rw [heapSet_other h p q _ hqp] at hq; exact hv q o hq

theorem heapValidRc_remove {h : BitVec 64 → Option HeapObj} (hv : HeapValidRc h) (p : BitVec 64) :
    HeapValidRc (heapSet h p none) := by
  intro q o hq
  by_cases hqp : q = p
  · subst hqp; rw [heapSet_self] at hq; cases hq
  · rw [heapSet_other h p q none hqp] at hq; exact hv q o hq

/-- Abstract zero-drop deallocator handler (`s1_rc_drop_zero_fast` / `s1_rc_drop_iter`).
    Takes `(useIter : Bool) (p : BitVec 64) (st : RtState)` and returns the post-free state. -/
abbrev DropZeroFn := Bool → BitVec 64 → RtState → RtState

/-- Concrete fuel-bounded recursive Perceus zero-drop handler modeling `s1_rc_drop_zero_fast`
    and `s1_rc_drop_iter`: removes `p` from the heap, prepends `p` to `freedAddrs`, increments
    `slowDropCount`, and decrements each non-null, non-immortal child (recursively freeing
    children whose count reaches `0`). -/
def perceusDropList (fuel : Nat) (addrs : List (BitVec 64)) (st : RtState) : RtState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    match addrs with
    | [] => st
    | p :: rest =>
      if p == 0 then
        perceusDropList fuel' rest st
      else
        match st.heap p with
        | none => perceusDropList fuel' rest { st with faulted := true }
        | some obj =>
          if obj.rc == RC_IMMORTAL then
            perceusDropList fuel' rest st
          else
            let rc' := obj.rc - 1
            if rc' == 0 then
              let st1 := { st with
                heap := heapSet st.heap p none
                slowDropCount := st.slowDropCount + 1
                freedAddrs := p :: st.freedAddrs }
              perceusDropList fuel' (obj.children ++ rest) st1
            else
              let st1 := { st with heap := heapSet st.heap p (some { obj with rc := rc' }) }
              perceusDropList fuel' rest st1

/-- Concrete Perceus zero-drop handler at `rc == 0`: frees root `p` and recursively drops
    its children up to `fuel` steps. -/
def perceusDropZero (fuel : Nat) : DropZeroFn :=
  fun _useIter p st =>
    match st.heap p with
    | none => { st with faulted := true }
    | some obj =>
      let st1 := { st with
        heap := heapSet st.heap p none
        slowDropCount := st.slowDropCount + 1
        freedAddrs := p :: st.freedAddrs }
      perceusDropList fuel obj.children st1

/-- Full runtime `s1_rc_dup(p)` matching `zed/selfhost/stage1_driver/rt_shim.c:831-836`. -/
def rtRcDup (st : RtState) (p : BitVec 64) : RtState :=
  if p == 0 then
    st
  else
    let stAud := if st.strictMode then { st with auditCount := st.auditCount + 1 } else st
    match stAud.heap p with
    | none => { stAud with faulted := true }
    | some obj =>
      if obj.rc == RC_IMMORTAL then
        stAud
      else
        { stAud with heap := heapSet stAud.heap p (some { obj with rc := obj.rc + 1 }) }

/-- Full runtime `s1_rc_drop(p)` matching `zed/selfhost/stage1_driver/rt_shim.c:1334-1344`. -/
def rtRcDrop (dropZero : DropZeroFn) (st : RtState) (p : BitVec 64) : RtState :=
  if p == 0 then
    st
  else
    let stAud := if st.strictMode then { st with auditCount := st.auditCount + 1 } else st
    match stAud.heap p with
    | none => { stAud with faulted := true }
    | some obj =>
      if obj.rc == RC_IMMORTAL then
        stAud
      else
        let rc' := obj.rc - 1
        let stDec := { stAud with heap := heapSet stAud.heap p (some { obj with rc := rc' }) }
        if rc' == 0 then
          dropZero (stAud.strictMode || stAud.bigintActive) p stDec
        else
          stDec

theorem rtRcDup_null (st : RtState) : rtRcDup st 0 = st := by
  unfold rtRcDup; simp

theorem rtRcDrop_null (dropZero : DropZeroFn) (st : RtState) :
    rtRcDrop dropZero st 0 = st := by
  unfold rtRcDrop; simp

theorem rtRcDup_immortal (st : RtState) (p : BitVec 64) (obj : HeapObj)
    (hns : st.strictMode = false) (hp : st.heap p = some obj) (himm : obj.rc = RC_IMMORTAL) :
    rtRcDup st p = st := by
  unfold rtRcDup
  by_cases h0 : p = 0
  · subst h0; simp
  · simp [hns, hp, himm]

theorem rtRcDrop_immortal (dropZero : DropZeroFn) (st : RtState) (p : BitVec 64) (obj : HeapObj)
    (hns : st.strictMode = false) (hp : st.heap p = some obj) (himm : obj.rc = RC_IMMORTAL) :
    rtRcDrop dropZero st p = st := by
  unfold rtRcDrop
  by_cases h0 : p = 0
  · subst h0; simp
  · simp [hns, hp, himm]

/-- Concrete `perceusDropList` preserves `HeapValidRc` on all remaining live objects. -/
theorem perceusDropList_preserves_validRc :
    ∀ (fuel : Nat) (addrs : List (BitVec 64)) (st : RtState),
      HeapValidRc st.heap → HeapValidRc (perceusDropList fuel addrs st).heap
  | 0, _, _, hv => hv
  | _ + 1, [], _, hv => hv
  | fuel' + 1, p :: rest, st, hv => by
    simp only [perceusDropList]
    by_cases hp0 : p = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte]
      exact perceusDropList_preserves_validRc fuel' rest st hv
    · have hbeq0 : (p == 0) = false := beq_false_of_ne hp0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      cases hp : st.heap p with
      | none =>
        exact perceusDropList_preserves_validRc fuel' rest { st with faulted := true } hv
      | some obj =>
        by_cases himm : obj.rc = RC_IMMORTAL
        · simp only [himm, beq_self_eq_true, ↓reduceIte]
          exact perceusDropList_preserves_validRc fuel' rest st hv
        · have hne : (obj.rc == RC_IMMORTAL) = false := beq_false_of_ne himm
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases hzero : obj.rc - 1 = 0
          · simp only [hzero, beq_self_eq_true, ↓reduceIte]
            exact perceusDropList_preserves_validRc fuel' (obj.children ++ rest) _
              (heapValidRc_remove hv p)
          · have hnz : (obj.rc - 1 == 0) = false := beq_false_of_ne hzero
            simp only [hnz, Bool.false_eq_true, ↓reduceIte]
            apply perceusDropList_preserves_validRc fuel' rest
            have hobjv : ValidRc obj.rc := hv p obj hp
            rcases hobjv with hlt | hcontra
            · have hrc' : ValidRc (obj.rc - 1) := by
                by_cases h0 : obj.rc.toNat = 0
                · have hze : obj.rc = 0 := (bv64_eq_zero_iff obj.rc).mpr h0
                  rw [hze, bv64_zero_sub_one]; exact validRc_immortal
                · left; unfold RC_HALF at *
                  have hsub := bv64_sub_one_toNat obj.rc (by omega)
                  omega
              exact heapValidRc_set_rc hv p obj (obj.rc - 1) hrc'
            · exact absurd hcontra himm

/-- Concrete `perceusDropZero` preserves `HeapValidRc` for any fuel bound. -/
theorem perceusDropZero_preserves_validRc (fuel : Nat) (useIter : Bool)
    (p : BitVec 64) (st : RtState) (hv : HeapValidRc st.heap) :
    HeapValidRc (perceusDropZero fuel useIter p st).heap := by
  unfold perceusDropZero
  cases hp : st.heap p with
  | none => exact hv
  | some obj =>
    exact perceusDropList_preserves_validRc fuel obj.children _ (heapValidRc_remove hv p)

/-! ============================================================================
    Part 3: x64 Machine State, Register File, Lowering Gates & Inline Semantics
    ============================================================================ -/

/-- Architectural x64 general-purpose registers (System V AMD64 ABI). -/
inductive X64Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- System V AMD64 callee-saved registers (`rbx`, `rbp`, `r12`–`r15`, plus `rsp`). -/
def X64Reg.isCalleeSaved : X64Reg → Bool
  | .rbx | .rbp | .rsp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Inline RC fast-path scratch registers (`r10` holds loaded `rc`; `r11` holds reloaded `rp`). -/
def X64Reg.isInlineScratch : X64Reg → Bool
  | .r10 | .r11 => true
  | _ => false

/-- No callee-saved register is an inline RC scratch register. -/
theorem calleeSaved_disjoint_scratch (r : X64Reg) :
    r.isCalleeSaved = true → r.isInlineScratch = false := by
  cases r <;> decide

/-- Concrete x64 machine state for executing inline Perceus RC fast paths. -/
structure X64State where
  regs : X64Reg → BitVec 64
  flags : Flags
  rt : RtState
  hdrDisp : Int
  coldCallCount : Nat

/-- Pointwise register-file update. -/
def regSet (rf : X64Reg → BitVec 64) (r : X64Reg) (v : BitVec 64) : X64Reg → BitVec 64 :=
  fun q => if q == r then v else rf q

theorem regSet_self (rf : X64Reg → BitVec 64) (r : X64Reg) (v : BitVec 64) :
    regSet rf r v r = v := by
  unfold regSet; simp

theorem regSet_other (rf : X64Reg → BitVec 64) (r q : X64Reg) (v : BitVec 64) (hne : q ≠ r) :
    regSet rf r v q = rf q := by
  unfold regSet
  have hbeq : (q == r) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Header memory load `mov r10, [rp + disp]`:
    - `rp = 0` → `none` (memory fault).
    - `disp = RC_HDR_DISP` (`-16`) → loads `S1RcHdr.rc`.
    - `disp = 0` (wrong displacement) → reads `hdrMeta` instead of `rc`. -/
def readRcHdr (rt : RtState) (rp : BitVec 64) (disp : Int) : Option (BitVec 64) :=
  if rp == 0 then
    none
  else
    match rt.heap rp with
    | none => none
    | some obj =>
      if disp == RC_HDR_DISP then
        some obj.rc
      else if disp == 0 then
        some obj.hdrMeta
      else
        none

/-- Header memory store `mov [rp + disp], v`:
    - `rp = 0` → sets `faulted := true`.
    - `disp = RC_HDR_DISP` (`-16`) → writes `S1RcHdr.rc := v`.
    - `disp = 0` (wrong displacement) → corrupts `hdrMeta := v` instead of `rc`. -/
def writeRcHdr (rt : RtState) (rp : BitVec 64) (disp : Int) (v : BitVec 64) : RtState :=
  if rp == 0 then
    { rt with faulted := true }
  else
    match rt.heap rp with
    | none => { rt with faulted := true }
    | some obj =>
      if disp == RC_HDR_DISP then
        { rt with heap := heapSet rt.heap rp (some { obj with rc := v }) }
      else if disp == 0 then
        { rt with heap := heapSet rt.heap rp (some { obj with hdrMeta := v }) }
      else
        { rt with faulted := true }

/-- Exact instruction-by-instruction operational semantics of `fast_emit_rc_dup_inline`
    (`zed/backend/x64_full/x64_cold_stubs.zed:94-107`):
    `test rp, rp; je done; mov r10, [rp + hdrDisp]; add r10, 1; je done; mov [rp + hdrDisp], r10`. -/
def execInlineRcDup (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  let f1 := flagsTest p
  let st1 := { st with flags := f1 }
  if ccE f1 then
    st1
  else
    match readRcHdr st1.rt p st1.hdrDisp with
    | none => { st1 with rt := { st1.rt with faulted := true } }
    | some rc =>
      let rc' := rc + RC_STEP
      let f2 := flagsAdd1 rc
      let st2 := { st1 with regs := regSet st1.regs .r10 rc', flags := f2 }
      if ccE f2 then
        st2
      else
        { st2 with rt := writeRcHdr st2.rt p st2.hdrDisp rc' }

/-- Exact out-of-line `ColdStub` invocation for `s1_rc_drop(p)`. -/
def execColdDropStub (dropZero : DropZeroFn) (st : X64State) (p : BitVec 64) : X64State :=
  { st with
    rt := rtRcDrop dropZero st.rt p
    coldCallCount := st.coldCallCount + 1 }

/-- Exact instruction-by-instruction operational semantics of `fast_emit_rc_drop_inline`
    (`zed/backend/x64_full/x64_cold_stubs.zed:109-128`):
    `test rp, rp; je done; mov r10, [rp + hdrDisp]; cmp r10, 1; jbe cold; jl done; sub r10, 1; mov [rp + hdrDisp], r10`. -/
def execInlineRcDrop (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  let f1 := flagsTest p
  let st1 := { st with flags := f1 }
  if ccE f1 then
    st1
  else
    match readRcHdr st1.rt p st1.hdrDisp with
    | none => { st1 with rt := { st1.rt with faulted := true } }
    | some rc =>
      let f2 := flagsCmp1 rc
      let st2 := { st1 with regs := regSet st1.regs .r10 rc, flags := f2 }
      if ccBE f2 then
        execColdDropStub dropZero st2 p
      else if ccL f2 then
        st2
      else
        let rc' := rc - RC_STEP
        let st3 := { st2 with regs := regSet st2.regs .r10 rc' }
        { st3 with rt := writeRcHdr st3.rt p st3.hdrDisp rc' }

/-- IR call inline-lowering hint (`BI_RELOC[#ir_rc_dup_inline]` / `BI_RELOC[#ir_rc_drop_inline]`). -/
inductive RcInlineHint where
  | none
  | rcDupInline
  | rcDropInline
  deriving DecidableEq, Repr

/-- Lowering gate configuration matching `lower_call_fast` in `x64_cold_stubs.zed:170-185`. -/
structure LowerGateCfg where
  cryptosafe : Bool
  isCallOp : Bool
  arity : Nat
  enableOpt : Bool
  uses : Nat
  hint : RcInlineHint
  deriving DecidableEq, Repr

/-- `inl_dup_ok` predicate from `x64_cold_stubs.zed:170-173`. -/
def inlDupOk (cfg : LowerGateCfg) : Bool :=
  !cfg.cryptosafe && cfg.isCallOp && (cfg.arity == 1) && (!cfg.enableOpt || cfg.uses == 0)

/-- `void_inl` predicate for inline `s1_rc_drop` from `x64_cold_stubs.zed:174`. -/
def voidInlDropOk (cfg : LowerGateCfg) : Bool :=
  cfg.enableOpt && inlDupOk cfg

/-- Full `lower_call_fast` dispatch for `s1_rc_dup`: inline when gated on, else direct runtime call. -/
def execLoweredDup (cfg : LowerGateCfg) (st : X64State) (rp : X64Reg) : X64State :=
  if inlDupOk cfg && cfg.hint == .rcDupInline then
    execInlineRcDup st rp
  else
    { st with rt := rtRcDup st.rt (st.regs rp) }

/-- Full `lower_call_fast` dispatch for `s1_rc_drop`: inline+cold when gated on, else direct runtime call. -/
def execLoweredDrop (dropZero : DropZeroFn) (cfg : LowerGateCfg) (st : X64State) (rp : X64Reg) :
    X64State :=
  if voidInlDropOk cfg && cfg.hint == .rcDropInline then
    execInlineRcDrop dropZero st rp
  else
    { st with rt := rtRcDrop dropZero st.rt (st.regs rp), coldCallCount := st.coldCallCount + 1 }

/-! ============================================================================
    Part 4: Single-Step Exact Bisimulation & Register / Heap Frame Preservation
    ============================================================================ -/

/-- Bisimulation relation between x64 machine state and full runtime Perceus state. -/
def StateBisim (xst : X64State) (rst : RtState) : Prop :=
  xst.rt = rst

/-- Well-formed x64 inline lowering preconditions: non-strict runtime (`g_s1_rt_strict == 0`)
    and exact `S1RcHdr.rc` displacement (`RC_HDR_DISP = -16`). -/
def InlinePrecond (st : X64State) : Prop :=
  st.rt.strictMode = false ∧ st.hdrDisp = RC_HDR_DISP

/-! --- Part 4A: Inline `s1_rc_dup` Single-Step Bisimulation (All Cases) --- -/

/-- Case 1 (Null skip): `p = 0` skips memory access and matches `rtRcDup`. -/
theorem inline_rc_dup_null_bisim (st : X64State) (rp : X64Reg)
    (h0 : st.regs rp = 0) :
    (execInlineRcDup st rp).rt = rtRcDup st.rt (st.regs rp) := by
  unfold execInlineRcDup
  dsimp only
  rw [h0, rtRcDup_null]
  simp [ccE, flagsTest]

/-- Case 2 (Immortal skip): `p ≠ 0`, `h->rc = RC_IMMORTAL` triggers `add r10, 1; je done`
    and leaves memory untouched, matching `rtRcDup`. -/
theorem inline_rc_dup_immortal_bisim (st : X64State) (rp : X64Reg) (obj : HeapObj)
    (hpre : InlinePrecond st)
    (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (himm : obj.rc = RC_IMMORTAL) :
    (execInlineRcDup st rp).rt = rtRcDup st.rt (st.regs rp) := by
  rcases hpre with ⟨hns, hdisp⟩
  unfold execInlineRcDup readRcHdr
  dsimp only
  have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
    cases h : ccE (flagsTest (st.regs rp))
    · rfl
    · exact absurd ((flagsTest_ccE_iff _).mp h) hne0
  have hcc2 : ccE (flagsAdd1 RC_IMMORTAL) = true := (flagsAdd1_ccE_iff RC_IMMORTAL).mpr rfl
  simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne0, hp, hdisp,
    beq_self_eq_true, himm, hcc2]
  exact (rtRcDup_immortal st.rt (st.regs rp) obj hns hp himm).symm

/-- Case 3 (Mortal increment): `p ≠ 0`, `h->rc ≠ RC_IMMORTAL` increments inline and stores
    `h->rc + 1` at `[rp - 16]`, matching `rtRcDup`. -/
theorem inline_rc_dup_mortal_bisim (st : X64State) (rp : X64Reg) (obj : HeapObj)
    (hpre : InlinePrecond st)
    (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (hneImm : obj.rc ≠ RC_IMMORTAL) :
    (execInlineRcDup st rp).rt = rtRcDup st.rt (st.regs rp) := by
  rcases hpre with ⟨hns, hdisp⟩
  unfold execInlineRcDup readRcHdr writeRcHdr rtRcDup
  dsimp only
  have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
    cases h : ccE (flagsTest (st.regs rp))
    · rfl
    · exact absurd ((flagsTest_ccE_iff _).mp h) hne0
  have hcc2 : ccE (flagsAdd1 obj.rc) = false := by
    cases h : ccE (flagsAdd1 obj.rc)
    · rfl
    · exact absurd ((flagsAdd1_ccE_iff _).mp h) hneImm
  have hstep : RC_STEP = 1 := rfl
  simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne0, hp, hdisp,
    beq_self_eq_true, hcc2, hns, beq_false_of_ne hneImm, hstep]

/-- Theorem 4.1 (Universal Single-Step Bisimulation for `fast_emit_rc_dup_inline`):
    For EVERY pointer `st.regs rp : BitVec 64` and EVERY heap (mapped or unmapped, null,
    immortal, or mortal), `execInlineRcDup` is bit-for-bit bisimilar to `rtRcDup` under
    `InlinePrecond` (`strictMode = false` and `hdrDisp = -16`). -/
theorem inline_rc_dup_full_bisim (st : X64State) (rp : X64Reg)
    (hpre : InlinePrecond st) :
    StateBisim (execInlineRcDup st rp) (rtRcDup st.rt (st.regs rp)) := by
  unfold StateBisim
  by_cases h0 : st.regs rp = 0
  · exact inline_rc_dup_null_bisim st rp h0
  · cases hp : st.rt.heap (st.regs rp) with
    | none =>
      rcases hpre with ⟨hns, _⟩
      unfold execInlineRcDup readRcHdr rtRcDup
      dsimp only
      have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
        cases h : ccE (flagsTest (st.regs rp))
        · rfl
        · exact absurd ((flagsTest_ccE_iff _).mp h) h0
      simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h0, hp, hns]
    | some obj =>
      by_cases himm : obj.rc = RC_IMMORTAL
      · exact inline_rc_dup_immortal_bisim st rp obj hpre h0 hp himm
      · exact inline_rc_dup_mortal_bisim st rp obj hpre h0 hp himm

/-- `execInlineRcDup` never invokes a cold stub (`coldCallCount` is unchanged). -/
theorem inline_rc_dup_zero_cold_calls (st : X64State) (rp : X64Reg) :
    (execInlineRcDup st rp).coldCallCount = st.coldCallCount := by
  unfold execInlineRcDup
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- `execInlineRcDup` preserves `hdrDisp`. -/
theorem inline_rc_dup_hdrDisp (st : X64State) (rp : X64Reg) :
    (execInlineRcDup st rp).hdrDisp = st.hdrDisp := by
  unfold execInlineRcDup
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- `execInlineRcDup` preserves every register other than `r10`. -/
theorem inline_rc_dup_preserves_regs (st : X64State) (rp q : X64Reg) (hq : q ≠ .r10) :
    (execInlineRcDup st rp).regs q = st.regs q := by
  unfold execInlineRcDup
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> exact regSet_other st.regs .r10 q _ hq

/-- `execInlineRcDup` preserves every non-scratch and callee-saved register. -/
theorem inline_rc_dup_preserves_non_scratch (st : X64State) (rp q : X64Reg)
    (hns : q.isInlineScratch = false) :
    (execInlineRcDup st rp).regs q = st.regs q := by
  apply inline_rc_dup_preserves_regs st rp q
  intro h; subst h; cases hns

/-- `execInlineRcDup` leaves all heap objects at addresses `q ≠ st.regs rp` untouched. -/
theorem inline_rc_dup_frame_other_addr (st : X64State) (rp : X64Reg) (q : BitVec 64)
    (hpre : InlinePrecond st) (hne : q ≠ st.regs rp) :
    (execInlineRcDup st rp).rt.heap q = st.rt.heap q := by
  rw [inline_rc_dup_full_bisim st rp hpre]
  unfold rtRcDup
  dsimp only
  split
  · rfl
  · simp only [hpre.1, Bool.false_eq_true, ↓reduceIte]
    cases hp : st.rt.heap (st.regs rp) with
    | none => rfl
    | some obj =>
      dsimp only
      split
      · rfl
      · exact heapSet_other st.rt.heap (st.regs rp) q _ hne

/-! --- Part 4B: Inline `s1_rc_drop` Single-Step Bisimulation (All 5 Branches) --- -/

/-- Case 1 (Null skip): `p = 0` skips memory access and cold stub, matching `rtRcDrop`. -/
theorem inline_rc_drop_null_bisim (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (h0 : st.regs rp = 0) :
    (execInlineRcDrop dropZero st rp).rt = rtRcDrop dropZero st.rt (st.regs rp) := by
  unfold execInlineRcDrop
  dsimp only
  rw [h0, rtRcDrop_null]
  simp [ccE, flagsTest]

/-- Case 2 (Immortal skip): `p ≠ 0`, `h->rc = RC_IMMORTAL` skips `jbe cold`, takes `jl done`,
    and leaves memory untouched without calling `cold`, matching `rtRcDrop`. -/
theorem inline_rc_drop_immortal_bisim (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (obj : HeapObj)
    (hpre : InlinePrecond st)
    (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (himm : obj.rc = RC_IMMORTAL) :
    (execInlineRcDrop dropZero st rp).rt = rtRcDrop dropZero st.rt (st.regs rp) := by
  rcases hpre with ⟨hns, hdisp⟩
  unfold execInlineRcDrop readRcHdr
  dsimp only
  have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
    cases h : ccE (flagsTest (st.regs rp))
    · rfl
    · exact absurd ((flagsTest_ccE_iff _).mp h) hne0
  have ⟨hbe, hl⟩ := flagsCmp1_immortal
  simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne0, hp, hdisp,
    beq_self_eq_true, himm, hbe, hl]
  exact (rtRcDrop_immortal dropZero st.rt (st.regs rp) obj hns hp himm).symm

/-- Case 3 (Shared inline decrement): `p ≠ 0`, `2 ≤ h->rc < 2^63` skips `jbe cold` and `jl done`,
    decrements `h->rc - 1` inline (never hitting `0` and never calling `cold`), matching `rtRcDrop`. -/
theorem inline_rc_drop_shared_bisim (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (obj : HeapObj)
    (hpre : InlinePrecond st)
    (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (hge2 : 2 ≤ obj.rc.toNat)
    (hlt : obj.rc.toNat < 2 ^ 63) :
    (execInlineRcDrop dropZero st rp).rt = rtRcDrop dropZero st.rt (st.regs rp) := by
  rcases hpre with ⟨hns, hdisp⟩
  have ⟨hneImm, hdecNe0, _, _⟩ := validRc_shared_dec_props hge2 hlt
  have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
    cases h : ccE (flagsTest (st.regs rp))
    · rfl
    · exact absurd ((flagsTest_ccE_iff _).mp h) hne0
  have hbe : ccBE (flagsCmp1 obj.rc) = false := by
    cases h : ccBE (flagsCmp1 obj.rc)
    · rfl
    · rcases (flagsCmp1_ccBE_iff obj.rc).mp h with h0 | h1
      · rw [h0] at hge2; simp at hge2
      · rw [h1] at hge2; simp at hge2
  have hl : ccL (flagsCmp1 obj.rc) = false := by
    cases h : ccL (flagsCmp1 obj.rc)
    · rfl
    · have hge := (flagsCmp1_ccL_of_not_ccBE obj.rc hbe).mp h
      omega
  have hstep : RC_STEP = 1 := rfl
  unfold execInlineRcDrop readRcHdr writeRcHdr rtRcDrop
  dsimp only
  simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne0, hp, hdisp,
    beq_self_eq_true, hbe, hl, hns, beq_false_of_ne hneImm, beq_false_of_ne hdecNe0, hstep]

/-- Case 4 (Unique `rc == 1` slow-path handoff): `jbe cold` branches to `execColdDropStub`,
    which invokes `rtRcDrop` directly, achieving exact bisimulation for ANY `dropZero`. -/
theorem inline_rc_drop_unique_cold_bisim (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (obj : HeapObj)
    (hpre : InlinePrecond st)
    (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (huniq : obj.rc = RC_UNIQUE) :
    (execInlineRcDrop dropZero st rp).rt = rtRcDrop dropZero st.rt (st.regs rp) := by
  rcases hpre with ⟨_, hdisp⟩
  have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
    cases h : ccE (flagsTest (st.regs rp))
    · rfl
    · exact absurd ((flagsTest_ccE_iff _).mp h) hne0
  have hbe : ccBE (flagsCmp1 RC_UNIQUE) = true := flagsCmp1_unique
  unfold execInlineRcDrop readRcHdr execColdDropStub
  dsimp only
  simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne0, hp, hdisp,
    beq_self_eq_true, huniq, hbe]

/-- Case 5 (Degenerate `rc == 0` slow-path handoff): `jbe cold` branches to `execColdDropStub`,
    which invokes `rtRcDrop` directly, preserving exact bisimulation even on `rc == 0`. -/
theorem inline_rc_drop_zero_cold_bisim (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (obj : HeapObj)
    (hpre : InlinePrecond st)
    (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (hzero : obj.rc = 0) :
    (execInlineRcDrop dropZero st rp).rt = rtRcDrop dropZero st.rt (st.regs rp) := by
  rcases hpre with ⟨_, hdisp⟩
  have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
    cases h : ccE (flagsTest (st.regs rp))
    · rfl
    · exact absurd ((flagsTest_ccE_iff _).mp h) hne0
  have hbe : ccBE (flagsCmp1 0) = true := flagsCmp1_zero
  unfold execInlineRcDrop readRcHdr execColdDropStub
  dsimp only
  simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne0, hp, hdisp,
    beq_self_eq_true, hzero, hbe]

/-- Theorem 4.2 (Universal Single-Step Bisimulation for `fast_emit_rc_drop_inline`):
    For EVERY pointer `st.regs rp : BitVec 64`, EVERY `dropZero : DropZeroFn`, and EVERY
    heap satisfying `HeapValidRc`, `execInlineRcDrop` is bit-for-bit bisimilar to `rtRcDrop`
    under `InlinePrecond` (`strictMode = false` and `hdrDisp = -16`). -/
theorem inline_rc_drop_full_bisim (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (hpre : InlinePrecond st)
    (hv : HeapValidRc st.rt.heap) :
    StateBisim (execInlineRcDrop dropZero st rp) (rtRcDrop dropZero st.rt (st.regs rp)) := by
  unfold StateBisim
  by_cases h0 : st.regs rp = 0
  · exact inline_rc_drop_null_bisim dropZero st rp h0
  · cases hp : st.rt.heap (st.regs rp) with
    | none =>
      rcases hpre with ⟨hns, _⟩
      unfold execInlineRcDrop readRcHdr rtRcDrop
      dsimp only
      have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
        cases h : ccE (flagsTest (st.regs rp))
        · rfl
        · exact absurd ((flagsTest_ccE_iff _).mp h) h0
      simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h0, hp, hns]
    | some obj =>
      have hobjv : ValidRc obj.rc := hv (st.regs rp) obj hp
      rcases flagsCmp1_partition obj.rc with ⟨_, h01⟩ | ⟨_, _, hge⟩ | ⟨_, _, hge2, hlt⟩
      · rcases h01 with hrc0 | hrc1
        · exact inline_rc_drop_zero_cold_bisim dropZero st rp obj hpre h0 hp hrc0
        · exact inline_rc_drop_unique_cold_bisim dropZero st rp obj hpre h0 hp hrc1
      · have himm : obj.rc = RC_IMMORTAL := (validRc_ge_half_iff_immortal hobjv).mp hge
        exact inline_rc_drop_immortal_bisim dropZero st rp obj hpre h0 hp himm
      · exact inline_rc_drop_shared_bisim dropZero st rp obj hpre h0 hp hge2 hlt

/-- Theorem 4.3 (Fast-Path Zero-Call Certificate):
    On null (`p = 0`), immortal (`rc = RC_IMMORTAL`), and shared (`2 ≤ rc < 2^63`) pointers,
    `execInlineRcDrop` NEVER enters the cold stub (`coldCallCount` is strictly unchanged). -/
theorem inline_rc_drop_fast_path_no_cold_call (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (hdisp : st.hdrDisp = RC_HDR_DISP)
    (hfast :
      st.regs rp = 0 ∨
      ∃ obj, st.rt.heap (st.regs rp) = some obj ∧
        (obj.rc = RC_IMMORTAL ∨ (2 ≤ obj.rc.toNat ∧ obj.rc.toNat < 2 ^ 63))) :
    (execInlineRcDrop dropZero st rp).coldCallCount = st.coldCallCount := by
  rcases hfast with h0 | ⟨obj, hp, hrc⟩
  · unfold execInlineRcDrop; dsimp only; rw [h0]; simp [ccE, flagsTest]
  · by_cases h0 : st.regs rp = 0
    · unfold execInlineRcDrop; dsimp only; rw [h0]; simp [ccE, flagsTest]
    · have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
        cases h : ccE (flagsTest (st.regs rp))
        · rfl
        · exact absurd ((flagsTest_ccE_iff _).mp h) h0
      unfold execInlineRcDrop readRcHdr
      dsimp only
      rcases hrc with himm | ⟨hge2, hlt⟩
      · have ⟨hbe, hl⟩ := flagsCmp1_immortal
        simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h0, hp, hdisp,
          beq_self_eq_true, himm, hbe, hl]
      · have hbe : ccBE (flagsCmp1 obj.rc) = false := by
          cases h : ccBE (flagsCmp1 obj.rc)
          · rfl
          · rcases (flagsCmp1_ccBE_iff obj.rc).mp h with hrc0 | hrc1
            · rw [hrc0] at hge2; simp at hge2
            · rw [hrc1] at hge2; simp at hge2
        have hl : ccL (flagsCmp1 obj.rc) = false := by
          cases h : ccL (flagsCmp1 obj.rc)
          · rfl
          · have hge := (flagsCmp1_ccL_of_not_ccBE obj.rc hbe).mp h
            omega
        simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h0, hp, hdisp,
          beq_self_eq_true, hbe, hl]

/-- Theorem 4.4 (Unique `rc == 1` Cold-Stub Trigger Certificate):
    On a non-null unique pointer (`h->rc = 1`), `execInlineRcDrop` enters the cold stub
    exactly once (`coldCallCount = st.coldCallCount + 1`). -/
theorem inline_rc_drop_unique_triggers_cold (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (obj : HeapObj) (hdisp : st.hdrDisp = RC_HDR_DISP)
    (hne0 : st.regs rp ≠ 0) (hp : st.rt.heap (st.regs rp) = some obj) (huniq : obj.rc = RC_UNIQUE) :
    (execInlineRcDrop dropZero st rp).coldCallCount = st.coldCallCount + 1 := by
  have hcc1 : ccE (flagsTest (st.regs rp)) = false := by
    cases h : ccE (flagsTest (st.regs rp))
    · rfl
    · exact absurd ((flagsTest_ccE_iff _).mp h) hne0
  have hbe : ccBE (flagsCmp1 RC_UNIQUE) = true := flagsCmp1_unique
  unfold execInlineRcDrop readRcHdr execColdDropStub
  dsimp only
  simp only [hcc1, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne0, hp, hdisp,
    beq_self_eq_true, huniq, hbe]

/-- `execInlineRcDrop` preserves `hdrDisp`. -/
theorem inline_rc_drop_hdrDisp (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg) :
    (execInlineRcDrop dropZero st rp).hdrDisp = st.hdrDisp := by
  unfold execInlineRcDrop execColdDropStub
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- `execInlineRcDrop` preserves every register other than `r10`. -/
theorem inline_rc_drop_preserves_regs (dropZero : DropZeroFn) (st : X64State) (rp q : X64Reg)
    (hq : q ≠ .r10) :
    (execInlineRcDrop dropZero st rp).regs q = st.regs q := by
  unfold execInlineRcDrop execColdDropStub
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact regSet_other st.regs .r10 q _ hq
      · split
        · exact regSet_other st.regs .r10 q _ hq
        · dsimp only
          rw [regSet_other _ .r10 q _ hq]
          exact regSet_other st.regs .r10 q _ hq

/-- Theorem 4.5 (Callee-Saved Register Preservation):
    `execInlineRcDrop` preserves all System V AMD64 callee-saved registers
    (`rbx`, `rbp`, `rsp`, `r12`–`r15`) across both fast paths and cold stubs. -/
theorem inline_rc_drop_preserves_callee_saved (dropZero : DropZeroFn) (st : X64State)
    (rp q : X64Reg) (hcs : q.isCalleeSaved = true) :
    (execInlineRcDrop dropZero st rp).regs q = st.regs q := by
  apply inline_rc_drop_preserves_regs dropZero st rp q
  have hns := calleeSaved_disjoint_scratch q hcs
  intro h; subst h; cases hns

/-- On fast-path shared decrement (`2 ≤ rc < 2^63`), `execInlineRcDrop` leaves all other
    heap addresses `q ≠ st.regs rp` untouched. -/
theorem inline_rc_drop_shared_frame_other_addr (dropZero : DropZeroFn) (st : X64State)
    (rp : X64Reg) (obj : HeapObj) (q : BitVec 64)
    (hpre : InlinePrecond st) (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (hge2 : 2 ≤ obj.rc.toNat) (hlt : obj.rc.toNat < 2 ^ 63)
    (hne : q ≠ st.regs rp) :
    (execInlineRcDrop dropZero st rp).rt.heap q = st.rt.heap q := by
  rw [inline_rc_drop_shared_bisim dropZero st rp obj hpre hne0 hp hge2 hlt]
  have ⟨hneImm, hdecNe0, _, _⟩ := validRc_shared_dec_props hge2 hlt
  unfold rtRcDrop
  dsimp only
  simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hpre.1, hp,
    beq_false_of_ne hneImm, beq_false_of_ne hdecNe0]
  exact heapSet_other st.rt.heap (st.regs rp) q _ hne

/-! ============================================================================
    Part 5: Multi-Step Program Trace Bisimulation, Perceus Laws & Gate Soundness
    ============================================================================ -/

/-- Straight-line Perceus RC operation trace for multi-step bisimulation. -/
inductive RcOp where
  | dup (rp : X64Reg)
  | drop (rp : X64Reg)
  | loadConst (dst : X64Reg) (val : BitVec 64)
  deriving DecidableEq, Repr

/-- Register-safe constraint for a trace: operands avoid the inline scratch register `r10`. -/
def RcOp.avoidsScratch : RcOp → Prop
  | .dup rp => rp ≠ .r10
  | .drop rp => rp ≠ .r10
  | .loadConst dst _ => dst ≠ .r10

/-- Single-step execution under inline x64 fast-path lowering. -/
def stepInlineOp (dropZero : DropZeroFn) (st : X64State) : RcOp → X64State
  | .dup rp => execInlineRcDup st rp
  | .drop rp => execInlineRcDrop dropZero st rp
  | .loadConst dst val => { st with regs := regSet st.regs dst val }

/-- Single-step execution under full runtime Perceus calls (`rtRcDup`/`rtRcDrop`). -/
def stepRtOp (dropZero : DropZeroFn) (st : X64State) : RcOp → X64State
  | .dup rp => { st with rt := rtRcDup st.rt (st.regs rp) }
  | .drop rp => { st with rt := rtRcDrop dropZero st.rt (st.regs rp) }
  | .loadConst dst val => { st with regs := regSet st.regs dst val }

/-- Multi-step execution under inline x64 fast-path lowering. -/
def evalInlineProg (dropZero : DropZeroFn) (st : X64State) : List RcOp → X64State
  | [] => st
  | op :: rest => evalInlineProg dropZero (stepInlineOp dropZero st op) rest

/-- Multi-step execution under full runtime Perceus calls. -/
def evalRtProg (dropZero : DropZeroFn) (st : X64State) : List RcOp → X64State
  | [] => st
  | op :: rest => evalRtProg dropZero (stepRtOp dropZero st op) rest

/-- `rtRcDup` preserves `strictMode`. -/
theorem rtRcDup_strictMode (st : RtState) (p : BitVec 64) :
    (rtRcDup st p).strictMode = st.strictMode := by
  unfold rtRcDup
  dsimp only
  by_cases h0 : p = 0
  · simp [h0]
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    cases hsm : st.strictMode <;> simp only [hsm, ↓reduceIte, Bool.false_eq_true]
    · cases st.heap p with
      | none => rfl
      | some obj =>
        dsimp only
        split
        · exact hsm
        · rfl
    · cases st.heap p with
      | none => rfl
      | some obj => dsimp only; split <;> rfl

/-- `execInlineRcDup` preserves `InlinePrecond`. -/
theorem inline_rc_dup_preserves_precond (st : X64State) (rp : X64Reg)
    (hpre : InlinePrecond st) :
    InlinePrecond (execInlineRcDup st rp) := by
  constructor
  · rw [inline_rc_dup_full_bisim st rp hpre, rtRcDup_strictMode]
    exact hpre.1
  · rw [inline_rc_dup_hdrDisp]; exact hpre.2

/-- A `DropZeroFn` is well-behaved if it preserves `strictMode` and `HeapValidRc`. -/
def DropZeroWellBehaved (dropZero : DropZeroFn) : Prop :=
  (∀ u p st, (dropZero u p st).strictMode = st.strictMode) ∧
  (∀ u p st, HeapValidRc st.heap → HeapValidRc (dropZero u p st).heap)

/-- Concrete `perceusDropList` preserves `strictMode`. -/
theorem perceusDropList_strictMode :
    ∀ (fuel : Nat) (addrs : List (BitVec 64)) (st : RtState),
      (perceusDropList fuel addrs st).strictMode = st.strictMode
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel' + 1, p :: rest, st => by
    simp only [perceusDropList]
    by_cases hp0 : p = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte]
      exact perceusDropList_strictMode fuel' rest st
    · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte]
      cases st.heap p with
      | none => exact perceusDropList_strictMode fuel' rest { st with faulted := true }
      | some obj =>
        by_cases himm : obj.rc = RC_IMMORTAL
        · simp only [himm, beq_self_eq_true, ↓reduceIte]
          exact perceusDropList_strictMode fuel' rest st
        · simp only [beq_false_of_ne himm, Bool.false_eq_true, ↓reduceIte]
          by_cases hz : obj.rc - 1 = 0
          · simp only [hz, beq_self_eq_true, ↓reduceIte]
            exact perceusDropList_strictMode fuel' (obj.children ++ rest) _
          · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
            exact perceusDropList_strictMode fuel' rest _

/-- Concrete `perceusDropZero` is well-behaved for every `fuel : Nat`. -/
theorem perceusDropZero_wellBehaved (fuel : Nat) :
    DropZeroWellBehaved (perceusDropZero fuel) := by
  constructor
  · intro u p st
    unfold perceusDropZero
    cases st.heap p with
    | none => rfl
    | some obj => exact perceusDropList_strictMode fuel obj.children _
  · intro u p st hv
    exact perceusDropZero_preserves_validRc fuel u p st hv

/-- Helper: `rtRcDrop` post-audit body preserves `strictMode`. -/
private theorem rtRcDrop_body_strictMode (dropZero : DropZeroFn)
    (hwb : DropZeroWellBehaved dropZero) (stA : RtState) (p : BitVec 64) :
    (match stA.heap p with
      | none => { stA with faulted := true }
      | some obj =>
        if obj.rc == RC_IMMORTAL then stA
        else
          let rc' := obj.rc - 1
          let stDec := { stA with heap := heapSet stA.heap p (some { obj with rc := rc' }) }
          if rc' == 0 then dropZero (stA.strictMode || stA.bigintActive) p stDec else stDec).strictMode
    = stA.strictMode := by
  cases stA.heap p with
  | none => rfl
  | some obj =>
    dsimp only
    split
    · rfl
    · split
      · exact hwb.1 _ _ _
      · rfl

/-- `rtRcDrop` preserves `strictMode` whenever `dropZero` is well-behaved. -/
theorem rtRcDrop_strictMode (dropZero : DropZeroFn)
    (hwb : DropZeroWellBehaved dropZero) (st : RtState) (p : BitVec 64) :
    (rtRcDrop dropZero st p).strictMode = st.strictMode := by
  unfold rtRcDrop
  dsimp only
  by_cases h0 : p = 0
  · simp [h0]
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    have h := rtRcDrop_body_strictMode dropZero hwb
      (if st.strictMode then { st with auditCount := st.auditCount + 1 } else st) p
    rw [h]
    cases hsm : st.strictMode <;> simp [hsm]

/-- `rtRcDup` preserves `HeapValidRc` when the heap satisfies `HeapNoDupOverflow`. -/
theorem rtRcDup_preserves_validRc (st : RtState) (p : BitVec 64)
    (hnd : HeapNoDupOverflow st.heap) :
    HeapValidRc (rtRcDup st p).heap := by
  have hv : HeapValidRc st.heap := fun q o hq => validRc_of_noDupOverflow (hnd q o hq)
  unfold rtRcDup
  dsimp only
  split
  · exact hv
  · cases hsm : st.strictMode <;> simp only [hsm, ↓reduceIte, Bool.false_eq_true]
    · cases hp : st.heap p with
      | none => exact hv
      | some obj =>
        by_cases himm : obj.rc = RC_IMMORTAL
        · simp [himm]; exact hv
        · simp only [beq_false_of_ne himm, Bool.false_eq_true, ↓reduceIte]
          exact heapValidRc_set_rc hv p obj (obj.rc + 1)
            (noDupOverflow_inc_validRc (hnd p obj hp) himm)
    · cases hp : st.heap p with
      | none => exact hv
      | some obj =>
        by_cases himm : obj.rc = RC_IMMORTAL
        · simp [himm]; exact hv
        · simp only [beq_false_of_ne himm, Bool.false_eq_true, ↓reduceIte]
          exact heapValidRc_set_rc hv p obj (obj.rc + 1)
            (noDupOverflow_inc_validRc (hnd p obj hp) himm)

/-- Helper: `rtRcDrop` post-audit body preserves `HeapValidRc`. -/
private theorem rtRcDrop_body_validRc (dropZero : DropZeroFn)
    (hwb : DropZeroWellBehaved dropZero) (stA : RtState) (p : BitVec 64)
    (hvA : HeapValidRc stA.heap) :
    HeapValidRc (match stA.heap p with
      | none => { stA with faulted := true }
      | some obj =>
        if obj.rc == RC_IMMORTAL then stA
        else
          let rc' := obj.rc - 1
          let stDec := { stA with heap := heapSet stA.heap p (some { obj with rc := rc' }) }
          if rc' == 0 then dropZero (stA.strictMode || stA.bigintActive) p stDec else stDec).heap := by
  cases hp : stA.heap p with
  | none => exact hvA
  | some obj =>
    by_cases himm : obj.rc = RC_IMMORTAL
    · simp [himm]; exact hvA
    · simp only [beq_false_of_ne himm, Bool.false_eq_true, ↓reduceIte]
      have hobjv : ValidRc obj.rc := hvA p obj hp
      have hrc' : ValidRc (obj.rc - 1) := by
        rcases hobjv with hlt | hcontra
        · by_cases h0 : obj.rc.toNat = 0
          · have hze : obj.rc = 0 := (bv64_eq_zero_iff obj.rc).mpr h0
            rw [hze, bv64_zero_sub_one]; exact validRc_immortal
          · left; unfold RC_HALF at *
            have hsub := bv64_sub_one_toNat obj.rc (by omega)
            omega
        · exact absurd hcontra himm
      have hvDec : HeapValidRc (heapSet stA.heap p (some { obj with rc := obj.rc - 1 })) :=
        heapValidRc_set_rc hvA p obj (obj.rc - 1) hrc'
      split
      · exact hwb.2 _ _ _ hvDec
      · exact hvDec

/-- `rtRcDrop` preserves `HeapValidRc` whenever `dropZero` is well-behaved. -/
theorem rtRcDrop_preserves_validRc (dropZero : DropZeroFn)
    (hwb : DropZeroWellBehaved dropZero) (st : RtState) (p : BitVec 64)
    (hv : HeapValidRc st.heap) :
    HeapValidRc (rtRcDrop dropZero st p).heap := by
  unfold rtRcDrop
  dsimp only
  by_cases h0 : p = 0
  · simp [h0]; exact hv
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    apply rtRcDrop_body_validRc dropZero hwb
    cases st.strictMode <;> exact hv

/-- `execInlineRcDrop` preserves `InlinePrecond` when `dropZero` is well-behaved and
    `HeapValidRc` holds. -/
theorem inline_rc_drop_preserves_precond (dropZero : DropZeroFn)
    (hwb : DropZeroWellBehaved dropZero) (st : X64State) (rp : X64Reg)
    (hpre : InlinePrecond st) (hv : HeapValidRc st.rt.heap) :
    InlinePrecond (execInlineRcDrop dropZero st rp) := by
  constructor
  · rw [inline_rc_drop_full_bisim dropZero st rp hpre hv, rtRcDrop_strictMode dropZero hwb]
    exact hpre.1
  · rw [inline_rc_drop_hdrDisp]; exact hpre.2

/-- Strong simulation relation across multi-step traces: identical `RtState`, identical
    `hdrDisp`, and identical values in all non-`r10` registers. -/
def TraceBisim (xst rst : X64State) : Prop :=
  xst.rt = rst.rt ∧ xst.hdrDisp = rst.hdrDisp ∧ (∀ q, q ≠ .r10 → xst.regs q = rst.regs q)

/-- Step-wise trace invariant: every `dup` step operates on a `HeapNoDupOverflow` state. -/
def TraceDupSafe (dropZero : DropZeroFn) : X64State → List RcOp → Prop
  | _, [] => True
  | st, op :: rest =>
    (match op with | .dup _ => HeapNoDupOverflow st.rt.heap | _ => True) ∧
    TraceDupSafe dropZero (stepRtOp dropZero st op) rest

/-- Theorem 5.1 (Multi-Step Program Trace Strong Bisimulation):
    For any sequence of Perceus RC operations `prog : List RcOp` whose operands avoid `r10`,
    starting from bisimilar states satisfying `InlinePrecond`, `HeapValidRc`, and `TraceDupSafe`,
    the inline x64 fast-path execution `evalInlineProg` and full runtime execution `evalRtProg`
    remain strongly bisimilar at the end of the trace. -/
theorem inline_rc_prog_bisim (dropZero : DropZeroFn) (hwb : DropZeroWellBehaved dropZero) :
    ∀ (prog : List RcOp) (xst rst : X64State),
      TraceBisim xst rst →
      InlinePrecond xst →
      HeapValidRc rst.rt.heap →
      (∀ op ∈ prog, op.avoidsScratch) →
      TraceDupSafe dropZero rst prog →
      TraceBisim (evalInlineProg dropZero xst prog) (evalRtProg dropZero rst prog)
  | [], xst, rst, hbis, _, _, _, _ => hbis
  | op :: rest, xst, rst, hbis, hpre, hv, hav, hsafe => by
    rcases hbis with ⟨hrt, hdisp, hregs⟩
    have hop_av : op.avoidsScratch := hav op (List.mem_cons_self ..)
    have hrest_av : ∀ o ∈ rest, o.avoidsScratch := fun o ho => hav o (List.mem_cons_of_mem _ ho)
    rcases hsafe with ⟨hsafe_op, hsafe_rest⟩
    cases op with
    | dup rp =>
      have hrp_eq : xst.regs rp = rst.regs rp := hregs rp hop_av
      have hrt' : (execInlineRcDup xst rp).rt = rtRcDup rst.rt (rst.regs rp) := by
        rw [inline_rc_dup_full_bisim xst rp hpre, hrt, hrp_eq]
      have hpre' : InlinePrecond (execInlineRcDup xst rp) :=
        inline_rc_dup_preserves_precond xst rp hpre
      have hv' : HeapValidRc (rtRcDup rst.rt (rst.regs rp)).heap :=
        rtRcDup_preserves_validRc rst.rt (rst.regs rp) hsafe_op
      have hbis' : TraceBisim (stepInlineOp dropZero xst (.dup rp)) (stepRtOp dropZero rst (.dup rp)) := by
        refine ⟨hrt', hpre'.2.trans (hpre.2.symm.trans hdisp), ?_⟩
        intro q hq
        rw [stepInlineOp, inline_rc_dup_preserves_regs xst rp q hq]
        exact hregs q hq
      exact inline_rc_prog_bisim dropZero hwb rest _ _ hbis' hpre' hv' hrest_av hsafe_rest
    | drop rp =>
      have hrp_eq : xst.regs rp = rst.regs rp := hregs rp hop_av
      have hv_x : HeapValidRc xst.rt.heap := by rw [hrt]; exact hv
      have hrt' : (execInlineRcDrop dropZero xst rp).rt = rtRcDrop dropZero rst.rt (rst.regs rp) := by
        rw [inline_rc_drop_full_bisim dropZero xst rp hpre hv_x, hrt, hrp_eq]
      have hpre' : InlinePrecond (execInlineRcDrop dropZero xst rp) :=
        inline_rc_drop_preserves_precond dropZero hwb xst rp hpre hv_x
      have hv' : HeapValidRc (rtRcDrop dropZero rst.rt (rst.regs rp)).heap :=
        rtRcDrop_preserves_validRc dropZero hwb rst.rt (rst.regs rp) hv
      have hbis' : TraceBisim (stepInlineOp dropZero xst (.drop rp)) (stepRtOp dropZero rst (.drop rp)) := by
        refine ⟨hrt', hpre'.2.trans (hpre.2.symm.trans hdisp), ?_⟩
        intro q hq
        rw [stepInlineOp, inline_rc_drop_preserves_regs dropZero xst rp q hq]
        exact hregs q hq
      exact inline_rc_prog_bisim dropZero hwb rest _ _ hbis' hpre' hv' hrest_av hsafe_rest
    | loadConst dst val =>
      have hbis' : TraceBisim (stepInlineOp dropZero xst (.loadConst dst val))
          (stepRtOp dropZero rst (.loadConst dst val)) := by
        refine ⟨hrt, hdisp, ?_⟩
        intro q hq
        unfold stepInlineOp stepRtOp
        by_cases hqd : q = dst
        · subst hqd; simp [regSet_self]
        · simp [regSet_other _ dst q val hqd, hregs q hq]
      exact inline_rc_prog_bisim dropZero hwb rest _ _ hbis' hpre hv hrest_av hsafe_rest

/-! --- Part 5B: Perceus Algebraic Dup/Drop Cancellation Laws --- -/

/-- Theorem 5.2 (Mortal Inline Dup+Drop Exact Cancellation):
    For any non-null live mortal object with `1 ≤ rc < 2^63 - 1`, executing `execInlineRcDup`
    immediately followed by `execInlineRcDrop` leaves `RtState` bit-for-bit identical to the
    initial state AND executes both operations on the fast path with zero cold calls. -/
theorem inline_rc_dup_drop_cancel_mortal (dropZero : DropZeroFn) (st : X64State)
    (rp : X64Reg) (obj : HeapObj)
    (hpre : InlinePrecond st)
    (hrp : rp ≠ .r10)
    (hne0 : st.regs rp ≠ 0)
    (hp : st.rt.heap (st.regs rp) = some obj)
    (hge1 : 1 ≤ obj.rc.toNat)
    (hlt : obj.rc.toNat + 1 < 2 ^ 63) :
    let st1 := execInlineRcDup st rp
    let st2 := execInlineRcDrop dropZero st1 rp
    st2.rt = st.rt ∧ st2.coldCallCount = st.coldCallCount := by
  intro st1 st2
  have hneImm : obj.rc ≠ RC_IMMORTAL := by
    intro h; rw [h, rc_immortal_toNat] at hlt; omega
  have hrt1 : st1.rt = rtRcDup st.rt (st.regs rp) :=
    inline_rc_dup_mortal_bisim st rp obj hpre hne0 hp hneImm
  have hrp1 : st1.regs rp = st.regs rp :=
    inline_rc_dup_preserves_regs st rp rp hrp
  have hpre1 : InlinePrecond st1 :=
    inline_rc_dup_preserves_precond st rp hpre
  have hadd : (obj.rc + 1).toNat = obj.rc.toNat + 1 := bv64_add_one_toNat obj.rc (by omega)
  have hp1 : st1.rt.heap (st1.regs rp) = some { obj with rc := obj.rc + 1 } := by
    rw [hrt1, hrp1]
    unfold rtRcDup
    dsimp only
    simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hpre.1, hp,
      beq_false_of_ne hneImm, heapSet_self]
  have hge2 : 2 ≤ (obj.rc + 1).toNat := by omega
  have hlt1 : (obj.rc + 1).toNat < 2 ^ 63 := by omega
  have hrt2 : st2.rt = rtRcDrop dropZero st1.rt (st1.regs rp) :=
    inline_rc_drop_shared_bisim dropZero st1 rp { obj with rc := obj.rc + 1 }
      hpre1 (by rw [hrp1]; exact hne0) hp1 hge2 hlt1
  have hcold1 : st1.coldCallCount = st.coldCallCount :=
    inline_rc_dup_zero_cold_calls st rp
  have hcold2 : st2.coldCallCount = st1.coldCallCount := by
    apply inline_rc_drop_fast_path_no_cold_call dropZero st1 rp hpre1.2
    right
    exact ⟨{ obj with rc := obj.rc + 1 }, hp1, Or.inr ⟨hge2, hlt1⟩⟩
  constructor
  · rw [hrt2]
    have ⟨hneImm1, _, _, _⟩ := validRc_shared_dec_props hge2 hlt1
    have hcancel_rc : obj.rc + 1 - 1 = obj.rc := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_sub_one_toNat (obj.rc + 1) (by omega), hadd]
      omega
    have hrcNe0 : obj.rc ≠ 0 := by
      intro hz; rw [hz] at hge1; simp at hge1
    unfold rtRcDrop
    dsimp only
    rw [hrp1]
    simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hpre1.1]
    rw [← hrp1, hp1, hrp1]
    simp only [beq_false_of_ne hneImm1, Bool.false_eq_true, ↓reduceIte,
      hcancel_rc, beq_false_of_ne hrcNe0]
    rw [hrt1]
    unfold rtRcDup
    dsimp only
    simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hpre.1, hp,
      beq_false_of_ne hneImm]
    have hheap_eq :
        heapSet (heapSet st.rt.heap (st.regs rp) (some { obj with rc := obj.rc + 1 }))
          (st.regs rp) (some obj) = st.rt.heap := by
      funext q
      by_cases hq : q = st.regs rp
      · subst hq; rw [heapSet_self, hp]
      · rw [heapSet_other _ _ q _ hq, heapSet_other _ _ q _ hq]
    have hobj_eq : ({ obj with rc := obj.rc } : HeapObj) = obj := by cases obj; rfl
    rw [hobj_eq, hheap_eq]
    cases hst : st.rt with
    | mk h sm ba ac sd fa fl =>
      have hsm_f : sm = false := by rw [← hpre.1, hst]
      subst hsm_f
      rfl
  · rw [hcold2, hcold1]

/-- Theorem 5.3 (Immortal Inline Dup+Drop Exact Cancellation):
    For any immortal object, `execInlineRcDup` followed by `execInlineRcDrop` is a zero-write,
    zero-cold-call identity on `RtState`. -/
theorem inline_rc_dup_drop_cancel_immortal (dropZero : DropZeroFn) (st : X64State)
    (rp : X64Reg) (obj : HeapObj)
    (hpre : InlinePrecond st) (hrp : rp ≠ .r10)
    (hne0 : st.regs rp ≠ 0) (hp : st.rt.heap (st.regs rp) = some obj)
    (himm : obj.rc = RC_IMMORTAL) :
    let st1 := execInlineRcDup st rp
    let st2 := execInlineRcDrop dropZero st1 rp
    st2.rt = st.rt ∧ st2.coldCallCount = st.coldCallCount := by
  intro st1 st2
  have hrt1 : st1.rt = st.rt := by
    rw [inline_rc_dup_immortal_bisim st rp obj hpre hne0 hp himm]
    exact rtRcDup_immortal st.rt (st.regs rp) obj hpre.1 hp himm
  have hrp1 : st1.regs rp = st.regs rp := inline_rc_dup_preserves_regs st rp rp hrp
  have hpre1 : InlinePrecond st1 := inline_rc_dup_preserves_precond st rp hpre
  have hp1 : st1.rt.heap (st1.regs rp) = some obj := by rw [hrt1, hrp1, hp]
  have hrt2 : st2.rt = st.rt := by
    rw [inline_rc_drop_immortal_bisim dropZero st1 rp obj hpre1 (by rw [hrp1]; exact hne0) hp1 himm]
    rw [rtRcDrop_immortal dropZero st1.rt (st1.regs rp) obj hpre1.1 hp1 himm, hrt1]
  have hcold1 : st1.coldCallCount = st.coldCallCount := inline_rc_dup_zero_cold_calls st rp
  have hcold2 : st2.coldCallCount = st1.coldCallCount := by
    apply inline_rc_drop_fast_path_no_cold_call dropZero st1 rp hpre1.2
    right; exact ⟨obj, hp1, Or.inl himm⟩
  exact ⟨hrt2, hcold2.trans hcold1⟩

/-- Theorem 5.4 (Null Inline Dup+Drop Exact Cancellation):
    On `p = 0`, `execInlineRcDup` followed by `execInlineRcDrop` is a zero-cold-call identity. -/
theorem inline_rc_dup_drop_cancel_null (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg)
    (hdisp : st.hdrDisp = RC_HDR_DISP) (hrp : rp ≠ .r10) (h0 : st.regs rp = 0) :
    let st1 := execInlineRcDup st rp
    let st2 := execInlineRcDrop dropZero st1 rp
    st2.rt = st.rt ∧ st2.coldCallCount = st.coldCallCount := by
  intro st1 st2
  have hrt1 : st1.rt = st.rt := by
    rw [inline_rc_dup_null_bisim st rp h0, h0, rtRcDup_null]
  have hrp1 : st1.regs rp = 0 := by
    rw [inline_rc_dup_preserves_regs st rp rp hrp, h0]
  have hrt2 : st2.rt = st.rt := by
    rw [inline_rc_drop_null_bisim dropZero st1 rp hrp1, hrp1, rtRcDrop_null, hrt1]
  have hcold1 : st1.coldCallCount = st.coldCallCount := inline_rc_dup_zero_cold_calls st rp
  have hdisp1 : st1.hdrDisp = RC_HDR_DISP := (inline_rc_dup_hdrDisp st rp).trans hdisp
  have hcold2 : st2.coldCallCount = st1.coldCallCount :=
    inline_rc_drop_fast_path_no_cold_call dropZero st1 rp hdisp1 (Or.inl hrp1)
  exact ⟨hrt2, hcold2.trans hcold1⟩

/-! --- Part 5C: `lower_call_fast` Gate Soundness --- -/

/-- Theorem 5.5 (`lower_call_fast` `s1_rc_dup` gate soundness). -/
theorem lower_call_fast_dup_sound (cfg : LowerGateCfg) (st : X64State) (rp : X64Reg)
    (hpre : InlinePrecond st) :
    StateBisim (execLoweredDup cfg st rp) (rtRcDup st.rt (st.regs rp)) := by
  unfold execLoweredDup StateBisim
  split
  · exact inline_rc_dup_full_bisim st rp hpre
  · rfl

/-- Theorem 5.6 (`lower_call_fast` `s1_rc_drop` gate soundness). -/
theorem lower_call_fast_drop_sound (dropZero : DropZeroFn) (cfg : LowerGateCfg)
    (st : X64State) (rp : X64Reg)
    (hpre : InlinePrecond st) (hv : HeapValidRc st.rt.heap) :
    StateBisim (execLoweredDrop dropZero cfg st rp) (rtRcDrop dropZero st.rt (st.regs rp)) := by
  unfold execLoweredDrop StateBisim
  split
  · exact inline_rc_drop_full_bisim dropZero st rp hpre hv
  · rfl

/-- When `fn.cryptosafe = true`, both `inlDupOk` and `voidInlDropOk` are `false`
    (prevents data-dependent timing side-channel branching in crypto functions). -/
theorem cryptosafe_disables_inline_rc (cfg : LowerGateCfg) (hc : cfg.cryptosafe = true) :
    inlDupOk cfg = false ∧ voidInlDropOk cfg = false := by
  unfold voidInlDropOk inlDupOk
  simp [hc]

/-! ============================================================================
    Part 6: Concrete Executable / Decidable Negative-Control Counterexamples
    ============================================================================ -/

/-- Base clean non-strict x64 state with a single object at address `addr` and `rc`. -/
def mkSingleObjX64 (addr rc metaVal : BitVec 64) (strict : Bool := false)
    (disp : Int := RC_HDR_DISP) : X64State :=
  let obj : HeapObj := { rc := rc, hdrMeta := metaVal, children := [] }
  let rt : RtState := {
    heap := fun q => if q == addr then some obj else none
    strictMode := strict
    bigintActive := false
    auditCount := 0
    slowDropCount := 0
    freedAddrs := []
    faulted := false
  }
  { regs := fun r => if r == .rdi then addr else 0
    flags := Flags.empty
    rt := rt
    hdrDisp := disp
    coldCallCount := 0 }

/-- Buggy `execInlineRcDup` variant WITHOUT the `test rp, rp; je done` null check. -/
def buggyDupNoNullCheck (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  match readRcHdr st.rt p st.hdrDisp with
  | none => { st with rt := { st.rt with faulted := true } }
  | some rc =>
    let rc' := rc + RC_STEP
    let f2 := flagsAdd1 rc
    let st2 := { st with regs := regSet st.regs .r10 rc', flags := f2 }
    if ccE f2 then st2 else { st2 with rt := writeRcHdr st2.rt p st2.hdrDisp rc' }

/-- Buggy `execInlineRcDrop` variant WITHOUT the `test rp, rp; je done` null check. -/
def buggyDropNoNullCheck (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  match readRcHdr st.rt p st.hdrDisp with
  | none => { st with rt := { st.rt with faulted := true } }
  | some rc =>
    let f2 := flagsCmp1 rc
    let st2 := { st with regs := regSet st.regs .r10 rc, flags := f2 }
    if ccBE f2 then execColdDropStub dropZero st2 p
    else if ccL f2 then st2
    else { st2 with rt := writeRcHdr st2.rt p st2.hdrDisp (rc - RC_STEP) }

/-- Buggy `execInlineRcDup` variant WITHOUT the `je done` immortal check after `add r10, 1`. -/
def buggyDupNoImmortalCheck (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  let f1 := flagsTest p
  let st1 := { st with flags := f1 }
  if ccE f1 then st1
  else
    match readRcHdr st1.rt p st1.hdrDisp with
    | none => { st1 with rt := { st1.rt with faulted := true } }
    | some rc =>
      let rc' := rc + RC_STEP
      let st2 := { st1 with regs := regSet st1.regs .r10 rc', flags := flagsAdd1 rc }
      { st2 with rt := writeRcHdr st2.rt p st2.hdrDisp rc' }

/-- Buggy `execInlineRcDrop` variant WITHOUT `jl done` (immortal `-1` falls through to `sub 1`). -/
def buggyDropNoImmortalJl (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  let f1 := flagsTest p
  let st1 := { st with flags := f1 }
  if ccE f1 then st1
  else
    match readRcHdr st1.rt p st1.hdrDisp with
    | none => { st1 with rt := { st1.rt with faulted := true } }
    | some rc =>
      let f2 := flagsCmp1 rc
      let st2 := { st1 with regs := regSet st1.regs .r10 rc, flags := f2 }
      if ccBE f2 then execColdDropStub dropZero st2 p
      else
        let rc' := rc - RC_STEP
        let st3 := { st2 with regs := regSet st2.regs .r10 rc' }
        { st3 with rt := writeRcHdr st3.rt p st3.hdrDisp rc' }

/-- Buggy `execInlineRcDrop` variant using `jb cold` (unsigned `< 1`) instead of `jbe cold`. -/
def buggyDropJbInsteadOfJbe (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  let f1 := flagsTest p
  let st1 := { st with flags := f1 }
  if ccE f1 then st1
  else
    match readRcHdr st1.rt p st1.hdrDisp with
    | none => { st1 with rt := { st1.rt with faulted := true } }
    | some rc =>
      let f2 := flagsCmp1 rc
      let st2 := { st1 with regs := regSet st1.regs .r10 rc, flags := f2 }
      if ccB f2 then execColdDropStub dropZero st2 p
      else if ccL f2 then st2
      else
        let rc' := rc - RC_STEP
        let st3 := { st2 with regs := regSet st2.regs .r10 rc' }
        { st3 with rt := writeRcHdr st3.rt p st3.hdrDisp rc' }

/-- Buggy `execInlineRcDrop` variant using `jle cold` (signed `≤ 1`) instead of `jbe cold`. -/
def buggyDropJleInsteadOfJbe (dropZero : DropZeroFn) (st : X64State) (rp : X64Reg) : X64State :=
  let p := st.regs rp
  let f1 := flagsTest p
  let st1 := { st with flags := f1 }
  if ccE f1 then st1
  else
    match readRcHdr st1.rt p st1.hdrDisp with
    | none => { st1 with rt := { st1.rt with faulted := true } }
    | some rc =>
      let f2 := flagsCmp1 rc
      let st2 := { st1 with regs := regSet st1.regs .r10 rc, flags := f2 }
      if ccLE f2 then execColdDropStub dropZero st2 p
      else
        let rc' := rc - RC_STEP
        let st3 := { st2 with regs := regSet st2.regs .r10 rc' }
        { st3 with rt := writeRcHdr st3.rt p st3.hdrDisp rc' }

/-- Negative Control 1 (Necessity of null skip in `s1_rc_dup`):
    Omitting `test rp, rp; je done` causes a memory fault on `p = 0`, whereas `rtRcDup`
    returns cleanly with `faulted = false`. -/
theorem neg_ctrl_dup_missing_null_skip :
    ¬ (∀ st : X64State, InlinePrecond st →
        (buggyDupNoNullCheck st .rdi).rt.faulted = (rtRcDup st.rt (st.regs .rdi)).faulted) := by
  intro hall
  let st0 := { mkSingleObjX64 0x1000 1 0 with regs := fun _ => 0 }
  have hpre : InlinePrecond st0 := ⟨rfl, rfl⟩
  have h := hall st0 hpre
  have hcontra : (buggyDupNoNullCheck st0 .rdi).rt.faulted ≠ (rtRcDup st0.rt (st0.regs .rdi)).faulted := by
    decide
  exact hcontra h

/-- Negative Control 2 (Necessity of null skip in `s1_rc_drop`):
    Omitting `test rp, rp; je done` causes a memory fault on `p = 0`, whereas `rtRcDrop`
    returns cleanly with `faulted = false`. -/
theorem neg_ctrl_drop_missing_null_skip :
    ¬ (∀ st : X64State, InlinePrecond st →
        (buggyDropNoNullCheck (perceusDropZero 8) st .rdi).rt.faulted =
        (rtRcDrop (perceusDropZero 8) st.rt (st.regs .rdi)).faulted) := by
  intro hall
  let st0 := { mkSingleObjX64 0x1000 1 0 with regs := fun _ => 0 }
  have hpre : InlinePrecond st0 := ⟨rfl, rfl⟩
  have h := hall st0 hpre
  have hcontra :
      (buggyDropNoNullCheck (perceusDropZero 8) st0 .rdi).rt.faulted ≠
      (rtRcDrop (perceusDropZero 8) st0.rt (st0.regs .rdi)).faulted := by
    decide
  exact hcontra h

/-- Negative Control 3 (Necessity of `je done` after `add r10, 1` in `s1_rc_dup`):
    Omitting the immortal wrap-around check corrupts `RC_IMMORTAL` (`0xFFFFFFFFFFFFFFFF`)
    to `0`, diverging from `rtRcDup` (which keeps `RC_IMMORTAL`). -/
theorem neg_ctrl_dup_missing_immortal_je :
    ¬ (∀ st : X64State, InlinePrecond st →
        (buggyDupNoImmortalCheck st .rdi).rt.heap (st.regs .rdi) =
        (rtRcDup st.rt (st.regs .rdi)).heap (st.regs .rdi)) := by
  intro hall
  let st0 := mkSingleObjX64 0x1000 RC_IMMORTAL 42
  have hpre : InlinePrecond st0 := ⟨rfl, rfl⟩
  have h := hall st0 hpre
  have hcontra :
      (buggyDupNoImmortalCheck st0 .rdi).rt.heap (st0.regs .rdi) ≠
      (rtRcDup st0.rt (st0.regs .rdi)).heap (st0.regs .rdi) := by
    decide
  exact hcontra h

/-- Negative Control 4 (Necessity of `jl done` in `s1_rc_drop`):
    Omitting `jl done` causes `RC_IMMORTAL` (`0xFFFFFFFFFFFFFFFF`) to fall through to
    `sub r10, 1; store`, corrupting an immortal object's RC to `0xFFFFFFFFFFFFFFFE`. -/
theorem neg_ctrl_drop_missing_immortal_jl :
    ¬ (∀ st : X64State, InlinePrecond st → HeapValidRc st.rt.heap →
        (buggyDropNoImmortalJl (perceusDropZero 8) st .rdi).rt.heap (st.regs .rdi) =
        (rtRcDrop (perceusDropZero 8) st.rt (st.regs .rdi)).heap (st.regs .rdi)) := by
  intro hall
  let st0 := mkSingleObjX64 0x1000 RC_IMMORTAL 42
  have hpre : InlinePrecond st0 := ⟨rfl, rfl⟩
  have hv : HeapValidRc st0.rt.heap := by
    intro q o hq
    unfold st0 mkSingleObjX64 at hq
    dsimp only at hq
    split at hq
    · cases hq; exact validRc_immortal
    · cases hq
  have h := hall st0 hpre hv
  have hcontra :
      (buggyDropNoImmortalJl (perceusDropZero 8) st0 .rdi).rt.heap (st0.regs .rdi) ≠
      (rtRcDrop (perceusDropZero 8) st0.rt (st0.regs .rdi)).heap (st0.regs .rdi) := by
    decide
  exact hcontra h

/-- Negative Control 5 (Necessity of `jbe` vs `jb` for `rc == 1` slow-path handoff):
    Replacing `jbe cold` (unsigned `≤ 1`) with `jb cold` (unsigned `< 1`) lets `rc = 1`
    fall through to inline decrement, writing `rc = 0` WITHOUT freeing the object
    (`slowDropCount = 0 ≠ 1`) — leaking the object and its children. -/
theorem neg_ctrl_drop_jb_instead_of_jbe :
    ¬ (∀ st : X64State, InlinePrecond st → HeapValidRc st.rt.heap →
        (buggyDropJbInsteadOfJbe (perceusDropZero 8) st .rdi).rt.slowDropCount =
        (rtRcDrop (perceusDropZero 8) st.rt (st.regs .rdi)).slowDropCount) := by
  intro hall
  let st0 := mkSingleObjX64 0x1000 RC_UNIQUE 7
  have hpre : InlinePrecond st0 := ⟨rfl, rfl⟩
  have hv : HeapValidRc st0.rt.heap := by
    intro q o hq
    unfold st0 mkSingleObjX64 at hq
    dsimp only at hq
    split at hq
    · cases hq; exact validRc_unique
    · cases hq
  have h := hall st0 hpre hv
  have hcontra :
      (buggyDropJbInsteadOfJbe (perceusDropZero 8) st0 .rdi).rt.slowDropCount ≠
      (rtRcDrop (perceusDropZero 8) st0.rt (st0.regs .rdi)).slowDropCount := by
    decide
  exact hcontra h

/-- Negative Control 6 (Necessity of unsigned `jbe` vs signed `jle` in `s1_rc_drop`):
    Replacing `jbe cold` with `jle cold` causes `RC_IMMORTAL` (`-1 ≤ 1` signed) to branch
    to the cold stub (`coldCallCount = 1 ≠ 0`), breaking the fast-path immortal skip. -/
theorem neg_ctrl_drop_jle_instead_of_jbe :
    ¬ (∀ st : X64State, InlinePrecond st →
        (buggyDropJleInsteadOfJbe (perceusDropZero 8) st .rdi).coldCallCount =
        (execInlineRcDrop (perceusDropZero 8) st .rdi).coldCallCount) := by
  intro hall
  let st0 := mkSingleObjX64 0x1000 RC_IMMORTAL 7
  have hpre : InlinePrecond st0 := ⟨rfl, rfl⟩
  have h := hall st0 hpre
  have hcontra :
      (buggyDropJleInsteadOfJbe (perceusDropZero 8) st0 .rdi).coldCallCount ≠
      (execInlineRcDrop (perceusDropZero 8) st0 .rdi).coldCallCount := by
    decide
  exact hcontra h

/-- Negative Control 7 (Necessity of `HeapValidRc`: `rc < 2^63 ∨ rc = RC_IMMORTAL`):
    Dropping `HeapValidRc` breaks `execInlineRcDrop` bisimulation at `rc = 2^63`
    (`0x8000000000000000`): `jl done` sees `SF = false, OF = true` (`SF ≠ OF`) and skips
    decrementing (leaving `2^63`), whereas `rtRcDrop` decrements `2^63` to `2^63 - 1`. -/
theorem neg_ctrl_drop_missing_valid_rc_bound :
    ¬ (∀ st : X64State, InlinePrecond st →
        (execInlineRcDrop (perceusDropZero 8) st .rdi).rt.heap (st.regs .rdi) =
        (rtRcDrop (perceusDropZero 8) st.rt (st.regs .rdi)).heap (st.regs .rdi)) := by
  intro hall
  let st0 := mkSingleObjX64 0x1000 (BitVec.ofNat 64 (2 ^ 63)) 99
  have hpre : InlinePrecond st0 := ⟨rfl, rfl⟩
  have h := hall st0 hpre
  have hcontra :
      (execInlineRcDrop (perceusDropZero 8) st0 .rdi).rt.heap (st0.regs .rdi) ≠
      (rtRcDrop (perceusDropZero 8) st0.rt (st0.regs .rdi)).heap (st0.regs .rdi) := by
    decide
  exact hcontra h

/-- Negative Control 8 (Necessity of `strictMode = false` / `g_s1_rt_strict == 0`):
    In strict audit mode, `rtRcDup` and `rtRcDrop` invoke `s1_strict_audit_ptr`
    (`auditCount = 1`), whereas the inline fast paths skip the audit (`auditCount = 0`). -/
theorem neg_ctrl_strict_mode_breaks_bisim :
    ¬ (∀ st : X64State, st.hdrDisp = RC_HDR_DISP → HeapValidRc st.rt.heap →
        (execInlineRcDup st .rdi).rt.auditCount = (rtRcDup st.rt (st.regs .rdi)).auditCount ∧
        (execInlineRcDrop (perceusDropZero 8) st .rdi).rt.auditCount =
        (rtRcDrop (perceusDropZero 8) st.rt (st.regs .rdi)).auditCount) := by
  intro hall
  let st0 := mkSingleObjX64 0x1000 2 11 true RC_HDR_DISP
  have hv : HeapValidRc st0.rt.heap := by
    intro q o hq
    unfold st0 mkSingleObjX64 at hq
    dsimp only at hq
    split at hq
    · cases hq; left; unfold RC_HALF; decide
    · cases hq
  have h := (hall st0 rfl hv).1
  have hcontra :
      (execInlineRcDup st0 .rdi).rt.auditCount ≠
      (rtRcDup st0.rt (st0.regs .rdi)).auditCount := by
    decide
  exact hcontra h

/-- Negative Control 9 (Necessity of `hdrDisp = RC_HDR_DISP = -16`):
    Using displacement `0` instead of `-16` increments `S1RcHdr.hdrMeta` (`42 -> 43`) while
    leaving `S1RcHdr.rc` stuck at `2`, diverging from `rtRcDup` (`rc = 3, hdrMeta = 42`). -/
theorem neg_ctrl_wrong_hdr_disp_breaks_bisim :
    ¬ (∀ st : X64State, st.rt.strictMode = false → HeapValidRc st.rt.heap →
        (execInlineRcDup st .rdi).rt.heap (st.regs .rdi) =
        (rtRcDup st.rt (st.regs .rdi)).heap (st.regs .rdi)) := by
  intro hall
  let st0 := mkSingleObjX64 0x1000 2 42 false 0
  have hv : HeapValidRc st0.rt.heap := by
    intro q o hq
    unfold st0 mkSingleObjX64 at hq
    dsimp only at hq
    split at hq
    · cases hq; left; unfold RC_HALF; decide
    · cases hq
  have h := hall st0 rfl hv
  have hcontra :
      (execInlineRcDup st0 .rdi).rt.heap (st0.regs .rdi) ≠
      (rtRcDup st0.rt (st0.regs .rdi)).heap (st0.regs .rdi) := by
    decide
  exact hcontra h

/-- Negative Control 10 (Necessity of `NoDupOverflow` for multi-step `dup` then `drop`):
    At `rc = 2^63 - 1`, `execInlineRcDup` produces `rc = 2^63` (violating `ValidRc`),
    which then causes `execInlineRcDrop` to falsely skip decrement via `jl done`. -/
theorem neg_ctrl_dup_overflow_breaks_valid_rc :
    let st0 := mkSingleObjX64 0x1000 (BitVec.ofNat 64 (2 ^ 63 - 1)) 5
    let stInline := execInlineRcDrop (perceusDropZero 8) (execInlineRcDup st0 .rdi) .rdi
    let stRt := rtRcDrop (perceusDropZero 8) (rtRcDup st0.rt (st0.regs .rdi)) (st0.regs .rdi)
    stInline.rt.heap 0x1000 ≠ stRt.heap 0x1000 ∧
    stInline.rt.heap 0x1000 = some { rc := BitVec.ofNat 64 (2 ^ 63), hdrMeta := 5, children := [] } ∧
    stRt.heap 0x1000 = some { rc := BitVec.ofNat 64 (2 ^ 63 - 1), hdrMeta := 5, children := [] } := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Boundary & Multi-Step Witnesses (`decide`)
    ============================================================================ -/

/-- Exact x64 RFLAGS boundary witness across all critical 64-bit values:
    `0`, `1`, `2`, `2^63 - 1`, `2^63`, `2^64 - 2`, `2^64 - 1` (`RC_IMMORTAL`). -/
theorem witness_x64_flag_boundaries :
    (ccE (flagsTest 0) = true) ∧
    (ccE (flagsTest 1) = false) ∧
    (ccE (flagsAdd1 RC_IMMORTAL) = true) ∧
    (ccE (flagsAdd1 (BitVec.ofNat 64 (2 ^ 64 - 2))) = false) ∧
    (ccE (flagsAdd1 0) = false) ∧
    (ccBE (flagsCmp1 0) = true) ∧
    (ccBE (flagsCmp1 1) = true) ∧
    (ccBE (flagsCmp1 2) = false ∧ ccL (flagsCmp1 2) = false) ∧
    (ccBE (flagsCmp1 (BitVec.ofNat 64 (2 ^ 63 - 1))) = false ∧
     ccL (flagsCmp1 (BitVec.ofNat 64 (2 ^ 63 - 1))) = false) ∧
    (ccBE (flagsCmp1 (BitVec.ofNat 64 (2 ^ 63))) = false ∧
     ccL (flagsCmp1 (BitVec.ofNat 64 (2 ^ 63))) = true) ∧
    (ccBE (flagsCmp1 RC_IMMORTAL) = false ∧
     ccL (flagsCmp1 RC_IMMORTAL) = true) := by
  decide

/-- Concrete end-to-end witness of a multi-step Perceus lifecycle on a 2-node parent→child
    heap graph (`0x1000` with `rc = 1` pointing to child `0x2000` with `rc = 1`, plus an
    immortal `.rodata` string at `0x3000`):
    `dup 0x1000; dup 0x3000; drop 0x3000; drop 0x0000; drop 0x1000; drop 0x1000`.
    Verifies bit-for-bit equality between `evalInlineProg` and `evalRtProg`, with exactly
    1 cold stub call (on the final `rc == 1` drop of `0x1000`) that recursively frees both
    `0x1000` and its child `0x2000` while keeping immortal `0x3000` intact. -/
theorem witness_multistep_perceus_graph_bisim :
    let parent : HeapObj := { rc := 1, hdrMeta := 1, children := [0x2000, 0x3000, 0] }
    let child  : HeapObj := { rc := 1, hdrMeta := 2, children := [] }
    let imm    : HeapObj := { rc := RC_IMMORTAL, hdrMeta := 3, children := [] }
    let initRt : RtState := {
      heap := fun q =>
        if q == 0x1000 then some parent
        else if q == 0x2000 then some child
        else if q == 0x3000 then some imm
        else none
      strictMode := false
      bigintActive := false
      auditCount := 0
      slowDropCount := 0
      freedAddrs := []
      faulted := false
    }
    let initX64 : X64State := {
      regs := fun r =>
        if r == .rdi then 0x1000
        else if r == .rsi then 0x3000
        else 0
      flags := Flags.empty
      rt := initRt
      hdrDisp := RC_HDR_DISP
      coldCallCount := 0
    }
    let prog : List RcOp := [
      .dup .rdi,        -- 0x1000: rc 1 -> 2 (inline)
      .dup .rsi,        -- 0x3000: immortal skip (inline)
      .drop .rsi,       -- 0x3000: immortal skip (inline, 0 cold calls)
      .drop .rdx,       -- 0x0000: null skip (inline, 0 cold calls)
      .drop .rdi,       -- 0x1000: rc 2 -> 1 (inline, 0 cold calls)
      .drop .rdi        -- 0x1000: rc 1 -> cold stub -> frees 0x1000 & child 0x2000
    ]
    let outInl := evalInlineProg (perceusDropZero 8) initX64 prog
    let outRt  := evalRtProg (perceusDropZero 8) initX64 prog
    (outInl.rt.heap 0x1000 = none ∧ outRt.rt.heap 0x1000 = none) ∧
    (outInl.rt.heap 0x2000 = none ∧ outRt.rt.heap 0x2000 = none) ∧
    (outInl.rt.heap 0x3000 = some imm ∧ outRt.rt.heap 0x3000 = some imm) ∧
    (outInl.rt.freedAddrs = [0x2000, 0x1000] ∧ outRt.rt.freedAddrs = [0x2000, 0x1000]) ∧
    (outInl.rt.slowDropCount = 2 ∧ outRt.rt.slowDropCount = 2) ∧
    (outInl.rt.faulted = false ∧ outRt.rt.faulted = false) ∧
    (outInl.coldCallCount = 1) := by
  decide

end ZedVerify.InlineRcFastPathSound
