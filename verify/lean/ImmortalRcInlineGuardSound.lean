/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Memory Safety & Perceus RC Conservation of Inline `s1_rc_dup` / `s1_rc_drop`
  Fast-Paths Guarded Against NULL, Immortal Sentinel `S1_RC_IMMORTAL`, and
  Slow-Path Fallback Under `ZED_RT_STRICT` (`agy7a`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ImmortalRcInlineGuardSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c
        (`S1_RC_IMMORTAL`, `S1_STRICT_MAGIC`, `S1_STRICT_TOMBSTONE`,
         `S1_STRICT_EXIT_CODE`, `g_s1_rt_strict_nz`, `g_s1_slow_flags`,
         `s1_strict_audit_ptr`, `s1_rc_dup`, `s1_rc_dup_slow_mode`,
         `s1_rc_drop`, `s1_rc_drop_slow_mode`, `s1_rc_drop_iter`, `s1_rc_drop_zero_fast`)
    - zed/backend/x64_full/x64_cold_stubs.zed
        (`fast_emit_rc_dup_inline`, `fast_emit_rc_drop_inline`, `lower_call_fast`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    Part 1 — 64-Bit Machine Words, Perceus Sentinels, `SlowFlags` & x64 Guard Algebra
    Part 2 — Memory Store, `S1StrictHdr` Layout & `s1_strict_audit_ptr` Semantics
    Part 3 — Guarded Inline Fast-Path vs. `ZED_RT_STRICT` Slow-Path Operational Semantics
    Part 4 — Inductive State Invariants, Memory Safety & Exact Perceus RC Conservation
    Part 5 — Fast/Slow Semantic Equivalence, Multi-Step Traces & Zero-Leak Theorem
    Part 6 — Executable Negative-Control Counterexample Theorems (`¬ ...`)
    Part 7 — Kernel-Checked Boundary Witnesses (`decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ImmortalRcInlineGuardSound.lean
-/

namespace ZedVerify.ImmortalRcInlineGuardSound

/-! ============================================================================
    Part 1: 64-Bit Machine Words, Perceus Sentinels, `SlowFlags` & Guard Algebra
    ============================================================================ -/

/-- Perceus immortal reference-count sentinel (`S1_RC_IMMORTAL = UINT64_MAX = -1`). -/
def S1_RC_IMMORTAL : BitVec 64 := BitVec.ofInt 64 (-1)

/-- Perceus unique ownership reference count (`rc = 1`). -/
def S1_RC_UNIQUE : BitVec 64 := BitVec.ofNat 64 1

/-- Perceus zero reference count (`rc = 0`). -/
def S1_RC_ZERO : BitVec 64 := BitVec.ofNat 64 0

/-- Perceus unit increment/decrement step (`1`). -/
def S1_RC_STEP : BitVec 64 := BitVec.ofNat 64 1

/-- Signed 64-bit sign-bit threshold `2^63` (`0x8000000000000000`). -/
def S1_RC_HALF : Nat := 2 ^ 63

/-- Full 64-bit unsigned modulus `2^64`. -/
def WORD64_MOD : Nat := 2 ^ 64

/-- Byte displacement from payload pointer `p` to `S1RcHdr.rc` (`-sizeof(S1RcHdr) = -16`). -/
def S1_RC_HDR_DISP : Int := -16

/-- Hardened `ZED_RT_STRICT=1` live-header magic (`S1_STRICT_MAGIC = 0x5A45445254303031`). -/
def S1_STRICT_MAGIC : BitVec 64 := BitVec.ofNat 64 0x5A45445254303031

/-- Hardened `ZED_RT_STRICT=1` quarantine tombstone (`S1_STRICT_TOMBSTONE = 0xDEAD5A4544525400`). -/
def S1_STRICT_TOMBSTONE : BitVec 64 := BitVec.ofNat 64 0xDEAD5A4544525400

/-- Hardened `ZED_RT_STRICT=1` fail-closed exit code (`S1_STRICT_EXIT_CODE = 87`). -/
def S1_STRICT_EXIT_CODE : Nat := 87

/-- `S1_RC_IMMORTAL` unsigned value is `2^64 - 1`. -/
theorem rc_immortal_toNat : S1_RC_IMMORTAL.toNat = 2 ^ 64 - 1 := by decide

/-- `S1_RC_IMMORTAL` signed value is `-1`. -/
theorem rc_immortal_toInt : S1_RC_IMMORTAL.toInt = -1 := by decide

/-- `S1_RC_UNIQUE` unsigned value is `1`. -/
theorem rc_unique_toNat : S1_RC_UNIQUE.toNat = 1 := by decide

/-- `S1_RC_ZERO` unsigned value is `0`. -/
theorem rc_zero_toNat : S1_RC_ZERO.toNat = 0 := by decide

/-- `S1_RC_IMMORTAL + 1 = 0` in 64-bit two's-complement arithmetic. -/
theorem rc_immortal_add_one : S1_RC_IMMORTAL + S1_RC_STEP = 0 := by decide

/-- `S1_STRICT_MAGIC` and `S1_STRICT_TOMBSTONE` are distinct 64-bit sentinels. -/
theorem strict_magic_ne_tombstone : S1_STRICT_MAGIC ≠ S1_STRICT_TOMBSTONE := by decide

/-- `S1_RC_IMMORTAL ≠ S1_RC_ZERO` and `S1_RC_IMMORTAL ≠ S1_RC_UNIQUE`. -/
theorem rc_immortal_ne_zero : S1_RC_IMMORTAL ≠ S1_RC_ZERO := by decide

theorem rc_immortal_ne_unique : S1_RC_IMMORTAL ≠ S1_RC_UNIQUE := by decide

/-- Valid Perceus reference-count word invariant: either a non-negative 63-bit mortal
    count (`rc < 2^63`) or the immortal sentinel `S1_RC_IMMORTAL = 2^64 - 1`. -/
def ValidRcWord (rc : BitVec 64) : Prop :=
  rc.toNat < S1_RC_HALF ∨ rc = S1_RC_IMMORTAL

/-- Safe-to-duplicate reference-count word: either mortal with `rc + 1 < 2^63`
    (no overflow into the negative signed half) or `S1_RC_IMMORTAL`. -/
def SafeDupWord (rc : BitVec 64) : Prop :=
  rc.toNat + 1 < S1_RC_HALF ∨ rc = S1_RC_IMMORTAL

/-- Every `SafeDupWord` is a `ValidRcWord`. -/
theorem safeDupWord_implies_validRcWord {rc : BitVec 64} (h : SafeDupWord rc) :
    ValidRcWord rc := by
  rcases h with hlt | himm
  · exact Or.inl (by omega)
  · exact Or.inr himm

/-- 1-instruction x64 immortal dup guard (`add r10, 1; je done`):
    `rc + 1 = 0` in `BitVec 64` holds if and only if `rc = S1_RC_IMMORTAL`. -/
theorem add_one_eq_zero_iff_immortal (rc : BitVec 64) :
    rc + S1_RC_STEP = 0 ↔ rc = S1_RC_IMMORTAL := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 : (rc + S1_RC_STEP).toNat = 0 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, rc_step_toNat_eq] at h1
    have hlt := rc.isLt
    have himm : S1_RC_IMMORTAL.toNat = 2 ^ 64 - 1 := rc_immortal_toNat
    omega
  · intro h
    subst h
    exact rc_immortal_add_one
where
  rc_step_toNat_eq : S1_RC_STEP.toNat = 1 := by decide

/-- Exact unsigned increment arithmetic for mortal words below `2^63 - 1`. -/
theorem mortal_add_one_toNat {rc : BitVec 64} (h : rc.toNat + 1 < S1_RC_HALF) :
    (rc + S1_RC_STEP).toNat = rc.toNat + 1 := by
  have hstep : S1_RC_STEP.toNat = 1 := by decide
  rw [BitVec.toNat_add, hstep]
  have hmod : rc.toNat + 1 < 2 ^ 64 := by
    unfold S1_RC_HALF at h
    omega
  exact Nat.mod_eq_of_lt hmod

/-- Exact unsigned decrement arithmetic for mortal words with `rc ≥ 1`. -/
theorem mortal_sub_one_toNat {rc : BitVec 64} (hge : 1 ≤ rc.toNat) :
    (rc - S1_RC_STEP).toNat = rc.toNat - 1 := by
  have hstep : S1_RC_STEP.toNat = 1 := by decide
  have hlt := rc.isLt
  rw [BitVec.toNat_sub, hstep]
  omega

/-- x64 `cmp r10, 1` unsigned `jbe` predicate: `rc.toNat ≤ 1` iff `rc = 0 ∨ rc = 1`. -/
def dropColdBranch (rc : BitVec 64) : Bool :=
  rc.toNat ≤ 1

/-- x64 `cmp r10, 1` signed `jl` predicate: `rc.toInt < 1` (used after `jbe` falls through
    to skip `S1_RC_IMMORTAL = -1` in 1 compare). -/
def dropSignedLtOne (rc : BitVec 64) : Bool :=
  rc.toInt < 1

/-- `dropColdBranch rc = true` iff `rc = S1_RC_ZERO ∨ rc = S1_RC_UNIQUE`. -/
theorem dropColdBranch_true_iff (rc : BitVec 64) :
    dropColdBranch rc = true ↔ rc = S1_RC_ZERO ∨ rc = S1_RC_UNIQUE := by
  unfold dropColdBranch
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    by_cases h0 : rc.toNat = 0
    · left
      apply BitVec.eq_of_toNat_eq
      rw [h0, rc_zero_toNat]
    · right
      apply BitVec.eq_of_toNat_eq
      have h1 : rc.toNat = 1 := by omega
      rw [h1, rc_unique_toNat]
  · intro h
    rcases h with rfl | rfl <;> decide

/-- `S1_RC_IMMORTAL` does NOT take `jbe cold`, and DOES take `jl done`. -/
theorem immortal_drop_guard_classification :
    dropColdBranch S1_RC_IMMORTAL = false ∧ dropSignedLtOne S1_RC_IMMORTAL = true := by
  decide

/-- For any `ValidRcWord rc`, `dropColdBranch rc = false ∧ dropSignedLtOne rc = true`
    holds if and only if `rc = S1_RC_IMMORTAL`. -/
theorem valid_drop_immortal_branch_iff {rc : BitVec 64} (hv : ValidRcWord rc) :
    (dropColdBranch rc = false ∧ dropSignedLtOne rc = true) ↔ rc = S1_RC_IMMORTAL := by
  constructor
  · rintro ⟨hnc, hlt⟩
    rcases hv with hmortal | himm
    · unfold dropColdBranch at hnc
      unfold dropSignedLtOne at hlt
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hnc hlt
      have hge2 : 2 ≤ rc.toNat := by omega
      have htoInt : rc.toInt = (rc.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        unfold S1_RC_HALF at hmortal
        have hcond : 2 * rc.toNat < 2 ^ 64 := by omega
        simp [hcond]
      omega
    · exact himm
  · intro h
    subst h
    exact immortal_drop_guard_classification

/-- For any `ValidRcWord rc`, if both `jbe cold` and `jl done` are NOT taken,
    then `2 ≤ rc.toNat < S1_RC_HALF` (strictly shared mortal object). -/
theorem valid_drop_shared_fast_bounds {rc : BitVec 64} (hv : ValidRcWord rc)
    (hnc : dropColdBranch rc = false) (hns : dropSignedLtOne rc = false) :
    2 ≤ rc.toNat ∧ rc.toNat < S1_RC_HALF := by
  rcases hv with hmortal | himm
  · unfold dropColdBranch at hnc
    simp only [decide_eq_false_iff_not] at hnc
    exact ⟨by omega, hmortal⟩
  · subst himm
    have ⟨_, htrue⟩ := immortal_drop_guard_classification
    rw [htrue] at hns
    cases hns

/-- Complete 3-way partition of `ValidRcWord` under `cmp rc, 1; jbe cold; jl done`:
    1. `rc = 0 ∨ rc = 1` → cold slow-path (`dropColdBranch = true`)
    2. `rc = S1_RC_IMMORTAL` → immortal skip (`dropColdBranch = false ∧ dropSignedLtOne = true`)
    3. `2 ≤ rc.toNat < 2^63` → shared mortal inline decrement (`dropColdBranch = false ∧ dropSignedLtOne = false`). -/
theorem valid_rc_drop_three_way_partition {rc : BitVec 64} (hv : ValidRcWord rc) :
    (dropColdBranch rc = true ∧ (rc = S1_RC_ZERO ∨ rc = S1_RC_UNIQUE)) ∨
    (dropColdBranch rc = false ∧ dropSignedLtOne rc = true ∧ rc = S1_RC_IMMORTAL) ∨
    (dropColdBranch rc = false ∧ dropSignedLtOne rc = false ∧ 2 ≤ rc.toNat ∧ rc.toNat < S1_RC_HALF) := by
  cases hcb : dropColdBranch rc
  · cases hsl : dropSignedLtOne rc
    · right; right
      have hb := valid_drop_shared_fast_bounds hv hcb hsl
      exact ⟨rfl, rfl, hb.1, hb.2⟩
    · right; left
      have hi := (valid_drop_immortal_branch_iff hv).mp ⟨hcb, hsl⟩
      exact ⟨rfl, rfl, hi⟩
  · left
    exact ⟨rfl, (dropColdBranch_true_iff rc).mp hcb⟩

/-- Runtime slow-mode flag register mirroring `g_s1_rt_strict_nz` and `g_s1_slow_flags`
    in `zed/selfhost/stage1_driver/rt_shim.c` (lines 238–246, 1010, 1678). -/
structure SlowFlags where
  strictBit         : Bool
  verifyLiveZeroBit : Bool
  traceBit          : Bool
  deriving DecidableEq, Repr

/-- Default fast-mode flags (`ZED_RT_STRICT=0`, no slow hooks). -/
def SlowFlags.fast : SlowFlags :=
  { strictBit := false, verifyLiveZeroBit := false, traceBit := false }

/-- Hardened `ZED_RT_STRICT=1` audit flags (`ZED_RT_STRICT=1`, `ZED_S1_VERIFY_LIVE_ZERO=1`). -/
def SlowFlags.strict : SlowFlags :=
  { strictBit := true, verifyLiveZeroBit := true, traceBit := false }

/-- `s1_rc_dup` slow-path guard (`g_s1_rt_strict_nz != 0u`). -/
def SlowFlags.dupSlowGuard (f : SlowFlags) : Bool :=
  f.strictBit

/-- `s1_rc_drop` slow-path guard (`g_s1_slow_flags != 0u`). -/
def SlowFlags.dropSlowGuard (f : SlowFlags) : Bool :=
  f.strictBit || f.verifyLiveZeroBit || f.traceBit

/-- Whenever `ZED_RT_STRICT=1`, both `dupSlowGuard` and `dropSlowGuard` are active. -/
theorem strict_activates_both_slow_guards (f : SlowFlags) (hs : f.strictBit = true) :
    f.dupSlowGuard = true ∧ f.dropSlowGuard = true := by
  simp [SlowFlags.dupSlowGuard, SlowFlags.dropSlowGuard, hs]

/-- Under `SlowFlags.fast`, both slow-path guards are inactive (inline fast-paths run). -/
theorem fast_flags_disable_slow_guards :
    SlowFlags.fast.dupSlowGuard = false ∧ SlowFlags.fast.dropSlowGuard = false := by
  decide

/-! ============================================================================
    Part 2: Memory Store, `S1StrictHdr` Layout & `s1_strict_audit_ptr` Semantics
    ============================================================================ -/

/-- Perceus object kind tag (`S1RcHdr` kind field; `0..7` valid, `≥ 8` corrupt). -/
inductive ObjKind where
  | kBox
  | kPair
  | kStr
  | kArr
  | kMap
  | kSet
  | kBytes
  | kBoxBig
  | kCorrupt (raw : Nat)
  deriving DecidableEq, Repr

/-- Returns `true` iff the kind tag is within `0 .. S1_KIND_BOX_BIG`. -/
def ObjKind.isValid : ObjKind → Bool
  | .kCorrupt _ => false
  | _ => true

/-- Maximum valid `aux` tag for `S1_KIND_STR` (`S1_AUX_RAT = 2`). -/
def S1_AUX_RAT : Nat := 2

/-- Maximum valid `aux` tag for `S1_KIND_PAIR` (`S1_PAIR_TAG_NOTIN = 5`). -/
def S1_PAIR_TAG_NOTIN : Nat := 5

/-- Validates the `aux` metadata field against `kind` (mirrors `s1_strict_audit_ptr`
    lines 287–294 of `rt_shim.c`). -/
def auxValidForKind (k : ObjKind) (aux : Nat) : Bool :=
  match k with
  | .kStr  => aux ≤ S1_AUX_RAT
  | .kPair => aux ≤ S1_PAIR_TAG_NOTIN
  | .kCorrupt _ => false
  | _ => true

/-- Lifecycle state of a heap slot in the Perceus runtime. -/
inductive SlotState where
  | live           -- active mortal heap object (`1 ≤ rc < 2^63`)
  | freed          -- deallocated mortal object (normal mode / slab freelist)
  | quarantined    -- deallocated mortal object quarantined with `S1_STRICT_TOMBSTONE`
  | immortalStatic -- static `.rodata` / cached constant object (`rc = S1_RC_IMMORTAL`)
  deriving DecidableEq, Repr

/-- A single Perceus heap slot combining `S1StrictHdr` (`magic`), `S1RcHdr` (`rc`, `kind`, `aux`),
    lifecycle `state`, and exact ghost RC accounting (`dups`, `drops`). -/
structure HeapSlot where
  rc    : BitVec 64
  kind  : ObjKind
  aux   : Nat
  magic : BitVec 64
  state : SlotState
  dups  : Nat
  drops : Nat
  deriving DecidableEq, Repr

/-- Freshly allocated mortal heap slot (`rc = 1`, `magic = S1_STRICT_MAGIC`, `dups = 0`, `drops = 0`). -/
def HeapSlot.freshMortal (k : ObjKind) (aux : Nat) : HeapSlot :=
  { rc    := S1_RC_UNIQUE
    kind  := k
    aux   := aux
    magic := S1_STRICT_MAGIC
    state := .live
    dups  := 0
    drops := 0 }

/-- Static immortal `.rodata` / cached-constant slot (`rc = S1_RC_IMMORTAL`). -/
def HeapSlot.freshImmortal (k : ObjKind) : HeapSlot :=
  { rc    := S1_RC_IMMORTAL
    kind  := k
    aux   := 0
    magic := S1_STRICT_MAGIC
    state := .immortalStatic
    dups  := 0
    drops := 0 }

/-- Runtime pointer value: `NULL`, a valid heap slot address `a`, or an invalid/non-heap
    pointer (unaligned, below `0x10000`, non-canonical, or tagged BigInt). -/
inductive PtrVal where
  | null
  | heap (addr : Nat)
  | invalid (raw : BitVec 64)
  deriving DecidableEq, Repr

/-- Returns `1` iff `v = .heap a`, else `0` (for exact reference counting over register files). -/
def PtrVal.refWeight (a : Nat) : PtrVal → Nat
  | .heap b => if b == a then 1 else 0
  | _ => 0

/-- Exact count of references to heap slot `a` in a register file `regs`. -/
def refsInRegs (regs : List PtrVal) (a : Nat) : Nat :=
  regs.foldl (fun acc v => acc + v.refWeight a) 0

/-- Failure reasons reported by `s1_strict_audit_ptr` (exiting with `S1_STRICT_EXIT_CODE = 87`). -/
inductive StrictTrapReason where
  | invalidPtr
  | unmappedAddr
  | corruptImmortalKind
  | tombstoneUaf
  | corruptMagic
  | zeroRcUaf
  | badStrAux
  | badPairAux
  | nullDerefFault
  deriving DecidableEq, Repr

/-- Exact formal model of `s1_strict_audit_ptr(p_i64, ctx)` in `rt_shim.c` (lines 263–295). -/
def strictAuditPtr (mem : List HeapSlot) (p : PtrVal) : Except StrictTrapReason Unit :=
  match p with
  | .null => .ok ()
  | .invalid _ => .error .invalidPtr
  | .heap a =>
    match mem[a]? with
    | none => .error .unmappedAddr
    | some s =>
      if s.rc == S1_RC_IMMORTAL then
        if s.kind.isValid then .ok ()
        else .error .corruptImmortalKind
      else if s.magic == S1_STRICT_TOMBSTONE then
        .error .tombstoneUaf
      else if s.magic != S1_STRICT_MAGIC then
        .error .corruptMagic
      else if s.rc == S1_RC_ZERO then
        .error .zeroRcUaf
      else
        match s.kind with
        | .kStr =>
          if s.aux ≤ S1_AUX_RAT then .ok () else .error .badStrAux
        | .kPair =>
          if s.aux ≤ S1_PAIR_TAG_NOTIN then .ok () else .error .badPairAux
        | .kCorrupt _ => .error .corruptImmortalKind
        | _ => .ok ()

/-- `s1_strict_audit_ptr` always accepts `NULL`. -/
theorem strictAuditPtr_null (mem : List HeapSlot) :
    strictAuditPtr mem .null = .ok () := rfl

/-- `s1_strict_audit_ptr` always traps on non-heap/invalid pointers. -/
theorem strictAuditPtr_invalid (mem : List HeapSlot) (raw : BitVec 64) :
    strictAuditPtr mem (.invalid raw) = .error .invalidPtr := rfl

/-- `s1_strict_audit_ptr` traps on unmapped heap addresses. -/
theorem strictAuditPtr_unmapped (mem : List HeapSlot) (a : Nat) (h : mem[a]? = none) :
    strictAuditPtr mem (.heap a) = .error .unmappedAddr := by
  simp [strictAuditPtr, h]

/-- `s1_strict_audit_ptr` accepts a valid immortal object regardless of `magic`. -/
theorem strictAuditPtr_immortal_ok {mem : List HeapSlot} {a : Nat} {s : HeapSlot}
    (hget : mem[a]? = some s) (hrc : s.rc = S1_RC_IMMORTAL) (hk : s.kind.isValid = true) :
    strictAuditPtr mem (.heap a) = .ok () := by
  simp [strictAuditPtr, hget, hrc, hk]

/-- `s1_strict_audit_ptr` traps on a quarantined tombstone object (`tombstoneUaf`). -/
theorem strictAuditPtr_quarantined_traps {mem : List HeapSlot} {a : Nat} {s : HeapSlot}
    (hget : mem[a]? = some s) (hne : s.rc ≠ S1_RC_IMMORTAL)
    (htomb : s.magic = S1_STRICT_TOMBSTONE) :
    strictAuditPtr mem (.heap a) = .error .tombstoneUaf := by
  have hbeq : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hne
  simp [strictAuditPtr, hget, hbeq, htomb]

/-- `s1_strict_audit_ptr` traps on a zero-RC mortal object (`zeroRcUaf`). -/
theorem strictAuditPtr_zero_rc_traps {mem : List HeapSlot} {a : Nat} {s : HeapSlot}
    (hget : mem[a]? = some s) (hmag : s.magic = S1_STRICT_MAGIC) (hrc : s.rc = S1_RC_ZERO) :
    strictAuditPtr mem (.heap a) = .error .zeroRcUaf := by
  have h1 : (S1_RC_ZERO == S1_RC_IMMORTAL) = false := by decide
  have h2 : (S1_STRICT_MAGIC == S1_STRICT_TOMBSTONE) = false := by decide
  simp [strictAuditPtr, hget, hrc, hmag, h1, h2]

/-- `s1_strict_audit_ptr` accepts any well-formed live mortal object. -/
theorem strictAuditPtr_live_mortal_ok {mem : List HeapSlot} {a : Nat} {s : HeapSlot}
    (hget : mem[a]? = some s)
    (hrcPos : 1 ≤ s.rc.toNat) (hrcLt : s.rc.toNat < S1_RC_HALF)
    (hmag : s.magic = S1_STRICT_MAGIC)
    (hk : s.kind.isValid = true) (haux : auxValidForKind s.kind s.aux = true) :
    strictAuditPtr mem (.heap a) = .ok () := by
  have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
    intro heq
    rw [heq, rc_immortal_toNat] at hrcLt
    unfold S1_RC_HALF at hrcLt
    omega
  have hneZero : s.rc ≠ S1_RC_ZERO := by
    intro heq
    rw [heq, rc_zero_toNat] at hrcPos
    omega
  have h1 : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
  have h2 : (S1_STRICT_MAGIC == S1_STRICT_TOMBSTONE) = false := by decide
  have h3 : (s.rc == S1_RC_ZERO) = false := beq_false_of_ne hneZero
  simp only [strictAuditPtr, hget, h1, hmag, h2, bne_self_eq_false, h3, Bool.false_eq_true, ↓reduceIte]
  cases hks : s.kind with
  | kStr =>
    simp [auxValidForKind, hks] at haux
    simp [haux]
  | kPair =>
    simp [auxValidForKind, hks] at haux
    simp [haux]
  | kCorrupt raw =>
    simp [ObjKind.isValid, hks] at hk
  | _ => rfl

/-! ============================================================================
    Part 3: Guarded Inline Fast-Path vs. `ZED_RT_STRICT` Slow-Path Semantics
    ============================================================================ -/

/-- Count of currently live mortal objects in `mem` (mirrors `g_s1_live_objs`). -/
def countLive (mem : List HeapSlot) : Nat :=
  mem.foldl (fun acc s => if s.state == .live then acc + 1 else acc) 0

/-- Complete Perceus runtime & inline-guard machine state. -/
structure MachineState where
  mem             : List HeapSlot
  regs            : List PtrVal
  flags           : SlowFlags
  liveCount       : Nat
  quarantineCount : Nat
  slabCount       : Nat
  auditCount      : Nat
  slowPathHits    : Nat
  fastPathHits    : Nat
  trapped         : Option StrictTrapReason
  deriving DecidableEq, Repr

/-- Initial empty machine state parameterized by runtime `SlowFlags`. -/
def MachineState.init (flags : SlowFlags) : MachineState :=
  { mem             := []
    regs            := []
    flags           := flags
    liveCount       := 0
    quarantineCount := 0
    slabCount       := 0
    auditCount      := 0
    slowPathHits    := 0
    fastPathHits    := 0
    trapped         := none }

/-- Deallocates a uniquely-owned mortal slot (`rc` reaches `0`):
    - Under `ZED_RT_STRICT=1` (`flags.strictBit = true`): bypasses all size-class slabs,
      writes `S1_STRICT_TOMBSTONE` into `S1StrictHdr.magic`, sets `state := .quarantined`,
      and increments `quarantineCount`.
    - Under normal mode (`flags.strictBit = false`): marks `state := .freed` and recycles
      into the size-class slab freelist (`slabCount + 1`). -/
def deallocZeroSlot (st : MachineState) (a : Nat) (s : HeapSlot) : MachineState :=
  if st.flags.strictBit then
    let s' : HeapSlot :=
      { s with rc := S1_RC_ZERO, magic := S1_STRICT_TOMBSTONE, state := .quarantined, drops := s.drops + 1 }
    { st with
      mem := st.mem.set a s'
      liveCount := st.liveCount - 1
      quarantineCount := st.quarantineCount + 1 }
  else
    let s' : HeapSlot :=
      { s with rc := S1_RC_ZERO, state := .freed, drops := s.drops + 1 }
    { st with
      mem := st.mem.set a s'
      liveCount := st.liveCount - 1
      slabCount := st.slabCount + 1 }

/-- Exact operational semantics of `s1_rc_dup_slow_mode(p)` in `rt_shim.c` (lines 1001–1006). -/
def execDupSlowMode (st : MachineState) (p : PtrVal) : MachineState :=
  if st.trapped.isSome then st
  else
    match p with
    | .null => st
    | _ =>
      let st1 := { st with slowPathHits := st.slowPathHits + 1 }
      let st2 :=
        if st1.flags.strictBit then
          match strictAuditPtr st1.mem p with
          | .error reason => { st1 with auditCount := st1.auditCount + 1, trapped := some reason }
          | .ok () => { st1 with auditCount := st1.auditCount + 1 }
        else st1
      if st2.trapped.isSome then st2
      else
        match p with
        | .heap a =>
          match st2.mem[a]? with
          | none => { st2 with trapped := some .unmappedAddr }
          | some s =>
            if s.rc == S1_RC_IMMORTAL then st2
            else
              let s' := { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 }
              { st2 with mem := st2.mem.set a s' }
        | _ => { st2 with trapped := some .invalidPtr }

/-- Exact operational semantics of guarded inline `s1_rc_dup(p)`:
    1. NULL guard: `test rp, rp; je done`
    2. Slow-mode guard: `g_s1_rt_strict_nz != 0` → `execDupSlowMode`
    3. Immortal guard: `add r10, 1; je done` (skips store iff `rc + 1 == 0`, i.e., `S1_RC_IMMORTAL`)
    4. Mortal fast-path: writes `rc + 1` back to `[rp - 16]` and increments `fastPathHits`. -/
def execDupFastGuarded (st : MachineState) (p : PtrVal) : MachineState :=
  if st.trapped.isSome then st
  else
    match p with
    | .null => st
    | _ =>
      if st.flags.dupSlowGuard then
        execDupSlowMode st p
      else
        match p with
        | .heap a =>
          match st.mem[a]? with
          | none => { st with trapped := some .unmappedAddr }
          | some s =>
            let nextRc := s.rc + S1_RC_STEP
            if nextRc == S1_RC_ZERO then
              { st with fastPathHits := st.fastPathHits + 1 }
            else
              let s' := { s with rc := nextRc, dups := s.dups + 1 }
              { st with mem := st.mem.set a s', fastPathHits := st.fastPathHits + 1 }
        | _ => { st with trapped := some .invalidPtr }

/-- Exact operational semantics of `s1_rc_drop_slow_mode(p)` in `rt_shim.c` (lines 1667–1674). -/
def execDropSlowMode (st : MachineState) (p : PtrVal) : MachineState :=
  if st.trapped.isSome then st
  else
    match p with
    | .null => st
    | _ =>
      let st1 := { st with slowPathHits := st.slowPathHits + 1 }
      let st2 :=
        if st1.flags.strictBit then
          match strictAuditPtr st1.mem p with
          | .error reason => { st1 with auditCount := st1.auditCount + 1, trapped := some reason }
          | .ok () => { st1 with auditCount := st1.auditCount + 1 }
        else st1
      if st2.trapped.isSome then st2
      else
        match p with
        | .heap a =>
          match st2.mem[a]? with
          | none => { st2 with trapped := some .unmappedAddr }
          | some s =>
            if s.rc == S1_RC_IMMORTAL then st2
            else if s.rc == S1_RC_UNIQUE then
              deallocZeroSlot st2 a s
            else if s.rc == S1_RC_ZERO then
              { st2 with trapped := some .zeroRcUaf }
            else
              let s' := { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
              { st2 with mem := st2.mem.set a s' }
        | _ => { st2 with trapped := some .invalidPtr }

/-- Exact operational semantics of guarded inline `s1_rc_drop(p)`:
    1. NULL guard: `test rp, rp; je done`
    2. Slow-mode guard: `g_s1_slow_flags != 0` → `execDropSlowMode`
    3. Load `rc` from `[rp - 16]` and execute `cmp r10, 1; jbe cold; jl done`:
       - `dropColdBranch rc` (`rc ≤ 1`): cold stub calls `execDropSlowMode`
       - `dropSignedLtOne rc` (`rc.toInt < 1`, i.e., `S1_RC_IMMORTAL` under `ValidRcWord`): skip
       - otherwise (`2 ≤ rc < 2^63`): inline `sub r10, 1; store` and increment `fastPathHits`. -/
def execDropFastGuarded (st : MachineState) (p : PtrVal) : MachineState :=
  if st.trapped.isSome then st
  else
    match p with
    | .null => st
    | _ =>
      if st.flags.dropSlowGuard then
        execDropSlowMode st p
      else
        match p with
        | .heap a =>
          match st.mem[a]? with
          | none => { st with trapped := some .unmappedAddr }
          | some s =>
            if dropColdBranch s.rc then
              execDropSlowMode st p
            else if dropSignedLtOne s.rc then
              { st with fastPathHits := st.fastPathHits + 1 }
            else
              let s' := { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
              { st with mem := st.mem.set a s', fastPathHits := st.fastPathHits + 1 }
        | _ => { st with trapped := some .invalidPtr }


/-! ============================================================================
    Part 4: Inductive State Invariants, Memory Safety & Perceus RC Conservation
    ============================================================================ -/

/-! ### 4.1 Auxiliary List & Exact Reference-Counting Accounting Lemmas -/

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

/-- `refsInRegs` on empty register file is `0`. -/
theorem refsInRegs_nil (a : Nat) : refsInRegs [] a = 0 := rfl

/-- `refsInRegs` unfolds cleanly on `v :: vs`. -/
theorem refsInRegs_cons (v : PtrVal) (vs : List PtrVal) (a : Nat) :
    refsInRegs (v :: vs) a = v.refWeight a + refsInRegs vs a := by
  unfold refsInRegs
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (PtrVal.refWeight a) vs (v.refWeight a)

/-- `refsInRegs` is additive over list append. -/
theorem refsInRegs_append (xs ys : List PtrVal) (a : Nat) :
    refsInRegs (xs ++ ys) a = refsInRegs xs a + refsInRegs ys a := by
  induction xs with
  | nil => simp [refsInRegs_nil]
  | cons x xs ih =>
    simp only [List.cons_append, refsInRegs_cons, ih]
    omega

/-- `refsInRegs` after pushing a single handle `v` onto `regs`. -/
theorem refsInRegs_snoc (regs : List PtrVal) (v : PtrVal) (a : Nat) :
    refsInRegs (regs ++ [v]) a = refsInRegs regs a + v.refWeight a := by
  rw [refsInRegs_append, refsInRegs_cons, refsInRegs_nil]
  omega

/-- `refsInRegs` after erasing register slot `idx` with value `v` decreases by `v.refWeight a`. -/
theorem refsInRegs_eraseIdx (regs : List PtrVal) (idx : Nat) (v : PtrVal) (a : Nat)
    (hget : regs[idx]? = some v) :
    refsInRegs (regs.eraseIdx idx) a + v.refWeight a = refsInRegs regs a := by
  induction regs generalizing idx with
  | nil => simp at hget
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.eraseIdx_cons_zero, refsInRegs_cons]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.eraseIdx_cons_succ, refsInRegs_cons]
      have hrec := ih k hget
      omega

/-- Any heap handle `.heap a` present at `regs[idx]?` contributes at least `1` to `refsInRegs`. -/
theorem refsInRegs_pos_of_getElem? {regs : List PtrVal} {idx a : Nat}
    (hget : regs[idx]? = some (.heap a)) :
    1 ≤ refsInRegs regs a := by
  have h := refsInRegs_eraseIdx regs idx (.heap a) a hget
  simp only [PtrVal.refWeight, beq_self_eq_true, ↓reduceIte] at h
  omega

/-- `refsInRegs regs a = 0` iff no element of `regs` equals `.heap a`. -/
theorem refsInRegs_eq_zero_iff (regs : List PtrVal) (a : Nat) :
    refsInRegs regs a = 0 ↔ ∀ v ∈ regs, v ≠ .heap a := by
  induction regs with
  | nil => simp [refsInRegs_nil]
  | cons x xs ih =>
    rw [refsInRegs_cons]
    constructor
    · intro h0 v hv
      have hx0 : x.refWeight a = 0 := by omega
      have hxs0 : refsInRegs xs a = 0 := by omega
      rcases List.mem_cons.mp hv with rfl | hmem
      · intro heq
        subst heq
        simp [PtrVal.refWeight] at hx0
      · exact (ih.mp hxs0) v hmem
    · intro hall
      have hne : x ≠ .heap a := hall x List.mem_cons_self
      have hx0 : x.refWeight a = 0 := by
        cases x with
        | null => rfl
        | invalid _ => rfl
        | heap b =>
          have hba : b ≠ a := fun h => hne (congrArg PtrVal.heap h)
          simp [PtrVal.refWeight, beq_false_of_ne hba]
      have hxs0 : refsInRegs xs a = 0 := ih.mpr (fun v hv => hall v (List.mem_cons_of_mem x hv))
      omega

/-- Every element in `regs.eraseIdx idx` was already in `regs`. -/
theorem mem_of_mem_eraseIdx {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : x ∈ xs.eraseIdx idx) : x ∈ xs := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons y ys ih =>
    cases idx with
    | zero =>
      simp only [List.eraseIdx_cons_zero] at h
      exact List.mem_cons_of_mem y h
    | succ k =>
      simp only [List.eraseIdx_cons_succ, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih hmem)

/-- `countLive` on empty heap is `0`. -/
theorem countLive_nil : countLive [] = 0 := rfl

/-- `countLive` unfolds cleanly on `s :: ss`. -/
theorem countLive_cons (s : HeapSlot) (ss : List HeapSlot) :
    countLive (s :: ss) = (if s.state == .live then 1 else 0) + countLive ss := by
  unfold countLive
  simp only [List.foldl_cons, Nat.zero_add]
  have h := foldl_add_shift (fun x : HeapSlot => if x.state == .live then 1 else 0) ss
      (if s.state == .live then 1 else 0)
  have hstep : ∀ (xs : List HeapSlot) (init : Nat),
      xs.foldl (fun acc x => if x.state == .live then acc + 1 else acc) init =
      xs.foldl (fun acc x => acc + if x.state == .live then 1 else 0) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons y ys ihy =>
      intro init
      simp only [List.foldl_cons]
      by_cases hy : y.state == .live
      · simp only [hy, ↓reduceIte]; exact ihy (init + 1)
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ihy init
  rw [hstep ss (if s.state == .live then 1 else 0), h, ← hstep ss 0]

/-- `countLive` is additive over list append. -/
theorem countLive_append (xs ys : List HeapSlot) :
    countLive (xs ++ ys) = countLive xs + countLive ys := by
  induction xs with
  | nil => simp [countLive_nil]
  | cons x xs ih =>
    simp only [List.cons_append, countLive_cons, ih]
    omega

/-- `countLive` after appending one slot `s`. -/
theorem countLive_snoc (mem : List HeapSlot) (s : HeapSlot) :
    countLive (mem ++ [s]) = countLive mem + (if s.state == .live then 1 else 0) := by
  rw [countLive_append, countLive_cons, countLive_nil]
  omega

/-- Updating a slot without changing whether `state == .live` preserves `countLive`. -/
theorem countLive_set_same_live (mem : List HeapSlot) (a : Nat) (s s' : HeapSlot)
    (hget : mem[a]? = some s)
    (hsame : (s'.state == .live) = (s.state == .live)) :
    countLive (mem.set a s') = countLive mem := by
  induction mem generalizing a with
  | nil => simp at hget
  | cons x xs ih =>
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero, countLive_cons, hsame]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, countLive_cons, ih k hget]

/-- Transitioning a `.live` slot to a non-live state (`.freed` or `.quarantined`)
    decrements `countLive` by exactly `1`. -/
theorem countLive_set_live_to_dead (mem : List HeapSlot) (a : Nat) (s s' : HeapSlot)
    (hget : mem[a]? = some s)
    (hlive : s.state = .live) (hdead : s'.state ≠ .live) :
    countLive (mem.set a s') + 1 = countLive mem := by
  have hbeqDead : (s'.state == .live) = false := beq_false_of_ne hdead
  induction mem generalizing a with
  | nil => simp at hget
  | cons x xs ih =>
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero, countLive_cons, hlive, hbeqDead,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, countLive_cons]
      have hrec := ih k hget
      omega

/-- `countLive mem = 0` iff no slot in `mem` has `state = .live`. -/
theorem countLive_eq_zero_iff (mem : List HeapSlot) :
    countLive mem = 0 ↔ ∀ (a : Nat) (s : HeapSlot), mem[a]? = some s → s.state ≠ .live := by
  induction mem with
  | nil =>
    simp [countLive_nil]
  | cons x xs ih =>
    rw [countLive_cons]
    constructor
    · intro h0 a s hget
      have hxNotLive : x.state ≠ .live := by
        intro hxl
        simp [hxl] at h0
      have hxs0 : countLive xs = 0 := by
        have hx0 : (if x.state == .live then 1 else 0) = 0 := by
          simp [beq_false_of_ne hxNotLive]
        omega
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact hxNotLive
      | succ k =>
        simp only [List.getElem?_cons_succ] at hget
        exact ih.mp hxs0 k s hget
    · intro hall
      have hxNotLive : x.state ≠ .live := hall 0 x (by simp)
      have hx0 : (if x.state == .live then 1 else 0) = 0 := by
        simp [beq_false_of_ne hxNotLive]
      have hxs0 : countLive xs = 0 :=
        ih.mpr (fun k s hget => hall (k + 1) s (by simp [hget]))
      omega

/-! ### 4.2 Per-Slot & Global Machine State Invariants (`MemSafeInv`) -/

/-- Per-slot Perceus well-formedness invariant enforcing exact header magic, kind/aux validity,
    `ValidRcWord` bounds, and exact local RC accounting (`rc + drops = 1 + dups`). -/
def SlotWf (s : HeapSlot) : Prop :=
  match s.state with
  | .immortalStatic =>
    s.rc = S1_RC_IMMORTAL ∧
    s.kind.isValid = true ∧
    s.dups = 0 ∧
    s.drops = 0
  | .live =>
    1 ≤ s.rc.toNat ∧
    s.rc.toNat < S1_RC_HALF ∧
    s.magic = S1_STRICT_MAGIC ∧
    s.kind.isValid = true ∧
    auxValidForKind s.kind s.aux = true ∧
    s.rc.toNat + s.drops = 1 + s.dups
  | .freed =>
    s.rc = S1_RC_ZERO ∧
    s.drops = 1 + s.dups
  | .quarantined =>
    s.rc = S1_RC_ZERO ∧
    s.magic = S1_STRICT_TOMBSTONE ∧
    s.drops = 1 + s.dups

/-- Every well-formed slot carries a `ValidRcWord`. -/
theorem slotWf_implies_validRcWord {s : HeapSlot} (hwf : SlotWf s) :
    ValidRcWord s.rc := by
  cases hs : s.state with
  | immortalStatic =>
    simp [SlotWf, hs] at hwf
    exact Or.inr hwf.1
  | live =>
    simp [SlotWf, hs] at hwf
    exact Or.inl hwf.2.1
  | freed =>
    simp [SlotWf, hs] at hwf
    left
    rw [hwf.1, rc_zero_toNat]
    unfold S1_RC_HALF
    omega
  | quarantined =>
    simp [SlotWf, hs] at hwf
    left
    rw [hwf.1, rc_zero_toNat]
    unfold S1_RC_HALF
    omega

/-- Any well-formed `.live` or `.immortalStatic` slot passes `s1_strict_audit_ptr` with `.ok ()`. -/
theorem slotWf_live_or_immortal_audit_ok {mem : List HeapSlot} {a : Nat} {s : HeapSlot}
    (hget : mem[a]? = some s) (hwf : SlotWf s)
    (hactive : s.state = .live ∨ s.state = .immortalStatic) :
    strictAuditPtr mem (.heap a) = .ok () := by
  rcases hactive with hlive | himm
  · simp [SlotWf, hlive] at hwf
    exact strictAuditPtr_live_mortal_ok hget hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2.1 hwf.2.2.2.2.1
  · simp [SlotWf, himm] at hwf
    exact strictAuditPtr_immortal_ok hget hwf.1 hwf.2.1

/-- No-dangling-pointers invariant: every register holds either `.null` or an in-bounds
    `.heap a` pointing to a `.live` or `.immortalStatic` slot (never `.freed`, `.quarantined`,
    or `.invalid`). -/
def NoDangling (mem : List HeapSlot) (regs : List PtrVal) : Prop :=
  ∀ v ∈ regs,
    match v with
    | .null => True
    | .invalid _ => False
    | .heap a => ∃ s, mem[a]? = some s ∧ (s.state = .live ∨ s.state = .immortalStatic)

/-- Exact global Perceus reference-count conservation:
    - For every `.live` slot `a`, `refsInRegs regs a = s.rc.toNat`.
    - For every `.freed` or `.quarantined` slot `a`, `refsInRegs regs a = 0`. -/
def GlobalRcConserved (mem : List HeapSlot) (regs : List PtrVal) : Prop :=
  ∀ (a : Nat) (s : HeapSlot), mem[a]? = some s →
    match s.state with
    | .live => refsInRegs regs a = s.rc.toNat
    | .freed => refsInRegs regs a = 0
    | .quarantined => refsInRegs regs a = 0
    | .immortalStatic => True

/-- Complete 6-part inductive memory-safety & RC-conservation invariant for `MachineState`. -/
structure MemSafeInv (st : MachineState) : Prop where
  noTrap      : st.trapped = none
  slotsWf     : ∀ (a : Nat) (s : HeapSlot), st.mem[a]? = some s → SlotWf s
  noDangling  : NoDangling st.mem st.regs
  rcConserved : GlobalRcConserved st.mem st.regs
  liveExact   : st.liveCount = countLive st.mem
  strictSlab  : st.flags.strictBit = true → st.slabCount = 0

/-- Initial empty machine state satisfies `MemSafeInv` for ANY `SlowFlags` configuration. -/
theorem init_MemSafeInv (flags : SlowFlags) : MemSafeInv (MachineState.init flags) where
  noTrap := rfl
  slotsWf := by intro a s h; simp [MachineState.init] at h
  noDangling := by intro v hv; simp [MachineState.init] at hv
  rcConserved := by intro a s h; simp [MachineState.init] at h
  liveExact := rfl
  strictSlab := by intro _; rfl

/-- Under `MemSafeInv`, any register value `p` at `st.regs[idx]? = some p` passes `strictAuditPtr`. -/
theorem memSafeInv_reg_audit_ok {st : MachineState} {idx : Nat} {p : PtrVal}
    (hinv : MemSafeInv st) (hreg : st.regs[idx]? = some p) :
    strictAuditPtr st.mem p = .ok () := by
  have hmem : p ∈ st.regs := List.mem_of_getElem? hreg
  have hnd := hinv.noDangling p hmem
  cases p with
  | null => rfl
  | invalid _ => exact False.elim hnd
  | heap a =>
    rcases hnd with ⟨s, hget, hactive⟩
    exact slotWf_live_or_immortal_audit_ok hget (hinv.slotsWf a s hget) hactive

/-! ### 4.3 Register-Paired Machine Steps & Guarded Safety Theorems -/

/-- Allocates a fresh mortal heap object and pushes its owned `.heap addr` handle onto `regs`. -/
def stepAllocMortal (st : MachineState) (k : ObjKind) (aux : Nat) : MachineState :=
  if st.trapped.isSome then st
  else
    let addr := st.mem.length
    { st with
      mem := st.mem ++ [HeapSlot.freshMortal k aux]
      regs := st.regs ++ [.heap addr]
      liveCount := st.liveCount + 1 }

/-- Allocates a static immortal `.rodata` object (`S1_RC_IMMORTAL`) and pushes its handle onto `regs`. -/
def stepAllocImmortal (st : MachineState) (k : ObjKind) : MachineState :=
  if st.trapped.isSome then st
  else
    let addr := st.mem.length
    { st with
      mem := st.mem ++ [HeapSlot.freshImmortal k]
      regs := st.regs ++ [.heap addr] }

/-- Loads a `NULL` pointer into a new register slot (no heap allocation, no RC change). -/
def stepLoadNull (st : MachineState) : MachineState :=
  if st.trapped.isSome then st
  else { st with regs := st.regs ++ [.null] }

/-- Duplicates register `idx` using `execDupFastGuarded` and appends the new owned handle onto `regs`. -/
def stepDupReg (st : MachineState) (idx : Nat) : MachineState :=
  if st.trapped.isSome then st
  else
    match st.regs[idx]? with
    | none => st
    | some p =>
      let st1 := execDupFastGuarded st p
      if st1.trapped.isSome then st1
      else { st1 with regs := st1.regs ++ [p] }

/-- Drops register `idx` by removing it from `regs` and executing `execDropFastGuarded` on its handle. -/
def stepDropReg (st : MachineState) (idx : Nat) : MachineState :=
  if st.trapped.isSome then st
  else
    match st.regs[idx]? with
    | none => st
    | some p =>
      let st1 := { st with regs := st.regs.eraseIdx idx }
      execDropFastGuarded st1 p

/-- Precondition preventing 63-bit RC overflow on `stepDupReg st idx`. -/
def SafeDupAt (st : MachineState) (idx : Nat) : Prop :=
  match st.regs[idx]? with
  | some (.heap a) =>
    match st.mem[a]? with
    | some s => SafeDupWord s.rc
    | none => True
  | _ => True

/-- `stepAllocMortal` preserves `MemSafeInv` for any valid `(k, aux)`. -/
theorem stepAllocMortal_preserves_MemSafeInv {st : MachineState} {k : ObjKind} {aux : Nat}
    (hinv : MemSafeInv st) (hk : k.isValid = true) (haux : auxValidForKind k aux = true) :
    MemSafeInv (stepAllocMortal st k aux) := by
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  simp only [stepAllocMortal, hnt, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hinv.noTrap, ?_, ?_, ?_, ?_, hinv.strictSlab⟩
  · intro a s hget
    by_cases hlt : a < st.mem.length
    · rw [List.getElem?_append_left hlt] at hget
      exact hinv.slotsWf a s hget
    · rw [List.getElem?_append_right (by omega)] at hget
      have ha : a = st.mem.length := by
        cases hdiff : a - st.mem.length with
        | zero => omega
        | succ m =>
          rw [hdiff] at hget
          simp at hget
      subst ha
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [SlotWf, HeapSlot.freshMortal, rc_unique_toNat, hk, haux, and_true, Nat.le_refl, true_and]
      unfold S1_RC_HALF; omega
  · intro v hv
    rcases List.mem_append.mp hv with hold | hnew
    · have hnd := hinv.noDangling v hold
      cases v with
      | null => trivial
      | invalid _ => exact hnd
      | heap a =>
        rcases hnd with ⟨s, hget, hact⟩
        have hlt : a < st.mem.length := by
          rcases Nat.lt_or_ge a st.mem.length with hlt | hge
          · exact hlt
          · have hnone : st.mem[a]? = none := List.getElem?_eq_none hge
            rw [hnone] at hget; cases hget
        exact ⟨s, by rw [List.getElem?_append_left hlt]; exact hget, hact⟩
    · simp only [List.mem_singleton] at hnew
      subst hnew
      refine ⟨HeapSlot.freshMortal k aux, ?_, Or.inl rfl⟩
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
  · intro a s hget
    rw [refsInRegs_snoc]
    by_cases hlt : a < st.mem.length
    · rw [List.getElem?_append_left hlt] at hget
      have hne : (st.mem.length == a) = false := beq_false_of_ne (by omega)
      simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hinv.rcConserved a s hget
    · rw [List.getElem?_append_right (by omega)] at hget
      have ha : a = st.mem.length := by
        cases hdiff : a - st.mem.length with
        | zero => omega
        | succ m => rw [hdiff] at hget; simp at hget
      subst ha
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hzero : refsInRegs st.regs st.mem.length = 0 := by
        rw [refsInRegs_eq_zero_iff]
        intro v hv heq
        subst heq
        have hnd := hinv.noDangling (.heap st.mem.length) hv
        rcases hnd with ⟨s0, hget0, _⟩
        have hnone : st.mem[st.mem.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
        rw [hnone] at hget0
        cases hget0
      simp only [HeapSlot.freshMortal, PtrVal.refWeight, beq_self_eq_true, ↓reduceIte,
        hzero, Nat.zero_add, rc_unique_toNat]
  · rw [countLive_snoc, hinv.liveExact]
    simp [HeapSlot.freshMortal]

/-- `stepAllocImmortal` preserves `MemSafeInv` for any valid `k`, without changing `liveCount`. -/
theorem stepAllocImmortal_preserves_MemSafeInv {st : MachineState} {k : ObjKind}
    (hinv : MemSafeInv st) (hk : k.isValid = true) :
    MemSafeInv (stepAllocImmortal st k) := by
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  simp only [stepAllocImmortal, hnt, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hinv.noTrap, ?_, ?_, ?_, ?_, hinv.strictSlab⟩
  · intro a s hget
    by_cases hlt : a < st.mem.length
    · rw [List.getElem?_append_left hlt] at hget
      exact hinv.slotsWf a s hget
    · rw [List.getElem?_append_right (by omega)] at hget
      have ha : a = st.mem.length := by
        cases hdiff : a - st.mem.length with
        | zero => omega
        | succ m => rw [hdiff] at hget; simp at hget
      subst ha
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [SlotWf, HeapSlot.freshImmortal, hk]
  · intro v hv
    rcases List.mem_append.mp hv with hold | hnew
    · have hnd := hinv.noDangling v hold
      cases v with
      | null => trivial
      | invalid _ => exact hnd
      | heap a =>
        rcases hnd with ⟨s, hget, hact⟩
        have hlt : a < st.mem.length := by
          rcases Nat.lt_or_ge a st.mem.length with hlt | hge
          · exact hlt
          · have hnone : st.mem[a]? = none := List.getElem?_eq_none hge
            rw [hnone] at hget; cases hget
        exact ⟨s, by rw [List.getElem?_append_left hlt]; exact hget, hact⟩
    · simp only [List.mem_singleton] at hnew
      subst hnew
      refine ⟨HeapSlot.freshImmortal k, ?_, Or.inr rfl⟩
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
  · intro a s hget
    rw [refsInRegs_snoc]
    by_cases hlt : a < st.mem.length
    · rw [List.getElem?_append_left hlt] at hget
      have hne : (st.mem.length == a) = false := beq_false_of_ne (by omega)
      simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hinv.rcConserved a s hget
    · rw [List.getElem?_append_right (by omega)] at hget
      have ha : a = st.mem.length := by
        cases hdiff : a - st.mem.length with
        | zero => omega
        | succ m => rw [hdiff] at hget; simp at hget
      subst ha
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [HeapSlot.freshImmortal]
  · rw [countLive_snoc, hinv.liveExact]
    simp [HeapSlot.freshImmortal]

/-- `stepLoadNull` preserves `MemSafeInv` without touching heap memory or `liveCount`. -/
theorem stepLoadNull_preserves_MemSafeInv {st : MachineState} (hinv : MemSafeInv st) :
    MemSafeInv (stepLoadNull st) := by
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  simp only [stepLoadNull, hnt, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hinv.noTrap, hinv.slotsWf, ?_, ?_, hinv.liveExact, hinv.strictSlab⟩
  · intro v hv
    rcases List.mem_append.mp hv with hold | hnew
    · exact hinv.noDangling v hold
    · simp only [List.mem_singleton] at hnew
      subst hnew
      trivial
  · intro a s hget
    rw [refsInRegs_snoc]
    simp only [PtrVal.refWeight, Nat.add_zero]
    exact hinv.rcConserved a s hget

/-- Guard theorem: `NULL` is a pure no-op in both `execDupFastGuarded` and `execDropFastGuarded`
    under all `SlowFlags` (including `ZED_RT_STRICT=1`). -/
theorem null_is_pure_noop_dup_and_drop (st : MachineState) (hnt : st.trapped = none) :
    execDupFastGuarded st .null = st ∧
    execDropFastGuarded st .null = st ∧
    execDupSlowMode st .null = st ∧
    execDropSlowMode st .null = st := by
  have h : st.trapped.isSome = false := by simp [hnt]
  simp [execDupFastGuarded, execDropFastGuarded, execDupSlowMode, execDropSlowMode, h]

/-- Helper: in-bounds `List.set` preserves `getElem?` at `b ≠ a` and returns `some s'` at `b = a`. -/
private theorem getElem?_set_split {α : Type} (xs : List α) (a b : Nat) (x : α)
    (ha : a < xs.length) :
    (xs.set a x)[b]? = if b = a then some x else xs[b]? := by
  by_cases hba : b = a
  · subst hba
    simp [List.getElem?_set_self ha]
  · simp [hba, List.getElem?_set_ne (Ne.symm hba)]

/-- Helper: deriving `a < mem.length` from `mem[a]? = some s`. -/
private theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {a : Nat} {x : α}
    (h : xs[a]? = some x) : a < xs.length := by
  rcases Nat.lt_or_ge a xs.length with hlt | hge
  · exact hlt
  · have hnone : xs[a]? = none := List.getElem?_eq_none hge
    rw [hnone] at h
    cases h

/-- Helper: `NoDangling` is preserved when replacing an active slot `a` with another active slot. -/
private theorem noDangling_set_active {mem : List HeapSlot} {regs : List PtrVal}
    {a : Nat} {s' : HeapSlot}
    (hnd : NoDangling mem regs) (ha : a < mem.length)
    (hact : s'.state = .live ∨ s'.state = .immortalStatic) :
    NoDangling (mem.set a s') regs := by
  intro v hv
  have hvnd := hnd v hv
  cases v with
  | null => trivial
  | invalid _ => exact hvnd
  | heap b =>
    rcases hvnd with ⟨sb, hgetb, hactb⟩
    dsimp only
    rw [getElem?_set_split mem a b s' ha]
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]
      exact ⟨s', rfl, hact⟩
    · simp only [hba, ↓reduceIte]
      exact ⟨sb, hgetb, hactb⟩

/-- Helper: `NoDangling` is preserved when transitioning slot `a` to a dead state once `refsInRegs regs a = 0`. -/
private theorem noDangling_set_dead {mem : List HeapSlot} {regs : List PtrVal}
    {a : Nat} {s' : HeapSlot}
    (hnd : NoDangling mem regs) (ha : a < mem.length)
    (hzero : refsInRegs regs a = 0) :
    NoDangling (mem.set a s') regs := by
  have hno := (refsInRegs_eq_zero_iff regs a).mp hzero
  intro v hv
  have hvnd := hnd v hv
  cases v with
  | null => trivial
  | invalid _ => exact hvnd
  | heap b =>
    have hba : b ≠ a := fun h => hno (.heap b) hv (congrArg PtrVal.heap h)
    rcases hvnd with ⟨sb, hgetb, hactb⟩
    dsimp only
    rw [getElem?_set_split mem a b s' ha]
    simp only [hba, ↓reduceIte]
    exact ⟨sb, hgetb, hactb⟩

/-- Helper: incrementing a `.live` slot `a` and pushing `.heap a` onto `regs` preserves `MemSafeInv`. -/
private theorem memSafeInv_dup_live_commit {st : MachineState} {a : Nat} {s : HeapSlot}
    {slowH fastH audC : Nat}
    (hinv : MemSafeInv st) (hget : st.mem[a]? = some s)
    (hlive : s.state = .live) (hsafe : s.rc.toNat + 1 < S1_RC_HALF) :
    let s' := { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 }
    MemSafeInv { st with
      mem := st.mem.set a s'
      regs := st.regs ++ [.heap a]
      slowPathHits := slowH
      fastPathHits := fastH
      auditCount := audC } := by
  intro s'
  have ha : a < st.mem.length := lt_length_of_getElem?_some hget
  have hwf := hinv.slotsWf a s hget
  simp only [SlotWf, hlive] at hwf
  have hrcNext : (s.rc + S1_RC_STEP).toNat = s.rc.toNat + 1 := mortal_add_one_toNat hsafe
  have hwf' : SlotWf s' := by
    simp only [SlotWf, s', hlive, hrcNext]
    exact ⟨by omega, hsafe, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, by omega⟩
  refine ⟨hinv.noTrap, ?_, ?_, ?_, ?_, hinv.strictSlab⟩
  · intro b sb hgetb
    rw [getElem?_set_split st.mem a b s' ha] at hgetb
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Option.some.injEq] at hgetb
      subst hgetb; exact hwf'
    · simp only [hba, ↓reduceIte] at hgetb
      exact hinv.slotsWf b sb hgetb
  · intro v hv
    rcases List.mem_append.mp hv with hold | hnew
    · exact noDangling_set_active (s' := s') hinv.noDangling ha (Or.inl hlive) v hold
    · simp only [List.mem_singleton] at hnew
      subst hnew
      refine ⟨s', ?_, Or.inl hlive⟩
      rw [List.getElem?_set_self ha]
  · intro b sb hgetb
    rw [refsInRegs_snoc]
    rw [getElem?_set_split st.mem a b s' ha] at hgetb
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, Option.some.injEq] at hgetb
      subst hgetb
      have hrcOld := hinv.rcConserved b s hget
      simp only [hlive] at hrcOld
      simp only [s', hlive, PtrVal.refWeight, beq_self_eq_true, ↓reduceIte, hrcNext]
      omega
    · simp only [hba, ↓reduceIte] at hgetb
      have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
      simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hinv.rcConserved b sb hgetb
  · rw [hinv.liveExact]
    symm
    exact countLive_set_same_live st.mem a s s' hget (by simp [s', hlive])

/-- Core Preservation Theorem 4.1 (`stepDupReg_preserves_MemSafeInv`):
    Guarded inline `s1_rc_dup` (handling NULL, `ZED_RT_STRICT` slow-mode audit, `S1_RC_IMMORTAL`,
    and mortal fast-path) preserves `MemSafeInv` (memory safety, no traps, no dangling pointers,
    exact global RC conservation, exact `liveCount`, and strict slab isolation). -/
theorem stepDupReg_preserves_MemSafeInv {st : MachineState} {idx : Nat}
    (hinv : MemSafeInv st) (hsafe : SafeDupAt st idx) :
    MemSafeInv (stepDupReg st idx) := by
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  simp only [stepDupReg, hnt, Bool.false_eq_true, ↓reduceIte]
  cases hreg : st.regs[idx]? with
  | none => exact hinv
  | some p =>
    have hmem : p ∈ st.regs := List.mem_of_getElem? hreg
    cases p with
    | null =>
      have ⟨hnull, _, _, _⟩ := null_is_pure_noop_dup_and_drop st hinv.noTrap
      simp only [hnull, hnt, Bool.false_eq_true, ↓reduceIte]
      have hln := stepLoadNull_preserves_MemSafeInv hinv
      simp only [stepLoadNull, hnt, Bool.false_eq_true, ↓reduceIte] at hln
      exact hln
    | invalid raw =>
      exact False.elim (hinv.noDangling (.invalid raw) hmem)
    | heap a =>
      have hnd := hinv.noDangling (.heap a) hmem
      rcases hnd with ⟨s, hget, hact⟩
      have hwf := hinv.slotsWf a s hget
      have haudit : strictAuditPtr st.mem (.heap a) = .ok () :=
        slotWf_live_or_immortal_audit_ok hget hwf hact
      simp only [SafeDupAt, hreg, hget] at hsafe
      cases hguard : st.flags.dupSlowGuard with
      | true =>
        -- ZED_RT_STRICT slow-mode path (`s1_rc_dup_slow_mode`)
        have hstrict : st.flags.strictBit = true := by
          simpa [SlowFlags.dupSlowGuard] using hguard
        simp only [execDupFastGuarded, hnt, Bool.false_eq_true, ↓reduceIte, hguard,
          execDupSlowMode, hstrict, haudit, hget]
        rcases hact with hlive | himm
        · have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
            simp only [SlotWf, hlive] at hwf
            intro heq; rw [heq, rc_immortal_toNat] at hwf; unfold S1_RC_HALF at hwf; omega
          have hbeq : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
          have hlt : s.rc.toNat + 1 < S1_RC_HALF := by
            rcases hsafe with h1 | h2
            · exact h1
            · exact False.elim (hneImm h2)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hnt]
          exact memSafeInv_dup_live_commit hinv hget hlive hlt
        · have hrcImm : s.rc = S1_RC_IMMORTAL := by
            simp only [SlotWf, himm] at hwf; exact hwf.1
          simp only [hrcImm, beq_self_eq_true, ↓reduceIte, hnt, Bool.false_eq_true]
          refine ⟨hinv.noTrap, hinv.slotsWf, ?_, ?_, hinv.liveExact, hinv.strictSlab⟩
          · intro v hv
            rcases List.mem_append.mp hv with hold | hnew
            · exact hinv.noDangling v hold
            · simp only [List.mem_singleton] at hnew; subst hnew
              exact ⟨s, hget, Or.inr himm⟩
          · intro b sb hgetb
            rw [refsInRegs_snoc]
            by_cases hba : b = a
            · subst hba
              rw [hget] at hgetb; cases hgetb
              simp [himm]
            · have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
              simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact hinv.rcConserved b sb hgetb
      | false =>
        -- Inline fast-path (`fast_emit_rc_dup_inline`: `add r10, 1; je done`)
        simp only [execDupFastGuarded, hnt, Bool.false_eq_true, ↓reduceIte, hguard, hget]
        rcases hact with hlive | himm
        · have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
            simp only [SlotWf, hlive] at hwf
            intro heq; rw [heq, rc_immortal_toNat] at hwf; unfold S1_RC_HALF at hwf; omega
          have hlt : s.rc.toNat + 1 < S1_RC_HALF := by
            rcases hsafe with h1 | h2
            · exact h1
            · exact False.elim (hneImm h2)
          have hneZero : s.rc + S1_RC_STEP ≠ S1_RC_ZERO := by
            intro heq
            have hi := (add_one_eq_zero_iff_immortal s.rc).mp heq
            exact hneImm hi
          have hbeq : (s.rc + S1_RC_STEP == S1_RC_ZERO) = false := beq_false_of_ne hneZero
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hnt]
          exact memSafeInv_dup_live_commit hinv hget hlive hlt
        · have hrcImm : s.rc = S1_RC_IMMORTAL := by
            simp only [SlotWf, himm] at hwf; exact hwf.1
          have hwrap : s.rc + S1_RC_STEP = S1_RC_ZERO := by
            rw [hrcImm]; exact rc_immortal_add_one
          simp only [hwrap, beq_self_eq_true, ↓reduceIte, hnt, Bool.false_eq_true]
          refine ⟨hinv.noTrap, hinv.slotsWf, ?_, ?_, hinv.liveExact, hinv.strictSlab⟩
          · intro v hv
            rcases List.mem_append.mp hv with hold | hnew
            · exact hinv.noDangling v hold
            · simp only [List.mem_singleton] at hnew; subst hnew
              exact ⟨s, hget, Or.inr himm⟩
          · intro b sb hgetb
            rw [refsInRegs_snoc]
            by_cases hba : b = a
            · subst hba
              rw [hget] at hgetb; cases hgetb
              simp [himm]
            · have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
              simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact hinv.rcConserved b sb hgetb

/-- Helper: decrementing a shared `.live` slot (`rc ≥ 2`) after erasing one handle from `regs`
    preserves `MemSafeInv`. -/
private theorem memSafeInv_drop_shared_commit {st : MachineState} {idx a : Nat} {s : HeapSlot}
    {slowH fastH audC : Nat}
    (hinv : MemSafeInv st) (hreg : st.regs[idx]? = some (.heap a))
    (hget : st.mem[a]? = some s) (hlive : s.state = .live) (hge2 : 2 ≤ s.rc.toNat) :
    let s' := { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
    MemSafeInv { st with
      mem := st.mem.set a s'
      regs := st.regs.eraseIdx idx
      slowPathHits := slowH
      fastPathHits := fastH
      auditCount := audC } := by
  intro s'
  have ha : a < st.mem.length := lt_length_of_getElem?_some hget
  have hwf := hinv.slotsWf a s hget
  simp only [SlotWf, hlive] at hwf
  have hrcNext : (s.rc - S1_RC_STEP).toNat = s.rc.toNat - 1 := mortal_sub_one_toNat (by omega)
  have hwf' : SlotWf s' := by
    simp only [SlotWf, s', hlive, hrcNext]
    exact ⟨by omega, by omega, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, by omega⟩
  refine ⟨hinv.noTrap, ?_, ?_, ?_, ?_, hinv.strictSlab⟩
  · intro b sb hgetb
    rw [getElem?_set_split st.mem a b s' ha] at hgetb
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Option.some.injEq] at hgetb
      subst hgetb; exact hwf'
    · simp only [hba, ↓reduceIte] at hgetb
      exact hinv.slotsWf b sb hgetb
  · intro v hv
    exact noDangling_set_active (s' := s') hinv.noDangling ha (Or.inl hlive) v (mem_of_mem_eraseIdx hv)
  · intro b sb hgetb
    have her := refsInRegs_eraseIdx st.regs idx (.heap a) b hreg
    rw [getElem?_set_split st.mem a b s' ha] at hgetb
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, Option.some.injEq] at hgetb
      subst hgetb
      have hrcOld := hinv.rcConserved b s hget
      simp only [hlive] at hrcOld
      simp only [PtrVal.refWeight, beq_self_eq_true, ↓reduceIte] at her
      simp only [s', hlive, hrcNext]
      omega
    · simp only [hba, ↓reduceIte] at hgetb
      have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
      simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at her
      rw [her]
      exact hinv.rcConserved b sb hgetb
  · rw [hinv.liveExact]
    symm
    exact countLive_set_same_live st.mem a s s' hget (by simp [s', hlive])

/-- Helper: deallocating a uniquely-owned `.live` slot (`rc = 1`) after erasing its final handle
    from `regs` preserves `MemSafeInv` in BOTH normal mode (slab) and strict mode (quarantine). -/
private theorem memSafeInv_drop_unique_commit {st : MachineState} {idx a : Nat} {s : HeapSlot}
    {slowH fastH audC : Nat}
    (hinv : MemSafeInv st) (hreg : st.regs[idx]? = some (.heap a))
    (hget : st.mem[a]? = some s) (hlive : s.state = .live) (huniq : s.rc = S1_RC_UNIQUE) :
    MemSafeInv (deallocZeroSlot
      { st with
        regs := st.regs.eraseIdx idx
        slowPathHits := slowH
        fastPathHits := fastH
        auditCount := audC } a s) := by
  have ha : a < st.mem.length := lt_length_of_getElem?_some hget
  have hwf := hinv.slotsWf a s hget
  simp only [SlotWf, hlive, huniq, rc_unique_toNat] at hwf
  have hrcOld := hinv.rcConserved a s hget
  simp only [hlive, huniq, rc_unique_toNat] at hrcOld
  have herA := refsInRegs_eraseIdx st.regs idx (.heap a) a hreg
  simp only [PtrVal.refWeight, beq_self_eq_true, ↓reduceIte] at herA
  have hzeroA : refsInRegs (st.regs.eraseIdx idx) a = 0 := by omega
  have hndEr : NoDangling st.mem (st.regs.eraseIdx idx) :=
    fun v hv => hinv.noDangling v (mem_of_mem_eraseIdx hv)
  unfold deallocZeroSlot
  cases hsb : st.flags.strictBit with
  | true =>
    simp only [↓reduceIte]
    let s' : HeapSlot :=
      { s with rc := S1_RC_ZERO, magic := S1_STRICT_TOMBSTONE, state := .quarantined, drops := s.drops + 1 }
    have hwf' : SlotWf s' := by
      simp only [SlotWf, s', true_and]
      omega
    have hliveDec := countLive_set_live_to_dead st.mem a s s' hget hlive (by simp [s'])
    refine ⟨hinv.noTrap, ?_, noDangling_set_dead hndEr ha hzeroA, ?_, ?_, hinv.strictSlab⟩
    · intro b sb hgetb
      rw [getElem?_set_split st.mem a b s' ha] at hgetb
      by_cases hba : b = a
      · simp only [hba, ↓reduceIte, Option.some.injEq] at hgetb
        subst hgetb; exact hwf'
      · simp only [hba, ↓reduceIte] at hgetb
        exact hinv.slotsWf b sb hgetb
    · intro b sb hgetb
      have her := refsInRegs_eraseIdx st.regs idx (.heap a) b hreg
      rw [getElem?_set_split st.mem a b s' ha] at hgetb
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, Option.some.injEq] at hgetb
        subst hgetb
        simp only [s', hzeroA]
      · simp only [hba, ↓reduceIte] at hgetb
        have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
        simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at her
        rw [her]
        exact hinv.rcConserved b sb hgetb
    · dsimp only; dsimp only [s'] at hliveDec; rw [hinv.liveExact]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let s' : HeapSlot :=
      { s with rc := S1_RC_ZERO, state := .freed, drops := s.drops + 1 }
    have hwf' : SlotWf s' := by
      simp only [SlotWf, s', true_and]
      omega
    have hliveDec := countLive_set_live_to_dead st.mem a s s' hget hlive (by simp [s'])
    refine ⟨hinv.noTrap, ?_, noDangling_set_dead hndEr ha hzeroA, ?_, ?_, ?_⟩
    · intro b sb hgetb
      rw [getElem?_set_split st.mem a b s' ha] at hgetb
      by_cases hba : b = a
      · simp only [hba, ↓reduceIte, Option.some.injEq] at hgetb
        subst hgetb; exact hwf'
      · simp only [hba, ↓reduceIte] at hgetb
        exact hinv.slotsWf b sb hgetb
    · intro b sb hgetb
      have her := refsInRegs_eraseIdx st.regs idx (.heap a) b hreg
      rw [getElem?_set_split st.mem a b s' ha] at hgetb
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, Option.some.injEq] at hgetb
        subst hgetb
        simp only [s', hzeroA]
      · simp only [hba, ↓reduceIte] at hgetb
        have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
        simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at her
        rw [her]
        exact hinv.rcConserved b sb hgetb
    · dsimp only; dsimp only [s'] at hliveDec; rw [hinv.liveExact]; omega
    · intro htr; rw [hsb] at htr; cases htr

/-- Helper: dropping an `.immortalStatic` handle from `regs` leaves `mem` untouched and preserves `MemSafeInv`. -/
private theorem memSafeInv_drop_immortal_commit {st : MachineState} {idx a : Nat} {s : HeapSlot}
    {slowH fastH audC : Nat}
    (hinv : MemSafeInv st) (hreg : st.regs[idx]? = some (.heap a))
    (hget : st.mem[a]? = some s) (himm : s.state = .immortalStatic) :
    MemSafeInv { st with
      regs := st.regs.eraseIdx idx
      slowPathHits := slowH
      fastPathHits := fastH
      auditCount := audC } := by
  refine ⟨hinv.noTrap, hinv.slotsWf,
    fun v hv => hinv.noDangling v (mem_of_mem_eraseIdx hv), ?_, hinv.liveExact, hinv.strictSlab⟩
  intro b sb hgetb
  have her := refsInRegs_eraseIdx st.regs idx (.heap a) b hreg
  by_cases hba : b = a
  · subst hba
    rw [hget] at hgetb; cases hgetb
    simp [himm]
  · have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
    simp only [PtrVal.refWeight, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at her
    rw [her]
    exact hinv.rcConserved b sb hgetb

/-- Core Preservation Theorem 4.2 (`stepDropReg_preserves_MemSafeInv`):
    Guarded inline `s1_rc_drop` (handling NULL, `ZED_RT_STRICT` / `g_s1_slow_flags` slow-mode,
    `cmp rc, 1; jbe cold; jl done`, unique-drop slab vs. strict tombstone quarantine, and shared
    inline decrement) unconditionally preserves `MemSafeInv`. -/
theorem stepDropReg_preserves_MemSafeInv {st : MachineState} {idx : Nat}
    (hinv : MemSafeInv st) :
    MemSafeInv (stepDropReg st idx) := by
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  simp only [stepDropReg, hnt, Bool.false_eq_true, ↓reduceIte]
  cases hreg : st.regs[idx]? with
  | none => exact hinv
  | some p =>
    have hmem : p ∈ st.regs := List.mem_of_getElem? hreg
    cases p with
    | null =>
      have ⟨_, hnull, _, _⟩ := null_is_pure_noop_dup_and_drop
        { st with regs := st.regs.eraseIdx idx } hinv.noTrap
      dsimp only
      rw [hnull]
      refine ⟨hinv.noTrap, hinv.slotsWf,
        fun v hv => hinv.noDangling v (mem_of_mem_eraseIdx hv), ?_, hinv.liveExact, hinv.strictSlab⟩
      intro b sb hgetb
      have her := refsInRegs_eraseIdx st.regs idx .null b hreg
      simp only [PtrVal.refWeight, Nat.add_zero] at her
      rw [her]
      exact hinv.rcConserved b sb hgetb
    | invalid raw =>
      exact False.elim (hinv.noDangling (.invalid raw) hmem)
    | heap a =>
      have hnd := hinv.noDangling (.heap a) hmem
      rcases hnd with ⟨s, hget, hact⟩
      have hwf := hinv.slotsWf a s hget
      have hval : ValidRcWord s.rc := slotWf_implies_validRcWord hwf
      have haudit : strictAuditPtr st.mem (.heap a) = .ok () :=
        slotWf_live_or_immortal_audit_ok hget hwf hact
      -- Helper to close `execDropSlowMode { st with regs := st.regs.eraseIdx idx } (.heap a)`
      have hSlowOk : MemSafeInv (execDropSlowMode { st with regs := st.regs.eraseIdx idx } (.heap a)) := by
        simp only [execDropSlowMode, hnt, Bool.false_eq_true, ↓reduceIte]
        cases hsb : st.flags.strictBit with
        | true =>
          simp only [↓reduceIte, haudit, hnt, hget]
          rcases hact with hlive | himm
          · simp only [SlotWf, hlive] at hwf
            have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
              intro heq; rw [heq, rc_immortal_toNat] at hwf; unfold S1_RC_HALF at hwf; omega
            have hbeqImm : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
            simp only [hbeqImm, Bool.false_eq_true, ↓reduceIte]
            by_cases huniq : s.rc = S1_RC_UNIQUE
            · simp only [huniq, beq_self_eq_true, ↓reduceIte]
              exact memSafeInv_drop_unique_commit hinv hreg hget hlive huniq
            · have hbeqU : (s.rc == S1_RC_UNIQUE) = false := beq_false_of_ne huniq
              have hneZ : s.rc ≠ S1_RC_ZERO := by
                intro heq; rw [heq, rc_zero_toNat] at hwf; omega
              have hbeqZ : (s.rc == S1_RC_ZERO) = false := beq_false_of_ne hneZ
              have hge2 : 2 ≤ s.rc.toNat := by
                have hne1 : s.rc.toNat ≠ 1 := by
                  intro h1; apply huniq; apply BitVec.eq_of_toNat_eq; rw [h1, rc_unique_toNat]
                omega
              simp only [hbeqU, hbeqZ, Bool.false_eq_true, ↓reduceIte]
              exact memSafeInv_drop_shared_commit hinv hreg hget hlive hge2
          · simp only [SlotWf, himm] at hwf
            simp only [hwf.1, beq_self_eq_true, ↓reduceIte]
            exact memSafeInv_drop_immortal_commit hinv hreg hget himm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hnt, hget]
          rcases hact with hlive | himm
          · simp only [SlotWf, hlive] at hwf
            have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
              intro heq; rw [heq, rc_immortal_toNat] at hwf; unfold S1_RC_HALF at hwf; omega
            have hbeqImm : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
            simp only [hbeqImm, Bool.false_eq_true, ↓reduceIte]
            by_cases huniq : s.rc = S1_RC_UNIQUE
            · simp only [huniq, beq_self_eq_true, ↓reduceIte]
              exact memSafeInv_drop_unique_commit hinv hreg hget hlive huniq
            · have hbeqU : (s.rc == S1_RC_UNIQUE) = false := beq_false_of_ne huniq
              have hneZ : s.rc ≠ S1_RC_ZERO := by
                intro heq; rw [heq, rc_zero_toNat] at hwf; omega
              have hbeqZ : (s.rc == S1_RC_ZERO) = false := beq_false_of_ne hneZ
              have hge2 : 2 ≤ s.rc.toNat := by
                have hne1 : s.rc.toNat ≠ 1 := by
                  intro h1; apply huniq; apply BitVec.eq_of_toNat_eq; rw [h1, rc_unique_toNat]
                omega
              simp only [hbeqU, hbeqZ, Bool.false_eq_true, ↓reduceIte]
              exact memSafeInv_drop_shared_commit hinv hreg hget hlive hge2
          · simp only [SlotWf, himm] at hwf
            simp only [hwf.1, beq_self_eq_true, ↓reduceIte]
            exact memSafeInv_drop_immortal_commit hinv hreg hget himm
      -- Now dispatch on `execDropFastGuarded`
      simp only [execDropFastGuarded, hnt, Bool.false_eq_true, ↓reduceIte]
      cases hguard : st.flags.dropSlowGuard with
      | true =>
        simp only [↓reduceIte]
        exact hSlowOk
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hget]
        rcases valid_rc_drop_three_way_partition hval with ⟨hcb, _⟩ | ⟨hcb, hsl, himmRc⟩ | ⟨hcb, hsl, hge2, _⟩
        · simp only [hcb, ↓reduceIte]
          exact hSlowOk
        · simp only [hcb, hsl, Bool.false_eq_true, ↓reduceIte]
          have himm : s.state = .immortalStatic := by
            rcases hact with hlive | himm
            · simp only [SlotWf, hlive, himmRc, rc_immortal_toNat] at hwf
              unfold S1_RC_HALF at hwf; omega
            · exact himm
          exact memSafeInv_drop_immortal_commit hinv hreg hget himm
        · simp only [hcb, hsl, Bool.false_eq_true, ↓reduceIte]
          have hlive : s.state = .live := by
            rcases hact with hlive | himm
            · exact hlive
            · simp only [SlotWf, himm] at hwf
              rw [hwf.1, rc_immortal_toNat] at hge2
              have ⟨hcbImm, hslImm⟩ := immortal_drop_guard_classification
              rw [hwf.1] at hsl
              rw [hslImm] at hsl; cases hsl
          exact memSafeInv_drop_shared_commit hinv hreg hget hlive hge2

/-- Guard theorem: an `.immortalStatic` slot is NEVER mutated (neither `rc`, `state`, `dups`,
    `drops`, nor `liveCount`) by `execDupFastGuarded` or `execDropFastGuarded` in any mode. -/
theorem immortal_never_mutated_by_dup_or_drop {st : MachineState} {a : Nat} {s : HeapSlot}
    (hinv : MemSafeInv st) (hget : st.mem[a]? = some s) (himm : s.state = .immortalStatic) :
    (execDupFastGuarded st (.heap a)).mem = st.mem ∧
    (execDupFastGuarded st (.heap a)).liveCount = st.liveCount ∧
    (execDupFastGuarded st (.heap a)).trapped = none ∧
    (execDropFastGuarded st (.heap a)).mem = st.mem ∧
    (execDropFastGuarded st (.heap a)).liveCount = st.liveCount ∧
    (execDropFastGuarded st (.heap a)).trapped = none := by
  have hwf := hinv.slotsWf a s hget
  simp only [SlotWf, himm] at hwf
  have hrc : s.rc = S1_RC_IMMORTAL := hwf.1
  have haud : strictAuditPtr st.mem (.heap a) = .ok () :=
    strictAuditPtr_immortal_ok hget hrc hwf.2.1
  have hwrap : s.rc + S1_RC_STEP = S1_RC_ZERO := by rw [hrc]; exact rc_immortal_add_one
  have ⟨hcb, hsl⟩ := immortal_drop_guard_classification
  have hdup : (execDupFastGuarded st (.heap a)).mem = st.mem ∧
      (execDupFastGuarded st (.heap a)).liveCount = st.liveCount ∧
      (execDupFastGuarded st (.heap a)).trapped = none := by
    cases hgd : st.flags.dupSlowGuard with
    | true =>
      have hsb : st.flags.strictBit = true := by simpa [SlowFlags.dupSlowGuard] using hgd
      simp [execDupFastGuarded, execDupSlowMode, hgd, hsb, haud, hget, hrc, hinv.noTrap]
    | false =>
      simp [execDupFastGuarded, hgd, hget, hwrap, hinv.noTrap]
  have hdrop : (execDropFastGuarded st (.heap a)).mem = st.mem ∧
      (execDropFastGuarded st (.heap a)).liveCount = st.liveCount ∧
      (execDropFastGuarded st (.heap a)).trapped = none := by
    cases hgd : st.flags.dropSlowGuard with
    | true =>
      cases hsb : st.flags.strictBit <;>
        simp [execDropFastGuarded, execDropSlowMode, hgd, hsb, haud, hget, hrc, hinv.noTrap]
    | false =>
      simp [execDropFastGuarded, hgd, hget, hrc, hcb, hsl, hinv.noTrap]
  exact ⟨hdup.1, hdup.2.1, hdup.2.2, hdrop.1, hdrop.2.1, hdrop.2.2⟩

/-- Strict-mode audit guarantee: whenever `ZED_RT_STRICT = true` and `p ≠ .null`,
    both `execDupFastGuarded` and `execDropFastGuarded` route through the slow path
    (`slowPathHits + 1`) and invoke `strictAuditPtr` (`auditCount + 1`). -/
theorem strict_mode_always_audits_nonnull (st : MachineState) (p : PtrVal)
    (hnt : st.trapped = none) (hs : st.flags.strictBit = true) (hne : p ≠ .null) :
    (execDupFastGuarded st p).slowPathHits = st.slowPathHits + 1 ∧
    (execDupFastGuarded st p).auditCount = st.auditCount + 1 ∧
    (execDropFastGuarded st p).slowPathHits = st.slowPathHits + 1 ∧
    (execDropFastGuarded st p).auditCount = st.auditCount + 1 := by
  have hntb : st.trapped.isSome = false := by simp [hnt]
  have ⟨hgd1, hgd2⟩ := strict_activates_both_slow_guards st.flags hs
  cases p with
  | null => exact False.elim (hne rfl)
  | invalid raw =>
    simp [execDupFastGuarded, execDupSlowMode, execDropFastGuarded, execDropSlowMode,
      hntb, hgd1, hgd2, hs, strictAuditPtr]
  | heap a =>
    simp only [execDupFastGuarded, execDropFastGuarded, hntb, hgd1, hgd2,
      Bool.false_eq_true, ↓reduceIte, execDupSlowMode, execDropSlowMode, hs]
    cases haud : strictAuditPtr st.mem (.heap a) with
    | error r =>
      simp
    | ok u =>
      cases hget : st.mem[a]? with
      | none => simp [hntb]
      | some s =>
        have hdupPart :
            ((if (s.rc == S1_RC_IMMORTAL) = true then
                { st with slowPathHits := st.slowPathHits + 1, auditCount := st.auditCount + 1 }
              else
                { st with
                  mem := st.mem.set a { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 }
                  slowPathHits := st.slowPathHits + 1
                  auditCount := st.auditCount + 1 }).slowPathHits = st.slowPathHits + 1) ∧
            ((if (s.rc == S1_RC_IMMORTAL) = true then
                { st with slowPathHits := st.slowPathHits + 1, auditCount := st.auditCount + 1 }
              else
                { st with
                  mem := st.mem.set a { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 }
                  slowPathHits := st.slowPathHits + 1
                  auditCount := st.auditCount + 1 }).auditCount = st.auditCount + 1) := by
          split <;> exact ⟨rfl, rfl⟩
        have hdropPart :
            ((if (s.rc == S1_RC_IMMORTAL) = true then
                { st with slowPathHits := st.slowPathHits + 1, auditCount := st.auditCount + 1 }
              else if (s.rc == S1_RC_UNIQUE) = true then
                deallocZeroSlot
                  { st with slowPathHits := st.slowPathHits + 1, auditCount := st.auditCount + 1 } a s
              else if (s.rc == S1_RC_ZERO) = true then
                { st with
                  slowPathHits := st.slowPathHits + 1
                  auditCount := st.auditCount + 1
                  trapped := some StrictTrapReason.zeroRcUaf }
              else
                { st with
                  mem := st.mem.set a { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
                  slowPathHits := st.slowPathHits + 1
                  auditCount := st.auditCount + 1 }).slowPathHits = st.slowPathHits + 1) ∧
            ((if (s.rc == S1_RC_IMMORTAL) = true then
                { st with slowPathHits := st.slowPathHits + 1, auditCount := st.auditCount + 1 }
              else if (s.rc == S1_RC_UNIQUE) = true then
                deallocZeroSlot
                  { st with slowPathHits := st.slowPathHits + 1, auditCount := st.auditCount + 1 } a s
              else if (s.rc == S1_RC_ZERO) = true then
                { st with
                  slowPathHits := st.slowPathHits + 1
                  auditCount := st.auditCount + 1
                  trapped := some StrictTrapReason.zeroRcUaf }
              else
                { st with
                  mem := st.mem.set a { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
                  slowPathHits := st.slowPathHits + 1
                  auditCount := st.auditCount + 1 }).auditCount = st.auditCount + 1) := by
          by_cases h1 : (s.rc == S1_RC_IMMORTAL) = true
          · simp [h1]
          · by_cases h2 : (s.rc == S1_RC_UNIQUE) = true
            · simp [h1, h2, deallocZeroSlot, hs]
            · by_cases h3 : (s.rc == S1_RC_ZERO) = true
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
        simp only [hntb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hdupPart.1, hdupPart.2, hdropPart.1, hdropPart.2⟩


/-- Strict-mode unique-drop quarantine guarantee: dropping a uniquely-owned mortal slot
    under `ZED_RT_STRICT = true` writes `S1_STRICT_TOMBSTONE`, transitions to `.quarantined`,
    decrements `liveCount`, increments `quarantineCount`, and leaves `slabCount = 0`. -/
theorem strict_drop_unique_quarantines_without_slab {st : MachineState} {idx a : Nat} {s : HeapSlot}
    (hinv : MemSafeInv st) (hs : st.flags.strictBit = true)
    (hreg : st.regs[idx]? = some (.heap a))
    (hget : st.mem[a]? = some s) (hlive : s.state = .live) (huniq : s.rc = S1_RC_UNIQUE) :
    let st' := stepDropReg st idx
    st'.trapped = none ∧
    st'.slabCount = 0 ∧
    st'.quarantineCount = st.quarantineCount + 1 ∧
    st'.liveCount = st.liveCount - 1 ∧
    (st'.mem[a]?.map fun sl => (sl.state, sl.magic, sl.rc)) =
      some (.quarantined, S1_STRICT_TOMBSTONE, S1_RC_ZERO) := by
  have ha : a < st.mem.length := lt_length_of_getElem?_some hget
  have ⟨_, hgd⟩ := strict_activates_both_slow_guards st.flags hs
  have hwf := hinv.slotsWf a s hget
  have haud : strictAuditPtr st.mem (.heap a) = .ok () :=
    slotWf_live_or_immortal_audit_ok hget hwf (Or.inl hlive)
  have hneImm : (S1_RC_UNIQUE == S1_RC_IMMORTAL) = false := by decide
  have hslab0 : st.slabCount = 0 := hinv.strictSlab hs
  simp only [stepDropReg, hinv.noTrap, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hreg,
    execDropFastGuarded, hgd, execDropSlowMode, hs, haud, hget, huniq, hneImm,
    beq_self_eq_true, deallocZeroSlot, hslab0, List.getElem?_set_self ha,
    Option.map_some, and_self]

/-! ============================================================================
    Part 5: Fast/Slow Semantic Equivalence, Multi-Step Traces & Zero-Leak Theorem
    ============================================================================ -/

/-- Observable semantic equivalence between two `MachineState`s (ignoring purely internal
    fast/slow/audit telemetry counters): identical trap status, register file, live object count,
    and per-slot `(rc, kind, aux, state, dups, drops)`. -/
structure SemanticEquiv (s1 s2 : MachineState) : Prop where
  trappedEq   : s1.trapped = s2.trapped
  regsEq      : s1.regs = s2.regs
  liveEq      : s1.liveCount = s2.liveCount
  memEq       : s1.mem = s2.mem

/-- `SemanticEquiv` is reflexive. -/
theorem semanticEquiv_refl (st : MachineState) : SemanticEquiv st st :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fast-Path vs. Slow-Mode Equivalence Theorem 5.1 (`dupFast_semEquiv_dupSlow`):
    On any `MemSafeInv` state and any in-register pointer `p`, the guarded inline `s1_rc_dup`
    produces the exact same trap status, register file, `liveCount`, and heap memory as full
    `s1_rc_dup_slow_mode`. -/
theorem dupFast_semEquiv_dupSlow {st : MachineState} {p : PtrVal}
    (hinv : MemSafeInv st) (hp : p ∈ st.regs) :
    SemanticEquiv (execDupFastGuarded st p) (execDupSlowMode st p) := by
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  cases p with
  | null =>
    have ⟨h1, _, h3, _⟩ := null_is_pure_noop_dup_and_drop st hinv.noTrap
    rw [h1, h3]
    exact semanticEquiv_refl st
  | invalid raw =>
    exact False.elim (hinv.noDangling (.invalid raw) hp)
  | heap a =>
    cases hgd : st.flags.dupSlowGuard with
    | true =>
      simp only [execDupFastGuarded, hnt, Bool.false_eq_true, ↓reduceIte, hgd]
      exact semanticEquiv_refl _
    | false =>
      have hsb : st.flags.strictBit = false := by
        simpa [SlowFlags.dupSlowGuard] using hgd
      have hnd := hinv.noDangling (.heap a) hp
      rcases hnd with ⟨s, hget, hact⟩
      have hwf := hinv.slotsWf a s hget
      simp only [execDupFastGuarded, execDupSlowMode, hnt, Bool.false_eq_true, ↓reduceIte,
        hgd, hsb, hget]
      rcases hact with hlive | himm
      · simp only [SlotWf, hlive] at hwf
        have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
          intro heq; rw [heq, rc_immortal_toNat] at hwf; unfold S1_RC_HALF at hwf; omega
        have hneZero : s.rc + S1_RC_STEP ≠ S1_RC_ZERO := by
          intro heq; exact hneImm ((add_one_eq_zero_iff_immortal s.rc).mp heq)
        have h1 : (s.rc + S1_RC_STEP == S1_RC_ZERO) = false := beq_false_of_ne hneZero
        have h2 : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [SlotWf, himm] at hwf
        have hwrap : S1_RC_IMMORTAL + S1_RC_STEP = S1_RC_ZERO := rc_immortal_add_one
        simp only [hwf.1, hwrap, beq_self_eq_true, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- Fast-Path vs. Slow-Mode Equivalence Theorem 5.2 (`dropFast_semEquiv_dropSlow`):
    On any `MemSafeInv` state and any in-register pointer `p`, the guarded inline `s1_rc_drop`
    produces the exact same trap status, register file, `liveCount`, and heap memory as full
    `s1_rc_drop_slow_mode`. -/
theorem dropFast_semEquiv_dropSlow {st : MachineState} {p : PtrVal}
    (hinv : MemSafeInv st) (hp : p ∈ st.regs) :
    SemanticEquiv (execDropFastGuarded st p) (execDropSlowMode st p) := by
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  cases p with
  | null =>
    have ⟨_, h2, _, h4⟩ := null_is_pure_noop_dup_and_drop st hinv.noTrap
    rw [h2, h4]
    exact semanticEquiv_refl st
  | invalid raw =>
    exact False.elim (hinv.noDangling (.invalid raw) hp)
  | heap a =>
    cases hgd : st.flags.dropSlowGuard with
    | true =>
      simp only [execDropFastGuarded, hnt, Bool.false_eq_true, ↓reduceIte, hgd]
      exact semanticEquiv_refl _
    | false =>
      have hsb : st.flags.strictBit = false := by
        cases hsb' : st.flags.strictBit
        · rfl
        · have ⟨_, htrue⟩ := strict_activates_both_slow_guards st.flags hsb'
          rw [htrue] at hgd; cases hgd
      have hnd := hinv.noDangling (.heap a) hp
      rcases hnd with ⟨s, hget, hact⟩
      have hwf := hinv.slotsWf a s hget
      have hval : ValidRcWord s.rc := slotWf_implies_validRcWord hwf
      simp only [execDropFastGuarded, hnt, Bool.false_eq_true, ↓reduceIte, hgd, hget]
      rcases valid_rc_drop_three_way_partition hval with ⟨hcb, _⟩ | ⟨hcb, hsl, himmRc⟩ | ⟨hcb, hsl, hge2, hlt⟩
      · simp only [hcb, ↓reduceIte]
        exact semanticEquiv_refl _
      · simp only [himmRc, immortal_drop_guard_classification.1, immortal_drop_guard_classification.2,
          Bool.false_eq_true, ↓reduceIte, execDropSlowMode, hnt, hsb, hget, beq_self_eq_true]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hcb, hsl, Bool.false_eq_true, ↓reduceIte, execDropSlowMode, hnt, hsb, hget]
        have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
          intro heq; rw [heq, rc_immortal_toNat] at hlt; unfold S1_RC_HALF at hlt; omega
        have hneU : s.rc ≠ S1_RC_UNIQUE := by
          intro heq; rw [heq, rc_unique_toNat] at hge2; omega
        have hneZ : s.rc ≠ S1_RC_ZERO := by
          intro heq; rw [heq, rc_zero_toNat] at hge2; omega
        have h1 : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
        have h2 : (s.rc == S1_RC_UNIQUE) = false := beq_false_of_ne hneU
        have h3 : (s.rc == S1_RC_ZERO) = false := beq_false_of_ne hneZ
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 5.2 Multi-Step RC Trace Language, Inductive Conservation & Zero-Leak Exit -/

/-- Straight-line Perceus RC instruction set exercising allocation, NULL, immortal handles,
    guarded inline `s1_rc_dup`, and guarded inline `s1_rc_drop`. -/
inductive RcInstr where
  | allocMortal (k : ObjKind) (aux : Nat)
  | allocImmortal (k : ObjKind)
  | loadNull
  | dupReg (idx : Nat)
  | dropReg (idx : Nat)
  deriving DecidableEq, Repr

/-- Single-instruction operational semantics. -/
def execInstr (st : MachineState) : RcInstr → MachineState
  | .allocMortal k aux => stepAllocMortal st k aux
  | .allocImmortal k   => stepAllocImmortal st k
  | .loadNull          => stepLoadNull st
  | .dupReg idx        => stepDupReg st idx
  | .dropReg idx       => stepDropReg st idx

/-- Multi-step operational semantics over an instruction trace `prog : List RcInstr`. -/
def execTrace (st : MachineState) : List RcInstr → MachineState
  | [] => st
  | ins :: rest => execTrace (execInstr st ins) rest

/-- Well-formedness precondition on a single instruction in state `st`. -/
def InstrSafe (st : MachineState) : RcInstr → Prop
  | .allocMortal k aux => k.isValid = true ∧ auxValidForKind k aux = true
  | .allocImmortal k   => k.isValid = true
  | .loadNull          => True
  | .dupReg idx        => SafeDupAt st idx
  | .dropReg _         => True

/-- Stepwise safety predicate over an entire instruction trace. -/
def TraceSafe (st : MachineState) : List RcInstr → Prop
  | [] => True
  | ins :: rest => InstrSafe st ins ∧ TraceSafe (execInstr st ins) rest

/-- Single-instruction preservation of `MemSafeInv`. -/
theorem execInstr_preserves_MemSafeInv {st : MachineState} {ins : RcInstr}
    (hinv : MemSafeInv st) (hsafe : InstrSafe st ins) :
    MemSafeInv (execInstr st ins) := by
  cases ins with
  | allocMortal k aux =>
    exact stepAllocMortal_preserves_MemSafeInv hinv hsafe.1 hsafe.2
  | allocImmortal k =>
    exact stepAllocImmortal_preserves_MemSafeInv hinv hsafe
  | loadNull =>
    exact stepLoadNull_preserves_MemSafeInv hinv
  | dupReg idx =>
    exact stepDupReg_preserves_MemSafeInv hinv hsafe
  | dropReg idx =>
    exact stepDropReg_preserves_MemSafeInv hinv

/-- Multi-Step Inductive Conservation Theorem 5.3 (`execTrace_preserves_MemSafeInv`):
    Every safe multi-step trace `prog : List RcInstr` starting from any `MemSafeInv` state
    (in either fast mode or `ZED_RT_STRICT=1`) preserves memory safety, zero traps, no dangling
    pointers, exact global Perceus RC conservation, exact `liveCount`, and strict slab isolation. -/
theorem execTrace_preserves_MemSafeInv (st : MachineState) (prog : List RcInstr)
    (hinv : MemSafeInv st) (hsafe : TraceSafe st prog) :
    MemSafeInv (execTrace st prog) := by
  induction prog generalizing st with
  | nil => exact hinv
  | cons ins rest ih =>
    exact ih (execInstr st ins)
      (execInstr_preserves_MemSafeInv hinv hsafe.1)
      hsafe.2

/-- Perceus Zero-Leak Exit Theorem 5.4 (`zero_leak_at_empty_regs`):
    When all owned register handles have been dropped (`st.regs = []`) in a `MemSafeInv` state,
    `st.liveCount = 0` (`ZED_S1_VERIFY_LIVE_ZERO=1` holds!), every mortal slot has reached
    `rc = 0` with `drops = 1 + dups` (zero leaks), and every immortal static slot remains intact
    with `rc = S1_RC_IMMORTAL`. -/
theorem zero_leak_at_empty_regs {st : MachineState}
    (hinv : MemSafeInv st) (hempty : st.regs = []) :
    st.liveCount = 0 ∧
    ∀ (a : Nat) (s : HeapSlot), st.mem[a]? = some s →
      s.state ≠ .live ∧
      (s.state = .immortalStatic → s.rc = S1_RC_IMMORTAL) ∧
      (s.state ≠ .immortalStatic → s.rc = S1_RC_ZERO ∧ s.drops = 1 + s.dups) := by
  have hnoLive : ∀ (a : Nat) (s : HeapSlot), st.mem[a]? = some s → s.state ≠ .live := by
    intro a s hget hlive
    have hrc := hinv.rcConserved a s hget
    simp only [hlive, hempty, refsInRegs_nil] at hrc
    have hwf := hinv.slotsWf a s hget
    simp only [SlotWf, hlive] at hwf
    omega
  have hlive0 : st.liveCount = 0 := by
    rw [hinv.liveExact]
    exact (countLive_eq_zero_iff st.mem).mpr hnoLive
  refine ⟨hlive0, ?_⟩
  intro a s hget
  have hnl := hnoLive a s hget
  have hwf := hinv.slotsWf a s hget
  refine ⟨hnl, ?_, ?_⟩
  · intro himm
    simp only [SlotWf, himm] at hwf
    exact hwf.1
  · intro hneImm
    cases hs : s.state with
    | live => exact False.elim (hnl hs)
    | immortalStatic => exact False.elim (hneImm hs)
    | freed =>
      simp only [SlotWf, hs] at hwf
      exact hwf
    | quarantined =>
      simp only [SlotWf, hs] at hwf
      exact ⟨hwf.1, hwf.2.2⟩

/-- Helper: erasing the last element of `xs ++ [v]` yields `xs`. -/
private theorem eraseIdx_append_last {α : Type} (xs : List α) (v : α) :
    (xs ++ [v]).eraseIdx xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, List.eraseIdx_cons_succ, ih]

/-- Helper: updating slot `a` twice via `List.set` collapses to the second update. -/
private theorem set_set_self {α : Type} (xs : List α) (a : Nat) (x y : α) :
    (xs.set a x).set a y = xs.set a y := by
  induction xs generalizing a with
  | nil => simp
  | cons z zs ih =>
    cases a with
    | zero => simp
    | succ k => simp [ih k]

private theorem execDropFastGuarded_shared_mortal_eq {st : MachineState} {a : Nat} {s : HeapSlot}
    (hnt : st.trapped = none)
    (hget : st.mem[a]? = some s)
    (hge2 : 2 ≤ s.rc.toNat)
    (hlt : s.rc.toNat < S1_RC_HALF)
    (haud : strictAuditPtr st.mem (.heap a) = .ok ()) :
    let res := execDropFastGuarded st (.heap a)
    res.mem = st.mem.set a { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 } ∧
    res.regs = st.regs ∧
    res.liveCount = st.liveCount := by
  dsimp only
  have hntb : st.trapped.isSome = false := by simp [hnt]
  have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
    intro heq; rw [heq, rc_immortal_toNat] at hlt; unfold S1_RC_HALF at hlt; omega
  have hneU : s.rc ≠ S1_RC_UNIQUE := by
    intro heq; rw [heq, rc_unique_toNat] at hge2; omega
  have hneZ : s.rc ≠ S1_RC_ZERO := by
    intro heq; rw [heq, rc_zero_toNat] at hge2; omega
  have h1b : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
  have h2b : (s.rc == S1_RC_UNIQUE) = false := beq_false_of_ne hneU
  have h3b : (s.rc == S1_RC_ZERO) = false := beq_false_of_ne hneZ
  have hcb : dropColdBranch s.rc = false := by
    unfold dropColdBranch; simp only [decide_eq_false_iff_not]; omega
  have hsl : dropSignedLtOne s.rc = false := by
    unfold dropSignedLtOne
    simp only [decide_eq_false_iff_not]
    have htoInt : s.rc.toInt = (s.rc.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      unfold S1_RC_HALF at hlt
      have hcond : 2 * s.rc.toNat < 2 ^ 64 := by omega
      simp [hcond]
    omega
  cases hgd : st.flags.dropSlowGuard with
  | true =>
    cases hsb : st.flags.strictBit <;>
      simp [execDropFastGuarded, execDropSlowMode, hntb, hgd, hsb, haud, hget, h1b, h2b, h3b]
  | false =>
    simp [execDropFastGuarded, hntb, hgd, hget, hcb, hsl]

/-- Algebraic Dup-Then-Drop Cancellation Theorem 5.5 (`dup_then_drop_restores_rc_and_liveCount`):
    On any `MemSafeInv` state, duplicating register `idx` and immediately dropping the newly
    pushed handle at `st.regs.length` restores exact `regs`, `liveCount`, `trapped = none`,
    and exact `(rc, state)` of every heap slot (uniformly across NULL, immortal, and mortal
    pointers, in both fast mode and `ZED_RT_STRICT=1`). -/
theorem dup_then_drop_restores_rc_and_liveCount {st : MachineState} {idx : Nat}
    (hinv : MemSafeInv st) (hbound : idx < st.regs.length) (hsafe : SafeDupAt st idx) :
    let st1 := stepDupReg st idx
    let st2 := stepDropReg st1 st.regs.length
    st2.trapped = none ∧
    st2.regs = st.regs ∧
    st2.liveCount = st.liveCount ∧
    (∀ (a : Nat), (st2.mem[a]?.map fun s => (s.rc, s.state)) =
                  (st.mem[a]?.map fun s => (s.rc, s.state))) := by
  dsimp only
  have hinv1 : MemSafeInv (stepDupReg st idx) := stepDupReg_preserves_MemSafeInv hinv hsafe
  have hinv2 : MemSafeInv (stepDropReg (stepDupReg st idx) st.regs.length) :=
    stepDropReg_preserves_MemSafeInv hinv1
  have hnt : st.trapped.isSome = false := by simp [hinv.noTrap]
  cases hreg : st.regs[idx]? with
  | none =>
    have hnone := List.getElem?_eq_none_iff.mp hreg
    omega
  | some p =>
    have hmem : p ∈ st.regs := List.mem_of_getElem? hreg
    have hlast : (st.regs ++ [p])[st.regs.length]? = some p := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    cases p with
    | null =>
      have ⟨hnullDup, _, _, _⟩ := null_is_pure_noop_dup_and_drop st hinv.noTrap
      have hst1 : stepDupReg st idx = { st with regs := st.regs ++ [.null] } := by
        simp [stepDupReg, hnt, hreg, hnullDup]
      have ⟨_, hnullDrop, _, _⟩ := null_is_pure_noop_dup_and_drop st hinv.noTrap
      have hst2 : stepDropReg (stepDupReg st idx) st.regs.length = st := by
        rw [hst1]
        simp only [stepDropReg, hnt, Bool.false_eq_true, ↓reduceIte, hlast, eraseIdx_append_last]
        exact hnullDrop
      rw [hst2]
      exact ⟨hinv.noTrap, rfl, rfl, fun _ => rfl⟩
    | invalid raw =>
      exact False.elim (hinv.noDangling (.invalid raw) hmem)
    | heap a =>
      have hnd := hinv.noDangling (.heap a) hmem
      rcases hnd with ⟨s, hget, hact⟩
      have ha : a < st.mem.length := lt_length_of_getElem?_some hget
      have hwf := hinv.slotsWf a s hget
      simp only [SafeDupAt, hreg, hget] at hsafe
      rcases hact with hlive | himm
      · -- Live mortal slot: `rc` goes `k -> k + 1 -> k` (with `k + 1 ≥ 2`, so no dealloc!)
        simp only [SlotWf, hlive] at hwf
        have hneImm : s.rc ≠ S1_RC_IMMORTAL := by
          intro heq; rw [heq, rc_immortal_toNat] at hwf; unfold S1_RC_HALF at hwf; omega
        have hlt : s.rc.toNat + 1 < S1_RC_HALF := by
          rcases hsafe with h1 | h2
          · exact h1
          · exact False.elim (hneImm h2)
        have hnextNat : (s.rc + S1_RC_STEP).toNat = s.rc.toNat + 1 := mortal_add_one_toNat hlt
        have hcancelRc : (s.rc + S1_RC_STEP) - S1_RC_STEP = s.rc := by
          apply BitVec.eq_of_toNat_eq
          rw [mortal_sub_one_toNat (by omega), hnextNat]
          omega
        have hEqDup : SemanticEquiv (execDupFastGuarded st (.heap a)) (execDupSlowMode st (.heap a)) :=
          dupFast_semEquiv_dupSlow hinv hmem
        have haud : strictAuditPtr st.mem (.heap a) = .ok () :=
          strictAuditPtr_live_mortal_ok hget hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2.1 hwf.2.2.2.2.1
        have hbeqImm : (s.rc == S1_RC_IMMORTAL) = false := beq_false_of_ne hneImm
        have hDupTrap : (execDupFastGuarded st (.heap a)).trapped = none := by
          rw [hEqDup.trappedEq]
          cases hsb : st.flags.strictBit <;>
            simp [execDupSlowMode, hsb, haud, hget, hbeqImm, hinv.noTrap]
        have hDupMem : (execDupFastGuarded st (.heap a)).mem =
            st.mem.set a { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 } := by
          rw [hEqDup.memEq]
          cases hsb : st.flags.strictBit <;>
            simp [execDupSlowMode, hnt, hsb, haud, hget, hbeqImm]
        have hDupRegs : (execDupFastGuarded st (.heap a)).regs = st.regs := by
          rw [hEqDup.regsEq]
          cases hsb : st.flags.strictBit <;>
            simp [execDupSlowMode, hnt, hsb, haud, hget, hbeqImm]
        have hDupLive : (execDupFastGuarded st (.heap a)).liveCount = st.liveCount := by
          rw [hEqDup.liveEq]
          cases hsb : st.flags.strictBit <;>
            simp [execDupSlowMode, hnt, hsb, haud, hget, hbeqImm]
        have hst1Regs : (stepDupReg st idx).regs = st.regs ++ [.heap a] := by
          simp [stepDupReg, hnt, hreg, hDupTrap, hDupRegs]
        have hst1Mem : (stepDupReg st idx).mem =
            st.mem.set a { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 } := by
          simp [stepDupReg, hnt, hreg, hDupTrap, hDupMem]
        have hst1Live : (stepDupReg st idx).liveCount = st.liveCount := by
          simp [stepDupReg, hnt, hreg, hDupTrap, hDupLive]
        have hnt1 : (stepDupReg st idx).trapped.isSome = false := by simp [hinv1.noTrap]
        have hreg1 : (stepDupReg st idx).regs[st.regs.length]? = some (.heap a) := by
          rw [hst1Regs]; exact hlast
        let s1 : HeapSlot := { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 }
        have hget1 : (stepDupReg st idx).mem[a]? = some s1 := by
          rw [hst1Mem, List.getElem?_set_self ha]
        have haud1 : strictAuditPtr (stepDupReg st idx).mem (.heap a) = .ok () :=
          memSafeInv_reg_audit_ok hinv1 hreg1
        let st1' : MachineState := { stepDupReg st idx with regs := st.regs }
        have hst2Def : stepDropReg (stepDupReg st idx) st.regs.length =
            execDropFastGuarded st1' (.heap a) := by
          simp [stepDropReg, hnt1, hst1Regs, eraseIdx_append_last, st1']
        have ⟨hDropMem, hDropRegs, hDropLive⟩ :=
          execDropFastGuarded_shared_mortal_eq (st := st1') (a := a) (s := s1)
            hinv1.noTrap hget1 (by dsimp only [s1]; omega) (by dsimp only [s1]; omega) haud1
        have hFinalMem : (stepDropReg (stepDupReg st idx) st.regs.length).mem =
            st.mem.set a { s1 with rc := s.rc, drops := s.drops + 1 } := by
          rw [hst2Def, hDropMem]
          simp [st1', hst1Mem, s1, hcancelRc]
        refine ⟨hinv2.noTrap, by rw [hst2Def, hDropRegs], by rw [hst2Def, hDropLive, hst1Live], ?_⟩
        intro b
        rw [hFinalMem, getElem?_set_split st.mem a b _ ha]
        by_cases hba : b = a
        · subst hba; simp [hget, s1]
        · simp [hba]
      · -- Immortal static slot: neither dup nor drop touches `mem` or `liveCount`!
        have ⟨hdm, hdl, hdt, _, _, _⟩ := immortal_never_mutated_by_dup_or_drop hinv hget himm
        have hEqDup : SemanticEquiv (execDupFastGuarded st (.heap a)) (execDupSlowMode st (.heap a)) :=
          dupFast_semEquiv_dupSlow hinv hmem
        have hwfImm := hinv.slotsWf a s hget
        simp only [SlotWf, himm] at hwfImm
        have haud : strictAuditPtr st.mem (.heap a) = .ok () :=
          strictAuditPtr_immortal_ok hget hwfImm.1 hwfImm.2.1
        have hDupRegs : (execDupFastGuarded st (.heap a)).regs = st.regs := by
          rw [hEqDup.regsEq]
          cases hsb : st.flags.strictBit <;>
            simp [execDupSlowMode, hnt, hsb, haud, hget, hwfImm.1]
        have hst1Regs : (stepDupReg st idx).regs = st.regs ++ [.heap a] := by
          simp [stepDupReg, hnt, hreg, hdt, hDupRegs]
        have hst1Mem : (stepDupReg st idx).mem = st.mem := by
          simp [stepDupReg, hnt, hreg, hdt, hdm]
        have hst1Live : (stepDupReg st idx).liveCount = st.liveCount := by
          simp [stepDupReg, hnt, hreg, hdt, hdl]
        have hnt1 : (stepDupReg st idx).trapped.isSome = false := by simp [hinv1.noTrap]
        have hreg1 : (stepDupReg st idx).regs[st.regs.length]? = some (.heap a) := by
          rw [hst1Regs]; exact hlast
        have hget1 : (stepDupReg st idx).mem[a]? = some s := by rw [hst1Mem]; exact hget
        have hst1'Inv : MemSafeInv { stepDupReg st idx with regs := st.regs } := by
          refine ⟨hinv1.noTrap, hinv1.slotsWf, ?_, ?_, hinv1.liveExact, hinv1.strictSlab⟩
          · rw [hst1Mem]; exact hinv.noDangling
          · rw [hst1Mem]; exact hinv.rcConserved
        have ⟨_, _, _, hrm, hrl, hrt⟩ :=
          immortal_never_mutated_by_dup_or_drop hst1'Inv hget1 himm
        have hst2Def : stepDropReg (stepDupReg st idx) st.regs.length =
            execDropFastGuarded { stepDupReg st idx with regs := st.regs } (.heap a) := by
          simp [stepDropReg, hnt1, hst1Regs, eraseIdx_append_last]
        have hDropRegs : (execDropFastGuarded { stepDupReg st idx with regs := st.regs } (.heap a)).regs = st.regs := by
          have haud' : strictAuditPtr ({ stepDupReg st idx with regs := st.regs } : MachineState).mem (.heap a) = .ok () := by
            rw [hst1Mem]; exact haud
          have ⟨hcbImm, hslImm⟩ := immortal_drop_guard_classification
          cases hgd : (stepDupReg st idx).flags.dropSlowGuard with
          | true =>
            cases hsb : (stepDupReg st idx).flags.strictBit <;>
              simp [execDropFastGuarded, execDropSlowMode, hnt1, hgd, hsb, haud', hget1, hwfImm.1]
          | false =>
            simp [execDropFastGuarded, hnt1, hgd, hget1, hwfImm.1, hcbImm, hslImm]
        rw [hst2Def]
        refine ⟨hrt, hDropRegs, by rw [hrl, hst1Live], ?_⟩
        intro b
        rw [hrm, hst1Mem]

/-- Master Soundness Theorem 5.6 (`immortal_rc_inline_guard_master_soundness`):
    Starting from `MachineState.init flags` (for ANY `SlowFlags`, normal or `ZED_RT_STRICT=1`),
    any safe trace `prog : List RcInstr` satisfies:
    1. Full `MemSafeInv` (zero traps, valid headers, no dangling pointers, exact global RC
       conservation, exact `liveCount`, and strict-mode slab isolation).
    2. If the trace drains all register handles (`regs = []`), `liveCount = 0` (zero RC leaks)
       and every immortal static slot retains `rc = S1_RC_IMMORTAL`.
    3. Both inline `s1_rc_dup` and inline `s1_rc_drop` are semantically equivalent to their
       slow-mode reference implementations on every in-register pointer. -/
theorem immortal_rc_inline_guard_master_soundness (flags : SlowFlags) (prog : List RcInstr)
    (hsafe : TraceSafe (MachineState.init flags) prog) :
    let final := execTrace (MachineState.init flags) prog
    MemSafeInv final ∧
    (final.regs = [] → final.liveCount = 0) ∧
    (∀ p ∈ final.regs,
      SemanticEquiv (execDupFastGuarded final p) (execDupSlowMode final p) ∧
      SemanticEquiv (execDropFastGuarded final p) (execDropSlowMode final p)) := by
  have hinv := execTrace_preserves_MemSafeInv (MachineState.init flags) prog
    (init_MemSafeInv flags) hsafe
  refine ⟨hinv, ?_, ?_⟩
  · intro hempty
    exact (zero_leak_at_empty_regs hinv hempty).1
  · intro p hp
    exact ⟨dupFast_semEquiv_dupSlow hinv hp, dropFast_semEquiv_dropSlow hinv hp⟩

/-! ============================================================================
    Part 6: Executable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Faulty unguarded `dup` omitting the `NULL` check (`test rp, rp; je done`). -/
def buggyDupNoNullGuard (st : MachineState) (p : PtrVal) : MachineState :=
  match p with
  | .null => { st with trapped := some .nullDerefFault }
  | _ => execDupFastGuarded st p

/-- Faulty unguarded `drop` omitting the `NULL` check (`test rp, rp; je done`). -/
def buggyDropNoNullGuard (st : MachineState) (p : PtrVal) : MachineState :=
  match p with
  | .null => { st with trapped := some .nullDerefFault }
  | _ => execDropFastGuarded st p

/-- Faulty unguarded `dup` omitting the `S1_RC_IMMORTAL` check (`add r10, 1; je done`). -/
def buggyDupNoImmortalGuard (st : MachineState) (a : Nat) : MachineState :=
  match st.mem[a]? with
  | none => { st with trapped := some .unmappedAddr }
  | some s =>
    let s' := { s with rc := s.rc + S1_RC_STEP, dups := s.dups + 1 }
    { st with mem := st.mem.set a s' }

/-- Faulty unguarded `drop` omitting the `S1_RC_IMMORTAL` check (`jl done`). -/
def buggyDropNoImmortalGuard (st : MachineState) (a : Nat) : MachineState :=
  match st.mem[a]? with
  | none => { st with trapped := some .unmappedAddr }
  | some s =>
    if dropColdBranch s.rc then execDropSlowMode st (.heap a)
    else
      let s' := { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
      { st with mem := st.mem.set a s' }

/-- Faulty `drop` using unsigned `jb` (`rc < 1`) instead of `jbe` (`rc ≤ 1`), letting
    `rc = 1` decrement to `0` inline without invoking the cold deallocator. -/
def buggyDropJbInsteadOfJbe (st : MachineState) (a : Nat) : MachineState :=
  match st.mem[a]? with
  | none => { st with trapped := some .unmappedAddr }
  | some s =>
    if s.rc.toNat < 1 then execDropSlowMode st (.heap a)
    else if dropSignedLtOne s.rc then st
    else
      let s' := { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
      { st with mem := st.mem.set a s' }

/-- Faulty `drop` bypassing `g_s1_slow_flags` under `ZED_RT_STRICT=1` (inline fast-path runs
    without `s1_strict_audit_ptr`). -/
def buggyDropBypassStrict (st : MachineState) (p : PtrVal) : MachineState :=
  match p with
  | .null => st
  | .heap a =>
    match st.mem[a]? with
    | none => { st with trapped := some .unmappedAddr }
    | some s =>
      if dropColdBranch s.rc then st
      else if dropSignedLtOne s.rc then st
      else
        let s' := { s with rc := s.rc - S1_RC_STEP, drops := s.drops + 1 }
        { st with mem := st.mem.set a s' }
  | .invalid _ => st

/-- Faulty `dup` bypassing `g_s1_rt_strict_nz` under `ZED_RT_STRICT=1`. -/
def buggyDupBypassStrict (st : MachineState) (p : PtrVal) : MachineState :=
  match p with
  | .null => st
  | .heap a =>
    match st.mem[a]? with
    | none => { st with trapped := some .unmappedAddr }
    | some s =>
      let nextRc := s.rc + S1_RC_STEP
      if nextRc == S1_RC_ZERO then st
      else { st with mem := st.mem.set a { s with rc := nextRc, dups := s.dups + 1 } }
  | .invalid _ => st

/-- Faulty deallocator that pushes onto the slab freelist even under `ZED_RT_STRICT=1`. -/
def buggyDeallocSlabUnderStrict (st : MachineState) (a : Nat) (s : HeapSlot) : MachineState :=
  let s' : HeapSlot := { s with rc := S1_RC_ZERO, state := .freed, drops := s.drops + 1 }
  { st with mem := st.mem.set a s', liveCount := st.liveCount - 1, slabCount := st.slabCount + 1 }

/-- Negative Control 1: Omitting the NULL guard in `s1_rc_dup` causes a null-dereference fault. -/
theorem neg_ctrl_1_dup_unguarded_null_faults :
    ¬ ((buggyDupNoNullGuard (MachineState.init SlowFlags.fast) .null).trapped = none) := by
  decide

/-- Negative Control 2: Omitting the NULL guard in `s1_rc_drop` causes a null-dereference fault. -/
theorem neg_ctrl_2_drop_unguarded_null_faults :
    ¬ ((buggyDropNoNullGuard (MachineState.init SlowFlags.fast) .null).trapped = none) := by
  decide

/-- Negative Control 3: Omitting the `S1_RC_IMMORTAL` guard in `s1_rc_dup` wraps `UINT64_MAX + 1`
    to `0`, destroying immortality and corrupting the static object into a zero-RC slot. -/
theorem neg_ctrl_3_dup_unguarded_immortal_wraps_to_zero :
    let st0 := stepAllocImmortal (MachineState.init SlowFlags.fast) .kStr
    let st1 := buggyDupNoImmortalGuard st0 0
    (st1.mem[0]?.map fun s => s.rc) = some S1_RC_ZERO ∧
    ¬ ((st1.mem[0]?.map fun s => s.rc) = some S1_RC_IMMORTAL) := by
  decide

/-- Negative Control 4: Omitting the `S1_RC_IMMORTAL` guard (`jl done`) in `s1_rc_drop` decrements
    `UINT64_MAX` to `2^64 - 2`, corrupting the immortal sentinel. -/
theorem neg_ctrl_4_drop_unguarded_immortal_corrupts_rc :
    let st0 := stepAllocImmortal (MachineState.init SlowFlags.fast) .kStr
    let st1 := buggyDropNoImmortalGuard st0 0
    (st1.mem[0]?.map fun s => s.rc) = some (BitVec.ofNat 64 (2 ^ 64 - 2)) ∧
    ¬ ((st1.mem[0]?.map fun s => s.rc) = some S1_RC_IMMORTAL) := by
  decide

/-- Negative Control 5: Bypassing `g_s1_slow_flags` under `ZED_RT_STRICT=1` silently misses a
    quarantined tombstone use-after-free, whereas guarded `execDropFastGuarded` traps with
    `.tombstoneUaf`. -/
theorem neg_ctrl_5_strict_bypass_drop_misses_tombstone_uaf :
    let st0 := stepAllocMortal (MachineState.init SlowFlags.strict) .kBox 0
    let st1 := stepDropReg st0 0
    (execDropFastGuarded st1 (.heap 0)).trapped = some .tombstoneUaf ∧
    ¬ ((buggyDropBypassStrict st1 (.heap 0)).trapped = some .tombstoneUaf) := by
  decide

/-- Negative Control 6: Bypassing `g_s1_rt_strict_nz` under `ZED_RT_STRICT=1` silently misses
    a corrupt `S1StrictHdr.magic`, whereas guarded `execDupFastGuarded` traps with `.corruptMagic`. -/
theorem neg_ctrl_6_strict_bypass_dup_misses_corrupt_magic :
    let badSlot : HeapSlot :=
      { rc := BitVec.ofNat 64 2, kind := .kBox, aux := 0,
        magic := BitVec.ofNat 64 0x1234, state := .live, dups := 1, drops := 0 }
    let stBad : MachineState := { MachineState.init SlowFlags.strict with mem := [badSlot], liveCount := 1 }
    (execDupFastGuarded stBad (.heap 0)).trapped = some .corruptMagic ∧
    ¬ ((buggyDupBypassStrict stBad (.heap 0)).trapped = some .corruptMagic) := by
  decide

/-- Negative Control 7: Using `jb` (`rc < 1`) instead of `jbe` (`rc ≤ 1`) in `s1_rc_drop` lets a
    uniquely owned object (`rc = 1`) decrement to `0` inline without calling `execDropZero`,
    leaking `liveCount = 1` while `rc = 0`. -/
theorem neg_ctrl_7_drop_jb_instead_of_jbe_leaks_unique_obj :
    let st0 := stepAllocMortal (MachineState.init SlowFlags.fast) .kBox 0
    let st1 := buggyDropJbInsteadOfJbe st0 0
    st1.liveCount = 1 ∧
    (st1.mem[0]?.map fun s => s.rc) = some S1_RC_ZERO ∧
    ¬ (st1.liveCount = 0) := by
  decide

/-- Negative Control 8: Recycling into the slab freelist under `ZED_RT_STRICT=1` violates
    strict-mode slab isolation (`slabCount = 0`). -/
theorem neg_ctrl_8_strict_slab_reuse_breaks_isolation :
    let st0 := stepAllocMortal (MachineState.init SlowFlags.strict) .kBox 0
    let st1 := buggyDeallocSlabUnderStrict st0 0 (HeapSlot.freshMortal .kBox 0)
    st1.flags.strictBit = true ∧
    ¬ (st1.slabCount = 0) := by
  decide

/-- Negative Control 9: Double-dropping a uniquely owned object under `ZED_RT_STRICT=1` is caught
    deterministically as `.tombstoneUaf` (proving `ZED_RT_STRICT` fail-closed UAF detection). -/
theorem neg_ctrl_9_double_drop_traps_tombstone_under_strict :
    let st0 := stepAllocMortal (MachineState.init SlowFlags.strict) .kArr 0
    let st1 := stepDropReg st0 0
    let st2 := execDropFastGuarded st1 (.heap 0)
    st1.trapped = none ∧
    st2.trapped = some .tombstoneUaf ∧
    ¬ (st2.trapped = none) := by
  decide

/-- Negative Control 10: Duplicating a mortal object at `rc = 2^63 - 1` overflows into `2^63`,
    violating `ValidRcWord` and causing `cmp rc, 1; jl done` to falsely classify it as immortal! -/
theorem neg_ctrl_10_dup_overflow_at_half_breaks_valid_rc :
    let rcMax : BitVec 64 := BitVec.ofNat 64 (2 ^ 63 - 1)
    let rcOvf : BitVec 64 := rcMax + S1_RC_STEP
    ¬ ValidRcWord rcOvf ∧
    dropColdBranch rcOvf = false ∧
    dropSignedLtOne rcOvf = true := by
  refine ⟨?_, by decide, by decide⟩
  intro hv
  rcases hv with hlt | himm
  · have hval : (BitVec.ofNat 64 (2 ^ 63 - 1) + S1_RC_STEP).toNat = 2 ^ 63 := by decide
    rw [hval] at hlt
    unfold S1_RC_HALF at hlt
    omega
  · have hne : BitVec.ofNat 64 (2 ^ 63 - 1) + S1_RC_STEP ≠ S1_RC_IMMORTAL := by decide
    exact hne himm

/-! ============================================================================
    Part 7: Kernel-Checked Boundary Witnesses (`decide`) & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Representative multi-step workload mixing mortal allocations, immortal `.rodata` objects,
    `NULL` pointers, shared `s1_rc_dup`, shared `s1_rc_drop`, and full drain to empty `regs`. -/
def sampleMixedTrace : List RcInstr :=
  [ .allocMortal .kBox 0      -- reg 0 -> slot 0 (mortal, rc=1)
  , .allocImmortal .kStr      -- reg 1 -> slot 1 (immortal, rc=UINT64_MAX)
  , .loadNull                 -- reg 2 -> NULL
  , .dupReg 0                 -- reg 3 -> slot 0 (rc=2)
  , .dupReg 1                 -- reg 4 -> slot 1 (still UINT64_MAX)
  , .dupReg 2                 -- reg 5 -> NULL (pure no-op)
  , .dropReg 5                -- drop NULL
  , .dropReg 4                -- drop immortal (rc unchanged)
  , .dropReg 3                -- drop slot 0 (rc=2 -> 1, fast-path in fast mode)
  , .dropReg 2                -- drop NULL
  , .dropReg 1                -- drop immortal (rc unchanged)
  , .dropReg 0                -- drop slot 0 (rc=1 -> 0, slab in fast mode / quarantine in strict)
  ]

/-- Witness 1 (Fast Mode): `sampleMixedTrace` drains cleanly to `regs = []`, `liveCount = 0`,
    `trapped = none`, immortal slot 1 untouched (`S1_RC_IMMORTAL`), mortal slot 0 freed to slab
    (`slabCount = 1`, `fastPathHits > 0`). -/
theorem witness_1_fast_mode_mixed_trace :
    let st := execTrace (MachineState.init SlowFlags.fast) sampleMixedTrace
    st.trapped = none ∧
    st.regs = [] ∧
    st.liveCount = 0 ∧
    st.slabCount = 1 ∧
    st.quarantineCount = 0 ∧
    st.auditCount = 0 ∧
    st.fastPathHits = 5 ∧
    st.slowPathHits = 1 ∧
    (st.mem[0]?.map fun s => (s.state, s.rc, s.dups, s.drops)) = some (.freed, S1_RC_ZERO, 1, 2) ∧
    (st.mem[1]?.map fun s => (s.state, s.rc, s.dups, s.drops)) = some (.immortalStatic, S1_RC_IMMORTAL, 0, 0) := by
  decide

/-- Witness 2 (`ZED_RT_STRICT=1` Mode): `sampleMixedTrace` drains cleanly to `regs = []`,
    `liveCount = 0`, `trapped = none`, `slabCount = 0` (slab bypassed!), `quarantineCount = 1`
    with `S1_STRICT_TOMBSTONE`, `fastPathHits = 0`, `slowPathHits = 6`, `auditCount = 6`, and
    immortal slot 1 untouched (`S1_RC_IMMORTAL`). -/
theorem witness_2_strict_mode_mixed_trace :
    let st := execTrace (MachineState.init SlowFlags.strict) sampleMixedTrace
    st.trapped = none ∧
    st.regs = [] ∧
    st.liveCount = 0 ∧
    st.slabCount = 0 ∧
    st.quarantineCount = 1 ∧
    st.auditCount = 6 ∧
    st.fastPathHits = 0 ∧
    st.slowPathHits = 6 ∧
    (st.mem[0]?.map fun s => (s.state, s.magic, s.rc, s.dups, s.drops)) =
      some (.quarantined, S1_STRICT_TOMBSTONE, S1_RC_ZERO, 1, 2) ∧
    (st.mem[1]?.map fun s => (s.state, s.rc, s.dups, s.drops)) =
      some (.immortalStatic, S1_RC_IMMORTAL, 0, 0) := by
  decide

/-- Witness 3 (Strict Audit Traps): invalid pointer, corrupt immortal kind, and bad `kStr` aux
    all trap with their exact `StrictTrapReason` codes. -/
theorem witness_3_strict_audit_error_codes :
    strictAuditPtr [] (.invalid (BitVec.ofNat 64 0x7)) = .error .invalidPtr ∧
    strictAuditPtr [HeapSlot.freshImmortal (.kCorrupt 99)] (.heap 0) = .error .corruptImmortalKind ∧
    strictAuditPtr [HeapSlot.freshMortal .kStr 7] (.heap 0) = .error .badStrAux ∧
    strictAuditPtr [HeapSlot.freshMortal .kPair 9] (.heap 0) = .error .badPairAux := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.ImmortalRcInlineGuardSound

/-! ### Zero-Trust Kernel Axiom Audit (`#guard_msgs`) -/

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.add_one_eq_zero_iff_immortal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.add_one_eq_zero_iff_immortal

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.valid_rc_drop_three_way_partition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.valid_rc_drop_three_way_partition

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.stepDupReg_preserves_MemSafeInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.stepDupReg_preserves_MemSafeInv

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.stepDropReg_preserves_MemSafeInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.stepDropReg_preserves_MemSafeInv

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.dupFast_semEquiv_dupSlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.dupFast_semEquiv_dupSlow

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.dropFast_semEquiv_dropSlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.dropFast_semEquiv_dropSlow

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.execTrace_preserves_MemSafeInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.execTrace_preserves_MemSafeInv

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.zero_leak_at_empty_regs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.zero_leak_at_empty_regs

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.dup_then_drop_restores_rc_and_liveCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.dup_then_drop_restores_rc_and_liveCount

/--
info: 'ZedVerify.ImmortalRcInlineGuardSound.immortal_rc_inline_guard_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ImmortalRcInlineGuardSound.immortal_rc_inline_guard_master_soundness
