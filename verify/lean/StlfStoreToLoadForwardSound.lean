/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Exact-Width Straight-Line Store-to-Load Forwarding (STLF),
  Post-RegAlloc Physical-Location STLF, Pre-RegAlloc SSA STLF Compaction,
  and Alias-Guarded Stack Slot Reuse (Constant Spill-Slot Rematerialization,
  CFG-Wide Dead Spill-Store Elimination, Per-Block Dead Register DCE, and
  Fallthrough Jump Elision)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StlfStoreToLoadForwardSound.lean
  Mirrors:
    - `zed/backend/x64_full/stlf.zed`
        (`STLF_OP`, `STLF_K`, `StlfStream`, `StlfTable`, `is_valid_stlf_width`,
         `byte_ranges_overlap`, `bases_may_alias`, `store_conflicts_entry`,
         `stlf_empty_table`, `stlf_prune_conflicts` (former stlf_keep_slots removed/refactored),
         `stlf_put_slot`, `stlf_record_store`, `stlf_lookup_load`,
         `is_stream_barrier`, `x64_stlf_analyze_stream`, `stlf_vloc`,
         `is_caller_saved_gpr_loc`, `stlf_prune_clobbered`,
         `x64_stlf_analyze_ir_aliased`, `x64_stlf_analyze_ir_ra`,
         `stlf_find_opt_fwds`, `stlf_compact_ir`, `x64_stlf_optimize_ir`)
    - `zed/backend/x64_full/x64_pmu_opt_helpers.zed`
        (`MachCfg`, `x64_mach_build_cfg`, `collect_spill_slots`, `build_blk_ud`,
         `solve_spill_liveness`, `x64_mach_spill_dse`, `x64_mach_dead_reg_dce`;
         former reg_rw_info removed/refactored)
    - `zed/backend/x64_full/x64_v4_pmu_opt_ext.zed` (`step_kregs`, `x64_mach_const_slot_remat`)
    - `zed/backend/x64_full/x64_v6_superopt_avx_ext.zed` (`scan_const_slots`)
    - `zed/backend/x64_full/x64_loop_mach_opt.zed` (`x64_mach_drop_fallthrough_jmps`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Architectural Register Constants, Little-Endian Byte-Addressed Memory
             Semantics, and Exact STLF Width / Overlap / Alias Predicates
    Part 2 — Bounded 16-Slot `StlfTable`, FIFO Eviction, and Straight-Line Stream
             STLF Soundness (`x64_stlf_analyze_stream`)
    Part 3 — Post-RegAlloc Physical-Location STLF Soundness (`x64_stlf_analyze_ir_ra`,
             `stlf_vloc`, `stlf_prune_clobbered`, checked-int caller-saved clobbers)
    Part 4 — Pre-RegAlloc Low-ZIR STLF, Load-to-Load Forwarding, `@cryptosafe`
             Guard, Type/Secret Guards, and SSA Compaction (`x64_stlf_optimize_ir`)
    Part 5 — Alias-Guarded Stack Slot Reuse: Single-Write Constant `[rbp - off]`
             Spill-Slot Rematerialization (`x64_mach_const_slot_remat`)
    Part 6 — CFG-Wide Backward Dead Spill-Store Elimination (`x64_mach_spill_dse`),
             Per-Block Dead Register & Dead-Flags DCE (`x64_mach_dead_reg_dce`),
             and Fallthrough Jump Elision (`x64_mach_drop_fallthrough_jmps`)
    Part 7 — 10 Constructive Negative-Control Counterexample Theorems (`¬ ...`)
             Proving Strict Necessity of Every Guard & Precondition
    Part 8 — Kernel-Checked Executable Positive Witnesses

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StlfStoreToLoadForwardSound.lean
-/

namespace ZedVerify.StlfStoreToLoadForwardSound

/-! ============================================================================
    Part 1: Architectural Registers, Byte-Addressed Memory & STLF Predicates
    ============================================================================ -/

/-- Architectural x86-64 64-bit GPR indices matching `REG` in `zed/backend/x64_full/inst.zed`. -/
def REG_RAX : Fin 16 := ⟨0, by decide⟩
def REG_RCX : Fin 16 := ⟨1, by decide⟩
def REG_RDX : Fin 16 := ⟨2, by decide⟩
def REG_RBX : Fin 16 := ⟨3, by decide⟩
def REG_RSP : Fin 16 := ⟨4, by decide⟩
def REG_RBP : Fin 16 := ⟨5, by decide⟩
def REG_RSI : Fin 16 := ⟨6, by decide⟩
def REG_RDI : Fin 16 := ⟨7, by decide⟩
def REG_R8  : Fin 16 := ⟨8, by decide⟩
def REG_R9  : Fin 16 := ⟨9, by decide⟩
def REG_R10 : Fin 16 := ⟨10, by decide⟩
def REG_R11 : Fin 16 := ⟨11, by decide⟩
def REG_R12 : Fin 16 := ⟨12, by decide⟩
def REG_R13 : Fin 16 := ⟨13, by decide⟩
def REG_R14 : Fin 16 := ⟨14, by decide⟩
def REG_R15 : Fin 16 := ⟨15, by decide⟩

/-- Frame/stack pointer predicate matching `is_fp` in `x64_pmu_opt_helpers.zed`. -/
def isFp (r : Fin 16) : Bool :=
  r == REG_RBP || r == REG_RSP

/-- System V AMD64 caller-saved GPR predicate matching `is_caller_saved_gpr_loc` in `stlf.zed`
    and `is_caller_gpr` in `x64_pmu_opt_helpers.zed`. -/
def isCallerSavedGpr (r : Fin 16) : Bool :=
  r != REG_RBX && r != REG_RSP && r != REG_RBP &&
  r != REG_R12 && r != REG_R13 && r != REG_R14 && r != REG_R15

/-- Frame/stack pointers are never caller-saved. -/
theorem isFp_implies_not_callerSaved :
    ∀ r : Fin 16, isFp r = true → isCallerSavedGpr r = false := by
  decide

/-- Functional update on a 16-entry register file. -/
def updReg (f : Fin 16 → Int) (r : Fin 16) (v : Int) : Fin 16 → Int :=
  fun x => if x == r then v else f x

theorem updReg_eq (f : Fin 16 → Int) (r : Fin 16) (v : Int) :
    updReg f r v r = v := by
  simp [updReg]

theorem updReg_ne (f : Fin 16 → Int) (r q : Fin 16) (v : Int) (hNe : q ≠ r) :
    updReg f r v q = f q := by
  simp [updReg, beq_false_of_ne hNe]

theorem updReg_overwrite (f : Fin 16 → Int) (r : Fin 16) (v1 v2 : Int) :
    updReg (updReg f r v1) r v2 = updReg f r v2 := by
  funext x
  by_cases hx : x = r
  · subst hx; simp [updReg]
  · simp [updReg, beq_false_of_ne hx]

theorem updReg_commute (f : Fin 16 → Int) (r1 r2 : Fin 16) (v1 v2 : Int) (hNe : r1 ≠ r2) :
    updReg (updReg f r1 v1) r2 v2 = updReg (updReg f r2 v2) r1 v1 := by
  funext x
  by_cases h1 : x = r1
  · subst h1; simp [updReg, beq_false_of_ne hNe]
  · by_cases h2 : x = r2
    · subst h2; simp [updReg, beq_false_of_ne h1]
    · simp [updReg, beq_false_of_ne h1, beq_false_of_ne h2]

/-! ### Little-Endian Byte-Addressed Memory Model -/

/-- Byte-addressed flat memory mapping 64-bit addresses to byte values (`0..255`). -/
abbrev Mem := Int → Nat

/-- Extracts the `k`-th little-endian byte (`0..255`) of an integer value `v`
    using Euclidean unsigned two's-complement projection. -/
def byteAt (v : Int) (k : Nat) : Nat :=
  ((v / ((256 ^ k : Nat) : Int)) % 256).toNat

/-- Truncates integer `v` to its low `sz` little-endian bytes (`0 ≤ result < 256^sz`). -/
def truncWidth (v : Int) (sz : Nat) : Nat :=
  (v % ((256 ^ sz : Nat) : Int)).toNat

/-- Reads `sz` consecutive little-endian bytes from `m` over `[addr, addr + sz)`. -/
def readSpan (m : Mem) (addr : Int) : Nat → Nat
  | 0 => 0
  | sz + 1 => m addr + 256 * readSpan m (addr + 1) sz

/-- Writes `sz` consecutive little-endian bytes of `val` into `m` over `[addr, addr + sz)`. -/
def writeSpan (m : Mem) (addr val : Int) (sz : Nat) : Mem :=
  fun a =>
    if addr ≤ a ∧ a < addr + (sz : Int) then
      byteAt val (a - addr).toNat
    else
      m a

theorem byteAt_lt_256 (v : Int) (k : Nat) : byteAt v k < 256 := by
  unfold byteAt
  have hPos : (0 : Int) < 256 := by omega
  have hGe : 0 ≤ (v / ((256 ^ k : Nat) : Int)) % 256 := Int.emod_nonneg _ (by omega)
  have hLt : (v / ((256 ^ k : Nat) : Int)) % 256 < 256 := Int.emod_lt_of_pos _ hPos
  omega

theorem readSpan_congr (m1 m2 : Mem) (addr : Int) :
    ∀ (sz : Nat),
      (∀ a : Int, addr ≤ a → a < addr + (sz : Int) → m1 a = m2 a) →
      readSpan m1 addr sz = readSpan m2 addr sz := by
  intro sz
  induction sz generalizing addr with
  | zero => intro _; rfl
  | succ k ih =>
    intro hEq
    simp only [readSpan]
    have hHead : m1 addr = m2 addr := hEq addr (by omega) (by omega)
    have hTail : readSpan m1 (addr + 1) k = readSpan m2 (addr + 1) k :=
      ih (addr + 1) (fun a ha1 ha2 => hEq a (by omega) (by omega))
    rw [hHead, hTail]

/-- Reading from `[rAddr, rAddr + rSz)` after writing a disjoint span `[wAddr, wAddr + wSz)`
    returns the exact same value as before the write. -/
theorem readSpan_writeSpan_disjoint (m : Mem) (wAddr wVal rAddr : Int) (wSz rSz : Nat)
    (hDisj : wAddr + (wSz : Int) ≤ rAddr ∨ rAddr + (rSz : Int) ≤ wAddr) :
    readSpan (writeSpan m wAddr wVal wSz) rAddr rSz = readSpan m rAddr rSz := by
  apply readSpan_congr
  intro a ha1 ha2
  unfold writeSpan
  have hNot : ¬ (wAddr ≤ a ∧ a < wAddr + (wSz : Int)) := by omega
  simp [hNot]

/-- Helper: Euclidean modulus decomposition by `256 * m` for `m > 0`. -/
private theorem emod_256_mul (q m : Int) (hm : 0 < m) :
    q % (256 * m) = q % 256 + 256 * ((q / 256) % m) := by
  have h1 : 256 * (q / 256) + q % 256 = q := by omega
  have h2 : m * ((q / 256) / m) + (q / 256) % m = q / 256 := Int.mul_ediv_add_emod (q / 256) m
  have h3 : q = (256 * m) * ((q / 256) / m) + (q % 256 + 256 * ((q / 256) % m)) := by
    have hmul : 256 * (q / 256) = 256 * (m * ((q / 256) / m) + (q / 256) % m) := by
      rw [h2]
    have hassoc : 256 * (m * ((q / 256) / m)) = (256 * m) * ((q / 256) / m) := by
      rw [Int.mul_assoc]
    have hdist : 256 * (m * ((q / 256) / m) + (q / 256) % m) =
        256 * (m * ((q / 256) / m)) + 256 * ((q / 256) % m) := Int.mul_add _ _ _
    omega
  have hR1 : 0 ≤ q % 256 := Int.emod_nonneg q (by omega)
  have hR2 : q % 256 < 256 := Int.emod_lt_of_pos q (by omega)
  have hR3 : 0 ≤ (q / 256) % m := Int.emod_nonneg _ (by omega)
  have hR4 : (q / 256) % m < m := Int.emod_lt_of_pos _ hm
  have hRemLo : 0 ≤ q % 256 + 256 * ((q / 256) % m) := by omega
  have hRemHi : q % 256 + 256 * ((q / 256) % m) < 256 * m := by omega
  calc
    q % (256 * m)
      = ((256 * m) * ((q / 256) / m) + (q % 256 + 256 * ((q / 256) % m))) % (256 * m) := by
          rw [← h3]
    _ = (q % 256 + 256 * ((q / 256) % m)) % (256 * m) := Int.mul_add_emod_self_left _ _ _
    _ = q % 256 + 256 * ((q / 256) % m) := Int.emod_eq_of_lt hRemLo hRemHi

/-- Helper: reading `sz` bytes starting at `addr + off` from a `writeSpan` at `addr`
    with total size `off + sz` reconstructs `(val / 256^off) mod 256^sz`. -/
private theorem readSpan_writeSpan_shift (m : Mem) (addr val : Int) (total : Nat) :
    ∀ (sz off : Nat), off + sz ≤ total →
      readSpan (writeSpan m addr val total) (addr + (off : Int)) sz =
        ((val / ((256 ^ off : Nat) : Int)) % ((256 ^ sz : Nat) : Int)).toNat := by
  intro sz
  induction sz with
  | zero =>
    intro off _
    simp [readSpan, Int.emod_one]
  | succ k ih =>
    intro off hLe
    simp only [readSpan]
    have hIn : addr ≤ addr + (off : Int) ∧ addr + (off : Int) < addr + (total : Int) := by omega
    have hDiff : (addr + (off : Int) - addr).toNat = off := by omega
    have hHead : writeSpan m addr val total (addr + (off : Int)) = byteAt val off := by
      unfold writeSpan
      simp [hIn, hDiff]
    have hNextAddr : addr + (off : Int) + 1 = addr + ((off + 1 : Nat) : Int) := by omega
    rw [hHead, hNextAddr, ih (off + 1) (by omega)]
    unfold byteAt
    have hPowOffNonNeg : (0 : Int) ≤ ((256 ^ off : Nat) : Int) := Int.natCast_nonneg _
    have hPowKPos : (0 : Int) < ((256 ^ k : Nat) : Int) := by
      have : 0 < 256 ^ k := Nat.pow_pos (by omega)
      omega
    have hPowSucc : ((256 ^ (k + 1) : Nat) : Int) = 256 * ((256 ^ k : Nat) : Int) := by
      have : 256 ^ (k + 1) = 256 * 256 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hPowOffSucc : ((256 ^ (off + 1) : Nat) : Int) = ((256 ^ off : Nat) : Int) * 256 := by
      have : 256 ^ (off + 1) = 256 ^ off * 256 := Nat.pow_succ 256 off
      omega
    have hDivStep :
        val / ((256 ^ (off + 1) : Nat) : Int) =
          (val / ((256 ^ off : Nat) : Int)) / 256 := by
      rw [hPowOffSucc]
      exact (Int.ediv_ediv_of_nonneg (x := val) (y := ((256 ^ off : Nat) : Int)) (z := 256) hPowOffNonNeg).symm
    rw [hDivStep, hPowSucc, emod_256_mul _ _ hPowKPos]
    have hA : 0 ≤ (val / ((256 ^ off : Nat) : Int)) % 256 := Int.emod_nonneg _ (by omega)
    have hB : 0 ≤ ((val / ((256 ^ off : Nat) : Int)) / 256) % ((256 ^ k : Nat) : Int) :=
      Int.emod_nonneg _ (by omega)
    omega

/-- Exact-width store-to-load round-trip theorem:
    reading `sz` bytes from `addr` immediately after writing `val` of width `sz` to `addr`
    yields `truncWidth val sz`. -/
theorem readSpan_writeSpan_exact (m : Mem) (addr val : Int) (sz : Nat) :
    readSpan (writeSpan m addr val sz) addr sz = truncWidth val sz := by
  have h := readSpan_writeSpan_shift m addr val sz sz 0 (by omega)
  have hAddr : addr + ((0 : Nat) : Int) = addr := by omega
  have hPow : ((256 ^ 0 : Nat) : Int) = 1 := rfl
  rw [hAddr, hPow, Int.ediv_one] at h
  exact h

/-- Overwriting the exact same span shadows the earlier store completely. -/
theorem writeSpan_overwrite_same (m : Mem) (addr v1 v2 : Int) (sz : Nat) :
    writeSpan (writeSpan m addr v1 sz) addr v2 sz = writeSpan m addr v2 sz := by
  funext a
  unfold writeSpan
  by_cases h : addr ≤ a ∧ a < addr + (sz : Int)
  · simp [h]
  · simp [h]

/-- Disjoint byte-range writes commute at the byte level. -/
theorem writeSpan_commute_disjoint (m : Mem) (a1 v1 a2 v2 : Int) (s1 s2 : Nat)
    (hDisj : a1 + (s1 : Int) ≤ a2 ∨ a2 + (s2 : Int) ≤ a1) :
    writeSpan (writeSpan m a1 v1 s1) a2 v2 s2 = writeSpan (writeSpan m a2 v2 s2) a1 v1 s1 := by
  funext a
  unfold writeSpan
  by_cases h1 : a1 ≤ a ∧ a < a1 + (s1 : Int)
  · have h2 : ¬ (a2 ≤ a ∧ a < a2 + (s2 : Int)) := by omega
    simp [h1, h2]
  · by_cases h2 : a2 ≤ a ∧ a < a2 + (s2 : Int)
    · simp [h1, h2]
    · simp [h1, h2]

/-! ### Exact STLF Predicates Mirroring `zed/backend/x64_full/stlf.zed` -/

/-- Structural constants matching `STLF_K` in `stlf.zed`. -/
def STLF_NO_FWD       : Int := -1
def STLF_MAX_SLOTS    : Nat := 16
def STLF_INVALID_BASE : Int := -1
def STLF_ALIAS_UNK    : Int := 0

/-- Returns `true` iff `width` is a supported exact scalar load/store width (`1`, `2`, `4`, or `8`),
    matching `is_valid_stlf_width` in `stlf.zed`. -/
def isValidStlfWidth (width : Int) : Bool :=
  width == 1 || width == 2 || width == 4 || width == 8

theorem isValidStlfWidth_pos (w : Int) (h : isValidStlfWidth w = true) : 0 < w := by
  unfold isValidStlfWidth at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

theorem isValidStlfWidth_toNat_cast (w : Int) (h : isValidStlfWidth w = true) :
    (w.toNat : Int) = w := by
  have hp := isValidStlfWidth_pos w h
  omega

/-- Returns `true` iff `[offA, offA + wA)` and `[offB, offB + wB)` overlap by `>= 1` byte,
    fail-closing to `true` when either width is `<= 0`. Matches `byte_ranges_overlap`. -/
def byteRangesOverlap (offA wA offB wB : Int) : Bool :=
  if wA ≤ 0 || wB ≤ 0 then
    true
  else
    decide (offA < offB + wB ∧ offB < offA + wA)

theorem byteRangesOverlap_symm (o1 w1 o2 w2 : Int) :
    byteRangesOverlap o1 w1 o2 w2 = byteRangesOverlap o2 w2 o1 w1 := by
  unfold byteRangesOverlap
  by_cases h1 : w1 ≤ 0
  · by_cases h2 : w2 ≤ 0 <;> simp [h1, h2]
  · by_cases h2 : w2 ≤ 0
    · simp [h1, h2]
    · simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : o1 < o2 + w2 ∧ o2 < o1 + w1
      · simp [ha]
      · simp only [ha, decide_false]
        have hb : ¬ (o2 < o1 + w1 ∧ o1 < o2 + w2) := fun h => ha ⟨h.2, h.1⟩
        simp [hb]

theorem byteRangesOverlap_refl (o w : Int) :
    byteRangesOverlap o w o w = true := by
  unfold byteRangesOverlap
  by_cases hw : w ≤ 0
  · simp [hw]
  · simp [hw]; omega

/-- When `byteRangesOverlap` returns `false`, both widths are positive and the half-open
    intervals `[o1, o1 + w1)` and `[o2, o2 + w2)` are strictly disjoint. -/
theorem byteRangesOverlap_false_implies_disjoint (o1 w1 o2 w2 : Int)
    (h : byteRangesOverlap o1 w1 o2 w2 = false) :
    0 < w1 ∧ 0 < w2 ∧ (o1 + w1 ≤ o2 ∨ o2 + w2 ≤ o1) := by
  unfold byteRangesOverlap at h
  by_cases h1 : w1 ≤ 0
  · simp [h1] at h
  · by_cases h2 : w2 ≤ 0
    · simp [h1, h2] at h
    · simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false_iff_not] at h
      omega

/-- Conservative alias predicate matching `bases_may_alias` in `stlf.zed`:
    distinct non-negative bases are disjoint ONLY when both carry distinct positive alias IDs. -/
def basesMayAlias (baseA aliasA baseB aliasB : Int) : Bool :=
  if baseA < 0 || baseB < 0 || baseA == baseB then
    true
  else
    !(decide (aliasA > 0 ∧ aliasB > 0 ∧ aliasA ≠ aliasB))

theorem basesMayAlias_symm (b1 a1 b2 a2 : Int) :
    basesMayAlias b1 a1 b2 a2 = basesMayAlias b2 a2 b1 a1 := by
  unfold basesMayAlias
  by_cases hb1 : b1 < 0
  · simp [hb1]
  · by_cases hb2 : b2 < 0
    · simp [hb1, hb2]
    · by_cases heq : b1 = b2
      · subst heq; simp [hb1]
      · have hne : b2 ≠ b1 := fun h => heq h.symm
        simp only [hb1, hb2, beq_false_of_ne heq, beq_false_of_ne hne,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases ha : a1 > 0 ∧ a2 > 0 ∧ a1 ≠ a2
        · have hb : a2 > 0 ∧ a1 > 0 ∧ a2 ≠ a1 := ⟨ha.2.1, ha.1, fun h => ha.2.2 h.symm⟩
          simp [ha, hb]
        · have hb : ¬ (a2 > 0 ∧ a1 > 0 ∧ a2 ≠ a1) :=
            fun h => ha ⟨h.2.1, h.1, fun he => h.2.2 he.symm⟩
          simp [ha, hb]

theorem basesMayAlias_refl (b a : Int) :
    basesMayAlias b a b a = true := by
  unfold basesMayAlias
  simp

theorem basesMayAlias_false_spec (b1 a1 b2 a2 : Int)
    (h : basesMayAlias b1 a1 b2 a2 = false) :
    0 ≤ b1 ∧ 0 ≤ b2 ∧ b1 ≠ b2 ∧ 0 < a1 ∧ 0 < a2 ∧ a1 ≠ a2 := by
  unfold basesMayAlias at h
  by_cases hb1 : b1 < 0
  · simp [hb1] at h
  · by_cases hb2 : b2 < 0
    · simp [hb1, hb2] at h
    · by_cases heq : b1 = b2
      · subst heq; simp [hb1] at h
      · simp only [hb1, hb2, beq_false_of_ne heq, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false', decide_eq_true_eq] at h
        omega

/-- Returns `true` iff store `(stBase, stOff, stW, stAlias)` invalidates tracked entry
    `(eBase, eOff, eW, eAlias)`. Matches `store_conflicts_entry` in `stlf.zed`. -/
def storeConflictsEntry
    (stBase stOff stW stAlias eBase eOff eW eAlias : Int) : Bool :=
  if stBase < 0 || eBase < 0 || !isValidStlfWidth stW || !isValidStlfWidth eW then
    true
  else if stBase == eBase then
    byteRangesOverlap stOff stW eOff eW
  else
    basesMayAlias stBase stAlias eBase eAlias

theorem storeConflictsEntry_symm
    (b1 o1 w1 a1 b2 o2 w2 a2 : Int) :
    storeConflictsEntry b1 o1 w1 a1 b2 o2 w2 a2 =
    storeConflictsEntry b2 o2 w2 a2 b1 o1 w1 a1 := by
  unfold storeConflictsEntry
  by_cases hb1 : b1 < 0
  · simp [hb1]
  · by_cases hb2 : b2 < 0
    · simp [hb1, hb2]
    · cases hw1 : isValidStlfWidth w1
      · simp [hb1, hb2]
      · cases hw2 : isValidStlfWidth w2
        · simp [hb1, hb2]
        · simp only [hb1, hb2, decide_false, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte]
          by_cases heq : b1 = b2
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte]
            exact byteRangesOverlap_symm o1 w1 o2 w2
          · have hne : b2 ≠ b1 := fun h => heq h.symm
            simp only [beq_false_of_ne heq, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
            exact basesMayAlias_symm b1 a1 b2 a2

/-- Semantic alias-partition soundness hypothesis:
    whenever two accesses carry distinct positive alias IDs (`a1 > 0, a2 > 0, a1 ≠ a2`)
    and valid positive widths (`w1, w2`), their concrete byte spans
    `[baseAddr b1 + o1, baseAddr b1 + o1 + w1)` and `[baseAddr b2 + o2, baseAddr b2 + o2 + w2)`
    do not overlap. -/
def AliasPartitionSound (baseAddr : Int → Int) : Prop :=
  ∀ (b1 o1 w1 a1 b2 o2 w2 a2 : Int),
    0 ≤ b1 → 0 ≤ b2 →
    isValidStlfWidth w1 = true → isValidStlfWidth w2 = true →
    0 < a1 → 0 < a2 → a1 ≠ a2 →
    (baseAddr b1 + o1 + w1 ≤ baseAddr b2 + o2 ∨ baseAddr b2 + o2 + w2 ≤ baseAddr b1 + o1)

/-- Core conflict-freedom soundness theorem:
    if `storeConflictsEntry` returns `false`, then under `AliasPartitionSound`, the concrete
    byte ranges of the store and the tracked entry are strictly disjoint. -/
theorem storeConflictsEntry_false_implies_disjoint_addrs
    (baseAddr : Int → Int) (hAlias : AliasPartitionSound baseAddr)
    (stBase stOff stW stAlias eBase eOff eW eAlias : Int)
    (hNoConflict : storeConflictsEntry stBase stOff stW stAlias eBase eOff eW eAlias = false) :
    (baseAddr stBase + stOff + (stW.toNat : Int) ≤ baseAddr eBase + eOff ∨
     baseAddr eBase + eOff + (eW.toNat : Int) ≤ baseAddr stBase + stOff) := by
  unfold storeConflictsEntry at hNoConflict
  by_cases hSb : stBase < 0
  · simp [hSb] at hNoConflict
  · by_cases hEb : eBase < 0
    · simp [hSb, hEb] at hNoConflict
    · cases hSw : isValidStlfWidth stW
      · simp [hSb, hEb, hSw] at hNoConflict
      · cases hEw : isValidStlfWidth eW
        · simp [hSb, hEb, hSw, hEw] at hNoConflict
        · simp only [hSb, hEb, hSw, hEw, decide_false, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte] at hNoConflict
          have hCastS := isValidStlfWidth_toNat_cast stW hSw
          have hCastE := isValidStlfWidth_toNat_cast eW hEw
          rw [hCastS, hCastE]
          by_cases hEq : stBase = eBase
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte] at hNoConflict
            have ⟨_, _, hDisj⟩ := byteRangesOverlap_false_implies_disjoint stOff stW eOff eW hNoConflict
            omega
          · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hNoConflict
            have ⟨_, _, _, hA1, hA2, hANe⟩ :=
              basesMayAlias_false_spec stBase stAlias eBase eAlias hNoConflict
            exact hAlias stBase stOff stW stAlias eBase eOff eW eAlias
              (by omega) (by omega) hSw hEw hA1 hA2 hANe

/-! ============================================================================
    Part 2: Bounded 16-Slot `StlfTable` & Straight-Line Stream STLF Soundness
    ============================================================================ -/

/-- A single tracked store entry inside `StlfTable`. -/
structure StlfEntry where
  base   : Int
  offset : Int
  width  : Int
  val    : Int
  alias  : Int
  deriving DecidableEq, Repr

/-- Bounded active-store window within a single straight-line basic block (`<= 16` live slots),
    mirroring `StlfTable` in `zed/backend/x64_full/stlf.zed`. -/
structure StlfTable where
  blk       : Int
  nextEvict : Nat
  entries   : List StlfEntry
  deriving DecidableEq, Repr

/-- Constructs an empty bounded STLF table anchored to basic block `blk`. -/
def stlfEmptyTable (blk : Int) : StlfTable :=
  { blk := blk, nextEvict := 0, entries := [] }

/-- Drops every tracked store invalidated by `(stBase, stOff, stW, stAlias)`,
    mirroring `stlf_prune_conflicts` in `stlf.zed`. -/
def stlfPruneConflicts (tbl : StlfTable) (stBase stOff stW stAlias : Int) : StlfTable :=
  let kept := tbl.entries.filter (fun e =>
    !storeConflictsEntry stBase stOff stW stAlias e.base e.offset e.width e.alias)
  { blk := tbl.blk
    nextEvict := if kept.length < STLF_MAX_SLOTS then 0 else tbl.nextEvict % STLF_MAX_SLOTS
    entries := kept }

/-- Inserts an entry into `tbl` with bounded FIFO eviction at `STLF_MAX_SLOTS = 16`,
    mirroring `stlf_put_slot` in `stlf.zed`. -/
def stlfPutSlot (tbl : StlfTable) (e : StlfEntry) : StlfTable :=
  if tbl.entries.length < STLF_MAX_SLOTS then
    { blk := tbl.blk
      nextEvict := tbl.nextEvict
      entries := tbl.entries ++ [e] }
  else
    let slot := tbl.nextEvict % STLF_MAX_SLOTS
    { blk := tbl.blk
      nextEvict := (slot + 1) % STLF_MAX_SLOTS
      entries := tbl.entries.set slot e }

/-- Records a store into `tbl`, pruning conflicting entries first and fail-closing on invalid inputs.
    Mirrors `stlf_record_store` in `stlf.zed`. -/
def stlfRecordStore (tbl : StlfTable) (base offset width val alias : Int) : StlfTable :=
  if base < 0 || !isValidStlfWidth width || val < 0 then
    stlfEmptyTable tbl.blk
  else
    stlfPutSlot (stlfPruneConflicts tbl base offset width alias)
      { base := base, offset := offset, width := width, val := val, alias := alias }

/-- Looks up an exact `(base, offset, width)` forwarding candidate in `tbl`, returning `STLF_NO_FWD` (`-1`)
    if absent or invalid. Mirrors `stlf_lookup_load` in `stlf.zed`. -/
def stlfLookupEntries (entries : List StlfEntry) (base offset width : Int) : Int :=
  match entries with
  | [] => STLF_NO_FWD
  | e :: rest =>
    if e.base == base && e.offset == offset && e.width == width then
      e.val
    else
      stlfLookupEntries rest base offset width

def stlfLookupLoad (tbl : StlfTable) (base offset width : Int) : Int :=
  if base < 0 || !isValidStlfWidth width then
    STLF_NO_FWD
  else
    stlfLookupEntries tbl.entries base offset width

theorem stlfPruneConflicts_blk (tbl : StlfTable) (b o w a : Int) :
    (stlfPruneConflicts tbl b o w a).blk = tbl.blk := rfl

theorem stlfPutSlot_blk (tbl : StlfTable) (e : StlfEntry) :
    (stlfPutSlot tbl e).blk = tbl.blk := by
  unfold stlfPutSlot
  split <;> rfl

theorem stlfRecordStore_blk (tbl : StlfTable) (b o w v a : Int) :
    (stlfRecordStore tbl b o w v a).blk = tbl.blk := by
  unfold stlfRecordStore
  split
  · rfl
  · rw [stlfPutSlot_blk, stlfPruneConflicts_blk]

/-- Capacity bound preservation for `stlfPruneConflicts`. -/
theorem stlfPruneConflicts_len_le (tbl : StlfTable) (b o w a : Int) :
    (stlfPruneConflicts tbl b o w a).entries.length ≤ tbl.entries.length := by
  unfold stlfPruneConflicts
  exact List.length_filter_le _ _

/-- Capacity bound preservation (`≤ 16`) for `stlfPutSlot`. -/
theorem stlfPutSlot_len_le (tbl : StlfTable) (e : StlfEntry)
    (hLen : tbl.entries.length ≤ STLF_MAX_SLOTS) :
    (stlfPutSlot tbl e).entries.length ≤ STLF_MAX_SLOTS := by
  unfold stlfPutSlot
  split
  · rename_i hLt
    simp only [List.length_append, List.length_singleton]
    omega
  · simp only [List.length_set]
    exact hLen

/-- Capacity bound preservation (`≤ 16`) for `stlfRecordStore`. -/
theorem stlfRecordStore_len_le (tbl : StlfTable) (b o w v a : Int)
    (hLen : tbl.entries.length ≤ STLF_MAX_SLOTS) :
    (stlfRecordStore tbl b o w v a).entries.length ≤ STLF_MAX_SLOTS := by
  unfold stlfRecordStore
  split
  · simp [stlfEmptyTable, STLF_MAX_SLOTS]
  · apply stlfPutSlot_len_le
    exact Nat.le_trans (stlfPruneConflicts_len_le tbl b o w a) hLen

/-- Helper: membership in `List.set l i e` implies `x = e` or `x ∈ l`. -/
private theorem mem_of_mem_list_set {α : Type} :
    ∀ (l : List α) (i : Nat) (e x : α), x ∈ l.set i e → x = e ∨ x ∈ l
  | [], _, _, _, h => by simp at h
  | _ :: tl, 0, e, x, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    cases h with
    | inl hEq => exact Or.inl hEq
    | inr hTl => exact Or.inr (List.mem_cons_of_mem _ hTl)
  | hd :: tl, i + 1, e, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    cases h with
    | inl hHd => exact Or.inr (hHd ▸ List.mem_cons_self)
    | inr hRec =>
      cases mem_of_mem_list_set tl i e x hRec with
      | inl hEq => exact Or.inl hEq
      | inr hTl => exact Or.inr (List.mem_cons_of_mem _ hTl)

/-- Membership characterization of `stlfPutSlot`. -/
theorem mem_stlfPutSlot_implies (tbl : StlfTable) (e x : StlfEntry)
    (hMem : x ∈ (stlfPutSlot tbl e).entries) :
    x = e ∨ x ∈ tbl.entries := by
  unfold stlfPutSlot at hMem
  split at hMem
  · simp only [List.mem_append, List.mem_singleton] at hMem
    cases hMem with
    | inl h => exact Or.inr h
    | inr h => exact Or.inl h
  · exact mem_of_mem_list_set tbl.entries _ e x hMem

/-- Lookup hit implies membership of a matching entry in `entries`. -/
theorem stlfLookupEntries_hit (entries : List StlfEntry) (base offset width : Int)
    (hAllNonNeg : ∀ e ∈ entries, 0 ≤ e.val)
    (hHit : stlfLookupEntries entries base offset width ≠ STLF_NO_FWD) :
    ∃ e ∈ entries, e.base = base ∧ e.offset = offset ∧ e.width = width ∧
      e.val = stlfLookupEntries entries base offset width := by
  induction entries with
  | nil =>
    simp [stlfLookupEntries] at hHit
  | cons hd tl ih =>
    unfold stlfLookupEntries at hHit ⊢
    by_cases hMatch : (hd.base == base && hd.offset == offset && hd.width == width) = true
    · simp only [hMatch]
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      exact ⟨hd, List.mem_cons_self, hMatch.1.1, hMatch.1.2, hMatch.2, rfl⟩
    · simp only [hMatch] at hHit ⊢
      have hTl : ∀ e ∈ tl, 0 ≤ e.val := fun e he => hAllNonNeg e (List.mem_cons_of_mem hd he)
      obtain ⟨e, heMem, hb, ho, hw, hv⟩ := ih hTl hHit
      exact ⟨e, List.mem_cons_of_mem hd heMem, hb, ho, hw, hv⟩

/-- Semantic invariant for a bounded `StlfTable` relative to concrete memory `mem`,
    base-address environment `baseAddr`, and SSA/value environment `valEnv`:
    every tracked entry has valid non-negative base, valid scalar width (`1/2/4/8`),
    non-negative value ID, and its exact byte span in `mem` equals `truncWidth (valEnv e.val) e.width.toNat`. -/
structure TableSound (valEnv : Int → Int) (baseAddr : Int → Int) (mem : Mem) (tbl : StlfTable) : Prop where
  bounded : tbl.entries.length ≤ STLF_MAX_SLOTS
  entriesValid : ∀ e ∈ tbl.entries,
    0 ≤ e.base ∧
    isValidStlfWidth e.width = true ∧
    0 ≤ e.val ∧
    readSpan mem (baseAddr e.base + e.offset) e.width.toNat =
      truncWidth (valEnv e.val) e.width.toNat

/-- An empty STLF table is trivially sound in any memory state. -/
theorem stlfEmptyTable_sound (valEnv baseAddr : Int → Int) (mem : Mem) (blk : Int) :
    TableSound valEnv baseAddr mem (stlfEmptyTable blk) where
  bounded := by simp [stlfEmptyTable, STLF_MAX_SLOTS]
  entriesValid := by intro e h; simp [stlfEmptyTable] at h

/-- Pruning conflicting entries preserves `TableSound` across a concrete store to `mem`. -/
theorem stlfPruneConflicts_sound_after_store
    (valEnv baseAddr : Int → Int) (hAlias : AliasPartitionSound baseAddr)
    (mem : Mem) (tbl : StlfTable) (hSound : TableSound valEnv baseAddr mem tbl)
    (stBase stOff stW stVal stAlias : Int) :
    TableSound valEnv baseAddr
      (writeSpan mem (baseAddr stBase + stOff) stVal stW.toNat)
      (stlfPruneConflicts tbl stBase stOff stW stAlias) where
  bounded := Nat.le_trans (stlfPruneConflicts_len_le tbl stBase stOff stW stAlias) hSound.bounded
  entriesValid := by
    intro e he
    unfold stlfPruneConflicts at he
    simp only [List.mem_filter, Bool.not_eq_true'] at he
    obtain ⟨heOrig, hNoConflict⟩ := he
    obtain ⟨hEb, hEw, hEv, hRead⟩ := hSound.entriesValid e heOrig
    refine ⟨hEb, hEw, hEv, ?_⟩
    have hDisj := storeConflictsEntry_false_implies_disjoint_addrs
      baseAddr hAlias stBase stOff stW stAlias e.base e.offset e.width e.alias hNoConflict
    rw [readSpan_writeSpan_disjoint mem (baseAddr stBase + stOff) stVal
      (baseAddr e.base + e.offset) stW.toNat e.width.toNat hDisj]
    exact hRead

/-- `stlfRecordStore` preserves `TableSound` after executing a concrete store of `valEnv val`
    at `(base, offset, width)`. -/
theorem stlfRecordStore_sound
    (valEnv baseAddr : Int → Int) (hAlias : AliasPartitionSound baseAddr)
    (mem : Mem) (tbl : StlfTable) (hSound : TableSound valEnv baseAddr mem tbl)
    (base offset width val alias : Int) :
    TableSound valEnv baseAddr
      (writeSpan mem (baseAddr base + offset) (valEnv val) width.toNat)
      (stlfRecordStore tbl base offset width val alias) := by
  unfold stlfRecordStore
  by_cases hB : base < 0
  · simp [hB]
    exact stlfEmptyTable_sound valEnv baseAddr _ tbl.blk
  · cases hW : isValidStlfWidth width
    · simp [hB]
      exact stlfEmptyTable_sound valEnv baseAddr _ tbl.blk
    · by_cases hV : val < 0
      · simp [hB, hV]
        exact stlfEmptyTable_sound valEnv baseAddr _ tbl.blk
      · simp only [hB, hV, decide_false, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        have hPruned : TableSound valEnv baseAddr
            (writeSpan mem (baseAddr base + offset) (valEnv val) width.toNat)
            (stlfPruneConflicts tbl base offset width alias) :=
          stlfPruneConflicts_sound_after_store valEnv baseAddr hAlias mem tbl hSound
            base offset width (valEnv val) alias
        refine ⟨stlfPutSlot_len_le _ _ hPruned.bounded, ?_⟩
        intro e he
        cases mem_stlfPutSlot_implies _ _ e he with
        | inl hEq =>
          subst hEq
          refine ⟨by dsimp; omega, hW, by dsimp; omega, ?_⟩
          exact readSpan_writeSpan_exact mem (baseAddr base + offset) (valEnv val) width.toNat
        | inr hOld =>
          exact hPruned.entriesValid e hOld

/-- Soundness of `stlfLookupLoad`: whenever `stlfLookupLoad tbl base offset width` returns
    a forwarding candidate `cand ≠ STLF_NO_FWD`, reading `width` bytes from concrete memory
    at `baseAddr base + offset` is guaranteed equal to `truncWidth (valEnv cand) width.toNat`. -/
theorem stlfLookupLoad_sound
    (valEnv baseAddr : Int → Int) (mem : Mem) (tbl : StlfTable)
    (hSound : TableSound valEnv baseAddr mem tbl)
    (base offset width : Int)
    (hHit : stlfLookupLoad tbl base offset width ≠ STLF_NO_FWD) :
    isValidStlfWidth width = true ∧
    readSpan mem (baseAddr base + offset) width.toNat =
      truncWidth (valEnv (stlfLookupLoad tbl base offset width)) width.toNat := by
  unfold stlfLookupLoad at hHit ⊢
  by_cases hB : base < 0
  · simp [hB] at hHit
  · cases hW : isValidStlfWidth width
    · simp [hB, hW] at hHit
    · simp only [hB, hW, decide_false, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hHit ⊢
      have hNonNeg : ∀ e ∈ tbl.entries, 0 ≤ e.val :=
        fun e he => (hSound.entriesValid e he).2.2.1
      obtain ⟨e, heMem, hEb, hEo, hEw, hEv⟩ :=
        stlfLookupEntries_hit tbl.entries base offset width hNonNeg hHit
      have hRead := (hSound.entriesValid e heMem).2.2.2
      rw [hEb, hEo, hEw, hEv] at hRead
      exact ⟨trivial, hRead⟩

/-! ### Straight-Line Stream Operational Semantics & Master Soundness (`x64_stlf_analyze_stream`) -/

/-- Stream operation tags matching `STLF_OP` (`#nop..#unknown_store`) in `stlf.zed`. -/
inductive StlfOp where
  | nop          : StlfOp
  | store        : StlfOp
  | load         : StlfOp
  | call         : StlfOp
  | barrier      : StlfOp
  | wipe         : StlfOp
  | blockEnd     : StlfOp
  | unknownStore : StlfOp
  deriving DecidableEq, Repr

/-- Returns `true` iff `op` is a memory hazard or straight-line boundary that clears active stores.
    Matches `is_stream_barrier` in `stlf.zed`. -/
def isStreamBarrier : StlfOp → Bool
  | .call         => true
  | .barrier      => true
  | .wipe         => true
  | .blockEnd     => true
  | .unknownStore => true
  | _             => false

/-- A single straight-line stream instruction corresponding to index `i` in `StlfStream`. -/
structure StreamInstr where
  op     : StlfOp
  base   : Int
  offset : Int
  width  : Int
  val    : Int
  alias  : Int
  blk    : Int
  deriving DecidableEq, Repr

/-- Single-step analysis update matching one iteration of `x64_stlf_analyze_stream` in `stlf.zed`.
    Returns `(forwardedVal, nextTable)`. -/
def stepStreamAnalyze (tbl : StlfTable) (ins : StreamInstr) : Int × StlfTable :=
  let cur := if ins.blk != tbl.blk then stlfEmptyTable ins.blk else tbl
  match ins.op with
  | .store =>
    (STLF_NO_FWD, stlfRecordStore cur ins.base ins.offset ins.width ins.val ins.alias)
  | .load =>
    (stlfLookupLoad cur ins.base ins.offset ins.width, cur)
  | op =>
    (STLF_NO_FWD, if isStreamBarrier op then stlfEmptyTable ins.blk else cur)

/-- Runs `x64_stlf_analyze_stream` over a list of stream instructions, returning the list of
    forwarding decisions (one per instruction). -/
def analyzeStreamAux (tbl : StlfTable) : List StreamInstr → List Int
  | [] => []
  | ins :: rest =>
    let (cand, tbl') := stepStreamAnalyze tbl ins
    cand :: analyzeStreamAux tbl' rest

def x64StlfAnalyzeStream (stream : List StreamInstr) : List Int :=
  analyzeStreamAux (stlfEmptyTable STLF_INVALID_BASE) stream

/-- Concrete memory transition for a stream instruction, where barriers / unknown stores / block
    switches may mutate memory arbitrarily via an oracle `clobber : Mem → Mem`. -/
def stepStreamMem (valEnv baseAddr : Int → Int) (clobber : Mem → Mem)
    (curBlk : Int) (mem : Mem) (ins : StreamInstr) : Int × Mem :=
  let mem0 := if ins.blk != curBlk then clobber mem else mem
  match ins.op with
  | .store =>
    if ins.base < 0 || !isValidStlfWidth ins.width || ins.val < 0 then
      (ins.blk, clobber mem0)
    else
      (ins.blk, writeSpan mem0 (baseAddr ins.base + ins.offset) (valEnv ins.val) ins.width.toNat)
  | .load => (ins.blk, mem0)
  | .nop  => (ins.blk, mem0)
  | _     => (ins.blk, clobber mem0)

/-- Step preservation of `TableSound` and load-forwarding soundness for `stepStreamAnalyze`. -/
theorem stepStreamAnalyze_sound
    (valEnv baseAddr : Int → Int) (hAlias : AliasPartitionSound baseAddr)
    (clobber : Mem → Mem) (curBlk : Int) (mem : Mem) (tbl : StlfTable)
    (hBlk : tbl.blk = curBlk)
    (hSound : TableSound valEnv baseAddr mem tbl)
    (ins : StreamInstr) :
    let (cand, tbl') := stepStreamAnalyze tbl ins
    let (blk', mem') := stepStreamMem valEnv baseAddr clobber curBlk mem ins
    tbl'.blk = blk' ∧
    TableSound valEnv baseAddr mem' tbl' ∧
    (ins.op = .load → cand ≠ STLF_NO_FWD →
      readSpan mem' (baseAddr ins.base + ins.offset) ins.width.toNat =
        truncWidth (valEnv cand) ins.width.toNat) := by
  unfold stepStreamAnalyze stepStreamMem
  rw [hBlk]
  have hCur : TableSound valEnv baseAddr
      (if ins.blk != curBlk then clobber mem else mem)
      (if ins.blk != curBlk then stlfEmptyTable ins.blk else tbl) := by
    by_cases hb : (ins.blk != curBlk) = true
    · simp only [hb]
      exact stlfEmptyTable_sound valEnv baseAddr (clobber mem) ins.blk
    · simp only [hb]
      exact hSound
  have hCurBlk : (if ins.blk != curBlk then stlfEmptyTable ins.blk else tbl).blk = ins.blk := by
    by_cases hb : (ins.blk != curBlk) = true
    · simp [hb, stlfEmptyTable]
    · have hEq : ins.blk = curBlk := by
        cases h : (ins.blk == curBlk)
        · exfalso; apply hb; simp [bne, h]
        · exact eq_of_beq h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [hBlk, hEq]
  cases hOp : ins.op with
  | nop =>
    simp only [isStreamBarrier, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hCurBlk, hCur, fun h => nomatch h⟩
  | store =>
    simp only
    by_cases hBad : (ins.base < 0 || !isValidStlfWidth ins.width || ins.val < 0) = true
    · simp only [hBad]
      have hRec : stlfRecordStore
          (if ins.blk != curBlk then stlfEmptyTable ins.blk else tbl)
          ins.base ins.offset ins.width ins.val ins.alias =
          stlfEmptyTable (if ins.blk != curBlk then stlfEmptyTable ins.blk else tbl).blk := by
        unfold stlfRecordStore
        simp [hBad]
      rw [hRec]
      exact ⟨hCurBlk, stlfEmptyTable_sound valEnv baseAddr _ _, fun h => nomatch h⟩
    · simp only [hBad]
      refine ⟨?_, ?_, fun h => nomatch h⟩
      · rw [stlfRecordStore_blk]; exact hCurBlk
      · exact stlfRecordStore_sound valEnv baseAddr hAlias _ _ hCur
          ins.base ins.offset ins.width ins.val ins.alias
  | load =>
    simp only
    refine ⟨hCurBlk, hCur, ?_⟩
    intro _ hHit
    exact (stlfLookupLoad_sound valEnv baseAddr _ _ hCur
      ins.base ins.offset ins.width hHit).2
  | call =>
    simp only [isStreamBarrier, ↓reduceIte]
    exact ⟨rfl, stlfEmptyTable_sound valEnv baseAddr _ ins.blk, fun h => nomatch h⟩
  | barrier =>
    simp only [isStreamBarrier, ↓reduceIte]
    exact ⟨rfl, stlfEmptyTable_sound valEnv baseAddr _ ins.blk, fun h => nomatch h⟩
  | wipe =>
    simp only [isStreamBarrier, ↓reduceIte]
    exact ⟨rfl, stlfEmptyTable_sound valEnv baseAddr _ ins.blk, fun h => nomatch h⟩
  | blockEnd =>
    simp only [isStreamBarrier, ↓reduceIte]
    exact ⟨rfl, stlfEmptyTable_sound valEnv baseAddr _ ins.blk, fun h => nomatch h⟩
  | unknownStore =>
    simp only [isStreamBarrier, ↓reduceIte]
    exact ⟨rfl, stlfEmptyTable_sound valEnv baseAddr _ ins.blk, fun h => nomatch h⟩

/-- Trace-level soundness predicate: at every step `i` along the stream, if `ins_i` is a load
    and the analyzer forwards `cand_i ≠ -1`, then the concrete runtime memory at step `i`
    holds `truncWidth (valEnv cand_i) ins_i.width.toNat`. -/
def StreamFwdsSound (valEnv baseAddr : Int → Int) (clobber : Mem → Mem)
    (curBlk : Int) (mem : Mem) : List StreamInstr → List Int → Prop
  | [], [] => True
  | ins :: rest, cand :: cRest =>
    let (blk', mem') := stepStreamMem valEnv baseAddr clobber curBlk mem ins
    (ins.op = .load → cand ≠ STLF_NO_FWD →
      readSpan mem' (baseAddr ins.base + ins.offset) ins.width.toNat =
        truncWidth (valEnv cand) ins.width.toNat) ∧
    StreamFwdsSound valEnv baseAddr clobber blk' mem' rest cRest
  | _, _ => False

/-- Inductive multi-step soundness of `analyzeStreamAux`. -/
theorem analyzeStreamAux_sound
    (valEnv baseAddr : Int → Int) (hAlias : AliasPartitionSound baseAddr)
    (clobber : Mem → Mem) (stream : List StreamInstr) :
    ∀ (curBlk : Int) (mem : Mem) (tbl : StlfTable),
      tbl.blk = curBlk →
      TableSound valEnv baseAddr mem tbl →
      StreamFwdsSound valEnv baseAddr clobber curBlk mem stream (analyzeStreamAux tbl stream) := by
  induction stream with
  | nil =>
    intro _ _ _ _ _
    trivial
  | cons ins rest ih =>
    intro curBlk mem tbl hBlk hSound
    unfold analyzeStreamAux StreamFwdsSound
    have hStep := stepStreamAnalyze_sound valEnv baseAddr hAlias clobber curBlk mem tbl hBlk hSound ins
    rcases hStep with ⟨hBlk', hSound', hLoad⟩
    exact ⟨hLoad, ih _ _ _ hBlk' hSound'⟩

/-- Master Theorem (Part 2):
    `x64StlfAnalyzeStream` is sound for arbitrary straight-line multi-width streams over
    arbitrary initial memory and arbitrary barrier/unknown-store clobber oracles. -/
theorem x64_stlf_analyze_stream_sound
    (valEnv baseAddr : Int → Int) (hAlias : AliasPartitionSound baseAddr)
    (clobber : Mem → Mem) (mem0 : Mem) (stream : List StreamInstr) :
    StreamFwdsSound valEnv baseAddr clobber STLF_INVALID_BASE mem0 stream
      (x64StlfAnalyzeStream stream) :=
  analyzeStreamAux_sound valEnv baseAddr hAlias clobber stream
    STLF_INVALID_BASE mem0 (stlfEmptyTable STLF_INVALID_BASE) rfl
    (stlfEmptyTable_sound valEnv baseAddr mem0 STLF_INVALID_BASE)

/-! ============================================================================
    Part 3: Post-RegAlloc Physical-Location STLF Soundness (`x64_stlf_analyze_ir_ra`)
    ============================================================================ -/

/-- Dense physical location encoding matching `stlf_vloc` in `stlf.zed`:
    - `gpr r`    ↔ `0..15`
    - `xmm r`    ↔ `16..31`
    - `spill k`  ↔ `32 + k`
    - `unmapped` ↔ `-1` -/
inductive PhysLoc where
  | gpr      (r : Fin 16) : PhysLoc
  | xmm      (r : Fin 16) : PhysLoc
  | spill    (slot : Nat) : PhysLoc
  | unmapped              : PhysLoc
  deriving DecidableEq, Repr

/-- Encodes `PhysLoc` into the dense integer representation used by `stlf_vloc` in `stlf.zed`. -/
def physLocToInt : PhysLoc → Int
  | .gpr r    => (r.val : Int)
  | .xmm r    => 16 + (r.val : Int)
  | .spill k  => 32 + (k : Int)
  | .unmapped => -1

theorem physLocToInt_nonneg_iff (loc : PhysLoc) :
    0 ≤ physLocToInt loc ↔ loc ≠ .unmapped := by
  cases loc with
  | gpr r    => simp [physLocToInt]
  | xmm r    => simp [physLocToInt]; omega
  | spill k  => simp [physLocToInt]; omega
  | unmapped => simp [physLocToInt]

theorem physLocToInt_inj (l1 l2 : PhysLoc) (h : physLocToInt l1 = physLocToInt l2) :
    l1 = l2 := by
  match l1, l2 with
  | .gpr r1, .gpr r2 =>
    simp [physLocToInt] at h
    exact congrArg PhysLoc.gpr (Fin.ext (by omega))
  | .gpr r1, .xmm r2 => simp [physLocToInt] at h; omega
  | .gpr r1, .spill k2 => simp [physLocToInt] at h; omega
  | .gpr r1, .unmapped => simp [physLocToInt] at h
  | .xmm r1, .gpr r2 => simp [physLocToInt] at h; omega
  | .xmm r1, .xmm r2 =>
    simp [physLocToInt] at h
    exact congrArg PhysLoc.xmm (Fin.ext (by omega))
  | .xmm r1, .spill k2 => simp [physLocToInt] at h; omega
  | .xmm r1, .unmapped => simp [physLocToInt] at h; omega
  | .spill k1, .gpr r2 => simp [physLocToInt] at h; omega
  | .spill k1, .xmm r2 => simp [physLocToInt] at h; omega
  | .spill k1, .spill k2 =>
    simp [physLocToInt] at h
    exact congrArg PhysLoc.spill (by omega)
  | .spill k1, .unmapped => simp [physLocToInt] at h; omega
  | .unmapped, .gpr r2 => simp [physLocToInt] at h
  | .unmapped, .xmm r2 => simp [physLocToInt] at h; omega
  | .unmapped, .spill k2 => simp [physLocToInt] at h; omega
  | .unmapped, .unmapped => rfl

/-- Returns `true` iff `loc` is a caller-saved GPR clobbered by C runtime slow paths,
    matching `is_caller_saved_gpr_loc` in `stlf.zed`. -/
def isCallerSavedPhysLoc : PhysLoc → Bool
  | .gpr r => isCallerSavedGpr r
  | _      => false

/-- Low-ZIR scalar type tags matching `TY` (`#i64` vs `#f64`) in `stlf.zed`. -/
inductive IrTy where
  | i64 : IrTy
  | f64 : IrTy
  deriving DecidableEq, Repr

/-- Register allocation assignment for an IR function: maps virtual register IDs to physical locations. -/
abbrev RaPlan := Int → PhysLoc

/-- Post-RA machine state with 16 GPRs, 16 XMMs, private spill-slot bank, and byte-addressed heap memory. -/
structure RaMachineState where
  gpr   : Fin 16 → Int
  xmm   : Fin 16 → Int
  spill : Nat → Int
  mem   : Mem

/-- Reads the current 64-bit value held in a physical location (0 if unmapped). -/
def readPhysLoc (st : RaMachineState) : PhysLoc → Int
  | .gpr r    => st.gpr r
  | .xmm r    => st.xmm r
  | .spill k  => st.spill k
  | .unmapped => 0

/-- Writes a 64-bit value into a physical location (no-op if unmapped). -/
def writePhysLoc (st : RaMachineState) (loc : PhysLoc) (v : Int) : RaMachineState :=
  match loc with
  | .gpr r    => { st with gpr := updReg st.gpr r v }
  | .xmm r    => { st with xmm := updReg st.xmm r v }
  | .spill k  => { st with spill := fun s => if s == k then v else st.spill s }
  | .unmapped => st

theorem readPhysLoc_writePhysLoc_ne (st : RaMachineState) (wloc rloc : PhysLoc) (v : Int)
    (hNe : rloc ≠ wloc) :
    readPhysLoc (writePhysLoc st wloc v) rloc = readPhysLoc st rloc := by
  cases wloc <;> cases rloc <;> simp only [writePhysLoc, readPhysLoc]
  · rename_i r1 r2
    have hr : r2 ≠ r1 := fun h => hNe (congrArg PhysLoc.gpr h)
    exact updReg_ne st.gpr r1 r2 v hr
  · rename_i r1 r2
    have hr : r2 ≠ r1 := fun h => hNe (congrArg PhysLoc.xmm h)
    exact updReg_ne st.xmm r1 r2 v hr
  · rename_i k1 k2
    have hk : k2 ≠ k1 := fun h => hNe (congrArg PhysLoc.spill h)
    simp [beq_false_of_ne hk]

theorem writePhysLoc_preserves_mem (st : RaMachineState) (wloc : PhysLoc) (v : Int) :
    (writePhysLoc st wloc v).mem = st.mem := by
  cases wloc <;> rfl

/-- Models a C runtime slow path (e.g., checked-int overflow helper) that clobbers all caller-saved
    GPRs with arbitrary values `clobGpr` while preserving callee-saved GPRs, XMMs, spill slots, and heap. -/
def applyCallerSavedClobber (st : RaMachineState) (clobGpr : Fin 16 → Int) : RaMachineState :=
  { st with gpr := fun r => if isCallerSavedGpr r then clobGpr r else st.gpr r }

theorem readPhysLoc_callerSavedClobber (st : RaMachineState) (clobGpr : Fin 16 → Int)
    (loc : PhysLoc) (hNotCaller : isCallerSavedPhysLoc loc = false) :
    readPhysLoc (applyCallerSavedClobber st clobGpr) loc = readPhysLoc st loc := by
  cases loc with
  | gpr r =>
    simp [isCallerSavedPhysLoc] at hNotCaller
    simp [applyCallerSavedClobber, readPhysLoc, hNotCaller]
  | xmm r    => rfl
  | spill k  => rfl
  | unmapped => rfl

/-- Drops any active STLF table entry whose forwarded vreg's physical location is unmapped,
    overwritten by `wloc`, or clobbered by a caller-saved runtime call (`clobberCaller`),
    mirroring `stlf_prune_clobbered` in `stlf.zed`. -/
def stlfPruneClobbered (tbl : StlfTable) (ra : RaPlan) (wloc : PhysLoc)
    (clobberCaller : Bool) : StlfTable :=
  let kept := tbl.entries.filter (fun e =>
    let eloc := ra e.val
    !(eloc == .unmapped ||
      (wloc != .unmapped && eloc == wloc) ||
      (clobberCaller && isCallerSavedPhysLoc eloc)))
  { blk := tbl.blk
    nextEvict := if kept.length < STLF_MAX_SLOTS then 0 else tbl.nextEvict % STLF_MAX_SLOTS
    entries := kept }

theorem stlfPruneClobbered_blk (tbl : StlfTable) (ra : RaPlan) (wloc : PhysLoc) (cc : Bool) :
    (stlfPruneClobbered tbl ra wloc cc).blk = tbl.blk := rfl

theorem stlfPruneClobbered_len_le (tbl : StlfTable) (ra : RaPlan) (wloc : PhysLoc) (cc : Bool) :
    (stlfPruneClobbered tbl ra wloc cc).entries.length ≤ tbl.entries.length :=
  List.length_filter_le _ _

/-- Post-regalloc STLF table soundness invariant:
    every tracked entry `e` has width `8`, non-negative `base` and `val`, a mapped physical location
    `ra e.val ≠ .unmapped`, and the 8 bytes at `baseAddr e.base + e.offset` in `st.mem` equal
    `truncWidth (readPhysLoc st (ra e.val)) 8`. -/
structure RaTableSound (ra : RaPlan) (baseAddr : Int → Int) (st : RaMachineState)
    (tbl : StlfTable) : Prop where
  bounded : tbl.entries.length ≤ STLF_MAX_SLOTS
  entriesValid : ∀ e ∈ tbl.entries,
    0 ≤ e.base ∧
    e.width = 8 ∧
    0 ≤ e.val ∧
    ra e.val ≠ .unmapped ∧
    readSpan st.mem (baseAddr e.base + e.offset) 8 =
      truncWidth (readPhysLoc st (ra e.val)) 8

theorem raEmptyTable_sound (ra : RaPlan) (baseAddr : Int → Int) (st : RaMachineState) (blk : Int) :
    RaTableSound ra baseAddr st (stlfEmptyTable blk) where
  bounded := by simp [stlfEmptyTable, STLF_MAX_SLOTS]
  entriesValid := by intro e h; simp [stlfEmptyTable] at h

/-- Writing to physical location `wloc` preserves `RaTableSound` for all entries surviving
    `stlfPruneClobbered tbl ra wloc false`. -/
theorem stlfPruneClobbered_preserves_write
    (ra : RaPlan) (baseAddr : Int → Int) (st : RaMachineState) (tbl : StlfTable)
    (hSound : RaTableSound ra baseAddr st tbl)
    (wloc : PhysLoc) (wval : Int) :
    RaTableSound ra baseAddr (writePhysLoc st wloc wval)
      (stlfPruneClobbered tbl ra wloc false) where
  bounded := Nat.le_trans (stlfPruneClobbered_len_le tbl ra wloc false) hSound.bounded
  entriesValid := by
    intro e he
    unfold stlfPruneClobbered at he
    simp only [List.mem_filter, Bool.false_and, Bool.or_false, Bool.not_eq_true'] at he
    obtain ⟨heOrig, hKeep⟩ := he
    obtain ⟨hEb, hEw, hEv, hMapped, hRead⟩ := hSound.entriesValid e heOrig
    refine ⟨hEb, hEw, hEv, hMapped, ?_⟩
    rw [writePhysLoc_preserves_mem]
    have hNe : ra e.val ≠ wloc := by
      intro hEq
      cases hW : wloc with
      | unmapped => exact hMapped (hEq.trans hW)
      | gpr r    => subst hW; simp [hEq] at hKeep
      | xmm r    => subst hW; simp [hEq] at hKeep
      | spill k  => subst hW; simp [hEq] at hKeep
    rw [readPhysLoc_writePhysLoc_ne st wloc (ra e.val) wval hNe]
    exact hRead

/-- A checked-int runtime slow path that clobbers all caller-saved GPRs and optionally writes
    its result to `wloc` preserves `RaTableSound` under `stlfPruneClobbered tbl ra wloc true`. -/
theorem stlfPruneClobbered_preserves_checked_int
    (ra : RaPlan) (baseAddr : Int → Int) (st : RaMachineState) (tbl : StlfTable)
    (hSound : RaTableSound ra baseAddr st tbl)
    (clobGpr : Fin 16 → Int) (wloc : PhysLoc) (wval : Int) :
    RaTableSound ra baseAddr
      (writePhysLoc (applyCallerSavedClobber st clobGpr) wloc wval)
      (stlfPruneClobbered tbl ra wloc true) where
  bounded := Nat.le_trans (stlfPruneClobbered_len_le tbl ra wloc true) hSound.bounded
  entriesValid := by
    intro e he
    unfold stlfPruneClobbered at he
    simp only [List.mem_filter, Bool.true_and, Bool.not_eq_true'] at he
    obtain ⟨heOrig, hKeep⟩ := he
    obtain ⟨hEb, hEw, hEv, hMapped, hRead⟩ := hSound.entriesValid e heOrig
    refine ⟨hEb, hEw, hEv, hMapped, ?_⟩
    rw [writePhysLoc_preserves_mem]
    have hDecomp :
        (ra e.val == .unmapped) = false ∧
        (wloc != .unmapped && ra e.val == wloc) = false ∧
        isCallerSavedPhysLoc (ra e.val) = false := by
      simp only [Bool.or_eq_false_iff] at hKeep
      exact ⟨hKeep.1.1, hKeep.1.2, hKeep.2⟩
    have hNe : ra e.val ≠ wloc := by
      intro hEq
      cases hW : wloc with
      | unmapped => exact hMapped (hEq.trans hW)
      | gpr r    => subst hW; have := hDecomp.2.1; simp [hEq] at this
      | xmm r    => subst hW; have := hDecomp.2.1; simp [hEq] at this
      | spill k  => subst hW; have := hDecomp.2.1; simp [hEq] at this
    rw [readPhysLoc_writePhysLoc_ne _ wloc (ra e.val) wval hNe]
    rw [readPhysLoc_callerSavedClobber st clobGpr (ra e.val) hDecomp.2.2]
    exact hRead

/-- Low-ZIR instruction subset for post-regalloc STLF (`x64_stlf_analyze_ir_ra`). -/
inductive RaIrOp where
  | storeI64   (base off val : Int) (valTy : IrTy) (valSkipped : Bool) : RaIrOp
  | storeF64   (base off : Int) (fval : Int)                           : RaIrOp
  | loadI64    (base off dstVreg : Int)                                : RaIrOp
  | checkedInt (dstVreg : Int) (producesVal : Bool)                    : RaIrOp
  | softFma                                                            : RaIrOp
  | pureDef    (dstVreg : Int) (producesVal : Bool)                    : RaIrOp
  | barrier                                                            : RaIrOp
  deriving DecidableEq, Repr

structure RaIrInstr where
  blk : Int
  op  : RaIrOp
  deriving DecidableEq, Repr

/-- Intra-block post-RA STLF step (after basic-block boundary reset). -/
def stepAnalyzeIrRaOp (ra : RaPlan) (cryptosafe hasAvxFma : Bool)
    (cur : StlfTable) (blk : Int) (op : RaIrOp) : Int × StlfTable :=
  match op with
  | .barrier => (STLF_NO_FWD, stlfEmptyTable blk)
  | .softFma =>
    if !hasAvxFma then (STLF_NO_FWD, stlfEmptyTable blk) else (STLF_NO_FWD, cur)
  | .storeI64 b off v ty skipped =>
    let ok := decide (0 ≤ v) && !skipped && (ty != .f64) && (ra v != .unmapped)
    if ok then
      (STLF_NO_FWD, stlfRecordStore cur b off 8 v 0)
    else
      (STLF_NO_FWD, stlfPruneConflicts cur b off 8 0)
  | .storeF64 b off _ =>
    (STLF_NO_FWD, stlfPruneConflicts cur b off 8 0)
  | .loadI64 b off dstV =>
    let cand := stlfLookupLoad cur b off 8
    (cand, stlfPruneClobbered cur ra (ra dstV) false)
  | .checkedInt dstV prod =>
    let bi := !cryptosafe
    let wl := if prod then ra dstV else .unmapped
    let tbl' := if wl != .unmapped || bi then stlfPruneClobbered cur ra wl bi else cur
    (STLF_NO_FWD, tbl')
  | .pureDef dstV prod =>
    let wl := if prod then ra dstV else .unmapped
    let tbl' := if wl != .unmapped then stlfPruneClobbered cur ra wl false else cur
    (STLF_NO_FWD, tbl')

/-- Single-step post-RA STLF analysis mirroring the loop body of `x64_stlf_analyze_ir_ra` in `stlf.zed`. -/
def stepAnalyzeIrRa (ra : RaPlan) (cryptosafe hasAvxFma : Bool)
    (tbl : StlfTable) (ins : RaIrInstr) : Int × StlfTable :=
  let cur := if ins.blk != tbl.blk then stlfEmptyTable ins.blk else tbl
  stepAnalyzeIrRaOp ra cryptosafe hasAvxFma cur ins.blk ins.op

/-- Intra-block concrete machine step for post-RA IR execution. -/
def stepExecIrRaOp (ra : RaPlan) (baseAddr : Int → Int) (cryptosafe hasAvxFma : Bool)
    (clobMem : Mem → Mem) (clobGpr : Fin 16 → Int) (evalDef : Int → Int)
    (st0 : RaMachineState) (op : RaIrOp) : RaMachineState :=
  match op with
  | .barrier => { st0 with mem := clobMem st0.mem }
  | .softFma =>
    if !hasAvxFma then { st0 with mem := clobMem st0.mem } else st0
  | .storeI64 b off v _ _ =>
    if b < 0 then
      { st0 with mem := clobMem st0.mem }
    else
      let v64 := readPhysLoc st0 (ra v)
      { st0 with mem := writeSpan st0.mem (baseAddr b + off) v64 8 }
  | .storeF64 b off fval =>
    if b < 0 then
      { st0 with mem := clobMem st0.mem }
    else
      { st0 with mem := writeSpan st0.mem (baseAddr b + off) fval 8 }
  | .loadI64 b off dstV =>
    let loaded : Int := (readSpan st0.mem (baseAddr b + off) 8 : Int)
    writePhysLoc st0 (ra dstV) loaded
  | .checkedInt dstV prod =>
    let st1 := if !cryptosafe then applyCallerSavedClobber st0 clobGpr else st0
    if prod then writePhysLoc st1 (ra dstV) (evalDef dstV) else st1
  | .pureDef dstV prod =>
    if prod then writePhysLoc st0 (ra dstV) (evalDef dstV) else st0

/-- Concrete machine step for post-RA IR execution (with conservative unknown aliasing across
    distinct bases, i.e., `aliases = 0`). -/
def stepExecIrRa (ra : RaPlan) (baseAddr : Int → Int) (cryptosafe hasAvxFma : Bool)
    (clobMem : Mem → Mem) (clobGpr : Fin 16 → Int) (evalDef : Int → Int)
    (curBlk : Int) (st : RaMachineState) (ins : RaIrInstr) : Int × RaMachineState :=
  let st0 := if ins.blk != curBlk then { st with mem := clobMem st.mem } else st
  (ins.blk, stepExecIrRaOp ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef st0 ins.op)

/-- Helper: pruning conflicts with `alias = 0` preserves `RaTableSound` after any 8-byte store. -/
theorem raPruneConflicts_sound_after_store
    (ra : RaPlan) (baseAddr : Int → Int) (st : RaMachineState) (tbl : StlfTable)
    (hSound : RaTableSound ra baseAddr st tbl)
    (stBase stOff stVal : Int) :
    RaTableSound ra baseAddr
      { st with mem := writeSpan st.mem (baseAddr stBase + stOff) stVal 8 }
      (stlfPruneConflicts tbl stBase stOff 8 0) where
  bounded := Nat.le_trans (stlfPruneConflicts_len_le tbl stBase stOff 8 0) hSound.bounded
  entriesValid := by
    intro e he
    unfold stlfPruneConflicts at he
    simp only [List.mem_filter, Bool.not_eq_true'] at he
    obtain ⟨heOrig, hNoConflict⟩ := he
    obtain ⟨hEb, hEw, hEv, hMap, hRead⟩ := hSound.entriesValid e heOrig
    refine ⟨hEb, hEw, hEv, hMap, ?_⟩
    unfold storeConflictsEntry at hNoConflict
    by_cases hSb : stBase < 0
    · simp [hSb] at hNoConflict
    · by_cases hEbN : e.base < 0
      · omega
      · have hW8 : isValidStlfWidth 8 = true := rfl
        rw [hEw] at hNoConflict
        simp only [hSb, hEbN, hW8, decide_false, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte] at hNoConflict
        by_cases hEq : stBase = e.base
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte] at hNoConflict
          have ⟨_, _, hDisj⟩ := byteRangesOverlap_false_implies_disjoint stOff 8 e.offset 8 hNoConflict
          have hAddrDisj :
              baseAddr e.base + stOff + (8 : Nat) ≤ baseAddr e.base + e.offset ∨
              baseAddr e.base + e.offset + (8 : Nat) ≤ baseAddr e.base + stOff := by omega
          rw [readSpan_writeSpan_disjoint st.mem (baseAddr e.base + stOff) stVal
            (baseAddr e.base + e.offset) 8 8 hAddrDisj]
          exact hRead
        · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hNoConflict
          have ⟨_, _, _, hA1, _, _⟩ := basesMayAlias_false_spec stBase 0 e.base e.alias hNoConflict
          omega

/-- Helper: `stlfLookupLoad` under `RaTableSound` yields the exact 8-byte value held in `ra cand`. -/
theorem raLookupLoad_sound
    (ra : RaPlan) (baseAddr : Int → Int) (st : RaMachineState) (tbl : StlfTable)
    (hSound : RaTableSound ra baseAddr st tbl)
    (base offset : Int)
    (hHit : stlfLookupLoad tbl base offset 8 ≠ STLF_NO_FWD) :
    let cand := stlfLookupLoad tbl base offset 8
    ra cand ≠ .unmapped ∧
    readSpan st.mem (baseAddr base + offset) 8 = truncWidth (readPhysLoc st (ra cand)) 8 := by
  unfold stlfLookupLoad at hHit ⊢
  by_cases hB : base < 0
  · simp [hB] at hHit
  · have hW8 : isValidStlfWidth 8 = true := rfl
    simp only [hB, hW8, decide_false, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at hHit ⊢
    have hNonNeg : ∀ e ∈ tbl.entries, 0 ≤ e.val :=
      fun e he => (hSound.entriesValid e he).2.2.1
    obtain ⟨e, heMem, hEb, hEo, _, hEv⟩ :=
      stlfLookupEntries_hit tbl.entries base offset 8 hNonNeg hHit
    obtain ⟨_, _, _, hMap, hRead⟩ := hSound.entriesValid e heMem
    rw [hEb, hEo, hEv] at hRead
    rw [hEv] at hMap
    exact ⟨hMap, hRead⟩

/-- Helper: pruning conflicts with a negative base drops every entry, trivially satisfying `RaTableSound`. -/
private theorem raPruneConflicts_neg_base_sound
    (ra : RaPlan) (baseAddr : Int → Int) (st' : RaMachineState) (tbl : StlfTable)
    (hBound : tbl.entries.length ≤ STLF_MAX_SLOTS) (b off : Int) (hB : b < 0) :
    RaTableSound ra baseAddr st' (stlfPruneConflicts tbl b off 8 0) where
  bounded := Nat.le_trans (stlfPruneConflicts_len_le tbl b off 8 0) hBound
  entriesValid := by
    intro e he
    unfold stlfPruneConflicts at he
    simp only [List.mem_filter, Bool.not_eq_true'] at he
    unfold storeConflictsEntry at he
    simp [hB] at he

/-- Intra-block step soundness for `stepAnalyzeIrRaOp`. -/
theorem stepAnalyzeIrRaOp_sound
    (ra : RaPlan) (baseAddr : Int → Int) (cryptosafe hasAvxFma : Bool)
    (clobMem : Mem → Mem) (clobGpr : Fin 16 → Int) (evalDef : Int → Int)
    (st0 : RaMachineState) (cur : StlfTable) (blk : Int)
    (hCurBlk : cur.blk = blk)
    (hCur : RaTableSound ra baseAddr st0 cur)
    (op : RaIrOp) :
    let (cand, tbl') := stepAnalyzeIrRaOp ra cryptosafe hasAvxFma cur blk op
    let st' := stepExecIrRaOp ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef st0 op
    tbl'.blk = blk ∧
    RaTableSound ra baseAddr st' tbl' ∧
    (∀ b off dstV, op = .loadI64 b off dstV → cand ≠ STLF_NO_FWD →
      readSpan st0.mem (baseAddr b + off) 8 = truncWidth (readPhysLoc st0 (ra cand)) 8) := by
  unfold stepAnalyzeIrRaOp stepExecIrRaOp
  cases op with
  | barrier =>
    exact ⟨rfl, raEmptyTable_sound ra baseAddr _ blk, fun _ _ _ h => nomatch h⟩
  | softFma =>
    cases hasAvxFma
    · exact ⟨rfl, raEmptyTable_sound ra baseAddr _ blk, fun _ _ _ h => nomatch h⟩
    · exact ⟨hCurBlk, hCur, fun _ _ _ h => nomatch h⟩
  | storeI64 b off v ty skipped =>
    simp only
    by_cases hOk : (decide (0 ≤ v) && !skipped && (ty != .f64) && (ra v != .unmapped)) = true
    · simp only [hOk, ↓reduceIte]
      by_cases hB : b < 0
      · simp only [hB, ↓reduceIte]
        have hRec : stlfRecordStore cur b off 8 v 0 = stlfEmptyTable cur.blk := by
          unfold stlfRecordStore; simp [hB]
        rw [hRec]
        exact ⟨hCurBlk, raEmptyTable_sound ra baseAddr _ _, fun _ _ _ h => nomatch h⟩
      · simp only [hB, ↓reduceIte]
        refine ⟨by rw [stlfRecordStore_blk]; exact hCurBlk, ?_, fun _ _ _ h => nomatch h⟩
        have hVNonNeg : 0 ≤ v := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
          exact hOk.1.1.1
        have hVMapped : ra v ≠ .unmapped := by
          simp only [Bool.and_eq_true, bne_iff_ne] at hOk
          exact hOk.2
        unfold stlfRecordStore
        have hW8 : isValidStlfWidth 8 = true := rfl
        have hVNotNeg : ¬ v < 0 := by omega
        simp only [hB, hW8, hVNotNeg, decide_false, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        have hPruned := raPruneConflicts_sound_after_store ra baseAddr st0 cur hCur b off
          (readPhysLoc st0 (ra v))
        refine ⟨stlfPutSlot_len_le _ _ hPruned.bounded, ?_⟩
        intro e he
        cases mem_stlfPutSlot_implies _ _ e he with
        | inl hEq =>
          subst hEq
          refine ⟨by dsimp; omega, rfl, by dsimp; omega, hVMapped, ?_⟩
          exact readSpan_writeSpan_exact st0.mem (baseAddr b + off) (readPhysLoc st0 (ra v)) 8
        | inr hOld => exact hPruned.entriesValid e hOld
    · simp only [hOk, Bool.false_eq_true, ↓reduceIte]
      by_cases hB : b < 0
      · simp only [hB, ↓reduceIte]
        exact ⟨hCurBlk,
          raPruneConflicts_neg_base_sound ra baseAddr _ cur hCur.bounded b off hB,
          fun _ _ _ h => nomatch h⟩
      · simp only [hB, ↓reduceIte]
        exact ⟨hCurBlk,
          raPruneConflicts_sound_after_store ra baseAddr st0 cur hCur b off _,
          fun _ _ _ h => nomatch h⟩
  | storeF64 b off fval =>
    simp only
    by_cases hB : b < 0
    · simp only [hB, ↓reduceIte]
      exact ⟨hCurBlk,
        raPruneConflicts_neg_base_sound ra baseAddr _ cur hCur.bounded b off hB,
        fun _ _ _ h => nomatch h⟩
    · simp only [hB, ↓reduceIte]
      exact ⟨hCurBlk,
        raPruneConflicts_sound_after_store ra baseAddr st0 cur hCur b off fval,
        fun _ _ _ h => nomatch h⟩
  | loadI64 b off dstV =>
    simp only
    refine ⟨hCurBlk, stlfPruneClobbered_preserves_write ra baseAddr st0 cur hCur (ra dstV) _, ?_⟩
    intro b' off' dstV' hEq hHit
    injection hEq with hb hoff _
    subst hb; subst hoff
    exact (raLookupLoad_sound ra baseAddr st0 cur hCur b off hHit).2
  | checkedInt dstV prod =>
    simp only
    cases cryptosafe with
    | false =>
      simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
      cases prod with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hCurBlk,
          stlfPruneClobbered_preserves_checked_int ra baseAddr st0 cur hCur clobGpr (ra dstV) (evalDef dstV),
          fun _ _ _ h => nomatch h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hUnmap : writePhysLoc (applyCallerSavedClobber st0 clobGpr) .unmapped 0 =
            applyCallerSavedClobber st0 clobGpr := rfl
        rw [← hUnmap]
        exact ⟨hCurBlk,
          stlfPruneClobbered_preserves_checked_int ra baseAddr st0 cur hCur clobGpr .unmapped 0,
          fun _ _ _ h => nomatch h⟩
    | true =>
      simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      cases prod with
      | true =>
        simp only [↓reduceIte]
        by_cases hMap : (ra dstV != .unmapped) = true
        · simp only [hMap, ↓reduceIte]
          exact ⟨hCurBlk,
            stlfPruneClobbered_preserves_write ra baseAddr st0 cur hCur (ra dstV) (evalDef dstV),
            fun _ _ _ h => nomatch h⟩
        · simp only [hMap, Bool.false_eq_true, ↓reduceIte]
          have hUn : ra dstV = .unmapped := by
            cases h : ra dstV <;> simp [h] at hMap ⊢
          rw [hUn]
          exact ⟨hCurBlk, hCur, fun _ _ _ h => nomatch h⟩
      | false =>
        simp only [Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]
        exact ⟨hCurBlk, hCur, fun _ _ _ h => nomatch h⟩
  | pureDef dstV prod =>
    simp only
    cases prod with
    | true =>
      simp only [↓reduceIte]
      by_cases hMap : (ra dstV != .unmapped) = true
      · simp only [hMap, ↓reduceIte]
        exact ⟨hCurBlk,
          stlfPruneClobbered_preserves_write ra baseAddr st0 cur hCur (ra dstV) (evalDef dstV),
          fun _ _ _ h => nomatch h⟩
      · simp only [hMap, Bool.false_eq_true, ↓reduceIte]
        have hUn : ra dstV = .unmapped := by
          cases h : ra dstV <;> simp [h] at hMap ⊢
        rw [hUn]
        exact ⟨hCurBlk, hCur, fun _ _ _ h => nomatch h⟩
    | false =>
      simp only [Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]
      exact ⟨hCurBlk, hCur, fun _ _ _ h => nomatch h⟩

/-- Step soundness of `stepAnalyzeIrRa` including basic-block boundary resets. -/
theorem stepAnalyzeIrRa_sound
    (ra : RaPlan) (baseAddr : Int → Int) (cryptosafe hasAvxFma : Bool)
    (clobMem : Mem → Mem) (clobGpr : Fin 16 → Int) (evalDef : Int → Int)
    (curBlk : Int) (st : RaMachineState) (tbl : StlfTable)
    (hBlk : tbl.blk = curBlk)
    (hSound : RaTableSound ra baseAddr st tbl)
    (ins : RaIrInstr) :
    let (cand, tbl') := stepAnalyzeIrRa ra cryptosafe hasAvxFma tbl ins
    let (blk', st') := stepExecIrRa ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef curBlk st ins
    let st0 := if ins.blk != curBlk then { st with mem := clobMem st.mem } else st
    tbl'.blk = blk' ∧
    RaTableSound ra baseAddr st' tbl' ∧
    (∀ b off dstV, ins.op = .loadI64 b off dstV → cand ≠ STLF_NO_FWD →
      readSpan st0.mem (baseAddr b + off) 8 = truncWidth (readPhysLoc st0 (ra cand)) 8) := by
  unfold stepAnalyzeIrRa stepExecIrRa
  rw [hBlk]
  have hCur : RaTableSound ra baseAddr
      (if ins.blk != curBlk then { st with mem := clobMem st.mem } else st)
      (if ins.blk != curBlk then stlfEmptyTable ins.blk else tbl) := by
    by_cases hb : (ins.blk != curBlk) = true
    · simp only [hb]; exact raEmptyTable_sound ra baseAddr _ ins.blk
    · simp only [hb]; exact hSound
  have hCurBlk : (if ins.blk != curBlk then stlfEmptyTable ins.blk else tbl).blk = ins.blk := by
    by_cases hb : (ins.blk != curBlk) = true
    · simp [hb, stlfEmptyTable]
    · have hEq : ins.blk = curBlk := by
        cases h : (ins.blk == curBlk)
        · exfalso; apply hb; simp [bne, h]
        · exact eq_of_beq h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [hBlk, hEq]
  exact stepAnalyzeIrRaOp_sound ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef
    (if ins.blk != curBlk then { st with mem := clobMem st.mem } else st)
    (if ins.blk != curBlk then stlfEmptyTable ins.blk else tbl)
    ins.blk hCurBlk hCur ins.op

/-- Multi-step post-RA STLF analyzer matching `x64_stlf_analyze_ir_ra`. -/
def analyzeIrRaAux (ra : RaPlan) (cryptosafe hasAvxFma : Bool) (tbl : StlfTable) :
    List RaIrInstr → List Int
  | [] => []
  | ins :: rest =>
    let (cand, tbl') := stepAnalyzeIrRa ra cryptosafe hasAvxFma tbl ins
    cand :: analyzeIrRaAux ra cryptosafe hasAvxFma tbl' rest

def x64StlfAnalyzeIrRa (ra : RaPlan) (cryptosafe hasAvxFma : Bool) (prog : List RaIrInstr) :
    List Int :=
  analyzeIrRaAux ra cryptosafe hasAvxFma (stlfEmptyTable STLF_INVALID_BASE) prog

/-- Trace-level soundness predicate for post-RA STLF. -/
def IrRaFwdsSound (ra : RaPlan) (baseAddr : Int → Int) (cryptosafe hasAvxFma : Bool)
    (clobMem : Mem → Mem) (clobGpr : Fin 16 → Int) (evalDef : Int → Int)
    (curBlk : Int) (st : RaMachineState) : List RaIrInstr → List Int → Prop
  | [], [] => True
  | ins :: rest, cand :: cRest =>
    let st0 := if ins.blk != curBlk then { st with mem := clobMem st.mem } else st
    let (blk', st') := stepExecIrRa ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef curBlk st ins
    (∀ b off dstV, ins.op = .loadI64 b off dstV → cand ≠ STLF_NO_FWD →
      readSpan st0.mem (baseAddr b + off) 8 = truncWidth (readPhysLoc st0 (ra cand)) 8) ∧
    IrRaFwdsSound ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef blk' st' rest cRest
  | _, _ => False

theorem analyzeIrRaAux_sound
    (ra : RaPlan) (baseAddr : Int → Int) (cryptosafe hasAvxFma : Bool)
    (clobMem : Mem → Mem) (clobGpr : Fin 16 → Int) (evalDef : Int → Int)
    (prog : List RaIrInstr) :
    ∀ (curBlk : Int) (st : RaMachineState) (tbl : StlfTable),
      tbl.blk = curBlk →
      RaTableSound ra baseAddr st tbl →
      IrRaFwdsSound ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef curBlk st prog
        (analyzeIrRaAux ra cryptosafe hasAvxFma tbl prog) := by
  induction prog with
  | nil => intro _ _ _ _ _; trivial
  | cons ins rest ih =>
    intro curBlk st tbl hBlk hSound
    unfold analyzeIrRaAux IrRaFwdsSound
    have hStep := stepAnalyzeIrRa_sound ra baseAddr cryptosafe hasAvxFma
      clobMem clobGpr evalDef curBlk st tbl hBlk hSound ins
    rcases hStep with ⟨hBlk', hSound', hLoad⟩
    exact ⟨hLoad, ih _ _ _ hBlk' hSound'⟩

/-- Master Theorem (Part 3):
    `x64StlfAnalyzeIrRa` is sound over arbitrary post-regalloc IR instruction sequences. -/
theorem x64_stlf_analyze_ir_ra_sound
    (ra : RaPlan) (baseAddr : Int → Int) (cryptosafe hasAvxFma : Bool)
    (clobMem : Mem → Mem) (clobGpr : Fin 16 → Int) (evalDef : Int → Int)
    (st0 : RaMachineState) (prog : List RaIrInstr) :
    IrRaFwdsSound ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef
      STLF_INVALID_BASE st0 prog (x64StlfAnalyzeIrRa ra cryptosafe hasAvxFma prog) :=
  analyzeIrRaAux_sound ra baseAddr cryptosafe hasAvxFma clobMem clobGpr evalDef prog
    STLF_INVALID_BASE st0 (stlfEmptyTable STLF_INVALID_BASE) rfl
    (raEmptyTable_sound ra baseAddr st0 STLF_INVALID_BASE)

/-! ============================================================================
    Part 4: Pre-RegAlloc Low-ZIR STLF, Load-to-Load Forwarding & SSA Compaction
    ============================================================================ -/

/-- Pre-regalloc Low-ZIR instruction matching `stlf_find_opt_fwds` & `stlf_compact_ir` in `stlf.zed`. -/
inductive OptIrOp where
  | constVal   (v : Int)               : OptIrOp
  | storeMem   (base val : Int) (off : Int) : OptIrOp
  | loadMem    (base : Int) (off : Int)     : OptIrOp
  | addVals    (a b : Int)             : OptIrOp
  | barrier                            : OptIrOp
  deriving DecidableEq, Repr

structure OptIrInstr where
  id     : Nat
  blk    : Int
  ty     : IrTy
  secret : Bool
  op     : OptIrOp
  deriving DecidableEq, Repr

structure OptIrFunc where
  cryptosafe : Bool
  instrs     : List OptIrInstr
  deriving DecidableEq, Repr

/-- Canonicalizes an SSA operand through the forwarding map `fwd : Nat → Int`. -/
def canonFwd (fwd : Nat → Int) (r : Int) : Int :=
  if 0 ≤ r then
    let f := fwd r.toNat
    if 0 ≤ f then f else r
  else
    r

/-- Updates a total `Nat → Int` map at index `idx`. -/
def updMap (f : Nat → Int) (idx : Nat) (v : Int) : Nat → Int :=
  fun k => if k == idx then v else f k

/-- Single-step pre-regalloc STLF & load-to-load analysis matching `stlf_find_opt_fwds` in `stlf.zed`. -/
def stepFindOptFwds (tyOf : Nat → IrTy) (secOf : Nat → Bool)
    (fwd : Nat → Int) (tbl : StlfTable) (ins : OptIrInstr) : (Nat → Int) × StlfTable :=
  let cur := if ins.blk != tbl.blk then stlfEmptyTable ins.blk else tbl
  match ins.op with
  | .barrier => (fwd, stlfEmptyTable ins.blk)
  | .storeMem rb rv off =>
    let cb := canonFwd fwd rb
    let cv := canonFwd fwd rv
    (fwd, stlfRecordStore cur cb off 8 cv 0)
  | .loadMem rb off =>
    let cb := canonFwd fwd rb
    let cand := stlfLookupLoad cur cb off 8
    let sameTy := decide (0 ≤ cand) && (tyOf cand.toNat == ins.ty)
    if sameTy && !ins.secret && !secOf cand.toNat then
      (updMap fwd ins.id cand, cur)
    else
      let tbl' := if cand < 0 && 0 ≤ cb then
        stlfPutSlot cur { base := cb, offset := off, width := 8, val := (ins.id : Int), alias := 0 }
      else
        cur
      (fwd, tbl')
  | _ => (fwd, cur)

/-- Concrete SSA execution step for `OptIrInstr` producing updated `(env, mem)`. -/
def stepExecOptIr (clobMem : Mem → Mem) (curBlk : Int)
    (env : Int → Int) (mem : Mem) (ins : OptIrInstr) : Int × (Int → Int) × Mem :=
  let mem0 := if ins.blk != curBlk then clobMem mem else mem
  match ins.op with
  | .constVal v =>
    (ins.blk, fun x => if x == (ins.id : Int) then v else env x, mem0)
  | .storeMem rb rv off =>
    if rb < 0 || rv < 0 then
      (ins.blk, env, clobMem mem0)
    else
      (ins.blk, env, writeSpan mem0 (env rb + off) (env rv) 8)
  | .loadMem rb off =>
    let loaded : Int := (readSpan mem0 (env rb + off) 8 : Int)
    (ins.blk, fun x => if x == (ins.id : Int) then loaded else env x, mem0)
  | .addVals a b =>
    (ins.blk, fun x => if x == (ins.id : Int) then env a + env b else env x, mem0)
  | .barrier =>
    (ins.blk, env, clobMem mem0)

/-- Rewrites an `OptIrInstr`'s operands through `canonFwd fwd`, mirroring operand remapping in
    `stlf_compact_ir` (eliminating forwarded loads). -/
def remapOptInstr (fwd : Nat → Int) (ins : OptIrInstr) : OptIrInstr :=
  match ins.op with
  | .storeMem rb rv off => { ins with op := .storeMem (canonFwd fwd rb) (canonFwd fwd rv) off }
  | .loadMem rb off     => { ins with op := .loadMem (canonFwd fwd rb) off }
  | .addVals a b        => { ins with op := .addVals (canonFwd fwd a) (canonFwd fwd b) }
  | _                   => ins

/-- Compacts an `OptIrInstr` list by dropping every instruction `ins` with `fwd ins.id ≥ 0`
    and remapping remaining operands through `fwd`. -/
def compactOptInstrs (fwd : Nat → Int) (instrs : List OptIrInstr) : List OptIrInstr :=
  (instrs.filter (fun ins => fwd ins.id < 0)).map (remapOptInstr fwd)

/-- Top-level fail-closed `x64_stlf_optimize_ir` wrapper with `@cryptosafe` guard. -/
def x64StlfOptimizeIr (tyOf : Nat → IrTy) (secOf : Nat → Bool) (fn : OptIrFunc) : OptIrFunc :=
  if fn.cryptosafe || fn.instrs.isEmpty then
    fn
  else
    let res := fn.instrs.foldl
      (fun (acc : (Nat → Int) × StlfTable) ins =>
        stepFindOptFwds tyOf secOf acc.1 acc.2 ins)
      (fun _ => STLF_NO_FWD, stlfEmptyTable STLF_INVALID_BASE)
    { fn with instrs := compactOptInstrs res.1 fn.instrs }

/-- Theorem: `@cryptosafe` functions are strictly untouched by `x64StlfOptimizeIr`. -/
theorem x64_stlf_optimize_ir_cryptosafe_id (tyOf : Nat → IrTy) (secOf : Nat → Bool)
    (fn : OptIrFunc) (hCrypto : fn.cryptosafe = true) :
    x64StlfOptimizeIr tyOf secOf fn = fn := by
  unfold x64StlfOptimizeIr
  simp [hCrypto]

/-- Type- and secret-safety invariant on a forwarding map `fwd`:
    whenever `fwd id = cand ≥ 0`, `tyOf cand.toNat = tyOf id` and neither `id` nor `cand` is secret. -/
def FwdTypeSecretSafe (tyOf : Nat → IrTy) (secOf : Nat → Bool) (fwd : Nat → Int) : Prop :=
  ∀ id : Nat, 0 ≤ fwd id →
    tyOf (fwd id).toNat = tyOf id ∧ secOf id = false ∧ secOf (fwd id).toNat = false

theorem stepFindOptFwds_preserves_type_secret_safe
    (tyOf : Nat → IrTy) (secOf : Nat → Bool)
    (fwd : Nat → Int) (tbl : StlfTable) (ins : OptIrInstr)
    (hTyMatch : tyOf ins.id = ins.ty)
    (hSecMatch : secOf ins.id = ins.secret)
    (hSafe : FwdTypeSecretSafe tyOf secOf fwd) :
    FwdTypeSecretSafe tyOf secOf (stepFindOptFwds tyOf secOf fwd tbl ins).1 := by
  unfold stepFindOptFwds
  cases hOp : ins.op with
  | constVal _     => exact hSafe
  | storeMem _ _ _ => exact hSafe
  | addVals _ _    => exact hSafe
  | barrier        => exact hSafe
  | loadMem rb off =>
    dsimp only
    by_cases hCond :
        ((decide (0 ≤ stlfLookupLoad (if ins.blk != tbl.blk then stlfEmptyTable ins.blk else tbl)
            (canonFwd fwd rb) off 8) &&
          tyOf (stlfLookupLoad (if ins.blk != tbl.blk then stlfEmptyTable ins.blk else tbl)
            (canonFwd fwd rb) off 8).toNat == ins.ty) &&
         !ins.secret &&
         !secOf (stlfLookupLoad (if ins.blk != tbl.blk then stlfEmptyTable ins.blk else tbl)
            (canonFwd fwd rb) off 8).toNat) = true
    · simp only [hCond, ↓reduceIte]
      intro id hGe
      unfold updMap at hGe ⊢
      by_cases hId : id = ins.id
      · subst hId
        simp only [beq_self_eq_true, ↓reduceIte] at hGe ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hCond
        rw [hTyMatch, hSecMatch]
        exact ⟨hCond.1.1.2, hCond.1.2, hCond.2⟩
      · simp only [beq_false_of_ne hId, Bool.false_eq_true, ↓reduceIte] at hGe ⊢
        exact hSafe id hGe
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact hSafe

/-- Semantic equivalence invariant on `fwd`:
    whenever `fwd id ≥ 0`, `env (fwd id) = env id` (so canonicalizing any operand through `fwd`
    preserves its exact runtime value!). -/
def FwdEnvSound (env : Int → Int) (fwd : Nat → Int) : Prop :=
  ∀ id : Nat, 0 ≤ fwd id → env (fwd id) = env (id : Int)

theorem canonFwd_sound (env : Int → Int) (fwd : Nat → Int)
    (hFwd : FwdEnvSound env fwd) (r : Int) :
    env (canonFwd fwd r) = env r := by
  unfold canonFwd
  by_cases hr : 0 ≤ r
  · simp [hr]
    by_cases hf : 0 ≤ fwd r.toNat
    · simp only [hf, ↓reduceIte]
      have hEq := hFwd r.toNat hf
      have hCast : ((r.toNat : Nat) : Int) = r := by omega
      rw [hCast] at hEq
      exact hEq
    · simp [hf]
  · simp [hr]

/-- When `fwd` is sound with respect to `env` and all runtime values are 64-bit unsigned (`0 ≤ v < 2^64`),
    a non-forwarded load cached into `tbl` via `stlfPutSlot` establishes `TableSound` for
    redundant load-to-load forwarding! -/
theorem load_to_load_putSlot_sound
    (env : Int → Int) (mem : Mem) (tbl : StlfTable)
    (hSound : TableSound env env mem tbl)
    (cb off : Int) (id : Nat)
    (hCb : 0 ≤ cb)
    (hLoaded : env (id : Int) = (readSpan mem (env cb + off) 8 : Int))
    (hReadBound : readSpan mem (env cb + off) 8 < 256 ^ 8) :
    TableSound env env mem
      (stlfPutSlot tbl { base := cb, offset := off, width := 8, val := (id : Int), alias := 0 }) := by
  refine ⟨stlfPutSlot_len_le tbl _ hSound.bounded, ?_⟩
  intro e he
  cases mem_stlfPutSlot_implies tbl _ e he with
  | inl hEq =>
    subst hEq
    refine ⟨by dsimp; omega, rfl, by dsimp; omega, ?_⟩
    dsimp only
    have h8 : Int.toNat 8 = 8 := rfl
    rw [h8, hLoaded]
    unfold truncWidth
    have hMod : ((readSpan mem (env cb + off) 8 : Nat) : Int) % ((256 ^ 8 : Nat) : Int) =
        (readSpan mem (env cb + off) 8 : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    rw [hMod]
    omega
  | inr hOld => exact hSound.entriesValid e hOld

/-- Helper: `canonFwd` preserves negativity because forwarding targets are always non-negative. -/
theorem canonFwd_neg_iff (fwd : Nat → Int) (r : Int) :
    r < 0 ↔ canonFwd fwd r < 0 := by
  unfold canonFwd
  by_cases hr : 0 ≤ r
  · simp [hr]
    by_cases hf : 0 ≤ fwd r.toNat
    · simp only [hf, ↓reduceIte]; omega
    · simp [hf]
  · simp [hr]

/-- Theorem: operand remapping under a sound `fwd` preserves the exact step semantics
    of every kept instruction (`constVal`, `storeMem`, `loadMem`, `addVals`, `barrier`). -/
theorem remapOptInstr_preserves_step
    (clobMem : Mem → Mem) (curBlk : Int) (env : Int → Int) (mem : Mem)
    (fwd : Nat → Int) (hFwd : FwdEnvSound env fwd)
    (ins : OptIrInstr) :
    stepExecOptIr clobMem curBlk env mem (remapOptInstr fwd ins) =
      stepExecOptIr clobMem curBlk env mem ins := by
  rcases ins with ⟨id, blk, ty, sec, op⟩
  cases op with
  | constVal v => rfl
  | barrier => rfl
  | addVals a b =>
    unfold remapOptInstr stepExecOptIr
    simp only [canonFwd_sound env fwd hFwd a, canonFwd_sound env fwd hFwd b]
  | loadMem rb off =>
    unfold remapOptInstr stepExecOptIr
    simp only [canonFwd_sound env fwd hFwd rb]
  | storeMem rb rv off =>
    unfold remapOptInstr stepExecOptIr
    simp only [canonFwd_sound env fwd hFwd rb, canonFwd_sound env fwd hFwd rv]
    have h1 := canonFwd_neg_iff fwd rb
    have h2 := canonFwd_neg_iff fwd rv
    by_cases hrb : rb < 0
    · have hrb' : canonFwd fwd rb < 0 := h1.mp hrb
      simp [hrb, hrb']
    · have hrb' : ¬ canonFwd fwd rb < 0 := fun h => hrb (h1.mpr h)
      by_cases hrv : rv < 0
      · have hrv' : canonFwd fwd rv < 0 := h2.mp hrv
        simp [hrb, hrb', hrv, hrv']
      · have hrv' : ¬ canonFwd fwd rv < 0 := fun h => hrv (h2.mpr h)
        simp [hrb, hrb', hrv, hrv']

/-- Master Theorem (Part 4):
    Eliminating a forwarded load instruction `ins` whose `fwd ins.id = cand ≥ 0` satisfies
    `env cand = (readSpan mem (env rb + off) 8 : Int)` produces an environment identical on
    all canonicalized lookups (`canonFwd fwd`), preserving every subsequent instruction's semantics. -/
theorem stlf_elide_forwarded_load_sound
    (clobMem : Mem → Mem) (curBlk : Int) (env : Int → Int) (mem : Mem)
    (fwd : Nat → Int) (ins : OptIrInstr) (rb off : Int) (cand : Int)
    (hOp : ins.op = .loadMem rb off)
    (hSameBlk : ins.blk = curBlk)
    (hFwdId : fwd ins.id = cand)
    (hCandNonNeg : 0 ≤ cand)
    (hExact : env cand = (readSpan mem (env rb + off) 8 : Int)) :
    let (_, envAfter, memAfter) := stepExecOptIr clobMem curBlk env mem ins
    memAfter = mem ∧
    (∀ x : Int, x ≠ (ins.id : Int) → envAfter x = env x) ∧
    envAfter (ins.id : Int) = env (canonFwd fwd (ins.id : Int)) := by
  unfold stepExecOptIr
  rw [hOp, hSameBlk]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_, ?_⟩
  · intro x hNe
    simp [beq_false_of_ne hNe]
  · simp only [beq_self_eq_true, ↓reduceIte]
    unfold canonFwd
    have hIdGe : (0 : Int) ≤ (ins.id : Int) := Int.natCast_nonneg ins.id
    have hToNat : ((ins.id : Int)).toNat = ins.id := by omega
    simp only [hIdGe, ↓reduceIte, hToNat, hFwdId, hCandNonNeg]
    exact hExact.symm

/-! ============================================================================
    Part 5: Alias-Guarded Stack Slot Reuse — Single-Write Constant `[rbp - off]`
            Spill-Slot Rematerialization (`x64_mach_const_slot_remat`)
    ============================================================================ -/

/-- Architectural x86-64 machine state for post-schedule PMU helper passes in
    `zed/backend/x64_full/x64_pmu_opt_helpers.zed`. -/
structure MachState where
  gpr    : Fin 16 → Int
  xmm    : Fin 16 → Int
  rflags : Int
  mem    : Mem

/-- Immediate 32-bit signed/positive bounds matching `fits_i32` and `H_K[#i32_pos_max]`. -/
def I32_MIN     : Int := -2147483648
def I32_POS_MAX : Int := 2147483647

def fitsI32 (v : Int) : Bool :=
  decide (I32_MIN ≤ v ∧ v ≤ I32_POS_MAX)

/-- Subset of decoded `X64Inst` operations modeled by `x64_pmu_opt_helpers.zed`. -/
inductive MachOp where
  | movRi32      (dst : Fin 16) (imm : Int)             : MachOp
  | movEaxImm32  (imm : Int)                            : MachOp
  | xorZero      (dst : Fin 16)                         : MachOp
  | movRr        (dst src : Fin 16)                     : MachOp
  | loadRbp      (dst : Fin 16) (disp : Int)            : MachOp
  | storeRbp     (src : Fin 16) (disp : Int)            : MachOp
  | storeZeroRbp (disp : Int)                           : MachOp
  | movsdLoadRbp (dst : Fin 16) (disp : Int)            : MachOp
  | movsdStoreRbp (src : Fin 16) (disp : Int)           : MachOp
  | movapsLoadRbp (dst : Fin 16) (disp : Int)           : MachOp
  | movapsStoreRbp (src : Fin 16) (disp : Int)          : MachOp
  | addRr        (dst src : Fin 16)                     : MachOp
  | cmpRr        (a b : Fin 16)                         : MachOp
  | callRel                                             : MachOp
  | idivR        (src : Fin 16)                         : MachOp
  | cqo                                                 : MachOp
  | jmpRel       (target : Nat)                         : MachOp
  | jccRel       (target : Nat)                         : MachOp
  | ret                                                 : MachOp
  | nop                                                 : MachOp
  deriving DecidableEq, Repr

/-- Flag-computation model for arithmetic/comparison instructions. -/
def evalFlags (a b : Int) : Int :=
  if a == b then 0 else if a < b then -1 else 1

/-- Single-step machine execution semantics for non-branching `MachOp` instructions,
    parameterized by a call oracle `(callGpr, callXmm, callFlags, callMem)`. -/
def stepMachOp (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (st : MachState) (op : MachOp) : MachState :=
  match op with
  | .movRi32 dst imm =>
    { st with gpr := updReg st.gpr dst imm }
  | .movEaxImm32 imm =>
    { st with gpr := updReg st.gpr REG_RAX imm }
  | .xorZero dst =>
    { st with gpr := updReg st.gpr dst 0, rflags := 0 }
  | .movRr dst src =>
    { st with gpr := updReg st.gpr dst (st.gpr src) }
  | .loadRbp dst disp =>
    let v : Int := (readSpan st.mem (st.gpr REG_RBP + disp) 8 : Int)
    { st with gpr := updReg st.gpr dst v }
  | .storeRbp src disp =>
    { st with mem := writeSpan st.mem (st.gpr REG_RBP + disp) (st.gpr src) 8 }
  | .storeZeroRbp disp =>
    { st with mem := writeSpan st.mem (st.gpr REG_RBP + disp) 0 8 }
  | .movsdLoadRbp dst disp =>
    let v : Int := (readSpan st.mem (st.gpr REG_RBP + disp) 8 : Int)
    { st with xmm := updReg st.xmm dst v }
  | .movsdStoreRbp src disp =>
    { st with mem := writeSpan st.mem (st.gpr REG_RBP + disp) (st.xmm src) 8 }
  | .movapsLoadRbp dst disp =>
    let v : Int := (readSpan st.mem (st.gpr REG_RBP + disp) 16 : Int)
    { st with xmm := updReg st.xmm dst v }
  | .movapsStoreRbp src disp =>
    { st with mem := writeSpan st.mem (st.gpr REG_RBP + disp) (st.xmm src) 16 }
  | .addRr dst src =>
    let res := st.gpr dst + st.gpr src
    { st with gpr := updReg st.gpr dst res, rflags := evalFlags res 0 }
  | .cmpRr a b =>
    { st with rflags := evalFlags (st.gpr a) (st.gpr b) }
  | .callRel =>
    { gpr := fun r => if isCallerSavedGpr r then callGpr r else st.gpr r
      xmm := callXmm
      rflags := callFlags
      mem := callMem st.mem }
  | .idivR _ =>
    { st with gpr := updReg (updReg st.gpr REG_RAX 0) REG_RDX 0, rflags := 0 }
  | .cqo =>
    { st with gpr := updReg st.gpr REG_RDX (if st.gpr REG_RAX < 0 then -1 else 0) }
  | .jmpRel _ => st
  | .jccRel _ => st
  | .ret      => st
  | .nop      => st

/-- Constant-register tracker matching `step_kregs` in `x64_pmu_opt_helpers.zed`. -/
structure KRegState where
  kok  : Fin 16 → Bool
  kval : Fin 16 → Int

def emptyKRegs : KRegState :=
  { kok := fun _ => false, kval := fun _ => 0 }

def updKok (f : Fin 16 → Bool) (r : Fin 16) (b : Bool) : Fin 16 → Bool :=
  fun x => if x == r then b else f x

/-- Updates known-constant GPR state across a machine instruction `op` (with relocation flag `hr`),
    mirroring `step_kregs` in `x64_pmu_opt_helpers.zed`. -/
def stepKregs (ks : KRegState) (op : MachOp) (hr : Bool) : KRegState :=
  match op with
  | .movRi32 dst imm =>
    if !hr && fitsI32 imm then
      { kok := updKok ks.kok dst true, kval := updReg ks.kval dst imm }
    else
      { ks with kok := updKok ks.kok dst false }
  | .movEaxImm32 imm =>
    if !hr && decide (0 ≤ imm ∧ imm ≤ I32_POS_MAX) then
      { kok := updKok ks.kok REG_RAX true, kval := updReg ks.kval REG_RAX imm }
    else
      { ks with kok := updKok ks.kok REG_RAX false }
  | .xorZero dst =>
    if !hr then
      { kok := updKok ks.kok dst true, kval := updReg ks.kval dst 0 }
    else
      { ks with kok := updKok ks.kok dst false }
  | .movRr dst src =>
    if !hr then
      { kok := updKok ks.kok dst (ks.kok src), kval := updReg ks.kval dst (ks.kval src) }
    else
      { ks with kok := updKok ks.kok dst false }
  | .callRel =>
    { ks with kok := fun r => if isCallerSavedGpr r then false else ks.kok r }
  | .idivR _ =>
    { ks with kok := updKok (updKok ks.kok REG_RAX false) REG_RDX false }
  | .cqo =>
    { ks with kok := updKok ks.kok REG_RDX false }
  | .storeRbp _ _ | .storeZeroRbp _ | .movsdStoreRbp _ _ | .movapsStoreRbp _ _
  | .cmpRr _ _ | .nop | .jmpRel _ | .jccRel _ | .ret =>
    ks
  | .loadRbp dst _ =>
    { ks with kok := updKok ks.kok dst false }
  | .addRr dst _ =>
    { ks with kok := updKok ks.kok dst false }
  | .movsdLoadRbp _ _ | .movapsLoadRbp _ _ =>
    ks

/-- Soundness invariant for `KRegState`: whenever `ks.kok r = true`, `st.gpr r = ks.kval r`. -/
def KRegsSound (st : MachState) (ks : KRegState) : Prop :=
  ∀ r : Fin 16, ks.kok r = true → st.gpr r = ks.kval r

theorem emptyKRegs_sound (st : MachState) : KRegsSound st emptyKRegs := by
  intro r h; simp [emptyKRegs] at h

/-- Theorem: `stepKregs` preserves `KRegsSound` across every machine instruction. -/
theorem stepKregs_sound (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (st : MachState) (ks : KRegState) (hSound : KRegsSound st ks) (op : MachOp) (hr : Bool) :
    KRegsSound (stepMachOp callGpr callXmm callFlags callMem st op) (stepKregs ks op hr) := by
  cases op with
  | movRi32 dst imm =>
    unfold stepMachOp stepKregs KRegsSound
    by_cases hc : (!hr && fitsI32 imm) = true
    · simp only [hc, ↓reduceIte]
      intro r hKok
      by_cases heq : r = dst
      · subst heq; simp [updReg]
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      intro r hKok
      by_cases heq : r = dst
      · subst heq; simp [updKok] at hKok
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
  | movEaxImm32 imm =>
    unfold stepMachOp stepKregs KRegsSound
    by_cases hc : (!hr && decide (0 ≤ imm ∧ imm ≤ I32_POS_MAX)) = true
    · simp only [hc, ↓reduceIte]
      intro r hKok
      by_cases heq : r = REG_RAX
      · subst heq; simp [updReg]
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      intro r hKok
      by_cases heq : r = REG_RAX
      · subst heq; simp [updKok] at hKok
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
  | xorZero dst =>
    unfold stepMachOp stepKregs KRegsSound
    cases hr
    · simp only [Bool.not_false, ↓reduceIte]
      intro r hKok
      by_cases heq : r = dst
      · subst heq; simp [updReg]
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro r hKok
      by_cases heq : r = dst
      · subst heq; simp [updKok] at hKok
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
  | movRr dst src =>
    unfold stepMachOp stepKregs KRegsSound
    cases hr
    · simp only [Bool.not_false, ↓reduceIte]
      intro r hKok
      by_cases heq : r = dst
      · subst heq
        simp only [updKok, beq_self_eq_true, ↓reduceIte] at hKok
        simp only [updReg, beq_self_eq_true, ↓reduceIte]
        exact hSound src hKok
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro r hKok
      by_cases heq : r = dst
      · subst heq; simp [updKok] at hKok
      · simp [updKok, beq_false_of_ne heq] at hKok
        simp [updReg, beq_false_of_ne heq]
        exact hSound r hKok
  | callRel =>
    unfold stepMachOp stepKregs KRegsSound
    intro r hKok
    by_cases hcs : isCallerSavedGpr r = true
    · simp [hcs] at hKok
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hKok ⊢
      exact hSound r hKok
  | idivR _ =>
    unfold stepMachOp stepKregs KRegsSound
    intro r hKok
    by_cases hRdx : r = REG_RDX
    · subst hRdx; simp [updKok] at hKok
    · by_cases hRax : r = REG_RAX
      · subst hRax; simp [updKok, beq_false_of_ne hRdx] at hKok
      · simp [updKok, beq_false_of_ne hRdx, beq_false_of_ne hRax] at hKok
        simp [updReg, beq_false_of_ne hRdx, beq_false_of_ne hRax]
        exact hSound r hKok
  | cqo =>
    unfold stepMachOp stepKregs KRegsSound
    intro r hKok
    by_cases hRdx : r = REG_RDX
    · subst hRdx; simp [updKok] at hKok
    · simp [updKok, beq_false_of_ne hRdx] at hKok
      simp [updReg, beq_false_of_ne hRdx]
      exact hSound r hKok
  | loadRbp dst _ =>
    unfold stepMachOp stepKregs KRegsSound
    intro r hKok
    by_cases heq : r = dst
    · subst heq; simp [updKok] at hKok
    · simp [updKok, beq_false_of_ne heq] at hKok
      simp [updReg, beq_false_of_ne heq]
      exact hSound r hKok
  | addRr dst _ =>
    unfold stepMachOp stepKregs KRegsSound
    intro r hKok
    by_cases heq : r = dst
    · subst heq; simp [updKok] at hKok
    · simp [updKok, beq_false_of_ne heq] at hKok
      simp [updReg, beq_false_of_ne heq]
      exact hSound r hKok
  | storeRbp _ _    => exact hSound
  | storeZeroRbp _  => exact hSound
  | movsdStoreRbp _ _ => exact hSound
  | movapsStoreRbp _ _ => exact hSound
  | movsdLoadRbp _ _ => exact hSound
  | movapsLoadRbp _ _ => exact hSound
  | cmpRr _ _       => exact hSound
  | jmpRel _        => exact hSound
  | jccRel _        => exact hSound
  | ret             => exact hSound
  | nop             => exact hSound

/-- Private frame-slot non-escape property (`esc = false`, `has_frame = true`):
    when the stack frame does not escape, a callee `callRel` cannot overwrite any
    negative 8-byte-aligned `[rbp + disp]` (`disp < 0`, `disp % 8 = 0`) spill slot. -/
def CallPreservesPrivateSlots (rbp : Int) (callMem : Mem → Mem) : Prop :=
  ∀ (m : Mem) (disp : Int), disp < 0 → disp % 8 = 0 →
    readSpan (callMem m) (rbp + disp) 8 = readSpan m (rbp + disp) 8

/-- Helper: two distinct 8-byte-aligned negative `[rbp + disp]` slots are completely disjoint
    byte spans. -/
theorem aligned_rbp_slots_disjoint (rbp d1 d2 : Int)
    (hAlign1 : d1 % 8 = 0) (hAlign2 : d2 % 8 = 0) (hNe : d1 ≠ d2) :
    rbp + d1 + (8 : Nat) ≤ rbp + d2 ∨ rbp + d2 + (8 : Nat) ≤ rbp + d1 := by
  omega

/-- Helper: a 16-byte `movapsStoreRbp` at aligned `d1` is disjoint from an 8-byte slot at
    aligned `d2` iff `d2 ≠ d1` and `d2 ≠ d1 + 8` — matching `wc.set(disp, 99).set(disp + 8, 99)`
    in `scan_const_slots`! -/
theorem aligned_movaps_disjoint_slot (rbp d1 d2 : Int)
    (hAlign1 : d1 % 8 = 0) (hAlign2 : d2 % 8 = 0)
    (hNe0 : d2 ≠ d1) (hNe8 : d2 ≠ d1 + 8) :
    rbp + d1 + (16 : Nat) ≤ rbp + d2 ∨ rbp + d2 + (8 : Nat) ≤ rbp + d1 := by
  omega

/-- Predicate: `op` does not write to the 8-byte aligned private spill slot `[rbp + disp]`
    (and preserves `rbp`). -/
def OpPreservesRbpSlot (disp : Int) : MachOp → Prop
  | .storeRbp _ d       => d ≠ disp
  | .storeZeroRbp d     => d ≠ disp
  | .movsdStoreRbp _ d  => d ≠ disp
  | .movapsStoreRbp _ d => disp ≠ d ∧ disp ≠ d + 8
  | .movRi32 dst _      => dst ≠ REG_RBP
  | .xorZero dst        => dst ≠ REG_RBP
  | .movRr dst _        => dst ≠ REG_RBP
  | .loadRbp dst _      => dst ≠ REG_RBP
  | .addRr dst _        => dst ≠ REG_RBP
  | _                   => True

/-- Theorem: any aligned non-escaping machine instruction satisfying `OpPreservesRbpSlot disp`
    preserves both `st.gpr REG_RBP` and the 8-byte value stored at `[rbp + disp]`. -/
theorem stepMachOp_preserves_rbp_slot
    (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (st : MachState) (disp : Int) (hNeg : disp < 0) (hAlign : disp % 8 = 0)
    (hNoEsc : CallPreservesPrivateSlots (st.gpr REG_RBP) callMem)
    (op : MachOp)
    (hOpAlign : ∀ d, (op = .storeZeroRbp d ∨ (∃ s, op = .storeRbp s d) ∨
                      (∃ s, op = .movsdStoreRbp s d) ∨ (∃ s, op = .movapsStoreRbp s d)) → d % 8 = 0)
    (hPres : OpPreservesRbpSlot disp op) :
    let st' := stepMachOp callGpr callXmm callFlags callMem st op
    st'.gpr REG_RBP = st.gpr REG_RBP ∧
    readSpan st'.mem (st'.gpr REG_RBP + disp) 8 = readSpan st.mem (st.gpr REG_RBP + disp) 8 := by
  cases op with
  | storeRbp src d =>
    have hdA : d % 8 = 0 := hOpAlign d (Or.inr (Or.inl ⟨src, rfl⟩))
    have hDisj := aligned_rbp_slots_disjoint (st.gpr REG_RBP) d disp hdA hAlign hPres
    exact ⟨rfl, readSpan_writeSpan_disjoint st.mem _ _ _ 8 8 hDisj⟩
  | storeZeroRbp d =>
    have hdA : d % 8 = 0 := hOpAlign d (Or.inl rfl)
    have hDisj := aligned_rbp_slots_disjoint (st.gpr REG_RBP) d disp hdA hAlign hPres
    exact ⟨rfl, readSpan_writeSpan_disjoint st.mem _ _ _ 8 8 hDisj⟩
  | movsdStoreRbp src d =>
    have hdA : d % 8 = 0 := hOpAlign d (Or.inr (Or.inr (Or.inl ⟨src, rfl⟩)))
    have hDisj := aligned_rbp_slots_disjoint (st.gpr REG_RBP) d disp hdA hAlign hPres
    exact ⟨rfl, readSpan_writeSpan_disjoint st.mem _ _ _ 8 8 hDisj⟩
  | movapsStoreRbp src d =>
    have hdA : d % 8 = 0 := hOpAlign d (Or.inr (Or.inr (Or.inr ⟨src, rfl⟩)))
    have hDisj := aligned_movaps_disjoint_slot (st.gpr REG_RBP) d disp hdA hAlign hPres.1 hPres.2
    exact ⟨rfl, readSpan_writeSpan_disjoint st.mem _ _ _ 16 8 hDisj⟩
  | callRel =>
    have hRbpNotCaller : isCallerSavedGpr REG_RBP = false := by decide
    simp only [stepMachOp, hRbpNotCaller, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hNoEsc st.mem disp hNeg hAlign⟩
  | movRi32 dst imm =>
    exact ⟨updReg_ne st.gpr dst REG_RBP imm hPres.symm, by simp [stepMachOp, updReg_ne st.gpr dst REG_RBP imm hPres.symm]⟩
  | movEaxImm32 imm =>
    have hNe : REG_RBP ≠ REG_RAX := by decide
    exact ⟨updReg_ne st.gpr REG_RAX REG_RBP imm hNe, by simp [stepMachOp, updReg_ne st.gpr REG_RAX REG_RBP imm hNe]⟩
  | xorZero dst =>
    exact ⟨updReg_ne st.gpr dst REG_RBP 0 hPres.symm, by simp [stepMachOp, updReg_ne st.gpr dst REG_RBP 0 hPres.symm]⟩
  | movRr dst src =>
    exact ⟨updReg_ne st.gpr dst REG_RBP (st.gpr src) hPres.symm, by simp [stepMachOp, updReg_ne st.gpr dst REG_RBP _ hPres.symm]⟩
  | loadRbp dst d =>
    exact ⟨updReg_ne st.gpr dst REG_RBP _ hPres.symm, by simp [stepMachOp, updReg_ne st.gpr dst REG_RBP _ hPres.symm]⟩
  | addRr dst src =>
    exact ⟨updReg_ne st.gpr dst REG_RBP _ hPres.symm, by simp [stepMachOp, updReg_ne st.gpr dst REG_RBP _ hPres.symm]⟩
  | idivR _ =>
    have h1 : REG_RBP ≠ REG_RDX := by decide
    have h2 : REG_RBP ≠ REG_RAX := by decide
    simp only [stepMachOp, updReg_ne _ REG_RDX REG_RBP _ h1, updReg_ne _ REG_RAX REG_RBP _ h2]
    exact ⟨trivial, trivial⟩
  | cqo =>
    have h1 : REG_RBP ≠ REG_RDX := by decide
    simp only [stepMachOp, updReg_ne _ REG_RDX REG_RBP _ h1]
    exact ⟨trivial, trivial⟩
  | movsdLoadRbp _ _ => exact ⟨rfl, rfl⟩
  | movapsLoadRbp _ _ => exact ⟨rfl, rfl⟩
  | cmpRr _ _ => exact ⟨rfl, rfl⟩
  | jmpRel _ => exact ⟨rfl, rfl⟩
  | jccRel _ => exact ⟨rfl, rfl⟩
  | ret => exact ⟨rfl, rfl⟩
  | nop => exact ⟨rfl, rfl⟩

/-- Rematerialization instruction selection matching `x64_mach_const_slot_remat`:
    uses `movEaxImm32 v` when `dst == rax` and `0 ≤ v ≤ I32_POS_MAX`, else `movRi32 dst v`. -/
def rematConstLoad (dst : Fin 16) (v : Int) : MachOp :=
  if dst == REG_RAX && decide (0 ≤ v ∧ v ≤ I32_POS_MAX) then
    .movEaxImm32 v
  else
    .movRi32 dst v

/-- Master Theorem (Part 5):
    Single-write constant spill-slot rematerialization (`x64_mach_const_slot_remat`) is
    exact and flag-preserving: when `[rbp + disp]` holds `v` (`0 ≤ v < 256^8`), replacing
    `loadRbp dst disp` with `rematConstLoad dst v` produces the EXACT same architectural
    machine state (`gpr`, `xmm`, `rflags`, `mem`)! -/
theorem x64_mach_const_slot_remat_sound
    (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (st : MachState) (dst : Fin 16) (disp v : Int)
    (hSlotVal : (readSpan st.mem (st.gpr REG_RBP + disp) 8 : Int) = v) :
    stepMachOp callGpr callXmm callFlags callMem st (rematConstLoad dst v) =
      stepMachOp callGpr callXmm callFlags callMem st (.loadRbp dst disp) := by
  dsimp only [rematConstLoad, stepMachOp]
  rw [hSlotVal]
  by_cases hc : (dst == REG_RAX && decide (0 ≤ v ∧ v ≤ I32_POS_MAX)) = true
  · simp only [hc, ↓reduceIte]
    have hDst : dst = REG_RAX := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    subst hDst
    rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-! ============================================================================
    Part 6: CFG-Wide Backward Dead Spill-Store Elimination (`x64_mach_spill_dse`),
            Per-Block Dead Register DCE (`x64_mach_dead_reg_dce`), and
            Fallthrough Jump Elision (`x64_mach_drop_fallthrough_jmps`)
    ============================================================================ -/

/-- Set of live 8-byte-aligned negative `[rbp + disp]` spill slots. -/
abbrev SlotSet := Int → Bool

def slotSetEmpty : SlotSet := fun _ => false

def slotSetAdd (s : SlotSet) (disp : Int) : SlotSet :=
  fun d => if d == disp then true else s d

def slotSetDel (s : SlotSet) (disp : Int) : SlotSet :=
  fun d => if d == disp then false else s d

def slotSetUnion (s1 s2 : SlotSet) : SlotSet :=
  fun d => s1 d || s2 d

def slotSetSub (s1 s2 : SlotSet) : SlotSet :=
  fun d => s1 d && !s2 d

def slotSetSubset (s1 s2 : SlotSet) : Prop :=
  ∀ d : Int, s1 d = true → s2 d = true

/-- Byte-level predicate: byte address `a` belongs to a dead private spill slot (`disp ∉ live`). -/
def IsPrivateSlotByte (rbp : Int) (a : Int) (disp : Int) : Prop :=
  disp < 0 ∧ disp % 8 = 0 ∧ rbp + disp ≤ a ∧ a < rbp + disp + 8

/-- Spill-slot-masked machine state equivalence:
    `s1` and `s2` agree identically on `gpr`, `xmm`, `rflags`, and on every byte `a` EXCEPT
    bytes inside dead private spill slots (`disp < 0`, `disp % 8 = 0`, `live disp = false`). -/
structure StateEqLiveSlots (live : SlotSet) (s1 s2 : MachState) : Prop where
  gprEq   : s1.gpr = s2.gpr
  xmmEq   : s1.xmm = s2.xmm
  flagsEq : s1.rflags = s2.rflags
  memEq   : ∀ a : Int,
    (∀ disp : Int, IsPrivateSlotByte (s1.gpr REG_RBP) a disp → live disp = true) →
    s1.mem a = s2.mem a

theorem stateEqLiveSlots_refl (live : SlotSet) (st : MachState) :
    StateEqLiveSlots live st st where
  gprEq := rfl
  xmmEq := rfl
  flagsEq := rfl
  memEq := fun _ _ => rfl

/-- Monotonicity: if `live1 ⊆ live2` and `s1 ≈_{live2} s2`, then `s1 ≈_{live1} s2`. -/
theorem stateEqLiveSlots_mono (live1 live2 : SlotSet) (s1 s2 : MachState)
    (hSub : slotSetSubset live1 live2) (hEq : StateEqLiveSlots live2 s1 s2) :
    StateEqLiveSlots live1 s1 s2 where
  gprEq := hEq.gprEq
  xmmEq := hEq.xmmEq
  flagsEq := hEq.flagsEq
  memEq := fun a ha => hEq.memEq a (fun d hd => hSub d (ha d hd))

/-- Helper: in `StateEqLiveSlots live s1 s2`, any live aligned spill slot reads identically. -/
theorem stateEqLiveSlots_read_live_slot (live : SlotSet) (s1 s2 : MachState)
    (hEq : StateEqLiveSlots live s1 s2) (disp : Int)
    (hNeg : disp < 0) (hAlign : disp % 8 = 0) (hLive : live disp = true) :
    readSpan s1.mem (s1.gpr REG_RBP + disp) 8 = readSpan s2.mem (s2.gpr REG_RBP + disp) 8 := by
  rw [← hEq.gprEq]
  apply readSpan_congr
  intro a ha1 ha2
  apply hEq.memEq a
  intro d' ⟨hNeg', hAlign', ha1', ha2'⟩
  have hSame : d' = disp := by omega
  subst hSame
  exact hLive

/-- Core Dead Spill-Store Elimination Theorem (Part 6A):
    Deleting an 8-byte aligned `[rbp + disp]` store (`storeRbp`, `storeZeroRbp`, or `movsdStoreRbp`)
    when `disp ∉ liveAfter` preserves `StateEqLiveSlots liveAfter`! -/
theorem dead_spill_store_elim_sound
    (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (liveAfter : SlotSet) (st : MachState) (disp : Int)
    (hNeg : disp < 0) (hAlign : disp % 8 = 0) (hDead : liveAfter disp = false)
    (op : MachOp)
    (hIsStore : (∃ s, op = .storeRbp s disp) ∨ op = .storeZeroRbp disp ∨ (∃ s, op = .movsdStoreRbp s disp)) :
    StateEqLiveSlots liveAfter
      (stepMachOp callGpr callXmm callFlags callMem st op)
      st := by
  have hWriteCase : ∀ wval : Int,
      StateEqLiveSlots liveAfter
        { st with mem := writeSpan st.mem (st.gpr REG_RBP + disp) wval 8 } st := by
    intro wval
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro a ha
    unfold writeSpan
    by_cases hIn : st.gpr REG_RBP + disp ≤ a ∧ a < st.gpr REG_RBP + disp + 8
    · exfalso
      have hT : liveAfter disp = true := ha disp ⟨hNeg, hAlign, hIn.1, hIn.2⟩
      rw [hDead] at hT
      exact Bool.false_ne_true hT
    · simp [hIn]
  rcases hIsStore with ⟨s, rfl⟩ | rfl | ⟨s, rfl⟩
  · exact hWriteCase (st.gpr s)
  · exact hWriteCase 0
  · exact hWriteCase (st.xmm s)

/-- Backward liveness transfer function for a single spill-slot instruction, matching the backward
    loop in `x64_mach_spill_dse` (`x64_pmu_opt_helpers.zed`). Note that 16-byte `movaps` ops
    touch BOTH `disp` and `disp + 8`. -/
def spillLiveBefore (liveAfter : SlotSet) : MachOp → SlotSet
  | .storeRbp _ d       => slotSetDel liveAfter d
  | .storeZeroRbp d     => slotSetDel liveAfter d
  | .movsdStoreRbp _ d  => slotSetDel liveAfter d
  | .movapsStoreRbp _ d => slotSetDel (slotSetDel liveAfter d) (d + 8)
  | .loadRbp _ d        => slotSetAdd liveAfter d
  | .movsdLoadRbp _ d   => slotSetAdd liveAfter d
  | .movapsLoadRbp _ d  => slotSetAdd (slotSetAdd liveAfter d) (d + 8)
  | _                   => liveAfter

/-- Backward liveness soundness for a kept `[rbp + disp]` load: if `s1 ≈_{liveBefore} s2`,
    then stepping `loadRbp dst disp` produces `s1' ≈_{liveAfter} s2'`. -/
theorem spill_load_preserves_stateEqLiveSlots
    (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (liveAfter : SlotSet) (s1 s2 : MachState) (dst : Fin 16) (disp : Int)
    (hNeg : disp < 0) (hAlign : disp % 8 = 0) (hNotRbp : dst ≠ REG_RBP)
    (hEq : StateEqLiveSlots (spillLiveBefore liveAfter (.loadRbp dst disp)) s1 s2) :
    StateEqLiveSlots liveAfter
      (stepMachOp callGpr callXmm callFlags callMem s1 (.loadRbp dst disp))
      (stepMachOp callGpr callXmm callFlags callMem s2 (.loadRbp dst disp)) := by
  have hLiveDisp : spillLiveBefore liveAfter (.loadRbp dst disp) disp = true := by
    simp [spillLiveBefore, slotSetAdd]
  have hReadEq := stateEqLiveSlots_read_live_slot _ s1 s2 hEq disp hNeg hAlign hLiveDisp
  dsimp only [stepMachOp]
  refine ⟨?_, hEq.xmmEq, hEq.flagsEq, ?_⟩
  · rw [hReadEq, hEq.gprEq]
  · intro a ha
    have hRbpEq : updReg s1.gpr dst (readSpan s1.mem (s1.gpr REG_RBP + disp) 8 : Int) REG_RBP =
        s1.gpr REG_RBP := updReg_ne s1.gpr dst REG_RBP _ hNotRbp.symm
    apply hEq.memEq a
    intro d' hd'
    have hd'' : IsPrivateSlotByte
        (updReg s1.gpr dst (readSpan s1.mem (s1.gpr REG_RBP + disp) 8 : Int) REG_RBP) a d' := by
      rw [hRbpEq]
      exact hd'
    have hAfter := ha d' hd''
    unfold spillLiveBefore slotSetAdd
    by_cases he : d' = disp
    · subst he; simp
    · simp [beq_false_of_ne he, hAfter]

/-- Backward liveness soundness for a kept `[rbp + disp]` store: if `s1 ≈_{liveBefore} s2`,
    then stepping `storeRbp src disp` produces `s1' ≈_{liveAfter} s2'`. -/
theorem spill_store_preserves_stateEqLiveSlots
    (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (liveAfter : SlotSet) (s1 s2 : MachState) (src : Fin 16) (disp : Int)
    (hNeg : disp < 0) (hAlign : disp % 8 = 0)
    (hEq : StateEqLiveSlots (spillLiveBefore liveAfter (.storeRbp src disp)) s1 s2) :
    StateEqLiveSlots liveAfter
      (stepMachOp callGpr callXmm callFlags callMem s1 (.storeRbp src disp))
      (stepMachOp callGpr callXmm callFlags callMem s2 (.storeRbp src disp)) := by
  dsimp only [stepMachOp]
  refine ⟨hEq.gprEq, hEq.xmmEq, hEq.flagsEq, ?_⟩
  intro a ha
  unfold writeSpan
  rw [← hEq.gprEq]
  by_cases hIn : s1.gpr REG_RBP + disp ≤ a ∧ a < s1.gpr REG_RBP + disp + 8
  · simp [hIn]
  · simp only [show ¬(s1.gpr REG_RBP + disp ≤ a ∧ a < s1.gpr REG_RBP + disp + (8 : Nat)) from hIn, ↓reduceIte]
    apply hEq.memEq a
    intro d' ⟨hNeg', hAlign', ha1', ha2'⟩
    have hNe : d' ≠ disp := by
      intro hSame
      subst hSame
      exact hIn ⟨ha1', ha2'⟩
    have hAfter := ha d' ⟨hNeg', hAlign', ha1', ha2'⟩
    unfold spillLiveBefore slotSetDel
    simp [beq_false_of_ne hNe, hAfter]

/-- CFG Fixed-Point Liveness Soundness Condition matching `solve_spill_liveness` in
    `x64_pmu_opt_helpers.zed`: when fixed-point iteration converges (`!chg`), every block `b`
    satisfies `liveOut b = liveIn (s0 b) ∪ liveIn (s1 b)` and `liveIn b = use b ∪ (liveOut b \ def b)`. -/
structure CfgLivenessFixedPoint (nb : Nat) (s0 s1 : Nat → Option Nat)
    (useBlk defBlk liveIn liveOut : Nat → SlotSet) : Prop where
  outEq : ∀ b < nb,
    liveOut b = slotSetUnion
      (match s0 b with | some t => liveIn t | none => slotSetEmpty)
      (match s1 b with | some t => liveIn t | none => slotSetEmpty)
  inEq : ∀ b < nb,
    liveIn b = slotSetUnion (useBlk b) (slotSetSub (liveOut b) (defBlk b))

/-- Theorem: at any converged CFG fixed point, every successor's `liveIn` is a subset of
    the predecessor's `liveOut` — ensuring `StateEqLiveSlots` transfers across CFG edges! -/
theorem cfg_liveness_edge_subset (nb : Nat) (s0 s1 : Nat → Option Nat)
    (useBlk defBlk liveIn liveOut : Nat → SlotSet)
    (hFp : CfgLivenessFixedPoint nb s0 s1 useBlk defBlk liveIn liveOut)
    (b t : Nat) (hb : b < nb)
    (hEdge : s0 b = some t ∨ s1 b = some t) :
    slotSetSubset (liveIn t) (liveOut b) := by
  intro d hd
  rw [hFp.outEq b hb]
  unfold slotSetUnion
  cases hEdge with
  | inl h0 => simp [h0, hd]
  | inr h1 => simp [h1, hd]

/-! ### Per-Block Dead Register & Dead-Flags DCE (`x64_mach_dead_reg_dce`) -/

/-- Register-liveness mask matching `(lg, lx, lf)` in `x64_mach_dead_reg_dce`. -/
structure RegLiveMask where
  lg : Fin 16 → Bool
  lx : Fin 16 → Bool
  lf : Bool

/-- Register-liveness-masked state equivalence: two machine states agree on memory and on
    all currently live GPRs, live XMMs, and `rflags` (when `lf = true`). -/
structure StateEqLiveRegs (mask : RegLiveMask) (s1 s2 : MachState) : Prop where
  gprEq   : ∀ r : Fin 16, mask.lg r = true → s1.gpr r = s2.gpr r
  xmmEq   : ∀ r : Fin 16, mask.lx r = true → s1.xmm r = s2.xmm r
  flagsEq : mask.lf = true → s1.rflags = s2.rflags
  memEq   : s1.mem = s2.mem

/-- Theorem (Part 6B — Pure Dead Def Elimination, `dk = 1`):
    Deleting a flag-preserving pure GPR def (`movRi32`, `movRr`, `movEaxImm32`) whose destination
    register `dst` is dead (`mask.lg dst = false`) preserves `StateEqLiveRegs mask`! -/
theorem dead_pure_reg_def_elim_sound
    (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (mask : RegLiveMask) (st : MachState) (dst : Fin 16)
    (hDead : mask.lg dst = false)
    (op : MachOp)
    (hPure : (∃ imm, op = .movRi32 dst imm) ∨ (∃ src, op = .movRr dst src)) :
    StateEqLiveRegs mask
      (stepMachOp callGpr callXmm callFlags callMem st op) st := by
  rcases hPure with ⟨imm, rfl⟩ | ⟨src, rfl⟩
  · refine ⟨?_, fun _ _ => rfl, fun _ => rfl, rfl⟩
    intro r hLive
    have hNe : r ≠ dst := fun h => by subst h; rw [hDead] at hLive; exact Bool.false_ne_true hLive
    exact updReg_ne st.gpr dst r imm hNe
  · refine ⟨?_, fun _ _ => rfl, fun _ => rfl, rfl⟩
    intro r hLive
    have hNe : r ≠ dst := fun h => by subst h; rw [hDead] at hLive; exact Bool.false_ne_true hLive
    exact updReg_ne st.gpr dst r (st.gpr src) hNe

/-- Theorem (Part 6C — Dead-Flags Dead Def Elimination, `dk = 2 ∧ !lf`):
    Deleting a flag-clobbering ALU def (`addRr` or `xorZero`) whose destination `dst` is dead
    (`mask.lg dst = false`) AND flags are dead (`mask.lf = false`) preserves `StateEqLiveRegs mask`! -/
theorem dead_flag_reg_def_elim_sound
    (callGpr callXmm : Fin 16 → Int) (callFlags : Int) (callMem : Mem → Mem)
    (mask : RegLiveMask) (st : MachState) (dst : Fin 16)
    (hDeadReg : mask.lg dst = false) (hDeadFlags : mask.lf = false)
    (op : MachOp)
    (hFlagOp : op = .xorZero dst ∨ (∃ src, op = .addRr dst src)) :
    StateEqLiveRegs mask
      (stepMachOp callGpr callXmm callFlags callMem st op) st := by
  rcases hFlagOp with rfl | ⟨src, rfl⟩
  · refine ⟨?_, fun _ _ => rfl, fun hLf => absurd hLf (by simp [hDeadFlags]), rfl⟩
    intro r hLive
    have hNe : r ≠ dst := fun h => by subst h; rw [hDeadReg] at hLive; exact Bool.false_ne_true hLive
    exact updReg_ne st.gpr dst r 0 hNe
  · refine ⟨?_, fun _ _ => rfl, fun hLf => absurd hLf (by simp [hDeadFlags]), rfl⟩
    intro r hLive
    have hNe : r ≠ dst := fun h => by subst h; rw [hDeadReg] at hLive; exact Bool.false_ne_true hLive
    exact updReg_ne st.gpr dst r (st.gpr dst + st.gpr src) hNe

/-! ### Fallthrough Jump Elision (`x64_mach_drop_fallthrough_jmps`) -/

/-- Computes the next kept PC starting at index `pc` (or `n` if none remain). -/
def nextKeptPc (keep : Nat → Bool) (n : Nat) : Nat → Nat
  | pc =>
    if h : pc < n then
      if keep pc then pc else nextKeptPc keep n (pc + 1)
    else
      n
termination_by pc => n - pc

/-- Theorem (Part 6D — Fallthrough `jmp_rel32` Elision):
    If instruction `k < n` is an unconditional `jmp_rel32` targeting `t = nextKeptPc keep n (k + 1)`,
    then setting `keep k := false` causes execution starting at `k` to advance to the EXACT same
    next kept PC `t` as executing the jump! -/
theorem drop_fallthrough_jmp_sound (keep : Nat → Bool) (n k : Nat) (hk : k < n) :
    let keep' := fun i => if i == k then false else keep i
    (∀ i, k < i → keep' i = keep i) →
    nextKeptPc keep' n k = nextKeptPc keep n (k + 1) := by
  intro keep' hAgree
  rw [nextKeptPc]
  simp only [hk, ↓reduceDIte]
  have hkFalse : keep' k = false := by simp [keep']
  rw [hkFalse]
  simp only [Bool.false_eq_true, ↓reduceIte]
  suffices ∀ m i, n - i = m → k < i → nextKeptPc keep' n i = nextKeptPc keep n i by
    exact this (n - (k + 1)) (k + 1) rfl (by omega)
  intro m
  induction m with
  | zero =>
    intro i hm _
    have hGe : ¬ i < n := by omega
    unfold nextKeptPc
    simp [hGe]
  | succ m' ih =>
    intro i hm hGt
    have hLt : i < n := by omega
    unfold nextKeptPc
    simp only [hLt, ↓reduceDIte, hAgree i hGt]
    cases keep i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega) (by omega)
    · simp only [↓reduceIte]

/-! ============================================================================
    Part 7: 10 Constructive Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Strict Necessity of Every Guard & Precondition
    ============================================================================ -/

/-- Helper zero-initialized memory for constructive counterexamples. -/
def zeroMem : Mem := fun _ => 0

/-- Helper zero-initialized machine state with frame pointer `rbp = 1024`. -/
def baseMachState : MachState :=
  { gpr    := updReg (fun _ => 0) REG_RBP 1024
    xmm    := fun _ => 0
    rflags := 0
    mem    := zeroMem }

/-- Negative Control 1 (Exact-Width Guard Necessity):
    Forwarding an 8-byte stored value `v = 0x0102030405060708` directly to a 4-byte load
    at the same `(base, offset)` WITHOUT exact-width matching is unsound: the 4-byte load
    reads `0x05060708 ≠ v`. -/
theorem neg_width_mismatch_8_to_4_unsound :
    ¬ (∀ (m : Mem) (addr v : Int),
        (readSpan (writeSpan m addr v 8) addr 4 : Int) = v) := by
  intro hAll
  have h := hAll zeroMem 0 0x0102030405060708
  revert h
  decide

/-- Negative Control 2 (Partial Byte-Range Overlap Invalidation Necessity):
    After an 8-byte store of `v1 = 0x1122334455667788` at offset 0, a 1-byte store of `0xAA`
    at offset 0 overlaps a subspan of `[0, 8)`. Failing to invalidate the 8-byte entry causes a
    subsequent 8-byte load at offset 0 to diverge from `v1`. -/
theorem neg_subspan_byte_overlap_unsound :
    ¬ (∀ (m : Mem) (addr v1 v2 : Int),
        readSpan (writeSpan (writeSpan m addr v1 8) addr v2 1) addr 8 =
          truncWidth v1 8) := by
  intro hAll
  have h := hAll zeroMem 0 0x1122334455667788 0xAA
  revert h
  decide

/-- Negative Control 3 (Conservative Unknown-Alias Invalidation Necessity):
    When two distinct base registers `b1 = 1` and `b2 = 2` carry unknown alias class `alias = 0`
    and resolve to the same concrete address `baseAddr 1 = baseAddr 2 = 64`, skipping invalidation
    on a store to `b2` causes forwarding from `b1` to return a stale value. -/
theorem neg_unknown_alias_distinct_base_unsound :
    ¬ (∀ (baseAddr : Int → Int) (m : Mem) (v1 v2 : Int),
        readSpan (writeSpan (writeSpan m (baseAddr 1) v1 8) (baseAddr 2) v2 8) (baseAddr 1) 8 =
          truncWidth v1 8) := by
  intro hAll
  have h := hAll (fun _ => 64) zeroMem 111 222
  revert h
  decide

/-- Negative Control 4 (Call/Barrier Clearing Necessity):
    An intervening callee `call` may overwrite `(base, 0)`. Forwarding a pre-call store
    across a call without clearing `StlfTable` is unsound. -/
theorem neg_missing_call_barrier_unsound :
    ¬ (∀ (callMem : Mem → Mem) (m : Mem) (addr v : Int),
        readSpan (callMem (writeSpan m addr v 8)) addr 8 = truncWidth v 8) := by
  intro hAll
  have h := hAll (fun _ => zeroMem) zeroMem 0 42
  revert h
  decide

/-- Negative Control 5 (Post-RA Physical-Location Clobber Pruning Necessity):
    In post-regalloc STLF, if vreg `v` is mapped to `rax`, storing `v` to memory and then
    overwriting `rax` with `999` makes forwarding `ra v` unsound unless `stlfPruneClobbered`
    invalidates the entry. -/
theorem neg_ra_clobbered_gpr_forwarding_unsound :
    ¬ (∀ (st : RaMachineState) (addr wval : Int),
        let st1 := { st with mem := writeSpan st.mem addr (readPhysLoc st (.gpr REG_RAX)) 8 }
        let st2 := writePhysLoc st1 (.gpr REG_RAX) wval
        readSpan st2.mem addr 8 = truncWidth (readPhysLoc st2 (.gpr REG_RAX)) 8) := by
  intro hAll
  let st0 : RaMachineState :=
    { gpr := updReg (fun _ => 0) REG_RAX 77, xmm := fun _ => 0, spill := fun _ => 0, mem := zeroMem }
  have h := hAll st0 0 999
  revert h
  decide

/-- Negative Control 6 (Checked-Int Caller-Saved GPR Clobber Pruning Necessity):
    A checked-int runtime slow path clobbers caller-saved `rax`. Forwarding a stored vreg held
    in `rax` across a checked-int op without `clobberCaller = true` pruning is unsound. -/
theorem neg_checked_int_caller_saved_clobber_unsound :
    ¬ (∀ (st : RaMachineState) (clobGpr : Fin 16 → Int) (addr : Int),
        let st1 := { st with mem := writeSpan st.mem addr (readPhysLoc st (.gpr REG_RAX)) 8 }
        let st2 := applyCallerSavedClobber st1 clobGpr
        readSpan st2.mem addr 8 = truncWidth (readPhysLoc st2 (.gpr REG_RAX)) 8) := by
  intro hAll
  let st0 : RaMachineState :=
    { gpr := updReg (fun _ => 0) REG_RAX 55, xmm := fun _ => 0, spill := fun _ => 0, mem := zeroMem }
  have h := hAll st0 (fun _ => 888) 0
  revert h
  decide

/-- Negative Control 7 (Non-Escaping Stack Frame Guard `esc = false` Necessity):
    If the stack frame escapes (`esc = true`), a callee `callRel` can overwrite `[rbp - 8]`.
    Rematerializing `[rbp - 8]` from its single `rbp`-relative constant store is then unsound. -/
theorem neg_escaped_stack_slot_remat_unsound :
    ¬ (∀ (callMem : Mem → Mem) (st : MachState),
        let st1 := stepMachOp (fun _ => 0) (fun _ => 0) 0 callMem st (.storeZeroRbp (-8))
        let st2 := stepMachOp (fun _ => 0) (fun _ => 0) 0 callMem st1 .callRel
        stepMachOp (fun _ => 0) (fun _ => 0) 0 callMem st2 (rematConstLoad REG_RCX 0) =
          stepMachOp (fun _ => 0) (fun _ => 0) 0 callMem st2 (.loadRbp REG_RCX (-8))) := by
  intro hAll
  let evilCall : Mem → Mem := fun m => writeSpan m (1024 + (-8)) 12345 8
  have h := hAll evilCall baseMachState
  have hRcx : (stepMachOp (fun _ => 0) (fun _ => 0) 0 evilCall
      (stepMachOp (fun _ => 0) (fun _ => 0) 0 evilCall
        (stepMachOp (fun _ => 0) (fun _ => 0) 0 evilCall baseMachState (.storeZeroRbp (-8)))
        .callRel)
      (rematConstLoad REG_RCX 0)).gpr REG_RCX =
    (stepMachOp (fun _ => 0) (fun _ => 0) 0 evilCall
      (stepMachOp (fun _ => 0) (fun _ => 0) 0 evilCall
        (stepMachOp (fun _ => 0) (fun _ => 0) 0 evilCall baseMachState (.storeZeroRbp (-8)))
        .callRel)
      (.loadRbp REG_RCX (-8))).gpr REG_RCX := congrArg (fun s => s.gpr REG_RCX) h
  revert hRcx
  decide

/-- Negative Control 8 (16-Byte `movaps` High-Lane `disp + 8` Invalidation Necessity):
    A 16-byte `movapsStoreRbp` at `[rbp - 16]` writes bytes `[rbp - 16, rbp)`, which overwrites
    the 8-byte slot `[rbp - 8]`. Failing to mark `disp + 8` (`-8`) clobbered in `scan_const_slots`
    makes rematerializing `[rbp - 8]` unsound. -/
theorem neg_movaps_16byte_overlap_remat_unsound :
    ¬ (∀ (st : MachState),
        let st1 := stepMachOp (fun _ => 0) (fun _ => 0) 0 id st (.storeZeroRbp (-8))
        let st2 := stepMachOp (fun _ => 0) (fun _ => 0) 0 id st1 (.movapsStoreRbp REG_RAX (-16))
        stepMachOp (fun _ => 0) (fun _ => 0) 0 id st2 (rematConstLoad REG_RCX 0) =
          stepMachOp (fun _ => 0) (fun _ => 0) 0 id st2 (.loadRbp REG_RCX (-8))) := by
  intro hAll
  let stXmm : MachState :=
    { baseMachState with xmm := updReg (fun _ => 0) REG_RAX (256 ^ 8 * 7) }
  have h := hAll stXmm
  have hRcx : (stepMachOp (fun _ => 0) (fun _ => 0) 0 id
      (stepMachOp (fun _ => 0) (fun _ => 0) 0 id
        (stepMachOp (fun _ => 0) (fun _ => 0) 0 id stXmm (.storeZeroRbp (-8)))
        (.movapsStoreRbp REG_RAX (-16)))
      (rematConstLoad REG_RCX 0)).gpr REG_RCX =
    (stepMachOp (fun _ => 0) (fun _ => 0) 0 id
      (stepMachOp (fun _ => 0) (fun _ => 0) 0 id
        (stepMachOp (fun _ => 0) (fun _ => 0) 0 id stXmm (.storeZeroRbp (-8)))
        (.movapsStoreRbp REG_RAX (-16)))
      (.loadRbp REG_RCX (-8))).gpr REG_RCX := congrArg (fun s => s.gpr REG_RCX) h
  revert hRcx
  decide

/-- Negative Control 9 (CFG Union Liveness Necessity for Spill DSE):
    Deleting a `[rbp - 8]` store when `-8` is live on a successor branch (`liveOut (-8) = true`)
    breaks `StateEqLiveSlots` and causes a subsequent load of `[rbp - 8]` to observe a stale value. -/
theorem neg_dead_spill_dse_live_across_branch_unsound :
    ¬ (∀ (st : MachState),
        let liveOut := slotSetAdd slotSetEmpty (-8)
        StateEqLiveSlots liveOut
          (stepMachOp (fun _ => 0) (fun _ => 0) 0 id st (.storeRbp REG_RCX (-8))) st) := by
  intro hAll
  let st1 : MachState := { baseMachState with gpr := updReg baseMachState.gpr REG_RCX 42 }
  have h := hAll st1
  have hMem : (stepMachOp (fun _ => 0) (fun _ => 0) 0 id st1 (.storeRbp REG_RCX (-8))).mem (1024 + (-8)) =
      st1.mem (1024 + (-8)) := by
    apply h.memEq (1024 + (-8))
    intro d ⟨_, hAlign, hLo, hHi⟩
    have hRbp : (stepMachOp (fun _ => 0) (fun _ => 0) 0 id st1 (.storeRbp REG_RCX (-8))).gpr REG_RBP = 1024 := by
      decide
    rw [hRbp] at hLo hHi
    have hEq : d = -8 := by omega
    subst hEq
    rfl
  revert hMem
  decide

/-- Negative Control 10 (Dead-Flags Guard `!lf` Necessity for Per-Block Dead Register DCE):
    Deleting a flag-writing `addRr REG_RCX REG_RDX` (`dk = 2`) when `rflags` is live (`lf = true`)
    diverges in `rflags` even though `REG_RCX` itself is dead (`lg REG_RCX = false`). -/
theorem neg_dead_reg_dce_live_rflags_unsound :
    ¬ (∀ (st : MachState),
        let mask : RegLiveMask :=
          { lg := fun r => r != REG_RCX, lx := fun _ => false, lf := true }
        StateEqLiveRegs mask
          (stepMachOp (fun _ => 0) (fun _ => 0) 0 id st (.addRr REG_RCX REG_RDX)) st) := by
  intro hAll
  let st1 : MachState :=
    { baseMachState with
      gpr := updReg (updReg baseMachState.gpr REG_RCX 10) REG_RDX 5
      rflags := 0 }
  have h := hAll st1
  have hFl := h.flagsEq rfl
  revert hFl
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses
    ============================================================================ -/

/-- Witness 1: Predicate checks mirroring `test_predicates` in `stlf_test.zed`. -/
theorem witness_stlf_predicates :
    isValidStlfWidth 1 = true ∧
    isValidStlfWidth 2 = true ∧
    isValidStlfWidth 4 = true ∧
    isValidStlfWidth 8 = true ∧
    isValidStlfWidth 0 = false ∧
    isValidStlfWidth 3 = false ∧
    isValidStlfWidth 16 = false ∧
    byteRangesOverlap 0 8 8 8 = false ∧
    byteRangesOverlap 0 8 7 1 = true ∧
    byteRangesOverlap 0 4 2 4 = true ∧
    basesMayAlias 1 0 2 0 = true ∧
    basesMayAlias 1 10 2 20 = false ∧
    basesMayAlias (-1) 10 2 20 = true ∧
    storeConflictsEntry 1 0 8 0 1 8 8 0 = false ∧
    storeConflictsEntry 1 0 8 0 1 4 4 0 = true ∧
    storeConflictsEntry 2 0 8 20 1 0 8 10 = false := by
  decide

/-- Witness 2: Multi-width exact STLF forwarding & store-overwrite-store mirroring
    `test_exact_widths_and_multi_slot` in `stlf_test.zed`. -/
theorem witness_exact_widths_and_multi_slot :
    x64StlfAnalyzeStream
      [ { op := .store, base := 1, offset := 0, width := 1, val := 101, alias := 0, blk := 0 }
      , { op := .store, base := 1, offset := 1, width := 1, val := 102, alias := 0, blk := 0 }
      , { op := .store, base := 1, offset := 2, width := 2, val := 103, alias := 0, blk := 0 }
      , { op := .store, base := 1, offset := 8, width := 8, val := 104, alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 0, width := 1, val := -1,  alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 1, width := 1, val := -1,  alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 2, width := 2, val := -1,  alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 8, width := 8, val := -1,  alias := 0, blk := 0 }
      , { op := .store, base := 1, offset := 8, width := 8, val := 204, alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 8, width := 8, val := -1,  alias := 0, blk := 0 }
      ] = [-1, -1, -1, -1, 101, 102, 103, 104, -1, 204] := by
  decide

/-- Witness 3: Disjoint positive alias classes vs unknown-alias kill mirroring
    `test_aliasing_rules` in `stlf_test.zed`. -/
theorem witness_aliasing_rules :
    x64StlfAnalyzeStream
      [ { op := .store, base := 1, offset := 0, width := 8, val := 500, alias := 1, blk := 0 }
      , { op := .store, base := 2, offset := 0, width := 8, val := 600, alias := 2, blk := 0 }
      , { op := .load,  base := 1, offset := 0, width := 8, val := -1,  alias := 1, blk := 0 }
      , { op := .load,  base := 2, offset := 0, width := 8, val := -1,  alias := 2, blk := 0 }
      , { op := .store, base := 3, offset := 0, width := 8, val := 700, alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 0, width := 8, val := -1,  alias := 1, blk := 0 }
      , { op := .load,  base := 2, offset := 0, width := 8, val := -1,  alias := 2, blk := 0 }
      , { op := .load,  base := 3, offset := 0, width := 8, val := -1,  alias := 0, blk := 0 }
      ] = [-1, -1, 500, 600, -1, -1, -1, 700] := by
  decide

/-- Witness 4: Width mismatch and subspan-overlap fail-closed rejection mirroring
    `the width-mismatch and subspan-overlap test` in `stlf_test.zed`. -/
theorem witness_width_mismatch_and_subspan_overlap :
    x64StlfAnalyzeStream
      [ { op := .store, base := 1, offset := 0, width := 8, val := 10, alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 0, width := 4, val := -1, alias := 0, blk := 0 }
      , { op := .store, base := 1, offset := 0, width := 1, val := 40, alias := 0, blk := 0 }
      , { op := .load,  base := 1, offset := 0, width := 8, val := -1, alias := 0, blk := 0 }
      ] = [-1, -1, -1, -1] := by
  decide

/-- Witness 5: Post-RA caller-saved checked-int clobber vs callee-saved preservation. -/
theorem witness_ra_checked_int_callee_vs_caller :
    let ra : RaPlan := fun v =>
      if v == 1 then .gpr REG_RAX
      else if v == 2 then .gpr REG_RBX
      else .unmapped
    x64StlfAnalyzeIrRa ra false true
      [ { blk := 0, op := .storeI64 0 0 1 .i64 false }
      , { blk := 0, op := .storeI64 0 8 2 .i64 false }
      , { blk := 0, op := .checkedInt 3 false }
      , { blk := 0, op := .loadI64 0 0 4 }
      , { blk := 0, op := .loadI64 0 8 5 }
      ] = [-1, -1, -1, -1, 2] := by
  decide

end ZedVerify.StlfStoreToLoadForwardSound
