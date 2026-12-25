/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Post-Schedule x86-64 Machine-Level Store-to-Load Forwarding (STLF) and
  Redundant `[rbp - off]` Spill-Reload Elimination
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StlfMachReloadForwardSound.lean
  Mirrors:
    - zed/backend/x64_full/stlf.zed (`STLF_OP`, `STLF_K`, `byte_ranges_overlap`,
      `store_conflicts_entry`, `stlf_record_store`, `stlf_lookup_load`,
      `is_caller_saved_gpr_loc`, `x64_stlf_analyze_stream`, `x64_stlf_optimize_ir`)
    - zed/backend/x64_full/x64_peephole.zed (`EbbCache`, `is_fp`, `is_rbp_slot`,
      `cache_step`, `try_ebb_rbp`, `try_rewrite_pair`, `peep_reencode_and_remap`)
    - zed/backend/x64_full/x64_inst_sched.zed (`schedule_x64_block`, `@cryptosafe`
      verbatim bypass, relocation pinning, `[rbp + off]` disjointness)
    - zed/backend/x64_full/x64_peephole_ext.zed (`is_cryptosafe` verbatim bypass)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — x86-64 Machine Architecture, Byte-Granular Memory & Frame Alias Safety
      - 16 physical GPRs (`Gpr`), 16 XMMs (`Xmm`), `isFrameReg`, `isCallerSaved`
      - Exact architectural `RFlags` (`zf`, `sf`, `cf`, `of`) and condition codes (`CondCode`)
      - Little-endian byte-granular memory (`Mem`, `writeBytes`, `readBytes`, `encodeLE`, `decodeLE`)
      - Verified byte-level store-to-load & disjointness theorems (`readBytes_writeBytes_same`,
        `readBytes_writeBytes_disjoint`, `decodeLE_encodeLE`)
      - Multi-width `byteRangesOverlap` (`w ∈ {1, 2, 4, 8}`) and `FrameLayout` / `NonEscapingAliasSafe`

    Part 2 — Post-Schedule x86-64 Machine Instructions, Operational Semantics & Perceus RC
      - `X64Inst` covering register moves, ALU/flag ops (`xor32RR`, `addRR`, `cmpRR`, `testRR`),
        multi-width `loadMem`/`storeMem`, `storeZeroMem`, `movsdLoad`/`movsdStore`,
        `leaFrame` (frame escape), Perceus `rcInc`/`rcDec`, `callRel`, `jccRel`, `jmpRel`,
        `cryptoBarrier`, `ret`
      - `MachState` with exact `gprs`, `xmms`, `flags`, `mem`, `rcMap`, `rcEvents`, `trace`
      - `stepInst`, `execSeq`, `evalCond`, `stepCfg` (CFG terminator semantics)
      - Architectural RFLAGS preservation lemmas & Perceus RC-balance definitions (`netRcDelta`)

    Part 3 — Post-Schedule Machine EBB Cache, STLF & `[rbp - off]` Spill-Reload Pass
      - `EbbCache` tracking `[rbp - off]` GPR/XMM slot caches and exact-width STLF window
      - `CacheConsistent` state invariant linking cache entries to live byte-granular memory
      - Executable pass `optInst`, `optBlockCore`, `optBlock`, and `runMachStlfPass`
      - Relocation pinning (`pinned : Bool`), frame-escape invalidation (`leaFrame`),
        caller-saved/memory barrier invalidation (`callRel`, `cryptoBarrier`), and
        `@cryptosafe` verbatim bypass

    Part 4 — Inductive Operational Simulation, RFLAGS Preservation & RC-Balance Conservation
      - Cache-step preservation lemmas across every instruction class
      - `optInst_sound`: single-instruction exact state simulation & invariant preservation
      - `optBlockCore_sound` & `optBlock_sound`: inductive multi-instruction exact equivalence
      - `optBlock_preserves_flags` & `optBlock_preserves_jcc`: exact RFLAGS and CFG branch invariance
      - `optBlock_preserves_rc_balance`: exact Perceus `rcMap`, `rcEvents`, and `netRcDelta` conservation

    Part 5 — Encoding Lengths, Relocation Offset Invariance & Branch Displacement Remapping
      - `instByteLen`, `optInstByteLen`, `oldPc`, `newPc`, `totalByteLen`
      - `Reloc` specification (`instIdx`, `inInstDelta`, `symId`), `ValidReloc`, `PinsCoverRelocs`
      - `optInst_non_expanding`: every rewrite/elimination is size-monotone (`≤`)
      - `pinned_reloc_preserved_verbatim`, `reloc_in_inst_offset_invariant`,
        `reloc_strictly_monotonic`, `reloc_code_size_monotone`, `inline_branch_disp_repatch_exact`

    Part 6 — `@cryptosafe` Constant-Time Bypass & Microarchitectural Timing Trace Invariance
      - `FuncMeta` (`cryptosafe`, `nonEscapingFrame`) and `execTimingTrace` / `memAccessCount`
      - `cryptosafe_bypass_exact_identity`, `cryptosafe_preserves_timing_trace`,
        `cryptosafe_preserves_mem_access_count`, `cryptosafe_preserves_reloc_offsets_exactly`

    Part 7 — End-to-End Master Soundness Theorem
      - `stlf_mach_reload_forward_master_sound`: unified theorem combining architectural state
        equivalence, RFLAGS/branch invariance, Perceus RC-balance conservation, relocation offset
        invariance, and `@cryptosafe` verbatim bypass

    Part 8 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 concrete kernel-checked counterexamples proving that dropping ANY single safety
        condition (non-escaping frame alias safety, RFLAGS liveness before `xor32`, partial-width
        overlap invalidation, relocation pinning/remapping, `@cryptosafe` bypass, `callRel`
        barrier, `rbp` redefinition invalidation, or Perceus RC non-elision) is unsound

    Part 9 — Executable Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StlfMachReloadForwardSound.lean
-/

namespace ZedVerify.StlfMachReloadForwardSound

/-! ============================================================================
    Part 1: x86-64 Machine Architecture, Byte-Granular Memory & Frame Alias Safety
    ============================================================================ -/

/-- The 16 architectural x86-64 64-bit general-purpose registers (System V / Win64 encoding). -/
inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Enumerated list of all 16 GPRs for finite search and decidable cache lookup. -/
def allGprs : List Gpr :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The 16 architectural x86-64 XMM vector/scalar floating-point registers. -/
inductive Xmm where
  | xmm0  | xmm1  | xmm2  | xmm3  | xmm4  | xmm5  | xmm6  | xmm7
  | xmm8  | xmm9  | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq, Repr

/-- Enumerated list of all 16 XMM registers for finite cache lookup. -/
def allXmms : List Xmm :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- Frame/stack pointer predicate matching `is_fp` in `x64_peephole.zed`. -/
def isFrameReg : Gpr → Bool
  | .rbp => true
  | .rsp => true
  | _    => false

/-- System V AMD64 caller-saved GPRs matching `is_caller_saved_gpr_loc` in `stlf.zed`. -/
def isCallerSaved : Gpr → Bool
  | .rbx | .rsp | .rbp | .r12 | .r13 | .r14 | .r15 => false
  | _ => true

theorem isFrameReg_rbp : isFrameReg .rbp = true := rfl
theorem isFrameReg_rsp : isFrameReg .rsp = true := rfl
theorem isFrameReg_false_ne_rbp {r : Gpr} (h : isFrameReg r = false) : r ≠ .rbp := by
  intro heq; subst heq; cases h
theorem isFrameReg_false_ne_rsp {r : Gpr} (h : isFrameReg r = false) : r ≠ .rsp := by
  intro heq; subst heq; cases h

/-- Architectural x86-64 `RFLAGS` condition flags relevant to integer ALU and `jcc`. -/
structure RFlags where
  zf : Bool
  sf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Branch condition codes tested by `jccRel`. -/
inductive CondCode where
  | je  -- ZF = 1
  | jne -- ZF = 0
  | jl  -- SF ≠ OF
  | jge -- SF = OF
  | jb  -- CF = 1
  | jae -- CF = 0
  deriving DecidableEq, Repr

/-- Evaluates a branch condition code against architectural `RFlags`. -/
def evalCond (cc : CondCode) (f : RFlags) : Bool :=
  match cc with
  | .je  => f.zf
  | .jne => !f.zf
  | .jl  => f.sf != f.of
  | .jge => f.sf == f.of
  | .jb  => f.cf
  | .jae => !f.cf

/-- Supported exact scalar load/store byte widths matching `is_valid_stlf_width` in `stlf.zed`. -/
def isValidStlfWidth (w : Nat) : Bool :=
  w == 1 || w == 2 || w == 4 || w == 8

theorem isValidStlfWidth_pos {w : Nat} (h : isValidStlfWidth w = true) : w > 0 := by
  unfold isValidStlfWidth at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> omega

/-- 64-bit word modulus (`2^64`). -/
def WORD64_MOD : Nat := 256 ^ 8

theorem word64_mod_pos : WORD64_MOD > 0 := by decide

/-- Width-specific modulus `256^w`. -/
def widthMod (w : Nat) : Nat := 256 ^ w

theorem widthMod_pos (w : Nat) : widthMod w > 0 := by
  unfold widthMod
  induction w with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Little-endian encoding of a natural number `v` into `w` bytes. -/
def encodeLE : Nat → Nat → List Nat
  | 0, _     => []
  | w + 1, v => (v % 256) :: encodeLE w (v / 256)

/-- Little-endian decoding of a byte list into a natural number. -/
def decodeLE : List Nat → Nat
  | []      => 0
  | b :: bs => b + 256 * decodeLE bs

theorem encodeLE_length (w v : Nat) : (encodeLE w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih => simp [encodeLE, ih]

theorem decodeLE_encodeLE (w v : Nat) : decodeLE (encodeLE w v) = v % (256 ^ w) := by
  induction w generalizing v with
  | zero => simp [encodeLE, decodeLE, Nat.mod_one]
  | succ k ih =>
    simp only [encodeLE, decodeLE, ih]
    have hm : 256 ^ k > 0 := widthMod_pos k
    have hpow : 256 ^ (k + 1) = 256 * (256 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hdiv : v = 256 * (v / 256) + v % 256 := (Nat.div_add_mod v 256).symm
    have hdiv2 : v / 256 = (256 ^ k) * ((v / 256) / (256 ^ k)) + (v / 256) % (256 ^ k) :=
      (Nat.div_add_mod (v / 256) (256 ^ k)).symm
    have hlt1 : v % 256 < 256 := Nat.mod_lt v (by omega)
    have hlt2 : (v / 256) % (256 ^ k) < 256 ^ k := Nat.mod_lt (v / 256) hm
    have hsum_lt : v % 256 + 256 * ((v / 256) % (256 ^ k)) < 256 * (256 ^ k) := by
      have h1 : 256 * ((v / 256) % (256 ^ k)) + 256 ≤ 256 * (256 ^ k) := by
        have hle : (v / 256) % (256 ^ k) + 1 ≤ 256 ^ k := hlt2
        calc 256 * ((v / 256) % (256 ^ k)) + 256
            = 256 * ((v / 256) % (256 ^ k) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 256 * (256 ^ k) := Nat.mul_le_mul_left 256 hle
      omega
    have hdecomp : v = (256 * (256 ^ k)) * ((v / 256) / (256 ^ k)) +
        (v % 256 + 256 * ((v / 256) % (256 ^ k))) := by
      calc v = 256 * (v / 256) + v % 256 := hdiv
        _ = 256 * ((256 ^ k) * ((v / 256) / (256 ^ k)) + (v / 256) % (256 ^ k)) + v % 256 := by
              rw [← hdiv2]
        _ = 256 * ((256 ^ k) * ((v / 256) / (256 ^ k))) +
            256 * ((v / 256) % (256 ^ k)) + v % 256 := by
              rw [Nat.mul_add]
        _ = (256 * (256 ^ k)) * ((v / 256) / (256 ^ k)) +
            (v % 256 + 256 * ((v / 256) % (256 ^ k))) := by
              rw [Nat.mul_assoc]; omega
    have hmod : v % (256 * 256 ^ k) = (v % 256 + 256 * (v / 256 % 256 ^ k)) % (256 * 256 ^ k) := by
      calc v % (256 * 256 ^ k)
          = (256 * 256 ^ k * (v / 256 / 256 ^ k) + (v % 256 + 256 * (v / 256 % 256 ^ k))) % (256 * 256 ^ k) :=
            congrArg (· % (256 * 256 ^ k)) hdecomp
        _ = (v % 256 + 256 * (v / 256 % 256 ^ k)) % (256 * 256 ^ k) := Nat.mul_add_mod _ _ _
    rw [hmod, Nat.mod_eq_of_lt hsum_lt]

theorem decodeLE_encodeLE_exact {w v : Nat} (hv : v < 256 ^ w) :
    decodeLE (encodeLE w v) = v := by
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

/-- Byte-addressed flat linear memory (`Int → Nat`, modeling bytes at arbitrary 64-bit addresses). -/
abbrev Mem := Int → Nat

/-- Writes a list of bytes sequentially starting at `addr`. -/
def writeBytes (m : Mem) (addr : Int) : List Nat → Mem
  | []      => m
  | b :: bs => writeBytes (fun a => if a = addr then b else m a) (addr + 1) bs

/-- Reads `w` consecutive bytes starting at `addr`. -/
def readBytes (m : Mem) (addr : Int) : Nat → List Nat
  | 0     => []
  | w + 1 => m addr :: readBytes m (addr + 1) w

/-- Writing a scalar value `v` of width `w` bytes at `addr`. -/
def storeMemBytes (m : Mem) (addr : Int) (w v : Nat) : Mem :=
  writeBytes m addr (encodeLE w v)

/-- Reading a scalar value of width `w` bytes from `addr`. -/
def loadMemBytes (m : Mem) (addr : Int) (w : Nat) : Nat :=
  decodeLE (readBytes m addr w)

theorem writeBytes_other (m : Mem) (addr : Int) (bs : List Nat) (a : Int)
    (hdisj : ∀ k : Nat, k < bs.length → a ≠ addr + (k : Int)) :
    writeBytes m addr bs a = m a := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBytes]
    have h0 : a ≠ addr := by
      have h := hdisj 0 (by simp)
      simpa using h
    have htail : ∀ k : Nat, k < bs.length → a ≠ (addr + 1) + (k : Int) := by
      intro k hk
      have h := hdisj (k + 1) (by simp; omega)
      intro heq
      apply h
      omega
    rw [ih _ (addr + 1) htail]
    simp [h0]

theorem readBytes_writeBytes_same (m : Mem) (addr : Int) (bs : List Nat) :
    readBytes (writeBytes m addr bs) addr bs.length = bs := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, writeBytes, readBytes]
    have hhead : writeBytes (fun a => if a = addr then b else m a) (addr + 1) bs addr = b := by
      rw [writeBytes_other]
      · simp
      · intro k _; omega
    rw [hhead, ih]

theorem readBytes_writeBytes_disjoint (m : Mem) (a1 a2 : Int) (bs : List Nat) (w : Nat)
    (hdisj : ∀ j : Nat, j < w → ∀ k : Nat, k < bs.length → a2 + (j : Int) ≠ a1 + (k : Int)) :
    readBytes (writeBytes m a1 bs) a2 w = readBytes m a2 w := by
  induction w generalizing a2 with
  | zero => rfl
  | succ w' ih =>
    simp only [readBytes]
    have hhead : writeBytes m a1 bs a2 = m a2 := by
      apply writeBytes_other
      intro k hk
      have h := hdisj 0 (by omega) k hk
      simpa using h
    have htail : ∀ j : Nat, j < w' → ∀ k : Nat, k < bs.length →
        (a2 + 1) + (j : Int) ≠ a1 + (k : Int) := by
      intro j hj k hk
      have h := hdisj (j + 1) (by omega) k hk
      intro heq
      apply h
      omega
    rw [hhead, ih (a2 + 1) htail]

theorem loadMemBytes_storeMemBytes_same (m : Mem) (addr : Int) (w v : Nat) :
    loadMemBytes (storeMemBytes m addr w v) addr w = v % (256 ^ w) := by
  unfold loadMemBytes storeMemBytes
  have hlen : (encodeLE w v).length = w := encodeLE_length w v
  have hread0 := readBytes_writeBytes_same m addr (encodeLE w v)
  rw [hlen] at hread0
  have hread : readBytes (writeBytes m addr (encodeLE w v)) addr w = encodeLE w v := hread0
  rw [hread, decodeLE_encodeLE]

theorem loadMemBytes_storeMemBytes_disjoint (m : Mem) (a1 a2 : Int) (w1 w2 v : Nat)
    (hdisj : ∀ j : Nat, j < w2 → ∀ k : Nat, k < w1 → a2 + (j : Int) ≠ a1 + (k : Int)) :
    loadMemBytes (storeMemBytes m a1 w1 v) a2 w2 = loadMemBytes m a2 w2 := by
  unfold loadMemBytes storeMemBytes
  rw [readBytes_writeBytes_disjoint]
  intro j hj k hk
  rw [encodeLE_length] at hk
  exact hdisj j hj k hk

/-- Conservative byte-range overlap check matching `byte_ranges_overlap` in `stlf.zed`. -/
def byteRangesOverlap (offA : Int) (wA : Nat) (offB : Int) (wB : Nat) : Bool :=
  if wA == 0 || wB == 0 then true
  else decide (offA < offB + (wB : Int) ∧ offB < offA + (wA : Int))

theorem byteRangesOverlap_false_implies_disjoint {base offA offB : Int} {wA wB : Nat}
    (hno : byteRangesOverlap offA wA offB wB = false) :
    ∀ j : Nat, j < wB → ∀ k : Nat, k < wA →
      (base + offB) + (j : Int) ≠ (base + offA) + (k : Int) := by
  unfold byteRangesOverlap at hno
  split at hno
  · contradiction
  · rename_i hne
    have hnot : ¬ (offA < offB + (wB : Int) ∧ offB < offA + (wA : Int)) := by
      simpa [decide_eq_false_iff_not] using hno
    intro j hj k hk heq
    omega

/-- Aligned `[rbp - off]` frame-slot check matching `is_rbp_slot` in `x64_peephole.zed`:
    negative 8-byte-aligned displacement strictly below `rbp` (`disp < 0 ∧ disp % 8 = 0`). -/
def isRbpSlot (disp : Int) : Bool :=
  decide (disp < 0 ∧ disp % 8 = 0)

theorem isRbpSlot_iff (disp : Int) : isRbpSlot disp = true ↔ disp < 0 ∧ disp % 8 = 0 := by
  unfold isRbpSlot
  simp

theorem distinct_rbp_slots_no_overlap {d1 d2 : Int}
    (h1 : isRbpSlot d1 = true) (h2 : isRbpSlot d2 = true) (hne : d1 ≠ d2) :
    byteRangesOverlap d1 8 d2 8 = false := by
  rw [isRbpSlot_iff] at h1 h2
  unfold byteRangesOverlap
  have hnot : ¬ (d1 < d2 + (8 : Int) ∧ d2 < d1 + (8 : Int)) := by omega
  simp [hnot]

/-- Stack-frame layout anchoring `[rbp - frameSize, rbp)`. -/
structure FrameLayout where
  rbpVal      : Nat
  frameSize   : Nat
  nonEscaping : Bool
  rbpGeFrame  : rbpVal ≥ frameSize

/-- Predicate: `[rbp + disp, rbp + disp + w)` lies inside the stack frame `[rbpVal - frameSize, rbpVal)`. -/
def InFrame (fl : FrameLayout) (disp : Int) (w : Nat) : Prop :=
  -(fl.frameSize : Int) ≤ disp ∧ disp + (w : Int) ≤ 0

/-- Predicate: address range `[addr, addr + w)` is strictly disjoint from the stack frame. -/
def DisjointFromFrame (fl : FrameLayout) (addr : Int) (w : Nat) : Prop :=
  addr + (w : Int) ≤ (fl.rbpVal : Int) - (fl.frameSize : Int) ∨ (fl.rbpVal : Int) ≤ addr

theorem disjointFromFrame_implies_byte_disjoint {fl : FrameLayout} {addr disp : Int} {w1 w2 : Nat}
    (hdisj : DisjointFromFrame fl addr w1) (hframe : InFrame fl disp w2) :
    ∀ j : Nat, j < w2 → ∀ k : Nat, k < w1 →
      ((fl.rbpVal : Int) + disp) + (j : Int) ≠ addr + (k : Int) := by
  rcases hframe with ⟨hlo, hhi⟩
  intro j hj k hk heq
  rcases hdisj with hbelow | habove <;> omega

/-! ============================================================================
    Part 2: Post-Schedule x86-64 Machine Instructions, Operational Semantics & Perceus RC
    ============================================================================ -/

/-- Post-schedule x86-64 machine instructions modeled for STLF, `[rbp - off]` reload
    forwarding, RFLAGS preservation, relocation invariance, and Perceus RC conservation. -/
inductive X64Inst where
  | nop          : X64Inst
  | movRR        : (dst src : Gpr) → X64Inst
  | movImm       : (dst : Gpr) → (imm : Nat) → X64Inst
  | movsdRR      : (dst src : Xmm) → X64Inst
  | xor32RR      : (dst src : Gpr) → X64Inst
  | addRR        : (dst src : Gpr) → X64Inst
  | cmpRR        : (lhs rhs : Gpr) → X64Inst
  | testRR       : (lhs rhs : Gpr) → X64Inst
  | loadMem      : (dst base : Gpr) → (disp : Int) → (width : Nat) → X64Inst
  | storeMem     : (base src : Gpr) → (disp : Int) → (width : Nat) → X64Inst
  | storeZeroMem : (base : Gpr) → (disp : Int) → X64Inst
  | movsdLoad    : (dst : Xmm) → (base : Gpr) → (disp : Int) → X64Inst
  | movsdStore   : (base : Gpr) → (src : Xmm) → (disp : Int) → X64Inst
  | leaFrame     : (dst : Gpr) → (disp : Int) → X64Inst
  | rcInc        : (reg : Gpr) → X64Inst
  | rcDec        : (reg : Gpr) → X64Inst
  | callRel      : (symId : Nat) → X64Inst
  | jccRel       : (cond : CondCode) → (targetIdx : Nat) → X64Inst
  | jmpRel       : (targetIdx : Nat) → X64Inst
  | cryptoBarrier : X64Inst
  | ret          : X64Inst
  deriving DecidableEq, Repr

/-- Architectural x86-64 machine state extended with Perceus RC heap counters and trace. -/
structure MachState where
  gprs     : Gpr → Nat
  xmms     : Xmm → Nat
  flags    : RFlags
  mem      : Mem
  rcMap    : Nat → Nat
  rcEvents : List (Nat × Int)
  trace    : List Nat

/-- State normalization: all 64-bit GPR and XMM values are in `[0, 2^64)`. -/
def StateNormalized (st : MachState) : Prop :=
  (∀ r : Gpr, st.gprs r < WORD64_MOD) ∧ (∀ x : Xmm, st.xmms x < WORD64_MOD)

/-- Functional register update for GPRs. -/
def setGpr (st : MachState) (r : Gpr) (v : Nat) : MachState :=
  { st with gprs := fun r' => if r' = r then v % WORD64_MOD else st.gprs r' }

/-- Functional register update for XMMs. -/
def setXmm (st : MachState) (x : Xmm) (v : Nat) : MachState :=
  { st with xmms := fun x' => if x' = x then v % WORD64_MOD else st.xmms x' }

/-- Computes RFLAGS for `cmp lhs, rhs` (unsigned subtraction flags). -/
def cmpFlags (a b : Nat) : RFlags :=
  let diff := (a + WORD64_MOD - (b % WORD64_MOD)) % WORD64_MOD
  { zf := a % WORD64_MOD == b % WORD64_MOD
    sf := decide (diff ≥ 256 ^ 7 * 128)
    cf := decide (a % WORD64_MOD < b % WORD64_MOD)
    of := false }

/-- Computes RFLAGS for `test lhs, rhs` (bitwise AND flags). -/
def testFlags (a b : Nat) : RFlags :=
  let res := Nat.land (a % WORD64_MOD) (b % WORD64_MOD)
  { zf := res == 0
    sf := decide (res ≥ 256 ^ 7 * 128)
    cf := false
    of := false }

/-- Computes RFLAGS for `add dst, src`. -/
def addFlags (a b : Nat) : RFlags :=
  let s := a % WORD64_MOD + b % WORD64_MOD
  let res := s % WORD64_MOD
  { zf := res == 0
    sf := decide (res ≥ 256 ^ 7 * 128)
    cf := decide (s ≥ WORD64_MOD)
    of := false }

/-- Computes RFLAGS for `xor32 dst, src` (`CF = 0`, `OF = 0`, `ZF = (res == 0)`). -/
def xor32Flags (a b : Nat) : RFlags :=
  let res := Nat.xor (a % (256 ^ 4)) (b % (256 ^ 4))
  { zf := res == 0
    sf := decide (res ≥ 256 ^ 3 * 128)
    cf := false
    of := false }

/-- Deterministic external call effect on caller-saved GPRs and trace (callee-saved regs
    including `rbp`/`rsp` are preserved per System V ABI). -/
def callClobberGpr (symId : Nat) (st : MachState) (r : Gpr) : Nat :=
  if isCallerSaved r then (symId * 131 + 17) % WORD64_MOD else st.gprs r

/-- Small-step operational semantics of a single x86-64 machine instruction. -/
def stepInst (st : MachState) : X64Inst → MachState
  | .nop => st
  | .movRR dst src => setGpr st dst (st.gprs src)
  | .movImm dst imm => setGpr st dst imm
  | .movsdRR dst src => setXmm st dst (st.xmms src)
  | .xor32RR dst src =>
    let a := st.gprs dst
    let b := st.gprs src
    let res := Nat.xor (a % (256 ^ 4)) (b % (256 ^ 4))
    { setGpr st dst res with flags := xor32Flags a b }
  | .addRR dst src =>
    let a := st.gprs dst
    let b := st.gprs src
    { setGpr st dst (a + b) with flags := addFlags a b }
  | .cmpRR lhs rhs =>
    { st with flags := cmpFlags (st.gprs lhs) (st.gprs rhs) }
  | .testRR lhs rhs =>
    { st with flags := testFlags (st.gprs lhs) (st.gprs rhs) }
  | .loadMem dst base disp w =>
    let addr : Int := (st.gprs base : Int) + disp
    let v := loadMemBytes st.mem addr w
    setGpr st dst v
  | .storeMem base src disp w =>
    let addr : Int := (st.gprs base : Int) + disp
    { st with mem := storeMemBytes st.mem addr w (st.gprs src) }
  | .storeZeroMem base disp =>
    let addr : Int := (st.gprs base : Int) + disp
    { st with mem := storeMemBytes st.mem addr 8 0 }
  | .movsdLoad dst base disp =>
    let addr : Int := (st.gprs base : Int) + disp
    let v := loadMemBytes st.mem addr 8
    setXmm st dst v
  | .movsdStore base src disp =>
    let addr : Int := (st.gprs base : Int) + disp
    { st with mem := storeMemBytes st.mem addr 8 (st.xmms src) }
  | .leaFrame dst disp =>
    let addr := ((st.gprs .rbp : Int) + disp).toNat
    setGpr st dst addr
  | .rcInc reg =>
    let ptr := st.gprs reg
    { st with
      rcMap := fun p => if p = ptr then st.rcMap p + 1 else st.rcMap p
      rcEvents := st.rcEvents ++ [(ptr, 1)] }
  | .rcDec reg =>
    let ptr := st.gprs reg
    { st with
      rcMap := fun p => if p = ptr then st.rcMap p - 1 else st.rcMap p
      rcEvents := st.rcEvents ++ [(ptr, -1)] }
  | .callRel symId =>
    { st with
      gprs := callClobberGpr symId st
      flags := { zf := false, sf := false, cf := false, of := false }
      trace := st.trace ++ [symId] }
  | .jccRel _ _ => st
  | .jmpRel _ => st
  | .cryptoBarrier => st
  | .ret => st

/-- Straight-line / EBB execution of a sequence of machine instructions. -/
def execSeq (st : MachState) : List X64Inst → MachState
  | []           => st
  | ins :: insts => execSeq (stepInst st ins) insts

theorem execSeq_nil (st : MachState) : execSeq st [] = st := rfl

theorem execSeq_cons (st : MachState) (ins : X64Inst) (rest : List X64Inst) :
    execSeq st (ins :: rest) = execSeq (stepInst st ins) rest := rfl

theorem execSeq_append (st : MachState) (xs ys : List X64Inst) :
    execSeq st (xs ++ ys) = execSeq (execSeq st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [execSeq, ih]

/-- CFG branch target resolution for a conditional jump `jccRel cc target` vs fallthrough `fall`. -/
def cfgNextPc (st : MachState) (cc : CondCode) (target fall : Nat) : Nat :=
  if evalCond cc st.flags then target else fall

/-- Net Perceus reference-count delta accumulated across an event log. -/
def netRcDelta : List (Nat × Int) → Int
  | []           => 0
  | (_, d) :: es => d + netRcDelta es

/-- Normalization preservation for `setGpr`, `setXmm`, and `stepInst`. -/
theorem setGpr_normalized {st : MachState} (hn : StateNormalized st) (r : Gpr) (v : Nat) :
    StateNormalized (setGpr st r v) := by
  constructor
  · intro r'
    unfold setGpr
    dsimp only
    split
    · exact Nat.mod_lt v word64_mod_pos
    · exact hn.1 r'
  · exact hn.2

theorem setXmm_normalized {st : MachState} (hn : StateNormalized st) (x : Xmm) (v : Nat) :
    StateNormalized (setXmm st x v) := by
  constructor
  · exact hn.1
  · intro x'
    unfold setXmm
    dsimp only
    split
    · exact Nat.mod_lt v word64_mod_pos
    · exact hn.2 x'

theorem stepInst_normalized {st : MachState} (hn : StateNormalized st) (ins : X64Inst) :
    StateNormalized (stepInst st ins) := by
  cases ins with
  | nop => exact hn
  | movRR d s => exact setGpr_normalized hn d _
  | movImm d i => exact setGpr_normalized hn d i
  | movsdRR d s => exact setXmm_normalized hn d _
  | xor32RR d s =>
    have h := setGpr_normalized hn d (Nat.xor (st.gprs d % 256 ^ 4) (st.gprs s % 256 ^ 4))
    exact ⟨h.1, h.2⟩
  | addRR d s =>
    have h := setGpr_normalized hn d (st.gprs d + st.gprs s)
    exact ⟨h.1, h.2⟩
  | cmpRR l r => exact hn
  | testRR l r => exact hn
  | loadMem d b disp w => exact setGpr_normalized hn d _
  | storeMem b s disp w => exact hn
  | storeZeroMem b disp => exact hn
  | movsdLoad d b disp => exact setXmm_normalized hn d _
  | movsdStore b s disp => exact hn
  | leaFrame d disp => exact setGpr_normalized hn d _
  | rcInc r => exact hn
  | rcDec r => exact hn
  | callRel symId =>
    constructor
    · intro r
      unfold stepInst callClobberGpr
      dsimp only
      split
      · exact Nat.mod_lt _ word64_mod_pos
      · exact hn.1 r
    · exact hn.2
  | jccRel cc t => exact hn
  | jmpRel t => exact hn
  | cryptoBarrier => exact hn
  | ret => exact hn

/-- Key architectural RFLAGS preservation lemmas for all non-flag-modifying instructions. -/
theorem stepInst_movRR_preserves_flags (st : MachState) (d s : Gpr) :
    (stepInst st (.movRR d s)).flags = st.flags := rfl

theorem stepInst_movsdRR_preserves_flags (st : MachState) (d s : Xmm) :
    (stepInst st (.movsdRR d s)).flags = st.flags := rfl

theorem stepInst_loadMem_preserves_flags (st : MachState) (d b : Gpr) (disp : Int) (w : Nat) :
    (stepInst st (.loadMem d b disp w)).flags = st.flags := rfl

theorem stepInst_storeMem_preserves_flags (st : MachState) (b s : Gpr) (disp : Int) (w : Nat) :
    (stepInst st (.storeMem b s disp w)).flags = st.flags := rfl

theorem stepInst_movsdLoad_preserves_flags (st : MachState) (d : Xmm) (b : Gpr) (disp : Int) :
    (stepInst st (.movsdLoad d b disp)).flags = st.flags := rfl

theorem stepInst_movsdStore_preserves_flags (st : MachState) (b : Gpr) (s : Xmm) (disp : Int) :
    (stepInst st (.movsdStore b s disp)).flags = st.flags := rfl

theorem stepInst_nop_preserves_flags (st : MachState) :
    (stepInst st .nop).flags = st.flags := rfl

theorem stepInst_xor32RR_sets_zf (st : MachState) (r : Gpr) :
    (stepInst st (.xor32RR r r)).flags.zf = true := by
  unfold stepInst xor32Flags
  simp [Nat.xor_self]

/-- Helper: updating a GPR to its existing value is an exact state identity on normalized states. -/
theorem setGpr_self_eq {st : MachState} (hn : StateNormalized st) (r : Gpr) :
    setGpr st r (st.gprs r) = st := by
  cases st with
  | mk g x f m rc ev tr =>
    unfold setGpr
    congr 1
    funext r'
    split
    · rename_i heq
      subst heq
      exact Nat.mod_eq_of_lt (hn.1 r')
    · rfl

/-- Helper: updating an XMM to its existing value is an exact state identity on normalized states. -/
theorem setXmm_self_eq {st : MachState} (hn : StateNormalized st) (x : Xmm) :
    setXmm st x (st.xmms x) = st := by
  cases st with
  | mk g xm f m rc ev tr =>
    unfold setXmm
    congr 1
    funext x'
    split
    · rename_i heq
      subst heq
      exact Nat.mod_eq_of_lt (hn.2 x')
    · rfl

/-- Helper: storing bytes equal to what memory already holds at `[addr, addr + w)` is a no-op. -/
theorem writeBytes_eq_of_readBytes_eq (m : Mem) (addr : Int) (bs : List Nat)
    (h : readBytes m addr bs.length = bs) :
    writeBytes m addr bs = m := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, readBytes, List.cons.injEq] at h
    rcases h with ⟨hhead, htail⟩
    simp only [writeBytes]
    have hfun : (fun a => if a = addr then b else m a) = m := by
      funext a
      split
      · rename_i heq; subst heq; exact hhead.symm
      · rfl
    rw [hfun]
    exact ih m (addr + 1) htail

theorem encodeLE_decodeLE_8 (bs : List Nat) (hlen : bs.length = 8)
    (hbytes : ∀ b ∈ bs, b < 256) :
    encodeLE 8 (decodeLE bs) = bs := by
  suffices ∀ (w : Nat) (l : List Nat), l.length = w → (∀ b ∈ l, b < 256) →
      encodeLE w (decodeLE l) = l from this 8 bs hlen hbytes
  intro w
  induction w with
  | zero =>
    intro l hl _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ k ih =>
    intro l hl hb
    cases l with
    | nil => simp at hl
    | cons b bs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have hb0 : b < 256 := hb b (by simp)
      have hbs : ∀ x ∈ bs', x < 256 := fun x hx => hb x (by simp [hx])
      simp only [decodeLE, encodeLE]
      have hmod : (b + 256 * decodeLE bs') % 256 = b := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]
      have hdiv : (b + 256 * decodeLE bs') / 256 = decodeLE bs' := by
        have h1 : (b + 256 * decodeLE bs') / 256 = b / 256 + decodeLE bs' := by
          rw [Nat.add_mul_div_left _ _ (by omega)]
        rw [h1, Nat.div_eq_of_lt hb0, Nat.zero_add]
      rw [hmod, hdiv, ih bs' hl hbs]

/-- Memory byte-range invariant: every byte in memory is in `[0, 256)`. -/
def MemByteValid (m : Mem) : Prop := ∀ a : Int, m a < 256

theorem writeBytes_memByteValid {m : Mem} (hm : MemByteValid m) (addr : Int) (bs : List Nat)
    (hbs : ∀ b ∈ bs, b < 256) : MemByteValid (writeBytes m addr bs) := by
  induction bs generalizing m addr with
  | nil => exact hm
  | cons b bs ih =>
    simp only [writeBytes]
    apply ih
    · intro a
      dsimp only
      split
      · exact hbs b (by simp)
      · exact hm a
    · intro x hx; exact hbs x (by simp [hx])

theorem encodeLE_bytes_lt_256 (w v : Nat) : ∀ b ∈ encodeLE w v, b < 256 := by
  induction w generalizing v with
  | zero => intro b hb; simp [encodeLE] at hb
  | succ k ih =>
    intro b hb
    simp only [encodeLE, List.mem_cons] at hb
    rcases hb with rfl | htail
    · exact Nat.mod_lt v (by omega)
    · exact ih (v / 256) b htail

theorem storeMemBytes_memByteValid {m : Mem} (hm : MemByteValid m) (addr : Int) (w v : Nat) :
    MemByteValid (storeMemBytes m addr w v) :=
  writeBytes_memByteValid hm addr (encodeLE w v) (encodeLE_bytes_lt_256 w v)

theorem readBytes_bytes_lt_256 {m : Mem} (hm : MemByteValid m) (addr : Int) (w : Nat) :
    ∀ b ∈ readBytes m addr w, b < 256 := by
  induction w generalizing addr with
  | zero => intro b hb; simp [readBytes] at hb
  | succ k ih =>
    intro b hb
    simp only [readBytes, List.mem_cons] at hb
    rcases hb with rfl | htail
    · exact hm addr
    · exact ih (addr + 1) b htail

theorem readBytes_length (m : Mem) (addr : Int) (w : Nat) :
    (readBytes m addr w).length = w := by
  induction w generalizing addr with
  | zero => rfl
  | succ k ih => simp [readBytes, ih]

theorem stepInst_memByteValid {st : MachState} (hm : MemByteValid st.mem) (ins : X64Inst) :
    MemByteValid (stepInst st ins).mem := by
  cases ins with
  | storeMem b s disp w => exact storeMemBytes_memByteValid hm _ w _
  | storeZeroMem b disp => exact storeMemBytes_memByteValid hm _ 8 0
  | movsdStore b s disp => exact storeMemBytes_memByteValid hm _ 8 _
  | _ => exact hm

theorem storeMemBytes_same_val_noop {m : Mem} (hm : MemByteValid m) (addr : Int) (v : Nat)
    (heq : loadMemBytes m addr 8 = v % WORD64_MOD) :
    storeMemBytes m addr 8 v = m := by
  unfold storeMemBytes
  apply writeBytes_eq_of_readBytes_eq
  rw [encodeLE_length]
  have h1 : encodeLE 8 (loadMemBytes m addr 8) = readBytes m addr 8 :=
    encodeLE_decodeLE_8 (readBytes m addr 8) (readBytes_length m addr 8)
      (readBytes_bytes_lt_256 hm addr 8)
  have h2 : encodeLE 8 (v % WORD64_MOD) = encodeLE 8 v := by
    have hdec : decodeLE (encodeLE 8 (v % WORD64_MOD)) = decodeLE (encodeLE 8 v) := by
      rw [decodeLE_encodeLE, decodeLE_encodeLE, WORD64_MOD, Nat.mod_mod]
    have hlt1 : ∀ b ∈ encodeLE 8 (v % WORD64_MOD), b < 256 := encodeLE_bytes_lt_256 8 _
    have hlt2 : ∀ b ∈ encodeLE 8 v, b < 256 := encodeLE_bytes_lt_256 8 _
    rw [← encodeLE_decodeLE_8 (encodeLE 8 (v % WORD64_MOD)) (encodeLE_length 8 _) hlt1,
        hdec,
        encodeLE_decodeLE_8 (encodeLE 8 v) (encodeLE_length 8 _) hlt2]
  rw [← h1, heq, h2]

/-! ============================================================================
    Part 3: Post-Schedule Machine EBB Cache, STLF & `[rbp - off]` Spill-Reload Pass
    ============================================================================ -/

/-- An active exact-width general store-to-load forwarding entry `(base, disp, width, src)`. -/
structure StlfEntry where
  base  : Gpr
  disp  : Int
  width : Nat
  src   : Gpr
  deriving DecidableEq, Repr

/-- Post-schedule EBB machine cache mirroring `EbbCache` (`x64_peephole.zed`) and
    `StlfTable` (`stlf.zed`).
    - `gprSlot r = some d`: GPR `r` (non-frame) currently holds the exact 8-byte value at `[rbp + d]`
    - `xmmSlot x = some d`: XMM `x` currently holds the exact 8-byte value at `[rbp + d]`
    - `stlf`: bounded list of active general exact-width store entries `(base, disp, w, src)`
    - `frameEscaped`: `true` once a `leaFrame` has exposed a frame address in this EBB. -/
structure EbbCache where
  gprSlot      : Gpr → Option Int
  xmmSlot      : Xmm → Option Int
  stlf         : List StlfEntry
  frameEscaped : Bool

/-- Empty EBB cache (initial state and post-barrier reset). -/
def emptyCache (escaped : Bool := false) : EbbCache :=
  { gprSlot := fun _ => none
    xmmSlot := fun _ => none
    stlf := []
    frameEscaped := escaped }

/-- Invalidates all GPR and XMM entries cached for `[rbp + d]`. -/
def invRbpSlot (c : EbbCache) (d : Int) : EbbCache :=
  { c with
    gprSlot := fun r => if c.gprSlot r == some d then none else c.gprSlot r
    xmmSlot := fun x => if c.xmmSlot x == some d then none else c.xmmSlot x }

/-- Invalidates any general STLF entry that uses `r` as base or value register. -/
def invStlfReg (entries : List StlfEntry) (r : Gpr) : List StlfEntry :=
  entries.filter (fun e => e.base != r && e.src != r)

/-- Invalidates any general STLF entry that may conflict with a store at `(base, disp, w)`. -/
def invStlfStore (entries : List StlfEntry) (base : Gpr) (disp : Int) (w : Nat) : List StlfEntry :=
  entries.filter (fun e =>
    if e.base == base then !byteRangesOverlap disp w e.disp e.width
    else false)

/-- Finds a GPR currently holding `[rbp + d]`, mirroring `find_slot_reg` in `x64_peephole.zed`. -/
def findGprSlot (c : EbbCache) (d : Int) : Option Gpr :=
  allGprs.find? (fun r => c.gprSlot r == some d)

/-- Finds an XMM register currently holding `[rbp + d]`. -/
def findXmmSlot (c : EbbCache) (d : Int) : Option Xmm :=
  allXmms.find? (fun x => c.xmmSlot x == some d)

/-- Looks up an exact `(base, disp, width)` match in the general STLF window. -/
def lookupStlf (entries : List StlfEntry) (base : Gpr) (disp : Int) (w : Nat) : Option Gpr :=
  match entries.find? (fun e => e.base == base && e.disp == disp && e.width == w) with
  | some e => some e.src
  | none   => none

theorem findGprSlot_some {c : EbbCache} {d : Int} {r : Gpr}
    (h : findGprSlot c d = some r) : c.gprSlot r = some d := by
  unfold findGprSlot at h
  have hp := List.find?_some h
  simpa [beq_iff_eq] using hp

theorem findXmmSlot_some {c : EbbCache} {d : Int} {x : Xmm}
    (h : findXmmSlot c d = some x) : c.xmmSlot x = some d := by
  unfold findXmmSlot at h
  have hp := List.find?_some h
  simpa [beq_iff_eq] using hp

theorem lookupStlf_some {entries : List StlfEntry} {base src : Gpr} {disp : Int} {w : Nat}
    (h : lookupStlf entries base disp w = some src) :
    ∃ e ∈ entries, e.base = base ∧ e.disp = disp ∧ e.width = w ∧ e.src = src := by
  unfold lookupStlf at h
  cases hfind : entries.find? (fun e => e.base == base && e.disp == disp && e.width == w) with
  | none => rw [hfind] at h; contradiction
  | some e =>
    rw [hfind] at h
    injection h with hsrc
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨e, hmem, hp.1.1, hp.1.2, hp.2, hsrc⟩

/-- Updates the EBB cache after executing an unrewritten instruction `ins`. -/
def cacheStep (c : EbbCache) (ins : X64Inst) : EbbCache :=
  match ins with
  | .nop => c
  | .movRR dst src =>
    if isFrameReg dst then emptyCache c.frameEscaped
    else
      let v := if isFrameReg src then none else c.gprSlot src
      { c with
        gprSlot := fun r => if r = dst then v else c.gprSlot r
        stlf := invStlfReg c.stlf dst }
  | .movImm dst _ =>
    if isFrameReg dst then emptyCache c.frameEscaped
    else
      { c with
        gprSlot := fun r => if r = dst then none else c.gprSlot r
        stlf := invStlfReg c.stlf dst }
  | .movsdRR dst src =>
    { c with xmmSlot := fun x => if x = dst then c.xmmSlot src else c.xmmSlot x }
  | .xor32RR dst _ | .addRR dst _ =>
    if isFrameReg dst then emptyCache c.frameEscaped
    else
      { c with
        gprSlot := fun r => if r = dst then none else c.gprSlot r
        stlf := invStlfReg c.stlf dst }
  | .cmpRR _ _ | .testRR _ _ => c
  | .loadMem dst base disp w =>
    if isFrameReg dst then emptyCache c.frameEscaped
    else
      let v := if base == .rbp && isRbpSlot disp && w == 8 then some disp else none
      { c with
        gprSlot := fun r => if r = dst then v else c.gprSlot r
        stlf := invStlfReg c.stlf dst }
  | .storeMem base src disp w =>
    if base == .rbp then
      if isRbpSlot disp && w == 8 then
        let c1 := invRbpSlot c disp
        let g1 := if isFrameReg src then c1.gprSlot
                  else fun r => if r = src then some disp else c1.gprSlot r
        { c1 with gprSlot := g1, stlf := [] }
      else emptyCache c.frameEscaped
    else if c.frameEscaped then
      emptyCache true
    else
      let stlf1 := invStlfStore c.stlf base disp w
      let stlf2 := if isValidStlfWidth w && !isFrameReg base && !isFrameReg src then
                     { base := base, disp := disp, width := w, src := src } :: stlf1
                   else stlf1
      { c with stlf := stlf2 }
  | .storeZeroMem base disp =>
    if base == .rbp then
      if isRbpSlot disp then { invRbpSlot c disp with stlf := [] }
      else emptyCache c.frameEscaped
    else if c.frameEscaped then emptyCache true
    else { c with stlf := invStlfStore c.stlf base disp 8 }
  | .movsdLoad dst base disp =>
    let v := if base == .rbp && isRbpSlot disp then some disp else none
    { c with xmmSlot := fun x => if x = dst then v else c.xmmSlot x }
  | .movsdStore base src disp =>
    if base == .rbp then
      if isRbpSlot disp then
        let c1 := invRbpSlot c disp
        { c1 with
          xmmSlot := fun x => if x = src then some disp else c1.xmmSlot x
          stlf := [] }
      else emptyCache c.frameEscaped
    else if c.frameEscaped then emptyCache true
    else { c with stlf := invStlfStore c.stlf base disp 8 }
  | .leaFrame _ _ => emptyCache true
  | .rcInc _ | .rcDec _ => c
  | .callRel _ => emptyCache c.frameEscaped
  | .jccRel _ _ => c
  | .jmpRel _ => emptyCache c.frameEscaped
  | .cryptoBarrier => emptyCache c.frameEscaped
  | .ret => emptyCache c.frameEscaped

/-- Single-instruction post-schedule STLF & `[rbp - off]` spill-reload optimizer.
    Returns `(rewrittenOpt, nextCache)`:
    - `none` means the instruction is completely eliminated (0 bytes emitted).
    - `some ins'` means `ins` is replaced by `ins'` (possibly verbatim).
    Pinned instructions (relocations, branch targets) are NEVER eliminated or rewritten. -/
def optInst (c : EbbCache) (ins : X64Inst) (pinned : Bool) : Option X64Inst × EbbCache :=
  if pinned then
    (some ins, cacheStep c ins)
  else
    match ins with
    | .loadMem dst base disp w =>
      if base == .rbp && isRbpSlot disp && w == 8 && !isFrameReg dst then
        if c.gprSlot dst == some disp then
          -- Redundant self-reload `[rbp - off]` -> eliminated!
          (none, c)
        else
          match findGprSlot c disp with
          | some r =>
            -- Cross-register spill-reload forwarding: `mov dst, r` (preserves RFLAGS!)
            let c' := { c with
              gprSlot := fun g => if g = dst then some disp else c.gprSlot g
              stlf := invStlfReg c.stlf dst }
            (some (.movRR dst r), c')
          | none =>
            (some ins, cacheStep c ins)
      else if base != .rbp && w == 8 && !isFrameReg dst then
        match lookupStlf c.stlf base disp 8 with
        | some r =>
          if r == dst then
            -- Redundant general 8-byte STLF self-reload -> eliminated!
            (none, c)
          else
            -- General 8-byte STLF forwarding: `mov dst, r` (preserves RFLAGS!)
            let c' := { c with
              gprSlot := fun g => if g = dst then none else c.gprSlot g
              stlf := invStlfReg c.stlf dst }
            (some (.movRR dst r), c')
        | none =>
          (some ins, cacheStep c ins)
      else
        (some ins, cacheStep c ins)
    | .movsdLoad dst base disp =>
      if base == .rbp && isRbpSlot disp then
        if c.xmmSlot dst == some disp then
          -- Redundant XMM self-reload -> eliminated!
          (none, c)
        else
          match findXmmSlot c disp with
          | some x =>
            -- XMM-to-XMM spill-reload forwarding: `movsd dst, x` (preserves RFLAGS!)
            let c' := { c with xmmSlot := fun y => if y = dst then some disp else c.xmmSlot y }
            (some (.movsdRR dst x), c')
          | none =>
            (some ins, cacheStep c ins)
      else
        (some ins, cacheStep c ins)
    | .storeMem base src disp w =>
      if base == .rbp && isRbpSlot disp && w == 8 && !isFrameReg src then
        if c.gprSlot src == some disp then
          -- Redundant GPR spill store (memory already holds `src`) -> eliminated!
          (none, c)
        else
          (some ins, cacheStep c ins)
      else
        (some ins, cacheStep c ins)
    | .movsdStore base src disp =>
      if base == .rbp && isRbpSlot disp then
        if c.xmmSlot src == some disp then
          -- Redundant XMM spill store -> eliminated!
          (none, c)
        else
          (some ins, cacheStep c ins)
      else
        (some ins, cacheStep c ins)
    | _ =>
      (some ins, cacheStep c ins)

/-- Core list pass returning the `Option X64Inst` per original instruction index (needed for
    relocation remapping in Part 5) together with the final cache. -/
def optBlockRaw (c : EbbCache) : List (X64Inst × Bool) → List (Option X64Inst) × EbbCache
  | [] => ([], c)
  | (ins, pin) :: rest =>
    let (o, c1) := optInst c ins pin
    let (os, c2) := optBlockRaw c1 rest
    (o :: os, c2)

/-- Compacts `List (Option X64Inst)` to executable `List X64Inst`. -/
def compactOpts : List (Option X64Inst) → List X64Inst
  | []            => []
  | none :: rest  => compactOpts rest
  | some i :: rest => i :: compactOpts rest

/-- Pairs instructions with pin flags (defaulting missing flags to `false`). -/
def zipPins : List X64Inst → List Bool → List (X64Inst × Bool)
  | [], _             => []
  | i :: is, []       => (i, false) :: zipPins is []
  | i :: is, p :: ps  => (i, p) :: zipPins is ps

/-- Function-level compilation metadata governing `@cryptosafe` bypass and frame escape. -/
structure FuncMeta where
  cryptosafe       : Bool
  nonEscapingFrame : Bool
  deriving DecidableEq, Repr

/-- Top-level post-schedule machine STLF & `[rbp - off]` spill-reload pass.
    Skips `@cryptosafe` functions verbatim (`fmeta.cryptosafe = true`). -/
def runMachStlfPass (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool) : List X64Inst :=
  if fmeta.cryptosafe then blk
  else compactOpts (optBlockRaw (emptyCache (!fmeta.nonEscapingFrame)) (zipPins blk pins)).1

/-- Raw option-stream version of `runMachStlfPass` preserving 1-to-1 instruction indices. -/
def runMachStlfRaw (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool) :
    List (Option X64Inst) :=
  if fmeta.cryptosafe then blk.map some
  else (optBlockRaw (emptyCache (!fmeta.nonEscapingFrame)) (zipPins blk pins)).1

theorem compactOpts_map_some (blk : List X64Inst) :
    compactOpts (blk.map some) = blk := by
  induction blk with
  | nil => rfl
  | cons i is ih => simp [compactOpts, ih]

theorem runMachStlfPass_eq_compact_raw (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool) :
    runMachStlfPass fmeta blk pins = compactOpts (runMachStlfRaw fmeta blk pins) := by
  unfold runMachStlfPass runMachStlfRaw
  split
  · rw [compactOpts_map_some]
  · rfl

/-! ============================================================================
    Part 4: Inductive Operational Simulation, RFLAGS Preservation & RC Conservation
    ============================================================================ -/

/-- Exact consistency invariant linking `EbbCache` to the live architectural `MachState`. -/
structure CacheConsistent (fl : FrameLayout) (c : EbbCache) (st : MachState) : Prop where
  rbpPinned : st.gprs .rbp = fl.rbpVal
  norm      : StateNormalized st
  memValid  : MemByteValid st.mem
  gprOk     : ∀ (r : Gpr) (d : Int), c.gprSlot r = some d →
                isFrameReg r = false ∧ isRbpSlot d = true ∧ InFrame fl d 8 ∧
                loadMemBytes st.mem ((fl.rbpVal : Int) + d) 8 = st.gprs r
  xmmOk     : ∀ (x : Xmm) (d : Int), c.xmmSlot x = some d →
                isRbpSlot d = true ∧ InFrame fl d 8 ∧
                loadMemBytes st.mem ((fl.rbpVal : Int) + d) 8 = st.xmms x
  stlfOk    : ∀ e ∈ c.stlf,
                isValidStlfWidth e.width = true ∧
                isFrameReg e.base = false ∧ isFrameReg e.src = false ∧
                loadMemBytes st.mem ((st.gprs e.base : Int) + e.disp) e.width =
                  st.gprs e.src % (256 ^ e.width)

/-- Non-escaping frame alias safety precondition for a single instruction `ins` at state `st`:
    1. Every `[rbp + d]` 8-byte slot access lies within the allocated frame `InFrame fl d 8`.
    2. Whenever `c.frameEscaped = false` (non-escaping frame), every non-`rbp` memory store
       targets memory strictly disjoint from `[rbpVal - frameSize, rbpVal)`.
    3. Frame pointer `rbp` is not overwritten while the cache is active (or if overwritten,
       the instruction is followed by an empty frame, modeled by `rbpPreserved` on non-frame-modifying ops). -/
def InstAliasSafe (fl : FrameLayout) (escaped : Bool) (st : MachState) (ins : X64Inst) : Prop :=
  match ins with
  | .loadMem dst base disp w =>
    (base = .rbp → isRbpSlot disp = true → w = 8 → InFrame fl disp 8) ∧
    (isFrameReg dst = true → dst = .rbp → (stepInst st ins).gprs .rbp = fl.rbpVal)
  | .storeMem base _ disp w =>
    (base = .rbp → isRbpSlot disp = true → w = 8 → InFrame fl disp 8) ∧
    (base ≠ .rbp → escaped = false → DisjointFromFrame fl ((st.gprs base : Int) + disp) w)
  | .storeZeroMem base disp =>
    (base = .rbp → isRbpSlot disp = true → InFrame fl disp 8) ∧
    (base ≠ .rbp → escaped = false → DisjointFromFrame fl ((st.gprs base : Int) + disp) 8)
  | .movsdLoad _ base disp =>
    (base = .rbp → isRbpSlot disp = true → InFrame fl disp 8)
  | .movsdStore base _ disp =>
    (base = .rbp → isRbpSlot disp = true → InFrame fl disp 8) ∧
    (base ≠ .rbp → escaped = false → DisjointFromFrame fl ((st.gprs base : Int) + disp) 8)
  | .movRR dst _ | .movImm dst _ | .xor32RR dst _ | .addRR dst _ | .leaFrame dst _ =>
    dst = .rbp → (stepInst st ins).gprs .rbp = fl.rbpVal
  | _ => True

/-- Sequence-level alias safety: `InstAliasSafe` holds at every execution step along the block. -/
def SeqAliasSafe (fl : FrameLayout) : Bool → MachState → List X64Inst → Prop
  | _, _, [] => True
  | esc, st, ins :: rest =>
    let esc' := match ins with | .leaFrame _ _ => true | _ => esc
    InstAliasSafe fl esc st ins ∧ SeqAliasSafe fl esc' (stepInst st ins) rest

theorem emptyCache_consistent {fl : FrameLayout} {st : MachState}
    (hrbp : st.gprs .rbp = fl.rbpVal) (hn : StateNormalized st) (hm : MemByteValid st.mem)
    (esc : Bool) :
    CacheConsistent fl (emptyCache esc) st where
  rbpPinned := hrbp
  norm := hn
  memValid := hm
  gprOk := by intro r d h; simp [emptyCache] at h
  xmmOk := by intro x d h; simp [emptyCache] at h
  stlfOk := by intro e h; simp [emptyCache] at h

/-- Helper: `stepInst` on a non-`rbp`-writing instruction preserves `st.gprs .rbp`. -/
theorem setGpr_ne {st : MachState} {r r' : Gpr} (hne : r' ≠ r) (v : Nat) :
    (setGpr st r v).gprs r' = st.gprs r' := by
  unfold setGpr
  simp [hne]

theorem setGpr_eq {st : MachState} (r : Gpr) (v : Nat) :
    (setGpr st r v).gprs r = v % WORD64_MOD := by
  unfold setGpr
  simp

theorem setXmm_eq {st : MachState} (x : Xmm) (v : Nat) :
    (setXmm st x v).xmms x = v % WORD64_MOD := by
  unfold setXmm
  simp

theorem setXmm_ne {st : MachState} {x x' : Xmm} (hne : x' ≠ x) (v : Nat) :
    (setXmm st x v).xmms x' = st.xmms x' := by
  unfold setXmm
  simp [hne]

/-- Helper: `loadMemBytes` of 8 bytes is always `< WORD64_MOD`. -/
theorem decodeLE_lt_pow {bs : List Nat} (hb : ∀ b ∈ bs, b < 256) :
    decodeLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decodeLE]
  | cons b bs' ih =>
    simp only [decodeLE, List.length_cons]
    have hb0 : b < 256 := hb b (by simp)
    have hbs : ∀ x ∈ bs', x < 256 := fun x hx => hb x (by simp [hx])
    have hih := ih hbs
    rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : 256 * decodeLE bs' + 256 ≤ 256 * (256 ^ bs'.length) := by
      calc 256 * decodeLE bs' + 256
          = 256 * (decodeLE bs' + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 256 * (256 ^ bs'.length) := Nat.mul_le_mul_left 256 hih
    omega

theorem loadMemBytes_lt_word64 {m : Mem} (hm : MemByteValid m) (addr : Int) :
    loadMemBytes m addr 8 < WORD64_MOD := by
  unfold loadMemBytes WORD64_MOD
  have hlen := readBytes_length m addr 8
  have hlt := decodeLE_lt_pow (readBytes_bytes_lt_256 hm addr 8)
  rwa [hlen] at hlt

/-- Helper: `cacheStep` tracks `frameEscaped` monotonically matching `SeqAliasSafe`. -/
theorem cacheStep_frameEscaped (c : EbbCache) (ins : X64Inst) :
    (cacheStep c ins).frameEscaped =
      match ins with | .leaFrame _ _ => true | _ => c.frameEscaped := by
  cases ins <;> unfold cacheStep <;> dsimp only
  all_goals try rfl
  all_goals (split <;> try rfl)
  all_goals (try (split <;> rfl))
  all_goals (try (split <;> simp_all [emptyCache]))
  all_goals simp_all [emptyCache]

/-- Core invariant preservation: executing any safe instruction `ins` and stepping `cacheStep`
    preserves `CacheConsistent`. -/
theorem cacheStep_consistent {fl : FrameLayout} {c : EbbCache} {st : MachState} {ins : X64Inst}
    (hc : CacheConsistent fl c st)
    (hsafe : InstAliasSafe fl c.frameEscaped st ins) :
    CacheConsistent fl (cacheStep c ins) (stepInst st ins) := by
  cases ins with
  | nop => exact hc
  | movRR dst src =>
    unfold cacheStep
    by_cases hfp : isFrameReg dst = true
    · simp only [hfp, ↓reduceIte]
      apply emptyCache_consistent _ (stepInst_normalized hc.norm _) (stepInst_memByteValid hc.memValid _)
      by_cases hrbp : dst = .rbp
      · exact hsafe hrbp
      · unfold stepInst; rw [setGpr_ne (Ne.symm hrbp)]; exact hc.rbpPinned
    · have hfp_f : isFrameReg dst = false := Bool.eq_false_iff.mpr hfp
      simp only [hfp_f, Bool.false_eq_true, ↓reduceIte]
      have hne_rbp : dst ≠ .rbp := isFrameReg_false_ne_rbp hfp_f
      refine ⟨?_, stepInst_normalized hc.norm _, hc.memValid, ?_, hc.xmmOk, ?_⟩
      · unfold stepInst; rw [setGpr_ne (Ne.symm hne_rbp)]; exact hc.rbpPinned
      · intro r d hr
        dsimp only at hr
        by_cases hrd : r = dst
        · subst hrd
          simp only [↓reduceIte] at hr
          by_cases hsfp : isFrameReg src = true
          · simp [hsfp] at hr
          · have hsfp_f : isFrameReg src = false := Bool.eq_false_iff.mpr hsfp
            simp only [hsfp_f, Bool.false_eq_true, ↓reduceIte] at hr
            have hs := hc.gprOk src d hr
            refine ⟨hfp_f, hs.2.1, hs.2.2.1, ?_⟩
            unfold stepInst
            rw [setGpr_eq, Nat.mod_eq_of_lt (hc.norm.1 src)]
            exact hs.2.2.2
        · simp only [hrd, ↓reduceIte] at hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst
          rw [setGpr_ne hrd]
          exact hold.2.2.2
      · intro e he
        simp only [invStlfReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
        rcases he with ⟨hmem, hne_b, hne_s⟩
        have ho := hc.stlfOk e hmem
        refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
        unfold stepInst
        rw [setGpr_ne hne_b, setGpr_ne hne_s]
        exact ho.2.2.2
  | movImm dst imm =>
    unfold cacheStep
    by_cases hfp : isFrameReg dst = true
    · simp only [hfp, ↓reduceIte]
      apply emptyCache_consistent _ (stepInst_normalized hc.norm _) (stepInst_memByteValid hc.memValid _)
      by_cases hrbp : dst = .rbp
      · exact hsafe hrbp
      · unfold stepInst; rw [setGpr_ne (Ne.symm hrbp)]; exact hc.rbpPinned
    · have hfp_f : isFrameReg dst = false := Bool.eq_false_iff.mpr hfp
      simp only [hfp_f, Bool.false_eq_true, ↓reduceIte]
      have hne_rbp : dst ≠ .rbp := isFrameReg_false_ne_rbp hfp_f
      refine ⟨?_, stepInst_normalized hc.norm _, hc.memValid, ?_, hc.xmmOk, ?_⟩
      · unfold stepInst; rw [setGpr_ne (Ne.symm hne_rbp)]; exact hc.rbpPinned
      · intro r d hr
        dsimp only at hr
        by_cases hrd : r = dst
        · subst hrd; simp at hr
        · simp only [hrd, ↓reduceIte] at hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst; rw [setGpr_ne hrd]; exact hold.2.2.2
      · intro e he
        simp only [invStlfReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
        rcases he with ⟨hmem, hne_b, hne_s⟩
        have ho := hc.stlfOk e hmem
        refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
        unfold stepInst; rw [setGpr_ne hne_b, setGpr_ne hne_s]; exact ho.2.2.2
  | movsdRR dst src =>
    unfold cacheStep
    refine ⟨hc.rbpPinned, stepInst_normalized hc.norm _, hc.memValid, hc.gprOk, ?_, hc.stlfOk⟩
    intro x d hx
    dsimp only at hx
    by_cases hxd : x = dst
    · subst hxd
      simp only [↓reduceIte] at hx
      have hs := hc.xmmOk src d hx
      refine ⟨hs.1, hs.2.1, ?_⟩
      unfold stepInst
      rw [setXmm_eq, Nat.mod_eq_of_lt (hc.norm.2 src)]
      exact hs.2.2
    · simp only [hxd, ↓reduceIte] at hx
      have hold := hc.xmmOk x d hx
      refine ⟨hold.1, hold.2.1, ?_⟩
      unfold stepInst; rw [setXmm_ne hxd]; exact hold.2.2
  | xor32RR dst src =>
    unfold cacheStep
    by_cases hfp : isFrameReg dst = true
    · simp only [hfp, ↓reduceIte]
      apply emptyCache_consistent _ (stepInst_normalized hc.norm _) (stepInst_memByteValid hc.memValid _)
      by_cases hrbp : dst = .rbp
      · exact hsafe hrbp
      · unfold stepInst; dsimp only; rw [setGpr_ne (Ne.symm hrbp)]; exact hc.rbpPinned
    · have hfp_f : isFrameReg dst = false := Bool.eq_false_iff.mpr hfp
      simp only [hfp_f, Bool.false_eq_true, ↓reduceIte]
      have hne_rbp : dst ≠ .rbp := isFrameReg_false_ne_rbp hfp_f
      refine ⟨?_, stepInst_normalized hc.norm _, hc.memValid, ?_, hc.xmmOk, ?_⟩
      · unfold stepInst; dsimp only; rw [setGpr_ne (Ne.symm hne_rbp)]; exact hc.rbpPinned
      · intro r d hr
        dsimp only at hr
        by_cases hrd : r = dst
        · subst hrd; simp at hr
        · simp only [hrd, ↓reduceIte] at hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst; dsimp only; rw [setGpr_ne hrd]; exact hold.2.2.2
      · intro e he
        simp only [invStlfReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
        rcases he with ⟨hmem, hne_b, hne_s⟩
        have ho := hc.stlfOk e hmem
        refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
        unfold stepInst; dsimp only; rw [setGpr_ne hne_b, setGpr_ne hne_s]; exact ho.2.2.2
  | addRR dst src =>
    unfold cacheStep
    by_cases hfp : isFrameReg dst = true
    · simp only [hfp, ↓reduceIte]
      apply emptyCache_consistent _ (stepInst_normalized hc.norm _) (stepInst_memByteValid hc.memValid _)
      by_cases hrbp : dst = .rbp
      · exact hsafe hrbp
      · unfold stepInst; dsimp only; rw [setGpr_ne (Ne.symm hrbp)]; exact hc.rbpPinned
    · have hfp_f : isFrameReg dst = false := Bool.eq_false_iff.mpr hfp
      simp only [hfp_f, Bool.false_eq_true, ↓reduceIte]
      have hne_rbp : dst ≠ .rbp := isFrameReg_false_ne_rbp hfp_f
      refine ⟨?_, stepInst_normalized hc.norm _, hc.memValid, ?_, hc.xmmOk, ?_⟩
      · unfold stepInst; dsimp only; rw [setGpr_ne (Ne.symm hne_rbp)]; exact hc.rbpPinned
      · intro r d hr
        dsimp only at hr
        by_cases hrd : r = dst
        · subst hrd; simp at hr
        · simp only [hrd, ↓reduceIte] at hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst; dsimp only; rw [setGpr_ne hrd]; exact hold.2.2.2
      · intro e he
        simp only [invStlfReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
        rcases he with ⟨hmem, hne_b, hne_s⟩
        have ho := hc.stlfOk e hmem
        refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
        unfold stepInst; dsimp only; rw [setGpr_ne hne_b, setGpr_ne hne_s]; exact ho.2.2.2
  | cmpRR _ _ => exact ⟨hc.rbpPinned, hc.norm, hc.memValid, hc.gprOk, hc.xmmOk, hc.stlfOk⟩
  | testRR _ _ => exact ⟨hc.rbpPinned, hc.norm, hc.memValid, hc.gprOk, hc.xmmOk, hc.stlfOk⟩
  | loadMem dst base disp w =>
    unfold cacheStep
    by_cases hfp : isFrameReg dst = true
    · simp only [hfp, ↓reduceIte]
      apply emptyCache_consistent _ (stepInst_normalized hc.norm _) (stepInst_memByteValid hc.memValid _)
      by_cases hrbp : dst = .rbp
      · exact hsafe.2 hfp hrbp
      · unfold stepInst; rw [setGpr_ne (Ne.symm hrbp)]; exact hc.rbpPinned
    · have hfp_f : isFrameReg dst = false := Bool.eq_false_iff.mpr hfp
      simp only [hfp_f, Bool.false_eq_true, ↓reduceIte]
      have hne_rbp : dst ≠ .rbp := isFrameReg_false_ne_rbp hfp_f
      refine ⟨?_, stepInst_normalized hc.norm _, hc.memValid, ?_, hc.xmmOk, ?_⟩
      · unfold stepInst; rw [setGpr_ne (Ne.symm hne_rbp)]; exact hc.rbpPinned
      · intro r d hr
        dsimp only at hr
        by_cases hrd : r = dst
        · subst hrd
          simp only [↓reduceIte] at hr
          split at hr
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨hbr, hslot⟩, hw8⟩
            injection hr with hdeq
            subst hdeq; subst hbr; subst hw8
            have hfr : InFrame fl disp 8 := hsafe.1 rfl hslot rfl
            refine ⟨hfp_f, hslot, hfr, ?_⟩
            unfold stepInst
            dsimp only
            rw [setGpr_eq, hc.rbpPinned, Nat.mod_eq_of_lt (loadMemBytes_lt_word64 hc.memValid _)]; rfl
          · contradiction
        · simp only [hrd, ↓reduceIte] at hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst; dsimp only; rw [setGpr_ne hrd]; exact hold.2.2.2
      · intro e he
        simp only [invStlfReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
        rcases he with ⟨hmem, hne_b, hne_s⟩
        have ho := hc.stlfOk e hmem
        refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
        unfold stepInst; dsimp only; rw [setGpr_ne hne_b, setGpr_ne hne_s]; exact ho.2.2.2
  | storeMem base src disp w =>
    unfold cacheStep
    by_cases hbr : base = .rbp
    · subst hbr
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hslw : isRbpSlot disp = true ∧ w = 8
      · rcases hslw with ⟨hslot, hw8⟩
        subst hw8
        simp only [hslot, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hfr : InFrame fl disp 8 := hsafe.1 rfl hslot rfl
        refine ⟨hc.rbpPinned, hc.norm, stepInst_memByteValid hc.memValid _, ?_, ?_, ?_⟩
        · intro r d hr
          dsimp only at hr
          by_cases hsfp : isFrameReg src = true
          · simp only [hsfp, ↓reduceIte, invRbpSlot] at hr
            split at hr
            · contradiction
            · rename_i hne_d
              have hne : c.gprSlot r ≠ some disp := by simpa [beq_iff_eq] using hne_d
              have hne_dd : disp ≠ d := by intro heq; subst heq; exact hne hr
              have hold := hc.gprOk r d hr
              refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
              unfold stepInst; dsimp only
              rw [hc.rbpPinned, loadMemBytes_storeMemBytes_disjoint]
              · exact hold.2.2.2
              · exact byteRangesOverlap_false_implies_disjoint
                  (distinct_rbp_slots_no_overlap hslot hold.2.1 hne_dd)
          · have hsfp_f : isFrameReg src = false := Bool.eq_false_iff.mpr hsfp
            simp only [hsfp_f, Bool.false_eq_true, ↓reduceIte] at hr
            by_cases hrs : r = src
            · subst hrs
              simp only [↓reduceIte] at hr
              injection hr with hdeq; subst hdeq
              refine ⟨hsfp_f, hslot, hfr, ?_⟩
              unfold stepInst; dsimp only
              rw [hc.rbpPinned, loadMemBytes_storeMemBytes_same]
              exact Nat.mod_eq_of_lt (hc.norm.1 r)
            · simp only [hrs, ↓reduceIte, invRbpSlot] at hr
              split at hr
              · contradiction
              · rename_i hne_d
                have hne : c.gprSlot r ≠ some disp := by simpa [beq_iff_eq] using hne_d
                have hne_dd : disp ≠ d := by intro heq; subst heq; exact hne hr
                have hold := hc.gprOk r d hr
                refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
                unfold stepInst; dsimp only
                rw [hc.rbpPinned, loadMemBytes_storeMemBytes_disjoint]
                · exact hold.2.2.2
                · exact byteRangesOverlap_false_implies_disjoint
                    (distinct_rbp_slots_no_overlap hslot hold.2.1 hne_dd)
        · intro x d hx
          simp only [invRbpSlot] at hx
          split at hx
          · contradiction
          · rename_i hne_d
            have hne : c.xmmSlot x ≠ some disp := by simpa [beq_iff_eq] using hne_d
            have hne_dd : disp ≠ d := by intro heq; subst heq; exact hne hx
            have hold := hc.xmmOk x d hx
            refine ⟨hold.1, hold.2.1, ?_⟩
            unfold stepInst; dsimp only
            rw [hc.rbpPinned, loadMemBytes_storeMemBytes_disjoint]
            · exact hold.2.2
            · exact byteRangesOverlap_false_implies_disjoint
                (distinct_rbp_slots_no_overlap hslot hold.1 hne_dd)
        · intro e he; simp at he
      · have hcond_f : (isRbpSlot disp && w == 8) = false := by
          cases h1 : isRbpSlot disp <;> cases h2 : (w == 8) <;> simp_all
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hc.rbpPinned, hc.norm, storeMemBytes_memByteValid hc.memValid _ _ _, by intro r d h; simp [emptyCache] at h, by intro x d h; simp [emptyCache] at h, by intro e h; simp [emptyCache] at h⟩
    · have hbr_f : (base == .rbp) = false := beq_false_of_ne hbr
      simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hesc : c.frameEscaped = true
      · simp only [hesc, ↓reduceIte]
        exact ⟨hc.rbpPinned, hc.norm, storeMemBytes_memByteValid hc.memValid _ _ _, by intro r d h; simp [emptyCache] at h, by intro x d h; simp [emptyCache] at h, by intro e h; simp [emptyCache] at h⟩
      · have hesc_f : c.frameEscaped = false := Bool.eq_false_iff.mpr hesc
        simp only [hesc_f, Bool.false_eq_true, ↓reduceIte]
        have hdisj : DisjointFromFrame fl ((st.gprs base : Int) + disp) w := hsafe.2 hbr hesc_f
        refine ⟨hc.rbpPinned, hc.norm, stepInst_memByteValid hc.memValid _, ?_, ?_, ?_⟩
        · intro r d hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst; dsimp only
          rw [loadMemBytes_storeMemBytes_disjoint]
          · exact hold.2.2.2
          · exact disjointFromFrame_implies_byte_disjoint hdisj hold.2.2.1
        · intro x d hx
          have hold := hc.xmmOk x d hx
          refine ⟨hold.1, hold.2.1, ?_⟩
          unfold stepInst; dsimp only
          rw [loadMemBytes_storeMemBytes_disjoint]
          · exact hold.2.2
          · exact disjointFromFrame_implies_byte_disjoint hdisj hold.2.1
        · intro e he
          dsimp only at he
          split at he
          · rename_i hgood
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgood
            rcases hgood with ⟨⟨hwv, hbf⟩, hsf⟩
            simp only [List.mem_cons] at he
            rcases he with rfl | htail
            · refine ⟨hwv, hbf, hsf, ?_⟩
              unfold stepInst; dsimp only
              rw [loadMemBytes_storeMemBytes_same]
            · simp only [invStlfStore, List.mem_filter] at htail
              rcases htail with ⟨hmem, hfilt⟩
              have ho := hc.stlfOk e hmem
              refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
              split at hfilt
              · rename_i heb
                have heb' : e.base = base := beq_iff_eq.mp heb
                have hno : byteRangesOverlap disp w e.disp e.width = false := by
                  simpa [Bool.not_eq_true'] using hfilt
                unfold stepInst; dsimp only
                rw [heb', loadMemBytes_storeMemBytes_disjoint]
                · rw [← heb']; exact ho.2.2.2
                · exact byteRangesOverlap_false_implies_disjoint hno
              · contradiction
          · simp only [invStlfStore, List.mem_filter] at he
            rcases he with ⟨hmem, hfilt⟩
            have ho := hc.stlfOk e hmem
            refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
            split at hfilt
            · rename_i heb
              have heb' : e.base = base := beq_iff_eq.mp heb
              have hno : byteRangesOverlap disp w e.disp e.width = false := by
                simpa [Bool.not_eq_true'] using hfilt
              unfold stepInst; dsimp only
              rw [heb', loadMemBytes_storeMemBytes_disjoint]
              · rw [← heb']; exact ho.2.2.2
              · exact byteRangesOverlap_false_implies_disjoint hno
            · contradiction
  | storeZeroMem base disp =>
    unfold cacheStep
    by_cases hbr : base = .rbp
    · subst hbr
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hslot : isRbpSlot disp = true
      · simp only [hslot, ↓reduceIte]
        refine ⟨hc.rbpPinned, hc.norm, stepInst_memByteValid hc.memValid _, ?_, ?_, ?_⟩
        · intro r d hr
          simp only [invRbpSlot] at hr
          split at hr
          · contradiction
          · rename_i hne_d
            have hne : c.gprSlot r ≠ some disp := by simpa [beq_iff_eq] using hne_d
            have hne_dd : disp ≠ d := by intro heq; subst heq; exact hne hr
            have hold := hc.gprOk r d hr
            refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
            unfold stepInst; dsimp only
            rw [hc.rbpPinned, loadMemBytes_storeMemBytes_disjoint]
            · exact hold.2.2.2
            · exact byteRangesOverlap_false_implies_disjoint
                (distinct_rbp_slots_no_overlap hslot hold.2.1 hne_dd)
        · intro x d hx
          simp only [invRbpSlot] at hx
          split at hx
          · contradiction
          · rename_i hne_d
            have hne : c.xmmSlot x ≠ some disp := by simpa [beq_iff_eq] using hne_d
            have hne_dd : disp ≠ d := by intro heq; subst heq; exact hne hx
            have hold := hc.xmmOk x d hx
            refine ⟨hold.1, hold.2.1, ?_⟩
            unfold stepInst; dsimp only
            rw [hc.rbpPinned, loadMemBytes_storeMemBytes_disjoint]
            · exact hold.2.2
            · exact byteRangesOverlap_false_implies_disjoint
                (distinct_rbp_slots_no_overlap hslot hold.1 hne_dd)
        · intro e he; simp at he
      · have hsf : isRbpSlot disp = false := Bool.eq_false_iff.mpr hslot
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hc.rbpPinned, hc.norm, storeMemBytes_memByteValid hc.memValid _ _ _, by intro r d h; simp [emptyCache] at h, by intro x d h; simp [emptyCache] at h, by intro e h; simp [emptyCache] at h⟩
    · have hbr_f : (base == .rbp) = false := beq_false_of_ne hbr
      simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hesc : c.frameEscaped = true
      · simp only [hesc, ↓reduceIte]
        exact ⟨hc.rbpPinned, hc.norm, storeMemBytes_memByteValid hc.memValid _ _ _, by intro r d h; simp [emptyCache] at h, by intro x d h; simp [emptyCache] at h, by intro e h; simp [emptyCache] at h⟩
      · have hesc_f : c.frameEscaped = false := Bool.eq_false_iff.mpr hesc
        simp only [hesc_f, Bool.false_eq_true, ↓reduceIte]
        have hdisj : DisjointFromFrame fl ((st.gprs base : Int) + disp) 8 := hsafe.2 hbr hesc_f
        refine ⟨hc.rbpPinned, hc.norm, stepInst_memByteValid hc.memValid _, ?_, ?_, ?_⟩
        · intro r d hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst; dsimp only
          rw [loadMemBytes_storeMemBytes_disjoint]
          · exact hold.2.2.2
          · exact disjointFromFrame_implies_byte_disjoint hdisj hold.2.2.1
        · intro x d hx
          have hold := hc.xmmOk x d hx
          refine ⟨hold.1, hold.2.1, ?_⟩
          unfold stepInst; dsimp only
          rw [loadMemBytes_storeMemBytes_disjoint]
          · exact hold.2.2
          · exact disjointFromFrame_implies_byte_disjoint hdisj hold.2.1
        · intro e he
          simp only [invStlfStore, List.mem_filter] at he
          rcases he with ⟨hmem, hfilt⟩
          have ho := hc.stlfOk e hmem
          refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
          split at hfilt
          · rename_i heb
            have heb' : e.base = base := beq_iff_eq.mp heb
            have hno : byteRangesOverlap disp 8 e.disp e.width = false := by
              simpa [Bool.not_eq_true'] using hfilt
            unfold stepInst; dsimp only
            rw [heb', loadMemBytes_storeMemBytes_disjoint]
            · rw [← heb']; exact ho.2.2.2
            · exact byteRangesOverlap_false_implies_disjoint hno
          · contradiction
  | movsdLoad dst base disp =>
    unfold cacheStep
    refine ⟨hc.rbpPinned, stepInst_normalized hc.norm _, hc.memValid, hc.gprOk, ?_, hc.stlfOk⟩
    intro x d hx
    dsimp only at hx
    by_cases hxd : x = dst
    · subst hxd
      simp only [↓reduceIte] at hx
      split at hx
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hbr, hslot⟩
        injection hx with hdeq; subst hdeq; subst hbr
        have hfr : InFrame fl disp 8 := hsafe rfl hslot
        refine ⟨hslot, hfr, ?_⟩
        unfold stepInst; dsimp only
        rw [setXmm_eq, hc.rbpPinned, Nat.mod_eq_of_lt (loadMemBytes_lt_word64 hc.memValid _)]; rfl
      · contradiction
    · simp only [hxd, ↓reduceIte] at hx
      have hold := hc.xmmOk x d hx
      refine ⟨hold.1, hold.2.1, ?_⟩
      unfold stepInst; dsimp only; rw [setXmm_ne hxd]; exact hold.2.2
  | movsdStore base src disp =>
    unfold cacheStep
    by_cases hbr : base = .rbp
    · subst hbr
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hslot : isRbpSlot disp = true
      · simp only [hslot, ↓reduceIte]
        have hfr : InFrame fl disp 8 := hsafe.1 rfl hslot
        refine ⟨hc.rbpPinned, hc.norm, stepInst_memByteValid hc.memValid _, ?_, ?_, ?_⟩
        · intro r d hr
          simp only [invRbpSlot] at hr
          split at hr
          · contradiction
          · rename_i hne_d
            have hne : c.gprSlot r ≠ some disp := by simpa [beq_iff_eq] using hne_d
            have hne_dd : disp ≠ d := by intro heq; subst heq; exact hne hr
            have hold := hc.gprOk r d hr
            refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
            unfold stepInst; dsimp only
            rw [hc.rbpPinned, loadMemBytes_storeMemBytes_disjoint]
            · exact hold.2.2.2
            · exact byteRangesOverlap_false_implies_disjoint
                (distinct_rbp_slots_no_overlap hslot hold.2.1 hne_dd)
        · intro x d hx
          dsimp only at hx
          by_cases hxs : x = src
          · subst hxs
            simp only [↓reduceIte] at hx
            injection hx with hdeq; subst hdeq
            refine ⟨hslot, hfr, ?_⟩
            unfold stepInst; dsimp only
            rw [hc.rbpPinned, loadMemBytes_storeMemBytes_same]
            exact Nat.mod_eq_of_lt (hc.norm.2 x)
          · simp only [hxs, ↓reduceIte, invRbpSlot] at hx
            split at hx
            · contradiction
            · rename_i hne_d
              have hne : c.xmmSlot x ≠ some disp := by simpa [beq_iff_eq] using hne_d
              have hne_dd : disp ≠ d := by intro heq; subst heq; exact hne hx
              have hold := hc.xmmOk x d hx
              refine ⟨hold.1, hold.2.1, ?_⟩
              unfold stepInst; dsimp only
              rw [hc.rbpPinned, loadMemBytes_storeMemBytes_disjoint]
              · exact hold.2.2
              · exact byteRangesOverlap_false_implies_disjoint
                  (distinct_rbp_slots_no_overlap hslot hold.1 hne_dd)
        · intro e he; simp at he
      · have hsf : isRbpSlot disp = false := Bool.eq_false_iff.mpr hslot
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hc.rbpPinned, hc.norm, storeMemBytes_memByteValid hc.memValid _ _ _, by intro r d h; simp [emptyCache] at h, by intro x d h; simp [emptyCache] at h, by intro e h; simp [emptyCache] at h⟩
    · have hbr_f : (base == .rbp) = false := beq_false_of_ne hbr
      simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hesc : c.frameEscaped = true
      · simp only [hesc, ↓reduceIte]
        exact ⟨hc.rbpPinned, hc.norm, storeMemBytes_memByteValid hc.memValid _ _ _, by intro r d h; simp [emptyCache] at h, by intro x d h; simp [emptyCache] at h, by intro e h; simp [emptyCache] at h⟩
      · have hesc_f : c.frameEscaped = false := Bool.eq_false_iff.mpr hesc
        simp only [hesc_f, Bool.false_eq_true, ↓reduceIte]
        have hdisj : DisjointFromFrame fl ((st.gprs base : Int) + disp) 8 := hsafe.2 hbr hesc_f
        refine ⟨hc.rbpPinned, hc.norm, stepInst_memByteValid hc.memValid _, ?_, ?_, ?_⟩
        · intro r d hr
          have hold := hc.gprOk r d hr
          refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
          unfold stepInst; dsimp only
          rw [loadMemBytes_storeMemBytes_disjoint]
          · exact hold.2.2.2
          · exact disjointFromFrame_implies_byte_disjoint hdisj hold.2.2.1
        · intro x d hx
          have hold := hc.xmmOk x d hx
          refine ⟨hold.1, hold.2.1, ?_⟩
          unfold stepInst; dsimp only
          rw [loadMemBytes_storeMemBytes_disjoint]
          · exact hold.2.2
          · exact disjointFromFrame_implies_byte_disjoint hdisj hold.2.1
        · intro e he
          simp only [invStlfStore, List.mem_filter] at he
          rcases he with ⟨hmem, hfilt⟩
          have ho := hc.stlfOk e hmem
          refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
          split at hfilt
          · rename_i heb
            have heb' : e.base = base := beq_iff_eq.mp heb
            have hno : byteRangesOverlap disp 8 e.disp e.width = false := by
              simpa [Bool.not_eq_true'] using hfilt
            unfold stepInst; dsimp only
            rw [heb', loadMemBytes_storeMemBytes_disjoint]
            · rw [← heb']; exact ho.2.2.2
            · exact byteRangesOverlap_false_implies_disjoint hno
          · contradiction
  | leaFrame dst disp =>
    unfold cacheStep
    have hrbp_eq : (stepInst st (.leaFrame dst disp)).gprs .rbp = fl.rbpVal := by
      by_cases hrbp : dst = .rbp
      · exact hsafe hrbp
      · unfold stepInst; dsimp only; rw [setGpr_ne (Ne.symm hrbp)]; exact hc.rbpPinned
    exact emptyCache_consistent hrbp_eq (stepInst_normalized hc.norm (.leaFrame dst disp)) hc.memValid true
  | rcInc _ => exact ⟨hc.rbpPinned, hc.norm, hc.memValid, hc.gprOk, hc.xmmOk, hc.stlfOk⟩
  | rcDec _ => exact ⟨hc.rbpPinned, hc.norm, hc.memValid, hc.gprOk, hc.xmmOk, hc.stlfOk⟩
  | callRel symId =>
    unfold cacheStep
    have hrbp_eq : (stepInst st (.callRel symId)).gprs .rbp = fl.rbpVal := by
      unfold stepInst callClobberGpr; dsimp only; exact hc.rbpPinned
    exact emptyCache_consistent hrbp_eq (stepInst_normalized hc.norm (.callRel symId)) hc.memValid _
  | jccRel _ _ => exact hc
  | jmpRel _ => exact emptyCache_consistent hc.rbpPinned hc.norm hc.memValid _
  | cryptoBarrier => exact emptyCache_consistent hc.rbpPinned hc.norm hc.memValid _
  | ret => exact emptyCache_consistent hc.rbpPinned hc.norm hc.memValid _

/-- Executes an `Option X64Inst` (`none` = eliminated instruction = identity). -/
def stepOpt (st : MachState) : Option X64Inst → MachState
  | none     => st
  | some ins => stepInst st ins

/-- Helper: `optInst` tracks `frameEscaped` identically to `cacheStep`. -/
theorem optInst_frameEscaped (c : EbbCache) (ins : X64Inst) (pin : Bool) :
    (optInst c ins pin).2.frameEscaped =
      match ins with | .leaFrame _ _ => true | _ => c.frameEscaped := by
  unfold optInst
  split
  · exact cacheStep_frameEscaped c ins
  · cases ins <;> try exact cacheStep_frameEscaped c _
    · -- loadMem
      dsimp only
      split
      · split
        · rfl
        · cases findGprSlot c _ <;> simp [cacheStep_frameEscaped]
      · split
        · cases lookupStlf c.stlf _ _ 8 with
          | none => exact cacheStep_frameEscaped c _
          | some _ => dsimp only; split <;> rfl
        · exact cacheStep_frameEscaped c _
    · -- storeMem
      dsimp only
      split
      · split
        · rfl
        · exact cacheStep_frameEscaped c _
      · exact cacheStep_frameEscaped c _
    · -- movsdLoad
      dsimp only
      split
      · split
        · rfl
        · cases findXmmSlot c _ <;> simp [cacheStep_frameEscaped]
      · exact cacheStep_frameEscaped c _
    · -- movsdStore
      dsimp only
      split
      · split
        · rfl
        · exact cacheStep_frameEscaped c _
      · exact cacheStep_frameEscaped c _

/-- Single-instruction simulation theorem: `optInst` produces the EXACT SAME `MachState`
    (registers, RFLAGS, memory, RC map, RC events, trace) as the original instruction AND
    preserves `CacheConsistent`. -/
theorem optInst_sound {fl : FrameLayout} {c : EbbCache} {st : MachState} {ins : X64Inst}
    {pin : Bool}
    (hc : CacheConsistent fl c st)
    (hsafe : InstAliasSafe fl c.frameEscaped st ins) :
    stepOpt st (optInst c ins pin).1 = stepInst st ins ∧
    CacheConsistent fl (optInst c ins pin).2 (stepInst st ins) := by
  unfold optInst
  by_cases hpin : pin = true
  · simp only [hpin, ↓reduceIte]
    exact ⟨rfl, cacheStep_consistent hc hsafe⟩
  · have hpin_f : pin = false := Bool.eq_false_iff.mpr hpin
    simp only [hpin_f, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | loadMem dst base disp w =>
      dsimp only
      by_cases hrbpC : (base == .rbp && isRbpSlot disp && w == 8 && !isFrameReg dst) = true
      · simp only [hrbpC, ↓reduceIte]
        have hcond := hrbpC
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨hbr, hslot⟩, hw8⟩, hfp_f⟩
        subst hbr; subst hw8
        by_cases hself : c.gprSlot dst == some disp
        · simp only [hself, ↓reduceIte, stepOpt]
          have hslot_dst : c.gprSlot dst = some disp := beq_iff_eq.mp hself
          have hok := hc.gprOk dst disp hslot_dst
          have hst_eq : st = stepInst st (.loadMem dst .rbp disp 8) := by
            unfold stepInst; dsimp only
            rw [hc.rbpPinned, hok.2.2.2, setGpr_self_eq hc.norm dst]
          exact ⟨hst_eq, hst_eq ▸ hc⟩
        · simp only [hself, Bool.false_eq_true, ↓reduceIte]
          cases hfind : findGprSlot c disp with
          | none =>
            exact ⟨rfl, cacheStep_consistent hc hsafe⟩
          | some r =>
            simp only [stepOpt]
            have hr_slot : c.gprSlot r = some disp := findGprSlot_some hfind
            have hok := hc.gprOk r disp hr_slot
            have hst_eq : stepInst st (.movRR dst r) = stepInst st (.loadMem dst .rbp disp 8) := by
              unfold stepInst; dsimp only
              rw [hc.rbpPinned, hok.2.2.2]
            refine ⟨hst_eq, ?_⟩
            rw [← hst_eq]
            have hne_rbp : dst ≠ .rbp := isFrameReg_false_ne_rbp hfp_f
            refine ⟨?_, stepInst_normalized hc.norm _, hc.memValid, ?_, hc.xmmOk, ?_⟩
            · unfold stepInst; rw [setGpr_ne (Ne.symm hne_rbp)]; exact hc.rbpPinned
            · intro g d hg
              dsimp only at hg
              by_cases hgd : g = dst
              · subst hgd
                simp only [↓reduceIte] at hg
                injection hg with hdeq; subst hdeq
                refine ⟨hfp_f, hslot, hok.2.2.1, ?_⟩
                unfold stepInst; rw [setGpr_eq, Nat.mod_eq_of_lt (hc.norm.1 r)]
                exact hok.2.2.2
              · simp only [hgd, ↓reduceIte] at hg
                have hgo := hc.gprOk g d hg
                refine ⟨hgo.1, hgo.2.1, hgo.2.2.1, ?_⟩
                unfold stepInst; rw [setGpr_ne hgd]; exact hgo.2.2.2
            · intro e he
              simp only [invStlfReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
              rcases he with ⟨hmem, hne_b, hne_s⟩
              have ho := hc.stlfOk e hmem
              refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
              unfold stepInst; rw [setGpr_ne hne_b, setGpr_ne hne_s]; exact ho.2.2.2
      · have hrbpC_f : (base == .rbp && isRbpSlot disp && w == 8 && !isFrameReg dst) = false :=
          Bool.eq_false_iff.mpr hrbpC
        simp only [hrbpC_f, Bool.false_eq_true, ↓reduceIte]
        by_cases hgen : (base != .rbp && w == 8 && !isFrameReg dst) = true
        · simp only [hgen, ↓reduceIte]
          have hgc := hgen
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hgc
          rcases hgc with ⟨⟨_, hw8⟩, hfp_f⟩
          subst hw8
          cases hlu : lookupStlf c.stlf base disp 8 with
          | none =>
            exact ⟨rfl, cacheStep_consistent hc hsafe⟩
          | some r =>
            rcases lookupStlf_some hlu with ⟨e, hmem, heb, hed, hew, hes⟩
            have ho := hc.stlfOk e hmem
            rw [heb, hed, hew, hes] at ho
            have hval : loadMemBytes st.mem ((st.gprs base : Int) + disp) 8 = st.gprs r := by
              have hlt : st.gprs r < 256 ^ 8 := hc.norm.1 r
              rw [ho.2.2.2, Nat.mod_eq_of_lt hlt]
            by_cases hrd : r = dst
            · subst hrd
              simp only [beq_self_eq_true, ↓reduceIte, stepOpt]
              have hst_eq : st = stepInst st (.loadMem r base disp 8) := by
                unfold stepInst; dsimp only
                rw [hval, setGpr_self_eq hc.norm r]
              exact ⟨hst_eq, hst_eq ▸ hc⟩
            · have hrd_f : (r == dst) = false := beq_false_of_ne hrd
              simp only [hrd_f, Bool.false_eq_true, ↓reduceIte, stepOpt]
              have hst_eq : stepInst st (.movRR dst r) = stepInst st (.loadMem dst base disp 8) := by
                unfold stepInst; dsimp only
                rw [hval]
              refine ⟨hst_eq, ?_⟩
              rw [← hst_eq]
              have hne_rbp : dst ≠ .rbp := isFrameReg_false_ne_rbp hfp_f
              refine ⟨?_, stepInst_normalized hc.norm _, hc.memValid, ?_, hc.xmmOk, ?_⟩
              · unfold stepInst; rw [setGpr_ne (Ne.symm hne_rbp)]; exact hc.rbpPinned
              · intro g d hg
                dsimp only at hg
                by_cases hgd : g = dst
                · subst hgd; simp at hg
                · simp only [hgd, ↓reduceIte] at hg
                  have hgo := hc.gprOk g d hg
                  refine ⟨hgo.1, hgo.2.1, hgo.2.2.1, ?_⟩
                  unfold stepInst; rw [setGpr_ne hgd]; exact hgo.2.2.2
              · intro e' he'
                simp only [invStlfReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he'
                rcases he' with ⟨hmem', hne_b, hne_s⟩
                have ho' := hc.stlfOk e' hmem'
                refine ⟨ho'.1, ho'.2.1, ho'.2.2.1, ?_⟩
                unfold stepInst; rw [setGpr_ne hne_b, setGpr_ne hne_s]; exact ho'.2.2.2
        · have hgen_f : (base != .rbp && w == 8 && !isFrameReg dst) = false :=
            Bool.eq_false_iff.mpr hgen
          simp only [hgen_f, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, cacheStep_consistent hc hsafe⟩
    | movsdLoad dst base disp =>
      dsimp only
      by_cases hcond : (base == .rbp && isRbpSlot disp) = true
      · simp only [hcond, ↓reduceIte]
        have hcc := hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcc
        rcases hcc with ⟨hbr, hslot⟩
        subst hbr
        by_cases hself : c.xmmSlot dst == some disp
        · simp only [hself, ↓reduceIte, stepOpt]
          have hok := hc.xmmOk dst disp (beq_iff_eq.mp hself)
          have hst_eq : st = stepInst st (.movsdLoad dst .rbp disp) := by
            unfold stepInst; dsimp only
            rw [hc.rbpPinned, hok.2.2, setXmm_self_eq hc.norm dst]
          exact ⟨hst_eq, hst_eq ▸ hc⟩
        · simp only [hself, Bool.false_eq_true, ↓reduceIte]
          cases hfind : findXmmSlot c disp with
          | none => exact ⟨rfl, cacheStep_consistent hc hsafe⟩
          | some x =>
            simp only [stepOpt]
            have hok := hc.xmmOk x disp (findXmmSlot_some hfind)
            have hst_eq : stepInst st (.movsdRR dst x) = stepInst st (.movsdLoad dst .rbp disp) := by
              unfold stepInst; dsimp only
              rw [hc.rbpPinned, hok.2.2]
            refine ⟨hst_eq, ?_⟩
            rw [← hst_eq]
            refine ⟨hc.rbpPinned, stepInst_normalized hc.norm _, hc.memValid, hc.gprOk, ?_, hc.stlfOk⟩
            intro y d hy
            dsimp only at hy
            by_cases hyd : y = dst
            · subst hyd
              simp only [↓reduceIte] at hy
              injection hy with hdeq; subst hdeq
              refine ⟨hslot, hok.2.1, ?_⟩
              unfold stepInst; rw [setXmm_eq, Nat.mod_eq_of_lt (hc.norm.2 x)]
              exact hok.2.2
            · simp only [hyd, ↓reduceIte] at hy
              have hyo := hc.xmmOk y d hy
              refine ⟨hyo.1, hyo.2.1, ?_⟩
              unfold stepInst; rw [setXmm_ne hyd]; exact hyo.2.2
      · have hcf : (base == .rbp && isRbpSlot disp) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, cacheStep_consistent hc hsafe⟩
    | storeMem base src disp w =>
      dsimp only
      by_cases hcond : (base == .rbp && isRbpSlot disp && w == 8 && !isFrameReg src) = true
      · simp only [hcond, ↓reduceIte]
        have hcc := hcond
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcc
        rcases hcc with ⟨⟨⟨hbr, _⟩, hw8⟩, _⟩
        subst hbr; subst hw8
        by_cases hself : c.gprSlot src == some disp
        · simp only [hself, ↓reduceIte, stepOpt]
          have hok := hc.gprOk src disp (beq_iff_eq.mp hself)
          have hnoop : storeMemBytes st.mem ((fl.rbpVal : Int) + disp) 8 (st.gprs src) = st.mem := by
            apply storeMemBytes_same_val_noop hc.memValid
            rw [hok.2.2.2, Nat.mod_eq_of_lt (hc.norm.1 src)]
          have hst_eq : st = stepInst st (.storeMem .rbp src disp 8) := by
            have hrbp := hc.rbpPinned
            cases st with
            | mk g x f m rc ev tr =>
              unfold stepInst; dsimp only at hrbp hnoop ⊢
              rw [hrbp, hnoop]
          exact ⟨hst_eq, hst_eq ▸ hc⟩
        · simp only [hself, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, cacheStep_consistent hc hsafe⟩
      · have hcf : (base == .rbp && isRbpSlot disp && w == 8 && !isFrameReg src) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, cacheStep_consistent hc hsafe⟩
    | movsdStore base src disp =>
      dsimp only
      by_cases hcond : (base == .rbp && isRbpSlot disp) = true
      · simp only [hcond, ↓reduceIte]
        have hcc := hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcc
        rcases hcc with ⟨hbr, _⟩
        subst hbr
        by_cases hself : c.xmmSlot src == some disp
        · simp only [hself, ↓reduceIte, stepOpt]
          have hok := hc.xmmOk src disp (beq_iff_eq.mp hself)
          have hnoop : storeMemBytes st.mem ((fl.rbpVal : Int) + disp) 8 (st.xmms src) = st.mem := by
            apply storeMemBytes_same_val_noop hc.memValid
            rw [hok.2.2, Nat.mod_eq_of_lt (hc.norm.2 src)]
          have hst_eq : st = stepInst st (.movsdStore .rbp src disp) := by
            have hrbp := hc.rbpPinned
            cases st with
            | mk g x f m rc ev tr =>
              unfold stepInst; dsimp only at hrbp hnoop ⊢
              rw [hrbp, hnoop]
          exact ⟨hst_eq, hst_eq ▸ hc⟩
        · simp only [hself, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, cacheStep_consistent hc hsafe⟩
      · have hcf : (base == .rbp && isRbpSlot disp) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, cacheStep_consistent hc hsafe⟩
    | _ =>
      exact ⟨rfl, cacheStep_consistent hc hsafe⟩

theorem execSeq_compactOpts_cons (st : MachState) (o : Option X64Inst) (os : List (Option X64Inst)) :
    execSeq st (compactOpts (o :: os)) = execSeq (stepOpt st o) (compactOpts os) := by
  cases o <;> rfl

/-- Multi-instruction inductive simulation theorem for `optBlockRaw`. -/
theorem optBlockRaw_sound {fl : FrameLayout} (c : EbbCache) (st : MachState)
    (blk : List X64Inst) (pins : List Bool)
    (hc : CacheConsistent fl c st)
    (hsafe : SeqAliasSafe fl c.frameEscaped st blk) :
    execSeq st (compactOpts (optBlockRaw c (zipPins blk pins)).1) = execSeq st blk ∧
    CacheConsistent fl (optBlockRaw c (zipPins blk pins)).2 (execSeq st blk) := by
  induction blk generalizing c st pins with
  | nil =>
    cases pins <;> exact ⟨rfl, hc⟩
  | cons ins rest ih =>
    rcases hsafe with ⟨hs1, hsrest⟩
    cases pins with
    | nil =>
      simp only [zipPins, optBlockRaw]
      have h1 := optInst_sound (pin := false) hc hs1
      have hsrest' : SeqAliasSafe fl (optInst c ins false).2.frameEscaped (stepInst st ins) rest := by
        rw [optInst_frameEscaped]
        exact hsrest
      have hrest := ih (optInst c ins false).2 (stepInst st ins) [] h1.2 hsrest'
      constructor
      · rw [execSeq_compactOpts_cons, h1.1, execSeq_cons]
        exact hrest.1
      · exact hrest.2
    | cons p ps =>
      simp only [zipPins, optBlockRaw]
      have h1 := optInst_sound (pin := p) hc hs1
      have hsrest' : SeqAliasSafe fl (optInst c ins p).2.frameEscaped (stepInst st ins) rest := by
        rw [optInst_frameEscaped]
        exact hsrest
      have hrest := ih (optInst c ins p).2 (stepInst st ins) ps h1.2 hsrest'
      constructor
      · rw [execSeq_compactOpts_cons, h1.1, execSeq_cons]
        exact hrest.1
      · exact hrest.2

/-- Exact architectural state equivalence for the top-level `runMachStlfPass`. -/
theorem runMachStlfPass_sound {fl : FrameLayout} (fmeta : FuncMeta) (st : MachState)
    (blk : List X64Inst) (pins : List Bool)
    (hrbp : st.gprs .rbp = fl.rbpVal)
    (hn : StateNormalized st)
    (hm : MemByteValid st.mem)
    (hsafe : SeqAliasSafe fl (!fmeta.nonEscapingFrame) st blk) :
    execSeq st (runMachStlfPass fmeta blk pins) = execSeq st blk := by
  unfold runMachStlfPass
  split
  · rfl
  · exact (optBlockRaw_sound (emptyCache (!fmeta.nonEscapingFrame)) st blk pins
      (emptyCache_consistent hrbp hn hm (!fmeta.nonEscapingFrame)) hsafe).1

/-- Exact RFLAGS preservation across the entire post-schedule STLF & spill-reload pass. -/
theorem runMachStlfPass_preserves_flags {fl : FrameLayout} (fmeta : FuncMeta) (st : MachState)
    (blk : List X64Inst) (pins : List Bool)
    (hrbp : st.gprs .rbp = fl.rbpVal)
    (hn : StateNormalized st)
    (hm : MemByteValid st.mem)
    (hsafe : SeqAliasSafe fl (!fmeta.nonEscapingFrame) st blk) :
    (execSeq st (runMachStlfPass fmeta blk pins)).flags = (execSeq st blk).flags := by
  rw [runMachStlfPass_sound fmeta st blk pins hrbp hn hm hsafe]

/-- Exact CFG conditional-branch (`jccRel`) target invariance. -/
theorem runMachStlfPass_preserves_jcc {fl : FrameLayout} (fmeta : FuncMeta) (st : MachState)
    (blk : List X64Inst) (pins : List Bool) (cc : CondCode) (target fall : Nat)
    (hrbp : st.gprs .rbp = fl.rbpVal)
    (hn : StateNormalized st)
    (hm : MemByteValid st.mem)
    (hsafe : SeqAliasSafe fl (!fmeta.nonEscapingFrame) st blk) :
    cfgNextPc (execSeq st (runMachStlfPass fmeta blk pins)) cc target fall =
      cfgNextPc (execSeq st blk) cc target fall := by
  unfold cfgNextPc
  rw [runMachStlfPass_preserves_flags fmeta st blk pins hrbp hn hm hsafe]

/-- Exact Perceus RC-balance conservation: `rcMap`, `rcEvents`, and `netRcDelta` are
    identically preserved across STLF and `[rbp - off]` spill-reload elimination. -/
theorem runMachStlfPass_preserves_rc_balance {fl : FrameLayout} (fmeta : FuncMeta) (st : MachState)
    (blk : List X64Inst) (pins : List Bool)
    (hrbp : st.gprs .rbp = fl.rbpVal)
    (hn : StateNormalized st)
    (hm : MemByteValid st.mem)
    (hsafe : SeqAliasSafe fl (!fmeta.nonEscapingFrame) st blk) :
    (execSeq st (runMachStlfPass fmeta blk pins)).rcMap = (execSeq st blk).rcMap ∧
    (execSeq st (runMachStlfPass fmeta blk pins)).rcEvents = (execSeq st blk).rcEvents ∧
    netRcDelta (execSeq st (runMachStlfPass fmeta blk pins)).rcEvents =
      netRcDelta (execSeq st blk).rcEvents := by
  have heq := runMachStlfPass_sound fmeta st blk pins hrbp hn hm hsafe
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    Part 5: Encoding Lengths, Relocation Offset Invariance & Branch Remapping
    ============================================================================ -/

/-- Exact x86-64 machine-code byte length of each instruction (matching `encode.zed`). -/
def instByteLen : X64Inst → Nat
  | .nop                => 1
  | .movRR _ _          => 3
  | .movImm _ _         => 7
  | .movsdRR _ _        => 4
  | .xor32RR _ _        => 2
  | .addRR _ _          => 3
  | .cmpRR _ _          => 3
  | .testRR _ _         => 3
  | .loadMem _ _ _ _    => 4
  | .storeMem _ _ _ _   => 4
  | .storeZeroMem _ _   => 8
  | .movsdLoad _ _ _    => 5
  | .movsdStore _ _ _   => 5
  | .leaFrame _ _       => 4
  | .rcInc _            => 5
  | .rcDec _            => 5
  | .callRel _          => 5
  | .jccRel _ _         => 6
  | .jmpRel _           => 5
  | .cryptoBarrier      => 3
  | .ret                => 1

theorem instByteLen_pos (ins : X64Inst) : instByteLen ins > 0 := by
  cases ins <;> simp [instByteLen]

/-- Encoded byte length of an `Option X64Inst` (`none` = 0 bytes emitted). -/
def optInstByteLen : Option X64Inst → Nat
  | none     => 0
  | some ins => instByteLen ins

/-- Byte offset (PC) of instruction index `k` in an original instruction stream. -/
def oldPc (blk : List X64Inst) (k : Nat) : Nat :=
  ((blk.take k).map instByteLen).foldl (· + ·) 0

/-- Byte offset (PC) of original instruction index `k` in the rewritten option stream. -/
def newPc (raw : List (Option X64Inst)) (k : Nat) : Nat :=
  ((raw.take k).map optInstByteLen).foldl (· + ·) 0

/-- Total encoded byte size of an original instruction stream. -/
def totalOldBytes (blk : List X64Inst) : Nat :=
  (blk.map instByteLen).foldl (· + ·) 0

/-- Total encoded byte size of a rewritten option stream. -/
def totalNewBytes (raw : List (Option X64Inst)) : Nat :=
  (raw.map optInstByteLen).foldl (· + ·) 0

/-- Relocation record referencing instruction index `instIdx` with intra-instruction byte delta
    `inInstDelta` (e.g., `1` for 5-byte `call rel32`, `2` for 6-byte `jcc rel32`). -/
structure Reloc where
  instIdx     : Nat
  inInstDelta : Nat
  symId       : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a relocation against `blk`: instruction exists and 4-byte reloc field
    fits strictly inside that instruction's encoded bytes. -/
def ValidReloc (blk : List X64Inst) (r : Reloc) : Prop :=
  ∃ ins, blk[r.instIdx]? = some ins ∧ r.inInstDelta + 4 ≤ instByteLen ins

/-- Pinning invariant: every instruction carrying a relocation has `pins[r.instIdx]? = some true`. -/
def PinsCoverRelocs (pins : List Bool) (relocs : List Reloc) : Prop :=
  ∀ r ∈ relocs, pins[r.instIdx]? = some true

/-- Original byte offset of relocation `r` in `blk`. -/
def oldRelocOff (blk : List X64Inst) (r : Reloc) : Nat :=
  oldPc blk r.instIdx + r.inInstDelta

/-- Remapped byte offset of relocation `r` in `raw` (mirroring `peep_reencode_and_remap`). -/
def newRelocOff (raw : List (Option X64Inst)) (r : Reloc) : Nat :=
  newPc raw r.instIdx + r.inInstDelta

/-- Every single rewrite/elimination performed by `optInst` is strictly non-expanding (`≤`). -/
theorem optInst_non_expanding (c : EbbCache) (ins : X64Inst) (pin : Bool) :
    optInstByteLen (optInst c ins pin).1 ≤ instByteLen ins := by
  unfold optInst
  split
  · exact Nat.le_refl _
  · cases ins <;> try exact Nat.le_refl _
    · -- loadMem (4B) -> none (0B) or movRR (3B) or loadMem (4B)
      dsimp only
      split
      · split
        · simp [optInstByteLen]
        · cases findGprSlot c _ <;> simp [optInstByteLen, instByteLen]
      · split
        · cases lookupStlf c.stlf _ _ 8 with
          | none => exact Nat.le_refl _
          | some _ => dsimp only; split <;> simp [optInstByteLen, instByteLen]
        · exact Nat.le_refl _
    · -- storeMem (4B) -> none (0B) or storeMem (4B)
      dsimp only
      split
      · split <;> simp [optInstByteLen, instByteLen]
      · exact Nat.le_refl _
    · -- movsdLoad (5B) -> none (0B) or movsdRR (4B) or movsdLoad (5B)
      dsimp only
      split
      · split
        · simp [optInstByteLen]
        · cases findXmmSlot c _ <;> simp [optInstByteLen, instByteLen]
      · exact Nat.le_refl _
    · -- movsdStore (5B) -> none (0B) or movsdStore (5B)
      dsimp only
      split
      · split <;> simp [optInstByteLen, instByteLen]
      · exact Nat.le_refl _

/-- Helper: `foldl (· + ·) acc l = acc + foldl (· + ·) 0 l`. -/
theorem foldl_add_shift (l : List Nat) (acc : Nat) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x), ih x, Nat.add_assoc]

/-- Helper: `foldl (· + ·)` distributes over `++`. -/
theorem foldl_add_append (xs ys : List Nat) :
    (xs ++ ys).foldl (· + ·) 0 = xs.foldl (· + ·) 0 + ys.foldl (· + ·) 0 := by
  rw [List.foldl_append, foldl_add_shift]

/-- Length preservation of `optBlockRaw`. -/
theorem optBlockRaw_length (c : EbbCache) (blk : List X64Inst) (pins : List Bool) :
    (optBlockRaw c (zipPins blk pins)).1.length = blk.length := by
  induction blk generalizing c pins with
  | nil => cases pins <;> rfl
  | cons i is ih =>
    cases pins with
    | nil => simp [zipPins, optBlockRaw, ih]
    | cons p ps => simp [zipPins, optBlockRaw, ih]

theorem runMachStlfRaw_length (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool) :
    (runMachStlfRaw fmeta blk pins).length = blk.length := by
  unfold runMachStlfRaw
  split
  · simp
  · exact optBlockRaw_length _ blk pins

/-- Pinned instructions are preserved verbatim at their exact original index. -/
theorem optBlockRaw_pinned_verbatim (c : EbbCache) (blk : List X64Inst) (pins : List Bool)
    (k : Nat) (ins : X64Inst)
    (hblk : blk[k]? = some ins)
    (hpin : pins[k]? = some true) :
    (optBlockRaw c (zipPins blk pins)).1[k]? = some (some ins) := by
  induction blk generalizing c pins k with
  | nil => simp at hblk
  | cons i is ih =>
    cases pins with
    | nil => simp at hpin
    | cons p ps =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hblk hpin
        subst hblk; subst hpin
        simp [zipPins, optBlockRaw, optInst]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hblk hpin
        simp only [zipPins, optBlockRaw, List.getElem?_cons_succ]
        exact ih (optInst c i p).2 ps k' hblk hpin

theorem runMachStlfRaw_pinned_verbatim (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool)
    (k : Nat) (ins : X64Inst)
    (hblk : blk[k]? = some ins)
    (hpin : pins[k]? = some true) :
    (runMachStlfRaw fmeta blk pins)[k]? = some (some ins) := by
  unfold runMachStlfRaw
  split
  · simp [hblk]
  · exact optBlockRaw_pinned_verbatim _ blk pins k ins hblk hpin

/-- Pointwise non-expansion of `runMachStlfRaw` relative to `blk`. -/
theorem optBlockRaw_pointwise_le (c : EbbCache) (blk : List X64Inst) (pins : List Bool)
    (k : Nat) (ins : X64Inst) (o : Option X64Inst)
    (hblk : blk[k]? = some ins)
    (hraw : (optBlockRaw c (zipPins blk pins)).1[k]? = some o) :
    optInstByteLen o ≤ instByteLen ins := by
  induction blk generalizing c pins k with
  | nil => simp at hblk
  | cons i is ih =>
    cases pins with
    | nil =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hblk
        simp only [zipPins, optBlockRaw, List.getElem?_cons_zero, Option.some.injEq] at hraw
        subst hblk; subst hraw
        exact optInst_non_expanding c i false
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hblk
        simp only [zipPins, optBlockRaw, List.getElem?_cons_succ] at hraw
        exact ih (optInst c i false).2 [] k' hblk hraw
    | cons p ps =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hblk
        simp only [zipPins, optBlockRaw, List.getElem?_cons_zero, Option.some.injEq] at hraw
        subst hblk; subst hraw
        exact optInst_non_expanding c i p
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hblk
        simp only [zipPins, optBlockRaw, List.getElem?_cons_succ] at hraw
        exact ih (optInst c i p).2 ps k' hblk hraw

theorem runMachStlfRaw_pointwise_le (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool)
    (k : Nat) (ins : X64Inst) (o : Option X64Inst)
    (hblk : blk[k]? = some ins)
    (hraw : (runMachStlfRaw fmeta blk pins)[k]? = some o) :
    optInstByteLen o ≤ instByteLen ins := by
  unfold runMachStlfRaw at hraw
  split at hraw
  · simp [hblk] at hraw
    subst hraw
    exact Nat.le_refl _
  · exact optBlockRaw_pointwise_le _ blk pins k ins o hblk hraw

/-- Helper: `newPc` decomposes at `k` when `k < raw.length`. -/
theorem newPc_succ {raw : List (Option X64Inst)} {k : Nat} {o : Option X64Inst}
    (hk : raw[k]? = some o) :
    newPc raw (k + 1) = newPc raw k + optInstByteLen o := by
  unfold newPc
  have htake : raw.take (k + 1) = raw.take k ++ [o] := by rw [List.take_add_one, hk]; rfl
  rw [htake, List.map_append, foldl_add_append]
  simp

theorem newPc_le_total (raw : List (Option X64Inst)) (k : Nat) :
    newPc raw k ≤ totalNewBytes raw := by
  have hsplit : totalNewBytes raw = newPc raw k + ((raw.drop k).map optInstByteLen).foldl (· + ·) 0 := by
    unfold totalNewBytes newPc
    rw [← foldl_add_append, ← List.map_append, List.take_append_drop]
  omega

theorem newPc_mono (raw : List (Option X64Inst)) {k1 k2 : Nat} (hle : k1 ≤ k2) :
    newPc raw k1 ≤ newPc raw k2 := by
  unfold newPc
  have htake : raw.take k1 = (raw.take k2).take k1 := by
    rw [List.take_take, Nat.min_eq_left hle]
  have hsplit : ((raw.take k2).map optInstByteLen).foldl (· + ·) 0 =
      (((raw.take k2).take k1).map optInstByteLen).foldl (· + ·) 0 +
      (((raw.take k2).drop k1).map optInstByteLen).foldl (· + ·) 0 := by
    rw [← foldl_add_append, ← List.map_append, List.take_append_drop]
  rw [htake]
  omega

/-- Helper: sum monotonicity for `optBlockRaw` prefixes. -/
theorem newPc_le_oldPc_aux (blk : List X64Inst) (raw : List (Option X64Inst))
    (hlen : raw.length = blk.length)
    (hpt : ∀ (j : Nat) ins o, blk[j]? = some ins → raw[j]? = some o →
             optInstByteLen o ≤ instByteLen ins) :
    ∀ k, newPc raw k ≤ oldPc blk k := by
  intro k
  induction k with
  | zero => simp [newPc, oldPc]
  | succ k' ih =>
    by_cases hlt : k' < blk.length
    · have hlt_r : k' < raw.length := by omega
      have hb : blk[k']? = some blk[k'] := List.getElem?_eq_getElem hlt
      have hr : raw[k']? = some raw[k'] := List.getElem?_eq_getElem hlt_r
      have hle_k := hpt k' blk[k'] raw[k'] hb hr
      have hnew : newPc raw (k' + 1) = newPc raw k' + optInstByteLen raw[k'] := newPc_succ hr
      have hold : oldPc blk (k' + 1) = oldPc blk k' + instByteLen blk[k'] := by
        unfold oldPc
        have htake : blk.take (k' + 1) = blk.take k' ++ [blk[k']] := by rw [List.take_add_one, hb]; rfl
        rw [htake, List.map_append, foldl_add_append]
        simp
      omega
    · have hge_b : blk.length ≤ k' := by omega
      have hge_r : raw.length ≤ k' := by omega
      have hnew : newPc raw (k' + 1) = newPc raw k' := by
        unfold newPc
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge_r]
      have hold : oldPc blk (k' + 1) = oldPc blk k' := by
        unfold oldPc
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge_b]
      omega

/-- Code-size monotonicity: every PC and total byte length is non-expanding under `runMachStlfRaw`. -/
theorem reloc_code_size_monotone (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool) (k : Nat) :
    newPc (runMachStlfRaw fmeta blk pins) k ≤ oldPc blk k :=
  newPc_le_oldPc_aux blk (runMachStlfRaw fmeta blk pins)
    (runMachStlfRaw_length fmeta blk pins)
    (fun j ins o hb hr => runMachStlfRaw_pointwise_le fmeta blk pins j ins o hb hr)
    k

theorem total_bytes_monotone (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool) :
    totalNewBytes (runMachStlfRaw fmeta blk pins) ≤ totalOldBytes blk := by
  have h := reloc_code_size_monotone fmeta blk pins blk.length
  unfold newPc oldPc at h
  rw [List.take_of_length_le (by rw [runMachStlfRaw_length]; exact Nat.le_refl _),
      List.take_of_length_le (Nat.le_refl _)] at h
  exact h

/-- Relocation offset invariance Theorem 1:
    For any valid relocation `r` covered by `pins`:
    (a) its owning instruction is preserved verbatim,
    (b) its intra-instruction delta `inInstDelta` is exactly preserved,
    (c) the 4-byte relocation patch window `[newRelocOff, newRelocOff + 4)` stays strictly
        within `[0, totalNewBytes]`, and
    (d) `newRelocOff ≤ oldRelocOff`. -/
theorem reloc_in_inst_offset_invariant (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool)
    (relocs : List Reloc) (r : Reloc)
    (hmem : r ∈ relocs)
    (hvalid : ValidReloc blk r)
    (hpins : PinsCoverRelocs pins relocs) :
    let raw := runMachStlfRaw fmeta blk pins
    (∃ ins, blk[r.instIdx]? = some ins ∧ raw[r.instIdx]? = some (some ins)) ∧
    newRelocOff raw r - newPc raw r.instIdx = r.inInstDelta ∧
    newRelocOff raw r + 4 ≤ totalNewBytes raw ∧
    newRelocOff raw r ≤ oldRelocOff blk r := by
  rcases hvalid with ⟨ins, hblk, hdelta⟩
  have hpin : pins[r.instIdx]? = some true := hpins r hmem
  have hraw : (runMachStlfRaw fmeta blk pins)[r.instIdx]? = some (some ins) :=
    runMachStlfRaw_pinned_verbatim fmeta blk pins r.instIdx ins hblk hpin
  have hstep : newPc (runMachStlfRaw fmeta blk pins) (r.instIdx + 1) =
      newPc (runMachStlfRaw fmeta blk pins) r.instIdx + instByteLen ins := by
    simpa [optInstByteLen] using newPc_succ hraw
  have hle_tot : newPc (runMachStlfRaw fmeta blk pins) (r.instIdx + 1) ≤
      totalNewBytes (runMachStlfRaw fmeta blk pins) :=
    newPc_le_total _ (r.instIdx + 1)
  have hle_old : newPc (runMachStlfRaw fmeta blk pins) r.instIdx ≤ oldPc blk r.instIdx :=
    reloc_code_size_monotone fmeta blk pins r.instIdx
  refine ⟨⟨ins, hblk, hraw⟩, ?_, ?_, ?_⟩
  · unfold newRelocOff; omega
  · unfold newRelocOff; omega
  · unfold newRelocOff oldRelocOff; omega

/-- Relocation offset invariance Theorem 2:
    Strict ordering of relocations on distinct instructions is preserved after remapping. -/
theorem reloc_strictly_monotonic (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool)
    (relocs : List Reloc) (r1 r2 : Reloc)
    (hm1 : r1 ∈ relocs) (hm2 : r2 ∈ relocs)
    (hv1 : ValidReloc blk r1) (_hv2 : ValidReloc blk r2)
    (hpins : PinsCoverRelocs pins relocs)
    (hlt : r1.instIdx < r2.instIdx) :
    newRelocOff (runMachStlfRaw fmeta blk pins) r1 + 4 ≤
      newRelocOff (runMachStlfRaw fmeta blk pins) r2 := by
  rcases hv1 with ⟨ins1, hblk1, hdelta1⟩
  have hpin1 : pins[r1.instIdx]? = some true := hpins r1 hm1
  have hraw1 : (runMachStlfRaw fmeta blk pins)[r1.instIdx]? = some (some ins1) :=
    runMachStlfRaw_pinned_verbatim fmeta blk pins r1.instIdx ins1 hblk1 hpin1
  have hstep1 : newPc (runMachStlfRaw fmeta blk pins) (r1.instIdx + 1) =
      newPc (runMachStlfRaw fmeta blk pins) r1.instIdx + instByteLen ins1 := by
    simpa [optInstByteLen] using newPc_succ hraw1
  have hmono : newPc (runMachStlfRaw fmeta blk pins) (r1.instIdx + 1) ≤
      newPc (runMachStlfRaw fmeta blk pins) r2.instIdx :=
    newPc_mono _ hlt
  have _ := hm2
  unfold newRelocOff
  omega

/-- Re-patched intra-function branch displacement `newDisp = newPc raw tgt - newPc raw (brIdx + 1)`
    computes the exact target byte offset `newPc raw tgt` from the post-branch PC. -/
theorem inline_branch_disp_repatch_exact (raw : List (Option X64Inst)) (brIdx tgtIdx : Nat) :
    let nextPc : Int := (newPc raw (brIdx + 1) : Int)
    let disp   : Int := (newPc raw tgtIdx : Int) - nextPc
    nextPc + disp = (newPc raw tgtIdx : Int) := by
  dsimp only
  omega

/-! ============================================================================
    Part 6: `@cryptosafe` Constant-Time Bypass & Microarchitectural Timing Invariance
    ============================================================================ -/

/-- Microarchitectural opcode-class timing signature (distinguishes memory accesses,
    ALU ops, moves, calls, branches, and barriers). -/
def instTimingTag : X64Inst → Nat
  | .nop                => 0
  | .movRR _ _          => 1
  | .movImm _ _         => 2
  | .movsdRR _ _        => 3
  | .xor32RR _ _        => 4
  | .addRR _ _          => 5
  | .cmpRR _ _          => 6
  | .testRR _ _         => 7
  | .loadMem _ _ _ _    => 10
  | .storeMem _ _ _ _   => 11
  | .storeZeroMem _ _   => 12
  | .movsdLoad _ _ _    => 13
  | .movsdStore _ _ _   => 14
  | .leaFrame _ _       => 15
  | .rcInc _            => 20
  | .rcDec _            => 21
  | .callRel _          => 30
  | .jccRel _ _         => 31
  | .jmpRel _           => 32
  | .cryptoBarrier      => 40
  | .ret                => 50

/-- Constant-time microarchitectural instruction-timing trace of a block. -/
def execTimingTrace (blk : List X64Inst) : List Nat :=
  blk.map instTimingTag

/-- Count of memory-access instructions in a block (cache/STLF side-channel surface). -/
def memAccessCount (blk : List X64Inst) : Nat :=
  (blk.filter (fun ins =>
    match ins with
    | .loadMem _ _ _ _ | .storeMem _ _ _ _ | .storeZeroMem _ _
    | .movsdLoad _ _ _ | .movsdStore _ _ _ => true
    | _ => false)).length

/-- `@cryptosafe` bypass Theorem 1: exact instruction-stream identity. -/
theorem cryptosafe_bypass_exact_identity (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool)
    (hcs : fmeta.cryptosafe = true) :
    runMachStlfPass fmeta blk pins = blk := by
  unfold runMachStlfPass
  simp [hcs]

/-- `@cryptosafe` bypass Theorem 2: microarchitectural timing trace is preserved identically. -/
theorem cryptosafe_preserves_timing_trace (fmeta : FuncMeta) (blk : List X64Inst) (pins : List Bool)
    (hcs : fmeta.cryptosafe = true) :
    execTimingTrace (runMachStlfPass fmeta blk pins) = execTimingTrace blk := by
  rw [cryptosafe_bypass_exact_identity fmeta blk pins hcs]

/-- `@cryptosafe` bypass Theorem 3: exact memory-access count is preserved identically. -/
theorem cryptosafe_preserves_mem_access_count (fmeta : FuncMeta) (blk : List X64Inst)
    (pins : List Bool) (hcs : fmeta.cryptosafe = true) :
    memAccessCount (runMachStlfPass fmeta blk pins) = memAccessCount blk := by
  rw [cryptosafe_bypass_exact_identity fmeta blk pins hcs]

/-- `@cryptosafe` bypass Theorem 4: zero byte-offset or relocation drift. -/
theorem cryptosafe_preserves_reloc_offsets_exactly (fmeta : FuncMeta) (blk : List X64Inst)
    (pins : List Bool) (r : Reloc) (hcs : fmeta.cryptosafe = true) :
    newRelocOff (runMachStlfRaw fmeta blk pins) r = oldRelocOff blk r := by
  unfold newRelocOff oldRelocOff newPc oldPc runMachStlfRaw
  simp only [hcs, ↓reduceIte]
  rw [← List.map_take, List.map_map]
  have hcomp : (optInstByteLen ∘ some) = instByteLen := by funext x; rfl
  rw [hcomp]

/-! ============================================================================
    Part 7: End-to-End Master Soundness Theorem
    ============================================================================ -/

/-- Master Soundness Theorem for Post-Schedule x86-64 Machine-Level STLF and
    Redundant `[rbp - off]` Spill-Reload Elimination:
    For any post-schedule instruction block `blk`, function metadata `fmeta`, valid relocation
    table `relocs` covered by `pins`, and normalized initial state `st` satisfying
    non-escaping frame alias safety:
      1. Exact architectural state equivalence (GPRs, XMMs, RFLAGS, Memory, Trace)
      2. Exact RFLAGS and `jccRel` branch-decision preservation
      3. Exact Perceus RC-balance conservation (`rcMap`, `rcEvents`, `netRcDelta`)
      4. Relocation offset invariance (verbatim pinned instructions, exact `inInstDelta`,
         in-bounds 4-byte patch window, and non-expanding total code size)
      5. `@cryptosafe` verbatim bypass (zero instruction/timing/relocation perturbation). -/
theorem stlf_mach_reload_forward_master_sound
    {fl : FrameLayout} (fmeta : FuncMeta) (st : MachState)
    (blk : List X64Inst) (pins : List Bool) (relocs : List Reloc)
    (hrbp : st.gprs .rbp = fl.rbpVal)
    (hn : StateNormalized st)
    (hm : MemByteValid st.mem)
    (hsafe : SeqAliasSafe fl (!fmeta.nonEscapingFrame) st blk)
    (hrelocs : ∀ r ∈ relocs, ValidReloc blk r)
    (hpins : PinsCoverRelocs pins relocs) :
    let optBlk := runMachStlfPass fmeta blk pins
    let raw    := runMachStlfRaw fmeta blk pins
    execSeq st optBlk = execSeq st blk ∧
    (execSeq st optBlk).flags = (execSeq st blk).flags ∧
    (execSeq st optBlk).rcMap = (execSeq st blk).rcMap ∧
    (execSeq st optBlk).rcEvents = (execSeq st blk).rcEvents ∧
    netRcDelta (execSeq st optBlk).rcEvents = netRcDelta (execSeq st blk).rcEvents ∧
    totalNewBytes raw ≤ totalOldBytes blk ∧
    (∀ r ∈ relocs,
      newRelocOff raw r - newPc raw r.instIdx = r.inInstDelta ∧
      newRelocOff raw r + 4 ≤ totalNewBytes raw ∧
      newRelocOff raw r ≤ oldRelocOff blk r) ∧
    (fmeta.cryptosafe = true →
      optBlk = blk ∧ execTimingTrace optBlk = execTimingTrace blk) := by
  have hstate := runMachStlfPass_sound fmeta st blk pins hrbp hn hm hsafe
  have hrc := runMachStlfPass_preserves_rc_balance fmeta st blk pins hrbp hn hm hsafe
  refine ⟨hstate, by rw [hstate], hrc.1, hrc.2.1, hrc.2.2,
    total_bytes_monotone fmeta blk pins, ?_, ?_⟩
  · intro r hr
    have hinv := reloc_in_inst_offset_invariant fmeta blk pins relocs r hr (hrelocs r hr) hpins
    exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩
  · intro hcs
    exact ⟨cryptosafe_bypass_exact_identity fmeta blk pins hcs,
           cryptosafe_preserves_timing_trace fmeta blk pins hcs⟩

/-! ============================================================================
    Part 8: Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper initial state for concrete kernel-checked counterexamples and positive witnesses. -/
def baseTestState : MachState :=
  { gprs := fun r => match r with
      | .rbp => 4096
      | .rsp => 4032
      | .rax => 111
      | .rbx => 222
      | .rcx => 333
      | .rdx => 444
      | _    => 0
    xmms := fun x => match x with
      | .xmm0 => 1001
      | .xmm1 => 2002
      | _     => 0
    flags := { zf := false, sf := false, cf := false, of := false }
    mem := fun _ => 0
    rcMap := fun p => if p = 111 then 2 else 0
    rcEvents := []
    trace := [] }

/-- Negative Control 1 (Escaping Frame Alias Safety):
    If the stack frame escapes via `lea rdi, [rbp - 8]` and a store `mov [rdi], rbx` mutates
    the slot through `rdi`, an unsound optimizer that ignores frame escape and forwards
    `mov rax, [rbp - 8]` -> `mov rax, rcx` (or eliminates it) returns stale `111` instead of `222`! -/
theorem neg_ctrl_escaping_frame_alias_unsound :
    let orig : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .leaFrame .rdi (-8),
        .storeMem .rdi .rbx 0 8,
        .loadMem .rcx .rbp (-8) 8 ]
    let unsoundOpt : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .leaFrame .rdi (-8),
        .storeMem .rdi .rbx 0 8,
        .movRR .rcx .rax ]
    (execSeq baseTestState unsoundOpt).gprs .rcx ≠
      (execSeq baseTestState orig).gprs .rcx := by
  decide

/-- Negative Control 2 (RFLAGS Preservation):
    If an unsound peephole replaces a zero-store-to-load reload `mov rax, [rbp - 8]` with
    `xor eax, eax` while `RFLAGS` is live across `cmp rcx, rdx` -> `jcc .je`, `xor32RR`
    clobbers `ZF` from `false` (`333 ≠ 444`) to `true`, flipping the branch target! -/
theorem neg_ctrl_xor32_clobbers_rflags_unsound :
    let orig : List X64Inst :=
      [ .storeZeroMem .rbp (-8),
        .cmpRR .rcx .rdx,
        .loadMem .rax .rbp (-8) 8 ]
    let unsoundOpt : List X64Inst :=
      [ .storeZeroMem .rbp (-8),
        .cmpRR .rcx .rdx,
        .xor32RR .rax .rax ]
    cfgNextPc (execSeq baseTestState unsoundOpt) .je 10 20 ≠
      cfgNextPc (execSeq baseTestState orig) .je 10 20 := by
  decide

/-- Negative Control 3 (Partial-Width Byte-Range Overlap Invalidation):
    Storing 8 bytes (`rax = 111`) at `[rbp - 16]`, then overwriting 1 byte (`rbx = 222`) at
    `[rbp - 15]` (overlapping bytes `[rbp - 15, rbp - 14)`), then unsoundly forwarding the
    8-byte load `[rbp - 16]` -> `mov rcx, rax` returns `111` instead of `111 + 256 * 222`! -/
theorem neg_ctrl_partial_width_overlap_unsound :
    let orig : List X64Inst :=
      [ .storeMem .rbp .rax (-16) 8,
        .storeMem .rbp .rbx (-15) 1,
        .loadMem .rcx .rbp (-16) 8 ]
    let unsoundOpt : List X64Inst :=
      [ .storeMem .rbp .rax (-16) 8,
        .storeMem .rbp .rbx (-15) 1,
        .movRR .rcx .rax ]
    (execSeq baseTestState unsoundOpt).gprs .rcx ≠
      (execSeq baseTestState orig).gprs .rcx := by
  decide

/-- Negative Control 4 (Relocation Pinning & Remapping):
    Eliminating a 4-byte redundant reload before a `callRel` shifts the `callRel` from byte
    offset 8 to byte offset 4. Using the unremapped old relocation offset (`9`) instead of
    the remapped offset (`5`) disagrees with the true relocation site and even exceeds the
    new total code size (`9 + 4 > 9`)! -/
theorem neg_ctrl_unremapped_reloc_drift_unsound :
    let blk : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .loadMem .rax .rbp (-8) 8,
        .callRel 7 ]
    let pins : List Bool := [false, false, true]
    let fmeta : FuncMeta := { cryptosafe := false, nonEscapingFrame := true }
    let r : Reloc := { instIdx := 2, inInstDelta := 1, symId := 7 }
    let raw := runMachStlfRaw fmeta blk pins
    oldRelocOff blk r ≠ newRelocOff raw r ∧
    ¬ (oldRelocOff blk r + 4 ≤ totalNewBytes raw) := by
  decide

/-- Negative Control 5 (`@cryptosafe` Bypass Necessity):
    Running the optimizer without the `@cryptosafe` bypass on a constant-time block alters
    both the instruction count and the microarchitectural timing trace! -/
theorem neg_ctrl_dropping_cryptosafe_changes_timing_trace :
    let blk : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .loadMem .rax .rbp (-8) 8 ]
    let pins : List Bool := [false, false]
    let unsafeMeta : FuncMeta := { cryptosafe := false, nonEscapingFrame := true }
    execTimingTrace (runMachStlfPass unsafeMeta blk pins) ≠ execTimingTrace blk := by
  decide

/-- Negative Control 6 (`callRel` Barrier Invalidation):
    Unsoundly forwarding caller-saved `rax` across a `callRel` that clobbers `rax` loads the
    clobbered return value instead of the spilled `[rbp - 8]` value (`111`)! -/
theorem neg_ctrl_call_clobber_no_barrier_unsound :
    let orig : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .callRel 3,
        .loadMem .rcx .rbp (-8) 8 ]
    let unsoundOpt : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .callRel 3,
        .movRR .rcx .rax ]
    (execSeq baseTestState unsoundOpt).gprs .rcx ≠
      (execSeq baseTestState orig).gprs .rcx := by
  decide

/-- Negative Control 7 (`rbp` Redefinition Invalidation):
    Modifying `rbp` (`add rbp, rbx`) shifts the frame pointer to a new stack frame where
    `[rbp - 8]` holds `0`, not `111`. Unsoundly forwarding across `add rbp, rbx` returns
    stale `111` instead of `0`! -/
theorem neg_ctrl_rbp_redef_no_invalidate_unsound :
    let orig : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .addRR .rbp .rbx,
        .loadMem .rcx .rbp (-8) 8 ]
    let unsoundOpt : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .addRR .rbp .rbx,
        .movRR .rcx .rax ]
    (execSeq baseTestState unsoundOpt).gprs .rcx ≠
      (execSeq baseTestState orig).gprs .rcx := by
  decide

/-- Negative Control 8 (Perceus RC-Balance Conservation):
    Unsoundly dropping an `rcDec` instruction breaks Perceus RC-balance conservation
    (`netRcDelta` and `rcMap 111` both diverge)! -/
theorem neg_ctrl_rc_elision_breaks_rc_balance :
    let orig : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .rcInc .rax,
        .rcDec .rax,
        .loadMem .rax .rbp (-8) 8 ]
    let unsoundOpt : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .rcInc .rax,
        .loadMem .rax .rbp (-8) 8 ]
    netRcDelta (execSeq baseTestState unsoundOpt).rcEvents ≠
      netRcDelta (execSeq baseTestState orig).rcEvents ∧
    (execSeq baseTestState unsoundOpt).rcMap 111 ≠
      (execSeq baseTestState orig).rcMap 111 := by
  decide

/-! ============================================================================
    Part 9: Executable Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Positive Witness 1: Redundant `[rbp - 8]` self-reload eliminated, cross-register reload
    forwarded to `movRR`, XMM `movsdLoad` forwarded to `movsdRR`, RFLAGS preserved across
    `cmpRR`, Perceus `rcInc`/`rcDec` conserved, and `callRel` relocation remapped cleanly! -/
theorem witness_full_pipeline_forward_and_reloc :
    let blk : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .movsdStore .rbp .xmm0 (-16),
        .rcInc .rax,
        .cmpRR .rcx .rdx,
        .loadMem .rax .rbp (-8) 8,    -- eliminated (0B)
        .loadMem .rbx .rbp (-8) 8,    -- forwarded to movRR rbx, rax (3B)
        .movsdLoad .xmm1 .rbp (-16),  -- forwarded to movsdRR xmm1, xmm0 (4B)
        .rcDec .rax,
        .callRel 42 ]                 -- pinned relocation
    let pins : List Bool := [false, false, false, false, false, false, false, false, true]
    let fmeta : FuncMeta := { cryptosafe := false, nonEscapingFrame := true }
    let r : Reloc := { instIdx := 8, inInstDelta := 1, symId := 42 }
    let opt := runMachStlfPass fmeta blk pins
    let raw := runMachStlfRaw fmeta blk pins
    opt = [ .storeMem .rbp .rax (-8) 8,
            .movsdStore .rbp .xmm0 (-16),
            .rcInc .rax,
            .cmpRR .rcx .rdx,
            .movRR .rbx .rax,
            .movsdRR .xmm1 .xmm0,
            .rcDec .rax,
            .callRel 42 ] ∧
    (execSeq baseTestState opt).gprs .rbx = (execSeq baseTestState blk).gprs .rbx ∧
    (execSeq baseTestState opt).xmms .xmm1 = (execSeq baseTestState blk).xmms .xmm1 ∧
    (execSeq baseTestState opt).flags = (execSeq baseTestState blk).flags ∧
    netRcDelta (execSeq baseTestState opt).rcEvents = 0 ∧
    totalNewBytes raw < totalOldBytes blk ∧
    newRelocOff raw r - newPc raw r.instIdx = 1 ∧
    newRelocOff raw r + 4 ≤ totalNewBytes raw := by
  decide

/-- Positive Witness 2: `@cryptosafe` block is preserved verbatim with identical timing trace
    and zero relocation offset shift. -/
theorem witness_cryptosafe_verbatim :
    let blk : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .loadMem .rax .rbp (-8) 8,
        .cryptoBarrier,
        .callRel 9 ]
    let pins : List Bool := [false, false, false, true]
    let fmeta : FuncMeta := { cryptosafe := true, nonEscapingFrame := true }
    let r : Reloc := { instIdx := 3, inInstDelta := 1, symId := 9 }
    runMachStlfPass fmeta blk pins = blk ∧
    execTimingTrace (runMachStlfPass fmeta blk pins) = execTimingTrace blk ∧
    newRelocOff (runMachStlfRaw fmeta blk pins) r = oldRelocOff blk r := by
  decide

/-- Positive Witness 3: Frame escape via `leaFrame` automatically disables `[rbp - off]`
    forwarding after the escape point, keeping the post-escape reload intact! -/
theorem witness_leaFrame_disables_unsafe_forward :
    let blk : List X64Inst :=
      [ .storeMem .rbp .rax (-8) 8,
        .leaFrame .rdi (-8),
        .storeMem .rdi .rbx 0 8,
        .loadMem .rcx .rbp (-8) 8 ]
    let pins : List Bool := [false, false, false, false]
    let fmeta : FuncMeta := { cryptosafe := false, nonEscapingFrame := true }
    runMachStlfPass fmeta blk pins = blk ∧
    (execSeq baseTestState (runMachStlfPass fmeta blk pins)).gprs .rcx = 222 := by
  decide

end ZedVerify.StlfMachReloadForwardSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs`)
    Every theorem depends solely on standard Lean core axioms (zero custom
    axioms, zero trust-compiler escape hatches).
    ============================================================================ -/

/--
info: 'ZedVerify.StlfMachReloadForwardSound.decodeLE_encodeLE' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.decodeLE_encodeLE

/--
info: 'ZedVerify.StlfMachReloadForwardSound.loadMemBytes_storeMemBytes_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.loadMemBytes_storeMemBytes_same

/--
info: 'ZedVerify.StlfMachReloadForwardSound.loadMemBytes_storeMemBytes_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.loadMemBytes_storeMemBytes_disjoint

/--
info: 'ZedVerify.StlfMachReloadForwardSound.cacheStep_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.cacheStep_consistent

/--
info: 'ZedVerify.StlfMachReloadForwardSound.optInst_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.optInst_sound

/--
info: 'ZedVerify.StlfMachReloadForwardSound.optBlockRaw_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.optBlockRaw_sound

/--
info: 'ZedVerify.StlfMachReloadForwardSound.runMachStlfPass_preserves_flags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.runMachStlfPass_preserves_flags

/--
info: 'ZedVerify.StlfMachReloadForwardSound.runMachStlfPass_preserves_rc_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.runMachStlfPass_preserves_rc_balance

/--
info: 'ZedVerify.StlfMachReloadForwardSound.reloc_in_inst_offset_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.reloc_in_inst_offset_invariant

/--
info: 'ZedVerify.StlfMachReloadForwardSound.reloc_strictly_monotonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.reloc_strictly_monotonic

/--
info: 'ZedVerify.StlfMachReloadForwardSound.cryptosafe_bypass_exact_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.cryptosafe_bypass_exact_identity

/--
info: 'ZedVerify.StlfMachReloadForwardSound.stlf_mach_reload_forward_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.stlf_mach_reload_forward_master_sound

/--
info: 'ZedVerify.StlfMachReloadForwardSound.neg_ctrl_escaping_frame_alias_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.neg_ctrl_escaping_frame_alias_unsound

/--
info: 'ZedVerify.StlfMachReloadForwardSound.neg_ctrl_xor32_clobbers_rflags_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.neg_ctrl_xor32_clobbers_rflags_unsound

/--
info: 'ZedVerify.StlfMachReloadForwardSound.neg_ctrl_unremapped_reloc_drift_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.neg_ctrl_unremapped_reloc_drift_unsound

/--
info: 'ZedVerify.StlfMachReloadForwardSound.witness_full_pipeline_forward_and_reloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfMachReloadForwardSound.witness_full_pipeline_forward_and_reloc
