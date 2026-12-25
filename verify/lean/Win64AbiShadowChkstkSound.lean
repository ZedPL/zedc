/-
  Zero-Trust Lean 4 Proofs: Win64 ABI Shadow Space, Callee-Save & `__chkstk` Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Win64AbiShadowChkstkSound.lean

  Formal zero-trust proofs covering the Windows x86-64 (Win64 PE/COFF) ABI lowering,
  frame synthesis, callee-saved register preservation, and `__chkstk` guard-page probing
  implemented in:
    - `zed/backend/abi/consts.zed` (`ABI_GEOM`, `X64_GPR`, `X64_XMM`, `X64_ARCH`)
    - `zed/backend/abi/spec.zed` (`mk_win64_x64`, `abi_needs_chkstk`, `abi_chkstk_arg_value`)
    - `zed/backend/abi/call_frame.zed` (`synth_x64_frame`, `build_x64_prologue`,
      `build_x64_alloc`, `build_x64_epilogue`)
    - `zed/backend/abi/inst_x64.zed` (`emit_win64_chkstk`)

  Three formal soundness pillars plus fail-closed negative-control counterexamples:

    Part 1 — Win64 ABI Register Constants, Bitmasks & Frame Sizing Geometry
      - `win64CalleeGprMask_iff` : exact equivalence with `0xF0E8` (`rbx, rbp, rsi, rdi, r12..r15`)
      - `win64CalleeVecMask_iff` : exact equivalence with `0xFFC0` (`xmm6..xmm15`)
      - `win64BaseOut_shadow_ge32` : non-leaf frames reserve at least 32 B shadow space
      - `win64SubRsp_alignment_invariant` : `((1 + k) * 8 + 8 + subRsp) % 16 = 0`

    Part 2 — 16-Byte Stack Alignment Preservation & 32-Byte Home/Shadow Space Isolation
      - `win64_prologue_call_align16` : `rsp % 16 = 0` after Win64 prologue from `call` entry
      - `win64_xmm_save_slot_align16` : every `movaps` XMM save/restore slot is 16-byte aligned
      - `win64_call_entry_and_return_align16` : 16-byte alignment across caller/callee lifecycle
      - `win64_shadow_space_disjoint_from_saves` : `[rsp, rsp + 32)` never overlaps XMM/GPR saves
      - Negative controls:
          * `neg_unaligned_win64_frame_violates_align16`
          * `neg_missing_shadow_space_clobbers_xmm6`

    Part 3 — Callee-Saved Register Preservation (`rbx, rbp, rdi, rsi, r12..r15, xmm6..xmm15`)
      - `win64_prologue_epilogue_preserves_callee_saved` : arbitrary body + shadow-space writes
      - `win64_full_callee_saved_abi_preservation` : explicit instantiation for all 8 GPRs + 10 XMMs
      - Negative control:
          * `neg_forward_pop_corrupts_win64_callee_saved`

    Part 4 — `__chkstk` Guard-Page Probing Invariant (`N ≥ 4096`)
      - `chkstk_preserves_rsp_and_regs` : `__chkstk` preserves `rsp`, `rbp`, `rax`, `r10`, `r11`, all regs
      - `chkstk_probes_before_rsp_adjust` : every probe occurs before `sub rsp, rax`
      - `chkstk_probe_pages_strictly_sequential` : descending by strictly 1 page (4096 B) per probe
      - `chkstk_touches_every_intervening_guard_page` : every page `p ∈ [page(rsp - N), page(rsp))`
        is strictly touched by `execWin64Chkstk`
      - `chkstk_guard_stack_commit_sound` : Windows guard-page state machine never faults and
        commits through `page(rsp - N)` before `rsp` is lowered
      - `win64_large_frame_prologue_sound` : end-to-end Win64 large-frame soundness
      - Negative controls:
          * `neg_skip_page_8192_faults_guard_page`
          * `neg_sub_rsp_without_chkstk_uncommitted`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Win64AbiShadowChkstkSound.lean
-/

namespace ZedVerify.Win64AbiShadowChkstkSound

/-! ============================================================================
    Part 1: Win64 ABI Register Constants, Bitmasks & Frame Sizing Geometry
    ============================================================================ -/

/-- Win64 ABI geometric constants matching `ABI_GEOM` in `zed/backend/abi/consts.zed`. -/
def WORD_BYTES : Nat := 8
def VEC_SPILL_BYTES : Nat := 16
def STACK_ALIGN_BYTES : Nat := 16
def WIN64_SHADOW_BYTES : Nat := 32
def WIN_PAGE_BYTES : Nat := 4096
def CHKSTK_RET_DISP : Int := 24

/-- x86-64 GPR architectural encodings (`0..15`) matching `X64_GPR` in `consts.zed`. -/
def REG_RAX : Nat := 0
def REG_RCX : Nat := 1
def REG_RDX : Nat := 2
def REG_RBX : Nat := 3
def REG_RSP : Nat := 4
def REG_RBP : Nat := 5
def REG_RSI : Nat := 6
def REG_RDI : Nat := 7
def REG_R8  : Nat := 8
def REG_R9  : Nat := 9
def REG_R10 : Nat := 10
def REG_R11 : Nat := 11
def REG_R12 : Nat := 12
def REG_R13 : Nat := 13
def REG_R14 : Nat := 14
def REG_R15 : Nat := 15

/-- x86-64 XMM architectural encodings (`0..15`) matching `X64_XMM` in `consts.zed`. -/
def XMM_6  : Nat := 6
def XMM_7  : Nat := 7
def XMM_8  : Nat := 8
def XMM_9  : Nat := 9
def XMM_10 : Nat := 10
def XMM_11 : Nat := 11
def XMM_12 : Nat := 12
def XMM_13 : Nat := 13
def XMM_14 : Nat := 14
def XMM_15 : Nat := 15

/-- Win64 callee-saved bitmasks matching `X64_ARCH[#win64CalleeGprMask]` and
    `X64_ARCH[#win64CalleeVecMask]` in `zed/backend/abi/consts.zed`. -/
def WIN64_CALLEE_GPR_MASK : Nat := 0xF0E8
def WIN64_CALLEE_VEC_MASK : Nat := 0xFFC0

/-- Non-`rbp` Win64 callee-saved GPRs pushed after `push rbp` in `build_x64_prologue`:
    `rbx (3), rsi (6), rdi (7), r12 (12), r13 (13), r14 (14), r15 (15)`. -/
def win64CalleeNonRbpGprs : List Nat :=
  [REG_RBX, REG_RSI, REG_RDI, REG_R12, REG_R13, REG_R14, REG_R15]

/-- Complete list of Win64 callee-saved GPRs (`rbx, rbp, rsi, rdi, r12..r15`). -/
def win64CalleeAllGprs : List Nat :=
  [REG_RBX, REG_RBP, REG_RSI, REG_RDI, REG_R12, REG_R13, REG_R14, REG_R15]

/-- Complete list of Win64 callee-saved XMM registers (`xmm6..xmm15`). -/
def win64CalleeXmms : List Nat :=
  [XMM_6, XMM_7, XMM_8, XMM_9, XMM_10, XMM_11, XMM_12, XMM_13, XMM_14, XMM_15]

/-- Bit test helper: `true` iff bit `r` of `mask` is set. -/
def maskHasBit (mask r : Nat) : Bool :=
  (mask / (2 ^ r)) % 2 == 1

/-- **Theorem 1a (`win64CalleeGprMask_iff`)**:
    For every architectural x86-64 GPR `r < 16`, bit `r` of `WIN64_CALLEE_GPR_MASK` (`0xF0E8`)
    is set iff `r ∈ [rbx, rbp, rsi, rdi, r12, r13, r14, r15]`. -/
theorem win64CalleeGprMask_iff :
    ∀ r : Fin 16, maskHasBit WIN64_CALLEE_GPR_MASK r.val = (r.val ∈ win64CalleeAllGprs) := by
  decide

/-- **Theorem 1b (`win64CalleeVecMask_iff`)**:
    For every architectural x86-64 XMM register `x < 16`, bit `x` of `WIN64_CALLEE_VEC_MASK`
    (`0xFFC0`) is set iff `x ∈ [xmm6, ..., xmm15]`. -/
theorem win64CalleeVecMask_iff :
    ∀ x : Fin 16, maskHasBit WIN64_CALLEE_VEC_MASK x.val = (x.val ∈ win64CalleeXmms) := by
  decide

/-- `win64CalleeNonRbpGprs` has no duplicates and excludes `rbp`. -/
theorem win64CalleeNonRbpGprs_nodup : win64CalleeNonRbpGprs.Nodup := by
  decide

/-- `win64CalleeXmms` has no duplicates. -/
theorem win64CalleeXmms_nodup : win64CalleeXmms.Nodup := by
  decide

/-- 16-byte upward alignment matching `align_up(n, 16)` in `zed/backend/abi/util.zed`. -/
def alignUp16 (n : Nat) : Nat :=
  if n % 16 = 0 then n else n + (16 - n % 16)

theorem alignUp16_mod16 (n : Nat) : alignUp16 n % 16 = 0 := by
  unfold alignUp16
  split <;> omega

theorem alignUp16_ge (n : Nat) : n ≤ alignUp16 n := by
  unfold alignUp16
  split <;> omega

/-- Outgoing call area (including Win64 32-byte home/shadow space) matching `base_out`
    in `synth_x64_frame` (`zed/backend/abi/call_frame.zed` lines 206-209). -/
def win64BaseOut (outArgBytes : Nat) (isLeaf : Bool) : Nat :=
  if isLeaf then 0
  else alignUp16 (if outArgBytes > WIN64_SHADOW_BYTES then outArgBytes else WIN64_SHADOW_BYTES)

theorem win64BaseOut_mod16 (outArgBytes : Nat) (isLeaf : Bool) :
    win64BaseOut outArgBytes isLeaf % 16 = 0 := by
  unfold win64BaseOut
  cases isLeaf
  · exact alignUp16_mod16 _
  · rfl

/-- **Theorem 1c (`win64BaseOut_shadow_ge32`)**:
    Every non-leaf Win64 function reserves at least 32 bytes (`WIN64_SHADOW_BYTES`)
    at `[rsp, rsp + 32)` for the callee's home/shadow space. -/
theorem win64BaseOut_shadow_ge32 (outArgBytes : Nat) :
    WIN64_SHADOW_BYTES ≤ win64BaseOut outArgBytes false := by
  unfold win64BaseOut
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hGe := alignUp16_ge (if outArgBytes > WIN64_SHADOW_BYTES then outArgBytes else WIN64_SHADOW_BYTES)
  by_cases h : outArgBytes > WIN64_SHADOW_BYTES
  · simp only [h, ↓reduceIte] at hGe ⊢
    omega
  · simp only [h, ↓reduceIte] at hGe ⊢
    omega

/-- Raw stack allocation size before 16-byte frame alignment padding, matching `raw_local + base_out`
    in `synth_x64_frame` (`zed/backend/abi/call_frame.zed` lines 199, 210).
    Note: Win64 has `red_zone_bytes = 0`, so `use_rz = false` unconditionally. -/
def win64RawSub (localBytes outArgBytes savedVecCount : Nat) (isLeaf : Bool) : Nat :=
  alignUp16 localBytes + savedVecCount * VEC_SPILL_BYTES + win64BaseOut outArgBytes isLeaf

/-- Exact `sub_rsp` computed by `synth_x64_frame` (`zed/backend/abi/call_frame.zed` lines 211-215):
    rounds `(1 + savedGprCount) * 8 + 8 + rawSub` up to a multiple of 16. -/
def win64SubRsp (savedGprCount savedVecCount localBytes outArgBytes : Nat) (isLeaf : Bool) : Nat :=
  let rawSub := win64RawSub localBytes outArgBytes savedVecCount isLeaf
  let rem16 := ((1 + savedGprCount) * WORD_BYTES + WORD_BYTES + rawSub) % STACK_ALIGN_BYTES
  rawSub + (if rem16 = 0 then 0 else STACK_ALIGN_BYTES - rem16)

theorem win64SubRsp_ge_rawSub
    (savedGprCount savedVecCount localBytes outArgBytes : Nat) (isLeaf : Bool) :
    win64RawSub localBytes outArgBytes savedVecCount isLeaf ≤
      win64SubRsp savedGprCount savedVecCount localBytes outArgBytes isLeaf := by
  unfold win64SubRsp
  dsimp only
  split <;> omega

/-- **Theorem 1d (`win64SubRsp_alignment_invariant`)**:
    For all frame parameters, `win64SubRsp` enforces
    `((1 + savedGprCount) * 8 + 8 + win64SubRsp ...) % 16 = 0`. -/
theorem win64SubRsp_alignment_invariant
    (savedGprCount savedVecCount localBytes outArgBytes : Nat) (isLeaf : Bool) :
    ((1 + savedGprCount) * WORD_BYTES + WORD_BYTES +
      win64SubRsp savedGprCount savedVecCount localBytes outArgBytes isLeaf) % 16 = 0 := by
  unfold win64SubRsp STACK_ALIGN_BYTES WORD_BYTES
  dsimp only
  split <;> omega

/-- `__chkstk` trigger predicate matching `abi_needs_chkstk` in `zed/backend/abi/spec.zed`:
    required whenever `subRsp ≥ 4096` (`WIN_PAGE_BYTES`). -/
def win64NeedsChkstk (subRsp : Nat) : Bool :=
  decide (subRsp ≥ WIN_PAGE_BYTES)


/-! ============================================================================
    Part 2: Win64 Machine Semantics, 16-Byte Alignment & 32-Byte Shadow Isolation
    ============================================================================ -/

/-- 128-bit XMM vector register value (split into low and high 64-bit lanes so it lives
    in the same unified 8-byte-slot byte-addressed stack memory as GPR saves). -/
structure Vec128 where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Functional map update on `Nat → α`. -/
def updateNat {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x == k then v else m x

theorem updateNat_self {α : Type} (m : Nat → α) (k : Nat) (v : α) :
    updateNat m k v k = v := by
  simp [updateNat]

theorem updateNat_ne {α : Type} (m : Nat → α) (k q : Nat) (v : α) (hNe : q ≠ k) :
    updateNat m k v q = m q := by
  simp [updateNat, hNe]

/-- Functional update on byte-addressed 64-bit-word stack memory (`Int → Int`). -/
def writeStack (m : Int → Int) (addr val : Int) : Int → Int :=
  fun a => if a == addr then val else m a

theorem writeStack_self (m : Int → Int) (addr val : Int) :
    writeStack m addr val addr = val := by
  simp [writeStack]

theorem writeStack_ne (m : Int → Int) (addr a val : Int) (hNe : a ≠ addr) :
    writeStack m addr val a = m a := by
  simp [writeStack, hNe]

/-- Architectural Win64 x86-64 machine state:
    - `rsp`         : 64-bit stack pointer (modeled in `Int` for exact byte-address arithmetic)
    - `rbp`         : 64-bit frame pointer
    - `gprs`        : general-purpose register file (`0..15`)
    - `xmms`        : 128-bit XMM vector register file (`0..15`)
    - `stack`       : unified byte-addressed stack memory (`Int → Int`, 8-byte word slots)
    - `probedAddrs` : chronologically ordered list of addresses probed by `test [r11], r11`
                      inside `__chkstk` -/
structure Win64State where
  rsp         : Int
  rbp         : Int
  gprs        : Nat → Int
  xmms        : Nat → Vec128
  stack       : Int → Int
  probedAddrs : List Int

/-- `call target`: pushes an 8-byte return address `retAddr` onto the stack (`rsp -= 8`). -/
def execCall (st : Win64State) (retAddr : Int) : Win64State :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStack st.stack rsp' retAddr }

/-- `ret`: pops the 8-byte return address (`rsp += 8`). -/
def execRet (st : Win64State) : Win64State :=
  { st with rsp := st.rsp + 8 }

/-- `push rbp`: `rsp -= 8; [rsp] := rbp`. -/
def execPushRbp (st : Win64State) : Win64State :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStack st.stack rsp' st.rbp }

/-- `pop rbp`: `rbp := [rsp]; rsp += 8`. -/
def execPopRbp (st : Win64State) : Win64State :=
  { st with rbp := st.stack st.rsp, rsp := st.rsp + 8 }

/-- `mov rbp, rsp`. -/
def execMovRbpRsp (st : Win64State) : Win64State :=
  { st with rbp := st.rsp }

/-- `push reg`: `rsp -= 8; [rsp] := gprs reg`. -/
def execPushGpr (st : Win64State) (r : Nat) : Win64State :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStack st.stack rsp' (st.gprs r) }

/-- `pop reg`: `gprs reg := [rsp]; rsp += 8`. -/
def execPopGpr (st : Win64State) (r : Nat) : Win64State :=
  { st with gprs := updateNat st.gprs r (st.stack st.rsp), rsp := st.rsp + 8 }

/-- `sub rsp, frame`. -/
def execSubRsp (st : Win64State) (frame : Nat) : Win64State :=
  { st with rsp := st.rsp - (frame : Int) }

/-- `add rsp, frame`. -/
def execAddRsp (st : Win64State) (frame : Nat) : Win64State :=
  { st with rsp := st.rsp + (frame : Int) }

/-- `movaps [rsp + disp], xmm`: stores both 64-bit lanes at `rsp + disp` and `rsp + disp + 8`. -/
def execSaveXmm (st : Win64State) (disp : Nat) (x : Nat) : Win64State :=
  let addr := st.rsp + (disp : Int)
  let v := st.xmms x
  let s1 := writeStack st.stack addr v.lo
  let s2 := writeStack s1 (addr + 8) v.hi
  { st with stack := s2 }

/-- `movaps xmm, [rsp + disp]`: loads both 64-bit lanes from `rsp + disp` and `rsp + disp + 8`. -/
def execRestoreXmm (st : Win64State) (disp : Nat) (x : Nat) : Win64State :=
  let addr := st.rsp + (disp : Int)
  let v : Vec128 := { lo := st.stack addr, hi := st.stack (addr + 8) }
  { st with xmms := updateNat st.xmms x v }

/-- Pushes a list of GPRs in order. -/
def execPushGprs (st : Win64State) (regs : List Nat) : Win64State :=
  regs.foldl execPushGpr st

/-- Pops a list of GPRs in order. -/
def execPopGprs (st : Win64State) (regs : List Nat) : Win64State :=
  regs.foldl execPopGpr st

/-- Saves a list of XMM registers at `[rsp + baseOut + i * 16]` for `i = 0, 1, ...`,
    matching `build_x64_prologue` (`zed/backend/abi/call_frame.zed` lines 163-177). -/
def execSaveXmms (st : Win64State) (baseOut : Nat) : List Nat → Win64State
  | [] => st
  | x :: xs => execSaveXmms (execSaveXmm st baseOut x) (baseOut + VEC_SPILL_BYTES) xs

/-- Restores a list of XMM registers from `[rsp + baseOut + i * 16]` for `i = 0, 1, ...`,
    matching `build_x64_epilogue` (`zed/backend/abi/call_frame.zed` lines 91-96). -/
def execRestoreXmms (st : Win64State) (baseOut : Nat) : List Nat → Win64State
  | [] => st
  | x :: xs => execRestoreXmms (execRestoreXmm st baseOut x) (baseOut + VEC_SPILL_BYTES) xs

/-- Complete Win64 prologue matching `build_x64_prologue` (`zed/backend/abi/call_frame.zed`):
    `push rbp; push savedGprs; mov rbp, rsp; sub rsp, subRsp; movaps [rsp + baseOut + i*16], xmms[i]`.
    (In Part 4 we prove `execWin64Chkstk` leaves `rsp`, `rbp`, `gprs`, `xmms` identical before
    `sub rsp, rax`, so this operational semantics agrees identically with the `__chkstk` path.) -/
def execWin64Prologue
    (st : Win64State) (savedGprs savedVecs : List Nat)
    (localBytes outArgBytes : Nat) (isLeaf : Bool) : Win64State :=
  let baseOut := win64BaseOut outArgBytes isLeaf
  let subRsp := win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes isLeaf
  let st1 := execMovRbpRsp (execPushGprs (execPushRbp st) savedGprs)
  let st2 := execSubRsp st1 subRsp
  execSaveXmms st2 baseOut savedVecs

/-- Complete Win64 epilogue matching `build_x64_epilogue` (`zed/backend/abi/call_frame.zed`):
    `movaps xmms[i], [rsp + baseOut + i*16]; add rsp, subRsp; pop savedGprs.reverse; pop rbp`. -/
def execWin64Epilogue
    (st : Win64State) (savedGprs savedVecs : List Nat)
    (localBytes outArgBytes : Nat) (isLeaf : Bool) : Win64State :=
  let baseOut := win64BaseOut outArgBytes isLeaf
  let subRsp := win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes isLeaf
  let st1 := execRestoreXmms st baseOut savedVecs
  let st2 := execAddRsp st1 subRsp
  execPopRbp (execPopGprs st2 savedGprs.reverse)

private theorem execPushGprs_cons (st : Win64State) (r : Nat) (rs : List Nat) :
    execPushGprs st (r :: rs) = execPushGprs (execPushGpr st r) rs := rfl

private theorem execPopGprs_reverse_cons (st : Win64State) (r : Nat) (rs : List Nat) :
    execPopGprs st (r :: rs).reverse = execPopGpr (execPopGprs st rs.reverse) r := by
  simp [execPopGprs, List.reverse_cons]

private theorem execPushGprs_rsp (regs : List Nat) :
    ∀ st : Win64State, (execPushGprs st regs).rsp = st.rsp - 8 * (regs.length : Int) := by
  induction regs with
  | nil => intro st; simp [execPushGprs]
  | cons r rs ih =>
    intro st
    rw [execPushGprs_cons, ih (execPushGpr st r)]
    simp only [execPushGpr, List.length_cons]
    omega

private theorem execPushGprs_xmms (regs : List Nat) :
    ∀ st : Win64State, (execPushGprs st regs).xmms = st.xmms := by
  induction regs with
  | nil => intro st; rfl
  | cons r rs ih =>
    intro st
    rw [execPushGprs_cons, ih (execPushGpr st r)]
    rfl

private theorem execSaveXmms_rsp (vecs : List Nat) :
    ∀ (st : Win64State) (baseOut : Nat), (execSaveXmms st baseOut vecs).rsp = st.rsp := by
  induction vecs with
  | nil => intro st baseOut; rfl
  | cons x xs ih =>
    intro st baseOut
    simp only [execSaveXmms]
    rw [ih]
    rfl

private theorem execRestoreXmms_rsp (vecs : List Nat) :
    ∀ (st : Win64State) (baseOut : Nat), (execRestoreXmms st baseOut vecs).rsp = st.rsp := by
  induction vecs with
  | nil => intro st baseOut; rfl
  | cons x xs ih =>
    intro st baseOut
    simp only [execRestoreXmms]
    rw [ih]
    rfl

/-- Exact `rsp` after `execWin64Prologue`. -/
theorem win64_prologue_rsp
    (st : Win64State) (savedGprs savedVecs : List Nat)
    (localBytes outArgBytes : Nat) (isLeaf : Bool) :
    (execWin64Prologue st savedGprs savedVecs localBytes outArgBytes isLeaf).rsp =
      st.rsp - (((1 + savedGprs.length) * WORD_BYTES +
        win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes isLeaf : Nat) : Int) := by
  simp only [execWin64Prologue]
  rw [execSaveXmms_rsp]
  simp only [execSubRsp, execMovRbpRsp, execPushRbp, WORD_BYTES]
  rw [execPushGprs_rsp]
  push_cast
  omega

/-- **Theorem 2a (`win64_prologue_call_align16`)**:
    Under Win64 x86-64 ABI, a caller executes `call` from a 16-byte-aligned stack, pushing
    an 8-byte return address so that at function entry `st.rsp % 16 = 8`.
    After `execWin64Prologue`, `rsp % 16 = 0` holds unconditionally for ALL callee-saved
    GPR lists, XMM lists, local frame sizes, outgoing arg sizes (including the 32-byte
    home/shadow space), and leaf/non-leaf flags! -/
theorem win64_prologue_call_align16
    (st : Win64State) (savedGprs savedVecs : List Nat)
    (localBytes outArgBytes : Nat) (isLeaf : Bool)
    (hEntryAlign : st.rsp % 16 = 8) :
    (execWin64Prologue st savedGprs savedVecs localBytes outArgBytes isLeaf).rsp % 16 = 0 := by
  rw [win64_prologue_rsp]
  have hInv := win64SubRsp_alignment_invariant savedGprs.length savedVecs.length localBytes outArgBytes isLeaf
  unfold WORD_BYTES at hInv ⊢
  omega

/-- **Theorem 2b (`win64_xmm_save_slot_align16`)**:
    Every `movaps` XMM spill/reload address `rsp_pro + baseOut + i * 16` emitted by
    `build_x64_prologue` and `build_x64_epilogue` is strictly 16-byte aligned (`% 16 = 0`),
    preventing x86-64 `#GP` unaligned-SSE faults. -/
theorem win64_xmm_save_slot_align16
    (st : Win64State) (savedGprs savedVecs : List Nat)
    (localBytes outArgBytes : Nat) (isLeaf : Bool) (i : Nat)
    (hEntryAlign : st.rsp % 16 = 8) :
    ((execWin64Prologue st savedGprs savedVecs localBytes outArgBytes isLeaf).rsp +
      ((win64BaseOut outArgBytes isLeaf + i * VEC_SPILL_BYTES : Nat) : Int)) % 16 = 0 := by
  have hRsp := win64_prologue_call_align16 st savedGprs savedVecs localBytes outArgBytes isLeaf hEntryAlign
  have hBase := win64BaseOut_mod16 outArgBytes isLeaf
  unfold VEC_SPILL_BYTES
  omega

/-- **Theorem 2c (`win64_call_entry_and_return_align16`)**:
    Starting from a 16-byte-aligned caller stack (`stCaller.rsp % 16 = 0`):
    1. After `execCall`, the callee enters with `rsp % 16 = 8`.
    2. After `execWin64Prologue`, every nested `call` site inside the callee observes `rsp % 16 = 0`,
       and after a nested `execCall` the nested callee enters with `rsp % 16 = 8`.
    3. After a balanced body (`stBody.rsp = stPro.rsp`), `execWin64Epilogue` followed by `execRet`
       restores `rsp = stCaller.rsp` with `rsp % 16 = 0`! -/
theorem win64_call_entry_and_return_align16
    (stCaller stBody : Win64State) (retAddr nestedRet : Int)
    (savedGprs savedVecs : List Nat) (localBytes outArgBytes : Nat) (isLeaf : Bool)
    (hCallerAlign : stCaller.rsp % 16 = 0)
    (hBodyRsp : stBody.rsp =
      (execWin64Prologue (execCall stCaller retAddr) savedGprs savedVecs localBytes outArgBytes isLeaf).rsp) :
    let stEntry := execCall stCaller retAddr
    let stPro := execWin64Prologue stEntry savedGprs savedVecs localBytes outArgBytes isLeaf
    let stNestedEntry := execCall stPro nestedRet
    let stFinal := execRet (execWin64Epilogue stBody savedGprs savedVecs localBytes outArgBytes isLeaf)
    stEntry.rsp % 16 = 8 ∧
    stPro.rsp % 16 = 0 ∧
    stNestedEntry.rsp % 16 = 8 ∧
    stFinal.rsp = stCaller.rsp ∧
    stFinal.rsp % 16 = 0 := by
  let stEntry := execCall stCaller retAddr
  let stPro := execWin64Prologue stEntry savedGprs savedVecs localBytes outArgBytes isLeaf
  have hEntryAlign : stEntry.rsp % 16 = 8 := by
    dsimp only [stEntry, execCall]
    omega
  have hProAlign : stPro.rsp % 16 = 0 :=
    win64_prologue_call_align16 stEntry savedGprs savedVecs localBytes outArgBytes isLeaf hEntryAlign
  have hNestedAlign : (execCall stPro nestedRet).rsp % 16 = 8 := by
    have hEq : (execCall stPro nestedRet).rsp = stPro.rsp - 8 := rfl
    rw [hEq]
    omega
  have hPopRsp : ∀ (rs : List Nat) (s : Win64State),
      (execPopGprs s rs).rsp = s.rsp + 8 * (rs.length : Int) := by
    intro rs
    induction rs with
    | nil => intro s; simp [execPopGprs]
    | cons r t ih =>
      intro s
      simp only [execPopGprs, List.foldl_cons]
      change (execPopGprs (execPopGpr s r) t).rsp = _
      rw [ih (execPopGpr s r)]
      simp only [execPopGpr, List.length_cons]
      omega
  have hFinalRsp :
      (execRet (execWin64Epilogue stBody savedGprs savedVecs localBytes outArgBytes isLeaf)).rsp =
        stCaller.rsp := by
    simp only [execRet, execWin64Epilogue, execPopRbp]
    rw [hPopRsp]
    simp only [execAddRsp, List.length_reverse]
    rw [execRestoreXmms_rsp, hBodyRsp, win64_prologue_rsp]
    simp only [execCall, WORD_BYTES]
    push_cast
    omega
  refine ⟨hEntryAlign, hProAlign, hNestedAlign, hFinalRsp, ?_⟩
  rw [hFinalRsp]
  exact hCallerAlign

/-- **Theorem 2d (`win64_shadow_space_disjoint_from_saves`)**:
    In any non-leaf Win64 function (`isLeaf = false`), the 32-byte home/shadow space
    `[stPro.rsp, stPro.rsp + 32)` allocated for callees is strictly below and disjoint from:
    1. every XMM save slot `[stPro.rsp + baseOut + i * 16, stPro.rsp + baseOut + i * 16 + 16)`, and
    2. every saved GPR / `rbp` slot `[stPro.rsp + subRsp, st0.rsp)`. -/
theorem win64_shadow_space_disjoint_from_saves
    (st0 : Win64State) (savedGprs savedVecs : List Nat) (localBytes outArgBytes : Nat) :
    let stPro := execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes false
    let baseOut := win64BaseOut outArgBytes false
    let subRsp := win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes false
    (∀ a : Int, stPro.rsp ≤ a → a < stPro.rsp + (WIN64_SHADOW_BYTES : Int) →
      a < stPro.rsp + (baseOut : Int) ∧
      a < stPro.rsp + (subRsp : Int)) := by
  dsimp only
  intro a hLo hHi
  have hShadow := win64BaseOut_shadow_ge32 outArgBytes
  have hSub := win64SubRsp_ge_rawSub savedGprs.length savedVecs.length localBytes outArgBytes false
  unfold win64RawSub at hSub
  constructor <;> omega

/-- **Negative Control 2a (`neg_unaligned_win64_frame_violates_align16`)**:
    If a Win64 prologue with `k = 1` saved GPR (`rbx = 3`) uses an unaligned `sub_rsp = 32`
    instead of `win64SubRsp 1 0 0 32 false = 40`, a `call`-entry stack (`rsp = 1000`, `1000 % 16 = 8`)
    becomes `rsp = 952`, where `952 % 16 = 8 ≠ 0` — violating Win64 16-byte call alignment and
    causing `#GP` on any `movaps` instruction! -/
theorem neg_unaligned_win64_frame_violates_align16 :
    let st0 : Win64State :=
      { rsp := 1000, rbp := 2000, gprs := fun _ => 0,
        xmms := fun _ => ⟨0, 0⟩, stack := fun _ => 0, probedAddrs := [] }
    let stBad := execSubRsp (execMovRbpRsp (execPushGprs (execPushRbp st0) [REG_RBX])) 32
    st0.rsp % 16 = 8 ∧
    stBad.rsp = 952 ∧
    stBad.rsp % 16 = 8 ∧
    stBad.rsp % 16 ≠ 0 ∧
    win64SubRsp 1 0 0 32 false = 40 := by
  decide

/-- **Negative Control 2b (`neg_missing_shadow_space_clobbers_xmm6`)**:
    If a non-leaf Win64 function omits the 32-byte home/shadow space (`base_out = 0`) and
    saves `xmm6` at `[rsp + 0, rsp + 16)`, then a callee writing its first home argument (`rcx`)
    to `[rsp + 0]` overwrites `xmm6.lo`, corrupting the caller's callee-saved `xmm6`! -/
theorem neg_missing_shadow_space_clobbers_xmm6 :
    let initXmms := updateNat (fun _ => (⟨0, 0⟩ : Vec128)) XMM_6 ⟨1111, 2222⟩
    let st0 : Win64State :=
      { rsp := 1000, rbp := 2000, gprs := fun _ => 0,
        xmms := initXmms, stack := fun _ => 0, probedAddrs := [] }
    let stSaved := execSaveXmms (execSubRsp (execPushRbp st0) 16) 0 [XMM_6]
    let stCalleeHomeWrite := { stSaved with stack := writeStack stSaved.stack stSaved.rsp 9999 }
    let stRestored := execRestoreXmms stCalleeHomeWrite 0 [XMM_6]
    st0.xmms XMM_6 = ⟨1111, 2222⟩ ∧
    stRestored.xmms XMM_6 = ⟨9999, 2222⟩ ∧
    stRestored.xmms XMM_6 ≠ st0.xmms XMM_6 := by
  decide


/-! ============================================================================
    Part 3: Win64 Callee-Saved Register Preservation
            (`rbx, rbp, rdi, rsi, r12..r15, xmm6..xmm15`)
    ============================================================================ -/

private theorem execPushGprs_stack_above (regs : List Nat) :
    ∀ (st : Win64State) (a : Int), st.rsp ≤ a →
      (execPushGprs st regs).stack a = st.stack a := by
  induction regs with
  | nil => intro st a _; rfl
  | cons r rs ih =>
    intro st a hGe
    rw [execPushGprs_cons, ih (execPushGpr st r) a (by simp [execPushGpr]; omega)]
    simp only [execPushGpr, writeStack]
    have hNe : (a == st.rsp - 8) = false := beq_false_of_ne (by omega)
    simp [hNe]

private theorem execPopGprs_stack (regs : List Nat) :
    ∀ st : Win64State, (execPopGprs st regs).stack = st.stack := by
  induction regs with
  | nil => intro st; rfl
  | cons r rs ih =>
    intro st
    simp only [execPopGprs, List.foldl_cons]
    exact ih (execPopGpr st r)

private theorem execPopGprs_xmms (regs : List Nat) :
    ∀ st : Win64State, (execPopGprs st regs).xmms = st.xmms := by
  induction regs with
  | nil => intro st; rfl
  | cons r rs ih =>
    intro st
    simp only [execPopGprs, List.foldl_cons]
    exact ih (execPopGpr st r)

private theorem execSaveXmms_stack_outside (vecs : List Nat) :
    ∀ (st : Win64State) (baseOut : Nat) (a : Int),
      (a < st.rsp + (baseOut : Int) ∨
        st.rsp + ((baseOut + vecs.length * VEC_SPILL_BYTES : Nat) : Int) ≤ a) →
      (execSaveXmms st baseOut vecs).stack a = st.stack a := by
  induction vecs with
  | nil => intro st baseOut a _; rfl
  | cons x xs ih =>
    intro st baseOut a hOut
    simp only [execSaveXmms]
    have hOutTail :
        a < (execSaveXmm st baseOut x).rsp + ((baseOut + VEC_SPILL_BYTES : Nat) : Int) ∨
        (execSaveXmm st baseOut x).rsp +
          (((baseOut + VEC_SPILL_BYTES) + xs.length * VEC_SPILL_BYTES : Nat) : Int) ≤ a := by
      simp only [execSaveXmm, List.length_cons, VEC_SPILL_BYTES] at hOut ⊢
      cases hOut with
      | inl hL => left; omega
      | inr hR => right; omega
    rw [ih (execSaveXmm st baseOut x) (baseOut + VEC_SPILL_BYTES) a hOutTail]
    simp only [execSaveXmm]
    have hNe1 : a ≠ st.rsp + (baseOut : Int) := by
      simp only [List.length_cons, VEC_SPILL_BYTES] at hOut
      omega
    have hNe2 : a ≠ st.rsp + (baseOut : Int) + 8 := by
      simp only [List.length_cons, VEC_SPILL_BYTES] at hOut
      omega
    rw [writeStack_ne _ _ _ _ hNe2, writeStack_ne _ _ _ _ hNe1]

private theorem execRestoreXmms_stack (vecs : List Nat) :
    ∀ (st : Win64State) (baseOut : Nat), (execRestoreXmms st baseOut vecs).stack = st.stack := by
  induction vecs with
  | nil => intro st baseOut; rfl
  | cons x xs ih =>
    intro st baseOut
    simp only [execRestoreXmms]
    rw [ih]
    rfl

private theorem execRestoreXmms_other (vecs : List Nat) :
    ∀ (st : Win64State) (baseOut : Nat) (q : Nat),
      q ∉ vecs → (execRestoreXmms st baseOut vecs).xmms q = st.xmms q := by
  induction vecs with
  | nil => intro st baseOut q _; rfl
  | cons x xs ih =>
    intro st baseOut q hNotIn
    have hNe : q ≠ x := fun h => hNotIn (h ▸ List.mem_cons_self)
    have hNotInTail : q ∉ xs := fun h => hNotIn (List.mem_cons_of_mem x h)
    simp only [execRestoreXmms]
    rw [ih (execRestoreXmm st baseOut x) (baseOut + VEC_SPILL_BYTES) q hNotInTail]
    simp only [execRestoreXmm]
    exact updateNat_ne _ x q _ hNe

/-- Core LIFO GPR restoration lemma: pushing `savedGprs` (with `Nodup`) and popping
    `savedGprs.reverse` restores `rsp` and every register `r ∈ savedGprs`, assuming the
    saved-GPR stack band `[stPushed.rsp, st0.rsp)` is intact. -/
private theorem push_then_body_then_pop_restores_gprs (savedGprs : List Nat) :
    ∀ (st0 stAfter : Win64State),
      savedGprs.Nodup →
      stAfter.rsp = (execPushGprs st0 savedGprs).rsp →
      (∀ a : Int, (execPushGprs st0 savedGprs).rsp ≤ a → a < st0.rsp →
        stAfter.stack a = (execPushGprs st0 savedGprs).stack a) →
      (execPopGprs stAfter savedGprs.reverse).rsp = st0.rsp ∧
      (∀ r ∈ savedGprs, (execPopGprs stAfter savedGprs.reverse).gprs r = st0.gprs r) := by
  induction savedGprs with
  | nil =>
    intro st0 stAfter _ hRsp _
    simp only [List.reverse_nil, execPopGprs, List.foldl_nil, execPushGprs] at hRsp ⊢
    exact ⟨hRsp, fun _ h => nomatch h⟩
  | cons r rs ih =>
    intro st0 stAfter hNodup hRsp hStackEq
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotInRs, hNodupRs⟩
    let st1 := execPushGpr st0 r
    have hRsp1 : stAfter.rsp = (execPushGprs st1 rs).rsp := by
      simpa [execPushGprs_cons, st1] using hRsp
    have hStack1 : ∀ a : Int, (execPushGprs st1 rs).rsp ≤ a → a < st1.rsp →
        stAfter.stack a = (execPushGprs st1 rs).stack a := by
      intro a hLo hHi
      have hHi0 : a < st0.rsp := by simp [st1, execPushGpr] at hHi; omega
      simpa [execPushGprs_cons, st1] using
        hStackEq a (by simpa [execPushGprs_cons, st1] using hLo) hHi0
    have hIh := ih st1 stAfter hNodupRs hRsp1 hStack1
    rw [execPopGprs_reverse_cons]
    have hPopRsp : (execPopGprs stAfter rs.reverse).rsp = st1.rsp := hIh.1
    have hPopStack : (execPopGprs stAfter rs.reverse).stack st1.rsp = st0.gprs r := by
      rw [execPopGprs_stack]
      have hLo : (execPushGprs st0 (r :: rs)).rsp ≤ st1.rsp := by
        rw [execPushGprs_rsp]; simp [st1, execPushGpr]; omega
      have hHi : st1.rsp < st0.rsp := by simp [st1, execPushGpr]; omega
      rw [hStackEq st1.rsp hLo hHi]
      rw [execPushGprs_cons]
      change (execPushGprs st1 rs).stack st1.rsp = st0.gprs r
      rw [execPushGprs_stack_above rs st1 st1.rsp (Int.le_refl _)]
      simp [st1, execPushGpr, writeStack]
    constructor
    · simp only [execPopGpr]
      rw [hPopRsp]
      simp only [st1, execPushGpr]
      omega
    · intro q hq
      cases List.mem_cons.mp hq with
      | inl hEq =>
        subst hEq
        simp only [execPopGpr, updateNat, beq_self_eq_true, ↓reduceIte]
        rw [hPopRsp]
        exact hPopStack
      | inr hInRs =>
        have hNe : q ≠ r := fun h => hNotInRs (h ▸ hInRs)
        simp only [execPopGpr]
        rw [updateNat_ne _ r q _ hNe]
        have hRegQ := hIh.2 q hInRs
        simpa [st1, execPushGpr] using hRegQ

/-- Core 128-bit XMM save/restore lemma: saving `savedVecs` (with `Nodup`) via `movaps`
    at `[rsp + baseOut + i * 16]` and restoring them in `execRestoreXmms` restores every
    `x ∈ savedVecs` to `st0.xmms x`, assuming the XMM spill band
    `[st0.rsp + baseOut, st0.rsp + baseOut + 16 * savedVecs.length)` is intact. -/
private theorem save_then_body_then_restore_xmms (savedVecs : List Nat) :
    ∀ (st0 stAfter : Win64State) (baseOut : Nat),
      savedVecs.Nodup →
      stAfter.rsp = st0.rsp →
      (∀ a : Int, st0.rsp + (baseOut : Int) ≤ a →
        a < st0.rsp + ((baseOut + savedVecs.length * VEC_SPILL_BYTES : Nat) : Int) →
        stAfter.stack a = (execSaveXmms st0 baseOut savedVecs).stack a) →
      ∀ x ∈ savedVecs, (execRestoreXmms stAfter baseOut savedVecs).xmms x = st0.xmms x := by
  induction savedVecs with
  | nil =>
    intro _ _ _ _ _ _ x hx
    exact nomatch hx
  | cons v vs ih =>
    intro st0 stAfter baseOut hNodup hRsp hStackEq x hx
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotInVs, hNodupVs⟩
    let st1 := execSaveXmm st0 baseOut v
    let stAfter1 := execRestoreXmm stAfter baseOut v
    cases List.mem_cons.mp hx with
    | inl hEq =>
      subst hEq
      simp only [execRestoreXmms]
      rw [execRestoreXmms_other vs stAfter1 (baseOut + VEC_SPILL_BYTES) x hNotInVs]
      simp only [stAfter1, execRestoreXmm, updateNat_self, hRsp]
      have hLoIn : st0.rsp + (baseOut : Int) ≤ st0.rsp + (baseOut : Int) := Int.le_refl _
      have hLoHi : st0.rsp + (baseOut : Int) <
          st0.rsp + ((baseOut + (x :: vs).length * VEC_SPILL_BYTES : Nat) : Int) := by
        simp only [List.length_cons, VEC_SPILL_BYTES]; omega
      have hHiIn : st0.rsp + (baseOut : Int) ≤ st0.rsp + (baseOut : Int) + 8 := by omega
      have hHiHi : st0.rsp + (baseOut : Int) + 8 <
          st0.rsp + ((baseOut + (x :: vs).length * VEC_SPILL_BYTES : Nat) : Int) := by
        simp only [List.length_cons, VEC_SPILL_BYTES]; omega
      rw [hStackEq (st0.rsp + (baseOut : Int)) hLoIn hLoHi]
      rw [hStackEq (st0.rsp + (baseOut : Int) + 8) hHiIn hHiHi]
      simp only [execSaveXmms]
      have hOut1 : st0.rsp + (baseOut : Int) <
          (execSaveXmm st0 baseOut x).rsp + ((baseOut + VEC_SPILL_BYTES : Nat) : Int) ∨
          (execSaveXmm st0 baseOut x).rsp +
            (((baseOut + VEC_SPILL_BYTES) + vs.length * VEC_SPILL_BYTES : Nat) : Int) ≤
            st0.rsp + (baseOut : Int) := by
        left; simp only [execSaveXmm, VEC_SPILL_BYTES]; omega
      have hOut2 : st0.rsp + (baseOut : Int) + 8 <
          (execSaveXmm st0 baseOut x).rsp + ((baseOut + VEC_SPILL_BYTES : Nat) : Int) ∨
          (execSaveXmm st0 baseOut x).rsp +
            (((baseOut + VEC_SPILL_BYTES) + vs.length * VEC_SPILL_BYTES : Nat) : Int) ≤
            st0.rsp + (baseOut : Int) + 8 := by
        left; simp only [execSaveXmm, VEC_SPILL_BYTES]; omega
      rw [execSaveXmms_stack_outside vs (execSaveXmm st0 baseOut x) (baseOut + VEC_SPILL_BYTES) _ hOut1]
      rw [execSaveXmms_stack_outside vs (execSaveXmm st0 baseOut x) (baseOut + VEC_SPILL_BYTES) _ hOut2]
      simp only [execSaveXmm]
      have hNe8 : st0.rsp + (baseOut : Int) ≠ st0.rsp + (baseOut : Int) + 8 := by omega
      rw [writeStack_ne _ _ _ _ hNe8, writeStack_self, writeStack_self]
    | inr hInVs =>
      simp only [execRestoreXmms]
      have hRsp1 : stAfter1.rsp = st1.rsp := by
        simp only [stAfter1, st1, execRestoreXmm, execSaveXmm]; exact hRsp
      have hStack1 : ∀ a : Int, st1.rsp + ((baseOut + VEC_SPILL_BYTES : Nat) : Int) ≤ a →
          a < st1.rsp + (((baseOut + VEC_SPILL_BYTES) + vs.length * VEC_SPILL_BYTES : Nat) : Int) →
          stAfter1.stack a = (execSaveXmms st1 (baseOut + VEC_SPILL_BYTES) vs).stack a := by
        intro a hLo hHi
        have hLo0 : st0.rsp + (baseOut : Int) ≤ a := by
          simp only [st1, execSaveXmm, VEC_SPILL_BYTES] at hLo; omega
        have hHi0 : a < st0.rsp + ((baseOut + (v :: vs).length * VEC_SPILL_BYTES : Nat) : Int) := by
          simp only [st1, execSaveXmm, List.length_cons, VEC_SPILL_BYTES] at hHi ⊢; omega
        simpa [stAfter1, execRestoreXmm, execSaveXmms, st1] using hStackEq a hLo0 hHi0
      have hIh := ih st1 stAfter1 (baseOut + VEC_SPILL_BYTES) hNodupVs hRsp1 hStack1 x hInVs
      simpa [st1, execSaveXmm] using hIh

/-- **Theorem 3a (`win64_prologue_epilogue_preserves_callee_saved`)**:
    For any Win64 function with distinct `savedGprs` and `savedVecs`, and ANY arbitrary
    function body (which may clobber ALL GPRs, ALL XMMs, local stack slots, AND overwrite
    the entire 32-byte home/shadow space `[stPro.rsp, stPro.rsp + 32)` during nested calls),
    provided the body balances `rsp` and leaves the XMM spill band and saved-GPR band intact:
    `execWin64Epilogue` restores:
    - `stFinal.rsp = st0.rsp`,
    - `stFinal.rbp = st0.rbp`,
    - `∀ r ∈ savedGprs, stFinal.gprs r = st0.gprs r`, and
    - `∀ x ∈ savedVecs, stFinal.xmms x = st0.xmms x`! -/
theorem win64_prologue_epilogue_preserves_callee_saved
    (st0 stBody : Win64State) (savedGprs savedVecs : List Nat)
    (localBytes outArgBytes : Nat) (isLeaf : Bool)
    (hGprNodup : savedGprs.Nodup)
    (hVecNodup : savedVecs.Nodup)
    (hBodyRsp : stBody.rsp =
      (execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes isLeaf).rsp)
    (hXmmAreaIntact : ∀ a : Int,
      (execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes isLeaf).rsp +
        (win64BaseOut outArgBytes isLeaf : Int) ≤ a →
      a < (execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes isLeaf).rsp +
        ((win64BaseOut outArgBytes isLeaf + savedVecs.length * VEC_SPILL_BYTES : Nat) : Int) →
      stBody.stack a =
        (execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes isLeaf).stack a)
    (hGprAreaIntact : ∀ a : Int,
      (execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes isLeaf).rsp +
        (win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes isLeaf : Int) ≤ a →
      a < st0.rsp →
      stBody.stack a =
        (execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes isLeaf).stack a) :
    let stFinal := execWin64Epilogue stBody savedGprs savedVecs localBytes outArgBytes isLeaf
    stFinal.rsp = st0.rsp ∧
    stFinal.rbp = st0.rbp ∧
    (∀ r ∈ savedGprs, stFinal.gprs r = st0.gprs r) ∧
    (∀ x ∈ savedVecs, stFinal.xmms x = st0.xmms x) := by
  let baseOut := win64BaseOut outArgBytes isLeaf
  let subRsp := win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes isLeaf
  let stRbp := execPushRbp st0
  let stPushed := execPushGprs stRbp savedGprs
  let stSub := execSubRsp (execMovRbpRsp stPushed) subRsp
  let stPro := execSaveXmms stSub baseOut savedVecs
  -- Step 1: XMM restoration
  have hSubRsp : stSub.rsp = stPro.rsp := (execSaveXmms_rsp savedVecs stSub baseOut).symm
  have hBodySubRsp : stBody.rsp = stSub.rsp := by
    rw [hBodyRsp]; exact hSubRsp.symm
  have hXmmEq : ∀ a : Int, stSub.rsp + (baseOut : Int) ≤ a →
      a < stSub.rsp + ((baseOut + savedVecs.length * VEC_SPILL_BYTES : Nat) : Int) →
      stBody.stack a = (execSaveXmms stSub baseOut savedVecs).stack a := by
    intro a hLo hHi
    have hLo' : stPro.rsp + (baseOut : Int) ≤ a := by rw [← hSubRsp]; exact hLo
    have hHi' : a < stPro.rsp + ((baseOut + savedVecs.length * VEC_SPILL_BYTES : Nat) : Int) := by
      rw [← hSubRsp]; exact hHi
    exact hXmmAreaIntact a hLo' hHi'
  have hXmmsRestored := save_then_body_then_restore_xmms savedVecs stSub stBody baseOut
    hVecNodup hBodySubRsp hXmmEq
  -- Step 2: GPR + rbp restoration (using disjointness of XMM saves from GPR save band)
  let stAfterRestore := execRestoreXmms stBody baseOut savedVecs
  let stAfterAdd := execAddRsp stAfterRestore subRsp
  have hAddRsp : stAfterAdd.rsp = stPushed.rsp := by
    simp only [stAfterAdd, execAddRsp, stAfterRestore]
    rw [execRestoreXmms_rsp, hBodySubRsp]
    simp only [stSub, execSubRsp, execMovRbpRsp]
    omega
  have hSubGe : baseOut + savedVecs.length * VEC_SPILL_BYTES ≤ subRsp := by
    have h := win64SubRsp_ge_rawSub savedGprs.length savedVecs.length localBytes outArgBytes isLeaf
    unfold win64RawSub at h
    omega
  have hAddStack : ∀ a : Int, stPushed.rsp ≤ a → a < stRbp.rsp →
      stAfterAdd.stack a = stPushed.stack a := by
    intro a hLo hHi
    simp only [stAfterAdd, execAddRsp, stAfterRestore]
    rw [execRestoreXmms_stack]
    have hLoPro : stPro.rsp + (subRsp : Int) ≤ a := by
      rw [← hSubRsp]
      simp only [stSub, execSubRsp, execMovRbpRsp]
      omega
    have hHi0 : a < st0.rsp := by
      simp only [stRbp, execPushRbp] at hHi; omega
    rw [hGprAreaIntact a hLoPro hHi0]
    have hOut : a < stSub.rsp + (baseOut : Int) ∨
        stSub.rsp + ((baseOut + savedVecs.length * VEC_SPILL_BYTES : Nat) : Int) ≤ a := by
      right
      simp only [stSub, execSubRsp, execMovRbpRsp] at hLo ⊢
      omega
    change (execSaveXmms stSub baseOut savedVecs).stack a = stPushed.stack a
    rw [execSaveXmms_stack_outside savedVecs stSub baseOut a hOut]
    rfl
  have hPopGprs := push_then_body_then_pop_restores_gprs savedGprs stRbp stAfterAdd
    hGprNodup hAddRsp hAddStack
  have hRbpSlot : (execPopGprs stAfterAdd savedGprs.reverse).stack stRbp.rsp = st0.rbp := by
    rw [execPopGprs_stack]
    simp only [stAfterAdd, execAddRsp, stAfterRestore]
    rw [execRestoreXmms_stack]
    have hLoPro : stPro.rsp + (subRsp : Int) ≤ stRbp.rsp := by
      rw [← hSubRsp]
      simp only [stSub, execSubRsp, execMovRbpRsp, stPushed]
      rw [execPushGprs_rsp]
      omega
    have hHi0 : stRbp.rsp < st0.rsp := by
      simp only [stRbp, execPushRbp]; omega
    rw [hGprAreaIntact stRbp.rsp hLoPro hHi0]
    have hOut : stRbp.rsp < stSub.rsp + (baseOut : Int) ∨
        stSub.rsp + ((baseOut + savedVecs.length * VEC_SPILL_BYTES : Nat) : Int) ≤ stRbp.rsp := by
      right
      simp only [stSub, execSubRsp, execMovRbpRsp, stPushed]
      rw [execPushGprs_rsp]
      omega
    change (execSaveXmms stSub baseOut savedVecs).stack stRbp.rsp = st0.rbp
    rw [execSaveXmms_stack_outside savedVecs stSub baseOut stRbp.rsp hOut]
    simp only [stSub, execSubRsp, execMovRbpRsp, stPushed]
    rw [execPushGprs_stack_above savedGprs stRbp stRbp.rsp (Int.le_refl _)]
    simp [stRbp, execPushRbp, writeStack]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- rsp
    simp only [execWin64Epilogue, execPopRbp]
    change (execPopGprs stAfterAdd savedGprs.reverse).rsp + 8 = st0.rsp
    rw [hPopGprs.1]
    simp only [stRbp, execPushRbp]
    omega
  · -- rbp
    simp only [execWin64Epilogue, execPopRbp]
    change (execPopGprs stAfterAdd savedGprs.reverse).stack
      (execPopGprs stAfterAdd savedGprs.reverse).rsp = st0.rbp
    rw [hPopGprs.1]
    exact hRbpSlot
  · -- savedGprs
    intro r hr
    simp only [execWin64Epilogue, execPopRbp]
    change (execPopGprs stAfterAdd savedGprs.reverse).gprs r = st0.gprs r
    have hR := hPopGprs.2 r hr
    simpa [stRbp, execPushRbp] using hR
  · -- savedVecs
    intro x hx
    simp only [execWin64Epilogue, execPopRbp]
    change (execPopGprs stAfterAdd savedGprs.reverse).xmms x = st0.xmms x
    rw [execPopGprs_xmms]
    simp only [stAfterAdd, execAddRsp, stAfterRestore]
    have hX := hXmmsRestored x hx
    rw [hX]
    simp only [stSub, execSubRsp, execMovRbpRsp, stPushed]
    rw [execPushGprs_xmms]
    rfl

/-- **Theorem 3b (`win64_full_callee_saved_abi_preservation`)**:
    Canonical Win64 ABI instantiation proving preservation of EVERY Win64 non-volatile
    register: `rbx, rbp, rsi, rdi, r12, r13, r14, r15` and `xmm6..xmm15`, plus `rsp`. -/
theorem win64_full_callee_saved_abi_preservation
    (st0 stBody : Win64State) (localBytes outArgBytes : Nat) (isLeaf : Bool)
    (hBodyRsp : stBody.rsp =
      (execWin64Prologue st0 win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf).rsp)
    (hXmmAreaIntact : ∀ a : Int,
      (execWin64Prologue st0 win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf).rsp +
        (win64BaseOut outArgBytes isLeaf : Int) ≤ a →
      a < (execWin64Prologue st0 win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf).rsp +
        ((win64BaseOut outArgBytes isLeaf + win64CalleeXmms.length * VEC_SPILL_BYTES : Nat) : Int) →
      stBody.stack a =
        (execWin64Prologue st0 win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf).stack a)
    (hGprAreaIntact : ∀ a : Int,
      (execWin64Prologue st0 win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf).rsp +
        (win64SubRsp win64CalleeNonRbpGprs.length win64CalleeXmms.length localBytes outArgBytes isLeaf : Int) ≤ a →
      a < st0.rsp →
      stBody.stack a =
        (execWin64Prologue st0 win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf).stack a) :
    let stFinal := execWin64Epilogue stBody win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf
    stFinal.rsp = st0.rsp ∧
    stFinal.rbp = st0.rbp ∧
    stFinal.gprs REG_RBX = st0.gprs REG_RBX ∧
    stFinal.gprs REG_RSI = st0.gprs REG_RSI ∧
    stFinal.gprs REG_RDI = st0.gprs REG_RDI ∧
    stFinal.gprs REG_R12 = st0.gprs REG_R12 ∧
    stFinal.gprs REG_R13 = st0.gprs REG_R13 ∧
    stFinal.gprs REG_R14 = st0.gprs REG_R14 ∧
    stFinal.gprs REG_R15 = st0.gprs REG_R15 ∧
    (∀ x ∈ win64CalleeXmms, stFinal.xmms x = st0.xmms x) := by
  have h := win64_prologue_epilogue_preserves_callee_saved st0 stBody
    win64CalleeNonRbpGprs win64CalleeXmms localBytes outArgBytes isLeaf
    win64CalleeNonRbpGprs_nodup win64CalleeXmms_nodup hBodyRsp hXmmAreaIntact hGprAreaIntact
  rcases h with ⟨hRsp, hRbp, hGprs, hXmms⟩
  refine ⟨hRsp, hRbp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hXmms⟩
  · exact hGprs REG_RBX (by decide)
  · exact hGprs REG_RSI (by decide)
  · exact hGprs REG_RDI (by decide)
  · exact hGprs REG_R12 (by decide)
  · exact hGprs REG_R13 (by decide)
  · exact hGprs REG_R14 (by decide)
  · exact hGprs REG_R15 (by decide)

/-- **Negative Control 3a (`neg_forward_pop_corrupts_win64_callee_saved`)**:
    Popping Win64 callee-saved registers `[rbx, rdi]` in forward order instead of reverse
    LIFO order `[rdi, rbx]` swaps their values (`rbx` receives `rdi`'s entry value `777`
    instead of `333`), violating Win64 ABI callee-saved preservation! -/
theorem neg_forward_pop_corrupts_win64_callee_saved :
    let initGprs := updateNat (updateNat (fun _ => 0) REG_RBX 333) REG_RDI 777
    let st0 : Win64State :=
      { rsp := 1000, rbp := 2000, gprs := initGprs,
        xmms := fun _ => ⟨0, 0⟩, stack := fun _ => 0, probedAddrs := [] }
    let stPro := execWin64Prologue st0 [REG_RBX, REG_RDI] [] 0 32 false
    let subRsp := win64SubRsp 2 0 0 32 false
    let stBadEpi := execPopRbp (execPopGprs (execAddRsp stPro subRsp) [REG_RBX, REG_RDI])
    st0.gprs REG_RBX = 333 ∧
    st0.gprs REG_RDI = 777 ∧
    stBadEpi.gprs REG_RBX = 777 ∧
    stBadEpi.gprs REG_RDI = 333 ∧
    stBadEpi.gprs REG_RBX ≠ st0.gprs REG_RBX := by
  decide


/-! ============================================================================
    Part 4: `__chkstk` Guard-Page Probing Invariant (`N ≥ 4096`)
    ============================================================================ -/

/-- 4096-byte virtual memory page index using Euclidean floor division (`Int.ediv`). -/
def pageIdx (addr : Int) : Int :=
  addr / (WIN_PAGE_BYTES : Int)

theorem pageIdx_sub_page (addr : Int) :
    pageIdx (addr - (WIN_PAGE_BYTES : Int)) = pageIdx addr - 1 := by
  unfold pageIdx WIN_PAGE_BYTES
  change (addr - 4096) / 4096 = addr / 4096 - 1
  have hEq : addr - (4096 : Int) = addr + (-1) * (4096 : Int) := by omega
  rw [hEq, Int.add_mul_ediv_right addr (-1) (by decide : (4096 : Int) ≠ 0)]
  omega

theorem pageIdx_sub_k_pages (addr : Int) (k : Nat) :
    pageIdx (addr - (k : Int) * (WIN_PAGE_BYTES : Int)) = pageIdx addr - (k : Int) := by
  unfold pageIdx WIN_PAGE_BYTES
  change (addr - (k : Int) * 4096) / 4096 = addr / 4096 - (k : Int)
  have hEq : addr - (k : Int) * (4096 : Int) = addr + (-(k : Int)) * (4096 : Int) := by
    rw [Int.neg_mul]; omega
  rw [hEq, Int.add_mul_ediv_right addr (-(k : Int)) (by decide : (4096 : Int) ≠ 0)]
  omega

theorem pageIdx_mono {a b : Int} (hLe : a ≤ b) : pageIdx a ≤ pageIdx b := by
  unfold pageIdx WIN_PAGE_BYTES
  exact Int.ediv_le_ediv (by decide : (0 : Int) < 4096) hLe

/-- Exact number of 4096-byte probe iterations executed by `emit_win64_chkstk` for a
    frame allocation of `N ≥ 1` bytes: `ceil(N / 4096) = (N + 4095) / 4096`. -/
def chkstkProbeCount (frameSize : Nat) : Nat :=
  (frameSize + WIN_PAGE_BYTES - 1) / WIN_PAGE_BYTES

theorem chkstkProbeCount_pos {N : Nat} (hN : N ≥ WIN_PAGE_BYTES) :
    chkstkProbeCount N ≥ 1 := by
  unfold chkstkProbeCount WIN_PAGE_BYTES
  unfold WIN_PAGE_BYTES at hN
  omega

theorem chkstkProbeCount_covers (N : Nat) :
    chkstkProbeCount N * WIN_PAGE_BYTES ≥ N := by
  unfold chkstkProbeCount WIN_PAGE_BYTES
  omega

/-- Exact operational model of the probe loop in `emit_win64_chkstk`
    (`zed/backend/abi/inst_x64.zed` lines 302-311):
    ```
      loop:
        sub r11, 4096
        test [r11], r11       -- probe memory at r11
        cmp r11, r10          -- target = base - N
        ja loop               -- continue while r11 > target
    ```
    Generates the chronological list of probed addresses `[base - 4096, base - 8192, ...]`. -/
def chkstkLoopAux (r11 target : Int) : Nat → List Int
  | 0 => []
  | fuel + 1 =>
    let r11' := r11 - (WIN_PAGE_BYTES : Int)
    if r11' > target then
      r11' :: chkstkLoopAux r11' target fuel
    else
      [r11']

/-- Exact operational model of `emit_win64_chkstk` (`zed/backend/abi/inst_x64.zed` lines 266-331)
    invoked via `mov eax, frameSize; call __chkstk` BEFORE `sub rsp, rax`:
    1. `call __chkstk` pushes return address (`rsp_in = base - 8`).
    2. `sub rsp, 16; mov [rsp], r10; mov [rsp+8], r11` saves `r10` and `r11`.
    3. `lea r10, [rsp+24]; sub r10, rax` sets `r10 := base - frameSize` (`24 = 16 + 8`).
    4. `lea r11, [rsp+24]` sets `r11 := base`.
    5. Runs the 4096-byte downward probe loop (`test [r11], r11`), appending probed addresses.
    6. `mov r10, [rsp]; mov r11, [rsp+8]; add rsp, 16; ret` restores `r10`, `r11`, and `rsp = base`. -/
def execWin64Chkstk (st : Win64State) (frameSize : Nat) : Win64State :=
  let base := st.rsp
  let rspIn := base - 8
  let rspLocal := rspIn - 16
  let s1 := writeStack st.stack rspLocal (st.gprs REG_R10)
  let s2 := writeStack s1 (rspLocal + 8) (st.gprs REG_R11)
  let r10Base := rspLocal + CHKSTK_RET_DISP
  let target := r10Base - (frameSize : Int)
  let r11Base := rspLocal + CHKSTK_RET_DISP
  let probes := chkstkLoopAux r11Base target (chkstkProbeCount frameSize)
  let restoredR10 := s2 rspLocal
  let restoredR11 := s2 (rspLocal + 8)
  let gprs1 := updateNat st.gprs REG_R10 restoredR10
  let gprs2 := updateNat gprs1 REG_R11 restoredR11
  { st with
    rsp := rspLocal + 16 + 8,
    gprs := gprs2,
    stack := s2,
    probedAddrs := st.probedAddrs ++ probes }

/-- Complete Win64 stack-allocation step matching `build_x64_alloc`
    (`zed/backend/abi/call_frame.zed` lines 110-116):
    if `frameSize ≥ 4096`, calls `execWin64Chkstk` FIRST and ONLY THEN executes `sub rsp, rax`. -/
def execWin64Alloc (st : Win64State) (frameSize : Nat) : Win64State :=
  if win64NeedsChkstk frameSize then
    execSubRsp (execWin64Chkstk st frameSize) frameSize
  else
    execSubRsp st frameSize

/-- **Theorem 4a (`chkstk_preserves_rsp_and_regs`)**:
    `execWin64Chkstk` restores `rsp`, `rbp`, `gprs` (including `r10`, `r11`, `rax`, and all
    callee-saved GPRs), and `xmms` identically to their pre-call values, and leaves all stack
    memory at or above `st.rsp` untouched! -/
theorem chkstk_preserves_rsp_and_regs (st : Win64State) (frameSize : Nat) :
    let stAfter := execWin64Chkstk st frameSize
    stAfter.rsp = st.rsp ∧
    stAfter.rbp = st.rbp ∧
    (∀ r : Nat, stAfter.gprs r = st.gprs r) ∧
    stAfter.xmms = st.xmms ∧
    (∀ a : Int, st.rsp ≤ a → stAfter.stack a = st.stack a) := by
  refine ⟨?_, rfl, ?_, rfl, ?_⟩
  · simp only [execWin64Chkstk]; omega
  · intro r
    simp only [execWin64Chkstk]
    have hNe : st.rsp - 8 - 16 ≠ st.rsp - 8 - 16 + 8 := by omega
    rw [writeStack_ne _ _ _ _ hNe, writeStack_self, writeStack_self]
    by_cases h11 : r = REG_R11
    · subst h11
      rw [updateNat_self]
    · rw [updateNat_ne _ REG_R11 r _ h11]
      by_cases h10 : r = REG_R10
      · subst h10
        rw [updateNat_self]
      · rw [updateNat_ne _ REG_R10 r _ h10]
  · intro a hGe
    simp only [execWin64Chkstk]
    have hNe1 : a ≠ st.rsp - 8 - 16 + 8 := by omega
    have hNe2 : a ≠ st.rsp - 8 - 16 := by omega
    rw [writeStack_ne _ _ _ _ hNe1, writeStack_ne _ _ _ _ hNe2]

/-- Closed-form characterization of `chkstkLoopAux` when `fuel` matches the exact trip count:
    for `fuel = k + 1` with `r11 - k * 4096 > target` and `r11 - (k + 1) * 4096 ≤ target`,
    `chkstkLoopAux r11 target (k + 1)` produces the exact descending list
    `[r11 - 1 * 4096, r11 - 2 * 4096, ..., r11 - (k + 1) * 4096]`. -/
def expectedProbes (base : Int) (count : Nat) : List Int :=
  (List.range count).map (fun i => base - ((i + 1 : Nat) : Int) * (WIN_PAGE_BYTES : Int))

private theorem expectedProbes_succ (base : Int) (k : Nat) :
    expectedProbes base (k + 1) =
      (base - (WIN_PAGE_BYTES : Int)) :: expectedProbes (base - (WIN_PAGE_BYTES : Int)) k := by
  unfold expectedProbes
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  constructor
  · simp [WIN_PAGE_BYTES]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, WIN_PAGE_BYTES]
    omega

private theorem chkstkLoopAux_eq_expectedProbes :
    ∀ (k : Nat) (r11 target : Int),
      r11 - (k : Int) * (WIN_PAGE_BYTES : Int) > target →
      r11 - ((k + 1 : Nat) : Int) * (WIN_PAGE_BYTES : Int) ≤ target →
      chkstkLoopAux r11 target (k + 1) = expectedProbes r11 (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro r11 target _ hStop
    simp only [chkstkLoopAux, expectedProbes, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil]
    have hNotGt : ¬ (r11 - (WIN_PAGE_BYTES : Int) > target) := by
      unfold WIN_PAGE_BYTES at hStop ⊢
      omega
    simp [hNotGt]
  | succ k ih =>
    intro r11 target hCont hStop
    have hFirstGt : r11 - (WIN_PAGE_BYTES : Int) > target := by
      unfold WIN_PAGE_BYTES at hCont ⊢
      omega
    simp only [chkstkLoopAux, hFirstGt, ↓reduceIte]
    rw [expectedProbes_succ]
    congr 1
    apply ih (r11 - (WIN_PAGE_BYTES : Int)) target
    · unfold WIN_PAGE_BYTES at hCont ⊢
      omega
    · unfold WIN_PAGE_BYTES at hStop ⊢
      omega

/-- Exact probe list produced by `execWin64Chkstk` for any `N ≥ 4096`. -/
theorem chkstk_probedAddrs_exact (st : Win64State) (N : Nat) (hN : N ≥ WIN_PAGE_BYTES) :
    (execWin64Chkstk st N).probedAddrs =
      st.probedAddrs ++ expectedProbes st.rsp (chkstkProbeCount N) := by
  simp only [execWin64Chkstk]
  have hBaseEq : st.rsp - 8 - 16 + CHKSTK_RET_DISP = st.rsp := by
    unfold CHKSTK_RET_DISP; omega
  rw [hBaseEq]
  have hPos := chkstkProbeCount_pos hN
  have hCnt : chkstkProbeCount N = (chkstkProbeCount N - 1) + 1 := by omega
  rw [hCnt]
  congr 1
  apply chkstkLoopAux_eq_expectedProbes (chkstkProbeCount N - 1) st.rsp (st.rsp - (N : Int))
  · unfold chkstkProbeCount WIN_PAGE_BYTES
    unfold WIN_PAGE_BYTES at hN
    omega
  · unfold chkstkProbeCount WIN_PAGE_BYTES
    unfold WIN_PAGE_BYTES at hN
    omega

/-- **Theorem 4b (`chkstk_probes_before_rsp_adjust`)**:
    In `execWin64Alloc st N` for any `N ≥ 4096`, the `__chkstk` probe phase completes
    strictly BEFORE `sub rsp, rax` lowers `rsp` from `st.rsp` to `st.rsp - N`:
    - after `execWin64Chkstk st N`, `rsp` is still `st.rsp` and all `chkstkProbeCount N`
      probes are already recorded;
    - after `execWin64Alloc st N`, `rsp = st.rsp - N` and no further probes are added. -/
theorem chkstk_probes_before_rsp_adjust (st : Win64State) (N : Nat) (hN : N ≥ WIN_PAGE_BYTES) :
    let stProbed := execWin64Chkstk st N
    let stAlloc := execWin64Alloc st N
    stProbed.rsp = st.rsp ∧
    stProbed.probedAddrs = st.probedAddrs ++ expectedProbes st.rsp (chkstkProbeCount N) ∧
    stAlloc.rsp = st.rsp - (N : Int) ∧
    stAlloc.probedAddrs = stProbed.probedAddrs := by
  have hNeeds : win64NeedsChkstk N = true := by
    unfold win64NeedsChkstk
    exact decide_eq_true hN
  have hPres := chkstk_preserves_rsp_and_regs st N
  have hExact := chkstk_probedAddrs_exact st N hN
  refine ⟨hPres.1, hExact, ?_, ?_⟩
  · simp only [execWin64Alloc, hNeeds, ↓reduceIte, execSubRsp]
    rw [hPres.1]
  · simp only [execWin64Alloc, hNeeds, ↓reduceIte, execSubRsp]

/-- **Theorem 4c (`chkstk_probe_pages_strictly_sequential`)**:
    The page indices of the addresses probed by `execWin64Chkstk` descend strictly by 1 page
    per iteration: `[pageIdx st.rsp - 1, pageIdx st.rsp - 2, ..., pageIdx st.rsp - K]`. -/
theorem chkstk_probe_pages_strictly_sequential (base : Int) (count : Nat) :
    (expectedProbes base count).map pageIdx =
      (List.range count).map (fun i => pageIdx base - ((i + 1 : Nat) : Int)) := by
  unfold expectedProbes
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  exact pageIdx_sub_k_pages base (i + 1)

/-- **Theorem 4d (`chkstk_touches_every_intervening_guard_page`)**:
    For ANY stack pointer `st.rsp : Int`, ANY frame size `N ≥ 4096`, and ANY intervening
    4096-byte page `p : Int` with `pageIdx (st.rsp - N) ≤ p ∧ p < pageIdx st.rsp`,
    `p` is strictly present in the page indices probed by `execWin64Chkstk st N`! -/
theorem chkstk_touches_every_intervening_guard_page
    (st : Win64State) (N : Nat) (hN : N ≥ WIN_PAGE_BYTES)
    (p : Int) (hLo : pageIdx (st.rsp - (N : Int)) ≤ p) (hHi : p < pageIdx st.rsp) :
    p ∈ (execWin64Chkstk st N).probedAddrs.map pageIdx := by
  rw [chkstk_probedAddrs_exact st N hN, List.map_append, List.mem_append]
  right
  rw [chkstk_probe_pages_strictly_sequential, List.mem_map]
  let idx : Nat := Int.toNat (pageIdx st.rsp - p - 1)
  have hCov : chkstkProbeCount N * WIN_PAGE_BYTES ≥ N := chkstkProbeCount_covers N
  have hPageCov : pageIdx st.rsp - (chkstkProbeCount N : Int) ≤ pageIdx (st.rsp - (N : Int)) := by
    have hAddrLe : st.rsp - (chkstkProbeCount N : Int) * (WIN_PAGE_BYTES : Int) ≤ st.rsp - (N : Int) := by
      have : (N : Int) ≤ (chkstkProbeCount N : Int) * (WIN_PAGE_BYTES : Int) := by
        exact_mod_cast hCov
      omega
    have hM := pageIdx_mono hAddrLe
    rwa [pageIdx_sub_k_pages] at hM
  refine ⟨idx, ?_, ?_⟩
  · rw [List.mem_range]
    have : (idx : Int) = pageIdx st.rsp - p - 1 := Int.toNat_of_nonneg (by omega)
    omega
  · have : (idx : Int) = pageIdx st.rsp - p - 1 := Int.toNat_of_nonneg (by omega)
    omega

/-- Windows Virtual Memory Guard-Page Stack-Growth State Machine:
    - `committedLowPage` is the lowest currently committed 4096-byte stack page.
    - The page immediately below it (`committedLowPage - 1`) is `PAGE_GUARD`.
    - Probing an address on page `p`:
      * if `p ≥ committedLowPage`: already committed, succeeds without moving the frontier;
      * if `p = committedLowPage - 1`: touches `PAGE_GUARD`, commits page `p` (new frontier `p`);
      * if `p < committedLowPage - 1`: SKIPS `PAGE_GUARD`, hits `PAGE_NOACCESS` → fault (`none`)! -/
def guardStep (committedLowPage : Int) (probeAddr : Int) : Option Int :=
  let p := pageIdx probeAddr
  if p ≥ committedLowPage then
    some committedLowPage
  else if p = committedLowPage - 1 then
    some p
  else
    none

/-- Runs the Windows guard-page state machine across a chronological sequence of memory probes. -/
def runGuardProbes (committedLowPage : Int) : List Int → Option Int
  | [] => some committedLowPage
  | addr :: rest =>
    match guardStep committedLowPage addr with
    | none => none
    | some nextLow => runGuardProbes nextLow rest

private theorem runGuardProbes_expectedProbes :
    ∀ (count : Nat) (base : Int),
      runGuardProbes (pageIdx base) (expectedProbes base count) =
        some (pageIdx base - (count : Int)) := by
  intro count
  induction count with
  | zero =>
    intro base
    simp [expectedProbes, runGuardProbes]
  | succ k ih =>
    intro base
    rw [expectedProbes_succ]
    simp only [runGuardProbes, guardStep, pageIdx_sub_page]
    have hNotGe : ¬ (pageIdx base - 1 ≥ pageIdx base) := by omega
    simp only [hNotGe, ↓reduceIte]
    have hIh := ih (base - (WIN_PAGE_BYTES : Int))
    rw [pageIdx_sub_page] at hIh
    rw [hIh]
    congr 1
    push_cast
    omega

/-- **Theorem 4e (`chkstk_guard_stack_commit_sound`)**:
    Starting with `committedLowPage = pageIdx st.rsp`, executing `execWin64Chkstk st N`
    (with empty initial probe log) for ANY frame `N ≥ 4096`:
    1. NEVER skips a `PAGE_GUARD` page (never faults, returns `some finalLow`), AND
    2. lowers the committed stack frontier to `finalLow ≤ pageIdx (st.rsp - N)`, so the
       subsequent `sub rsp, rax` lands strictly inside committed stack memory! -/
theorem chkstk_guard_stack_commit_sound (st : Win64State) (N : Nat)
    (hN : N ≥ WIN_PAGE_BYTES) (hEmpty : st.probedAddrs = []) :
    ∃ finalLow : Int,
      runGuardProbes (pageIdx st.rsp) (execWin64Chkstk st N).probedAddrs = some finalLow ∧
      finalLow ≤ pageIdx (st.rsp - (N : Int)) := by
  rw [chkstk_probedAddrs_exact st N hN, hEmpty, List.nil_append]
  refine ⟨pageIdx st.rsp - (chkstkProbeCount N : Int), ?_, ?_⟩
  · exact runGuardProbes_expectedProbes (chkstkProbeCount N) st.rsp
  · have hCov : chkstkProbeCount N * WIN_PAGE_BYTES ≥ N := chkstkProbeCount_covers N
    have hAddrLe : st.rsp - (chkstkProbeCount N : Int) * (WIN_PAGE_BYTES : Int) ≤ st.rsp - (N : Int) := by
      have : (N : Int) ≤ (chkstkProbeCount N : Int) * (WIN_PAGE_BYTES : Int) := by
        exact_mod_cast hCov
      omega
    have hM := pageIdx_mono hAddrLe
    rwa [pageIdx_sub_k_pages] at hM

/-- **Theorem 4f (`win64_large_frame_prologue_sound`)**:
    End-to-end Win64 large-frame soundness theorem combining all three pillars:
    For any Win64 function entered via `call` (`st0.rsp % 16 = 8`, empty probe log) whose
    synthesized frame size `subRsp ≥ 4096`:
    1. `__chkstk` probes strictly BEFORE `sub rsp, rax` and commits through `pageIdx stPro.rsp`
       without faulting the Windows guard-page state machine;
    2. every intervening guard page `p ∈ [pageIdx stPro.rsp, pageIdx stBeforeAlloc.rsp)` is
       strictly touched;
    3. the resulting `rsp` is 16-byte aligned (`rsp % 16 = 0`);
    4. for non-leaf functions, the 32-byte home/shadow space `[rsp, rsp + 32)` is disjoint from
       all XMM and GPR save slots. -/
theorem win64_large_frame_prologue_sound
    (st0 : Win64State) (savedGprs savedVecs : List Nat)
    (localBytes outArgBytes : Nat)
    (hEntryAlign : st0.rsp % 16 = 8)
    (hEmpty : st0.probedAddrs = [])
    (hLarge : win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes false ≥ WIN_PAGE_BYTES) :
    let stBeforeAlloc := execMovRbpRsp (execPushGprs (execPushRbp st0) savedGprs)
    let subRsp := win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes false
    let stAlloc := execWin64Alloc stBeforeAlloc subRsp
    let stPro := execSaveXmms stAlloc (win64BaseOut outArgBytes false) savedVecs
    (∃ finalLow : Int,
      runGuardProbes (pageIdx stBeforeAlloc.rsp)
        (execWin64Chkstk stBeforeAlloc subRsp).probedAddrs = some finalLow ∧
      finalLow ≤ pageIdx stPro.rsp) ∧
    (∀ p : Int, pageIdx stPro.rsp ≤ p → p < pageIdx stBeforeAlloc.rsp →
      p ∈ (execWin64Chkstk stBeforeAlloc subRsp).probedAddrs.map pageIdx) ∧
    stPro.rsp % 16 = 0 ∧
    (∀ a : Int, stPro.rsp ≤ a → a < stPro.rsp + (WIN64_SHADOW_BYTES : Int) →
      a < stPro.rsp + (win64BaseOut outArgBytes false : Int)) := by
  let stBeforeAlloc := execMovRbpRsp (execPushGprs (execPushRbp st0) savedGprs)
  let subRsp := win64SubRsp savedGprs.length savedVecs.length localBytes outArgBytes false
  let stAlloc := execWin64Alloc stBeforeAlloc subRsp
  let stPro := execSaveXmms stAlloc (win64BaseOut outArgBytes false) savedVecs
  have hNeeds : win64NeedsChkstk subRsp = true := by
    unfold win64NeedsChkstk
    exact decide_eq_true hLarge
  have hPushProbes : ∀ (rs : List Nat) (s : Win64State),
      (execPushGprs s rs).probedAddrs = s.probedAddrs := by
    intro rs
    induction rs with
    | nil => intro s; rfl
    | cons r t ih =>
      intro s
      rw [execPushGprs_cons, ih (execPushGpr s r)]
      rfl
  have hBeforeEmpty : stBeforeAlloc.probedAddrs = [] := by
    simp only [stBeforeAlloc, execMovRbpRsp]
    rw [hPushProbes]
    exact hEmpty
  have hChkPres := chkstk_preserves_rsp_and_regs stBeforeAlloc subRsp
  have hProRspEq : stPro.rsp = stBeforeAlloc.rsp - (subRsp : Int) := by
    simp only [stPro, stAlloc]
    rw [execSaveXmms_rsp]
    simp only [execWin64Alloc, hNeeds, ↓reduceIte, execSubRsp]
    rw [hChkPres.1]
  have hProRspEqStd :
      stPro.rsp = (execWin64Prologue st0 savedGprs savedVecs localBytes outArgBytes false).rsp := by
    rw [hProRspEq, win64_prologue_rsp]
    simp only [stBeforeAlloc, execMovRbpRsp, execPushRbp, WORD_BYTES]
    rw [execPushGprs_rsp]
    push_cast
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hProRspEq]
    exact chkstk_guard_stack_commit_sound stBeforeAlloc subRsp hLarge hBeforeEmpty
  · intro p hLo hHi
    rw [hProRspEq] at hLo
    exact chkstk_touches_every_intervening_guard_page stBeforeAlloc subRsp hLarge p hLo hHi
  · rw [hProRspEqStd]
    exact win64_prologue_call_align16 st0 savedGprs savedVecs localBytes outArgBytes false hEntryAlign
  · intro a hLo hHi
    have hShadow := win64BaseOut_shadow_ge32 outArgBytes
    omega

/-- **Negative Control 4a (`neg_skip_page_8192_faults_guard_page`)**:
    Probing with an 8192-byte stride instead of 4096 bytes for an 8192-byte frame skips
    the guard page `pageIdx base - 1`, causing the Windows guard-page state machine to
    fault (`none` / `STATUS_ACCESS_VIOLATION`)! -/
theorem neg_skip_page_8192_faults_guard_page :
    let base : Int := 65536
    let badProbes : List Int := [base - 8192]
    runGuardProbes (pageIdx base) badProbes = none ∧
    runGuardProbes (pageIdx base) (expectedProbes base (chkstkProbeCount 8192)) = some 14 := by
  decide

/-- **Negative Control 4b (`neg_sub_rsp_without_chkstk_uncommitted`)**:
    Executing `sub rsp, 8192` directly without `__chkstk` performs zero probes, leaving
    the committed stack frontier at `pageIdx base = 16` while `rsp` moves to page `14 < 16`
    (uncommitted memory, skipping guard page `15`)! -/
theorem neg_sub_rsp_without_chkstk_uncommitted :
    let base : Int := 65536
    let committedLow := pageIdx base
    let targetPage := pageIdx (base - 8192)
    runGuardProbes committedLow [] = some 16 ∧
    targetPage = 14 ∧
    targetPage < committedLow - 1 := by
  decide


/-! ============================================================================
    Zero-Trust Axiom Audits (`#print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64CalleeGprMask_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64CalleeGprMask_iff

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64CalleeVecMask_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64CalleeVecMask_iff

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64_prologue_call_align16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64_prologue_call_align16

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64_xmm_save_slot_align16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64_xmm_save_slot_align16

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64_call_entry_and_return_align16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64_call_entry_and_return_align16

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64_shadow_space_disjoint_from_saves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64_shadow_space_disjoint_from_saves

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64_prologue_epilogue_preserves_callee_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64_prologue_epilogue_preserves_callee_saved

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64_full_callee_saved_abi_preservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64_full_callee_saved_abi_preservation

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.chkstk_preserves_rsp_and_regs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.chkstk_preserves_rsp_and_regs

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.chkstk_probes_before_rsp_adjust' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.chkstk_probes_before_rsp_adjust

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.chkstk_probe_pages_strictly_sequential' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.chkstk_probe_pages_strictly_sequential

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.chkstk_touches_every_intervening_guard_page' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.chkstk_touches_every_intervening_guard_page

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.chkstk_guard_stack_commit_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.chkstk_guard_stack_commit_sound

/--
info: 'ZedVerify.Win64AbiShadowChkstkSound.win64_large_frame_prologue_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Win64AbiShadowChkstkSound.win64_large_frame_prologue_sound

end ZedVerify.Win64AbiShadowChkstkSound
