/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (Proof #306):
  Win64 PE/COFF64 Hidden `sret` in `rcx` Argument-Shift ABI & `.pdata`/`.xdata` SEH Unwind Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Coff64Win64SretUnwindSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) formally proving the Win64 `x86_64-windows`
  ABI lowering (`zed/backend/x64_full/win64_abi_lower.zed`) and PE/COFF64 SEH
  `.pdata`/`.xdata` synthesis (`zed/backend/x64_full/coff64_pdata.zed`,
  `zed/backend/abi/seh_cfi.zed`):

    Part 1 — Win64 Hidden `sret` in `rcx` Argument-Shift Bijection & Shadow Space
      - Exact positional register/stack mapping under Win64 x86-64 ABI:
        hidden `sret` pointer occupies slot 0 (`rcx`), shifting explicit parameters
        `(a0, a1, a2, a3, a4, ...)` to `(rdx, r8, r9, [rsp+32], [rsp+40], ...)`
        (and `f64` params to `(xmm1, xmm2, xmm3, [rsp+32], [rsp+40], ...)`)
      - Explicit left- and right-inverse bijection between explicit parameter index
        `k : Nat` and non-`rcx` Win64 argument locations (`rdx, r8, r9, [rsp+32+8*m]`)
      - Mixed GPR/F64 signature injectivity and strict disjointness from `rcx`/`xmm0`
      - 32-byte shadow space `[rsp+0 .. rsp+32)` disjointness and pairwise disjoint
        8-byte stack argument slots
      - Caller `[rsp_call + 32 + 8*m]` to callee `[rbp + 48 + 8*m]` correspondence
      - 16-byte `S1Word` `{rax, rdx}` caller-reload round-trip soundness

    Part 2 — Win64 Frame Layout, 16-Byte Stack Alignment & Disjoint Frame Regions
      - Exact formalization of `win64_plan_frame` (`alignPad`, shadow space, outgoing
        stack args, 16-byte `sret` buffer, 16-byte aligned `xmm6..xmm15` save slots,
        spill slots, and `sub_rsp`)
      - Proof that `rsp` is strictly 16-byte aligned at every call site given Win64
        entry alignment (`rsp_entry % 16 = 8` after `call`)
      - Proof that `sret_rsp_off % 16 = 0`, `xmm_rsp_base % 16 = 0`, `sub_rsp % 8 = 0`,
        and `shadow_bytes = 32` whenever any call/sret/out-stack arg is present
      - Proof that all 5 frame sub-regions (shadow, out-args, `sret`, XMM saves, spills)
        are pairwise disjoint and contained in `[0, sub_rsp)`

    Part 3 — Win64 `.pdata`/`.xdata` SEH Unwind Opcodes & Exact Frame-Delta Inversion
      - Exact byte-level `UNWIND_CODE` encoding & decoding for `UWOP_PUSH_NONVOL` (0),
        `UWOP_ALLOC_LARGE` (1, both 16-bit scaled and 32-bit unscaled), `UWOP_ALLOC_SMALL` (2),
        `UWOP_SAVE_XMM128` (8), and `UWOP_SAVE_XMM128_FAR` (9)
      - Complete encode/decode round-trip theorems for all 3 allocation tiers
        (`8..128`, `136..524280`, `524288..<2^32`) and both XMM save tiers
      - Exact prologue/unwind frame-delta inversion in both `Nat` and 64-bit `BitVec 64`:
        `(rsp_entry - prologDelta) + unwindDelta = rsp_entry`
      - Full machine-state preservation: executing canonical Win64 prologue
        (`push rbp; mov rbp, rsp; push cg...; sub rsp, N; movaps [rsp+disp], xmm...`)
        followed by the SEH virtual unwinder restores exact caller `rsp`, all pushed
        non-volatile GPRs, and all saved non-volatile XMMs
      - Mid-prologue partial-unwind soundness: descending `UNWIND_CODE` offset
        monotonicity and exact prefix inversion at every prologue instruction boundary
      - `.pdata` 12-byte `RUNTIME_FUNCTION` framing and `.xdata` 4-byte alignment
        for both even and odd `UNWIND_CODE` slot counts

    Part 4 — Explicit Fail-Closed Negative Controls (`¬ ...`) & Concrete Witnesses
      - Unshifted `sret` collision with `rcx`, missing shadow space, unaligned frame,
        non-8-byte allocation failure, non-descending offset rejection, unpadded odd
        `.xdata` misalignment, and kernel-checked concrete witnesses

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Coff64Win64SretUnwindSound.lean
-/

namespace ZedVerify.Coff64Win64SretUnwindSound

/-! ============================================================================
    Section 0: Win64 x86-64 Architectural Machine Model
    ============================================================================ -/

/-- Architectural x86-64 64-bit general-purpose register (`0..15`). -/
abbrev Reg := Fin 16

/-- Architectural x86-64 128-bit XMM register (`0..15`). -/
abbrev XmmReg := Fin 16

/-- 64-bit machine word. -/
abbrev Word64 := BitVec 64

/-- 128-bit XMM vector value. -/
abbrev Vec128 := BitVec 128

/-- Architectural x86-64 GPR indices matching `inst.REG`. -/
def rRAX : Reg := ⟨0, by decide⟩
def rRCX : Reg := ⟨1, by decide⟩
def rRDX : Reg := ⟨2, by decide⟩
def rRBX : Reg := ⟨3, by decide⟩
def rRSP : Reg := ⟨4, by decide⟩
def rRBP : Reg := ⟨5, by decide⟩
def rRSI : Reg := ⟨6, by decide⟩
def rRDI : Reg := ⟨7, by decide⟩
def rR8  : Reg := ⟨8, by decide⟩
def rR9  : Reg := ⟨9, by decide⟩
def rR10 : Reg := ⟨10, by decide⟩
def rR11 : Reg := ⟨11, by decide⟩
def rR12 : Reg := ⟨12, by decide⟩
def rR13 : Reg := ⟨13, by decide⟩
def rR14 : Reg := ⟨14, by decide⟩
def rR15 : Reg := ⟨15, by decide⟩

/-- Architectural x86-64 XMM argument register indices. -/
def xmm0 : XmmReg := ⟨0, by decide⟩
def xmm1 : XmmReg := ⟨1, by decide⟩
def xmm2 : XmmReg := ⟨2, by decide⟩
def xmm3 : XmmReg := ⟨3, by decide⟩
def xmm6 : XmmReg := ⟨6, by decide⟩
def xmm7 : XmmReg := ⟨7, by decide⟩

/-- Win64 ABI architectural constants matching `WIN64_LOWER` in `win64_abi_lower.zed`. -/
def win64ShadowBytes : Nat := 32
def win64RegArgSlots : Nat := 4
def win64SlotBytes   : Nat := 8
def win64AlignBytes  : Nat := 16
def win64InStackRbp  : Nat := 48
def win64ChkstkMin   : Nat := 4096

/-- Win64 non-volatile GPR predicate (`rbx, rbp, rsi, rdi, r12..r15`). -/
def isWin64NonVolGpr (r : Reg) : Bool :=
  r == rRBX || r == rRBP || r == rRSI || r == rRDI || r.val >= 12

/-- Win64 non-volatile XMM predicate (`xmm6..xmm15`). -/
def isWin64NonVolXmm (x : XmmReg) : Bool :=
  x.val >= 6

/-! ============================================================================
    Part 1: Win64 Hidden `sret` in `rcx` Argument-Shift Bijection & Shadow Space
    ============================================================================ -/

/-- Parameter register class in Zed Win64 lowering (`i64`/ptr vs `f64`). -/
inductive ParamTy where
  | gpr
  | f64
deriving DecidableEq, Repr

/-- Win64 call argument placement: GPR register, XMM register, or `[rsp + off]`. -/
inductive ArgLoc where
  | gpr (r : Reg)
  | xmm (x : XmmReg)
  | stack (rspOff : Nat)
deriving DecidableEq, Repr

/-- Win64 shared positional GPR argument register for slot `0..3`: `rcx, rdx, r8, r9`. -/
def win64GprArgReg : Fin 4 → Reg
  | ⟨0, _⟩ => rRCX
  | ⟨1, _⟩ => rRDX
  | ⟨2, _⟩ => rR8
  | ⟨3, _⟩ => rR9

/-- Win64 shared positional XMM argument register for slot `0..3`: `xmm0..xmm3`. -/
def win64XmmArgReg : Fin 4 → XmmReg
  | ⟨0, _⟩ => xmm0
  | ⟨1, _⟩ => xmm1
  | ⟨2, _⟩ => xmm2
  | ⟨3, _⟩ => xmm3

/-- Hidden `sret` destination pointer location for 16-byte `S1Word` C returns. -/
def win64SretLoc : ArgLoc := ArgLoc.gpr rRCX

/-- Exact Win64 argument location for explicit parameter index `k` (`0`-based),
    matching `win64_emit_call` in `zed/backend/x64_full/win64_abi_lower.zed`. -/
def win64ArgLoc (isSret : Bool) (ty : ParamTy) (k : Nat) : ArgLoc :=
  let ws := k + if isSret then 1 else 0
  if h : ws < win64RegArgSlots then
    match ty with
    | .gpr => ArgLoc.gpr (win64GprArgReg ⟨ws, h⟩)
    | .f64 => ArgLoc.xmm (win64XmmArgReg ⟨ws, h⟩)
  else
    ArgLoc.stack (win64ShadowBytes + (ws - win64RegArgSlots) * win64SlotBytes)

/-- Theorem 1.1: Under Win64 hidden `sret`, explicit GPR params `(a0, a1, a2, a3, ...)`
    shift exactly to `(rdx, r8, r9, [rsp+32], [rsp+40], ...)`. -/
theorem win64_sret_gpr_arg0 : win64ArgLoc true .gpr 0 = ArgLoc.gpr rRDX := rfl
theorem win64_sret_gpr_arg1 : win64ArgLoc true .gpr 1 = ArgLoc.gpr rR8 := rfl
theorem win64_sret_gpr_arg2 : win64ArgLoc true .gpr 2 = ArgLoc.gpr rR9 := rfl
theorem win64_sret_gpr_arg3 : win64ArgLoc true .gpr 3 = ArgLoc.stack 32 := rfl

theorem win64_sret_gpr_stack_shift (m : Nat) :
    win64ArgLoc true .gpr (3 + m) = ArgLoc.stack (32 + m * 8) := by
  unfold win64ArgLoc win64RegArgSlots win64ShadowBytes win64SlotBytes
  have hnot : ¬ (3 + m + 1 < 4) := by omega
  simp [hnot]

/-- Theorem 1.2: Under Win64 hidden `sret`, explicit `f64` params `(a0, a1, a2, a3+m)`
    shift exactly to `(xmm1, xmm2, xmm3, [rsp+32+8*m])` (shared positional slots). -/
theorem win64_sret_f64_arg0 : win64ArgLoc true .f64 0 = ArgLoc.xmm xmm1 := rfl
theorem win64_sret_f64_arg1 : win64ArgLoc true .f64 1 = ArgLoc.xmm xmm2 := rfl
theorem win64_sret_f64_arg2 : win64ArgLoc true .f64 2 = ArgLoc.xmm xmm3 := rfl

theorem win64_sret_f64_stack_shift (m : Nat) :
    win64ArgLoc true .f64 (3 + m) = ArgLoc.stack (32 + m * 8) := by
  unfold win64ArgLoc win64RegArgSlots win64ShadowBytes win64SlotBytes
  have hnot : ¬ (3 + m + 1 < 4) := by omega
  simp [hnot]

/-- Theorem 1.3: Hidden `sret` in `rcx` is strictly disjoint from EVERY explicit parameter
    location (both GPR and F64, register and stack). -/
theorem win64_sret_disjoint_from_rcx (ty : ParamTy) (k : Nat) :
    win64ArgLoc true ty k ≠ win64SretLoc := by
  match k with
  | 0 => cases ty <;> decide
  | 1 => cases ty <;> decide
  | 2 => cases ty <;> decide
  | m + 3 =>
    cases ty
    · have h := win64_sret_gpr_stack_shift m
      rw [Nat.add_comm 3 m] at h
      rw [h]; intro heq; cases heq
    · have h := win64_sret_f64_stack_shift m
      rw [Nat.add_comm 3 m] at h
      rw [h]; intro heq; cases heq

/-- Theorem 1.4: Slot 0 (`xmm0`) is also never clobbered by any explicit parameter under `sret`. -/
theorem win64_sret_disjoint_from_xmm0 (ty : ParamTy) (k : Nat) :
    win64ArgLoc true ty k ≠ ArgLoc.xmm xmm0 := by
  match k with
  | 0 => cases ty <;> decide
  | 1 => cases ty <;> decide
  | 2 => cases ty <;> decide
  | m + 3 =>
    cases ty
    · have h := win64_sret_gpr_stack_shift m
      rw [Nat.add_comm 3 m] at h
      rw [h]; intro heq; cases heq
    · have h := win64_sret_f64_stack_shift m
      rw [Nat.add_comm 3 m] at h
      rw [h]; intro heq; cases heq

/-- Target codomain of explicit GPR parameters under Win64 hidden `sret`:
    `{rdx, r8, r9} ∪ {[rsp + 32 + 8*m] | m : Nat}`. -/
inductive SretGprSlot where
  | rdx
  | r8
  | r9
  | stackSlot (m : Nat)
deriving DecidableEq, Repr

/-- Embed `SretGprSlot` into architectural `ArgLoc`. -/
def SretGprSlot.toArgLoc : SretGprSlot → ArgLoc
  | .rdx => ArgLoc.gpr rRDX
  | .r8  => ArgLoc.gpr rR8
  | .r9  => ArgLoc.gpr rR9
  | .stackSlot m => ArgLoc.stack (32 + m * 8)

theorem SretGprSlot.toArgLoc_injective {s1 s2 : SretGprSlot}
    (h : s1.toArgLoc = s2.toArgLoc) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp only [SretGprSlot.toArgLoc] at h
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · cases h
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · cases h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · injection h with hm
    congr 1
    omega

/-- Forward map from explicit parameter index `k : Nat` to `SretGprSlot`. -/
def sretGprForward : Nat → SretGprSlot
  | 0 => .rdx
  | 1 => .r8
  | 2 => .r9
  | k + 3 => .stackSlot k

/-- Inverse map from `SretGprSlot` back to explicit parameter index `k : Nat`. -/
def sretGprInverse : SretGprSlot → Nat
  | .rdx => 0
  | .r8  => 1
  | .r9  => 2
  | .stackSlot m => m + 3

/-- Theorem 1.5: `sretGprForward` agrees with `win64ArgLoc true .gpr` for every `k : Nat`. -/
theorem sretGprForward_eq_win64ArgLoc (k : Nat) :
    (sretGprForward k).toArgLoc = win64ArgLoc true .gpr k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 =>
    simp only [sretGprForward, SretGprSlot.toArgLoc]
    have h := win64_sret_gpr_stack_shift m
    rw [Nat.add_comm 3 m] at h
    exact h.symm

/-- Theorem 1.6 (Left Inverse): `sretGprInverse (sretGprForward k) = k`. -/
theorem sretGpr_left_inv (k : Nat) : sretGprInverse (sretGprForward k) = k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- Theorem 1.7 (Right Inverse): `sretGprForward (sretGprInverse s) = s`. -/
theorem sretGpr_right_inv (s : SretGprSlot) : sretGprForward (sretGprInverse s) = s := by
  cases s <;> rfl

/-- Theorem 1.8 (Exact Bijectivity): `win64ArgLoc true .gpr` is injective over all `Nat`
    and surjective onto `{rdx, r8, r9} ∪ {[rsp + 32 + 8*m]}`. -/
theorem win64_sret_gpr_injective {k1 k2 : Nat}
    (h : win64ArgLoc true .gpr k1 = win64ArgLoc true .gpr k2) : k1 = k2 := by
  rw [← sretGprForward_eq_win64ArgLoc k1, ← sretGprForward_eq_win64ArgLoc k2] at h
  have hs : sretGprForward k1 = sretGprForward k2 := SretGprSlot.toArgLoc_injective h
  calc
    k1 = sretGprInverse (sretGprForward k1) := (sretGpr_left_inv k1).symm
    _  = sretGprInverse (sretGprForward k2) := congrArg sretGprInverse hs
    _  = k2 := sretGpr_left_inv k2

theorem win64_sret_gpr_surjective (s : SretGprSlot) :
    ∃ k : Nat, win64ArgLoc true .gpr k = s.toArgLoc := by
  refine ⟨sretGprInverse s, ?_⟩
  rw [← sretGprForward_eq_win64ArgLoc, sretGpr_right_inv]

/-- Helper: positional slot index `ws` uniquely determines `ArgLoc` across mixed GPR/F64 types. -/
def win64SlotLoc (ty : ParamTy) (ws : Nat) : ArgLoc :=
  if h : ws < win64RegArgSlots then
    match ty with
    | .gpr => ArgLoc.gpr (win64GprArgReg ⟨ws, h⟩)
    | .f64 => ArgLoc.xmm (win64XmmArgReg ⟨ws, h⟩)
  else
    ArgLoc.stack (win64ShadowBytes + (ws - win64RegArgSlots) * win64SlotBytes)

theorem win64ArgLoc_eq_slotLoc (isSret : Bool) (ty : ParamTy) (k : Nat) :
    win64ArgLoc isSret ty k = win64SlotLoc ty (k + if isSret then 1 else 0) := rfl

theorem win64SlotLoc_injective (ty1 ty2 : ParamTy) {w1 w2 : Nat}
    (h : win64SlotLoc ty1 w1 = win64SlotLoc ty2 w2) : w1 = w2 := by
  unfold win64SlotLoc win64RegArgSlots win64ShadowBytes win64SlotBytes at h
  by_cases h1 : w1 < 4 <;> by_cases h2 : w2 < 4
  · simp only [h1, h2, ↓reduceDIte] at h
    cases ty1 <;> cases ty2 <;> simp only at h
    · injection h with hr
      match w1, w2 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
      | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp [win64GprArgReg, rRCX, rRDX, rR8, rR9] at hr
      | _ + 4, _ => omega
      | _, _ + 4 => omega
    · cases h
    · cases h
    · injection h with hx
      match w1, w2 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
      | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp [win64XmmArgReg, xmm0, xmm1, xmm2, xmm3] at hx
      | _ + 4, _ => omega
      | _, _ + 4 => omega
  · simp only [h1, h2, ↓reduceDIte] at h
    cases ty1 <;> cases h
  · simp only [h1, h2, ↓reduceDIte] at h
    cases ty2 <;> cases h
  · simp only [h1, h2, ↓reduceDIte] at h
    injection h with hoff
    omega

/-- Theorem 1.9 (Mixed GPR/F64 Shared-Slot Injectivity): Even when a function mixes
    `gpr` and `f64` parameters arbitrarily, no two distinct explicit parameters collide
    in either registers or stack slots (for both `isSret = true` and `isSret = false`). -/
theorem win64_argLoc_mixed_injective (isSret : Bool) (ty1 ty2 : ParamTy) {k1 k2 : Nat}
    (h : win64ArgLoc isSret ty1 k1 = win64ArgLoc isSret ty2 k2) : k1 = k2 := by
  have hw := win64SlotLoc_injective ty1 ty2 h
  omega

/-- Theorem 1.10 (Shadow Space Disjointness): Every stack-passed argument sits at
    offset `≥ 32` (strictly above the 32-byte shadow space `[rsp+0 .. rsp+32)`),
    and is 8-byte aligned. -/
theorem win64_stack_arg_above_shadow (isSret : Bool) (ty : ParamTy) (k off : Nat)
    (h : win64ArgLoc isSret ty k = ArgLoc.stack off) :
    off ≥ win64ShadowBytes ∧ off % win64SlotBytes = 0 := by
  rw [win64ArgLoc_eq_slotLoc] at h
  generalize hw : (k + if isSret then 1 else 0) = ws at h
  unfold win64SlotLoc win64RegArgSlots win64ShadowBytes win64SlotBytes at *
  by_cases hlt : ws < 4
  · simp only [hlt, ↓reduceDIte] at h
    cases ty <;> cases h
  · simp only [hlt, ↓reduceDIte] at h
    injection h with hoff
    subst hoff
    omega

/-- Theorem 1.11 (Disjoint 8-Byte Stack Slots): Distinct stack-passed arguments occupy
    non-overlapping 8-byte memory intervals `[off1, off1 + 8)` and `[off2, off2 + 8)`. -/
theorem win64_stack_args_disjoint (isSret : Bool) (ty1 ty2 : ParamTy) {k1 k2 off1 off2 : Nat}
    (hne : k1 ≠ k2)
    (h1 : win64ArgLoc isSret ty1 k1 = ArgLoc.stack off1)
    (h2 : win64ArgLoc isSret ty2 k2 = ArgLoc.stack off2) :
    off1 + win64SlotBytes ≤ off2 ∨ off2 + win64SlotBytes ≤ off1 := by
  rw [win64ArgLoc_eq_slotLoc] at h1 h2
  generalize hw1 : (k1 + if isSret then 1 else 0) = w1 at h1
  generalize hw2 : (k2 + if isSret then 1 else 0) = w2 at h2
  have hwne : w1 ≠ w2 := by omega
  unfold win64SlotLoc win64RegArgSlots win64ShadowBytes win64SlotBytes at *
  by_cases hlt1 : w1 < 4
  · simp only [hlt1, ↓reduceDIte] at h1
    cases ty1 <;> cases h1
  · by_cases hlt2 : w2 < 4
    · simp only [hlt2, ↓reduceDIte] at h2
      cases ty2 <;> cases h2
    · simp only [hlt1, ↓reduceDIte] at h1
      simp only [hlt2, ↓reduceDIte] at h2
      injection h1 with ho1
      injection h2 with ho2
      omega

/-- Theorem 1.12 (Caller-to-Callee RBP Incoming Stack-Arg Correspondence):
    At `call`, `rsp_call` holds stack arg `m` at `[rsp_call + 32 + 8*m]`.
    `call` pushes 8-byte RIP (`rsp_entry = rsp_call - 8`), and canonical prologue
    executes `push rbp; mov rbp, rsp` (`rbp = rsp_entry - 8 = rsp_call - 16`).
    Hence `rbp + 48 + 8*m = rsp_call + 32 + 8*m` (`WIN64_LOWER[#in_stack_arg_rbp] = 48`). -/
theorem win64_caller_rsp_eq_callee_rbp (rspCall m : Nat) (hge : rspCall ≥ 16) :
    let rspEntry := rspCall - 8
    let rbpVal := rspEntry - 8
    rbpVal + (win64InStackRbp + m * win64SlotBytes) =
      rspCall + (win64ShadowBytes + m * win64SlotBytes) := by
  dsimp only [win64InStackRbp, win64ShadowBytes, win64SlotBytes]
  omega

/-- Abstract 64-bit word memory for modeling the 16-byte `S1Word` `sret` return protocol. -/
abbrev WordMem := Nat → Word64

/-- Write a 64-bit word at byte address `addr` in `WordMem`. -/
def writeMem64 (m : WordMem) (addr : Nat) (v : Word64) : WordMem :=
  fun a => if a = addr then v else m a

/-- 16-byte `S1Word` value pair `(lo, hi)` (e.g. `{tag, payload}`). -/
structure S1WordVal where
  lo : Word64
  hi : Word64
deriving DecidableEq, Repr

/-- Callee side of Win64 hidden `sret`: writes `(val.lo, val.hi)` to `[rcx + 0]` and `[rcx + 8]`. -/
def calleeWriteSret (m : WordMem) (rcxPtr : Nat) (val : S1WordVal) : WordMem :=
  writeMem64 (writeMem64 m rcxPtr val.lo) (rcxPtr + 8) val.hi

/-- Caller side of Win64 hidden `sret` (`win64_emit_call` lines 353-356):
    reloads `rax := [rsp + sretOff]` and `rdx := [rsp + sretOff + 8]`. -/
def callerReloadSret (m : WordMem) (rsp sretOff : Nat) : S1WordVal :=
  { lo := m (rsp + sretOff), hi := m (rsp + sretOff + 8) }

/-- Theorem 1.13 (`S1Word` Hidden `sret` Round-Trip Soundness):
    Passing `rcx = rsp + sretOff` to a callee returning `S1WordVal` via `calleeWriteSret`,
    then reloading `{rax, rdx}` via `callerReloadSret`, recovers the exact 16-byte `S1WordVal`
    without modifying any memory outside `{rsp + sretOff, rsp + sretOff + 8}`. -/
theorem win64_sret_s1word_roundtrip (m : WordMem) (rsp sretOff : Nat) (val : S1WordVal) :
    callerReloadSret (calleeWriteSret m (rsp + sretOff) val) rsp sretOff = val := by
  unfold callerReloadSret calleeWriteSret writeMem64
  simp

theorem win64_sret_preserves_outside_mem (m : WordMem) (rcxPtr addr : Nat) (val : S1WordVal)
    (h1 : addr ≠ rcxPtr) (h2 : addr ≠ rcxPtr + 8) :
    calleeWriteSret m rcxPtr val addr = m addr := by
  unfold calleeWriteSret writeMem64
  simp [h1, h2]

/-! ============================================================================
    Part 2: Win64 Frame Layout, 16-Byte Stack Alignment & Disjoint Sub-Regions
    ============================================================================ -/

/-- Exact formalization of `align_pad(n, align)` from `zed/backend/x64_full/bytes_util.zed`:
    minimum non-negative padding `< align` such that `(n + alignPad n align) % align = 0`. -/
def alignPad (n align : Nat) : Nat :=
  if align = 0 then 0 else (align - n % align) % align

theorem alignPad_lt (n align : Nat) (h : align > 0) : alignPad n align < align := by
  unfold alignPad
  have hne : align ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.mod_lt _ h

theorem add_alignPad_mod (n align : Nat) (h : align > 0) :
    (n + alignPad n align) % align = 0 := by
  unfold alignPad
  have hne : align ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hlt : n % align < align := Nat.mod_lt n h
  by_cases h0 : n % align = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact h0
  · have hsub : align - n % align < align := by omega
    rw [Nat.mod_eq_of_lt hsub]
    have hsum : n + (align - n % align) = (n / align + 1) * align := by
      rw [Nat.add_mul, Nat.one_mul]
      have hdiv := Nat.div_add_mod n align
      rw [Nat.mul_comm] at hdiv
      omega
    rw [hsum, Nat.mul_mod_left]

private theorem push_plus_sub_align16 (pushB minSub : Nat) :
    (pushB + (pushB + minSub + alignPad (pushB + minSub) 16 - pushB)) % 16 = 0 := by
  have h : pushB + (pushB + minSub + alignPad (pushB + minSub) 16 - pushB) =
      (pushB + minSub) + alignPad (pushB + minSub) 16 := by omega
  rw [h]
  exact add_alignPad_mod _ 16 (by decide)

private theorem align16_add_mul16 (n k : Nat) :
    (n + alignPad n 16 + k * 16) % 16 = 0 := by
  have h0 := add_alignPad_mod n 16 (by decide)
  omega

/-- Exact formalization of `Win64FramePlan` from `win64_abi_lower.zed`. -/
structure Win64FramePlan where
  cgCount       : Nat
  cxCount       : Nat
  spillSlots    : Nat
  hasCalls      : Bool
  shadowBytes   : Nat
  outStackSlots : Nat
  usesSretCall  : Bool
  sretRspOff    : Nat
  xmmRspBase    : Nat
  subRsp        : Nat
  needsChkstk   : Bool
deriving DecidableEq, Repr

/-- Exact formalization of `win64_plan_frame` in `zed/backend/x64_full/win64_abi_lower.zed`
    (lines 101-135). -/
def win64PlanFrame (cgCount cxCount spills : Nat) (calls : Bool)
    (outStk : Nat) (sret : Bool) (extra : Nat) : Win64FramePlan :=
  let eff := calls || sret || (outStk > 0)
  let sh := if eff then win64ShadowBytes else 0
  let outA := sh + outStk * win64SlotBytes
  let sretO := if sret then outA + alignPad outA win64AlignBytes else 0
  let afterS := if sret then sretO + win64AlignBytes else outA
  let xmmB := afterS + alignPad afterS win64AlignBytes
  let minSub := xmmB + cxCount * win64AlignBytes + spills * win64SlotBytes + extra
  let pushB := cgCount * win64SlotBytes
  let sub := pushB + minSub + alignPad (pushB + minSub) win64AlignBytes - pushB
  { cgCount := cgCount
    cxCount := cxCount
    spillSlots := spills
    hasCalls := eff
    shadowBytes := sh
    outStackSlots := outStk
    usesSretCall := sret
    sretRspOff := sretO
    xmmRspBase := xmmB
    subRsp := sub
    needsChkstk := decide (sub ≥ win64ChkstkMin) }

/-- Theorem 2.1 (Frame Push + SubRSP 16-Byte Alignment):
    `cgCount * 8 + fp.subRsp` is ALWAYS a multiple of 16. -/
theorem win64PlanFrame_push_plus_sub_aligned
    (cg cx sp : Nat) (calls : Bool) (outStk : Nat) (sret : Bool) (extra : Nat) :
    let fp := win64PlanFrame cg cx sp calls outStk sret extra
    (cg * 8 + fp.subRsp) % 16 = 0 := by
  dsimp only [win64PlanFrame, win64SlotBytes, win64AlignBytes]
  exact push_plus_sub_align16 (cg * 8) _

/-- Theorem 2.2 (Call-Site 16-Byte Stack Alignment):
    Given Win64 function entry alignment (`rspEntry % 16 = 8`, because `call` pushed an
    8-byte return address from a 16-byte-aligned caller stack), after canonical prologue
    `push rbp` (-8 bytes), `cg` callee-saved GPR pushes (`-cg * 8`), and `sub rsp, fp.subRsp`,
    the body `rsp` is guaranteed 16-byte aligned (`rspBody % 16 = 0`). -/
theorem win64PlanFrame_callsite_rsp_aligned
    (rspEntry cg cx sp : Nat) (calls : Bool) (outStk : Nat) (sret : Bool) (extra : Nat)
    (hEntry : rspEntry % 16 = 8)
    (hNoUnderflow : 8 + cg * 8 + (win64PlanFrame cg cx sp calls outStk sret extra).subRsp ≤ rspEntry) :
    (rspEntry - 8 - cg * 8 - (win64PlanFrame cg cx sp calls outStk sret extra).subRsp) % 16 = 0 := by
  have hMod := win64PlanFrame_push_plus_sub_aligned cg cx sp calls outStk sret extra
  omega

/-- Theorem 2.3 (`sub_rsp` 8-Byte Granularity):
    `fp.subRsp` is ALWAYS a multiple of 8 bytes (required for Win64 SEH `UWOP_ALLOC_*`). -/
theorem win64PlanFrame_subRsp_mod8
    (cg cx sp : Nat) (calls : Bool) (outStk : Nat) (sret : Bool) (extra : Nat) :
    (win64PlanFrame cg cx sp calls outStk sret extra).subRsp % 8 = 0 := by
  have h16 := win64PlanFrame_push_plus_sub_aligned cg cx sp calls outStk sret extra
  omega

/-- Theorem 2.4 (32-Byte Shadow Space Guarantee):
    Whenever a function performs any call, uses `sret`, or passes outgoing stack arguments,
    `fp.shadowBytes = 32` and `fp.subRsp ≥ 32`. -/
theorem win64PlanFrame_shadow_space
    (cg cx sp : Nat) (calls : Bool) (outStk : Nat) (sret : Bool) (extra : Nat)
    (hEff : (calls || sret || decide (outStk > 0)) = true) :
    let fp := win64PlanFrame cg cx sp calls outStk sret extra
    fp.shadowBytes = 32 ∧ fp.subRsp ≥ 32 := by
  dsimp only [win64PlanFrame, win64ShadowBytes, win64SlotBytes, win64AlignBytes]
  simp only [hEff, ↓reduceIte]
  constructor
  · trivial
  · cases sret <;> simp <;> omega

/-- Theorem 2.5 (16-Byte Alignment of `sret` Buffer and `movaps` XMM Save Area):
    - When `sret = true`, `fp.sretRspOff % 16 = 0`.
    - For every `k : Nat`, `(fp.xmmRspBase + k * 16) % 16 = 0` (`movaps` alignment safety). -/
theorem win64PlanFrame_sret_and_xmm_aligned
    (cg cx sp : Nat) (calls : Bool) (outStk : Nat) (sret : Bool) (extra k : Nat) :
    let fp := win64PlanFrame cg cx sp calls outStk sret extra
    (sret = true → fp.sretRspOff % 16 = 0) ∧
    (fp.xmmRspBase + k * 16) % 16 = 0 := by
  dsimp only [win64PlanFrame, win64AlignBytes]
  constructor
  · intro hs
    simp only [hs, ↓reduceIte]
    exact add_alignPad_mod _ 16 (by decide)
  · exact align16_add_mul16 _ k

/-- Theorem 2.6 (Strict Disjoint Frame Partition):
    All 5 sub-regions of `[0, fp.subRsp)` are ordered monotonically without overlap:
    `[0, shadowBytes)` ≤ `[shadowBytes, outEnd)` ≤ `[sretOff, sretOff+16)` (when `sret`)
    ≤ `[xmmRspBase, xmmRspBase + cx*16)` ≤ `[xmmEnd, xmmEnd + sp*8)` ≤ `fp.subRsp`. -/
theorem win64PlanFrame_disjoint_regions
    (cg cx sp : Nat) (calls : Bool) (outStk : Nat) (sret : Bool) (extra : Nat) :
    let fp := win64PlanFrame cg cx sp calls outStk sret extra
    let outEnd := fp.shadowBytes + outStk * 8
    (sret = true → outEnd ≤ fp.sretRspOff ∧ fp.sretRspOff + 16 ≤ fp.xmmRspBase) ∧
    outEnd ≤ fp.xmmRspBase ∧
    fp.xmmRspBase + cx * 16 + sp * 8 + extra ≤ fp.subRsp := by
  dsimp only [win64PlanFrame, win64ShadowBytes, win64SlotBytes, win64AlignBytes]
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    simp only [hs, ↓reduceIte]
    omega
  · cases sret <;> simp <;> omega
  · omega

/-! ============================================================================
    Part 3: Win64 `.pdata`/`.xdata` SEH Unwind Opcodes & Exact Frame-Delta Inversion
    ============================================================================ -/

/-- Win64 x64 SEH `UNWIND_CODE` operation codes matching `UWOP` in `zed/backend/abi/seh_cfi.zed`. -/
def uwopPushNonvol    : Nat := 0
def uwopAllocLarge    : Nat := 1
def uwopAllocSmall    : Nat := 2
def uwopSetFpreg      : Nat := 3
def uwopSaveNonvol    : Nat := 4
def uwopSaveNonvolFar : Nat := 5
def uwopSaveXmm128    : Nat := 8
def uwopSaveXmm128Far : Nat := 9

/-- Maximum bytes encodable by `UWOP_ALLOC_SMALL` (`128`), 16-bit `UWOP_ALLOC_LARGE` (`524280`),
    and 16-bit `UWOP_SAVE_XMM128` (`1048560`), matching `seh_cfi.zed`. -/
def uwopAllocSmallMax     : Nat := 128
def uwopAllocLarge16Max   : Nat := 524280
def uwopSaveXmm12816Max   : Nat := 1048560

/-- Little-endian 16-bit and 32-bit unsigned byte encoders/decoders. -/
def pushU16LE (val : Nat) : List Nat :=
  [val % 256, (val / 256) % 256]

def pushU32LE (val : Nat) : List Nat :=
  [val % 256, (val / 256) % 256, (val / 65536) % 256, (val / 16777216) % 256]

def readU16LE (b0 b1 : Nat) : Nat :=
  b0 + b1 * 256

def readU32LE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

theorem readU16LE_pushU16LE (v : Nat) (hv : v < 65536) :
    readU16LE (v % 256) ((v / 256) % 256) = v := by
  unfold readU16LE
  omega

theorem readU32LE_pushU32LE (v : Nat) (hv : v < 4294967296) :
    readU32LE (v % 256) ((v / 256) % 256) ((v / 65536) % 256) ((v / 16777216) % 256) = v := by
  unfold readU32LE
  omega

/-- Semantic Win64 SEH unwind operation decoded from `.xdata` `UNWIND_CODE` bytes. -/
inductive SehUnwindOp where
  | pushNonvol (codeOff : Nat) (reg : Reg)
  | allocStack (codeOff : Nat) (bytes : Nat)
  | saveXmm128 (codeOff : Nat) (xmm : XmmReg) (rspDisp : Nat)
deriving DecidableEq, Repr

/-- Extract the prologue byte offset of a decoded `SehUnwindOp`. -/
def SehUnwindOp.codeOff : SehUnwindOp → Nat
  | .pushNonvol off _ => off
  | .allocStack off _ => off
  | .saveXmm128 off _ _ => off

/-- Stack pointer (`rsp`) delta inverted by one `SehUnwindOp`:
    `pushNonvol` adds `+8`, `allocStack n` adds `+n`, `saveXmm128` adds `0`. -/
def SehUnwindOp.rspDelta : SehUnwindOp → Nat
  | .pushNonvol _ _ => 8
  | .allocStack _ n => n
  | .saveXmm128 _ _ _ => 0

/-- Total `rsp` delta inverted by a list of `SehUnwindOp`s. -/
def totalUnwindRspDelta : List SehUnwindOp → Nat
  | [] => 0
  | op :: ops => op.rspDelta + totalUnwindRspDelta ops

theorem totalUnwindRspDelta_append (xs ys : List SehUnwindOp) :
    totalUnwindRspDelta (xs ++ ys) = totalUnwindRspDelta xs + totalUnwindRspDelta ys := by
  induction xs with
  | nil => simp [totalUnwindRspDelta]
  | cons op rest ih =>
    simp only [List.cons_append, totalUnwindRspDelta, ih, Nat.add_assoc]

/-- Exact byte-level encoder for `UWOP_ALLOC_SMALL` / `UWOP_ALLOC_LARGE` matching
    `push_x64_alloc_codes` in `zed/backend/abi/seh_cfi.zed` (lines 92-107). -/
def encodeAllocBytes (prologOff allocBytes : Nat) : List Nat :=
  if allocBytes = 0 then
    []
  else if allocBytes ≤ uwopAllocSmallMax then
    let info := (allocBytes - 8) / 8
    [prologOff % 256, info * 16 + uwopAllocSmall]
  else if allocBytes ≤ uwopAllocLarge16Max then
    [prologOff % 256, uwopAllocLarge] ++ pushU16LE (allocBytes / 8)
  else
    [prologOff % 256, 1 * 16 + uwopAllocLarge] ++ pushU32LE allocBytes

/-- Exact byte-level encoder for `UWOP_SAVE_XMM128` / `UWOP_SAVE_XMM128_FAR` matching
    `emit_win64_seh` in `zed/backend/abi/seh_cfi.zed` (lines 125-143). -/
def encodeXmmSaveBytes (prologOff : Nat) (xr : XmmReg) (stackOff : Nat) : List Nat :=
  if stackOff ≤ uwopSaveXmm12816Max then
    [prologOff % 256, xr.val * 16 + uwopSaveXmm128] ++ pushU16LE (stackOff / 16)
  else
    [prologOff % 256, xr.val * 16 + uwopSaveXmm128Far] ++ pushU32LE stackOff

/-- Exact byte-level encoder for `UWOP_PUSH_NONVOL` matching `emit_win64_seh` (lines 145-154). -/
def encodePushNonvolBytes (prologOff : Nat) (r : Reg) : List Nat :=
  [prologOff % 256, r.val * 16 + uwopPushNonvol]

/-- Byte-level decoder for a single `UNWIND_CODE` sequence in `.xdata`.
    Returns `some (op, remainingBytes)` or `none` on malformed encoding. -/
def decodeOneUnwindCode : List Nat → Option (SehUnwindOp × List Nat)
  | off :: opInfo :: rest =>
    let op := opInfo % 16
    let info := opInfo / 16
    if op = uwopPushNonvol then
      if h : info < 16 then
        some (.pushNonvol off ⟨info, h⟩, rest)
      else none
    else if op = uwopAllocSmall then
      some (.allocStack off (info * 8 + 8), rest)
    else if op = uwopAllocLarge then
      if info = 0 then
        match rest with
        | b0 :: b1 :: tl => some (.allocStack off (readU16LE b0 b1 * 8), tl)
        | _ => none
      else if info = 1 then
        match rest with
        | b0 :: b1 :: b2 :: b3 :: tl => some (.allocStack off (readU32LE b0 b1 b2 b3), tl)
        | _ => none
      else none
    else if op = uwopSaveXmm128 then
      if h : info < 16 then
        match rest with
        | b0 :: b1 :: tl => some (.saveXmm128 off ⟨info, h⟩ (readU16LE b0 b1 * 16), tl)
        | _ => none
      else none
    else if op = uwopSaveXmm128Far then
      if h : info < 16 then
        match rest with
        | b0 :: b1 :: b2 :: b3 :: tl =>
          some (.saveXmm128 off ⟨info, h⟩ (readU32LE b0 b1 b2 b3), tl)
        | _ => none
      else none
    else none
  | _ => none

/-- Decode an entire `UNWIND_CODE` byte stream (bounded by `fuel` for total structural recursion). -/
def decodeUnwindCodesAux : Nat → List Nat → Option (List SehUnwindOp)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match decodeOneUnwindCode bs with
    | none => none
    | some (op, rest) =>
      match decodeUnwindCodesAux fuel rest with
      | none => none
      | some ops => some (op :: ops)

def decodeUnwindCodes (bs : List Nat) : Option (List SehUnwindOp) :=
  decodeUnwindCodesAux bs.length bs

/-- Theorem 3.1 (Exact `UWOP_ALLOC_SMALL` / `UWOP_ALLOC_LARGE` Encode-Decode Round-Trip):
    For ALL nonzero 8-byte-aligned allocations `allocBytes < 2^32` and `prologOff < 256`,
    decoding `encodeAllocBytes prologOff allocBytes ++ tail` recovers exact
    `SehUnwindOp.allocStack prologOff allocBytes` and `tail`. -/
theorem decode_encodeAllocBytes (prologOff allocBytes : Nat) (tail : List Nat)
    (hoff : prologOff < 256)
    (hpos : allocBytes > 0)
    (hmod8 : allocBytes % 8 = 0)
    (hbound : allocBytes < 4294967296) :
    decodeOneUnwindCode (encodeAllocBytes prologOff allocBytes ++ tail) =
      some (.allocStack prologOff allocBytes, tail) := by
  unfold encodeAllocBytes uwopAllocSmallMax uwopAllocLarge16Max
  have hne0 : allocBytes ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  split
  · rename_i hle128
    unfold decodeOneUnwindCode uwopPushNonvol uwopAllocSmall
    have hm : prologOff % 256 = prologOff := Nat.mod_eq_of_lt hoff
    have hinfo_op : ((allocBytes - 8) / 8 * 16 + 2) % 16 = 2 := by omega
    have hinfo_val : ((allocBytes - 8) / 8 * 16 + 2) / 16 = (allocBytes - 8) / 8 := by omega
    have hrec : (allocBytes - 8) / 8 * 8 + 8 = allocBytes := by omega
    simp [hm, hinfo_op, hinfo_val, hrec]
  · rename_i hgt128
    split
    · rename_i hle16
      unfold decodeOneUnwindCode pushU16LE uwopPushNonvol uwopAllocSmall uwopAllocLarge
      have hm : prologOff % 256 = prologOff := Nat.mod_eq_of_lt hoff
      have hdiv : allocBytes / 8 < 65536 := by omega
      have hru := readU16LE_pushU16LE (allocBytes / 8) hdiv
      have hmul : allocBytes / 8 * 8 = allocBytes := by omega
      simp [hm, hru, hmul]
    · rename_i hgt16
      unfold decodeOneUnwindCode pushU32LE uwopPushNonvol uwopAllocSmall uwopAllocLarge
      have hm : prologOff % 256 = prologOff := Nat.mod_eq_of_lt hoff
      have hru := readU32LE_pushU32LE allocBytes hbound
      simp [hm, hru]

/-- Theorem 3.2 (Exact `UWOP_SAVE_XMM128` / `UWOP_SAVE_XMM128_FAR` Encode-Decode Round-Trip):
    For ALL 16-byte-aligned offsets `stackOff < 2^32`, `xr : XmmReg`, and `prologOff < 256`,
    decoding `encodeXmmSaveBytes prologOff xr stackOff ++ tail` recovers exact
    `SehUnwindOp.saveXmm128 prologOff xr stackOff` and `tail`. -/
theorem decode_encodeXmmSaveBytes (prologOff : Nat) (xr : XmmReg) (stackOff : Nat)
    (tail : List Nat) (hoff : prologOff < 256) (hmod16 : stackOff % 16 = 0)
    (hbound : stackOff < 4294967296) :
    decodeOneUnwindCode (encodeXmmSaveBytes prologOff xr stackOff ++ tail) =
      some (.saveXmm128 prologOff xr stackOff, tail) := by
  unfold encodeXmmSaveBytes uwopSaveXmm12816Max
  split
  · rename_i hle16
    unfold decodeOneUnwindCode pushU16LE
      uwopPushNonvol uwopAllocSmall uwopAllocLarge uwopSaveXmm128
    have hm : prologOff % 256 = prologOff := Nat.mod_eq_of_lt hoff
    have hop : (xr.val * 16 + 8) % 16 = 8 := by omega
    have hinf : (xr.val * 16 + 8) / 16 = xr.val := by omega
    have hdiv : stackOff / 16 < 65536 := by omega
    have hru := readU16LE_pushU16LE (stackOff / 16) hdiv
    have hmul : stackOff / 16 * 16 = stackOff := by omega
    simp [hm, hop, hinf, xr.isLt, hru, hmul]
  · rename_i hgt16
    unfold decodeOneUnwindCode pushU32LE
      uwopPushNonvol uwopAllocSmall uwopAllocLarge uwopSaveXmm128 uwopSaveXmm128Far
    have hm : prologOff % 256 = prologOff := Nat.mod_eq_of_lt hoff
    have hop : (xr.val * 16 + 9) % 16 = 9 := by omega
    have hinf : (xr.val * 16 + 9) / 16 = xr.val := by omega
    have hru := readU32LE_pushU32LE stackOff hbound
    simp [hm, hop, hinf, xr.isLt, hru]

/-- Theorem 3.3 (Exact `UWOP_PUSH_NONVOL` Encode-Decode Round-Trip):
    For ALL `r : Reg` and `prologOff < 256`, decoding `encodePushNonvolBytes prologOff r ++ tail`
    recovers exact `SehUnwindOp.pushNonvol prologOff r` and `tail`. -/
theorem decode_encodePushNonvolBytes (prologOff : Nat) (r : Reg) (tail : List Nat)
    (hoff : prologOff < 256) :
    decodeOneUnwindCode (encodePushNonvolBytes prologOff r ++ tail) =
      some (.pushNonvol prologOff r, tail) := by
  unfold encodePushNonvolBytes decodeOneUnwindCode uwopPushNonvol
  have hm : prologOff % 256 = prologOff := Nat.mod_eq_of_lt hoff
  simp [hm, r.isLt]

/-- Structured prologue action emitted by `win64_emit_prologue` in `win64_abi_lower.zed`. -/
inductive PrologStep where
  | pushGpr (endOff : Nat) (r : Reg)
  | movRbpRsp (endOff : Nat)
  | subRsp (endOff : Nat) (bytes : Nat)
  | saveXmm (endOff : Nat) (x : XmmReg) (rspDisp : Nat)
deriving DecidableEq, Repr

/-- Prologue byte offset at which a `PrologStep` finishes. -/
def PrologStep.endOff : PrologStep → Nat
  | .pushGpr o _ => o
  | .movRbpRsp o => o
  | .subRsp o _ => o
  | .saveXmm o _ _ => o

/-- Stack pointer (`rsp`) decrement performed by one `PrologStep`. -/
def PrologStep.rspSub : PrologStep → Nat
  | .pushGpr _ _ => 8
  | .movRbpRsp _ => 0
  | .subRsp _ n => n
  | .saveXmm _ _ _ => 0

/-- Total `rsp` decrement performed by a prologue step list. -/
def totalPrologRspSub : List PrologStep → Nat
  | [] => 0
  | s :: ss => s.rspSub + totalPrologRspSub ss

theorem totalPrologRspSub_append (xs ys : List PrologStep) :
    totalPrologRspSub (xs ++ ys) = totalPrologRspSub xs + totalPrologRspSub ys := by
  induction xs with
  | nil => simp [totalPrologRspSub]
  | cons s rest ih =>
    simp only [List.cons_append, totalPrologRspSub, ih, Nat.add_assoc]

/-- Emit the corresponding SEH `SehUnwindOp` list for a prologue step list
    (in strictly reversed order, omitting `mov rbp, rsp` and zero-byte `sub rsp`,
    matching `emit_win64_seh` in `zed/backend/abi/seh_cfi.zed`). -/
def emitUnwindForStep : PrologStep → List SehUnwindOp
  | .pushGpr off r => [.pushNonvol off r]
  | .movRbpRsp _ => []
  | .subRsp off n => if n = 0 then [] else [.allocStack off n]
  | .saveXmm off x d => [.saveXmm128 off x d]

def emitUnwindForProlog : List PrologStep → List SehUnwindOp
  | [] => []
  | s :: ss => emitUnwindForProlog ss ++ emitUnwindForStep s

theorem emitUnwindForProlog_append (xs ys : List PrologStep) :
    emitUnwindForProlog (xs ++ ys) = emitUnwindForProlog ys ++ emitUnwindForProlog xs := by
  induction xs with
  | nil => simp [emitUnwindForProlog]
  | cons s rest ih =>
    simp only [List.cons_append, emitUnwindForProlog, ih, List.append_assoc]

/-- Theorem 3.4 (Exact Frame-Delta Inversion — Arbitrary Prologue Sequence):
    For ANY sequence of prologue steps (`push`, `mov rbp, rsp`, `sub rsp`/`__chkstk`,
    `movaps [rsp+disp], xmm`), the total `rsp` delta of the emitted SEH `UNWIND_CODE`s
    equals the exact total `rsp` decrement of the prologue! -/
theorem seh_unwind_delta_eq_prolog_sub (steps : List PrologStep) :
    totalUnwindRspDelta (emitUnwindForProlog steps) = totalPrologRspSub steps := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    simp only [emitUnwindForProlog, totalUnwindRspDelta_append, ih, totalPrologRspSub]
    cases s with
    | pushGpr off r =>
      simp only [emitUnwindForStep, totalUnwindRspDelta, SehUnwindOp.rspDelta, PrologStep.rspSub]
      omega
    | movRbpRsp off =>
      simp only [emitUnwindForStep, totalUnwindRspDelta, PrologStep.rspSub]
      omega
    | subRsp off n =>
      by_cases hn : n = 0
      · subst hn
        simp [emitUnwindForStep, totalUnwindRspDelta, PrologStep.rspSub]
      · simp only [emitUnwindForStep, hn, ↓reduceIte, totalUnwindRspDelta,
          SehUnwindOp.rspDelta, PrologStep.rspSub]
        omega
    | saveXmm off x d =>
      simp only [emitUnwindForStep, totalUnwindRspDelta, SehUnwindOp.rspDelta, PrologStep.rspSub]
      omega

/-- Theorem 3.5 (64-Bit Modular `BitVec 64` Stack Pointer Inversion):
    In 64-bit two's-complement machine arithmetic (`BitVec 64`), unwinding a prologue
    restores the exact 64-bit `rsp` bit-vector `rspEntry` unconditionally. -/
theorem seh_unwind_rsp_bitvec64_exact (rspEntry : Word64) (steps : List PrologStep) :
    let rspAfter := rspEntry - BitVec.ofNat 64 (totalPrologRspSub steps)
    rspAfter + BitVec.ofNat 64 (totalUnwindRspDelta (emitUnwindForProlog steps)) = rspEntry := by
  dsimp only
  rw [seh_unwind_delta_eq_prolog_sub steps]
  exact BitVec.sub_add_cancel rspEntry _

/-- Theorem 3.6 (Natural-Number Stack Pointer Inversion without Underflow):
    For any `rspEntry ≥ totalPrologRspSub steps`,
    `(rspEntry - totalPrologRspSub steps) + totalUnwindRspDelta (emitUnwindForProlog steps) = rspEntry`. -/
theorem seh_unwind_rsp_nat_exact (rspEntry : Nat) (steps : List PrologStep)
    (hNoUnderflow : totalPrologRspSub steps ≤ rspEntry) :
    (rspEntry - totalPrologRspSub steps) + totalUnwindRspDelta (emitUnwindForProlog steps) =
      rspEntry := by
  rw [seh_unwind_delta_eq_prolog_sub steps]
  omega

/-! ============================================================================
    Section 3B: Full Machine-State Prologue Execution & SEH Virtual Unwinder
    ============================================================================ -/

/-- Win64 architectural CPU + stack memory state for prologue / SEH unwind soundness. -/
structure Win64State where
  rsp  : Nat
  gprs : Reg → Word64
  xmms : XmmReg → Vec128
  mem64  : Nat → Word64
  mem128 : Nat → Vec128

def updateGpr (f : Reg → Word64) (r : Reg) (v : Word64) : Reg → Word64 :=
  fun r' => if r' = r then v else f r'

def updateXmm (f : XmmReg → Vec128) (x : XmmReg) (v : Vec128) : XmmReg → Vec128 :=
  fun x' => if x' = x then v else f x'

def updateMem64 (m : Nat → Word64) (addr : Nat) (v : Word64) : Nat → Word64 :=
  fun a => if a = addr then v else m a

def updateMem128 (m : Nat → Vec128) (addr : Nat) (v : Vec128) : Nat → Vec128 :=
  fun a => if a = addr then v else m a

/-- Execute one Win64 prologue instruction on `Win64State`. -/
def execPrologStep (st : Win64State) : PrologStep → Win64State
  | .pushGpr _ r =>
    let rsp' := st.rsp - 8
    { st with rsp := rsp', mem64 := updateMem64 st.mem64 rsp' (st.gprs r) }
  | .movRbpRsp _ =>
    { st with gprs := updateGpr st.gprs rRBP (BitVec.ofNat 64 st.rsp) }
  | .subRsp _ n =>
    { st with rsp := st.rsp - n }
  | .saveXmm _ x d =>
    { st with mem128 := updateMem128 st.mem128 (st.rsp + d) (st.xmms x) }

/-- Execute a list of prologue steps left-to-right. -/
def execProlog (st : Win64State) : List PrologStep → Win64State
  | [] => st
  | s :: ss => execProlog (execPrologStep st s) ss

theorem execProlog_append (st : Win64State) (xs ys : List PrologStep) :
    execProlog st (xs ++ ys) = execProlog (execProlog st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, execProlog]
    exact ih (execPrologStep st s)

/-- Execute one Win64 SEH virtual unwind operation on `Win64State`. -/
def execUnwindOp (st : Win64State) : SehUnwindOp → Win64State
  | .pushNonvol _ r =>
    { st with rsp := st.rsp + 8, gprs := updateGpr st.gprs r (st.mem64 st.rsp) }
  | .allocStack _ n =>
    { st with rsp := st.rsp + n }
  | .saveXmm128 _ x d =>
    { st with xmms := updateXmm st.xmms x (st.mem128 (st.rsp + d)) }

/-- Execute a list of SEH unwind operations left-to-right (reverse prologue order). -/
def execUnwind (st : Win64State) : List SehUnwindOp → Win64State
  | [] => st
  | op :: ops => execUnwind (execUnwindOp st op) ops

theorem execUnwind_append (st : Win64State) (xs ys : List SehUnwindOp) :
    execUnwind st (xs ++ ys) = execUnwind (execUnwind st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, execUnwind]
    exact ih (execUnwindOp st op)

/-- Lemma: `execProlog` never modifies `mem64` at addresses `≥ st.rsp` when there is no
    stack underflow (`totalPrologRspSub steps ≤ st.rsp`). -/
theorem execProlog_preserves_mem64_above (st : Win64State) (steps : List PrologStep) (addr : Nat)
    (hNoUnder : totalPrologRspSub steps ≤ st.rsp) (hge : addr ≥ st.rsp) :
    (execProlog st steps).mem64 addr = st.mem64 addr := by
  induction steps generalizing st with
  | nil => rfl
  | cons s ss ih =>
    simp only [execProlog]
    simp only [totalPrologRspSub] at hNoUnder
    cases s with
    | pushGpr off r =>
      simp only [PrologStep.rspSub] at hNoUnder
      have hge' : addr ≥ (execPrologStep st (.pushGpr off r)).rsp := by
        simp only [execPrologStep]; omega
      have hno' : totalPrologRspSub ss ≤ (execPrologStep st (.pushGpr off r)).rsp := by
        simp only [execPrologStep]; omega
      have h1 := ih (execPrologStep st (.pushGpr off r)) hno' hge'
      simp only [execPrologStep, updateMem64] at h1 ⊢
      have hne : addr ≠ st.rsp - 8 := by omega
      simpa [hne] using h1
    | movRbpRsp off =>
      simp only [PrologStep.rspSub] at hNoUnder
      exact ih (execPrologStep st (.movRbpRsp off)) (by simpa [execPrologStep] using hNoUnder)
        (by simpa [execPrologStep] using hge)
    | subRsp off n =>
      simp only [PrologStep.rspSub] at hNoUnder
      have hge' : addr ≥ (execPrologStep st (.subRsp off n)).rsp := by
        simp only [execPrologStep]; omega
      have hno' : totalPrologRspSub ss ≤ (execPrologStep st (.subRsp off n)).rsp := by
        simp only [execPrologStep]; omega
      exact ih (execPrologStep st (.subRsp off n)) hno' hge'
    | saveXmm off x d =>
      simp only [PrologStep.rspSub] at hNoUnder
      exact ih (execPrologStep st (.saveXmm off x d)) (by simpa [execPrologStep] using hNoUnder)
        (by simpa [execPrologStep] using hge)

/-- Lemma: `execProlog` decrements `st.rsp` by exactly `totalPrologRspSub steps`. -/
theorem execProlog_rsp (st : Win64State) (steps : List PrologStep)
    (hNoUnder : totalPrologRspSub steps ≤ st.rsp) :
    (execProlog st steps).rsp = st.rsp - totalPrologRspSub steps := by
  induction steps generalizing st with
  | nil => simp [execProlog, totalPrologRspSub]
  | cons s ss ih =>
    simp only [execProlog, totalPrologRspSub] at *
    cases s with
    | pushGpr off r =>
      simp only [PrologStep.rspSub] at hNoUnder ⊢
      have hno' : totalPrologRspSub ss ≤ (execPrologStep st (.pushGpr off r)).rsp := by
        simp only [execPrologStep]; omega
      rw [ih (execPrologStep st (.pushGpr off r)) hno']
      simp only [execPrologStep]; omega
    | movRbpRsp off =>
      simp only [PrologStep.rspSub] at hNoUnder ⊢
      rw [ih (execPrologStep st (.movRbpRsp off)) (by simpa [execPrologStep] using hNoUnder)]
      simp only [execPrologStep]; omega
    | subRsp off n =>
      simp only [PrologStep.rspSub] at hNoUnder ⊢
      have hno' : totalPrologRspSub ss ≤ (execPrologStep st (.subRsp off n)).rsp := by
        simp only [execPrologStep]; omega
      rw [ih (execPrologStep st (.subRsp off n)) hno']
      simp only [execPrologStep]; omega
    | saveXmm off x d =>
      simp only [PrologStep.rspSub] at hNoUnder ⊢
      rw [ih (execPrologStep st (.saveXmm off x d)) (by simpa [execPrologStep] using hNoUnder)]
      simp only [execPrologStep]; omega

/-- Lemma: `execUnwind` increments `st.rsp` by exactly `totalUnwindRspDelta ops`. -/
theorem execUnwind_rsp (st : Win64State) (ops : List SehUnwindOp) :
    (execUnwind st ops).rsp = st.rsp + totalUnwindRspDelta ops := by
  induction ops generalizing st with
  | nil => simp [execUnwind, totalUnwindRspDelta]
  | cons op rest ih =>
    simp only [execUnwind, totalUnwindRspDelta]
    rw [ih (execUnwindOp st op)]
    cases op <;> simp [execUnwindOp, SehUnwindOp.rspDelta] <;> omega

/-- Lemma: `execUnwind` never modifies `mem64` or `mem128`. -/
theorem execUnwind_preserves_mem64 (st : Win64State) (ops : List SehUnwindOp) :
    (execUnwind st ops).mem64 = st.mem64 := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [execUnwind]
    rw [ih (execUnwindOp st op)]
    cases op <;> rfl

theorem execUnwind_preserves_mem128 (st : Win64State) (ops : List SehUnwindOp) :
    (execUnwind st ops).mem128 = st.mem128 := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [execUnwind]
    rw [ih (execUnwindOp st op)]
    cases op <;> rfl

/-- Helper predicate: every step in the list is `saveXmm`. -/
def isSaveXmmOnly : List PrologStep → Prop
  | [] => True
  | .saveXmm _ _ _ :: rest => isSaveXmmOnly rest
  | _ :: _ => False

def saveXmmDisps : List PrologStep → List Nat
  | [] => []
  | .saveXmm _ _ d :: rest => d :: saveXmmDisps rest
  | _ :: rest => saveXmmDisps rest

theorem execProlog_saveXmm_preserves_rsp (st : Win64State) (xs : List PrologStep)
    (h : isSaveXmmOnly xs) : (execProlog st xs).rsp = st.rsp := by
  induction xs generalizing st with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | saveXmm off x d => exact ih (execPrologStep st (.saveXmm off x d)) h
    | _ => exact False.elim h

theorem execProlog_saveXmm_preserves_mem64 (st : Win64State) (xs : List PrologStep)
    (h : isSaveXmmOnly xs) : (execProlog st xs).mem64 = st.mem64 := by
  induction xs generalizing st with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | saveXmm off x d => exact ih (execPrologStep st (.saveXmm off x d)) h
    | _ => exact False.elim h

theorem execProlog_saveXmm_preserves_mem128_notin (st : Win64State) (xs : List PrologStep)
    (h : isSaveXmmOnly xs) (d0 : Nat) (hnotin : d0 ∉ saveXmmDisps xs) :
    (execProlog st xs).mem128 (st.rsp + d0) = st.mem128 (st.rsp + d0) := by
  induction xs generalizing st with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | saveXmm off x d =>
      simp only [saveXmmDisps, List.mem_cons, not_or] at hnotin
      have hrsp : (execPrologStep st (.saveXmm off x d)).rsp = st.rsp := rfl
      have h1 := ih (execPrologStep st (.saveXmm off x d)) h hnotin.2
      rw [hrsp] at h1
      change (execProlog (execPrologStep st (.saveXmm off x d)) rest).mem128 (st.rsp + d0) = _
      rw [h1]
      simp only [execPrologStep, updateMem128]
      simp [hnotin.1]
    | _ => exact False.elim h

/-- Theorem 3.7 (XMM Save / SEH Unwind Exact Inversion):
    Executing `saveXmm` steps with pairwise distinct displacements followed by
    `execUnwind` on their emitted `UWOP_SAVE_XMM128` codes restores every saved XMM register
    and preserves `rsp`, `gprs`, and `mem64`. -/
theorem execUnwind_saveXmm_inverts (st stBody : Win64State) (xs : List PrologStep)
    (hXmm : isSaveXmmOnly xs) (hNodup : (saveXmmDisps xs).Nodup)
    (hrsp : stBody.rsp = (execProlog st xs).rsp)
    (hmem128 : stBody.mem128 = (execProlog st xs).mem128) :
    (execUnwind stBody (emitUnwindForProlog xs)).rsp = st.rsp ∧
    (execUnwind stBody (emitUnwindForProlog xs)).gprs = stBody.gprs ∧
    (execUnwind stBody (emitUnwindForProlog xs)).mem64 = stBody.mem64 ∧
    (∀ x, (execUnwind stBody (emitUnwindForProlog xs)).xmms x =
      if (xs.any (fun s => match s with | .saveXmm _ x' _ => x' == x | _ => false)) then
        st.xmms x
      else
        stBody.xmms x) := by
  induction xs generalizing st stBody with
  | nil =>
    simp [execProlog, emitUnwindForProlog, execUnwind, hrsp]
  | cons s rest ih =>
    cases s with
    | saveXmm off x d =>
      simp only [saveXmmDisps, List.nodup_cons] at hNodup
      simp only [isSaveXmmOnly] at hXmm
      simp only [emitUnwindForProlog, execUnwind_append, emitUnwindForStep]
      have hst1_rsp : (execPrologStep st (.saveXmm off x d)).rsp = st.rsp := rfl
      have hrec := ih (execPrologStep st (.saveXmm off x d)) stBody hXmm hNodup.2 hrsp hmem128
      obtain ⟨hrec_rsp, hrec_gprs, hrec_mem64, hrec_xmms⟩ := hrec
      have hrec_rsp' : (execUnwind stBody (emitUnwindForProlog rest)).rsp = st.rsp := by
        rw [hrec_rsp, hst1_rsp]
      have hrec_mem128 : (execUnwind stBody (emitUnwindForProlog rest)).mem128 =
          (execProlog (execPrologStep st (.saveXmm off x d)) rest).mem128 := by
        rw [execUnwind_preserves_mem128, hmem128]
        rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [execUnwind, execUnwindOp, hrec_rsp']
      · simp [execUnwind, execUnwindOp, hrec_gprs]
      · simp [execUnwind, execUnwindOp, hrec_mem64]
      · intro x0
        simp only [execUnwind, execUnwindOp, updateXmm, hrec_rsp', hrec_mem128]
        by_cases hx : x0 = x
        · subst hx
          simp only [↓reduceIte, List.any_cons, beq_self_eq_true, Bool.true_or]
          have hpres := execProlog_saveXmm_preserves_mem128_notin
            (execPrologStep st (.saveXmm off x0 d)) rest hXmm d hNodup.1
          rw [hst1_rsp] at hpres
          rw [hpres]
          simp [execPrologStep, updateMem128]
        · have hbeq : (x == x0) = false := beq_false_of_ne (Ne.symm hx)
          simp only [hx, ↓reduceIte, List.any_cons, hbeq, Bool.false_or]
          exact hrec_xmms x0
    | _ => exact False.elim hXmm

/-- Helper predicate: every step in the list is `pushGpr`. -/
def isPushGprOnly : List PrologStep → Prop
  | [] => True
  | .pushGpr _ _ :: rest => isPushGprOnly rest
  | _ :: _ => False

theorem execProlog_pushGpr_preserves_xmms (st : Win64State) (ps : List PrologStep)
    (h : isPushGprOnly ps) : (execProlog st ps).xmms = st.xmms := by
  induction ps generalizing st with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | pushGpr off r => exact ih (execPrologStep st (.pushGpr off r)) h
    | _ => exact False.elim h

theorem execUnwind_pushGpr_preserves_xmms (st : Win64State) (ps : List PrologStep)
    (h : isPushGprOnly ps) : (execUnwind st (emitUnwindForProlog ps)).xmms = st.xmms := by
  induction ps generalizing st with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | pushGpr _ r =>
      simp only [emitUnwindForProlog, execUnwind_append, emitUnwindForStep, execUnwind, execUnwindOp]
      exact ih st h
    | _ => exact False.elim h

/-- Helper: `execProlog` of GPR pushes followed by `execUnwind` of its reversed `pushNonvol`s
    restores `rsp` and every pushed GPR (even if the function body clobbered those GPRs!). -/
theorem execUnwind_pushGpr_inverts (st stBody : Win64State) (ps : List PrologStep)
    (hPush : isPushGprOnly ps)
    (hNoUnder : totalPrologRspSub ps ≤ st.rsp)
    (hrsp : stBody.rsp = (execProlog st ps).rsp)
    (hmem64 : ∀ a, a ≥ stBody.rsp → stBody.mem64 a = (execProlog st ps).mem64 a) :
    (execUnwind stBody (emitUnwindForProlog ps)).rsp = st.rsp ∧
    (∀ r, (execUnwind stBody (emitUnwindForProlog ps)).gprs r =
      if (ps.any (fun s => match s with | .pushGpr _ r' => r' == r | _ => false)) then
        st.gprs r
      else
        stBody.gprs r) := by
  induction ps generalizing st stBody with
  | nil =>
    simp [execProlog, emitUnwindForProlog, execUnwind, hrsp]
  | cons s rest ih =>
    cases s with
    | pushGpr off r =>
      simp only [isPushGprOnly] at hPush
      simp only [totalPrologRspSub, PrologStep.rspSub] at hNoUnder
      simp only [emitUnwindForProlog, execUnwind_append, emitUnwindForStep]
      have hst1_rsp : (execPrologStep st (.pushGpr off r)).rsp = st.rsp - 8 := rfl
      have hno' : totalPrologRspSub rest ≤ (execPrologStep st (.pushGpr off r)).rsp := by omega
      have hrec := ih (execPrologStep st (.pushGpr off r)) stBody hPush hno' hrsp hmem64
      obtain ⟨hrec_rsp, hrec_gprs⟩ := hrec
      have hrec_mem64 : (execUnwind stBody (emitUnwindForProlog rest)).mem64 = stBody.mem64 :=
        execUnwind_preserves_mem64 stBody _
      refine ⟨?_, ?_⟩
      · simp only [execUnwind, execUnwindOp, hrec_rsp, hst1_rsp]
        omega
      · intro r0
        simp only [execUnwind, execUnwindOp, updateGpr, hrec_rsp, hrec_mem64]
        by_cases hr : r0 = r
        · subst hr
          simp only [↓reduceIte, List.any_cons, beq_self_eq_true, Bool.true_or]
          have hge_body : (execPrologStep st (.pushGpr off r0)).rsp ≥ stBody.rsp := by
            rw [hrsp]
            change (execPrologStep st (.pushGpr off r0)).rsp ≥
              (execProlog (execPrologStep st (.pushGpr off r0)) rest).rsp
            rw [execProlog_rsp (execPrologStep st (.pushGpr off r0)) rest hno']
            omega
          rw [hmem64 _ hge_body]
          change (execProlog (execPrologStep st (.pushGpr off r0)) rest).mem64
              (execPrologStep st (.pushGpr off r0)).rsp = st.gprs r0
          have hpres := execProlog_preserves_mem64_above
            (execPrologStep st (.pushGpr off r0)) rest
            (execPrologStep st (.pushGpr off r0)).rsp hno' (Nat.le_refl _)
          rw [hpres]
          simp [execPrologStep, updateMem64]
        · have hbeq : (r == r0) = false := beq_false_of_ne (Ne.symm hr)
          simp only [hr, ↓reduceIte, List.any_cons, hbeq, Bool.false_or]
          exact hrec_gprs r0
    | _ => exact False.elim hPush

/-- Canonical Win64 prologue builder matching `win64_emit_prologue` in `win64_abi_lower.zed`. -/
def mkCanonicalWin64Prolog (offPushRbp offMovRbp offAlloc allocBytes : Nat)
    (calleePushes xmmSaves : List PrologStep) : List PrologStep :=
  [.pushGpr offPushRbp rRBP, .movRbpRsp offMovRbp] ++
  calleePushes ++ [.subRsp offAlloc allocBytes] ++ xmmSaves

/-- Theorem 3.8 (End-to-End Full Canonical Win64 Prologue + Body Clobber + SEH Unwind Soundness):
    Executing a complete canonical Win64 prologue:
      `[push rbp, mov rbp, rsp] ++ calleeGprPushes ++ [sub rsp, allocBytes] ++ xmmSaves`
    allowing the function body to arbitrarily clobber all saved GPRs and XMMs (while preserving
    the frame's saved stack slots), and then executing the SEH virtual unwinder on the emitted
    `UNWIND_CODE`s restores:
    1. Exact caller `rsp = st0.rsp`
    2. Exact caller `rbp = st0.gprs rRBP`
    3. Exact caller `gprs r = st0.gprs r` for every pushed callee-saved GPR `r`
    4. Exact caller `xmms x = st0.xmms x` for every saved callee-saved XMM `x`. -/
theorem win64_canonical_prologue_full_unwind_sound
    (st0 stBody : Win64State)
    (offPushRbp offMovRbp offAlloc allocBytes : Nat)
    (calleePushes xmmSaves : List PrologStep)
    (hPush : isPushGprOnly calleePushes)
    (hXmm : isSaveXmmOnly xmmSaves)
    (hXmmNodup : (saveXmmDisps xmmSaves).Nodup)
    (hNoUnder : 8 + totalPrologRspSub calleePushes + allocBytes ≤ st0.rsp)
    (hBodyRsp : stBody.rsp =
      (execProlog st0 (mkCanonicalWin64Prolog offPushRbp offMovRbp offAlloc allocBytes calleePushes xmmSaves)).rsp)
    (hBodyMem64 : ∀ a, a ≥ stBody.rsp + allocBytes → stBody.mem64 a =
      (execProlog st0 (mkCanonicalWin64Prolog offPushRbp offMovRbp offAlloc allocBytes calleePushes xmmSaves)).mem64 a)
    (hBodyMem128 : stBody.mem128 =
      (execProlog st0 (mkCanonicalWin64Prolog offPushRbp offMovRbp offAlloc allocBytes calleePushes xmmSaves)).mem128) :
    let prolog := mkCanonicalWin64Prolog offPushRbp offMovRbp offAlloc allocBytes calleePushes xmmSaves
    let stOut := execUnwind stBody (emitUnwindForProlog prolog)
    stOut.rsp = st0.rsp ∧
    stOut.gprs rRBP = st0.gprs rRBP ∧
    (∀ r, calleePushes.any (fun s => match s with | .pushGpr _ r' => r' == r | _ => false) = true →
      stOut.gprs r = st0.gprs r) ∧
    (∀ x, xmmSaves.any (fun s => match s with | .saveXmm _ x' _ => x' == x | _ => false) = true →
      stOut.xmms x = st0.xmms x) := by
  dsimp only
  let prolog := mkCanonicalWin64Prolog offPushRbp offMovRbp offAlloc allocBytes calleePushes xmmSaves
  let st1 := execPrologStep st0 (.pushGpr offPushRbp rRBP)
  let st2 := execPrologStep st1 (.movRbpRsp offMovRbp)
  let st3 := execProlog st2 calleePushes
  let st4 := execPrologStep st3 (.subRsp offAlloc allocBytes)
  have hPrologEq : execProlog st0 prolog = execProlog st4 xmmSaves := by
    simp only [prolog, mkCanonicalWin64Prolog, execProlog_append, execProlog, st1, st2, st3, st4]
  have hUnwEq : emitUnwindForProlog prolog =
      emitUnwindForProlog xmmSaves ++
      emitUnwindForStep (.subRsp offAlloc allocBytes) ++
      emitUnwindForProlog calleePushes ++
      emitUnwindForStep (.pushGpr offPushRbp rRBP) := by
    simp only [prolog, mkCanonicalWin64Prolog, emitUnwindForProlog_append,
      emitUnwindForProlog, emitUnwindForStep, List.nil_append, List.append_nil, List.append_assoc]
  -- Define the 3 intermediate unwind states explicitly.
  let stU1 := execUnwind stBody (emitUnwindForProlog xmmSaves)
  let stU2 := execUnwind stU1 (emitUnwindForStep (.subRsp offAlloc allocBytes))
  let stU3 := execUnwind stU2 (emitUnwindForProlog calleePushes)
  have hOutEq : execUnwind stBody (emitUnwindForProlog prolog) =
      execUnwind stU3 (emitUnwindForStep (.pushGpr offPushRbp rRBP)) := by
    rw [hUnwEq, execUnwind_append, execUnwind_append, execUnwind_append]
  change (execUnwind stBody (emitUnwindForProlog prolog)).rsp = st0.rsp ∧
    (execUnwind stBody (emitUnwindForProlog prolog)).gprs rRBP = st0.gprs rRBP ∧
    (∀ r, calleePushes.any (fun s => match s with | .pushGpr _ r' => r' == r | _ => false) = true →
      (execUnwind stBody (emitUnwindForProlog prolog)).gprs r = st0.gprs r) ∧
    (∀ x, xmmSaves.any (fun s => match s with | .saveXmm _ x' _ => x' == x | _ => false) = true →
      (execUnwind stBody (emitUnwindForProlog prolog)).xmms x = st0.xmms x)
  rw [hOutEq]
  -- Phase 1: unwind XMM saves
  have hXmmInv := execUnwind_saveXmm_inverts st4 stBody xmmSaves hXmm hXmmNodup
    (by rw [hBodyRsp, hPrologEq]) (by rw [hBodyMem128, hPrologEq])
  obtain ⟨hx_rsp, _, hx_mem64, hx_xmms⟩ := hXmmInv
  -- Phase 2: unwind sub rsp, allocBytes
  have hst2_rsp : st2.rsp = st0.rsp - 8 := rfl
  have hno_cp : totalPrologRspSub calleePushes ≤ st2.rsp := by omega
  have hst3_rsp : st3.rsp = st2.rsp - totalPrologRspSub calleePushes :=
    execProlog_rsp st2 calleePushes hno_cp
  have hst4_rsp : st4.rsp = st3.rsp - allocBytes := rfl
  have hU1_rsp : stU1.rsp = st4.rsp := hx_rsp
  have hU2_rsp : stU2.rsp = st3.rsp := by
    dsimp only [stU2, emitUnwindForStep]
    by_cases ha : allocBytes = 0
    · simp only [ha, ↓reduceIte, execUnwind]
      omega
    · simp only [ha, ↓reduceIte, execUnwind, execUnwindOp]
      omega
  have hU2_mem64 : stU2.mem64 = stBody.mem64 := by
    dsimp only [stU2]
    rw [execUnwind_preserves_mem64]
    exact hx_mem64
  have hU2_xmms : stU2.xmms = stU1.xmms := by
    dsimp only [stU2, emitUnwindForStep]
    by_cases ha : allocBytes = 0
    · simp [ha, execUnwind]
    · simp [ha, execUnwind, execUnwindOp]
  have hst4_eq_body : stBody.rsp = st4.rsp := by
    rw [hBodyRsp, hPrologEq, execProlog_saveXmm_preserves_rsp st4 xmmSaves hXmm]
  have hU2_mem64_agree : ∀ a, a ≥ stU2.rsp → stU2.mem64 a = st3.mem64 a := by
    intro a ha
    rw [hU2_mem64]
    have ha' : a ≥ stBody.rsp + allocBytes := by omega
    rw [hBodyMem64 a ha', hPrologEq, execProlog_saveXmm_preserves_mem64 st4 xmmSaves hXmm]
    rfl
  -- Phase 3: unwind callee-saved GPR pushes
  have hCpInv := execUnwind_pushGpr_inverts st2 stU2 calleePushes hPush hno_cp hU2_rsp hU2_mem64_agree
  obtain ⟨hcp_rsp, hcp_gprs⟩ := hCpInv
  have hU3_rsp : stU3.rsp = st2.rsp := hcp_rsp
  have hU3_mem64 : stU3.mem64 = stU2.mem64 := execUnwind_preserves_mem64 stU2 _
  have hU3_xmms : stU3.xmms = stU2.xmms := execUnwind_pushGpr_preserves_xmms stU2 calleePushes hPush
  -- Phase 4: unwind push rbp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [emitUnwindForStep, execUnwind, execUnwindOp, hU3_rsp, hst2_rsp]
    omega
  · simp only [emitUnwindForStep, execUnwind, execUnwindOp, updateGpr, ↓reduceIte,
      hU3_rsp, hU3_mem64]
    have hge3 : st2.rsp ≥ stU2.rsp := by omega
    rw [hU2_mem64_agree st2.rsp hge3]
    have hpres := execProlog_preserves_mem64_above st2 calleePushes st2.rsp hno_cp (Nat.le_refl _)
    rw [hpres]
    simp [st2, st1, execPrologStep, updateMem64]
  · intro r hr
    by_cases hrbp : r = rRBP
    · subst hrbp
      simp only [emitUnwindForStep, execUnwind, execUnwindOp, updateGpr, ↓reduceIte,
        hU3_rsp, hU3_mem64]
      have hge3 : st2.rsp ≥ stU2.rsp := by omega
      rw [hU2_mem64_agree st2.rsp hge3]
      have hpres := execProlog_preserves_mem64_above st2 calleePushes st2.rsp hno_cp (Nat.le_refl _)
      rw [hpres]
      simp [st2, st1, execPrologStep, updateMem64]
    · simp only [emitUnwindForStep, execUnwind, execUnwindOp, updateGpr, hrbp, ↓reduceIte]
      change stU3.gprs r = st0.gprs r
      rw [hcp_gprs r]
      simp only [hr, ↓reduceIte]
      simp [st2, st1, execPrologStep, updateGpr, hrbp]
  · intro x hx
    simp only [emitUnwindForStep, execUnwind, execUnwindOp]
    rw [hU3_xmms, hU2_xmms]
    have hx' := hx_xmms x
    simp only [hx, ↓reduceIte] at hx'
    change stU1.xmms x = st0.xmms x
    rw [hx']
    exact congrFun (execProlog_pushGpr_preserves_xmms st2 calleePushes hPush) x

/-! ============================================================================
    Section 3C: Descending Offset Monotonicity & Mid-Prologue Partial Unwind
    ============================================================================ -/

/-- Strictly increasing prologue instruction end-offsets. -/
def offsetsStrictlyIncreasing : List PrologStep → Prop
  | [] => True
  | [_] => True
  | s1 :: s2 :: rest => s1.endOff < s2.endOff ∧ offsetsStrictlyIncreasing (s2 :: rest)

/-- Non-increasing (descending) SEH `UNWIND_CODE` offsets, matching `verify_x64_unwind_codes`. -/
def unwindOffsetsDescending : List SehUnwindOp → Prop
  | [] => True
  | [_] => True
  | o1 :: o2 :: rest => o2.codeOff ≤ o1.codeOff ∧ unwindOffsetsDescending (o2 :: rest)

/-- Windows SEH virtual unwinder filter at mid-prologue PC offset `pcOff`:
    keeps only unwind codes with `codeOff ≤ pcOff` (skipping not-yet-executed instructions). -/
def filterUnwindAtPc (pcOff : Nat) (ops : List SehUnwindOp) : List SehUnwindOp :=
  ops.filter (fun op => decide (op.codeOff ≤ pcOff))

/-- Prefix of prologue steps that have completed at or before `pcOff`. -/
def executedPrologAtPc (pcOff : Nat) (steps : List PrologStep) : List PrologStep :=
  steps.filter (fun s => decide (s.endOff ≤ pcOff))

/-- Theorem 3.9 (Mid-Prologue Partial-Unwind Commutation & Exact Frame-Delta Inversion):
    At ANY mid-prologue PC offset `pcOff`, filtering the full function's `UNWIND_CODE`s
    by `codeOff ≤ pcOff` produces the EXACT same unwind code list as emitting unwind codes
    for the executed prologue prefix `steps.filter (·.endOff ≤ pcOff)` — and therefore
    inverts the exact partial frame delta of the partially-executed prologue! -/
theorem filterUnwindAtPc_commutes (pcOff : Nat) (steps : List PrologStep) :
    filterUnwindAtPc pcOff (emitUnwindForProlog steps) =
      emitUnwindForProlog (executedPrologAtPc pcOff steps) := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    unfold filterUnwindAtPc executedPrologAtPc at *
    simp only [emitUnwindForProlog, List.filter_append, List.filter_cons]
    rw [ih]
    cases s with
    | pushGpr off r =>
      by_cases h : off ≤ pcOff
      · simp [h, emitUnwindForStep, emitUnwindForProlog, SehUnwindOp.codeOff, PrologStep.endOff]
      · simp [h, emitUnwindForStep, SehUnwindOp.codeOff, PrologStep.endOff]
    | movRbpRsp off =>
      by_cases h : off ≤ pcOff
      · simp [h, emitUnwindForStep, emitUnwindForProlog, PrologStep.endOff]
      · simp [h, emitUnwindForStep, PrologStep.endOff]
    | subRsp off n =>
      by_cases h : off ≤ pcOff <;> by_cases hn : n = 0
      · simp [h, hn, emitUnwindForStep, emitUnwindForProlog, PrologStep.endOff]
      · simp [h, hn, emitUnwindForStep, emitUnwindForProlog, SehUnwindOp.codeOff, PrologStep.endOff]
      · simp [h, hn, emitUnwindForStep, PrologStep.endOff]
      · simp [h, hn, emitUnwindForStep, SehUnwindOp.codeOff, PrologStep.endOff]
    | saveXmm off x d =>
      by_cases h : off ≤ pcOff
      · simp [h, emitUnwindForStep, emitUnwindForProlog, SehUnwindOp.codeOff, PrologStep.endOff]
      · simp [h, emitUnwindForStep, SehUnwindOp.codeOff, PrologStep.endOff]

theorem mid_prolog_unwind_delta_exact (pcOff : Nat) (steps : List PrologStep) :
    totalUnwindRspDelta (filterUnwindAtPc pcOff (emitUnwindForProlog steps)) =
      totalPrologRspSub (executedPrologAtPc pcOff steps) := by
  rw [filterUnwindAtPc_commutes]
  exact seh_unwind_delta_eq_prolog_sub _

/-- Lemma: Every `SehUnwindOp` emitted by `emitUnwindForProlog steps` has `codeOff` bounded by
    any upper bound on `steps`. -/
theorem emitUnwindForProlog_mem_bound (steps : List PrologStep) (bound : Nat)
    (h : ∀ s ∈ steps, s.endOff ≤ bound) :
    ∀ op ∈ emitUnwindForProlog steps, op.codeOff ≤ bound := by
  induction steps with
  | nil => intro op hop; cases hop
  | cons s ss ih =>
    intro op hop
    simp only [emitUnwindForProlog, List.mem_append] at hop
    cases hop with
    | inl hss =>
      exact ih (fun s' hs' => h s' (List.mem_cons_of_mem s hs')) op hss
    | inr hs =>
      have hsb := h s (List.mem_cons_self ..)
      cases s with
      | pushGpr off r =>
        simp only [emitUnwindForStep, List.mem_singleton] at hs
        subst hs; exact hsb
      | movRbpRsp off =>
        simp only [emitUnwindForStep, List.not_mem_nil] at hs
      | subRsp off n =>
        by_cases hn : n = 0
        · simp [emitUnwindForStep, hn] at hs
        · simp only [emitUnwindForStep, hn, ↓reduceIte, List.mem_singleton] at hs
          subst hs; exact hsb
      | saveXmm off x d =>
        simp only [emitUnwindForStep, List.mem_singleton] at hs
        subst hs; exact hsb

/-- Lemma: Appending an op with `codeOff ≤` all elements of a descending list preserves
    `unwindOffsetsDescending`. -/
theorem unwindOffsetsDescending_append_single (ops : List SehUnwindOp) (op : SehUnwindOp)
    (hDesc : unwindOffsetsDescending ops)
    (hLe : ∀ o ∈ ops, op.codeOff ≤ o.codeOff) :
    unwindOffsetsDescending (ops ++ [op]) := by
  induction ops with
  | nil => trivial
  | cons o1 rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, unwindOffsetsDescending]
      exact ⟨hLe o1 (List.mem_cons_self ..), trivial⟩
    | cons o2 tl =>
      simp only [unwindOffsetsDescending] at hDesc
      simp only [List.cons_append, unwindOffsetsDescending]
      refine ⟨hDesc.1, ih hDesc.2 (fun o ho => hLe o (List.mem_cons_of_mem o1 ho))⟩

/-- Theorem 3.10 (Descending Offset Monotonicity):
    If prologue steps have strictly increasing end-offsets, then `emitUnwindForProlog steps`
    is guaranteed to satisfy `unwindOffsetsDescending` (required by Win64 SEH spec and
    checked by `verify_x64_unwind_codes`). -/
theorem emitUnwindForProlog_descending (steps : List PrologStep)
    (hInc : offsetsStrictlyIncreasing steps) :
    unwindOffsetsDescending (emitUnwindForProlog steps) := by
  induction steps with
  | nil => trivial
  | cons s ss ih =>
    have hssInc : offsetsStrictlyIncreasing ss := by
      cases ss with
      | nil => trivial
      | cons s2 tl => exact hInc.2
    have hDescSS := ih hssInc
    have hGtAll : ∀ s' ∈ ss, s.endOff < s'.endOff := by
      have aux : ∀ (a : PrologStep) (l : List PrologStep),
          offsetsStrictlyIncreasing (a :: l) → ∀ b ∈ l, a.endOff < b.endOff := by
        intro a l
        induction l generalizing a with
        | nil => intro _ b hb; cases hb
        | cons x xs ih2 =>
          intro hI b hb
          simp only [List.mem_cons] at hb
          cases hb with
          | inl hbx => subst hbx; exact hI.1
          | inr hbxs => exact Nat.lt_trans hI.1 (ih2 x hI.2 b hbxs)
      exact aux s ss hInc
    have hOpGt : ∀ o ∈ emitUnwindForProlog ss, s.endOff ≤ o.codeOff := by
      have aux2 : ∀ (l : List PrologStep),
          (∀ s' ∈ l, s.endOff ≤ s'.endOff) →
          ∀ o ∈ emitUnwindForProlog l, s.endOff ≤ o.codeOff := by
        intro l hl
        induction l with
        | nil => intro o ho; cases ho
        | cons x xs ih3 =>
          intro o ho
          simp only [emitUnwindForProlog, List.mem_append] at ho
          cases ho with
          | inl hxs => exact ih3 (fun s' hs' => hl s' (List.mem_cons_of_mem x hs')) o hxs
          | inr hx =>
            have hxb := hl x (List.mem_cons_self ..)
            cases x with
            | pushGpr off r =>
              simp only [emitUnwindForStep, List.mem_singleton] at hx
              subst hx; exact hxb
            | movRbpRsp _ => simp [emitUnwindForStep] at hx
            | subRsp off n =>
              by_cases hn : n = 0
              · simp [emitUnwindForStep, hn] at hx
              · simp only [emitUnwindForStep, hn, ↓reduceIte, List.mem_singleton] at hx
                subst hx; exact hxb
            | saveXmm off x' d =>
              simp only [emitUnwindForStep, List.mem_singleton] at hx
              subst hx; exact hxb
      exact aux2 ss (fun s' hs' => Nat.le_of_lt (hGtAll s' hs'))
    simp only [emitUnwindForProlog]
    cases s with
    | pushGpr off r =>
      exact unwindOffsetsDescending_append_single _ _ hDescSS hOpGt
    | movRbpRsp _ =>
      simpa [emitUnwindForStep] using hDescSS
    | subRsp off n =>
      by_cases hn : n = 0
      · simpa [emitUnwindForStep, hn] using hDescSS
      · simp only [emitUnwindForStep, hn, ↓reduceIte]
        exact unwindOffsetsDescending_append_single _ _ hDescSS hOpGt
    | saveXmm off x d =>
      exact unwindOffsetsDescending_append_single _ _ hDescSS hOpGt

/-! ============================================================================
    Section 3D: PE/COFF64 `.pdata` (12 B) & `.xdata` (4-Byte Aligned) Framing
    ============================================================================ -/

/-- Exact `.pdata` `RUNTIME_FUNCTION` 12-byte encoder matching `emit_win64_seh` (lines 164-166). -/
def emitWin64Pdata (beginRva codeBytes xdataRva : Nat) : List Nat :=
  pushU32LE beginRva ++ pushU32LE (beginRva + codeBytes) ++ pushU32LE xdataRva

/-- Exact `.xdata` `UNWIND_INFO` encoder matching `emit_win64_seh` (lines 155-163):
    4-byte header `[1, prolog_bytes % 256, slot_cnt % 256, 0]` + `codes` + 2-byte zero pad
    when `slot_cnt` is odd so `.xdata` is always 4-byte aligned. -/
def emitWin64Xdata (prologBytes : Nat) (codeBytes : List Nat) : List Nat :=
  let slotCnt := codeBytes.length / 2
  let hdr := [1, prologBytes % 256, slotCnt % 256, 0]
  let raw := hdr ++ codeBytes
  if slotCnt % 2 = 1 then raw ++ [0, 0] else raw

/-- Theorem 3.11 (`.pdata` 12-Byte Framing & RVA Range Exactness):
    `emitWin64Pdata` always emits exactly 12 bytes, and decoding `beginRva` and `endRva`
    recovers `endRva = beginRva + codeBytes`. -/
theorem emitWin64Pdata_len (beginRva codeBytes xdataRva : Nat) :
    (emitWin64Pdata beginRva codeBytes xdataRva).length = 12 := by
  rfl

theorem emitWin64Pdata_rva_roundtrip (beginRva codeBytes xdataRva : Nat)
    (hb : beginRva + codeBytes < 4294967296) (hx : xdataRva < 4294967296) :
    let pd := emitWin64Pdata beginRva codeBytes xdataRva
    readU32LE pd[0]! pd[1]! pd[2]! pd[3]! = beginRva ∧
    readU32LE pd[4]! pd[5]! pd[6]! pd[7]! = beginRva + codeBytes ∧
    readU32LE pd[8]! pd[9]! pd[10]! pd[11]! = xdataRva := by
  have hb0 : beginRva < 4294967296 := by omega
  dsimp only [emitWin64Pdata, pushU32LE]
  simp only [List.cons_append, List.nil_append, List.getElem!_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact ⟨readU32LE_pushU32LE beginRva hb0,
    readU32LE_pushU32LE (beginRva + codeBytes) hb,
    readU32LE_pushU32LE xdataRva hx⟩

/-- Theorem 3.12 (`.xdata` 4-Byte Alignment & `verify_seh_unwind` Exact Length Formula):
    Whenever `codeBytes` consists of 16-bit `UNWIND_CODE` slots (`codeBytes.length % 2 = 0`),
    `emitWin64Xdata prologBytes codeBytes` has:
    - length `4 + ((slotCnt + 1) / 2) * 4` (matching `verify_seh_unwind` line 256!)
    - length strictly divisible by 4 (`len % 4 = 0`) for BOTH even and odd `slotCnt`
    - header byte 0 = `1` (`Version = 1, Flags = 0`). -/
theorem emitWin64Xdata_aligned (prologBytes : Nat) (codeBytes : List Nat)
    (hEven : codeBytes.length % 2 = 0) :
    let xd := emitWin64Xdata prologBytes codeBytes
    let slotCnt := codeBytes.length / 2
    xd.length = 4 + ((slotCnt + 1) / 2) * 4 ∧
    xd.length % 4 = 0 ∧
    xd[0]! = 1 := by
  dsimp only [emitWin64Xdata]
  by_cases hOdd : (codeBytes.length / 2) % 2 = 1
  · simp only [hOdd, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    refine ⟨by omega, by omega, rfl⟩
  · simp only [hOdd, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    refine ⟨by omega, by omega, rfl⟩

/-! ============================================================================
    Part 4: Explicit Fail-Closed Negative Controls (`¬ ...`) & Concrete Witnesses
    ============================================================================ -/

/-- Negative Control 1: Without shifting (`isSret = false`), explicit parameter `a0`
    collides with hidden `sret` in `rcx`! -/
theorem neg_ctrl_unshifted_sret_collides_rcx :
    ¬ (win64ArgLoc false .gpr 0 ≠ win64SretLoc) := by
  decide

/-- Negative Control 2: If shadow space were omitted (`0` instead of `32`), stack arg `a3`
    would land at `[rsp + 0]`, violating the 32-byte Win64 shadow-space invariant. -/
theorem neg_ctrl_missing_shadow_space :
    ¬ (0 + (4 - win64RegArgSlots) * win64SlotBytes ≥ win64ShadowBytes) := by
  decide

/-- Negative Control 3: Omitting 16-byte alignment padding for `call` (8) + `push rbp` (8) +
    1 callee-saved GPR push (8) + `sub rsp, 32` (32) = 56 bytes breaks 16-byte alignment! -/
theorem neg_ctrl_unaligned_odd_push_frame :
    ¬ ((8 + 8 + 1 * 8 + 32) % 16 = 0) := by
  decide

/-- Negative Control 4: A non-8-byte-aligned allocation (`allocBytes = 12`) cannot be
    encoded losslessly by `UWOP_ALLOC_SMALL` (`info * 8 + 8`). -/
theorem neg_ctrl_non8_alloc_fails_roundtrip :
    ¬ (decodeOneUnwindCode (encodeAllocBytes 10 12) = some (.allocStack 10 12, [])) := by
  decide

/-- Negative Control 5: Ascending (non-descending) `UNWIND_CODE` offsets fail
    `unwindOffsetsDescending`. -/
theorem neg_ctrl_ascending_unwind_offsets_rejected :
    ¬ unwindOffsetsDescending [.pushNonvol 1 rRBP, .allocStack 8 32] := by
  simp [unwindOffsetsDescending, SehUnwindOp.codeOff]

/-- Negative Control 6: Unpadded odd `slotCnt = 3` `.xdata` (`4 + 6 = 10` bytes) violates
    PE/COFF64 4-byte `.xdata` alignment. -/
theorem neg_ctrl_unpadded_odd_xdata_misaligned :
    ¬ ((4 + 3 * 2) % 4 = 0) := by
  decide

/-- Concrete Witness 1: 6-argument `S1Word` `sret` call (`a0..a5`) maps bijectively to
    `[rdx, r8, r9, [rsp+32], [rsp+40], [rsp+48]]` with `sret` in `rcx`. -/
theorem witness_6arg_sret_mapping :
    [win64ArgLoc true .gpr 0, win64ArgLoc true .gpr 1, win64ArgLoc true .gpr 2,
     win64ArgLoc true .gpr 3, win64ArgLoc true .gpr 4, win64ArgLoc true .gpr 5] =
    [.gpr rRDX, .gpr rR8, .gpr rR9, .stack 32, .stack 40, .stack 48] := by
  decide

/-- Concrete Witness 2: `win64PlanFrame` for 3 callee GPRs, 2 callee XMMs, 1 spill,
    `sret = true`, `outStk = 2` produces 16-byte aligned `sretOff = 48`, `xmmBase = 64`,
    `subRsp = 104`, and `(3 * 8 + 104) % 16 = 0` (`128 % 16 = 0`). -/
theorem witness_frame_plan_sret_xmm :
    let fp := win64PlanFrame 3 2 1 true 2 true 0
    fp.shadowBytes = 32 ∧ fp.sretRspOff = 48 ∧ fp.xmmRspBase = 64 ∧
    fp.subRsp = 104 ∧ (3 * 8 + fp.subRsp) % 16 = 0 := by
  decide

/-- Concrete Witness 3: All 3 SEH allocation tiers (`48` small, `256` 16-bit large,
    `600000` 32-bit `__chkstk` large) round-trip byte-identically through `decodeOneUnwindCode`. -/
theorem witness_seh_alloc_all_3_tiers :
    decodeOneUnwindCode (encodeAllocBytes 12 48) = some (.allocStack 12 48, []) ∧
    decodeOneUnwindCode (encodeAllocBytes 15 256) = some (.allocStack 15 256, []) ∧
    decodeOneUnwindCode (encodeAllocBytes 22 600000) = some (.allocStack 22 600000, []) := by
  decide

/-- Concrete Witness 4: Complete prologue (`push rbp; mov rbp, rsp; push rbx; sub rsp, 48;
    movaps [rsp+32], xmm6`) has `prologDelta = 64`, `unwindDelta = 64`, and `.xdata` is
    16 bytes (4-byte aligned with 2-byte pad for 5 slots). -/
theorem witness_full_prologue_unwind_and_xdata :
    let steps : List PrologStep :=
      [.pushGpr 1 rRBP, .movRbpRsp 4, .pushGpr 5 rRBX, .subRsp 9 48, .saveXmm 14 xmm6 32]
    let codes :=
      encodeXmmSaveBytes 14 xmm6 32 ++
      encodeAllocBytes 9 48 ++
      encodePushNonvolBytes 5 rRBX ++
      encodePushNonvolBytes 1 rRBP
    let xd := emitWin64Xdata 14 codes
    totalPrologRspSub steps = 64 ∧
    totalUnwindRspDelta (emitUnwindForProlog steps) = 64 ∧
    codes.length = 10 ∧
    xd.length = 16 ∧
    xd.length % 4 = 0 := by
  decide

end ZedVerify.Coff64Win64SretUnwindSound
