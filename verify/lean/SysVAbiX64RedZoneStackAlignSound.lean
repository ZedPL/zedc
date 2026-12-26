/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  System V AMD64 ABI — 16-Byte Stack Alignment, 128-Byte Red Zone,
  6-GPR / 8-XMM Argument Passing & Callee-Saved Register Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SysVAbiX64RedZoneStackAlignSound.lean

  Standalone zero-trust proof (`lean --trust=0 -DwarningAsError=true`),
  zero external imports beyond Lean 4 core `Init`, zero `sorry`/`axiom`/`admit`/`unsafe`.
-/

namespace ZedVerify.SysVAbiX64RedZoneStackAlignSound

/-! ============================================================================
    Part 1: System V AMD64 Register File & Calling Convention Classification
    ============================================================================ -/

/-- All 16 x86-64 64-bit general-purpose registers. -/
inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- All 16 x86-64 128-bit XMM/SSE registers. -/
inductive Xmm where
  | xmm0  | xmm1  | xmm2  | xmm3  | xmm4  | xmm5  | xmm6  | xmm7
  | xmm8  | xmm9  | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq, Repr

/-- System V AMD64 callee-saved GPRs: `rbx, rbp, r12, r13, r14, r15`. -/
def isCalleeSavedGpr : Gpr → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- System V AMD64 callee-saved XMMs: none (all 16 XMM registers are caller-saved). -/
def isCalleeSavedXmm : Xmm → Bool := fun _ => false

/-- Canonical ordered list of the 6 System V AMD64 callee-saved GPRs. -/
def calleeSavedGprs : List Gpr :=
  [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Canonical ordered list of the 6 System V AMD64 integer argument GPRs (§3.2.3). -/
def intArgGprs : List Gpr :=
  [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Canonical ordered list of the 8 System V AMD64 SSE/FP argument XMMs (§3.2.3). -/
def sseArgXmms : List Xmm :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7]

/-- System V AMD64 128-byte red zone size below `RSP` (§3.2.2). -/
def redZoneBytes : Nat := 128

/-- Indexed lookup into the 6 integer argument GPRs. -/
def intArgGprAt : Nat → Option Gpr
  | 0 => some .rdi
  | 1 => some .rsi
  | 2 => some .rdx
  | 3 => some .rcx
  | 4 => some .r8
  | 5 => some .r9
  | _ => none

/-- Indexed lookup into the 8 SSE argument XMMs. -/
def sseArgXmmAt : Nat → Option Xmm
  | 0 => some .xmm0
  | 1 => some .xmm1
  | 2 => some .xmm2
  | 3 => some .xmm3
  | 4 => some .xmm4
  | 5 => some .xmm5
  | 6 => some .xmm6
  | 7 => some .xmm7
  | _ => none

theorem calleeSavedGprs_length : calleeSavedGprs.length = 6 := rfl

theorem intArgGprs_length : intArgGprs.length = 6 := rfl

theorem sseArgXmms_length : sseArgXmms.length = 8 := rfl

theorem calleeSavedGprs_nodup : calleeSavedGprs.Nodup := by
  decide

theorem intArgGprs_nodup : intArgGprs.Nodup := by
  decide

theorem sseArgXmms_nodup : sseArgXmms.Nodup := by
  decide

theorem calleeSavedGprs_mem_iff (r : Gpr) :
    r ∈ calleeSavedGprs ↔ isCalleeSavedGpr r = true := by
  cases r <;> decide

theorem intArgGprs_disjoint_calleeSaved (r : Gpr) (h : r ∈ intArgGprs) :
    isCalleeSavedGpr r = false ∧ r ≠ .rsp := by
  cases r <;> simp_all [intArgGprs, isCalleeSavedGpr]

theorem calleeSavedGpr_ne_rsp (r : Gpr) (h : isCalleeSavedGpr r = true) :
    r ≠ .rsp := by
  cases r <;> simp_all [isCalleeSavedGpr]

theorem intArgGprAt_some_iff (i : Nat) (r : Gpr) :
    intArgGprAt i = some r → i < 6 ∧ r ∈ intArgGprs := by
  intro h
  match i with
  | 0 => simp [intArgGprAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 1 => simp [intArgGprAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 2 => simp [intArgGprAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 3 => simp [intArgGprAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 4 => simp [intArgGprAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 5 => simp [intArgGprAt] at h; subst h; exact ⟨by omega, by decide⟩
  | n + 6 => simp [intArgGprAt] at h

theorem intArgGprAt_injective {i j : Nat} {r : Gpr}
    (hi : intArgGprAt i = some r) (hj : intArgGprAt j = some r) : i = j := by
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 3, 3 => rfl
  | 4, 4 => rfl
  | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
      simp [intArgGprAt] at hi hj; rw [← hi] at hj; cases hj
  | _ + 6, _ => simp [intArgGprAt] at hi
  | _, _ + 6 => simp [intArgGprAt] at hj

theorem sseArgXmmAt_some_iff (i : Nat) (x : Xmm) :
    sseArgXmmAt i = some x → i < 8 ∧ x ∈ sseArgXmms := by
  intro h
  match i with
  | 0 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 1 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 2 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 3 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 4 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 5 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 6 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | 7 => simp [sseArgXmmAt] at h; subst h; exact ⟨by omega, by decide⟩
  | n + 8 => simp [sseArgXmmAt] at h

theorem sseArgXmmAt_injective {i j : Nat} {x : Xmm}
    (hi : sseArgXmmAt i = some x) (hj : sseArgXmmAt j = some x) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 =>
      simp [sseArgXmmAt] at hi hj; rw [← hi] at hj; cases hj
  | _ + 8, _ => simp [sseArgXmmAt] at hi
  | _, _ + 8 => simp [sseArgXmmAt] at hj

/-! ============================================================================
    Part 2: 6-GPR / 8-XMM Argument Classification & Stack Overflow Allocator
    ============================================================================ -/

/-- System V AMD64 eightbyte parameter class (INTEGER vs SSE). -/
inductive ArgClass where
  | integer
  | sse
  deriving DecidableEq, Repr

/-- Physical calling-convention location assigned to an argument eightbyte. -/
inductive ArgLoc where
  | inGpr (r : Gpr)
  | inXmm (x : Xmm)
  | onStack (byteOff : Nat)
  deriving DecidableEq, Repr

/-- Predicate identifying stack-spilled argument locations. -/
def ArgLoc.isStack : ArgLoc → Bool
  | .onStack _ => true
  | _ => false

/-- Recursive System V AMD64 register/stack argument allocator.
    Assigns the first 6 INTEGER arguments to `rdi..r9`, the first 8 SSE arguments
    to `xmm0..xmm7`, and spills any excess arguments to 8-byte aligned stack slots
    above `RSP` at the call site (`0, 8, 16, ...`). -/
def assignArgsAux (intIdx sseIdx stackSlot : Nat) : List ArgClass → List ArgLoc
  | [] => []
  | .integer :: rest =>
      match intArgGprAt intIdx with
      | some r => .inGpr r :: assignArgsAux (intIdx + 1) sseIdx stackSlot rest
      | none   => .onStack (stackSlot * 8) :: assignArgsAux intIdx sseIdx (stackSlot + 1) rest
  | .sse :: rest =>
      match sseArgXmmAt sseIdx with
      | some x => .inXmm x :: assignArgsAux intIdx (sseIdx + 1) stackSlot rest
      | none   => .onStack (stackSlot * 8) :: assignArgsAux intIdx sseIdx (stackSlot + 1) rest

/-- Top-level System V AMD64 argument location assignment. -/
def assignArgs (args : List ArgClass) : List ArgLoc :=
  assignArgsAux 0 0 0 args

/-- Count of INTEGER arguments in a signature. -/
def countInt : List ArgClass → Nat
  | [] => 0
  | .integer :: rest => 1 + countInt rest
  | .sse :: rest => countInt rest

/-- Count of SSE arguments in a signature. -/
def countSse : List ArgClass → Nat
  | [] => 0
  | .integer :: rest => countSse rest
  | .sse :: rest => 1 + countSse rest

theorem assignArgsAux_length (intIdx sseIdx stackSlot : Nat) (args : List ArgClass) :
    (assignArgsAux intIdx sseIdx stackSlot args).length = args.length := by
  induction args generalizing intIdx sseIdx stackSlot with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | integer =>
          unfold assignArgsAux
          cases intArgGprAt intIdx <;> simp [ih]
      | sse =>
          unfold assignArgsAux
          cases sseArgXmmAt sseIdx <;> simp [ih]

theorem assignArgs_length (args : List ArgClass) :
    (assignArgs args).length = args.length :=
  assignArgsAux_length 0 0 0 args

/-- Lower-bound invariant on indices emitted by `assignArgsAux`. -/
theorem assignArgsAux_bounds (intIdx sseIdx stackSlot : Nat) (args : List ArgClass) :
    ∀ loc ∈ assignArgsAux intIdx sseIdx stackSlot args,
      (∀ r, loc = .inGpr r → ∃ j, intIdx ≤ j ∧ intArgGprAt j = some r) ∧
      (∀ x, loc = .inXmm x → ∃ j, sseIdx ≤ j ∧ sseArgXmmAt j = some x) ∧
      (∀ off, loc = .onStack off → ∃ s, stackSlot ≤ s ∧ off = s * 8) := by
  induction args generalizing intIdx sseIdx stackSlot with
  | nil =>
      intro loc hmem
      cases hmem
  | cons a rest ih =>
      intro loc hmem
      cases a with
      | integer =>
          unfold assignArgsAux at hmem
          cases hreg : intArgGprAt intIdx with
          | some r0 =>
              rw [hreg] at hmem
              cases hmem with
              | head =>
                  refine ⟨?_, ?_, ?_⟩
                  · intro r hr; cases hr; exact ⟨intIdx, Nat.le_refl _, hreg⟩
                  · intro x hx; cases hx
                  · intro off hoff; cases hoff
              | tail _ htail =>
                  have ⟨h1, h2, h3⟩ := ih (intIdx + 1) sseIdx stackSlot loc htail
                  refine ⟨?_, h2, h3⟩
                  intro r hr
                  obtain ⟨j, hj, hjr⟩ := h1 r hr
                  exact ⟨j, by omega, hjr⟩
          | none =>
              rw [hreg] at hmem
              cases hmem with
              | head =>
                  refine ⟨?_, ?_, ?_⟩
                  · intro r hr; cases hr
                  · intro x hx; cases hx
                  · intro off hoff; cases hoff; exact ⟨stackSlot, Nat.le_refl _, rfl⟩
              | tail _ htail =>
                  have ⟨h1, h2, h3⟩ := ih intIdx sseIdx (stackSlot + 1) loc htail
                  refine ⟨h1, h2, ?_⟩
                  intro off hoff
                  obtain ⟨s, hs, hsoff⟩ := h3 off hoff
                  exact ⟨s, by omega, hsoff⟩
      | sse =>
          unfold assignArgsAux at hmem
          cases hreg : sseArgXmmAt sseIdx with
          | some x0 =>
              rw [hreg] at hmem
              cases hmem with
              | head =>
                  refine ⟨?_, ?_, ?_⟩
                  · intro r hr; cases hr
                  · intro x hx; cases hx; exact ⟨sseIdx, Nat.le_refl _, hreg⟩
                  · intro off hoff; cases hoff
              | tail _ htail =>
                  have ⟨h1, h2, h3⟩ := ih intIdx (sseIdx + 1) stackSlot loc htail
                  refine ⟨h1, ?_, h3⟩
                  intro x hx
                  obtain ⟨j, hj, hjx⟩ := h2 x hx
                  exact ⟨j, by omega, hjx⟩
          | none =>
              rw [hreg] at hmem
              cases hmem with
              | head =>
                  refine ⟨?_, ?_, ?_⟩
                  · intro r hr; cases hr
                  · intro x hx; cases hx
                  · intro off hoff; cases hoff; exact ⟨stackSlot, Nat.le_refl _, rfl⟩
              | tail _ htail =>
                  have ⟨h1, h2, h3⟩ := ih intIdx sseIdx (stackSlot + 1) loc htail
                  refine ⟨h1, h2, ?_⟩
                  intro off hoff
                  obtain ⟨s, hs, hsoff⟩ := h3 off hoff
                  exact ⟨s, by omega, hsoff⟩

/-- **Zero-Aliasing Theorem:** Every argument in `assignArgs args` is assigned a
    pairwise distinct physical register or stack slot. -/
theorem assignArgsAux_nodup (intIdx sseIdx stackSlot : Nat) (args : List ArgClass) :
    (assignArgsAux intIdx sseIdx stackSlot args).Nodup := by
  induction args generalizing intIdx sseIdx stackSlot with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      cases a with
      | integer =>
          unfold assignArgsAux
          cases hreg : intArgGprAt intIdx with
          | some r0 =>
              rw [List.nodup_cons]
              refine ⟨?_, ih (intIdx + 1) sseIdx stackSlot⟩
              intro hmem
              have ⟨h1, _, _⟩ := assignArgsAux_bounds (intIdx + 1) sseIdx stackSlot rest (.inGpr r0) hmem
              obtain ⟨j, hj, hjr⟩ := h1 r0 rfl
              have heq := intArgGprAt_injective hreg hjr
              omega
          | none =>
              rw [List.nodup_cons]
              refine ⟨?_, ih intIdx sseIdx (stackSlot + 1)⟩
              intro hmem
              have ⟨_, _, h3⟩ :=
                assignArgsAux_bounds intIdx sseIdx (stackSlot + 1) rest (.onStack (stackSlot * 8)) hmem
              obtain ⟨s, hs, hsoff⟩ := h3 (stackSlot * 8) rfl
              omega
      | sse =>
          unfold assignArgsAux
          cases hreg : sseArgXmmAt sseIdx with
          | some x0 =>
              rw [List.nodup_cons]
              refine ⟨?_, ih intIdx (sseIdx + 1) stackSlot⟩
              intro hmem
              have ⟨_, h2, _⟩ := assignArgsAux_bounds intIdx (sseIdx + 1) stackSlot rest (.inXmm x0) hmem
              obtain ⟨j, hj, hjx⟩ := h2 x0 rfl
              have heq := sseArgXmmAt_injective hreg hjx
              omega
          | none =>
              rw [List.nodup_cons]
              refine ⟨?_, ih intIdx sseIdx (stackSlot + 1)⟩
              intro hmem
              have ⟨_, _, h3⟩ :=
                assignArgsAux_bounds intIdx sseIdx (stackSlot + 1) rest (.onStack (stackSlot * 8)) hmem
              obtain ⟨s, hs, hsoff⟩ := h3 (stackSlot * 8) rfl
              omega

theorem assignArgs_nodup (args : List ArgClass) : (assignArgs args).Nodup :=
  assignArgsAux_nodup 0 0 0 args

/-- Every assigned GPR is in `[rdi, rsi, rdx, rcx, r8, r9]`, every assigned XMM is in
    `[xmm0..xmm7]`, and every stack slot offset is 8-byte aligned. -/
theorem assignArgs_locations_valid (args : List ArgClass) :
    ∀ loc ∈ assignArgs args,
      match loc with
      | .inGpr r     => r ∈ intArgGprs ∧ isCalleeSavedGpr r = false ∧ r ≠ .rsp
      | .inXmm x     => x ∈ sseArgXmms
      | .onStack off => off % 8 = 0 := by
  intro loc hmem
  have ⟨h1, h2, h3⟩ := assignArgsAux_bounds 0 0 0 args loc hmem
  cases loc with
  | inGpr r =>
      obtain ⟨j, _, hjr⟩ := h1 r rfl
      have ⟨_, hmemGpr⟩ := intArgGprAt_some_iff j r hjr
      have ⟨hcs, hrsp⟩ := intArgGprs_disjoint_calleeSaved r hmemGpr
      exact ⟨hmemGpr, hcs, hrsp⟩
  | inXmm x =>
      obtain ⟨j, _, hjx⟩ := h2 x rfl
      exact (sseArgXmmAt_some_iff j x hjx).2
  | onStack off =>
      obtain ⟨s, _, hsoff⟩ := h3 off rfl
      omega

/-- When a signature has at most 6 INTEGER and at most 8 SSE arguments,
    every argument fits in registers with zero stack spills. -/
theorem assignArgsAux_no_spill (intIdx sseIdx stackSlot : Nat) (args : List ArgClass)
    (hint : intIdx + countInt args ≤ 6) (hsse : sseIdx + countSse args ≤ 8) :
    ∀ loc ∈ assignArgsAux intIdx sseIdx stackSlot args, loc.isStack = false := by
  induction args generalizing intIdx sseIdx stackSlot with
  | nil =>
      intro loc hmem; cases hmem
  | cons a rest ih =>
      cases a with
      | integer =>
          simp only [countInt, countSse] at hint hsse
          have hlt : intIdx < 6 := by omega
          have hex : ∃ r, intArgGprAt intIdx = some r := by
            match intIdx, hlt with
            | 0, _ => exact ⟨.rdi, rfl⟩
            | 1, _ => exact ⟨.rsi, rfl⟩
            | 2, _ => exact ⟨.rdx, rfl⟩
            | 3, _ => exact ⟨.rcx, rfl⟩
            | 4, _ => exact ⟨.r8, rfl⟩
            | 5, _ => exact ⟨.r9, rfl⟩
          obtain ⟨r, hr⟩ := hex
          intro loc hmem
          unfold assignArgsAux at hmem
          rw [hr] at hmem
          cases hmem with
          | head => rfl
          | tail _ htail =>
              exact ih (intIdx + 1) sseIdx stackSlot (by omega) hsse loc htail
      | sse =>
          simp only [countInt, countSse] at hint hsse
          have hlt : sseIdx < 8 := by omega
          have hex : ∃ x, sseArgXmmAt sseIdx = some x := by
            match sseIdx, hlt with
            | 0, _ => exact ⟨.xmm0, rfl⟩
            | 1, _ => exact ⟨.xmm1, rfl⟩
            | 2, _ => exact ⟨.xmm2, rfl⟩
            | 3, _ => exact ⟨.xmm3, rfl⟩
            | 4, _ => exact ⟨.xmm4, rfl⟩
            | 5, _ => exact ⟨.xmm5, rfl⟩
            | 6, _ => exact ⟨.xmm6, rfl⟩
            | 7, _ => exact ⟨.xmm7, rfl⟩
          obtain ⟨x, hx⟩ := hex
          intro loc hmem
          unfold assignArgsAux at hmem
          rw [hx] at hmem
          cases hmem with
          | head => rfl
          | tail _ htail =>
              exact ih intIdx (sseIdx + 1) stackSlot hint (by omega) loc htail

theorem assignArgs_no_spill (args : List ArgClass)
    (hint : countInt args ≤ 6) (hsse : countSse args ≤ 8) :
    ∀ loc ∈ assignArgs args, loc.isStack = false :=
  assignArgsAux_no_spill 0 0 0 args (by omega) (by omega)

/-! ============================================================================
    Part 3: Machine State, Byte-Addressed Stack, Red Zone & Safe Semantics
    ============================================================================ -/

/-- Functional point update helper. -/
def updateFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem updateFn_eq {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    updateFn f k v k = v := by
  simp [updateFn]

theorem updateFn_ne {α β : Type} [DecidableEq α] (f : α → β) {k x : α} (v : β) (h : x ≠ k) :
    updateFn f k v x = f x := by
  simp [updateFn, h]

/-- Abstract x86-64 machine state for System V AMD64 ABI verification. -/
structure MachineState where
  gpr : Gpr → Nat
  xmm : Xmm → Nat
  rsp : Nat
  mem : Nat → Nat

/-- Abstract effect of a compliant System V AMD64 callee:
    - May clobber all caller-saved GPRs (`rax, rcx, rdx, rsi, rdi, r8..r11`)
    - May clobber all 16 XMM registers (`xmm0..xmm15`)
    - May clobber memory strictly below the call-site `RSP` (including the 8-byte
      return address slot and the entire 128-byte red zone `[rsp - 128, rsp)`)
    - MUST preserve `rsp`, all 6 callee-saved GPRs, and caller memory at `addr ≥ rsp`. -/
structure CalleeEffect where
  clobberGpr : Gpr → Nat
  clobberXmm : Xmm → Nat
  clobberBelowRsp : Nat → Nat

/-- Apply a compliant System V AMD64 callee's ABI-permitted effect at a `call` site. -/
def applySysVCall (ce : CalleeEffect) (s : MachineState) : MachineState :=
  { gpr := fun r =>
      if isCalleeSavedGpr r || r == .rsp then s.gpr r else ce.clobberGpr r
    xmm := fun x => ce.clobberXmm x
    rsp := s.rsp
    mem := fun addr =>
      if addr < s.rsp then ce.clobberBelowRsp addr else s.mem addr }

/-- Machine-level x86-64 instruction subset for SysV ABI frame & red-zone modeling. -/
inductive Instr where
  | push (r : Gpr)
  | pop (r : Gpr)
  | subRsp (n : Nat)
  | addRsp (n : Nat)
  | movGpr (dst : Gpr) (val : Nat)
  | movXmm (dst : Xmm) (val : Nat)
  | storeFrame (off : Nat) (val : Nat)
  | storeRedZone (negOff : Nat) (val : Nat)
  | call (ce : CalleeEffect)

/-- Total operational semantics of a single instruction. -/
def execInstr (s : MachineState) : Instr → MachineState
  | .push r =>
      let rsp' := s.rsp - 8
      { s with rsp := rsp', mem := updateFn s.mem rsp' (s.gpr r) }
  | .pop r =>
      { s with gpr := updateFn s.gpr r (s.mem s.rsp), rsp := s.rsp + 8 }
  | .subRsp n =>
      { s with rsp := s.rsp - n }
  | .addRsp n =>
      { s with rsp := s.rsp + n }
  | .movGpr dst val =>
      { s with gpr := updateFn s.gpr dst val }
  | .movXmm dst val =>
      { s with xmm := updateFn s.xmm dst val }
  | .storeFrame off val =>
      { s with mem := updateFn s.mem (s.rsp + off) val }
  | .storeRedZone negOff val =>
      { s with mem := updateFn s.mem (s.rsp - negOff) val }
  | .call ce =>
      applySysVCall ce s

/-- Total operational semantics of an instruction sequence. -/
def execProg (s : MachineState) : List Instr → MachineState
  | [] => s
  | i :: rest => execProg (execInstr s i) rest

/-- Trap-checked (ABI-enforcing) operational semantics of a single instruction:
    - `call` traps (`none`) unless `s.rsp % 16 = 0` and `redZoneBytes ≤ s.rsp`
    - `storeRedZone negOff _` traps unless `8 ≤ negOff ≤ 128`, `negOff % 8 = 0`, and `negOff ≤ s.rsp`
    - `push` traps unless `8 ≤ s.rsp`; `subRsp n` traps unless `n ≤ s.rsp`. -/
def safeExecInstr (s : MachineState) : Instr → Option MachineState
  | .push r =>
      if 8 ≤ s.rsp then some (execInstr s (.push r)) else none
  | .pop r =>
      some (execInstr s (.pop r))
  | .subRsp n =>
      if n ≤ s.rsp then some (execInstr s (.subRsp n)) else none
  | .addRsp n =>
      some (execInstr s (.addRsp n))
  | .movGpr dst val =>
      some (execInstr s (.movGpr dst val))
  | .movXmm dst val =>
      some (execInstr s (.movXmm dst val))
  | .storeFrame off val =>
      some (execInstr s (.storeFrame off val))
  | .storeRedZone negOff val =>
      if 8 ≤ negOff ∧ negOff ≤ redZoneBytes ∧ negOff % 8 = 0 ∧ negOff ≤ s.rsp then
        some (execInstr s (.storeRedZone negOff val))
      else
        none
  | .call ce =>
      if s.rsp % 16 = 0 ∧ redZoneBytes ≤ s.rsp then
        some (execInstr s (.call ce))
      else
        none

/-- Trap-checked operational semantics of an instruction sequence. -/
def safeExecProg (s : MachineState) : List Instr → Option MachineState
  | [] => some s
  | i :: rest =>
      match safeExecInstr s i with
      | none => none
      | some s' => safeExecProg s' rest

theorem execProg_append (s : MachineState) (p1 p2 : List Instr) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (execInstr s i)

theorem safeExecProg_append (s : MachineState) (p1 p2 : List Instr) (s1 : MachineState)
    (h1 : safeExecProg s p1 = some s1) :
    safeExecProg s (p1 ++ p2) = safeExecProg s1 p2 := by
  induction p1 generalizing s with
  | nil =>
      simp only [safeExecProg] at h1
      cases h1
      rfl
  | cons i rest ih =>
      simp only [List.cons_append, safeExecProg] at h1 ⊢
      cases hs : safeExecInstr s i with
      | none => rw [hs] at h1; cases h1
      | some s' =>
          rw [hs] at h1
          exact ih s' h1

/-! ============================================================================
    Part 4: Call-Site Argument Marshalling & Callee-Entry Unmarshalling
    ============================================================================ -/

/-- Write a single argument value into its assigned SysV ABI location at the call site. -/
def writeArgLoc (s : MachineState) (loc : ArgLoc) (v : Nat) : MachineState :=
  match loc with
  | .inGpr r     => { s with gpr := updateFn s.gpr r v }
  | .inXmm x     => { s with xmm := updateFn s.xmm x v }
  | .onStack off => { s with mem := updateFn s.mem (s.rsp + off) v }

/-- Marshal a list of `(ArgLoc, Nat)` pairs into machine state before `call`. -/
def marshalArgs (s : MachineState) : List (ArgLoc × Nat) → MachineState
  | [] => s
  | (loc, v) :: rest => marshalArgs (writeArgLoc s loc v) rest

/-- Model the x86-64 `call` instruction's stack effect on entry to the callee:
    decrements `RSP` by 8 and stores the return address `retAddr` at `RSP_call - 8`. -/
def enterCallee (retAddr : Nat) (s : MachineState) : MachineState :=
  let rsp' := s.rsp - 8
  { s with rsp := rsp', mem := updateFn s.mem rsp' retAddr }

/-- Read an argument value from its SysV ABI location at callee entry.
    Because `call` pushed an 8-byte return address at `RSP_entry`, stack argument
    at call-site offset `off` is located at `RSP_entry + 8 + off`. -/
def readArgLocAtEntry (s : MachineState) : ArgLoc → Nat
  | .inGpr r     => s.gpr r
  | .inXmm x     => s.xmm x
  | .onStack off => s.mem (s.rsp + 8 + off)

/-- Read all arguments at callee entry. -/
def unmarshalArgsAtEntry (s : MachineState) (locs : List ArgLoc) : List Nat :=
  locs.map (readArgLocAtEntry s)

theorem writeArgLoc_rsp (s : MachineState) (loc : ArgLoc) (v : Nat) :
    (writeArgLoc s loc v).rsp = s.rsp := by
  cases loc <;> rfl

theorem marshalArgs_rsp (s : MachineState) (pairs : List (ArgLoc × Nat)) :
    (marshalArgs s pairs).rsp = s.rsp := by
  induction pairs generalizing s with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨loc, v⟩
      simpa [marshalArgs, writeArgLoc_rsp] using ih (writeArgLoc s loc v)

theorem enterCallee_rsp_mod16 (retAddr : Nat) (s : MachineState)
    (halign : s.rsp % 16 = 0) (hge : 8 ≤ s.rsp) :
    (enterCallee retAddr s).rsp % 16 = 8 := by
  simp only [enterCallee]
  omega

/-- Writing to a distinct location `loc2 ≠ loc1` preserves `loc1`'s value. -/
theorem read_after_write_ne (s : MachineState) (loc1 loc2 : ArgLoc) (v : Nat)
    (hne : loc1 ≠ loc2) :
    match loc1 with
    | .inGpr r     => (writeArgLoc s loc2 v).gpr r = s.gpr r
    | .inXmm x     => (writeArgLoc s loc2 v).xmm x = s.xmm x
    | .onStack off => (writeArgLoc s loc2 v).mem (s.rsp + off) = s.mem (s.rsp + off) := by
  cases loc1 <;> cases loc2 <;> simp only [writeArgLoc]
  · have h : _ ≠ _ := fun heq => hne (congrArg ArgLoc.inGpr heq)
    exact updateFn_ne _ _ h
  · have h : _ ≠ _ := fun heq => hne (congrArg ArgLoc.inXmm heq)
    exact updateFn_ne _ _ h
  · exact updateFn_ne _ _ (fun heq => hne (congrArg ArgLoc.onStack (Nat.add_left_cancel heq)))

/-- Helper: reading `loc` from call-site state. -/
def readArgLocAtCall (s : MachineState) : ArgLoc → Nat
  | .inGpr r     => s.gpr r
  | .inXmm x     => s.xmm x
  | .onStack off => s.mem (s.rsp + off)

theorem readArgLocAtCall_writeArgLoc_eq (s : MachineState) (loc : ArgLoc) (v : Nat) :
    readArgLocAtCall (writeArgLoc s loc v) loc = v := by
  cases loc <;> simp [readArgLocAtCall, writeArgLoc]

theorem readArgLocAtCall_writeArgLoc_ne (s : MachineState) (loc1 loc2 : ArgLoc) (v : Nat)
    (hne : loc1 ≠ loc2) :
    readArgLocAtCall (writeArgLoc s loc2 v) loc1 = readArgLocAtCall s loc1 := by
  have h := read_after_write_ne s loc1 loc2 v hne
  cases loc1 with
  | inGpr r => simpa [readArgLocAtCall] using h
  | inXmm x => simpa [readArgLocAtCall] using h
  | onStack off => simpa [readArgLocAtCall, writeArgLoc_rsp] using h

theorem readArgLocAtCall_marshalArgs_not_mem (s : MachineState) (loc : ArgLoc)
    (pairs : List (ArgLoc × Nat)) (hnot : loc ∉ pairs.map Prod.fst) :
    readArgLocAtCall (marshalArgs s pairs) loc = readArgLocAtCall s loc := by
  induction pairs generalizing s with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨loc2, v2⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      rw [marshalArgs, ih (writeArgLoc s loc2 v2) hnot.2]
      exact readArgLocAtCall_writeArgLoc_ne s loc loc2 v2 hnot.1

theorem readArgLocAtEntry_enterCallee (retAddr : Nat) (s : MachineState)
    (hge : 8 ≤ s.rsp) (loc : ArgLoc) :
    readArgLocAtEntry (enterCallee retAddr s) loc = readArgLocAtCall s loc := by
  cases loc with
  | inGpr r => rfl
  | inXmm x => rfl
  | onStack off =>
      simp only [readArgLocAtEntry, readArgLocAtCall, enterCallee]
      have haddr : s.rsp - 8 + 8 + off = s.rsp + off := by omega
      have hne : s.rsp - 8 + 8 + off ≠ s.rsp - 8 := by omega
      rw [updateFn_ne _ _ hne, haddr]

/-- **Argument Marshalling Roundtrip Theorem:**
    For any signature `args` and value list `vals` of equal length, marshalling
    `List.zip (assignArgs args) vals` into machine state and executing `enterCallee`
    (which pushes the 8-byte return address) allows the callee to recover the exact
    list `vals` via `unmarshalArgsAtEntry`. -/
theorem unmarshalArgs_marshalArgs_exact (s : MachineState) (retAddr : Nat)
    (hge : 8 ≤ s.rsp) (locs : List ArgLoc) (vals : List Nat)
    (hnodup : locs.Nodup) (hlen : locs.length = vals.length) :
    unmarshalArgsAtEntry (enterCallee retAddr (marshalArgs s (locs.zip vals))) locs = vals := by
  have hmap :
      unmarshalArgsAtEntry (enterCallee retAddr (marshalArgs s (locs.zip vals))) locs =
      locs.map (readArgLocAtCall (marshalArgs s (locs.zip vals))) := by
    unfold unmarshalArgsAtEntry
    apply List.map_congr_left
    intro loc _
    apply readArgLocAtEntry_enterCallee
    rw [marshalArgs_rsp]
    exact hge
  rw [hmap]
  clear hmap hge retAddr
  induction locs generalizing s vals with
  | nil =>
      cases vals with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons loc rest ih =>
      cases vals with
      | nil => simp at hlen
      | cons v vrest =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.nodup_cons] at hnodup
          simp only [List.zip_cons_cons, marshalArgs, List.map_cons]
          congr 1
          · have hnot : loc ∉ (rest.zip vrest).map Prod.fst := by
              intro hmem
              have hsub : ∀ p ∈ rest.zip vrest, p.1 ∈ rest := fun p hp => (List.of_mem_zip hp).1
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
              exact hnodup.1 (hsub p hp)
            rw [readArgLocAtCall_marshalArgs_not_mem _ _ _ hnot]
            exact readArgLocAtCall_writeArgLoc_eq s loc v
          · exact ih (writeArgLoc s loc v) vrest hnodup.2 hlen

theorem sysv_arg_passing_roundtrip (s : MachineState) (retAddr : Nat)
    (hge : 8 ≤ s.rsp) (args : List ArgClass) (vals : List Nat)
    (hlen : args.length = vals.length) :
    unmarshalArgsAtEntry (enterCallee retAddr (marshalArgs s ((assignArgs args).zip vals)))
      (assignArgs args) = vals :=
  unmarshalArgs_marshalArgs_exact s retAddr hge (assignArgs args) vals
    (assignArgs_nodup args) (by rw [assignArgs_length, hlen])

/-! ============================================================================
    Part 5: Frame Layout, 16-Byte Stack Alignment & Red-Zone Prologue/Epilogue
    ============================================================================ -/

/-- Round `n` up to the next multiple of 16. -/
def roundUp16 (n : Nat) : Nat :=
  if n % 16 = 0 then n else n + (16 - n % 16)

theorem roundUp16_mod16 (n : Nat) : roundUp16 n % 16 = 0 := by
  unfold roundUp16
  split <;> omega

theorem roundUp16_ge (n : Nat) : n ≤ roundUp16 n := by
  unfold roundUp16
  split <;> omega

/-- Frame layout specification for a System V AMD64 function. -/
structure FrameSpec where
  savedGprs  : List Gpr
  localBytes : Nat
  isLeaf     : Bool
  useRedZone : Bool
  deriving DecidableEq, Repr

/-- Whether the function qualifies for the SysV 128-byte leaf red-zone fast path:
    leaf function, red-zone enabled, no callee-saved pushes, and `localBytes ≤ 128`. -/
def FrameSpec.redZoneFastPath (f : FrameSpec) : Bool :=
  f.isLeaf && f.useRedZone && f.savedGprs.isEmpty && (f.localBytes ≤ redZoneBytes)

/-- Alignment padding (0 or 8 bytes) needed so that after `push`ing `savedGprs`
    from `RSP_entry % 16 = 8`, `RSP` is 16-byte aligned (`RSP % 16 = 0`). -/
def FrameSpec.alignPad (f : FrameSpec) : Nat :=
  if f.savedGprs.length % 2 = 0 then 8 else 0

/-- Bytes subtracted from `RSP` by `sub rsp, subBytes` in the prologue. -/
def FrameSpec.subBytes (f : FrameSpec) : Nat :=
  if f.redZoneFastPath then 0 else roundUp16 f.localBytes + f.alignPad

/-- Total frame decrement in bytes (pushes + `subBytes`). -/
def FrameSpec.totalFrameBytes (f : FrameSpec) : Nat :=
  8 * f.savedGprs.length + f.subBytes

/-- Emit `push` sequence for callee-saved GPRs. -/
def emitPushGprs : List Gpr → List Instr
  | [] => []
  | r :: rest => .push r :: emitPushGprs rest

/-- Emit `pop` sequence in reverse order to restore callee-saved GPRs. -/
def emitPopGprs (rs : List Gpr) : List Instr :=
  rs.reverse.map Instr.pop

/-- Emit System V AMD64 function prologue. -/
def emitPrologue (f : FrameSpec) : List Instr :=
  emitPushGprs f.savedGprs ++ (if f.subBytes = 0 then [] else [.subRsp f.subBytes])

/-- Emit System V AMD64 function epilogue. -/
def emitEpilogue (f : FrameSpec) : List Instr :=
  (if f.subBytes = 0 then [] else [.addRsp f.subBytes]) ++ emitPopGprs f.savedGprs

/-- Wrap a function body in its System V AMD64 prologue and epilogue. -/
def compileFunction (f : FrameSpec) (body : List Instr) : List Instr :=
  emitPrologue f ++ body ++ emitEpilogue f

/-- Validity of a `FrameSpec`: `savedGprs` is duplicate-free and contains only
    System V AMD64 callee-saved GPRs. -/
def FrameSpec.Valid (f : FrameSpec) : Prop :=
  f.savedGprs.Nodup ∧ ∀ r ∈ f.savedGprs, isCalleeSavedGpr r = true

/-- Well-formedness of a compiled function body relative to its `FrameSpec`:
    - Never mutates `rsp` directly
    - Only writes GPRs that are caller-saved or saved in `f.savedGprs` (and never `rsp`)
    - Frame stores stay within `[0, f.localBytes)` (strictly below saved GPR slots)
    - Red-zone stores are only allowed on `f.redZoneFastPath = true` with valid
      8-byte aligned offsets in `[8, 128]`
    - `call` instructions are only allowed when `f.isLeaf = false` (which implies
      `f.redZoneFastPath = false`, guaranteeing 16-byte `RSP` alignment). -/
def InstrWellFormed (f : FrameSpec) : Instr → Prop
  | .push _ => False
  | .pop _ => False
  | .subRsp _ => False
  | .addRsp _ => False
  | .movGpr dst _ => dst ≠ .rsp ∧ (isCalleeSavedGpr dst = false ∨ dst ∈ f.savedGprs)
  | .movXmm _ _ => True
  | .storeFrame off _ => f.redZoneFastPath = false ∧ off < f.localBytes
  | .storeRedZone negOff _ =>
      f.redZoneFastPath = true ∧ 8 ≤ negOff ∧ negOff ≤ redZoneBytes ∧ negOff % 8 = 0
  | .call _ => f.isLeaf = false

def BodyWellFormed (f : FrameSpec) (body : List Instr) : Prop :=
  ∀ i ∈ body, InstrWellFormed f i

/-! ============================================================================
    Part 6: Push/Pop Frame Lemmas & 16-Byte Stack Alignment Proof
    ============================================================================ -/

theorem emitPushGprs_rsp (s : MachineState) (rs : List Gpr)
    (hge : 8 * rs.length ≤ s.rsp) :
    (execProg s (emitPushGprs rs)).rsp = s.rsp - 8 * rs.length := by
  induction rs generalizing s with
  | nil => simp [emitPushGprs, execProg]
  | cons r rest ih =>
      simp only [emitPushGprs, execProg, execInstr, List.length_cons] at hge ⊢
      rw [ih _ (by dsimp only; omega)]
      dsimp only
      omega

theorem emitPushGprs_gpr (s : MachineState) (rs : List Gpr) (r : Gpr) :
    (execProg s (emitPushGprs rs)).gpr r = s.gpr r := by
  induction rs generalizing s with
  | nil => rfl
  | cons r0 rest ih =>
      simp only [emitPushGprs, execProg, execInstr]
      exact ih _

theorem emitPushGprs_mem_above (s : MachineState) (rs : List Gpr) (addr : Nat)
    (hge : 8 * rs.length ≤ s.rsp) (habove : s.rsp ≤ addr) :
    (execProg s (emitPushGprs rs)).mem addr = s.mem addr := by
  induction rs generalizing s with
  | nil => rfl
  | cons r0 rest ih =>
      simp only [emitPushGprs, execProg, execInstr, List.length_cons] at hge ⊢
      rw [ih _ (by dsimp only; omega) (by dsimp only; omega)]
      exact updateFn_ne _ _ (by omega)

theorem emitPushGprs_safe (s : MachineState) (rs : List Gpr)
    (hge : 8 * rs.length ≤ s.rsp) :
    safeExecProg s (emitPushGprs rs) = some (execProg s (emitPushGprs rs)) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r0 rest ih =>
      simp only [emitPushGprs, safeExecProg, safeExecInstr, execProg, List.length_cons] at hge ⊢
      have h8 : 8 ≤ s.rsp := by omega
      simp only [h8, ↓reduceIte]
      exact ih (execInstr s (.push r0)) (by simp [execInstr]; omega)

/-- Every pushed register `r` is stored at `s.rsp - 8 * (idx + 1)` and preserved
    by all subsequent pushes in `emitPushGprs`. -/
theorem emitPushGprs_stores_slot (s : MachineState) (rs : List Gpr)
    (hge : 8 * rs.length ≤ s.rsp) (i : Nat) (hi : i < rs.length) :
    (execProg s (emitPushGprs rs)).mem (s.rsp - 8 * (i + 1)) = s.gpr (rs[i]) := by
  induction rs generalizing s i with
  | nil => cases hi
  | cons r0 rest ih =>
      simp only [emitPushGprs, execProg, execInstr, List.length_cons] at hge hi ⊢
      cases i with
      | zero =>
          simp only [Nat.zero_add, Nat.mul_one, List.getElem_cons_zero]
          rw [emitPushGprs_mem_above _ rest (s.rsp - 8) (by dsimp only; omega) (by dsimp only; omega)]
          simp [updateFn]
      | succ j =>
          simp only [List.getElem_cons_succ]
          have haddr : s.rsp - 8 * (j + 1 + 1) = (s.rsp - 8) - 8 * (j + 1) := by omega
          rw [haddr]
          exact ih _ (by dsimp only; omega) j (by omega)

/-- **16-Byte Stack Alignment Theorem (Prologue):**
    Starting from SysV function entry (`s0.rsp % 16 = 8`), if `f.redZoneFastPath = false`,
    executing `emitPrologue f` produces a 16-byte aligned stack pointer (`rsp % 16 = 0`). -/
theorem prologue_rsp_eq (s0 : MachineState) (f : FrameSpec)
    (hge : f.totalFrameBytes ≤ s0.rsp) :
    (execProg s0 (emitPrologue f)).rsp = s0.rsp - f.totalFrameBytes := by
  unfold FrameSpec.totalFrameBytes at hge ⊢
  unfold emitPrologue
  rw [execProg_append]
  have hpush : (execProg s0 (emitPushGprs f.savedGprs)).rsp = s0.rsp - 8 * f.savedGprs.length :=
    emitPushGprs_rsp s0 f.savedGprs (by omega)
  split
  · rename_i hzero
    simp only [execProg, hpush, hzero, Nat.add_zero]
  · simp only [execProg, execInstr, hpush]
    omega

theorem prologue_aligns_rsp_16 (s0 : MachineState) (f : FrameSpec)
    (hentry : s0.rsp % 16 = 8)
    (hge : f.totalFrameBytes ≤ s0.rsp)
    (hstd : f.redZoneFastPath = false) :
    (execProg s0 (emitPrologue f)).rsp % 16 = 0 := by
  rw [prologue_rsp_eq s0 f hge]
  unfold FrameSpec.totalFrameBytes FrameSpec.subBytes FrameSpec.alignPad
  simp only [hstd, Bool.false_eq_true, ↓reduceIte]
  have hru : roundUp16 f.localBytes % 16 = 0 := roundUp16_mod16 f.localBytes
  unfold FrameSpec.totalFrameBytes FrameSpec.subBytes FrameSpec.alignPad at hge
  simp only [hstd, Bool.false_eq_true, ↓reduceIte] at hge
  by_cases hpar : f.savedGprs.length % 2 = 0 <;>
    simp only [hpar, ↓reduceIte] at hge ⊢ <;> omega

theorem prologue_safe (s0 : MachineState) (f : FrameSpec)
    (hge : f.totalFrameBytes ≤ s0.rsp) :
    safeExecProg s0 (emitPrologue f) = some (execProg s0 (emitPrologue f)) := by
  unfold FrameSpec.totalFrameBytes at hge
  unfold emitPrologue
  rw [execProg_append]
  have h1 := emitPushGprs_safe s0 f.savedGprs (by omega)
  rw [safeExecProg_append _ _ _ _ h1]
  have hrsp := emitPushGprs_rsp s0 f.savedGprs (by omega)
  split
  · rfl
  · simp only [safeExecProg, safeExecInstr, execProg]
    have hsub : f.subBytes ≤ (execProg s0 (emitPushGprs f.savedGprs)).rsp := by omega
    simp only [hsub, ↓reduceIte]

theorem prologue_gpr (s0 : MachineState) (f : FrameSpec) (r : Gpr) :
    (execProg s0 (emitPrologue f)).gpr r = s0.gpr r := by
  unfold emitPrologue
  rw [execProg_append]
  split
  · exact emitPushGprs_gpr s0 f.savedGprs r
  · simp only [execProg, execInstr]
    exact emitPushGprs_gpr s0 f.savedGprs r

theorem prologue_mem_eq_pushes (s0 : MachineState) (f : FrameSpec) (addr : Nat) :
    (execProg s0 (emitPrologue f)).mem addr = (execProg s0 (emitPushGprs f.savedGprs)).mem addr := by
  unfold emitPrologue
  rw [execProg_append]
  split
  · rfl
  · simp [execProg, execInstr]

/-! ============================================================================
    Part 7: Body Execution Preservation & Epilogue Restoration
    ============================================================================ -/

theorem body_instr_preserves (f : FrameSpec) (i : Instr) (hwf : InstrWellFormed f i)
    (s : MachineState) (halign : f.redZoneFastPath = false → s.rsp % 16 = 0)
    (hheadroom : redZoneBytes ≤ s.rsp) :
    safeExecInstr s i = some (execInstr s i) ∧
    (execInstr s i).rsp = s.rsp ∧
    (∀ r, isCalleeSavedGpr r = true → r ∉ f.savedGprs → (execInstr s i).gpr r = s.gpr r) ∧
    (∀ addr, s.rsp + f.subBytes ≤ addr → (execInstr s i).mem addr = s.mem addr) := by
  cases i with
  | push _ => cases hwf
  | pop _ => cases hwf
  | subRsp _ => cases hwf
  | addRsp _ => cases hwf
  | movGpr dst val =>
      rcases hwf with ⟨_, hcs⟩
      refine ⟨rfl, rfl, ?_, fun _ _ => rfl⟩
      intro r hrcs hnot
      simp only [execInstr]
      have hne : r ≠ dst := by
        intro heq; subst heq
        cases hcs with
        | inl hfalse => rw [hrcs] at hfalse; cases hfalse
        | inr hmem => exact hnot hmem
      exact updateFn_ne _ _ hne
  | movXmm dst val =>
      exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | storeFrame off val =>
      rcases hwf with ⟨hstd, hoff⟩
      refine ⟨rfl, rfl, fun _ _ _ => rfl, ?_⟩
      intro addr haddr
      simp only [execInstr]
      have hsubge : f.localBytes ≤ f.subBytes := by
        unfold FrameSpec.subBytes
        simp only [hstd, Bool.false_eq_true, ↓reduceIte]
        have := roundUp16_ge f.localBytes
        omega
      exact updateFn_ne _ _ (by omega)
  | storeRedZone negOff val =>
      rcases hwf with ⟨hrz, h8, h128, hmod⟩
      have hle : negOff ≤ s.rsp := by omega
      refine ⟨?_, rfl, fun _ _ _ => rfl, ?_⟩
      · simp only [safeExecInstr, h8, h128, hmod, hle, and_self, ↓reduceIte]
      · intro addr haddr
        simp only [execInstr]
        exact updateFn_ne _ _ (by omega)
  | call ce =>
      dsimp only [InstrWellFormed] at hwf
      have hstd : f.redZoneFastPath = false := by
        unfold FrameSpec.redZoneFastPath
        simp [hwf]
      have hal : s.rsp % 16 = 0 := halign hstd
      refine ⟨?_, rfl, ?_, ?_⟩
      · simp only [safeExecInstr, hal, hheadroom, and_self, ↓reduceIte]
      · intro r hrcs _
        simp [execInstr, applySysVCall, hrcs]
      · intro addr haddr
        simp only [execInstr, applySysVCall]
        have hnotlt : ¬ (addr < s.rsp) := by omega
        simp [hnotlt]

theorem body_preserves (f : FrameSpec) (body : List Instr) (hwf : BodyWellFormed f body)
    (s : MachineState) (halign : f.redZoneFastPath = false → s.rsp % 16 = 0)
    (hheadroom : redZoneBytes ≤ s.rsp) :
    safeExecProg s body = some (execProg s body) ∧
    (execProg s body).rsp = s.rsp ∧
    (∀ r, isCalleeSavedGpr r = true → r ∉ f.savedGprs → (execProg s body).gpr r = s.gpr r) ∧
    (∀ addr, s.rsp + f.subBytes ≤ addr → (execProg s body).mem addr = s.mem addr) := by
  induction body generalizing s with
  | nil =>
      exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons i rest ih =>
      have hi : InstrWellFormed f i := hwf i (List.mem_cons_self ..)
      have hrest : BodyWellFormed f rest := fun j hj => hwf j (List.mem_cons_of_mem _ hj)
      have ⟨hsafe1, hrsp1, hgpr1, hmem1⟩ := body_instr_preserves f i hi s halign hheadroom
      have halign' : f.redZoneFastPath = false → (execInstr s i).rsp % 16 = 0 := by
        rw [hrsp1]; exact halign
      have hheadroom' : redZoneBytes ≤ (execInstr s i).rsp := by
        rw [hrsp1]; exact hheadroom
      have ⟨hsafe2, hrsp2, hgpr2, hmem2⟩ := ih hrest (execInstr s i) halign' hheadroom'
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [safeExecProg, hsafe1, execProg]
        exact hsafe2
      · simp only [execProg, hrsp2, hrsp1]
      · intro r hrcs hnot
        simp only [execProg]
        rw [hgpr2 r hrcs hnot, hgpr1 r hrcs hnot]
      · intro addr haddr
        simp only [execProg]
        rw [hmem2 addr (by rw [hrsp1]; exact haddr), hmem1 addr haddr]

/-- Popping a reversed list of registers restores `rsp`, preserves memory, and
    restores each pushed register from its saved stack slot. -/
theorem emitPopGprs_safe (s : MachineState) (rs : List Gpr) :
    safeExecProg s (emitPopGprs rs) = some (execProg s (emitPopGprs rs)) := by
  unfold emitPopGprs
  generalize rs.reverse = xs
  induction xs generalizing s with
  | nil => rfl
  | cons r rest ih =>
      simp only [List.map_cons, safeExecProg, safeExecInstr, execProg]
      exact ih (execInstr s (.pop r))

theorem emitPopGprs_rsp (s : MachineState) (rs : List Gpr) :
    (execProg s (emitPopGprs rs)).rsp = s.rsp + 8 * rs.length := by
  unfold emitPopGprs
  have hlen : rs.reverse.length = rs.length := List.length_reverse
  rw [← hlen]
  generalize rs.reverse = xs
  induction xs generalizing s with
  | nil => simp [execProg]
  | cons r rest ih =>
      simp only [List.map_cons, execProg, execInstr, List.length_cons]
      rw [ih _]
      dsimp only
      omega

theorem emitPopGprs_mem (s : MachineState) (rs : List Gpr) (addr : Nat) :
    (execProg s (emitPopGprs rs)).mem addr = s.mem addr := by
  unfold emitPopGprs
  generalize rs.reverse = xs
  induction xs generalizing s with
  | nil => rfl
  | cons r rest ih =>
      simp only [List.map_cons, execProg, execInstr]
      exact ih _

theorem emitPopGprs_gpr_not_mem (s : MachineState) (rs : List Gpr) (r : Gpr)
    (hnot : r ∉ rs) :
    (execProg s (emitPopGprs rs)).gpr r = s.gpr r := by
  unfold emitPopGprs
  have hnot' : r ∉ rs.reverse := by
    intro h; exact hnot (List.mem_reverse.mp h)
  generalize rs.reverse = xs at hnot'
  induction xs generalizing s with
  | nil => rfl
  | cons r0 rest ih =>
      simp only [List.mem_cons, not_or] at hnot'
      simp only [List.map_cons, execProg, execInstr]
      rw [ih _ hnot'.2]
      exact updateFn_ne _ _ hnot'.1

/-- Popping `rs.reverse` restores each `r ∈ rs` from its saved stack slot when `rs.Nodup`. -/
theorem pop_list_restores (s : MachineState) (xs : List Gpr) (hnodup : xs.Nodup)
    (i : Nat) (hi : i < xs.length) :
    (execProg s (xs.map Instr.pop)).gpr (xs[i]) = s.mem (s.rsp + 8 * i) := by
  induction xs generalizing s i with
  | nil => cases hi
  | cons r0 rest ih =>
      rw [List.nodup_cons] at hnodup
      simp only [List.map_cons, execProg, execInstr]
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
          have hnot_rev : r0 ∉ rest.reverse := by
            intro h; exact hnodup.1 (List.mem_reverse.mp h)
          have hpop : rest.map Instr.pop = emitPopGprs rest.reverse := by
            simp [emitPopGprs]
          rw [hpop, emitPopGprs_gpr_not_mem _ _ _ hnot_rev]
          simp [updateFn]
      | succ j =>
          simp only [List.getElem_cons_succ, List.length_cons] at hi ⊢
          have hj : j < rest.length := by omega
          rw [ih _ hnodup.2 j hj]
          have haddr : s.rsp + 8 + 8 * j = s.rsp + 8 * (j + 1) := by omega
          rw [haddr]

private theorem nodup_reverse_aux {α : Type} (xs : List α) (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at h
      rw [List.reverse_cons, List.nodup_append]
      refine ⟨ih h.2, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro heq
      subst heq
      exact h.1 (List.mem_reverse.mp hx)

theorem emitPopGprs_restores_saved (s : MachineState) (rs : List Gpr)
    (hnodup : rs.Nodup) (i : Nat) (hi : i < rs.length) :
    (execProg s (emitPopGprs rs)).gpr (rs[i]) =
      s.mem (s.rsp + 8 * (rs.length - 1 - i)) := by
  unfold emitPopGprs
  have hnodup' : rs.reverse.Nodup := nodup_reverse_aux rs hnodup
  have hj : rs.length - 1 - i < rs.reverse.length := by
    rw [List.length_reverse]; omega
  have hget : rs.reverse[rs.length - 1 - i] = rs[i] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  rw [← hget]
  exact pop_list_restores s rs.reverse hnodup' (rs.length - 1 - i) hj

/-! ============================================================================
    Part 8: Full Compiled Function Soundness & Master Theorem
    ============================================================================ -/

/-- **Full Compiled Function Soundness Theorem (16-Byte Alignment, Callee-Saved
    Preservation, Caller Stack Preservation & 128-Byte Red Zone Safety):**
    For any valid `FrameSpec` and `BodyWellFormed` body, starting from SysV entry
    (`s0.rsp % 16 = 8`, stack headroom `f.totalFrameBytes + redZoneBytes ≤ s0.rsp`):
    1. `safeExecProg` succeeds with zero alignment or red-zone traps;
    2. `RSP` is restored identically to `s0.rsp`;
    3. All 6 System V callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) are preserved;
    4. All caller stack memory at `addr ≥ s0.rsp` is preserved. -/
theorem compiled_function_sound (f : FrameSpec) (body : List Instr) (s0 : MachineState)
    (hf : f.Valid)
    (hbody : BodyWellFormed f body)
    (hentry : s0.rsp % 16 = 8)
    (hheadroom : f.totalFrameBytes + redZoneBytes ≤ s0.rsp) :
    let prog := compileFunction f body
    let sFinal := execProg s0 prog
    safeExecProg s0 prog = some sFinal ∧
    sFinal.rsp = s0.rsp ∧
    (∀ r, isCalleeSavedGpr r = true → sFinal.gpr r = s0.gpr r) ∧
    (∀ addr, s0.rsp ≤ addr → sFinal.mem addr = s0.mem addr) := by
  intro prog sFinal
  have hgeFrame : f.totalFrameBytes ≤ s0.rsp := by omega
  have hgePushes : 8 * f.savedGprs.length ≤ s0.rsp := by
    unfold FrameSpec.totalFrameBytes at hgeFrame; omega
  -- Step 1: Prologue
  let s1 := execProg s0 (emitPrologue f)
  have hs1_safe : safeExecProg s0 (emitPrologue f) = some s1 :=
    prologue_safe s0 f hgeFrame
  have hs1_rsp : s1.rsp = s0.rsp - f.totalFrameBytes :=
    prologue_rsp_eq s0 f hgeFrame
  have hs1_align : f.redZoneFastPath = false → s1.rsp % 16 = 0 :=
    fun hstd => prologue_aligns_rsp_16 s0 f hentry hgeFrame hstd
  have hs1_headroom : redZoneBytes ≤ s1.rsp := by omega
  -- Step 2: Body
  let s2 := execProg s1 body
  have ⟨hs2_safe, hs2_rsp, hs2_gpr, hs2_mem⟩ :=
    body_preserves f body hbody s1 hs1_align hs1_headroom
  -- Step 3: Epilogue
  let s3 := execProg s2 (if f.subBytes = 0 then [] else [.addRsp f.subBytes])
  have hs3_safe : safeExecProg s2 (if f.subBytes = 0 then [] else [.addRsp f.subBytes]) = some s3 := by
    dsimp only [s3]
    split <;> rfl
  have hs3_rsp : s3.rsp = s0.rsp - 8 * f.savedGprs.length := by
    dsimp only [s3]
    unfold FrameSpec.totalFrameBytes at hs1_rsp hgeFrame
    split
    · rename_i hzero
      simp only [execProg]
      change (execProg s1 body).rsp = s0.rsp - 8 * f.savedGprs.length
      rw [hs2_rsp, hs1_rsp, hzero, Nat.add_zero]
    · simp only [execProg, execInstr]
      change (execProg s1 body).rsp + f.subBytes = s0.rsp - 8 * f.savedGprs.length
      rw [hs2_rsp, hs1_rsp]
      omega
  have hs3_mem : ∀ addr, s3.mem addr = s2.mem addr := by
    intro addr
    dsimp only [s3]
    split <;> rfl
  have hs3_gpr : ∀ r, s3.gpr r = s2.gpr r := by
    intro r
    dsimp only [s3]
    split <;> rfl
  have hsFinal_eq : sFinal = execProg s3 (emitPopGprs f.savedGprs) := by
    dsimp only [sFinal, prog, compileFunction, emitEpilogue, s3, s2, s1]
    rw [execProg_append, execProg_append, execProg_append]
  -- Combine all 4 conclusions
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) safeExecProg succeeds
    dsimp only [prog, compileFunction, emitEpilogue]
    rw [List.append_assoc]
    rw [safeExecProg_append _ _ _ _ hs1_safe]
    rw [safeExecProg_append _ _ _ _ hs2_safe]
    rw [safeExecProg_append _ _ _ _ hs3_safe]
    rw [emitPopGprs_safe, ← hsFinal_eq]
  · -- (2) RSP restored
    rw [hsFinal_eq, emitPopGprs_rsp, hs3_rsp]
    omega
  · -- (3) Callee-saved GPRs restored
    intro r hrcs
    rw [hsFinal_eq]
    by_cases hmem : r ∈ f.savedGprs
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [emitPopGprs_restores_saved s3 f.savedGprs hf.1 i hi]
      rw [hs3_mem, hs3_rsp]
      have hslot_ge : s1.rsp + f.subBytes ≤ s0.rsp - 8 * f.savedGprs.length + 8 * (f.savedGprs.length - 1 - i) := by
        unfold FrameSpec.totalFrameBytes at hs1_rsp hgeFrame
        omega
      rw [hs2_mem _ hslot_ge]
      dsimp only [s1]
      rw [prologue_mem_eq_pushes]
      have haddr :
          s0.rsp - 8 * f.savedGprs.length + 8 * (f.savedGprs.length - 1 - i) =
          s0.rsp - 8 * (i + 1) := by omega
      rw [haddr]
      exact emitPushGprs_stores_slot s0 f.savedGprs hgePushes i hi
    · rw [emitPopGprs_gpr_not_mem s3 f.savedGprs r hmem, hs3_gpr]
      rw [hs2_gpr r hrcs hmem]
      exact prologue_gpr s0 f r
  · -- (4) Caller stack preserved
    intro addr haddr
    rw [hsFinal_eq, emitPopGprs_mem, hs3_mem]
    have hge_s1 : s1.rsp + f.subBytes ≤ addr := by
      unfold FrameSpec.totalFrameBytes at hs1_rsp hgeFrame
      omega
    rw [hs2_mem addr hge_s1]
    dsimp only [s1]
    rw [prologue_mem_eq_pushes]
    exact emitPushGprs_mem_above s0 f.savedGprs addr hgePushes haddr

/-- **Master System V AMD64 ABI Soundness Theorem:**
    Unifies all four pillars of the System V AMD64 ABI:
    1. **6-GPR / 8-XMM Argument Passing:** `assignArgs` is length-preserving,
       alias-free (`Nodup`), uses only `[rdi, rsi, rdx, rcx, r8, r9]` and
       `[xmm0..xmm7]` plus 8-byte-aligned stack slots, spills zero arguments when
       `#int ≤ 6 ∧ #sse ≤ 8`, and satisfies exact call-boundary roundtrip recovery.
    2. **16-Byte Stack Alignment:** Standard frames align `RSP % 16 = 0` after the
       prologue and execute without alignment traps at any `call` site.
    3. **Callee-Saved GPR & RSP Preservation:** `RSP`, all 6 callee-saved GPRs
       (`rbx, rbp, r12, r13, r14, r15`), and caller stack memory (`addr ≥ s0.rsp`)
       are preserved identically across `compileFunction`.
    4. **128-Byte Leaf Red Zone Soundness:** Leaf functions with `localBytes ≤ 128`
       and `savedGprs = []` execute safely with zero `sub rsp` overhead while
       preserving `RSP`, all callee-saved GPRs, and caller stack memory. -/
theorem sysv_abi_x64_master_soundness
    (args : List ArgClass) (vals : List Nat) (hlen : args.length = vals.length)
    (f : FrameSpec) (body : List Instr) (s0 : MachineState) (retAddr : Nat)
    (hf : f.Valid) (hbody : BodyWellFormed f body)
    (hentry : s0.rsp % 16 = 8)
    (hheadroom : f.totalFrameBytes + redZoneBytes ≤ s0.rsp) :
    -- Pillar 1: 6-GPR / 8-XMM argument passing & roundtrip fidelity
    (assignArgs args).Nodup ∧
    (∀ loc ∈ assignArgs args,
      match loc with
      | .inGpr r     => r ∈ intArgGprs ∧ isCalleeSavedGpr r = false ∧ r ≠ .rsp
      | .inXmm x     => x ∈ sseArgXmms
      | .onStack off => off % 8 = 0) ∧
    (countInt args ≤ 6 → countSse args ≤ 8 →
      ∀ loc ∈ assignArgs args, loc.isStack = false) ∧
    unmarshalArgsAtEntry (enterCallee retAddr (marshalArgs s0 ((assignArgs args).zip vals)))
      (assignArgs args) = vals ∧
    -- Pillar 2: 16-byte stack alignment for non-red-zone frames
    (f.redZoneFastPath = false → (execProg s0 (emitPrologue f)).rsp % 16 = 0) ∧
    -- Pillar 3 & 4: Trap-free execution, RSP/callee-saved/caller-stack preservation,
    -- and leaf 128-byte red-zone zero-overhead fast path
    (f.redZoneFastPath = true → f.subBytes = 0) ∧
    safeExecProg s0 (compileFunction f body) = some (execProg s0 (compileFunction f body)) ∧
    (execProg s0 (compileFunction f body)).rsp = s0.rsp ∧
    (∀ r, isCalleeSavedGpr r = true →
      (execProg s0 (compileFunction f body)).gpr r = s0.gpr r) ∧
    (∀ addr, s0.rsp ≤ addr →
      (execProg s0 (compileFunction f body)).mem addr = s0.mem addr) := by
  have hge8 : 8 ≤ s0.rsp := by
    unfold redZoneBytes at hheadroom; omega
  have hgeFrame : f.totalFrameBytes ≤ s0.rsp := by omega
  have ⟨hsafe, hrsp, hgpr, hmem⟩ :=
    compiled_function_sound f body s0 hf hbody hentry hheadroom
  refine ⟨assignArgs_nodup args,
          assignArgs_locations_valid args,
          fun hi hs => assignArgs_no_spill args hi hs,
          sysv_arg_passing_roundtrip s0 retAddr hge8 args vals hlen,
          fun hstd => prologue_aligns_rsp_16 s0 f hentry hgeFrame hstd,
          fun hrz => by simp [FrameSpec.subBytes, hrz],
          hsafe, hrsp, hgpr, hmem⟩

/-! ============================================================================
    Part 9: Concrete Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

private def zeroState (rsp0 : Nat) : MachineState :=
  { gpr := fun _ => 0, xmm := fun _ => 0, rsp := rsp0, mem := fun _ => 0 }

private def hostileCallee (clobberVal : Nat) : CalleeEffect :=
  { clobberGpr := fun _ => clobberVal
    clobberXmm := fun _ => clobberVal
    clobberBelowRsp := fun _ => clobberVal }

/-- **Negative Control 1 (Missing 8-Byte Alignment Pad Traps on `call`):**
    Pushing an even number of GPRs (`rbx, rbp`) from `RSP = 1016` (`1016 % 16 = 8`)
    followed by `sub rsp, 32` without the 8-byte alignment pad leaves `RSP = 968`
    (`968 % 16 = 8`), causing `safeExecProg` to trap (`none`) at the `call` site. -/
theorem neg_even_pushes_missing_pad_traps_on_call :
    let s0 := zeroState 1016
    let badProg : List Instr :=
      [.push .rbx, .push .rbp, .subRsp 32, .call (hostileCallee 7)]
    s0.rsp % 16 = 8 ∧ safeExecProg s0 badProg = none := by
  exact ⟨by decide, by simp [zeroState, safeExecProg, safeExecInstr, execInstr]⟩

/-- **Negative Control 2 (Non-Leaf Call Clobbers 128-Byte Red Zone):**
    Storing a live local (`42`) in the red zone at `RSP - 16` and then executing
    a `call` allows a compliant System V callee to overwrite `mem[RSP - 16]`
    (`42` → `999`), refuting red-zone usage across function calls. -/
theorem neg_nonleaf_call_clobbers_red_zone :
    let s0 := zeroState 1024
    let badProg : List Instr :=
      [.storeRedZone 16 42, .call (hostileCallee 999)]
    (execProg s0 badProg).mem 1008 = 999 ∧ (execProg s0 badProg).mem 1008 ≠ 42 := by
  simp [zeroState, hostileCallee, execProg, execInstr, applySysVCall, updateFn]

/-- **Negative Control 3 (Out-of-Bounds Red Zone Access Beyond 128 Bytes Traps):**
    Accessing `RSP - 136` exceeds the 128-byte System V red zone boundary and
    traps (`none`) under `safeExecProg`. -/
theorem neg_redzone_beyond_128_traps :
    let s0 := zeroState 1016
    safeExecProg s0 [.storeRedZone 136 55] = none := by
  simp [zeroState, safeExecProg, safeExecInstr, redZoneBytes]

/-- **Negative Control 4 (Unsaved Callee-Saved GPR Clobber Violates SysV ABI):**
    Mutating `r12` without including `r12` in `savedGprs` fails to restore `r12`
    at function exit (`gpr .r12 = 77 ≠ 0 = s0.gpr .r12`). -/
theorem neg_unsaved_callee_saved_gpr_clobbered :
    let f : FrameSpec :=
      { savedGprs := [.rbx], localBytes := 0, isLeaf := true, useRedZone := false }
    let s0 := zeroState 1016
    let badBody : List Instr := [.movGpr .r12 77]
    (execProg s0 (compileFunction f badBody)).gpr .r12 = 77 ∧
    (execProg s0 (compileFunction f badBody)).gpr .r12 ≠ s0.gpr .r12 := by
  simp [compileFunction, emitPrologue, emitEpilogue, emitPushGprs, emitPopGprs,
        FrameSpec.subBytes, FrameSpec.redZoneFastPath, FrameSpec.alignPad, roundUp16,
        zeroState, execProg, execInstr, updateFn]

/-- **Negative Control 5 (7th Integer Arg & 9th SSE Arg Spill to Stack):**
    The 6-GPR and 8-XMM register limits are tight: a 7th INTEGER argument spills
    to `onStack 0`, and a 9th SSE argument spills to `onStack 0`. -/
theorem neg_arg_register_overflow_spills_to_stack :
    assignArgs (List.replicate 7 .integer) =
      [.inGpr .rdi, .inGpr .rsi, .inGpr .rdx, .inGpr .rcx, .inGpr .r8, .inGpr .r9, .onStack 0] ∧
    assignArgs (List.replicate 9 .sse) =
      [.inXmm .xmm0, .inXmm .xmm1, .inXmm .xmm2, .inXmm .xmm3,
       .inXmm .xmm4, .inXmm .xmm5, .inXmm .xmm6, .inXmm .xmm7, .onStack 0] := by
  decide

/-! ============================================================================
    Part 10: Zero-Trust Axiom Audit
    ============================================================================ -/

#print axioms sysv_abi_x64_master_soundness

end ZedVerify.SysVAbiX64RedZoneStackAlignSound
