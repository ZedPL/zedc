/-
  Zero-Trust Lean 4 Proofs: Self- and Mutual-Tail-Call Stack-Frame Reuse Soundness (`tailcall_opt`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/TailcallFrameReuseSound.lean

  Formal zero-trust machine-checked proofs establishing end-to-end soundness of self- and
  mutual-tail-call stack-frame reuse (`zed/backend/x64_full/tailcall_opt.zed`,
  `zed/backend/x64_full/lower.zed`, `zed/backend/x64_full/x64_fast_lower.zed`)
  plus fail-closed negative-control counterexample theorems:

    Part 1 — SysV AMD64 Register Partition & Perceus RC Heap Accounting
      - Positive:
          * `sysv_arg_disjoint_callee_saved`
          * `scratch_disjoint_callee_saved_and_args`
          * `rcDec_comm`
          * `rcDropList_append`
          * `rcDropList_preserves_other`
          * `rcDropList_exact_rc`
          * `rcDec_liveCount_eq_when_shared`
          * `rcDec_liveCount_dec_when_unique`
          * `rcDec_totalRc_dec`
          * `rcDropList_totalRc_exact`
          * `pre_jump_rc_drop_commutes_with_trace`
          * `pre_jump_rc_drop_preserves_trace_safety`
          * `pre_jump_rc_drop_preserves_liveCount_and_totalRc`

    Part 2 — SysV AMD64 Stack Frame, RSP 16-Byte Alignment, & Callee-Saved Preservation
      - Positive:
          * `prologue_establishes_call_align16`
          * `epilogue_restores_entry_align16`
          * `prologue_epilogue_restores_all_callee_saved`
          * `prologue_epilogue_restores_rsp`
          * `marshal_args_preserves_callee_saved_and_rsp`
          * `epilogue_preserves_sysv_args_and_r11`
          * `mutual_tailcall_entry_aligned_and_restored`
          * `self_tailcall_preserves_call_align_and_saved_slots`

    Part 3 — Multi-Function Operational Semantics, Exact Termination Equivalence, & O(1) Stack
      - Positive:
          * `evalTco_bisim_evalStd` (step-indexed equivalence for ALL fuels, self & mutual TCO)
          * `tco_preserves_exact_liveCount`
          * `tco_preserves_callee_saved_and_rsp_align16`
          * `tco_preserves_termination_iff`
          * `tco_preserves_nontermination_iff`
          * `tco_stack_depth_constant_bound`

    Part 4 — `tailcall_opt.zed` Eligibility Gate & `@cryptosafe` Fail-Closed Guarantee
      - Positive:
          * `eligible_site_implies_abi_and_rc_preconditions`
          * `cryptosafe_site_never_eligible`

    Part 5 — Fail-Closed Negative-Control Counterexample Theorems
      - Negative Controls:
          * `neg_skipped_rc_drop_leaks_live_object`
          * `neg_premature_release_of_live_arg_causes_uaf`
          * `neg_unaligned_frame_violates_call_align16`
          * `neg_mutual_tailcall_without_epilogue_corrupts_callee_saved`
          * `neg_mutual_tailcall_without_epilogue_misaligns_rsp`
          * `neg_gt6_gpr_args_breaks_register_only_reuse`
          * `neg_cryptosafe_tailcall_rejected`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/TailcallFrameReuseSound.lean
-/

namespace ZedVerify.TailcallFrameReuseSound

/-! ============================================================================
    Part 1: SysV AMD64 Register Partition & Perceus RC Heap Accounting
    ============================================================================ -/

/-- The 16 architectural x86-64 64-bit general-purpose registers (`0..=15`),
    matching `REG` in `zed/backend/x64_full/inst.zed`. -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- SysV AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`). -/
def Reg.isSysVCalleeSaved : Reg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Allocatable callee-saved GPRs (`rbx, r12..r15`), excluding frame pointer `rbp`. -/
def Reg.isGprCalleeSaved : Reg → Bool
  | .rbx | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- SysV AMD64 integer argument GPRs (`rdi, rsi, rdx, rcx, r8, r9`). -/
def Reg.isSysVArg : Reg → Bool
  | .rdi | .rsi | .rdx | .rcx | .r8 | .r9 => true
  | _ => false

/-- Reserved scratch GPRs (`r10, r11`), including indirect tail-call target register `r11`. -/
def Reg.isScratch : Reg → Bool
  | .r10 | .r11 => true
  | _ => false

/-- Canonical SysV AMD64 GPR argument register list (max 6 GPR args). -/
def sysVArgRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Every SysV AMD64 argument register is disjoint from callee-saved GPRs and `rsp`/`rbp`. -/
theorem sysv_arg_disjoint_callee_saved (r : Reg) (h : r.isSysVArg = true) :
    r.isSysVCalleeSaved = false ∧ r ≠ .rsp ∧ r ≠ .rbp := by
  cases r <;> simp_all [Reg.isSysVArg, Reg.isSysVCalleeSaved]

/-- Reserved scratch registers (`r10, r11`) are disjoint from callee-saved GPRs,
    SysV argument registers, and `rsp`. -/
theorem scratch_disjoint_callee_saved_and_args (r : Reg) (h : r.isScratch = true) :
    r.isSysVCalleeSaved = false ∧ r.isSysVArg = false ∧ r ≠ .rsp := by
  cases r <;> simp_all [Reg.isScratch, Reg.isSysVCalleeSaved, Reg.isSysVArg]

/-- Object identifier in the Perceus reference-counted heap. -/
abbrev ObjId := Nat

/-- Perceus reference-counted heap mapping each `ObjId` to its reference count.
    `h o = 0` denotes a freed/dead slot; `h o > 0` denotes a live heap object. -/
abbrev RcHeap := ObjId → Nat

/-- Increment the reference count of object `o`. -/
def rcInc (h : RcHeap) (o : ObjId) : RcHeap :=
  fun x => if x = o then h x + 1 else h x

/-- Decrement the reference count of object `o` (saturating at 0; frees when `h o = 1`). -/
def rcDec (h : RcHeap) (o : ObjId) : RcHeap :=
  fun x => if x = o then h x - 1 else h x

/-- Release a list of caller-owned dead RC locals in sequence. -/
def rcDropList (h : RcHeap) (dead : List ObjId) : RcHeap :=
  dead.foldl rcDec h

/-- Exact count of live heap objects (`rc > 0`) in the universe `[0, bound)`. -/
def liveCount (h : RcHeap) (bound : Nat) : Nat :=
  (List.range bound).countP (fun id => decide (h id > 0))

/-- Exact total reference count across all objects in `[0, bound)`. -/
def totalRc (h : RcHeap) (bound : Nat) : Nat :=
  ((List.range bound).map h).sum

/-- Releasing two RC handles commutes regardless of drop order. -/
theorem rcDec_comm (h : RcHeap) (a b : ObjId) :
    rcDec (rcDec h a) b = rcDec (rcDec h b) a := by
  funext x
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    simp [rcDec, hxa, hxb] <;> split <;> rfl

/-- Releasing a concatenated list of dead locals equals releasing the prefix then the suffix. -/
theorem rcDropList_append (h : RcHeap) (xs ys : List ObjId) :
    rcDropList h (xs ++ ys) = rcDropList (rcDropList h xs) ys := by
  simp [rcDropList, List.foldl_append]

/-- Helper: exact per-object refcount after `rcDropList`. -/
theorem rcDropList_exact_rc (h : RcHeap) (dead : List ObjId) (o : ObjId) :
    rcDropList h dead o = h o - dead.count o := by
  induction dead generalizing h with
  | nil =>
    simp [rcDropList]
  | cons d ds ih =>
    simp only [rcDropList, List.foldl_cons] at *
    rw [ih (rcDec h d)]
    by_cases hdo : o = d
    · subst hdo
      simp only [rcDec, ↓reduceIte, List.count_cons_self]
      omega
    · have hne : (d == o) = false := by
        cases hcmp : (d == o)
        · rfl
        · exact absurd (eq_of_beq hcmp).symm hdo
      simp [rcDec, hdo, List.count_cons, hne]

/-- Releasing `dead` does not modify the reference count of any object outside `dead`. -/
theorem rcDropList_preserves_other (h : RcHeap) (dead : List ObjId) (o : ObjId)
    (hnot : o ∉ dead) :
    rcDropList h dead o = h o := by
  rw [rcDropList_exact_rc]
  have hzero : dead.count o = 0 := List.count_eq_zero.mpr hnot
  omega

/-- Helper: `countP` over a list agrees when predicates agree on all elements. -/
private theorem countP_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons]
    rw [h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Helper: splitting `countP` at a unique element `o` of a duplicate-free list. -/
private theorem countP_point_update {α : Type} [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (o : α) (hmem : o ∈ l)
    (p q : α → Bool) (hother : ∀ x ∈ l, x ≠ o → p x = q x)
    (hp : p o = true) (hq : q o = false) :
    l.countP q + 1 = l.countP p := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    have hnd := List.nodup_cons.mp hnodup
    simp only [List.countP_cons]
    by_cases hoa : a = o
    · subst hoa
      have hagree : tl.countP q = tl.countP p := by
        apply countP_congr_mem
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        exact (hother x (List.mem_cons_of_mem a hx) hne).symm
      rw [hp, hq, hagree]
      simp
    · have hmem_tl : o ∈ tl := by
        cases hmem with
        | head => exact absurd rfl hoa
        | tail _ hm => exact hm
      have hrec := ih hnd.2 hmem_tl
        (fun x hx hne => hother x (List.mem_cons_of_mem a hx) hne)
      have ha_eq : p a = q a := hother a (List.mem_cons_self ..) hoa
      rw [ha_eq]
      cases q a <;> simp <;> omega

/-- Decrementing a shared object (`h o ≥ 2`) preserves the exact live-object count. -/
theorem rcDec_liveCount_eq_when_shared (h : RcHeap) (bound : Nat) (o : ObjId)
    (hshared : h o ≥ 2) :
    liveCount (rcDec h o) bound = liveCount h bound := by
  unfold liveCount
  apply countP_congr_mem
  intro x _
  by_cases hxo : x = o
  · subst hxo
    have h1 : rcDec h x x > 0 := by simp [rcDec]; omega
    have h2 : h x > 0 := by omega
    simp [h1, h2]
  · simp [rcDec, hxo]

/-- Decrementing a uniquely-owned object (`h o = 1`) within `[0, bound)` decreases
    the live-object count by exactly 1. -/
theorem rcDec_liveCount_dec_when_unique (h : RcHeap) (bound : Nat) (o : ObjId)
    (hlt : o < bound) (huniq : h o = 1) :
    liveCount (rcDec h o) bound + 1 = liveCount h bound := by
  unfold liveCount
  apply countP_point_update (List.range bound) List.nodup_range o (List.mem_range.mpr hlt)
  · intro x _ hne
    simp [rcDec, hne]
  · simp [huniq]
  · simp [rcDec, huniq]

/-- Helper: updating one element of a mapped sum over a duplicate-free list decreases the sum by 1. -/
private theorem sum_map_point_dec {α : Type} [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (o : α) (hmem : o ∈ l)
    (f g : α → Nat) (hother : ∀ x ∈ l, x ≠ o → g x = f x)
    (hdec : g o + 1 = f o) :
    (l.map g).sum + 1 = (l.map f).sum := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    have hnd := List.nodup_cons.mp hnodup
    simp only [List.map_cons, List.sum_cons]
    by_cases hoa : a = o
    · subst hoa
      have hmap : tl.map g = tl.map f := by
        apply List.map_congr_left
        intro x hx
        exact hother x (List.mem_cons_of_mem a hx) (fun heq => hnd.1 (heq ▸ hx))
      rw [hmap]
      omega
    · have hmem_tl : o ∈ tl := by
        cases hmem with
        | head => exact absurd rfl hoa
        | tail _ hm => exact hm
      have hrec := ih hnd.2 hmem_tl
        (fun x hx hne => hother x (List.mem_cons_of_mem a hx) hne)
      have ha_eq : g a = f a := hother a (List.mem_cons_self ..) hoa
      omega

/-- Decrementing any live object (`h o > 0`) in `[0, bound)` decreases `totalRc` by exactly 1. -/
theorem rcDec_totalRc_dec (h : RcHeap) (bound : Nat) (o : ObjId)
    (hlt : o < bound) (hlive : h o > 0) :
    totalRc (rcDec h o) bound + 1 = totalRc h bound := by
  unfold totalRc
  apply sum_map_point_dec (List.range bound) List.nodup_range o (List.mem_range.mpr hlt)
  · intro x _ hne
    simp [rcDec, hne]
  · simp only [rcDec, ↓reduceIte]
    omega

/-- Releasing a list of `dead` handles (all in `[0, bound)` and backed by sufficient refcounts)
    decreases `totalRc` by exactly `dead.length`. -/
theorem rcDropList_totalRc_exact (h : RcHeap) (bound : Nat) (dead : List ObjId)
    (hbound : ∀ o ∈ dead, o < bound)
    (hbacked : ∀ o, dead.count o ≤ h o) :
    totalRc (rcDropList h dead) bound + dead.length = totalRc h bound := by
  induction dead generalizing h with
  | nil =>
    simp [rcDropList]
  | cons d ds ih =>
    have hd_lt : d < bound := hbound d (List.mem_cons_self ..)
    have hd_pos : h d > 0 := by
      have hc := hbacked d
      simp only [List.count_cons_self] at hc
      omega
    have hstep : totalRc (rcDec h d) bound + 1 = totalRc h bound :=
      rcDec_totalRc_dec h bound d hd_lt hd_pos
    have hbacked' : ∀ o, ds.count o ≤ rcDec h d o := by
      intro o
      have hc := hbacked o
      by_cases hod : o = d
      · subst hod
        simp only [rcDec, ↓reduceIte]
        simp only [List.count_cons_self] at hc
        omega
      · have hne : (d == o) = false := by
          cases hcmp : (d == o)
          · rfl
          · exact absurd (eq_of_beq hcmp).symm hod
        simp only [rcDec, hod, ↓reduceIte]
        simp [List.count_cons, hne] at hc
        exact hc
    have hrec := ih (rcDec h d)
      (fun o ho => hbound o (List.mem_cons_of_mem d ho))
      hbacked'
    simp only [rcDropList, List.foldl_cons, List.length_cons] at *
    omega

/-- Elementary Perceus heap actions performed by a function body or callee:
    - `inc o`: duplicate an RC reference (`IR_RC_DUP_INLINE`)
    - `dec o`: drop an RC reference (`IR_RC_DROP_INLINE`)
    - `readLive o`: dereference a live heap object (requires `h o > 0`; fails on UAF) -/
inductive RcAction where
  | inc (o : ObjId)
  | dec (o : ObjId)
  | readLive (o : ObjId)
  deriving DecidableEq, Repr

/-- Target object identifier of an `RcAction`. -/
def RcAction.obj : RcAction → ObjId
  | .inc o => o
  | .dec o => o
  | .readLive o => o

/-- Execute one `RcAction` on a heap. -/
def execRcAction (h : RcHeap) : RcAction → RcHeap
  | .inc o => rcInc h o
  | .dec o => rcDec h o
  | .readLive _ => h

/-- Execute a trace of `RcAction`s on a heap. -/
def execRcTrace (h : RcHeap) (tr : List RcAction) : RcHeap :=
  tr.foldl execRcAction h

/-- Safety predicate for an `RcAction` trace: every `readLive o` and `dec o`
    operates on a currently live object (`h o > 0`, no use-after-free or double-free). -/
def RcTraceSafe : RcHeap → List RcAction → Prop
  | _, [] => True
  | h, a :: tl =>
      (match a with
       | .inc _ => True
       | .dec o => h o > 0
       | .readLive o => h o > 0) ∧
      RcTraceSafe (execRcAction h a) tl

/-- Side condition for releasing caller-owned `dead` locals BEFORE jumping to a callee:
    no object in `dead` is accessed by the callee trace `tr` (caller-owned dead handles
    are truly dead across the tail call). -/
def DeadDisjointFromTrace (dead : List ObjId) (tr : List RcAction) : Prop :=
  ∀ a ∈ tr, a.obj ∉ dead

/-- Helper: one `rcDec` commutes with one `execRcAction` on a distinct object. -/
private theorem execRcAction_rcDec_comm (h : RcHeap) (a : RcAction) (d : ObjId)
    (hne : a.obj ≠ d) :
    execRcAction (rcDec h d) a = rcDec (execRcAction h a) d := by
  cases a with
  | inc o =>
    funext x
    simp only [RcAction.obj] at hne
    by_cases hxo : x = o <;> by_cases hxd : x = d <;>
      simp_all [execRcAction, rcInc, rcDec]
  | dec o =>
    exact (rcDec_comm h o d).symm
  | readLive _ =>
    rfl

/-- Helper: `rcDropList` commutes with one `execRcAction` when `a.obj ∉ dead`. -/
private theorem execRcAction_rcDropList_comm (h : RcHeap) (a : RcAction) (dead : List ObjId)
    (hnot : a.obj ∉ dead) :
    execRcAction (rcDropList h dead) a = rcDropList (execRcAction h a) dead := by
  induction dead generalizing h with
  | nil => rfl
  | cons d ds ih =>
    have hne : a.obj ≠ d := fun heq => hnot (heq ▸ List.mem_cons_self ..)
    have hnot_ds : a.obj ∉ ds := fun hm => hnot (List.mem_cons_of_mem d hm)
    simp only [rcDropList, List.foldl_cons] at *
    rw [ih (rcDec h d) hnot_ds, execRcAction_rcDec_comm h a d hne]

/-- **Pre-Jump RC Release Commutation Theorem**:
    Releasing dead caller-owned RC locals `dead` BEFORE executing a callee trace `tr`
    produces the EXACT same final heap as executing `tr` first and releasing `dead` after. -/
theorem pre_jump_rc_drop_commutes_with_trace (h : RcHeap) (dead : List ObjId)
    (tr : List RcAction) (hdisj : DeadDisjointFromTrace dead tr) :
    execRcTrace (rcDropList h dead) tr = rcDropList (execRcTrace h tr) dead := by
  induction tr generalizing h with
  | nil => rfl
  | cons a tl ih =>
    have ha : a.obj ∉ dead := hdisj a (List.mem_cons_self ..)
    have htl : DeadDisjointFromTrace dead tl :=
      fun x hx => hdisj x (List.mem_cons_of_mem a hx)
    simp only [execRcTrace, List.foldl_cons] at *
    rw [execRcAction_rcDropList_comm h a dead ha]
    exact ih (execRcAction h a) htl

/-- **Pre-Jump RC Release Safety Preservation (No Use-After-Free)**:
    When `dead` is disjoint from `tr`, `tr` is safe on `rcDropList h dead`
    if and only if `tr` is safe on `h`. -/
theorem pre_jump_rc_drop_preserves_trace_safety (h : RcHeap) (dead : List ObjId)
    (tr : List RcAction) (hdisj : DeadDisjointFromTrace dead tr) :
    RcTraceSafe (rcDropList h dead) tr ↔ RcTraceSafe h tr := by
  induction tr generalizing h with
  | nil => simp [RcTraceSafe]
  | cons a tl ih =>
    have ha : a.obj ∉ dead := hdisj a (List.mem_cons_self ..)
    have htl : DeadDisjointFromTrace dead tl :=
      fun x hx => hdisj x (List.mem_cons_of_mem a hx)
    have hcomm := execRcAction_rcDropList_comm h a dead ha
    have hrec := ih (execRcAction h a) htl
    cases a with
    | inc o =>
      simp only [RcTraceSafe, hcomm]
      exact ⟨fun ⟨_, hr⟩ => ⟨trivial, hrec.mp hr⟩, fun ⟨_, hr⟩ => ⟨trivial, hrec.mpr hr⟩⟩
    | dec o =>
      simp only [RcAction.obj] at ha
      simp only [RcTraceSafe, hcomm, rcDropList_preserves_other h dead o ha]
      exact ⟨fun ⟨hl, hr⟩ => ⟨hl, hrec.mp hr⟩, fun ⟨hl, hr⟩ => ⟨hl, hrec.mpr hr⟩⟩
    | readLive o =>
      simp only [RcAction.obj] at ha
      simp only [RcTraceSafe, hcomm, rcDropList_preserves_other h dead o ha]
      exact ⟨fun ⟨hl, hr⟩ => ⟨hl, hrec.mp hr⟩, fun ⟨hl, hr⟩ => ⟨hl, hrec.mpr hr⟩⟩

/-- **Exact Live-Object Count & Total-RC Preservation**:
    Releasing dead caller-owned locals before jumping preserves both `liveCount`
    and `totalRc` identically to post-call release. -/
theorem pre_jump_rc_drop_preserves_liveCount_and_totalRc (h : RcHeap) (bound : Nat)
    (dead : List ObjId) (tr : List RcAction) (hdisj : DeadDisjointFromTrace dead tr) :
    liveCount (execRcTrace (rcDropList h dead) tr) bound =
      liveCount (rcDropList (execRcTrace h tr) dead) bound ∧
    totalRc (execRcTrace (rcDropList h dead) tr) bound =
      totalRc (rcDropList (execRcTrace h tr) dead) bound := by
  rw [pre_jump_rc_drop_commutes_with_trace h dead tr hdisj]
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 2: SysV AMD64 Stack Frame, RSP 16-Byte Alignment, & Callee-Saved Preservation
    ============================================================================ -/

/-- SysV AMD64 ABI alignment at function entry (right after `CALL` pushed 8-byte return address):
    `rsp ≡ 8 (mod 16)`. -/
def EntryAligned (rsp : Int) : Prop :=
  rsp % 16 = 8

/-- SysV AMD64 ABI alignment at a `CALL` site / active function body:
    `rsp ≡ 0 (mod 16)`. -/
def CallAligned (rsp : Int) : Prop :=
  rsp % 16 = 0

/-- Stack-frame descriptor for an x86-64 function in `zed/backend/x64_full`. -/
structure FrameLayout where
  savedRegs  : List Reg
  frameAlloc : Nat
  frameless  : Bool
  deriving Repr

/-- Well-formedness of a SysV AMD64 stack frame layout:
    - All pushed registers are distinct allocatable callee-saved GPRs (`rbx, r12..r15`).
    - If `frameless = true`: zero pushed regs and `frameAlloc = 0`.
    - If `frameless = false`: `8 (rbp) + 8 * savedRegs.length + frameAlloc ≡ 8 (mod 16)`
      so prologue transitions `EntryAligned rsp` → `CallAligned rsp'`. -/
def FrameLayout.WellFormed (fl : FrameLayout) : Prop :=
  fl.savedRegs.Nodup ∧
  (∀ r ∈ fl.savedRegs, r.isGprCalleeSaved = true) ∧
  (fl.frameless = true → fl.savedRegs = [] ∧ fl.frameAlloc = 0) ∧
  (fl.frameless = false → (8 + 8 * fl.savedRegs.length + fl.frameAlloc) % 16 = 8)

/-- Total byte decrement of `rsp` performed by the function prologue. -/
def FrameLayout.prologueBytes (fl : FrameLayout) : Int :=
  if fl.frameless then 0 else (8 + 8 * fl.savedRegs.length + fl.frameAlloc : Nat)

/-- Architectural x86-64 machine state for frame-reuse verification. -/
structure MachState where
  regs  : Reg → Int
  rsp   : Int
  stack : Int → Int
  heap  : RcHeap

/-- Update one register in a `MachState`. -/
def MachState.setReg (s : MachState) (r : Reg) (v : Int) : MachState :=
  { s with regs := fun x => if x = r then v else s.regs x }

/-- Push one 64-bit register `r` onto the stack (`sub rsp, 8; mov [rsp], r`). -/
def pushReg (s : MachState) (r : Reg) : MachState :=
  let rsp' := s.rsp - 8
  { s with
    rsp   := rsp'
    stack := fun addr => if addr = rsp' then s.regs r else s.stack addr }

/-- Pop one 64-bit register `r` from the stack (`mov r, [rsp]; add rsp, 8`). -/
def popReg (s : MachState) (r : Reg) : MachState :=
  let v := s.stack s.rsp
  { s with
    regs := fun x => if x = r then v else s.regs x
    rsp  := s.rsp + 8 }

/-- Push a list of registers in order (prologue save sequence). -/
def pushRegs (s : MachState) (rs : List Reg) : MachState :=
  rs.foldl pushReg s

/-- Pop a list of registers in order (epilogue restore sequence). -/
def popRegs (s : MachState) (rs : List Reg) : MachState :=
  rs.foldl popReg s

/-- Execute the function prologue for `fl`:
    if framed, push `rbp`, push `savedRegs`, then `sub rsp, frameAlloc`. -/
def execPrologue (fl : FrameLayout) (s : MachState) : MachState :=
  if fl.frameless then s
  else
    let s1 := pushReg s .rbp
    let s2 := pushRegs s1 fl.savedRegs
    { s2 with rsp := s2.rsp - (fl.frameAlloc : Int) }

/-- Execute the function epilogue for `fl`:
    if framed, `add rsp, frameAlloc`, pop `savedRegs.reverse`, then pop `rbp`. -/
def execEpilogue (fl : FrameLayout) (s : MachState) : MachState :=
  if fl.frameless then s
  else
    let s1 := { s with rsp := s.rsp + (fl.frameAlloc : Int) }
    let s2 := popRegs s1 fl.savedRegs.reverse
    popReg s2 .rbp

/-- Marshal up to 6 SysV AMD64 GPR arguments (`rdi, rsi, rdx, rcx, r8, r9`). -/
def marshalSysVArgs (s : MachState) (vals : List Int) : MachState :=
  (sysVArgRegs.zip vals).foldl (fun st (r, v) => st.setReg r v) s

/-- Helper: `pushRegs` decrements `rsp` by `8 * rs.length`. -/
theorem pushRegs_rsp (s : MachState) (rs : List Reg) :
    (pushRegs s rs).rsp = s.rsp - 8 * (rs.length : Int) := by
  induction rs generalizing s with
  | nil => simp [pushRegs]
  | cons r tl ih =>
    simp only [pushRegs, List.foldl_cons, List.length_cons] at *
    rw [ih (pushReg s r)]
    simp only [pushReg]
    omega

/-- Helper: `popRegs` increments `rsp` by `8 * rs.length`. -/
theorem popRegs_rsp (s : MachState) (rs : List Reg) :
    (popRegs s rs).rsp = s.rsp + 8 * (rs.length : Int) := by
  induction rs generalizing s with
  | nil => simp [popRegs]
  | cons r tl ih =>
    simp only [popRegs, List.foldl_cons, List.length_cons] at *
    rw [ih (popReg s r)]
    simp only [popReg]
    omega

/-- Helper: `pushRegs` does not modify any register value. -/
theorem pushRegs_regs (s : MachState) (rs : List Reg) (r : Reg) :
    (pushRegs s rs).regs r = s.regs r := by
  induction rs generalizing s with
  | nil => rfl
  | cons a tl ih =>
    simp only [pushRegs, List.foldl_cons] at *
    rw [ih (pushReg s a)]
    rfl

/-- Helper: `pushRegs` does not overwrite stack addresses at or above `s.rsp`. -/
theorem pushRegs_stack_above (s : MachState) (rs : List Reg) (addr : Int)
    (hge : addr ≥ s.rsp) :
    (pushRegs s rs).stack addr = s.stack addr := by
  induction rs generalizing s with
  | nil => rfl
  | cons a tl ih =>
    simp only [pushRegs, List.foldl_cons] at *
    have hge' : addr ≥ (pushReg s a).rsp := by simp [pushReg]; omega
    rw [ih (pushReg s a) hge']
    have hne : addr ≠ s.rsp - 8 := by omega
    simp [pushReg, hne]

/-- Helper: `popRegs` does not modify any register not in `rs`. -/
theorem popRegs_regs_other (s : MachState) (rs : List Reg) (r : Reg) (hnot : r ∉ rs) :
    (popRegs s rs).regs r = s.regs r := by
  induction rs generalizing s with
  | nil => rfl
  | cons a tl ih =>
    have hne : r ≠ a := fun heq => hnot (heq ▸ List.mem_cons_self ..)
    have hnot_tl : r ∉ tl := fun hm => hnot (List.mem_cons_of_mem a hm)
    simp only [popRegs, List.foldl_cons] at *
    rw [ih (popReg s a) hnot_tl]
    simp [popReg, hne]

/-- Helper: `popRegs` does not modify `stack` or `heap`. -/
theorem popRegs_preserves_stack_heap (s : MachState) (rs : List Reg) :
    (popRegs s rs).stack = s.stack ∧ (popRegs s rs).heap = s.heap := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a tl ih =>
    simp only [popRegs, List.foldl_cons] at *
    exact ih (popReg s a)

/-- Helper: `pushRegs` followed by `popRegs rs.reverse` restores `rsp` and every register
    in `rs` to its exact pre-push value, even when the body modifies arbitrary registers
    as long as the saved stack slice `[s.rsp - 8 * rs.length, s.rsp)` is preserved. -/
theorem pushRegs_then_popRegs_restores
    (s0 sBody : MachState) (rs : List Reg)
    (hnodup : rs.Nodup)
    (hrsp : sBody.rsp = (pushRegs s0 rs).rsp)
    (hslice : ∀ addr, (pushRegs s0 rs).rsp ≤ addr → addr < s0.rsp →
      sBody.stack addr = (pushRegs s0 rs).stack addr) :
    (popRegs sBody rs.reverse).rsp = s0.rsp ∧
    (∀ r ∈ rs, (popRegs sBody rs.reverse).regs r = s0.regs r) ∧
    (∀ r, r ∉ rs → (popRegs sBody rs.reverse).regs r = sBody.regs r) := by
  induction rs generalizing s0 sBody with
  | nil =>
    simp only [pushRegs, popRegs, List.reverse_nil, List.foldl_nil] at hrsp ⊢
    exact ⟨hrsp, (fun _ h => nomatch h), (fun _ _ => trivial)⟩
  | cons a tl ih =>
    have hnd := List.nodup_cons.mp hnodup
    have hpush_eq : pushRegs s0 (a :: tl) = pushRegs (pushReg s0 a) tl := rfl
    have hpop_eq : popRegs sBody (a :: tl).reverse = popReg (popRegs sBody tl.reverse) a := by
      simp [popRegs, List.reverse_cons, List.foldl_append]
    rw [hpush_eq] at hrsp hslice
    rw [hpop_eq]
    have hrec := ih (pushReg s0 a) sBody hnd.2 hrsp (by
      intro addr hlo hhi
      exact hslice addr hlo (by simp only [pushReg] at hhi; omega))
    rcases hrec with ⟨hrsp1, htl_rest, hother1⟩
    let s1 := popRegs sBody tl.reverse
    have hs1_rsp : s1.rsp = s0.rsp - 8 := by
      change (popRegs sBody tl.reverse).rsp = s0.rsp - 8
      rw [hrsp1]; rfl
    have hstack_eq : s1.stack (s0.rsp - 8) = s0.regs a := by
      change (popRegs sBody tl.reverse).stack (s0.rsp - 8) = s0.regs a
      rw [(popRegs_preserves_stack_heap sBody tl.reverse).1]
      have hlo : (pushRegs (pushReg s0 a) tl).rsp ≤ s0.rsp - 8 := by
        rw [pushRegs_rsp]; simp only [pushReg]; omega
      have hhi : s0.rsp - 8 < s0.rsp := by omega
      rw [hslice (s0.rsp - 8) hlo hhi]
      have habove := pushRegs_stack_above (pushReg s0 a) tl (s0.rsp - 8) (by simp [pushReg])
      rw [habove]
      simp [pushReg]
    refine ⟨?_, ?_, ?_⟩
    · change (popReg s1 a).rsp = s0.rsp
      simp only [popReg, hs1_rsp]; omega
    · intro r hr
      change (popReg s1 a).regs r = s0.regs r
      cases hr with
      | head =>
        simp only [popReg, ↓reduceIte, hs1_rsp, hstack_eq]
      | tail _ hrt =>
        have hne : r ≠ a := fun heq => hnd.1 (heq ▸ hrt)
        simp only [popReg, hne, ↓reduceIte]
        exact htl_rest r hrt
    · intro r hnot
      change (popReg s1 a).regs r = sBody.regs r
      have hne : r ≠ a := fun heq => hnot (heq ▸ List.mem_cons_self ..)
      have hnot_tl : r ∉ tl := fun hm => hnot (List.mem_cons_of_mem a hm)
      simp only [popReg, hne, ↓reduceIte]
      exact hother1 r hnot_tl

/-- **Prologue Alignment Theorem**:
    For any well-formed framed layout, `execPrologue` maps `EntryAligned rsp` (`rsp % 16 = 8`)
    to `CallAligned rsp'` (`rsp' % 16 = 0`). -/
theorem prologue_establishes_call_align16 (fl : FrameLayout) (s : MachState)
    (hwf : fl.WellFormed) (hframed : fl.frameless = false) (halign : EntryAligned s.rsp) :
    CallAligned (execPrologue fl s).rsp := by
  unfold CallAligned execPrologue
  rw [hframed]
  simp only [Bool.false_eq_true, ↓reduceIte, pushRegs_rsp, pushReg]
  have hmod := hwf.2.2.2 hframed
  unfold EntryAligned at halign
  omega

/-- **Epilogue Alignment Restoration Theorem**:
    For any well-formed framed layout, `execEpilogue` maps `CallAligned rsp` (`rsp % 16 = 0`)
    back to `EntryAligned rsp'` (`rsp' % 16 = 8`). -/
theorem epilogue_restores_entry_align16 (fl : FrameLayout) (s : MachState)
    (hwf : fl.WellFormed) (hframed : fl.frameless = false) (halign : CallAligned s.rsp) :
    EntryAligned (execEpilogue fl s).rsp := by
  unfold EntryAligned execEpilogue
  rw [hframed]
  simp only [Bool.false_eq_true, ↓reduceIte, popReg, popRegs_rsp, List.length_reverse]
  have hmod := hwf.2.2.2 hframed
  unfold CallAligned at halign
  omega

/-- **Prologue/Epilogue RSP Restoration Theorem**:
    For any frame layout (framed or frameless), if a body preserves `rsp`,
    then `execEpilogue` restores `rsp` to its exact entry value `s0.rsp`. -/
theorem prologue_epilogue_restores_rsp (fl : FrameLayout) (s0 sBody : MachState)
    (hrsp : sBody.rsp = (execPrologue fl s0).rsp) :
    (execEpilogue fl sBody).rsp = s0.rsp := by
  unfold execPrologue execEpilogue at *
  cases hfl : fl.frameless
  · rw [hfl] at hrsp
    simp only [Bool.false_eq_true, ↓reduceIte, pushRegs_rsp, pushReg,
      popReg, popRegs_rsp, List.length_reverse] at hrsp ⊢
    omega
  · rw [hfl] at hrsp
    simp only [↓reduceIte] at hrsp ⊢
    exact hrsp

/-- **Prologue/Epilogue Callee-Saved Register Restoration Theorem**:
    If the function body preserves `rsp`, preserves the saved frame slice
    `[s0.rsp - 8 - 8 * fl.savedRegs.length, s0.rsp)`, and only modifies callee-saved
    registers that are in `fl.savedRegs` (plus `rbp` when framed), then `execEpilogue`
    restores EVERY SysV callee-saved register (`rbx, rbp, r12..r15`) to its exact entry value. -/
theorem prologue_epilogue_restores_all_callee_saved
    (fl : FrameLayout) (s0 sBody : MachState)
    (hwf : fl.WellFormed)
    (hrsp : sBody.rsp = (execPrologue fl s0).rsp)
    (hslice : fl.frameless = false →
      ∀ addr, s0.rsp - 8 - 8 * (fl.savedRegs.length : Int) ≤ addr → addr < s0.rsp →
        sBody.stack addr = (pushRegs (pushReg s0 .rbp) fl.savedRegs).stack addr)
    (hunsaved : ∀ r : Reg, r.isSysVCalleeSaved = true →
      (fl.frameless = true ∨ (r ≠ .rbp ∧ r ∉ fl.savedRegs)) →
      sBody.regs r = s0.regs r) :
    ∀ r : Reg, r.isSysVCalleeSaved = true →
      (execEpilogue fl sBody).regs r = s0.regs r := by
  intro r hcs
  cases hfl : fl.frameless
  · unfold execEpilogue execPrologue at *
    rw [hfl] at hrsp ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hrsp ⊢
    let s1 : MachState := { sBody with rsp := sBody.rsp + (fl.frameAlloc : Int) }
    have hs1_rsp : s1.rsp = (pushRegs (pushReg s0 .rbp) fl.savedRegs).rsp := by
      change sBody.rsp + (fl.frameAlloc : Int) = (pushRegs (pushReg s0 .rbp) fl.savedRegs).rsp
      omega
    have hrec := pushRegs_then_popRegs_restores (pushReg s0 .rbp) s1 fl.savedRegs
      hwf.1 hs1_rsp (by
        intro addr hlo hhi
        rw [pushRegs_rsp] at hlo
        simp only [pushReg] at hlo hhi
        exact hslice hfl addr (by omega) (by omega))
    rcases hrec with ⟨hrsp_pop, hsaved_rest, hother_rest⟩
    have hrbp_val : (popRegs s1 fl.savedRegs.reverse).stack (popRegs s1 fl.savedRegs.reverse).rsp =
        s0.regs .rbp := by
      rw [hrsp_pop, (popRegs_preserves_stack_heap s1 fl.savedRegs.reverse).1]
      have haddr_lo : s0.rsp - 8 - 8 * (fl.savedRegs.length : Int) ≤ s0.rsp - 8 := by omega
      have haddr_hi : s0.rsp - 8 < s0.rsp := by omega
      have hs1_st : s1.stack (s0.rsp - 8) = sBody.stack (s0.rsp - 8) := rfl
      simp only [pushReg] at hrsp_pop ⊢
      rw [hs1_st, hslice hfl (s0.rsp - 8) haddr_lo haddr_hi]
      have hab := pushRegs_stack_above (pushReg s0 .rbp) fl.savedRegs (s0.rsp - 8) (by simp [pushReg])
      rw [hab]
      simp [pushReg]
    change (popReg (popRegs s1 fl.savedRegs.reverse) .rbp).regs r = s0.regs r
    by_cases hrbp : r = .rbp
    · subst hrbp
      simp only [popReg, ↓reduceIte, hrbp_val]
    · simp only [popReg, hrbp, ↓reduceIte]
      by_cases hmem : r ∈ fl.savedRegs
      · rw [hsaved_rest r hmem]; rfl
      · rw [hother_rest r hmem]
        exact hunsaved r hcs (Or.inr ⟨hrbp, hmem⟩)
  · unfold execEpilogue
    rw [hfl]
    simp only [↓reduceIte]
    exact hunsaved r hcs (Or.inl hfl)

/-- Helper: folding `setReg` over pairs whose registers are in `sysVArgRegs`
    never modifies any non-arg register or `rsp`. -/
private theorem foldl_setReg_preserves (s : MachState) (ps : List (Reg × Int))
    (hargs : ∀ p ∈ ps, p.1.isSysVArg = true) :
    (ps.foldl (fun st (r, v) => st.setReg r v) s).rsp = s.rsp ∧
    (ps.foldl (fun st (r, v) => st.setReg r v) s).stack = s.stack ∧
    (ps.foldl (fun st (r, v) => st.setReg r v) s).heap = s.heap ∧
    (∀ r : Reg, r.isSysVArg = false →
      (ps.foldl (fun st (r, v) => st.setReg r v) s).regs r = s.regs r) := by
  induction ps generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons p tl ih =>
    have hp : p.1.isSysVArg = true := hargs p (List.mem_cons_self ..)
    have htl : ∀ q ∈ tl, q.1.isSysVArg = true := fun q hq => hargs q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons]
    rcases ih (s.setReg p.1 p.2) htl with ⟨hr, hs, hh, hreg⟩
    refine ⟨hr, hs, hh, ?_⟩
    intro r hnot
    rw [hreg r hnot]
    have hne : r ≠ p.1 := fun heq => by rw [heq, hp] at hnot; cases hnot
    simp [MachState.setReg, hne]

/-- **Argument Marshaling Preservation Theorem**:
    Marshaling SysV AMD64 GPR arguments (`≤ 6` regs) preserves `rsp`, `stack`, `heap`,
    and every SysV callee-saved register (`rbx, rbp, r12..r15`). -/
theorem marshal_args_preserves_callee_saved_and_rsp (s : MachState) (vals : List Int) :
    (marshalSysVArgs s vals).rsp = s.rsp ∧
    (marshalSysVArgs s vals).stack = s.stack ∧
    (marshalSysVArgs s vals).heap = s.heap ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → (marshalSysVArgs s vals).regs r = s.regs r) := by
  have hmem : ∀ p ∈ sysVArgRegs.zip vals, p.1.isSysVArg = true := by
    intro p hp
    have h1 : p.1 ∈ sysVArgRegs := (List.of_mem_zip hp).1
    simp only [sysVArgRegs, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h | h | h | h <;> rw [h] <;> rfl
  rcases foldl_setReg_preserves s (sysVArgRegs.zip vals) hmem with ⟨hr, hs, hh, hreg⟩
  refine ⟨hr, hs, hh, ?_⟩
  intro r hcs
  have hnotarg : r.isSysVArg = false := by
    cases r <;> simp_all [Reg.isSysVCalleeSaved, Reg.isSysVArg]
  exact hreg r hnotarg

/-- **Epilogue Preserves Outgoing SysV Arguments and Indirect Target `r11`**:
    For any well-formed frame layout, `execEpilogue` does not clobber any SysV argument
    register (`rdi, rsi, rdx, rcx, r8, r9`) or indirect tail-call target register `r11`. -/
theorem epilogue_preserves_sysv_args_and_r11 (fl : FrameLayout) (s : MachState)
    (hwf : fl.WellFormed) :
    (∀ r : Reg, r.isSysVArg = true → (execEpilogue fl s).regs r = s.regs r) ∧
    (execEpilogue fl s).regs .r11 = s.regs .r11 := by
  cases hfl : fl.frameless
  · unfold execEpilogue
    rw [hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro r harg
      have hne_rbp : r ≠ .rbp := (sysv_arg_disjoint_callee_saved r harg).2.2
      have hnot_saved : r ∉ fl.savedRegs.reverse := by
        intro hm
        have hm' : r ∈ fl.savedRegs := List.mem_reverse.mp hm
        have hgcs := hwf.2.1 r hm'
        cases r <;> simp_all [Reg.isSysVArg, Reg.isGprCalleeSaved]
      simp only [popReg, hne_rbp, ↓reduceIte]
      exact popRegs_regs_other _ fl.savedRegs.reverse r hnot_saved
    · have hnot_saved : Reg.r11 ∉ fl.savedRegs.reverse := by
        intro hm
        have hgcs := hwf.2.1 .r11 (List.mem_reverse.mp hm)
        simp [Reg.isGprCalleeSaved] at hgcs
      simp only [popReg, reduceCtorEq, ↓reduceIte]
      exact popRegs_regs_other _ fl.savedRegs.reverse .r11 hnot_saved
  · unfold execEpilogue
    rw [hfl]
    simp

/-- **Mutual / Sibling Tail-Call Frame-Reuse Transition Theorem**:
    Executing:
      1. pre-jump dead RC local release (`rcDropList`),
      2. SysV register argument marshaling (`marshalSysVArgs`),
      3. caller epilogue teardown (`execEpilogue`),
    before `JMP callee` establishes:
      - `EntryAligned s_jmp.rsp` (`s_jmp.rsp % 16 = 8`, zero stack growth: `s_jmp.rsp = s0.rsp`)
      - Original return address slot `[s0.rsp]` preserved
      - All SysV callee-saved registers (`rbx, rbp, r12..r15`) restored to `s0` entry values
      - All marshaled outgoing SysV argument registers intact for `callee`. -/
theorem mutual_tailcall_entry_aligned_and_restored
    (fl : FrameLayout) (s0 sBody : MachState) (dead : List ObjId) (args : List Int)
    (hwf : fl.WellFormed)
    (halign0 : EntryAligned s0.rsp)
    (hrsp : sBody.rsp = (execPrologue fl s0).rsp)
    (hret : sBody.stack s0.rsp = s0.stack s0.rsp)
    (hslice : fl.frameless = false →
      ∀ addr, s0.rsp - 8 - 8 * (fl.savedRegs.length : Int) ≤ addr → addr < s0.rsp →
        sBody.stack addr = (pushRegs (pushReg s0 .rbp) fl.savedRegs).stack addr)
    (hunsaved : ∀ r : Reg, r.isSysVCalleeSaved = true →
      (fl.frameless = true ∨ (r ≠ .rbp ∧ r ∉ fl.savedRegs)) →
      sBody.regs r = s0.regs r) :
    let sDrop := { sBody with heap := rcDropList sBody.heap dead }
    let sArgs := marshalSysVArgs sDrop args
    let sJmp  := execEpilogue fl sArgs
    sJmp.rsp = s0.rsp ∧
    EntryAligned sJmp.rsp ∧
    sJmp.stack s0.rsp = s0.stack s0.rsp ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → sJmp.regs r = s0.regs r) ∧
    (∀ r : Reg, r.isSysVArg = true → sJmp.regs r = sArgs.regs r) ∧
    sJmp.heap = rcDropList sBody.heap dead := by
  intro sDrop sArgs sJmp
  have hma := marshal_args_preserves_callee_saved_and_rsp sDrop args
  have hsArgs_rsp : sArgs.rsp = (execPrologue fl s0).rsp := by
    rw [hma.1]; exact hrsp
  have hsJmp_rsp : sJmp.rsp = s0.rsp :=
    prologue_epilogue_restores_rsp fl s0 sArgs hsArgs_rsp
  have hsJmp_stack_heap : sJmp.stack = sArgs.stack ∧ sJmp.heap = sArgs.heap := by
    unfold sJmp execEpilogue
    cases hfl : fl.frameless
    · simp only [Bool.false_eq_true, ↓reduceIte, popReg]
      exact popRegs_preserves_stack_heap _ fl.savedRegs.reverse
    · simp
  refine ⟨hsJmp_rsp, hsJmp_rsp ▸ halign0, ?_, ?_, ?_, ?_⟩
  · rw [hsJmp_stack_heap.1, hma.2.1]; exact hret
  · apply prologue_epilogue_restores_all_callee_saved fl s0 sArgs hwf hsArgs_rsp
    · intro hfl addr hlo hhi
      rw [hma.2.1]
      exact hslice hfl addr hlo hhi
    · intro r hcs hcond
      rw [hma.2.2.2 r hcs]
      exact hunsaved r hcs hcond
  · exact (epilogue_preserves_sysv_args_and_r11 fl sArgs hwf).1
  · rw [hsJmp_stack_heap.2, hma.2.2.1]

/-- **Self-Tail-Call Frame-Reuse Theorem (Prologue/Epilogue Bypass)**:
    When a framed function tail-calls ITSELF by releasing dead RC locals, updating
    argument registers, and jumping directly to the post-prologue body entry:
      - `rsp` is completely unchanged (`CallAligned` preserved, zero stack growth)
      - The saved callee-saved stack slice `[s0.rsp - 8 - 8 * savedRegs.length, s0.rsp)` is untouched
      - Heap equals `rcDropList sBody.heap dead`. -/
theorem self_tailcall_preserves_call_align_and_saved_slots
    (fl : FrameLayout) (s0 sBody : MachState) (dead : List ObjId) (args : List Int)
    (hwf : fl.WellFormed)
    (hframed : fl.frameless = false)
    (halign0 : EntryAligned s0.rsp)
    (hrsp : sBody.rsp = (execPrologue fl s0).rsp)
    (hslice : ∀ addr, s0.rsp - 8 - 8 * (fl.savedRegs.length : Int) ≤ addr → addr < s0.rsp →
      sBody.stack addr = (pushRegs (pushReg s0 .rbp) fl.savedRegs).stack addr) :
    let sDrop := { sBody with heap := rcDropList sBody.heap dead }
    let sLoop := marshalSysVArgs sDrop args
    sLoop.rsp = (execPrologue fl s0).rsp ∧
    CallAligned sLoop.rsp ∧
    (∀ addr, s0.rsp - 8 - 8 * (fl.savedRegs.length : Int) ≤ addr → addr < s0.rsp →
      sLoop.stack addr = (pushRegs (pushReg s0 .rbp) fl.savedRegs).stack addr) ∧
    sLoop.heap = rcDropList sBody.heap dead := by
  intro sDrop sLoop
  have hma := marshal_args_preserves_callee_saved_and_rsp sDrop args
  have hcall := prologue_establishes_call_align16 fl s0 hwf hframed halign0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hma.1]; exact hrsp
  · rw [hma.1, hrsp]; exact hcall
  · intro addr hlo hhi
    rw [hma.2.1]
    exact hslice addr hlo hhi
  · rw [hma.2.2.1]

/-! ============================================================================
    Part 3: Multi-Function Operational Semantics, Termination Equivalence, & O(1) Stack
    ============================================================================ -/

/-- Function identifier in a multi-function program (supports both self and mutual tail calls). -/
abbrev FnId := Nat

/-- Deterministic body step of a function given its incoming argument list:
    - `ret val tr dead`: executes heap trace `tr`, releases `dead` caller-owned RC locals,
      and returns scalar `val`.
    - `tailCall callee nextArgs tr dead`: executes heap trace `tr`, then tail-calls `callee`
      (self if `callee = curFn`, mutual if `callee ≠ curFn`) with `nextArgs`, with caller-owned
      dead RC locals `dead` to be released. -/
inductive FnStep where
  | ret (val : Int) (tr : List RcAction) (dead : List ObjId)
  | tailCall (callee : FnId) (nextArgs : List Int) (tr : List RcAction) (dead : List ObjId)
  deriving Repr

/-- A multi-function program with per-function stack-frame layouts and deterministic step semantics. -/
structure Program where
  layout : FnId → FrameLayout
  step   : FnId → List Int → FnStep

/-- Outcome of fuel-indexed evaluation:
    - `halted val heap regs rsp maxStack`: terminated cleanly with return value, final heap,
      final registers, final `rsp`, and peak stack bytes used.
    - `diverged`: did not terminate within `fuel` steps (step-indexed non-termination).
    - `fault`: dynamic ABI or RC-safety violation (e.g., use-after-free). -/
inductive EvalOutcome where
  | halted (val : Int) (heap : RcHeap) (regs : Reg → Int) (rsp : Int) (maxStack : Nat)
  | diverged
  | fault

/-- Total stack bytes allocated by a frame layout (including 8-byte return address for `CALL`). -/
def frameStackBytes (fl : FrameLayout) : Nat :=
  if fl.frameless then 8 else 16 + 8 * fl.savedRegs.length + fl.frameAlloc

/-- Well-formedness of a program's tail-call side conditions:
    1. Every function has a well-formed SysV AMD64 frame layout.
    2. Every tail-call passes `≤ 6` GPR arguments (register-only SysV ABI). -/
def Program.WellFormed (prog : Program) : Prop :=
  (∀ f, (prog.layout f).WellFormed) ∧
  (∀ f args callee nextArgs tr dead,
    prog.step f args = .tailCall callee nextArgs tr dead →
    nextArgs.length ≤ 6)

/-- Inductive predicate stating that along a `fuel`-step execution from `(fn, args)`,
    every tail-call's `dead` locals are disjoint from all subsequent callee heap accesses. -/
def ChainDeadDisjoint (prog : Program) : Nat → FnId → List Int → List ObjId → Prop
  | 0, _, _, _ => True
  | fuel + 1, fn, args, pendingDead =>
      match prog.step fn args with
      | .ret _ tr _ =>
          DeadDisjointFromTrace pendingDead tr
      | .tailCall callee nextArgs tr dead =>
          DeadDisjointFromTrace pendingDead tr ∧
          ChainDeadDisjoint prog fuel callee nextArgs (pendingDead ++ dead)

/-- Reference non-TCO operational semantics (`evalStd`):
    On a tail call, the caller pushes a new stack frame (`CALL`), runs the callee
    to completion, and releases its own `dead` RC locals ONLY AFTER the callee returns,
    then runs its own epilogue to restore callee-saved registers and `rsp`. -/
def evalStd (prog : Program) : Nat → FnId → List Int → MachState → EvalOutcome
  | 0, _, _, _ => .diverged
  | fuel + 1, fn, args, s0 =>
      let fl := prog.layout fn
      let sPro := execPrologue fl s0
      let myBytes := frameStackBytes fl
      match prog.step fn args with
      | .ret val tr dead =>
          let h1 := execRcTrace sPro.heap tr
          let h2 := rcDropList h1 dead
          let sBody := { sPro with heap := h2 }
          let sEpi := execEpilogue fl sBody
          .halted val sEpi.heap sEpi.regs sEpi.rsp myBytes
      | .tailCall callee nextArgs tr dead =>
          let h1 := execRcTrace sPro.heap tr
          let sBody := { sPro with heap := h1 }
          let sCall := marshalSysVArgs sBody nextArgs
          let sCalleeEntry : MachState :=
            { sCall with rsp := sCall.rsp - 8 }
          match evalStd prog fuel callee nextArgs sCalleeEntry with
          | EvalOutcome.diverged => EvalOutcome.diverged
          | EvalOutcome.fault => EvalOutcome.fault
          | EvalOutcome.halted val hRet regsRet _ calleeMax =>
              let hPost := rcDropList hRet dead
              let sAfterRet : MachState :=
                { sBody with regs := regsRet, heap := hPost }
              let sEpi := execEpilogue fl sAfterRet
              .halted val sEpi.heap sEpi.regs sEpi.rsp (myBytes + calleeMax)

/-- Optimized `tailcall_opt` frame-reuse operational semantics (`evalTcoBody`):
    Reuses the caller's stack frame for BOTH self-tail-calls (bypassing prologue/epilogue)
    and mutual tail-calls (tearing down caller frame and jumping directly to callee entry),
    always releasing caller-owned `dead` RC locals BEFORE jumping. -/
def evalTcoBody (prog : Program) : Nat → FnId → List Int → MachState → Nat → EvalOutcome
  | 0, _, _, _, _ => .diverged
  | fuel + 1, fn, args, sPro, peakStack =>
      let fl := prog.layout fn
      let peak' := max peakStack (frameStackBytes fl)
      match prog.step fn args with
      | .ret val tr dead =>
          let h1 := execRcTrace sPro.heap tr
          let h2 := rcDropList h1 dead
          let sBody := { sPro with heap := h2 }
          let sEpi := execEpilogue fl sBody
          .halted val sEpi.heap sEpi.regs sEpi.rsp peak'
      | .tailCall callee nextArgs tr dead =>
          let h1 := execRcTrace sPro.heap tr
          -- CRITICAL: release dead caller-owned RC locals BEFORE jumping!
          let hDrop := rcDropList h1 dead
          let sDrop := { sPro with heap := hDrop }
          let sArgs := marshalSysVArgs sDrop nextArgs
          if callee = fn then
            -- Self-tail-call: reuse current frame directly (bypass epilogue + prologue!)
            evalTcoBody prog fuel fn nextArgs sArgs peak'
          else
            -- Mutual/sibling tail-call: tear down caller frame, jump to callee entry, run callee prologue
            let sJmp := execEpilogue fl sArgs
            let sCalleePro := execPrologue (prog.layout callee) sJmp
            evalTcoBody prog fuel callee nextArgs sCalleePro peak'

/-- Top-level entry point for optimized `tailcall_opt` execution starting at function entry. -/
def evalTco (prog : Program) (fuel : Nat) (fn : FnId) (args : List Int) (s0 : MachState) :
    EvalOutcome :=
  let sPro := execPrologue (prog.layout fn) s0
  evalTcoBody prog fuel fn args sPro 0

/-- Helper: `pushRegs` preserves `heap`. -/
private theorem pushRegs_heap (s : MachState) (rs : List Reg) :
    (pushRegs s rs).heap = s.heap := by
  induction rs generalizing s with
  | nil => rfl
  | cons a tl ih =>
    simp only [pushRegs, List.foldl_cons] at *
    exact ih (pushReg s a)

/-- Helper: `execPrologue` preserves `heap`. -/
private theorem execPrologue_heap (fl : FrameLayout) (s : MachState) :
    (execPrologue fl s).heap = s.heap := by
  unfold execPrologue
  cases fl.frameless
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact pushRegs_heap (pushReg s .rbp) fl.savedRegs
  · simp only [↓reduceIte]

/-- Helper: `execEpilogue` preserves `heap`. -/
private theorem execEpilogue_heap (fl : FrameLayout) (s : MachState) :
    (execEpilogue fl s).heap = s.heap := by
  unfold execEpilogue
  cases fl.frameless
  · simp only [Bool.false_eq_true, ↓reduceIte, popReg]
    exact (popRegs_preserves_stack_heap _ fl.savedRegs.reverse).2
  · simp only [↓reduceIte]

/-- Helper: `execPrologue` preserves all registers. -/
private theorem execPrologue_regs (fl : FrameLayout) (s : MachState) (r : Reg) :
    (execPrologue fl s).regs r = s.regs r := by
  unfold execPrologue
  cases fl.frameless
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pushRegs_regs]
    rfl
  · simp only [↓reduceIte]

/-- Structural invariant connecting the active frame state `sPro` in `evalTcoBody`
    to the original caller-entry state `s0`. -/
private def TcoFrameInv (fl : FrameLayout) (s0 sPro : MachState) : Prop :=
  sPro.rsp = (execPrologue fl s0).rsp ∧
  (fl.frameless = false →
    ∀ addr, s0.rsp - 8 - 8 * (fl.savedRegs.length : Int) ≤ addr → addr < s0.rsp →
      sPro.stack addr = (pushRegs (pushReg s0 .rbp) fl.savedRegs).stack addr) ∧
  (∀ r : Reg, r.isSysVCalleeSaved = true → sPro.regs r = s0.regs r)

/-- Helper: `execPrologue fl s0` trivially satisfies `TcoFrameInv fl s0`. -/
private theorem execPrologue_satisfies_inv (fl : FrameLayout) (s0 : MachState) :
    TcoFrameInv fl s0 (execPrologue fl s0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hfl addr _ _
    unfold execPrologue
    rw [hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · intro r _
    exact execPrologue_regs fl s0 r

/-- Helper: `rcDropList` commutes between any two dead-local lists. -/
private theorem rcDropList_comm (h : RcHeap) (xs ys : List ObjId) :
    rcDropList (rcDropList h xs) ys = rcDropList (rcDropList h ys) xs := by
  funext o
  rw [rcDropList_exact_rc, rcDropList_exact_rc, rcDropList_exact_rc, rcDropList_exact_rc]
  omega

/-- **Core Bisimulation Lemma (Self- and Mutual-Tail-Call Frame Reuse)**:
    For ANY `fuel`, ANY function `fn`, ANY arguments `args`, and ANY pending dead-local list
    `pendingDead` already released in the TCO heap (`sPro.heap = rcDropList sStd.heap pendingDead`)
    and disjoint from the remaining execution chain:
    - `evalTcoBody` halts iff `evalStd` halts,
    - on halting, both produce the EXACT same return value `val`,
      EXACT same final heap `hTco = rcDropList hStd pendingDead`,
      EXACT same callee-saved registers (`regsTco r = s0.regs r`, `regsStd r = sStd.regs r`),
      and EXACT same restored `rsp` (`rspTco = s0.rsp`, `rspStd = sStd.rsp`). -/
private theorem evalTcoBody_bisim_evalStd
    (prog : Program) (hwf : prog.WellFormed)
    (fuel : Nat) (fn : FnId) (args : List Int)
    (s0 sPro sStd : MachState) (pendingDead : List ObjId) (peak : Nat)
    (hinv : TcoFrameInv (prog.layout fn) s0 sPro)
    (hheap : sPro.heap = rcDropList sStd.heap pendingDead)
    (hdisj : ChainDeadDisjoint prog fuel fn args pendingDead) :
    match evalTcoBody prog fuel fn args sPro peak, evalStd prog fuel fn args sStd with
    | EvalOutcome.diverged, EvalOutcome.diverged => True
    | EvalOutcome.halted vT hT rT rspT _, EvalOutcome.halted vS hS rS rspS _ =>
        vT = vS ∧
        hT = rcDropList hS pendingDead ∧
        rspT = s0.rsp ∧
        rspS = sStd.rsp ∧
        (∀ r : Reg, r.isSysVCalleeSaved = true → rT r = s0.regs r) ∧
        (∀ r : Reg, r.isSysVCalleeSaved = true → rS r = sStd.regs r)
    | _, _ => False := by
  induction fuel generalizing fn args s0 sPro sStd pendingDead peak with
  | zero =>
    simp [evalTcoBody, evalStd]
  | succ k ih =>
    simp only [evalTcoBody, evalStd]
    simp only [ChainDeadDisjoint] at hdisj
    have hfl_wf := hwf.1 fn
    cases hst : prog.step fn args with
    | ret val tr dead =>
      simp only [hst] at hdisj ⊢
      let sTBody : MachState := { sPro with heap := rcDropList (execRcTrace sPro.heap tr) dead }
      let sSBody : MachState :=
        { execPrologue (prog.layout fn) sStd with
          heap := rcDropList (execRcTrace (execPrologue (prog.layout fn) sStd).heap tr) dead }
      have hT_heap : (execEpilogue (prog.layout fn) sTBody).heap =
          rcDropList (execRcTrace sPro.heap tr) dead :=
        execEpilogue_heap (prog.layout fn) sTBody
      have hS_heap : (execEpilogue (prog.layout fn) sSBody).heap =
          rcDropList (execRcTrace sStd.heap tr) dead := by
        rw [execEpilogue_heap]
        change rcDropList (execRcTrace (execPrologue (prog.layout fn) sStd).heap tr) dead =
          rcDropList (execRcTrace sStd.heap tr) dead
        rw [execPrologue_heap]
      have hheap_eq :
          rcDropList (execRcTrace sPro.heap tr) dead =
          rcDropList (rcDropList (execRcTrace sStd.heap tr) dead) pendingDead := by
        rw [hheap, pre_jump_rc_drop_commutes_with_trace sStd.heap pendingDead tr hdisj]
        exact rcDropList_comm (execRcTrace sStd.heap tr) pendingDead dead
      have hT_rsp : (execEpilogue (prog.layout fn) sTBody).rsp = s0.rsp :=
        prologue_epilogue_restores_rsp (prog.layout fn) s0 sTBody hinv.1
      have hS_rsp : (execEpilogue (prog.layout fn) sSBody).rsp = sStd.rsp :=
        prologue_epilogue_restores_rsp (prog.layout fn) sStd sSBody rfl
      have hT_cs : ∀ r : Reg, r.isSysVCalleeSaved = true →
          (execEpilogue (prog.layout fn) sTBody).regs r = s0.regs r := by
        apply prologue_epilogue_restores_all_callee_saved (prog.layout fn) s0 sTBody hfl_wf hinv.1
        · exact hinv.2.1
        · intro r hcs _; exact hinv.2.2 r hcs
      have hS_cs : ∀ r : Reg, r.isSysVCalleeSaved = true →
          (execEpilogue (prog.layout fn) sSBody).regs r = sStd.regs r := by
        have hStdInv := execPrologue_satisfies_inv (prog.layout fn) sStd
        apply prologue_epilogue_restores_all_callee_saved (prog.layout fn) sStd sSBody hfl_wf
          hStdInv.1
        · exact hStdInv.2.1
        · intro r hcs _; exact hStdInv.2.2 r hcs
      refine ⟨trivial, ?_, hT_rsp, hS_rsp, hT_cs, hS_cs⟩
      rw [hT_heap, hS_heap]
      exact hheap_eq
    | tailCall callee nextArgs tr dead =>
      simp only [hst] at hdisj ⊢
      rcases hdisj with ⟨hdisj_tr, hdisj_next⟩
      let sStdPro := execPrologue (prog.layout fn) sStd
      let sStdBody : MachState := { sStdPro with heap := execRcTrace sStdPro.heap tr }
      let sStdCall := marshalSysVArgs sStdBody nextArgs
      let sCalleeEntry : MachState := { sStdCall with rsp := sStdCall.rsp - 8 }
      let sDrop : MachState := { sPro with heap := rcDropList (execRcTrace sPro.heap tr) dead }
      let sArgs := marshalSysVArgs sDrop nextArgs
      have hma_tco := marshal_args_preserves_callee_saved_and_rsp sDrop nextArgs
      have hma_std := marshal_args_preserves_callee_saved_and_rsp sStdBody nextArgs
      have hheap_next : sArgs.heap = rcDropList sCalleeEntry.heap (pendingDead ++ dead) := by
        rw [hma_tco.2.2.1]
        change rcDropList (execRcTrace sPro.heap tr) dead =
          rcDropList sCalleeEntry.heap (pendingDead ++ dead)
        have hce_heap : sCalleeEntry.heap = execRcTrace sStd.heap tr := by
          change sStdCall.heap = execRcTrace sStd.heap tr
          rw [hma_std.2.2.1]
          change execRcTrace sStdPro.heap tr = execRcTrace sStd.heap tr
          rw [execPrologue_heap]
        rw [hce_heap, hheap, pre_jump_rc_drop_commutes_with_trace sStd.heap pendingDead tr hdisj_tr]
        rw [rcDropList_append]
      by_cases hself : callee = fn
      · -- Case A: Self-tail-call (reuses caller frame directly, bypassing epilogue & prologue!)
        subst hself
        simp only [↓reduceIte]
        have hinv_next : TcoFrameInv (prog.layout callee) s0 sArgs := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hma_tco.1]; exact hinv.1
          · intro hfl addr hlo hhi
            rw [hma_tco.2.1]
            exact hinv.2.1 hfl addr hlo hhi
          · intro r hcs
            rw [hma_tco.2.2.2 r hcs]
            exact hinv.2.2 r hcs
        have hrec := ih callee nextArgs s0 sArgs sCalleeEntry (pendingDead ++ dead)
          (max peak (frameStackBytes (prog.layout callee))) hinv_next hheap_next hdisj_next
        change match
          evalTcoBody prog k callee nextArgs sArgs
            (max peak (frameStackBytes (prog.layout callee))),
          match evalStd prog k callee nextArgs sCalleeEntry with
          | EvalOutcome.diverged => EvalOutcome.diverged
          | EvalOutcome.fault => EvalOutcome.fault
          | EvalOutcome.halted val hRet regsRet _ calleeMax =>
              let sAfterRet : MachState := { sStdBody with regs := regsRet, heap := rcDropList hRet dead }
              let sEpi := execEpilogue (prog.layout callee) sAfterRet
              EvalOutcome.halted val sEpi.heap sEpi.regs sEpi.rsp (frameStackBytes (prog.layout callee) + calleeMax)
          with
          | EvalOutcome.diverged, EvalOutcome.diverged => True
          | EvalOutcome.halted vT hT rT rspT _, EvalOutcome.halted vS hS rS rspS _ =>
              vT = vS ∧ hT = rcDropList hS pendingDead ∧ rspT = s0.rsp ∧ rspS = sStd.rsp ∧
              (∀ r : Reg, r.isSysVCalleeSaved = true → rT r = s0.regs r) ∧
              (∀ r : Reg, r.isSysVCalleeSaved = true → rS r = sStd.regs r)
          | _, _ => False
        cases hT : evalTcoBody prog k callee nextArgs sArgs
            (max peak (frameStackBytes (prog.layout callee))) <;>
        cases hS : evalStd prog k callee nextArgs sCalleeEntry <;>
        simp only [hT, hS] at hrec ⊢
        · rcases hrec with ⟨hv, hh, hrspT, _, hcsT, hcsS⟩
          refine ⟨hv, ?_, hrspT, ?_, hcsT, ?_⟩
          · rw [execEpilogue_heap]
            change _ = rcDropList (rcDropList _ dead) pendingDead
            rw [hh, rcDropList_append]
            exact rcDropList_comm _ pendingDead dead
          · exact prologue_epilogue_restores_rsp (prog.layout callee) sStd _ rfl
          · have hStdInv := execPrologue_satisfies_inv (prog.layout callee) sStd
            apply prologue_epilogue_restores_all_callee_saved (prog.layout callee) sStd _ hfl_wf
            · rfl
            · exact hStdInv.2.1
            · intro r hcs _
              dsimp only
              rw [hcsS r hcs]
              change sStdCall.regs r = sStd.regs r
              rw [hma_std.2.2.2 r hcs]
              exact execPrologue_regs (prog.layout callee) sStd r
        all_goals exact hrec
      · -- Case B: Mutual / sibling tail-call (tears down caller frame, jumps to callee entry)
        simp only [hself, ↓reduceIte]
        let sJmp := execEpilogue (prog.layout fn) sArgs
        let sCalleePro := execPrologue (prog.layout callee) sJmp
        have hsJmp_rsp : sJmp.rsp = s0.rsp :=
          prologue_epilogue_restores_rsp (prog.layout fn) s0 sArgs (by rw [hma_tco.1]; exact hinv.1)
        have hsJmp_cs : ∀ r : Reg, r.isSysVCalleeSaved = true → sJmp.regs r = s0.regs r := by
          apply prologue_epilogue_restores_all_callee_saved (prog.layout fn) s0 sArgs hfl_wf
            (by rw [hma_tco.1]; exact hinv.1)
          · intro hfl addr hlo hhi
            rw [hma_tco.2.1]
            exact hinv.2.1 hfl addr hlo hhi
          · intro r hcs _
            rw [hma_tco.2.2.2 r hcs]
            exact hinv.2.2 r hcs
        have hinv_next : TcoFrameInv (prog.layout callee) sJmp sCalleePro :=
          execPrologue_satisfies_inv (prog.layout callee) sJmp
        have hheap_callee : sCalleePro.heap = rcDropList sCalleeEntry.heap (pendingDead ++ dead) := by
          rw [execPrologue_heap, execEpilogue_heap]
          exact hheap_next
        have hrec := ih callee nextArgs sJmp sCalleePro sCalleeEntry (pendingDead ++ dead)
          (max peak (frameStackBytes (prog.layout fn))) hinv_next hheap_callee hdisj_next
        change match
          evalTcoBody prog k callee nextArgs sCalleePro
            (max peak (frameStackBytes (prog.layout fn))),
          match evalStd prog k callee nextArgs sCalleeEntry with
          | EvalOutcome.diverged => EvalOutcome.diverged
          | EvalOutcome.fault => EvalOutcome.fault
          | EvalOutcome.halted val hRet regsRet _ calleeMax =>
              let sAfterRet : MachState := { sStdBody with regs := regsRet, heap := rcDropList hRet dead }
              let sEpi := execEpilogue (prog.layout fn) sAfterRet
              EvalOutcome.halted val sEpi.heap sEpi.regs sEpi.rsp (frameStackBytes (prog.layout fn) + calleeMax)
          with
          | EvalOutcome.diverged, EvalOutcome.diverged => True
          | EvalOutcome.halted vT hT rT rspT _, EvalOutcome.halted vS hS rS rspS _ =>
              vT = vS ∧ hT = rcDropList hS pendingDead ∧ rspT = s0.rsp ∧ rspS = sStd.rsp ∧
              (∀ r : Reg, r.isSysVCalleeSaved = true → rT r = s0.regs r) ∧
              (∀ r : Reg, r.isSysVCalleeSaved = true → rS r = sStd.regs r)
          | _, _ => False
        cases hT : evalTcoBody prog k callee nextArgs sCalleePro
            (max peak (frameStackBytes (prog.layout fn))) <;>
        cases hS : evalStd prog k callee nextArgs sCalleeEntry <;>
        simp only [hT, hS] at hrec ⊢
        · rcases hrec with ⟨hv, hh, hrspT, _, hcsT, hcsS⟩
          refine ⟨hv, ?_, ?_, ?_, ?_, ?_⟩
          · rw [execEpilogue_heap]
            change _ = rcDropList (rcDropList _ dead) pendingDead
            rw [hh, rcDropList_append]
            exact rcDropList_comm _ pendingDead dead
          · rw [hrspT, hsJmp_rsp]
          · exact prologue_epilogue_restores_rsp (prog.layout fn) sStd _ rfl
          · intro r hcs
            rw [hcsT r hcs, hsJmp_cs r hcs]
          · have hStdInv := execPrologue_satisfies_inv (prog.layout fn) sStd
            apply prologue_epilogue_restores_all_callee_saved (prog.layout fn) sStd _ hfl_wf
            · rfl
            · exact hStdInv.2.1
            · intro r hcs _
              dsimp only
              rw [hcsS r hcs]
              change sStdCall.regs r = sStd.regs r
              rw [hma_std.2.2.2 r hcs]
              exact execPrologue_regs (prog.layout fn) sStd r
        all_goals exact hrec

/-- **Main End-to-End Bisimulation Theorem (`evalTco` vs `evalStd`)**:
    Under `prog.WellFormed` and `ChainDeadDisjoint prog fuel fn args []`,
    `evalTco` and `evalStd` have IDENTICAL halting/divergence behavior, IDENTICAL return value,
    IDENTICAL final Perceus RC heap, IDENTICAL callee-saved registers (`rbx, rbp, r12..r15`),
    and IDENTICAL restored `rsp`! -/
theorem evalTco_bisim_evalStd
    (prog : Program) (hwf : prog.WellFormed)
    (fuel : Nat) (fn : FnId) (args : List Int) (s0 : MachState)
    (hdisj : ChainDeadDisjoint prog fuel fn args []) :
    match evalTco prog fuel fn args s0, evalStd prog fuel fn args s0 with
    | EvalOutcome.diverged, EvalOutcome.diverged => True
    | EvalOutcome.halted vT hT rT rspT _, EvalOutcome.halted vS hS rS rspS _ =>
        vT = vS ∧
        hT = hS ∧
        rspT = s0.rsp ∧
        rspS = s0.rsp ∧
        (∀ r : Reg, r.isSysVCalleeSaved = true → rT r = s0.regs r) ∧
        (∀ r : Reg, r.isSysVCalleeSaved = true → rS r = s0.regs r)
    | _, _ => False := by
  unfold evalTco
  have hinv := execPrologue_satisfies_inv (prog.layout fn) s0
  have hheap : (execPrologue (prog.layout fn) s0).heap = rcDropList s0.heap [] := by
    rw [execPrologue_heap]; rfl
  simpa [rcDropList] using
    evalTcoBody_bisim_evalStd prog hwf fuel fn args s0
      (execPrologue (prog.layout fn) s0) s0 [] 0 hinv hheap hdisj

/-- **Exact Live-Object Count Preservation Theorem**:
    Whenever `evalTco` and `evalStd` halt, they leave the EXACT same live-object count
    and total reference count for every universe `bound`. -/
theorem tco_preserves_exact_liveCount
    (prog : Program) (hwf : prog.WellFormed)
    (fuel : Nat) (fn : FnId) (args : List Int) (s0 : MachState) (bound : Nat)
    (hdisj : ChainDeadDisjoint prog fuel fn args [])
    (vT vS : Int) (hT hS : RcHeap) (rT rS : Reg → Int) (rspT rspS : Int) (mT mS : Nat)
    (heT : evalTco prog fuel fn args s0 = .halted vT hT rT rspT mT)
    (heS : evalStd prog fuel fn args s0 = .halted vS hS rS rspS mS) :
    vT = vS ∧
    liveCount hT bound = liveCount hS bound ∧
    totalRc hT bound = totalRc hS bound := by
  have hb := evalTco_bisim_evalStd prog hwf fuel fn args s0 hdisj
  rw [heT, heS] at hb
  rcases hb with ⟨hv, hh, _, _, _, _⟩
  rw [hh]
  exact ⟨hv, rfl, rfl⟩

/-- **Exact Callee-Saved Register & RSP 16-Byte Alignment Preservation Theorem**:
    If `s0.rsp` is `EntryAligned` (`s0.rsp % 16 = 8`), then on halting `evalTco` restores
    `rsp = s0.rsp` (still `EntryAligned`) and restores every SysV callee-saved register
    (`rbx, rbp, r12..r15`) to its exact entry value. -/
theorem tco_preserves_callee_saved_and_rsp_align16
    (prog : Program) (hwf : prog.WellFormed)
    (fuel : Nat) (fn : FnId) (args : List Int) (s0 : MachState)
    (halign : EntryAligned s0.rsp)
    (hdisj : ChainDeadDisjoint prog fuel fn args [])
    (vT : Int) (hT : RcHeap) (rT : Reg → Int) (rspT : Int) (mT : Nat)
    (heT : evalTco prog fuel fn args s0 = .halted vT hT rT rspT mT) :
    rspT = s0.rsp ∧
    EntryAligned rspT ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → rT r = s0.regs r) := by
  have hb := evalTco_bisim_evalStd prog hwf fuel fn args s0 hdisj
  rw [heT] at hb
  cases hS : evalStd prog fuel fn args s0 with
  | halted vS hS' rS rspS mS =>
    rw [hS] at hb
    rcases hb with ⟨_, _, hrspT, _, hcsT, _⟩
    exact ⟨hrspT, hrspT ▸ halign, hcsT⟩
  | diverged => rw [hS] at hb; exact False.elim hb
  | fault => rw [hS] at hb; exact False.elim hb

/-- **Exact Termination Preservation Theorem**:
    A program terminates with return value `v` under `evalTco` if and only if
    it terminates with the same return value `v` under `evalStd`. -/
theorem tco_preserves_termination_iff
    (prog : Program) (hwf : prog.WellFormed)
    (fn : FnId) (args : List Int) (s0 : MachState)
    (hdisj : ∀ fuel, ChainDeadDisjoint prog fuel fn args [])
    (v : Int) :
    (∃ fuel hT rT rspT mT, evalTco prog fuel fn args s0 = .halted v hT rT rspT mT) ↔
    (∃ fuel hS rS rspS mS, evalStd prog fuel fn args s0 = .halted v hS rS rspS mS) := by
  constructor
  · rintro ⟨fuel, hT, rT, rspT, mT, heT⟩
    have hb := evalTco_bisim_evalStd prog hwf fuel fn args s0 (hdisj fuel)
    rw [heT] at hb
    cases heS : evalStd prog fuel fn args s0 with
    | halted vS hS rS rspS mS =>
      rw [heS] at hb
      rcases hb with ⟨hv, _, _, _, _, _⟩
      exact ⟨fuel, hS, rS, rspS, mS, hv ▸ heS⟩
    | diverged => rw [heS] at hb; exact False.elim hb
    | fault => rw [heS] at hb; exact False.elim hb
  · rintro ⟨fuel, hS, rS, rspS, mS, heS⟩
    have hb := evalTco_bisim_evalStd prog hwf fuel fn args s0 (hdisj fuel)
    rw [heS] at hb
    cases heT : evalTco prog fuel fn args s0 with
    | halted vT hT rT rspT mT =>
      rw [heT] at hb
      rcases hb with ⟨hv, _, _, _, _, _⟩
      exact ⟨fuel, hT, rT, rspT, mT, hv.symm ▸ heT⟩
    | diverged => rw [heT] at hb; exact False.elim hb
    | fault => rw [heT] at hb; exact False.elim hb

/-- **Exact Non-Termination Preservation Theorem**:
    A program diverges (fails to halt for every fuel bound) under `evalTco`
    if and only if it diverges under `evalStd`. -/
theorem tco_preserves_nontermination_iff
    (prog : Program) (hwf : prog.WellFormed)
    (fn : FnId) (args : List Int) (s0 : MachState)
    (hdisj : ∀ fuel, ChainDeadDisjoint prog fuel fn args []) :
    (∀ fuel, evalTco prog fuel fn args s0 = .diverged) ↔
    (∀ fuel, evalStd prog fuel fn args s0 = .diverged) := by
  constructor
  · intro hT fuel
    have hb := evalTco_bisim_evalStd prog hwf fuel fn args s0 (hdisj fuel)
    rw [hT fuel] at hb
    cases heS : evalStd prog fuel fn args s0 with
    | halted _ _ _ _ _ => rw [heS] at hb; exact False.elim hb
    | diverged => rfl
    | fault => rw [heS] at hb; exact False.elim hb
  · intro hS fuel
    have hb := evalTco_bisim_evalStd prog hwf fuel fn args s0 (hdisj fuel)
    rw [hS fuel] at hb
    cases heT : evalTco prog fuel fn args s0 with
    | halted _ _ _ _ _ => rw [heT] at hb; exact False.elim hb
    | diverged => rfl
    | fault => rw [heT] at hb; exact False.elim hb

/-- **Constant-Space (`O(1)`) Stack Bound Theorem**:
    If every function in `prog` has `frameStackBytes (prog.layout f) ≤ maxFrame`,
    then `evalTco` uses at most `maxFrame` bytes of stack regardless of tail-call chain length! -/
theorem tco_stack_depth_constant_bound
    (prog : Program) (maxFrame : Nat)
    (hbound : ∀ f, frameStackBytes (prog.layout f) ≤ maxFrame)
    (fuel : Nat) (fn : FnId) (args : List Int) (sPro : MachState) (peak : Nat)
    (hpeak : peak ≤ maxFrame)
    (v : Int) (h : RcHeap) (r : Reg → Int) (rsp : Int) (used : Nat)
    (he : evalTcoBody prog fuel fn args sPro peak = .halted v h r rsp used) :
    used ≤ maxFrame := by
  induction fuel generalizing fn args sPro peak with
  | zero =>
    simp [evalTcoBody] at he
  | succ k ih =>
    simp only [evalTcoBody] at he
    have hpeak' : max peak (frameStackBytes (prog.layout fn)) ≤ maxFrame :=
      Nat.max_le.mpr ⟨hpeak, hbound fn⟩
    cases hst : prog.step fn args with
    | ret val tr dead =>
      simp only [hst, EvalOutcome.halted.injEq] at he
      rw [← he.2.2.2.2]
      exact hpeak'
    | tailCall callee nextArgs tr dead =>
      simp only [hst] at he
      split at he
      · exact ih fn nextArgs _ (max peak (frameStackBytes (prog.layout fn))) hpeak' he
      · exact ih callee nextArgs _ (max peak (frameStackBytes (prog.layout fn))) hpeak' he

/-! ============================================================================
    Part 4: `tailcall_opt.zed` Eligibility Gate & `@cryptosafe` Fail-Closed Guarantee
    ============================================================================ -/

/-- Exact call-site attributes checked by `classify_call_site` in
    `zed/backend/x64_full/tailcall_opt.zed`. -/
structure TailcallSiteCheck where
  cryptosafe           : Bool
  isRetTerm            : Bool
  resultReturned       : Bool
  hasPostCallInst      : Bool
  hasPostCallRcDrop    : Bool
  hasPostCallStore     : Bool
  ssaUses              : Nat
  retTypeUniformScalar : Bool
  gprArgs              : Nat
  xmmArgs              : Nat
  deriving DecidableEq, Repr

/-- Eligibility predicate matching `classify_call_site` in `zed/backend/x64_full/tailcall_opt.zed`. -/
def TailcallSiteCheck.isEligible (c : TailcallSiteCheck) : Bool :=
  !c.cryptosafe &&
  c.isRetTerm &&
  c.resultReturned &&
  !c.hasPostCallInst &&
  !c.hasPostCallRcDrop &&
  !c.hasPostCallStore &&
  decide (c.ssaUses = 1) &&
  c.retTypeUniformScalar &&
  decide (c.gprArgs ≤ 6) &&
  decide (c.xmmArgs ≤ 8)

/-- Any site accepted by `tailcall_opt` satisfies all ABI and RC-release preconditions:
    non-cryptosafe, zero post-call RC drops/stores/insts, register-only SysV args (`≤ 6` GPR, `≤ 8` XMM). -/
theorem eligible_site_implies_abi_and_rc_preconditions (c : TailcallSiteCheck)
    (h : c.isEligible = true) :
    c.cryptosafe = false ∧
    c.hasPostCallRcDrop = false ∧
    c.hasPostCallStore = false ∧
    c.hasPostCallInst = false ∧
    c.ssaUses = 1 ∧
    c.gprArgs ≤ 6 ∧
    c.xmmArgs ≤ 8 := by
  unfold TailcallSiteCheck.isEligible at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcs, _⟩, _⟩, hpi⟩, hrc⟩, hst⟩, huse⟩, _⟩, hgpr⟩, hxmm⟩
  exact ⟨hcs, hrc, hst, hpi, huse, hgpr, hxmm⟩

/-- `@cryptosafe` functions are unconditionally rejected by `tailcall_opt` (fail-closed). -/
theorem cryptosafe_site_never_eligible (c : TailcallSiteCheck) (hcs : c.cryptosafe = true) :
    c.isEligible = false := by
  simp [TailcallSiteCheck.isEligible, hcs]

/-! ============================================================================
    Part 5: Fail-Closed Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- **Negative Control 1 (Memory Leak if Dead RC Local Not Released Before Jump)**:
    If a caller owns a unique dead RC local (`obj = 0`, `rc = 1`) and jumps to the callee
    WITHOUT releasing it first (skipping the post-call drop), the live-object count is
    strictly greater than standard execution (`liveCount_buggy = 1 ≠ 0 = liveCount_std`). -/
theorem neg_skipped_rc_drop_leaks_live_object :
    let h0 : RcHeap := fun o => if o = 0 then 1 else 0
    let hStd := rcDropList h0 [0]
    let hBuggyNoPreDrop := h0
    liveCount hBuggyNoPreDrop 1 ≠ liveCount hStd 1 ∧
    liveCount hBuggyNoPreDrop 1 = liveCount hStd 1 + 1 := by
  decide

/-- **Negative Control 2 (Use-After-Free if Live Argument Released Before Jump)**:
    If the caller violates `DeadDisjointFromTrace` and releases a uniquely-owned object (`obj = 0`)
    that the callee subsequently dereferences (`RcAction.readLive 0`), then the trace is SAFE
    on the pre-release heap `h0` but UNSAFE (use-after-free!) after premature release. -/
theorem neg_premature_release_of_live_arg_causes_uaf :
    let h0 : RcHeap := fun o => if o = 0 then 1 else 0
    let tr : List RcAction := [.readLive 0]
    RcTraceSafe h0 tr ∧ ¬ RcTraceSafe (rcDropList h0 [0]) tr := by
  simp [RcTraceSafe, rcDropList, rcDec]

/-- **Negative Control 3 (Unaligned Frame Violates SysV 16-Byte Call Alignment)**:
    If a framed function pushes `rbp` (8 bytes) and 1 callee-saved register `rbx` (8 bytes)
    with `frameAlloc = 0` (total `16 ≡ 0 (mod 16)` instead of `8 (mod 16)`), then starting from
    `EntryAligned 1000` (`1000 % 16 = 8`), the prologue leaves `rsp = 984` (`984 % 16 = 8 ≠ 0`),
    violating `CallAligned`. -/
theorem neg_unaligned_frame_violates_call_align16 :
    let badFl : FrameLayout := { savedRegs := [.rbx], frameAlloc := 0, frameless := false }
    let s0 : MachState :=
      { regs := fun _ => 0, rsp := 1000, stack := fun _ => 0, heap := fun _ => 0 }
    EntryAligned s0.rsp ∧ ¬ CallAligned (execPrologue badFl s0).rsp := by
  simp [EntryAligned, CallAligned, execPrologue, pushRegs, pushReg]

/-- **Negative Control 4 (Mutual Tail-Call Without Epilogue Corrupts Callee-Saved Register)**:
    If a framed caller saves `rbx = 42`, clobbers `rbx := 99`, and jumps to a mutual callee
    WITHOUT executing its own epilogue, then `rbx` at callee entry is `99 ≠ 42`, corrupting
    the SysV callee-saved invariant for the caller's caller. -/
theorem neg_mutual_tailcall_without_epilogue_corrupts_callee_saved :
    let fl : FrameLayout := { savedRegs := [.rbx], frameAlloc := 8, frameless := false }
    let s0 : MachState :=
      { regs := fun r => if r = .rbx then 42 else 0
        rsp := 1000, stack := fun _ => 0, heap := fun _ => 0 }
    let sPro := execPrologue fl s0
    let sClobbered := sPro.setReg .rbx 99
    let sBuggyJump := sClobbered
    sBuggyJump.regs .rbx ≠ s0.regs .rbx := by
  simp [execPrologue, pushRegs, pushReg, MachState.setReg]

/-- **Negative Control 5 (Mutual Tail-Call Without Epilogue Misaligns RSP)**:
    If a framed caller jumps to a mutual callee entry without executing its own epilogue,
    `rsp` arrives at the callee with `rsp % 16 = 0` instead of `EntryAligned` (`rsp % 16 = 8`),
    breaking SysV AMD64 entry alignment and shifting the return address off `[rsp]`. -/
theorem neg_mutual_tailcall_without_epilogue_misaligns_rsp :
    let fl : FrameLayout := { savedRegs := [.rbx], frameAlloc := 8, frameless := false }
    let s0 : MachState :=
      { regs := fun _ => 0, rsp := 1000, stack := fun _ => 0, heap := fun _ => 0 }
    let sBuggyJump := execPrologue fl s0
    EntryAligned s0.rsp ∧ ¬ EntryAligned sBuggyJump.rsp ∧ sBuggyJump.rsp ≠ s0.rsp := by
  simp [EntryAligned, execPrologue, pushRegs, pushReg]

/-- **Negative Control 6 (`> 6` GPR Arguments Rejected by Register-Only Frame Reuse)**:
    A call site with 7 GPR arguments requires stack-argument passing, so `tailcall_opt`
    strictly rejects it (`isEligible = false`). -/
theorem neg_gt6_gpr_args_breaks_register_only_reuse :
    let c : TailcallSiteCheck :=
      { cryptosafe := false
        isRetTerm := true
        resultReturned := true
        hasPostCallInst := false
        hasPostCallRcDrop := false
        hasPostCallStore := false
        ssaUses := 1
        retTypeUniformScalar := true
        gprArgs := 7
        xmmArgs := 0 }
    c.isEligible = false := by
  decide

/-- **Negative Control 7 (`@cryptosafe` Tail Call Strictly Rejected)**:
    Even when all other tail-call conditions hold, `@cryptosafe` forces `isEligible = false`. -/
theorem neg_cryptosafe_tailcall_rejected :
    let c : TailcallSiteCheck :=
      { cryptosafe := true
        isRetTerm := true
        resultReturned := true
        hasPostCallInst := false
        hasPostCallRcDrop := false
        hasPostCallStore := false
        ssaUses := 1
        retTypeUniformScalar := true
        gprArgs := 2
        xmmArgs := 0 }
    c.isEligible = false := by
  decide

end ZedVerify.TailcallFrameReuseSound
