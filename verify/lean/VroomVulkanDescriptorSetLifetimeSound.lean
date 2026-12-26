/-
  Wave w74 — Zero-Trust Lean 4.36.0 Formal Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/VroomVulkanDescriptorSetLifetimeSound.lean

  Vulkan Descriptor-Set & Command-Buffer Frame-in-Flight Resource Lifetime Safety
  for Zed's planned VROOM port:
  Formalizes swapchain frame-in-flight GPU execution, descriptor-set binding/pinning,
  affine frame-fence ownership tokens, generational resource tokens, and pipelined
  deferred resource retirement, proving:
    1. ZERO GPU Use-After-Free (`GpuFault.useAfterFree` is unreachable on every
       state along any trace of valid Vulkan operations from `VkState.empty`),
    2. ZERO Generational ABA Mismatch (`GpuFault.generationMismatch` is unreachable,
       and reallocated resource slots strictly advance their generation counter so
       stale tokens can never alias fresh allocations),
    3. ZERO In-Flight Descriptor-Set Mutation (descriptor sets bound to submitted
       command buffers are pinned immutable until their swapchain fence is waited on),
    4. Pipelined Frame-in-Flight Retirement Soundness & Liveness (retired resources
       are safely reclaimed once all fences prior to their retirement watermark have
       completed—without stalling newer in-flight frames—and all retired resources
       become reclaimable once in-flight fences are waited on),
    5. Four constructive negative-control counterexample theorems (`decide`) proving
       that weakening any of the four safety guards (fence-wait before reclaim,
       in-flight descriptor-set pinning, affine fence ownership on submit, or
       generational token matching) immediately causes a concrete GPU fault or
       validation violation.

  Structure:
    - Section 1: Association-List Map Primitives & No-Duplicate-Key Invariant
    - Section 2: Vulkan Frame-in-Flight State Model, Generation & Fence Tokens,
                 and Decidable Safety Guards
    - Section 3: Concrete Operational Semantics (`stepVk`, `execTrace`) and GPU
                 Execution Checker (`gpuExecuteAllSubmitted`)
    - Section 4: Master State Invariant (`StateInv`), Step/Trace Preservation,
                 Zero-Use-After-Free Soundness, ABA Isolation, and Reclamation
                 Liveness Theorems
    - Section 5: Positive Multi-Frame Pipelined Swapchain Witness & Four
                 Constructive Negative-Control Counterexample Theorems (`decide`)

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/VroomVulkanDescriptorSetLifetimeSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/VroomVulkanDescriptorSetLifetimeSound.lean
-/

namespace ZedVerify.VroomVulkanDescriptorSetLifetimeSound

/-! ## Section 1: Association-List Map Primitives & `NoDupKeys` -/

/-- Decidable key lookup in an association list keyed by `Nat`. -/
def lookupAssoc {α : Type} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k', v) :: rest => if k' == k then some v else lookupAssoc k rest

/-- Decidable key update/insertion in an association list keyed by `Nat`. -/
def insertAssoc {α : Type} (k : Nat) (v : α) : List (Nat × α) → List (Nat × α)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: insertAssoc k v rest

/-- Every key appears at most once in the association list. -/
def NoDupKeys {α : Type} : List (Nat × α) → Prop
  | [] => True
  | (k, _) :: rest => lookupAssoc k rest = none ∧ NoDupKeys rest

theorem lookupAssoc_mem {α : Type} {k : Nat} {v : α} {xs : List (Nat × α)}
    (h : lookupAssoc k xs = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [lookupAssoc] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [lookupAssoc] at h
    by_cases heq : k' = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.Mem.head _
    · have hbeq : (k' == k) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.Mem.tail _ (ih h)

theorem mem_implies_lookupAssoc {α : Type} {xs : List (Nat × α)} (hnd : NoDupKeys xs)
    {k : Nat} {v : α} (hmem : (k, v) ∈ xs) : lookupAssoc k xs = some v := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hnone, hnd_tl⟩
    cases hmem with
    | head =>
      simp [lookupAssoc]
    | tail _ htl =>
      have hlookup : lookupAssoc k tl = some v := ih hnd_tl htl
      by_cases heq : k' = k
      · subst heq
        rw [hnone] at hlookup
        cases hlookup
      · have hbeq : (k' == k) = false := beq_false_of_ne heq
        simp [lookupAssoc, hbeq, hlookup]

theorem lookupAssoc_insertAssoc_self {α : Type} (k : Nat) (v : α) (xs : List (Nat × α)) :
    lookupAssoc k (insertAssoc k v xs) = some v := by
  induction xs with
  | nil => simp [insertAssoc, lookupAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases heq : k' = k
    · subst heq
      simp [insertAssoc, lookupAssoc]
    · have hbeq : (k' == k) = false := beq_false_of_ne heq
      simp [insertAssoc, lookupAssoc, hbeq, ih]

theorem lookupAssoc_insertAssoc_ne {α : Type} {k₁ k₂ : Nat} (hne : k₁ ≠ k₂)
    (v : α) (xs : List (Nat × α)) :
    lookupAssoc k₁ (insertAssoc k₂ v xs) = lookupAssoc k₁ xs := by
  induction xs with
  | nil =>
    have hbeq : (k₂ == k₁) = false := beq_false_of_ne (Ne.symm hne)
    simp [insertAssoc, lookupAssoc, hbeq]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' = k₂
    · subst h1
      have hbeq : (k' == k₁) = false := beq_false_of_ne (Ne.symm hne)
      simp [insertAssoc, lookupAssoc, hbeq]
    · have hbeq2 : (k' == k₂) = false := beq_false_of_ne h1
      by_cases h2 : k' = k₁
      · subst h2
        simp [insertAssoc, lookupAssoc, hbeq2]
      · have hbeq1 : (k' == k₁) = false := beq_false_of_ne h2
        simp [insertAssoc, lookupAssoc, hbeq2, hbeq1, ih]

theorem noDupKeys_insertAssoc {α : Type} {xs : List (Nat × α)} (hnd : NoDupKeys xs)
    (k : Nat) (v : α) : NoDupKeys (insertAssoc k v xs) := by
  induction xs with
  | nil =>
    simp [insertAssoc, NoDupKeys, lookupAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hnone, hnd_tl⟩
    by_cases heq : k' = k
    · subst heq
      simp [insertAssoc, NoDupKeys, hnone, hnd_tl]
    · have hbeq : (k' == k) = false := beq_false_of_ne heq
      simp only [insertAssoc, hbeq, Bool.false_eq_true, ↓reduceIte, NoDupKeys]
      exact ⟨by rw [lookupAssoc_insertAssoc_ne heq v tl]; exact hnone, ih hnd_tl⟩

/-! ## Section 2: Vulkan Frame-in-Flight Domain, Tokens & Decidable Guards -/

abbrev ResId     := Nat
abbrev DescSetId := Nat
abbrev CmdBufId  := Nat
abbrev FrameSlot := Nat
abbrev Gen       := Nat
abbrev Epoch     := Nat

/-- Generational handle to a GPU buffer/image resource. -/
structure ResToken where
  resId : ResId
  gen   : Gen
  deriving DecidableEq, Repr

/-- Affine lease token binding a submitted command buffer to a swapchain frame fence. -/
structure FenceToken where
  slot  : FrameSlot
  epoch : Epoch
  deriving DecidableEq, Repr

/-- Lifecycle status of a GPU resource slot. -/
inductive ResStatus where
  | alive
  | pendingDestroy (retireWatermark : Epoch)
  | destroyed
  deriving DecidableEq, Repr

/-- Resource table entry pairing a monotonic generation counter with lifecycle status. -/
structure ResEntry where
  gen    : Gen
  status : ResStatus
  deriving DecidableEq, Repr

/-- Vulkan descriptor set containing a list of bound generational resource tokens. -/
structure DescSetEntry where
  bindings : List ResToken
  deriving DecidableEq, Repr

/-- Lifecycle state of a Vulkan command buffer. -/
inductive CmdBufEntry where
  | idle
  | recording (boundSets : List DescSetId)
  | submitted (fence : FenceToken) (boundSets : List DescSetId)
  deriving DecidableEq, Repr

/-- Swapchain frame-in-flight fence state (affine CPU vs. GPU ownership). -/
inductive FenceStatus where
  | signaled (completedEpoch : Epoch)
  | unsignaled (inFlightEpoch : Epoch)
  deriving DecidableEq, Repr

/-- Complete Vulkan VROOM frame-in-flight device state. -/
structure VkState where
  nextEpoch : Epoch
  resources : List (ResId × ResEntry)
  descSets  : List (DescSetId × DescSetEntry)
  cmdBufs   : List (CmdBufId × CmdBufEntry)
  fences    : List (FrameSlot × FenceStatus)
  deriving DecidableEq, Repr

/-- Initial empty Vulkan device state (`nextEpoch` starts at `1`). -/
def VkState.empty : VkState :=
  { nextEpoch := 1
  , resources := []
  , descSets  := []
  , cmdBufs   := []
  , fences    := [] }

/-- True iff `tok` refers to an existing `.alive` resource with matching generation. -/
def tokenAlive (st : VkState) (tok : ResToken) : Bool :=
  match lookupAssoc tok.resId st.resources with
  | some entry => entry.gen == tok.gen && entry.status == .alive
  | none => false

/-- True iff every generational resource token in `tokens` is currently alive. -/
def allTokensAlive (st : VkState) (tokens : List ResToken) : Bool :=
  tokens.all (tokenAlive st)

/-- True iff every descriptor set ID in `sets` exists and all its bound tokens are alive. -/
def allSetsAlive (st : VkState) (sets : List DescSetId) : Bool :=
  sets.all fun dsId =>
    match lookupAssoc dsId st.descSets with
    | some ds => allTokensAlive st ds.bindings
    | none => false

/-- True iff any currently `.submitted` command buffer references `dsId`. -/
def descSetInFlight (st : VkState) (dsId : DescSetId) : Bool :=
  st.cmdBufs.any fun (_, cb) =>
    match cb with
    | .submitted _ sets => sets.contains dsId
    | _ => false

/-- True iff every currently unsignaled swapchain fence has `inFlightEpoch ≥ watermark`,
    meaning all frames submitted before `watermark` have completed and been waited on. -/
def allPriorFencesSignaled (st : VkState) (watermark : Epoch) : Bool :=
  st.fences.all fun (_, f) =>
    match f with
    | .unsignaled ep => decide (watermark ≤ ep)
    | .signaled _ => true

/-- Reset a single command buffer entry if it is `.submitted` on `slot`. -/
def resetCmdEntry (slot : FrameSlot) (cb : CmdBufEntry) : CmdBufEntry :=
  match cb with
  | .submitted fence _ => if fence.slot == slot then .idle else cb
  | _ => cb

/-- Reset all `.submitted` command buffers belonging to `slot` back to `.idle` upon fence wait. -/
def resetSlotCmdBufs (slot : FrameSlot) :
    List (CmdBufId × CmdBufEntry) → List (CmdBufId × CmdBufEntry)
  | [] => []
  | (id, cb) :: rest => (id, resetCmdEntry slot cb) :: resetSlotCmdBufs slot rest

theorem lookupAssoc_resetSlotCmdBufs (slot : FrameSlot) (cbId : CmdBufId)
    (cbs : List (CmdBufId × CmdBufEntry)) :
    lookupAssoc cbId (resetSlotCmdBufs slot cbs) =
      (lookupAssoc cbId cbs).map (resetCmdEntry slot) := by
  induction cbs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', cb'⟩
    by_cases heq : k' = cbId
    · subst heq
      simp [resetSlotCmdBufs, lookupAssoc]
    · have hbeq : (k' == cbId) = false := beq_false_of_ne heq
      simp [resetSlotCmdBufs, lookupAssoc, hbeq, ih]

theorem noDupKeys_resetSlotCmdBufs (slot : FrameSlot) {cbs : List (CmdBufId × CmdBufEntry)}
    (hnd : NoDupKeys cbs) : NoDupKeys (resetSlotCmdBufs slot cbs) := by
  induction cbs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k', cb'⟩
    rcases hnd with ⟨hnone, hnd_tl⟩
    refine ⟨?_, ih hnd_tl⟩
    rw [lookupAssoc_resetSlotCmdBufs, hnone]
    rfl

theorem tokenAlive_iff (st : VkState) (tok : ResToken) :
    tokenAlive st tok = true ↔
      ∃ entry, lookupAssoc tok.resId st.resources = some entry ∧
        entry.gen = tok.gen ∧ entry.status = .alive := by
  unfold tokenAlive
  cases h : lookupAssoc tok.resId st.resources with
  | none => simp
  | some entry =>
    simp [Bool.and_eq_true, beq_iff_eq]

theorem allTokensAlive_iff (st : VkState) (tokens : List ResToken) :
    allTokensAlive st tokens = true ↔
      ∀ tok, tok ∈ tokens →
        ∃ entry, lookupAssoc tok.resId st.resources = some entry ∧
          entry.gen = tok.gen ∧ entry.status = .alive := by
  unfold allTokensAlive
  rw [List.all_eq_true]
  constructor
  · intro h tok hmem
    exact (tokenAlive_iff st tok).mp (h tok hmem)
  · intro h tok hmem
    exact (tokenAlive_iff st tok).mpr (h tok hmem)

theorem allSetsAlive_iff (st : VkState) (sets : List DescSetId) :
    allSetsAlive st sets = true ↔
      ∀ dsId, dsId ∈ sets →
        ∃ ds, lookupAssoc dsId st.descSets = some ds ∧
          ∀ tok, tok ∈ ds.bindings →
            ∃ entry, lookupAssoc tok.resId st.resources = some entry ∧
              entry.gen = tok.gen ∧ entry.status = .alive := by
  unfold allSetsAlive
  rw [List.all_eq_true]
  constructor
  · intro h dsId hmem
    have hds := h dsId hmem
    cases hlook : lookupAssoc dsId st.descSets with
    | none => simp [hlook] at hds
    | some ds =>
      simp only [hlook] at hds
      exact ⟨ds, rfl, (allTokensAlive_iff st ds.bindings).mp hds⟩
  · intro h dsId hmem
    rcases h dsId hmem with ⟨ds, hlook, htoks⟩
    simp only [hlook]
    exact (allTokensAlive_iff st ds.bindings).mpr htoks

theorem descSetInFlight_false_implies_not_bound (st : VkState) (dsId : DescSetId)
    (hnot : descSetInFlight st dsId = false)
    {cbId : CmdBufId} {fence : FenceToken} {sets : List DescSetId}
    (hcb : lookupAssoc cbId st.cmdBufs = some (.submitted fence sets)) :
    dsId ∉ sets := by
  intro hmem
  have hcb_mem : (cbId, CmdBufEntry.submitted fence sets) ∈ st.cmdBufs := lookupAssoc_mem hcb
  have hany : descSetInFlight st dsId = true := by
    unfold descSetInFlight
    rw [List.any_eq_true]
    refine ⟨(cbId, CmdBufEntry.submitted fence sets), hcb_mem, ?_⟩
    simp [hmem]
  rw [hnot] at hany
  cases hany

theorem allPriorFencesSignaled_implies_ge (st : VkState) (wm : Epoch)
    (hpri : allPriorFencesSignaled st wm = true)
    {slot : FrameSlot} {ep : Epoch}
    (hf : lookupAssoc slot st.fences = some (.unsignaled ep)) :
    wm ≤ ep := by
  have hmem : (slot, FenceStatus.unsignaled ep) ∈ st.fences := lookupAssoc_mem hf
  unfold allPriorFencesSignaled at hpri
  rw [List.all_eq_true] at hpri
  have hslot := hpri (slot, FenceStatus.unsignaled ep) hmem
  simpa using hslot

/-! ## Section 3: Concrete Operational Semantics & GPU Execution Checker -/

/-- Vulkan host/queue command alphabet for VROOM frame-in-flight resource management. -/
inductive VkOp where
  | initSlot (slot : FrameSlot)
  | allocRes (resId : ResId)
  | reallocRes (resId : ResId)
  | createDescSet (dsId : DescSetId)
  | updateDescSet (dsId : DescSetId) (tokens : List ResToken)
  | beginCmdBuf (cbId : CmdBufId)
  | bindDescSet (cbId : CmdBufId) (dsId : DescSetId)
  | submitCmdBuf (slot : FrameSlot) (cbId : CmdBufId)
  | waitFence (slot : FrameSlot)
  | requestDestroyRes (resId : ResId)
  | reclaimRetiredRes (resId : ResId)
  deriving DecidableEq, Repr

/-- Single-step safe Vulkan operational semantics enforcing affine fence tokens,
    in-flight descriptor-set pinning, generational resource tokens, and deferred
    watermark-guarded reclamation. Returns `none` when any safety guard rejects. -/
def stepVk (st : VkState) : VkOp → Option VkState
  | .initSlot slot =>
    match lookupAssoc slot st.fences with
    | none => some { st with fences := insertAssoc slot (.signaled 0) st.fences }
    | some _ => none
  | .allocRes resId =>
    match lookupAssoc resId st.resources with
    | none => some { st with resources := insertAssoc resId { gen := 1, status := .alive } st.resources }
    | some _ => none
  | .reallocRes resId =>
    match lookupAssoc resId st.resources with
    | some entry =>
      match entry.status with
      | .destroyed =>
        some { st with
          resources := insertAssoc resId { gen := entry.gen + 1, status := .alive } st.resources }
      | _ => none
    | none => none
  | .createDescSet dsId =>
    match lookupAssoc dsId st.descSets with
    | none => some { st with descSets := insertAssoc dsId { bindings := [] } st.descSets }
    | some _ => none
  | .updateDescSet dsId tokens =>
    match lookupAssoc dsId st.descSets with
    | some _ =>
      if descSetInFlight st dsId == false && allTokensAlive st tokens then
        some { st with descSets := insertAssoc dsId { bindings := tokens } st.descSets }
      else
        none
    | none => none
  | .beginCmdBuf cbId =>
    match lookupAssoc cbId st.cmdBufs with
    | none => some { st with cmdBufs := insertAssoc cbId (.recording []) st.cmdBufs }
    | some .idle => some { st with cmdBufs := insertAssoc cbId (.recording []) st.cmdBufs }
    | some _ => none
  | .bindDescSet cbId dsId =>
    match lookupAssoc cbId st.cmdBufs, lookupAssoc dsId st.descSets with
    | some (.recording sets), some ds =>
      if allTokensAlive st ds.bindings then
        some { st with cmdBufs := insertAssoc cbId (.recording (dsId :: sets)) st.cmdBufs }
      else
        none
    | _, _ => none
  | .submitCmdBuf slot cbId =>
    match lookupAssoc slot st.fences, lookupAssoc cbId st.cmdBufs with
    | some (.signaled _), some (.recording sets) =>
      if allSetsAlive st sets then
        let fence : FenceToken := { slot := slot, epoch := st.nextEpoch }
        some { st with
          nextEpoch := st.nextEpoch + 1
          fences    := insertAssoc slot (.unsignaled st.nextEpoch) st.fences
          cmdBufs   := insertAssoc cbId (.submitted fence sets) st.cmdBufs }
      else
        none
    | _, _ => none
  | .waitFence slot =>
    match lookupAssoc slot st.fences with
    | some (.unsignaled ep) =>
      some { st with
        fences  := insertAssoc slot (.signaled ep) st.fences
        cmdBufs := resetSlotCmdBufs slot st.cmdBufs }
    | _ => none
  | .requestDestroyRes resId =>
    match lookupAssoc resId st.resources with
    | some entry =>
      match entry.status with
      | .alive =>
        some { st with
          resources := insertAssoc resId
            { gen := entry.gen, status := .pendingDestroy st.nextEpoch } st.resources }
      | _ => none
    | none => none
  | .reclaimRetiredRes resId =>
    match lookupAssoc resId st.resources with
    | some entry =>
      match entry.status with
      | .pendingDestroy wm =>
        if allPriorFencesSignaled st wm then
          some { st with
            resources := insertAssoc resId { gen := entry.gen, status := .destroyed } st.resources }
        else
          none
      | _ => none
    | none => none

/-- Multi-step execution of a Vulkan operation trace. -/
def execTrace (st : VkState) : List VkOp → Option VkState
  | [] => some st
  | op :: rest =>
    match stepVk st op with
    | some st' => execTrace st' rest
    | none => none

/-- Concrete GPU memory/descriptor fault categories observable during shader execution. -/
inductive GpuFault where
  | missingDescSet (cbId : CmdBufId) (dsId : DescSetId)
  | missingResource (cbId : CmdBufId) (resId : ResId)
  | useAfterFree (cbId : CmdBufId) (tok : ResToken)
  | generationMismatch (cbId : CmdBufId) (tok : ResToken) (actualGen : Gen)
  deriving DecidableEq, Repr

/-- Outcome of executing all currently in-flight (`.submitted`) GPU command buffers. -/
inductive GpuExecResult where
  | ok (reads : Nat)
  | fault (err : GpuFault)
  deriving DecidableEq, Repr

/-- Single GPU shader descriptor read of resource token `tok` from command buffer `cbId`. -/
def gpuReadToken (st : VkState) (cbId : CmdBufId) (tok : ResToken) : GpuExecResult :=
  match lookupAssoc tok.resId st.resources with
  | none => .fault (.missingResource cbId tok.resId)
  | some entry =>
    if entry.gen != tok.gen then
      .fault (.generationMismatch cbId tok entry.gen)
    else
      match entry.status with
      | .destroyed => .fault (.useAfterFree cbId tok)
      | .alive => .ok 1
      | .pendingDestroy _ => .ok 1

/-- Execute all token reads in a binding list for command buffer `cbId`. -/
def gpuReadTokens (st : VkState) (cbId : CmdBufId) : List ResToken → GpuExecResult
  | [] => .ok 0
  | tok :: rest =>
    match gpuReadToken st cbId tok with
    | .fault e => .fault e
    | .ok n =>
      match gpuReadTokens st cbId rest with
      | .fault e => .fault e
      | .ok m => .ok (n + m)

/-- Execute all descriptor sets bound in a submitted command buffer `cbId`. -/
def gpuExecDescSets (st : VkState) (cbId : CmdBufId) : List DescSetId → GpuExecResult
  | [] => .ok 0
  | dsId :: rest =>
    match lookupAssoc dsId st.descSets with
    | none => .fault (.missingDescSet cbId dsId)
    | some ds =>
      match gpuReadTokens st cbId ds.bindings with
      | .fault e => .fault e
      | .ok n =>
        match gpuExecDescSets st cbId rest with
        | .fault e => .fault e
        | .ok m => .ok (n + m)

/-- Execute all `.submitted` command buffers in a list of command buffer entries. -/
def gpuExecCmdBufList (st : VkState) : List (CmdBufId × CmdBufEntry) → GpuExecResult
  | [] => .ok 0
  | (cbId, cb) :: rest =>
    match cb with
    | .submitted _ sets =>
      match gpuExecDescSets st cbId sets with
      | .fault e => .fault e
      | .ok n =>
        match gpuExecCmdBufList st rest with
        | .fault e => .fault e
        | .ok m => .ok (n + m)
    | _ => gpuExecCmdBufList st rest

/-- Execute every currently in-flight GPU command buffer in `st`. -/
def gpuExecuteAllSubmitted (st : VkState) : GpuExecResult :=
  gpuExecCmdBufList st st.cmdBufs

/-- True iff GPU execution completed with zero faults. -/
def GpuExecResult.isOk : GpuExecResult → Bool
  | .ok _ => true
  | .fault _ => false

/-! ## Section 4: Master State Invariant, Preservation & Zero-UAF Soundness -/

/-- Master invariant maintained across all VROOM Vulkan frame-in-flight operations. -/
structure StateInv (st : VkState) : Prop where
  nextEpoch_pos : 1 ≤ st.nextEpoch
  nodup_resources : NoDupKeys st.resources
  nodup_descSets : NoDupKeys st.descSets
  nodup_cmdBufs : NoDupKeys st.cmdBufs
  nodup_fences : NoDupKeys st.fences
  fence_epoch_lt : ∀ slot ep,
    lookupAssoc slot st.fences = some (.unsignaled ep) → ep < st.nextEpoch
  submitted_has_unsignaled_fence : ∀ cbId fence sets,
    lookupAssoc cbId st.cmdBufs = some (.submitted fence sets) →
    lookupAssoc fence.slot st.fences = some (.unsignaled fence.epoch)
  submitted_tokens_valid : ∀ cbId fence sets dsId,
    lookupAssoc cbId st.cmdBufs = some (.submitted fence sets) →
    dsId ∈ sets →
    ∃ ds, lookupAssoc dsId st.descSets = some ds ∧
      ∀ tok, tok ∈ ds.bindings →
        ∃ entry, lookupAssoc tok.resId st.resources = some entry ∧
          entry.gen = tok.gen ∧
          match entry.status with
          | .alive => True
          | .pendingDestroy wm => fence.epoch < wm
          | .destroyed => False

theorem stateInv_empty : StateInv VkState.empty where
  nextEpoch_pos := Nat.le_refl 1
  nodup_resources := trivial
  nodup_descSets := trivial
  nodup_cmdBufs := trivial
  nodup_fences := trivial
  fence_epoch_lt := by
    intro slot ep h
    simp [VkState.empty, lookupAssoc] at h
  submitted_has_unsignaled_fence := by
    intro cbId fence sets h
    simp [VkState.empty, lookupAssoc] at h
  submitted_tokens_valid := by
    intro cbId fence sets dsId h
    simp [VkState.empty, lookupAssoc] at h

/-- Single-step preservation of `StateInv` across all 11 Vulkan operations. -/
theorem stepVk_preserves_stateInv {st st' : VkState} {op : VkOp}
    (hinv : StateInv st) (hstep : stepVk st op = some st') :
    StateInv st' := by
  cases op with
  | initSlot slot =>
    unfold stepVk at hstep
    cases hf : lookupAssoc slot st.fences with
    | some _ => simp [hf] at hstep
    | none =>
      simp only [hf, Option.some.injEq] at hstep
      subst hstep
      refine
        { nextEpoch_pos := hinv.nextEpoch_pos
        , nodup_resources := hinv.nodup_resources
        , nodup_descSets := hinv.nodup_descSets
        , nodup_cmdBufs := hinv.nodup_cmdBufs
        , nodup_fences := noDupKeys_insertAssoc hinv.nodup_fences slot (.signaled 0)
        , fence_epoch_lt := ?_
        , submitted_has_unsignaled_fence := ?_
        , submitted_tokens_valid := hinv.submitted_tokens_valid }
      · intro s ep hs
        by_cases heq : s = slot
        · subst heq
          rw [lookupAssoc_insertAssoc_self] at hs
          cases hs
        · rw [lookupAssoc_insertAssoc_ne heq] at hs
          exact hinv.fence_epoch_lt s ep hs
      · intro cbId fence sets hcb
        have hold := hinv.submitted_has_unsignaled_fence cbId fence sets hcb
        have hne : fence.slot ≠ slot := by
          intro heq
          rw [heq, hf] at hold
          cases hold
        rw [lookupAssoc_insertAssoc_ne hne]
        exact hold
  | allocRes resId =>
    unfold stepVk at hstep
    cases hr : lookupAssoc resId st.resources with
    | some _ => simp [hr] at hstep
    | none =>
      simp only [hr, Option.some.injEq] at hstep
      subst hstep
      refine
        { nextEpoch_pos := hinv.nextEpoch_pos
        , nodup_resources := noDupKeys_insertAssoc hinv.nodup_resources resId { gen := 1, status := .alive }
        , nodup_descSets := hinv.nodup_descSets
        , nodup_cmdBufs := hinv.nodup_cmdBufs
        , nodup_fences := hinv.nodup_fences
        , fence_epoch_lt := hinv.fence_epoch_lt
        , submitted_has_unsignaled_fence := hinv.submitted_has_unsignaled_fence
        , submitted_tokens_valid := ?_ }
      intro cbId fence sets dsId hcb hds
      rcases hinv.submitted_tokens_valid cbId fence sets dsId hcb hds with ⟨ds, hds_look, htoks⟩
      refine ⟨ds, hds_look, ?_⟩
      intro tok htok
      rcases htoks tok htok with ⟨entry, hentry, hgen, hstat⟩
      have hne : tok.resId ≠ resId := by
        intro heq
        rw [heq, hr] at hentry
        cases hentry
      exact ⟨entry, by rw [lookupAssoc_insertAssoc_ne hne]; exact hentry, hgen, hstat⟩
  | reallocRes resId =>
    unfold stepVk at hstep
    cases hr : lookupAssoc resId st.resources with
    | none => simp [hr] at hstep
    | some oldEntry =>
      cases hst : oldEntry.status with
      | alive => simp [hr, hst] at hstep
      | pendingDestroy _ => simp [hr, hst] at hstep
      | destroyed =>
        simp only [hr, hst, Option.some.injEq] at hstep
        subst hstep
        refine
          { nextEpoch_pos := hinv.nextEpoch_pos
          , nodup_resources := noDupKeys_insertAssoc hinv.nodup_resources resId
              { gen := oldEntry.gen + 1, status := .alive }
          , nodup_descSets := hinv.nodup_descSets
          , nodup_cmdBufs := hinv.nodup_cmdBufs
          , nodup_fences := hinv.nodup_fences
          , fence_epoch_lt := hinv.fence_epoch_lt
          , submitted_has_unsignaled_fence := hinv.submitted_has_unsignaled_fence
          , submitted_tokens_valid := ?_ }
        intro cbId fence sets dsId hcb hds
        rcases hinv.submitted_tokens_valid cbId fence sets dsId hcb hds with ⟨ds, hds_look, htoks⟩
        refine ⟨ds, hds_look, ?_⟩
        intro tok htok
        rcases htoks tok htok with ⟨entry, hentry, hgen, hstat⟩
        have hne : tok.resId ≠ resId := by
          intro heq
          rw [heq, hr] at hentry
          injection hentry with hEqEntry
          subst hEqEntry
          rw [hst] at hstat
          exact hstat
        exact ⟨entry, by rw [lookupAssoc_insertAssoc_ne hne]; exact hentry, hgen, hstat⟩
  | createDescSet dsId =>
    unfold stepVk at hstep
    cases hds0 : lookupAssoc dsId st.descSets with
    | some _ => simp [hds0] at hstep
    | none =>
      simp only [hds0, Option.some.injEq] at hstep
      subst hstep
      refine
        { nextEpoch_pos := hinv.nextEpoch_pos
        , nodup_resources := hinv.nodup_resources
        , nodup_descSets := noDupKeys_insertAssoc hinv.nodup_descSets dsId { bindings := [] }
        , nodup_cmdBufs := hinv.nodup_cmdBufs
        , nodup_fences := hinv.nodup_fences
        , fence_epoch_lt := hinv.fence_epoch_lt
        , submitted_has_unsignaled_fence := hinv.submitted_has_unsignaled_fence
        , submitted_tokens_valid := ?_ }
      intro cbId fence sets dsId' hcb hds_mem
      rcases hinv.submitted_tokens_valid cbId fence sets dsId' hcb hds_mem with ⟨ds, hds_look, htoks⟩
      have hne : dsId' ≠ dsId := by
        intro heq
        rw [heq, hds0] at hds_look
        cases hds_look
      exact ⟨ds, by rw [lookupAssoc_insertAssoc_ne hne]; exact hds_look, htoks⟩
  | updateDescSet dsId tokens =>
    unfold stepVk at hstep
    cases hds0 : lookupAssoc dsId st.descSets with
    | none => simp [hds0] at hstep
    | some _ =>
      simp only [hds0] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hnotInFlight : descSetInFlight st dsId = false := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact hcond.1
        refine
          { nextEpoch_pos := hinv.nextEpoch_pos
          , nodup_resources := hinv.nodup_resources
          , nodup_descSets := noDupKeys_insertAssoc hinv.nodup_descSets dsId { bindings := tokens }
          , nodup_cmdBufs := hinv.nodup_cmdBufs
          , nodup_fences := hinv.nodup_fences
          , fence_epoch_lt := hinv.fence_epoch_lt
          , submitted_has_unsignaled_fence := hinv.submitted_has_unsignaled_fence
          , submitted_tokens_valid := ?_ }
        intro cbId fence sets dsId' hcb hds_mem
        have hnot_mem : dsId ∉ sets := descSetInFlight_false_implies_not_bound st dsId hnotInFlight hcb
        have hne : dsId' ≠ dsId := by
          intro heq
          subst heq
          exact hnot_mem hds_mem
        rcases hinv.submitted_tokens_valid cbId fence sets dsId' hcb hds_mem with ⟨ds, hds_look, htoks⟩
        exact ⟨ds, by rw [lookupAssoc_insertAssoc_ne hne]; exact hds_look, htoks⟩
      · cases hstep
  | beginCmdBuf cbId =>
    unfold stepVk at hstep
    cases hcb0 : lookupAssoc cbId st.cmdBufs with
    | none =>
      simp only [hcb0, Option.some.injEq] at hstep
      subst hstep
      refine
        { nextEpoch_pos := hinv.nextEpoch_pos
        , nodup_resources := hinv.nodup_resources
        , nodup_descSets := hinv.nodup_descSets
        , nodup_cmdBufs := noDupKeys_insertAssoc hinv.nodup_cmdBufs cbId (.recording [])
        , nodup_fences := hinv.nodup_fences
        , fence_epoch_lt := hinv.fence_epoch_lt
        , submitted_has_unsignaled_fence := ?_
        , submitted_tokens_valid := ?_ }
      · intro cbId' fence sets hcb'
        have hne : cbId' ≠ cbId := by
          intro heq
          subst heq
          rw [lookupAssoc_insertAssoc_self] at hcb'
          cases hcb'
        rw [lookupAssoc_insertAssoc_ne hne] at hcb'
        exact hinv.submitted_has_unsignaled_fence cbId' fence sets hcb'
      · intro cbId' fence sets dsId hcb' hds
        have hne : cbId' ≠ cbId := by
          intro heq
          subst heq
          rw [lookupAssoc_insertAssoc_self] at hcb'
          cases hcb'
        rw [lookupAssoc_insertAssoc_ne hne] at hcb'
        exact hinv.submitted_tokens_valid cbId' fence sets dsId hcb' hds
    | some entry =>
      cases entry with
      | idle =>
        simp only [hcb0, Option.some.injEq] at hstep
        subst hstep
        refine
          { nextEpoch_pos := hinv.nextEpoch_pos
          , nodup_resources := hinv.nodup_resources
          , nodup_descSets := hinv.nodup_descSets
          , nodup_cmdBufs := noDupKeys_insertAssoc hinv.nodup_cmdBufs cbId (.recording [])
          , nodup_fences := hinv.nodup_fences
          , fence_epoch_lt := hinv.fence_epoch_lt
          , submitted_has_unsignaled_fence := ?_
          , submitted_tokens_valid := ?_ }
        · intro cbId' fence sets hcb'
          have hne : cbId' ≠ cbId := by
            intro heq
            subst heq
            rw [lookupAssoc_insertAssoc_self] at hcb'
            cases hcb'
          rw [lookupAssoc_insertAssoc_ne hne] at hcb'
          exact hinv.submitted_has_unsignaled_fence cbId' fence sets hcb'
        · intro cbId' fence sets dsId hcb' hds
          have hne : cbId' ≠ cbId := by
            intro heq
            subst heq
            rw [lookupAssoc_insertAssoc_self] at hcb'
            cases hcb'
          rw [lookupAssoc_insertAssoc_ne hne] at hcb'
          exact hinv.submitted_tokens_valid cbId' fence sets dsId hcb' hds
      | recording _ => simp [hcb0] at hstep
      | submitted _ _ => simp [hcb0] at hstep
  | bindDescSet cbId dsId =>
    unfold stepVk at hstep
    cases hcb0 : lookupAssoc cbId st.cmdBufs with
    | none => simp [hcb0] at hstep
    | some cb =>
      cases cb with
      | idle => simp [hcb0] at hstep
      | submitted _ _ => simp [hcb0] at hstep
      | recording sets =>
        cases hds0 : lookupAssoc dsId st.descSets with
        | none => simp [hcb0, hds0] at hstep
        | some ds =>
          simp only [hcb0, hds0] at hstep
          split at hstep
          · simp only [Option.some.injEq] at hstep
            subst hstep
            refine
              { nextEpoch_pos := hinv.nextEpoch_pos
              , nodup_resources := hinv.nodup_resources
              , nodup_descSets := hinv.nodup_descSets
              , nodup_cmdBufs := noDupKeys_insertAssoc hinv.nodup_cmdBufs cbId (.recording (dsId :: sets))
              , nodup_fences := hinv.nodup_fences
              , fence_epoch_lt := hinv.fence_epoch_lt
              , submitted_has_unsignaled_fence := ?_
              , submitted_tokens_valid := ?_ }
            · intro cbId' fence sets' hcb'
              have hne : cbId' ≠ cbId := by
                intro heq
                subst heq
                rw [lookupAssoc_insertAssoc_self] at hcb'
                cases hcb'
              rw [lookupAssoc_insertAssoc_ne hne] at hcb'
              exact hinv.submitted_has_unsignaled_fence cbId' fence sets' hcb'
            · intro cbId' fence sets' dsId' hcb' hds_mem
              have hne : cbId' ≠ cbId := by
                intro heq
                subst heq
                rw [lookupAssoc_insertAssoc_self] at hcb'
                cases hcb'
              rw [lookupAssoc_insertAssoc_ne hne] at hcb'
              exact hinv.submitted_tokens_valid cbId' fence sets' dsId' hcb' hds_mem
          · cases hstep
  | submitCmdBuf slot cbId =>
    unfold stepVk at hstep
    cases hf0 : lookupAssoc slot st.fences with
    | none => simp [hf0] at hstep
    | some fstat =>
      cases fstat with
      | unsignaled _ => simp [hf0] at hstep
      | signaled completedEp =>
        cases hcb0 : lookupAssoc cbId st.cmdBufs with
        | none => simp [hf0, hcb0] at hstep
        | some cb =>
          cases cb with
          | idle => simp [hf0, hcb0] at hstep
          | submitted _ _ => simp [hf0, hcb0] at hstep
          | recording sets =>
            simp only [hf0, hcb0] at hstep
            split at hstep
            · rename_i halive
              simp only [Option.some.injEq] at hstep
              subst hstep
              refine
                { nextEpoch_pos := Nat.le_succ_of_le hinv.nextEpoch_pos
                , nodup_resources := hinv.nodup_resources
                , nodup_descSets := hinv.nodup_descSets
                , nodup_cmdBufs := noDupKeys_insertAssoc hinv.nodup_cmdBufs cbId
                    (.submitted { slot := slot, epoch := st.nextEpoch } sets)
                , nodup_fences := noDupKeys_insertAssoc hinv.nodup_fences slot (.unsignaled st.nextEpoch)
                , fence_epoch_lt := ?_
                , submitted_has_unsignaled_fence := ?_
                , submitted_tokens_valid := ?_ }
              · intro s ep hs
                by_cases heq : s = slot
                · subst heq
                  rw [lookupAssoc_insertAssoc_self] at hs
                  injection hs with hEqF
                  injection hEqF with hEqEp
                  subst hEqEp
                  exact Nat.lt_succ_self _
                · rw [lookupAssoc_insertAssoc_ne heq] at hs
                  exact Nat.lt_succ_of_lt (hinv.fence_epoch_lt s ep hs)
              · intro cbId' fence sets' hcb'
                by_cases heq : cbId' = cbId
                · subst heq
                  rw [lookupAssoc_insertAssoc_self] at hcb'
                  injection hcb' with hEqCb
                  injection hEqCb with hEqFence _
                  subst hEqFence
                  exact lookupAssoc_insertAssoc_self slot (.unsignaled st.nextEpoch) st.fences
                · rw [lookupAssoc_insertAssoc_ne heq] at hcb'
                  have hold := hinv.submitted_has_unsignaled_fence cbId' fence sets' hcb'
                  have hneSlot : fence.slot ≠ slot := by
                    intro hseq
                    rw [hseq, hf0] at hold
                    cases hold
                  rw [lookupAssoc_insertAssoc_ne hneSlot]
                  exact hold
              · intro cbId' fence sets' dsId hcb' hds_mem
                by_cases heq : cbId' = cbId
                · subst heq
                  rw [lookupAssoc_insertAssoc_self] at hcb'
                  injection hcb' with hEqCb
                  injection hEqCb with _ hEqSets
                  subst hEqSets
                  have hsets := (allSetsAlive_iff st sets).mp halive dsId hds_mem
                  rcases hsets with ⟨ds, hds_look, htoks⟩
                  refine ⟨ds, hds_look, ?_⟩
                  intro tok htok
                  rcases htoks tok htok with ⟨entry, hentry, hgen, hstat⟩
                  refine ⟨entry, hentry, hgen, ?_⟩
                  rw [hstat]
                  trivial
                · rw [lookupAssoc_insertAssoc_ne heq] at hcb'
                  exact hinv.submitted_tokens_valid cbId' fence sets' dsId hcb' hds_mem
            · cases hstep
  | waitFence slot =>
    unfold stepVk at hstep
    cases hf0 : lookupAssoc slot st.fences with
    | none => simp [hf0] at hstep
    | some fstat =>
      cases fstat with
      | signaled _ => simp [hf0] at hstep
      | unsignaled ep =>
        simp only [hf0, Option.some.injEq] at hstep
        subst hstep
        refine
          { nextEpoch_pos := hinv.nextEpoch_pos
          , nodup_resources := hinv.nodup_resources
          , nodup_descSets := hinv.nodup_descSets
          , nodup_cmdBufs := noDupKeys_resetSlotCmdBufs slot hinv.nodup_cmdBufs
          , nodup_fences := noDupKeys_insertAssoc hinv.nodup_fences slot (.signaled ep)
          , fence_epoch_lt := ?_
          , submitted_has_unsignaled_fence := ?_
          , submitted_tokens_valid := ?_ }
        · intro s ep' hs
          by_cases heq : s = slot
          · subst heq
            rw [lookupAssoc_insertAssoc_self] at hs
            cases hs
          · rw [lookupAssoc_insertAssoc_ne heq] at hs
            exact hinv.fence_epoch_lt s ep' hs
        · intro cbId fence sets hcb
          rw [lookupAssoc_resetSlotCmdBufs] at hcb
          cases hcb0 : lookupAssoc cbId st.cmdBufs with
          | none => simp [hcb0] at hcb
          | some cb =>
            rw [hcb0] at hcb
            cases cb with
            | idle => simp [resetCmdEntry] at hcb
            | recording _ => simp [resetCmdEntry] at hcb
            | submitted fence0 sets0 =>
              simp only [Option.map_some, Option.some.injEq, resetCmdEntry] at hcb
              by_cases hs : fence0.slot = slot
              · have hsb : (fence0.slot == slot) = true := beq_iff_eq.mpr hs
                simp [hsb] at hcb
              · have hsb : (fence0.slot == slot) = false := beq_false_of_ne hs
                simp only [hsb, Bool.false_eq_true, ↓reduceIte, CmdBufEntry.submitted.injEq] at hcb
                rcases hcb with ⟨hfeq, _⟩
                subst hfeq
                rw [lookupAssoc_insertAssoc_ne hs]
                exact hinv.submitted_has_unsignaled_fence cbId fence0 sets0 hcb0
        · intro cbId fence sets dsId hcb hds_mem
          rw [lookupAssoc_resetSlotCmdBufs] at hcb
          cases hcb0 : lookupAssoc cbId st.cmdBufs with
          | none => simp [hcb0] at hcb
          | some cb =>
            rw [hcb0] at hcb
            cases cb with
            | idle => simp [resetCmdEntry] at hcb
            | recording _ => simp [resetCmdEntry] at hcb
            | submitted fence0 sets0 =>
              simp only [Option.map_some, Option.some.injEq, resetCmdEntry] at hcb
              by_cases hs : fence0.slot = slot
              · have hsb : (fence0.slot == slot) = true := beq_iff_eq.mpr hs
                simp [hsb] at hcb
              · have hsb : (fence0.slot == slot) = false := beq_false_of_ne hs
                simp only [hsb, Bool.false_eq_true, ↓reduceIte, CmdBufEntry.submitted.injEq] at hcb
                rcases hcb with ⟨hfeq, hseq⟩
                subst hfeq
                subst hseq
                exact hinv.submitted_tokens_valid cbId fence0 sets0 dsId hcb0 hds_mem
  | requestDestroyRes resId =>
    unfold stepVk at hstep
    cases hr : lookupAssoc resId st.resources with
    | none => simp [hr] at hstep
    | some oldEntry =>
      cases hst : oldEntry.status with
      | pendingDestroy _ => simp [hr, hst] at hstep
      | destroyed => simp [hr, hst] at hstep
      | alive =>
        simp only [hr, hst, Option.some.injEq] at hstep
        subst hstep
        refine
          { nextEpoch_pos := hinv.nextEpoch_pos
          , nodup_resources := noDupKeys_insertAssoc hinv.nodup_resources resId
              { gen := oldEntry.gen, status := .pendingDestroy st.nextEpoch }
          , nodup_descSets := hinv.nodup_descSets
          , nodup_cmdBufs := hinv.nodup_cmdBufs
          , nodup_fences := hinv.nodup_fences
          , fence_epoch_lt := hinv.fence_epoch_lt
          , submitted_has_unsignaled_fence := hinv.submitted_has_unsignaled_fence
          , submitted_tokens_valid := ?_ }
        intro cbId fence sets dsId hcb hds_mem
        rcases hinv.submitted_tokens_valid cbId fence sets dsId hcb hds_mem with ⟨ds, hds_look, htoks⟩
        refine ⟨ds, hds_look, ?_⟩
        intro tok htok
        rcases htoks tok htok with ⟨entry, hentry, hgen, hstat⟩
        by_cases heq : tok.resId = resId
        · rw [heq] at hentry
          rw [hr] at hentry
          injection hentry with hEqEntry
          subst hEqEntry
          refine ⟨{ gen := oldEntry.gen, status := .pendingDestroy st.nextEpoch }, ?_, hgen, ?_⟩
          · rw [heq]
            exact lookupAssoc_insertAssoc_self resId _ st.resources
          · have hf := hinv.submitted_has_unsignaled_fence cbId fence sets hcb
            exact hinv.fence_epoch_lt fence.slot fence.epoch hf
        · exact ⟨entry, by rw [lookupAssoc_insertAssoc_ne heq]; exact hentry, hgen, hstat⟩
  | reclaimRetiredRes resId =>
    unfold stepVk at hstep
    cases hr : lookupAssoc resId st.resources with
    | none => simp [hr] at hstep
    | some oldEntry =>
      cases hst : oldEntry.status with
      | alive => simp [hr, hst] at hstep
      | destroyed => simp [hr, hst] at hstep
      | pendingDestroy wm =>
        simp only [hr, hst] at hstep
        split at hstep
        · rename_i hpri
          simp only [Option.some.injEq] at hstep
          subst hstep
          refine
            { nextEpoch_pos := hinv.nextEpoch_pos
            , nodup_resources := noDupKeys_insertAssoc hinv.nodup_resources resId
                { gen := oldEntry.gen, status := .destroyed }
            , nodup_descSets := hinv.nodup_descSets
            , nodup_cmdBufs := hinv.nodup_cmdBufs
            , nodup_fences := hinv.nodup_fences
            , fence_epoch_lt := hinv.fence_epoch_lt
            , submitted_has_unsignaled_fence := hinv.submitted_has_unsignaled_fence
            , submitted_tokens_valid := ?_ }
          intro cbId fence sets dsId hcb hds_mem
          rcases hinv.submitted_tokens_valid cbId fence sets dsId hcb hds_mem with ⟨ds, hds_look, htoks⟩
          refine ⟨ds, hds_look, ?_⟩
          intro tok htok
          rcases htoks tok htok with ⟨entry, hentry, hgen, hstat⟩
          have hne : tok.resId ≠ resId := by
            intro heq
            rw [heq, hr] at hentry
            injection hentry with hEqEntry
            subst hEqEntry
            rw [hst] at hstat
            have hf := hinv.submitted_has_unsignaled_fence cbId fence sets hcb
            have hge := allPriorFencesSignaled_implies_ge st wm hpri hf
            exact Nat.not_lt.mpr hge hstat
          exact ⟨entry, by rw [lookupAssoc_insertAssoc_ne hne]; exact hentry, hgen, hstat⟩
        · cases hstep

/-- Multi-step preservation of `StateInv` across arbitrary traces. -/
theorem execTrace_preserves_stateInv {st st' : VkState} {ops : List VkOp}
    (hinv : StateInv st) (hexec : execTrace st ops = some st') :
    StateInv st' := by
  induction ops generalizing st with
  | nil =>
    simp only [execTrace, Option.some.injEq] at hexec
    subst hexec
    exact hinv
  | cons op rest ih =>
    simp only [execTrace] at hexec
    cases hstep : stepVk st op with
    | none => simp [hstep] at hexec
    | some st1 =>
      simp only [hstep] at hexec
      exact ih (stepVk_preserves_stateInv hinv hstep) hexec

/-- Auxiliary lemma: `gpuReadTokens` succeeds when every token matches a non-destroyed resource. -/
theorem gpuReadTokens_ok (st : VkState) (cbId : CmdBufId) (tokens : List ResToken)
    (hvalid : ∀ tok, tok ∈ tokens →
      ∃ entry, lookupAssoc tok.resId st.resources = some entry ∧
        entry.gen = tok.gen ∧ entry.status ≠ .destroyed) :
    ∃ n, gpuReadTokens st cbId tokens = .ok n := by
  induction tokens with
  | nil => exact ⟨0, rfl⟩
  | cons tok rest ih =>
    rcases hvalid tok (List.Mem.head _) with ⟨entry, hentry, hgen, hnotd⟩
    have hread : gpuReadToken st cbId tok = .ok 1 := by
      unfold gpuReadToken
      rw [hentry]
      have hne : (entry.gen != tok.gen) = false := by
        simp [hgen]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hst : entry.status with
      | alive => rfl
      | pendingDestroy _ => rfl
      | destroyed => exact False.elim (hnotd hst)
    rcases ih (fun t ht => hvalid t (List.Mem.tail _ ht)) with ⟨m, hm⟩
    exact ⟨1 + m, by simp [gpuReadTokens, hread, hm]⟩

/-- Auxiliary lemma: `gpuExecDescSets` succeeds when every descriptor set and its tokens are valid. -/
theorem gpuExecDescSets_ok (st : VkState) (cbId : CmdBufId) (sets : List DescSetId)
    (hvalid : ∀ dsId, dsId ∈ sets →
      ∃ ds, lookupAssoc dsId st.descSets = some ds ∧
        ∀ tok, tok ∈ ds.bindings →
          ∃ entry, lookupAssoc tok.resId st.resources = some entry ∧
            entry.gen = tok.gen ∧ entry.status ≠ .destroyed) :
    ∃ n, gpuExecDescSets st cbId sets = .ok n := by
  induction sets with
  | nil => exact ⟨0, rfl⟩
  | cons dsId rest ih =>
    rcases hvalid dsId (List.Mem.head _) with ⟨ds, hds_look, htoks⟩
    rcases gpuReadTokens_ok st cbId ds.bindings htoks with ⟨n, hn⟩
    rcases ih (fun d hd => hvalid d (List.Mem.tail _ hd)) with ⟨m, hm⟩
    exact ⟨n + m, by simp [gpuExecDescSets, hds_look, hn, hm]⟩

/-- Auxiliary lemma: `gpuExecCmdBufList` succeeds on any sublist of `st.cmdBufs` under `StateInv`. -/
theorem gpuExecCmdBufList_ok (st : VkState) (hinv : StateInv st)
    (cbs : List (CmdBufId × CmdBufEntry))
    (hsub : ∀ p, p ∈ cbs → p ∈ st.cmdBufs) :
    ∃ n, gpuExecCmdBufList st cbs = .ok n := by
  induction cbs with
  | nil => exact ⟨0, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨cbId, cb⟩
    have htl : ∃ m, gpuExecCmdBufList st tl = .ok m :=
      ih (fun p hp => hsub p (List.Mem.tail _ hp))
    cases cb with
    | idle => exact htl
    | recording _ => exact htl
    | submitted fence sets =>
      have hmem : (cbId, CmdBufEntry.submitted fence sets) ∈ st.cmdBufs :=
        hsub _ (List.Mem.head _)
      have hcb_look : lookupAssoc cbId st.cmdBufs = some (.submitted fence sets) :=
        mem_implies_lookupAssoc hinv.nodup_cmdBufs hmem
      have hsets_valid : ∀ dsId, dsId ∈ sets →
          ∃ ds, lookupAssoc dsId st.descSets = some ds ∧
            ∀ tok, tok ∈ ds.bindings →
              ∃ entry, lookupAssoc tok.resId st.resources = some entry ∧
                entry.gen = tok.gen ∧ entry.status ≠ .destroyed := by
        intro dsId hds_mem
        rcases hinv.submitted_tokens_valid cbId fence sets dsId hcb_look hds_mem with
          ⟨ds, hds_look, htoks⟩
        refine ⟨ds, hds_look, ?_⟩
        intro tok htok
        rcases htoks tok htok with ⟨entry, hentry, hgen, hstat⟩
        refine ⟨entry, hentry, hgen, ?_⟩
        intro hdest
        rw [hdest] at hstat
        exact hstat
      rcases gpuExecDescSets_ok st cbId sets hsets_valid with ⟨n, hn⟩
      rcases htl with ⟨m, hm⟩
      exact ⟨n + m, by simp [gpuExecCmdBufList, hn, hm]⟩

/-- Core Soundness Theorem: under `StateInv st`, GPU execution of all submitted command
    buffers NEVER faults (zero use-after-free, zero generation mismatch, zero missing set). -/
theorem stateInv_implies_gpu_zero_uaf (st : VkState) (hinv : StateInv st) :
    ∃ n, gpuExecuteAllSubmitted st = .ok n :=
  gpuExecCmdBufList_ok st hinv st.cmdBufs (fun _ hp => hp)

/-- End-to-End Trace Soundness Theorem: any valid Vulkan trace from `VkState.empty`
    maintains `StateInv` and guarantees fault-free GPU execution across all swapchain
    fence boundaries. -/
theorem vroom_vulkan_trace_zero_uaf (ops : List VkOp) (st' : VkState)
    (hexec : execTrace VkState.empty ops = some st') :
    StateInv st' ∧ (∃ n, gpuExecuteAllSubmitted st' = .ok n) := by
  have hinv := execTrace_preserves_stateInv stateInv_empty hexec
  exact ⟨hinv, stateInv_implies_gpu_zero_uaf st' hinv⟩

/-- Generational ABA Isolation Theorem: after reallocating a destroyed resource slot,
    the new generation strictly exceeds the old generation, and any stale token from
    the old generation is rejected by `tokenAlive`. -/
theorem reallocRes_rejects_stale_gen_token {st st' : VkState} {resId : ResId} {oldGen : Gen}
    (hdestroyed : lookupAssoc resId st.resources = some { gen := oldGen, status := .destroyed })
    (hstep : stepVk st (.reallocRes resId) = some st') :
    lookupAssoc resId st'.resources = some { gen := oldGen + 1, status := .alive } ∧
    tokenAlive st' { resId := resId, gen := oldGen } = false ∧
    tokenAlive st' { resId := resId, gen := oldGen + 1 } = true := by
  unfold stepVk at hstep
  simp only [hdestroyed, Option.some.injEq] at hstep
  subst hstep
  have hlook : lookupAssoc resId
      (insertAssoc resId { gen := oldGen + 1, status := .alive } st.resources) =
      some { gen := oldGen + 1, status := .alive } :=
    lookupAssoc_insertAssoc_self resId _ st.resources
  refine ⟨hlook, ?_, ?_⟩
  · unfold tokenAlive
    rw [hlook]
    have hne : (oldGen + 1 == oldGen) = false := beq_false_of_ne (Nat.succ_ne_self oldGen)
    simp [hne]
  · unfold tokenAlive
    rw [hlook]
    simp

/-- Reclamation Liveness Theorem: once every swapchain frame fence is `.signaled`,
    `allPriorFencesSignaled` holds for every watermark and every `.pendingDestroy`
    resource can be reclaimed cleanly with zero leaks. -/
theorem all_fences_signaled_enables_reclaim (st : VkState) (resId : ResId)
    (g : Gen) (wm : Epoch)
    (hpend : lookupAssoc resId st.resources = some { gen := g, status := .pendingDestroy wm })
    (hallSig : ∀ s f, (s, f) ∈ st.fences → ∃ ep, f = .signaled ep) :
    ∃ st', stepVk st (.reclaimRetiredRes resId) = some st' ∧
      lookupAssoc resId st'.resources = some { gen := g, status := .destroyed } := by
  have hpri : allPriorFencesSignaled st wm = true := by
    unfold allPriorFencesSignaled
    rw [List.all_eq_true]
    intro p hp
    rcases p with ⟨s, f⟩
    rcases hallSig s f hp with ⟨ep, hfeq⟩
    subst hfeq
    rfl
  refine ⟨{ st with resources := insertAssoc resId { gen := g, status := .destroyed } st.resources }, ?_, ?_⟩
  · unfold stepVk
    simp [hpend, hpri]
  · exact lookupAssoc_insertAssoc_self resId _ st.resources

/-- Descriptor-Set Pinning Theorem: while any `.submitted` command buffer binds `dsId`,
    `updateDescSet dsId tokens` is rejected (`= none`), preventing in-flight mutation. -/
theorem submitted_pins_descSet_immutable (st : VkState)
    (cbId : CmdBufId) (fence : FenceToken) (sets : List DescSetId) (dsId : DescSetId)
    (tokens : List ResToken)
    (hcb : lookupAssoc cbId st.cmdBufs = some (.submitted fence sets))
    (hmem : dsId ∈ sets) :
    stepVk st (.updateDescSet dsId tokens) = none := by
  have hcb_mem : (cbId, CmdBufEntry.submitted fence sets) ∈ st.cmdBufs := lookupAssoc_mem hcb
  have hinflight : descSetInFlight st dsId = true := by
    unfold descSetInFlight
    rw [List.any_eq_true]
    refine ⟨(cbId, CmdBufEntry.submitted fence sets), hcb_mem, ?_⟩
    simp [hmem]
  cases hds : lookupAssoc dsId st.descSets with
  | none => simp [stepVk, hds]
  | some _ => simp [stepVk, hds, hinflight]

/-! ## Section 5: Positive Multi-Frame Witness & Negative-Control Counterexamples -/

/-- Unchecked immediate destroy (omits `allPriorFencesSignaled` fence-watermark check),
    used solely to construct negative-control counterexample CE1. -/
def stepUnsafeImmediateDestroy (st : VkState) (resId : ResId) : Option VkState :=
  match lookupAssoc resId st.resources with
  | some entry =>
    some { st with resources := insertAssoc resId { gen := entry.gen, status := .destroyed } st.resources }
  | none => none

/-- Unchecked descriptor-set update (omits `descSetInFlight` and `allTokensAlive` guards),
    used solely to construct negative-control counterexamples CE2 and CE4. -/
def stepUnsafeUpdateDescSet (st : VkState) (dsId : DescSetId) (tokens : List ResToken) :
    Option VkState :=
  match lookupAssoc dsId st.descSets with
  | some _ =>
    some { st with descSets := insertAssoc dsId { bindings := tokens } st.descSets }
  | none => none

/-- Positive End-to-End Witness (Pipelined 2-Frame-in-Flight Swapchain):
    - Frame 0 (`slot 0`, epoch 1) binds `res 0` (gen 1) via `ds 0` and submits `cb 0`.
    - While Frame 0 is STILL in flight, CPU retires `res 0` (`pendingDestroy 2`), allocates
      `res 1` (gen 1), binds it via `ds 1`, and submits Frame 1 (`slot 1`, epoch 2).
    - Reclaiming `res 0` BEFORE `waitFence 0` is rejected (`= none`).
    - After `waitFence 0`, reclaiming `res 0` SUCCEEDS EVEN WHILE Frame 1 (`slot 1`) is
      still in flight, and GPU execution remains fault-free throughout!
    - Finally, `reallocRes 0` advances `res 0` to gen 2. -/
theorem witness_pipelined_two_frames_in_flight_sound :
    let prefixOps : List VkOp :=
      [ .initSlot 0
      , .initSlot 1
      , .allocRes 0
      , .createDescSet 0
      , .updateDescSet 0 [{ resId := 0, gen := 1 }]
      , .beginCmdBuf 0
      , .bindDescSet 0 0
      , .submitCmdBuf 0 0
      , .requestDestroyRes 0
      , .allocRes 1
      , .createDescSet 1
      , .updateDescSet 1 [{ resId := 1, gen := 1 }]
      , .beginCmdBuf 1
      , .bindDescSet 1 1
      , .submitCmdBuf 1 1 ]
    let stMid := execTrace VkState.empty prefixOps
    let prematureReclaim := stMid.bind (fun s => stepVk s (.reclaimRetiredRes 0))
    let midGpu := stMid.map gpuExecuteAllSubmitted
    let afterWait0 := stMid.bind (fun s => execTrace s [.waitFence 0, .reclaimRetiredRes 0])
    let afterWait0Gpu := afterWait0.map gpuExecuteAllSubmitted
    let afterRealloc := afterWait0.bind (fun s => stepVk s (.reallocRes 0))
    let finalGen := afterRealloc.bind (fun s => (lookupAssoc 0 s.resources).map ResEntry.gen)
    stMid.isSome = true ∧
    prematureReclaim = none ∧
    midGpu = some (.ok 2) ∧
    afterWait0.isSome = true ∧
    afterWait0Gpu = some (.ok 1) ∧
    finalGen = some 2 := by decide

/-- CE1 (Fence-Watermark Reclamation Guard):
    Reclaiming a retired resource while a frame submitted prior to its retirement watermark
    is still unsignaled is rejected by `stepVk`; bypassing the watermark guard with
    `stepUnsafeImmediateDestroy` immediately triggers `GpuFault.useAfterFree`. -/
theorem ce1_immediate_destroy_causes_gpu_use_after_free :
    let setup : List VkOp :=
      [ .initSlot 0
      , .allocRes 0
      , .createDescSet 0
      , .updateDescSet 0 [{ resId := 0, gen := 1 }]
      , .beginCmdBuf 0
      , .bindDescSet 0 0
      , .submitCmdBuf 0 0
      , .requestDestroyRes 0 ]
    let st := execTrace VkState.empty setup
    let safeReclaim := st.bind (fun s => stepVk s (.reclaimRetiredRes 0))
    let unsafeGpu := (st.bind (fun s => stepUnsafeImmediateDestroy s 0)).map gpuExecuteAllSubmitted
    st.isSome = true ∧
    safeReclaim = none ∧
    unsafeGpu = some (.fault (.useAfterFree 0 { resId := 0, gen := 1 })) := by decide

/-- CE2 (In-Flight Descriptor-Set Pinning Guard):
    Updating a descriptor set while it is bound to a submitted in-flight command buffer is
    rejected by `stepVk`; bypassing `descSetInFlight` with `stepUnsafeUpdateDescSet` allows
    pointing the in-flight command buffer at a destroyed resource, triggering
    `GpuFault.useAfterFree`. -/
theorem ce2_mutating_in_flight_descSet_causes_gpu_fault :
    let setup : List VkOp :=
      [ .initSlot 0
      , .allocRes 0
      , .allocRes 1
      , .requestDestroyRes 1
      , .reclaimRetiredRes 1
      , .createDescSet 0
      , .updateDescSet 0 [{ resId := 0, gen := 1 }]
      , .beginCmdBuf 0
      , .bindDescSet 0 0
      , .submitCmdBuf 0 0 ]
    let st := execTrace VkState.empty setup
    let safeUpdate := st.bind (fun s => stepVk s (.updateDescSet 0 [{ resId := 1, gen := 1 }]))
    let unsafeGpu :=
      (st.bind (fun s => stepUnsafeUpdateDescSet s 0 [{ resId := 1, gen := 1 }])).map
        gpuExecuteAllSubmitted
    st.isSome = true ∧
    safeUpdate = none ∧
    unsafeGpu = some (.fault (.useAfterFree 0 { resId := 1, gen := 1 })) := by decide

/-- CE3 (Affine Frame-Fence Ownership Guard):
    Submitting a second command buffer to a swapchain frame slot whose fence is still
    `.unsignaled` (without first calling `waitFence`) is rejected by `stepVk`. -/
theorem ce3_double_submit_without_waitFence_rejected :
    let setup : List VkOp :=
      [ .initSlot 0
      , .allocRes 0
      , .createDescSet 0
      , .updateDescSet 0 [{ resId := 0, gen := 1 }]
      , .beginCmdBuf 0
      , .bindDescSet 0 0
      , .submitCmdBuf 0 0
      , .beginCmdBuf 1
      , .bindDescSet 1 0 ]
    let st := execTrace VkState.empty setup
    let doubleSubmit := st.bind (fun s => stepVk s (.submitCmdBuf 0 1))
    st.isSome = true ∧
    doubleSubmit = none := by decide

/-- CE4 (Generational ABA Protection Guard):
    After `res 0` (gen 1) is retired, reclaimed, and reallocated (now gen 2), attempting to
    bind the stale token `{ resId := 0, gen := 1 }` into a descriptor set is rejected by
    `stepVk`; forcing the stale token into an in-flight descriptor set via
    `stepUnsafeUpdateDescSet` triggers `GpuFault.generationMismatch`. -/
theorem ce4_stale_generation_token_aba_caught :
    let setup : List VkOp :=
      [ .initSlot 0
      , .allocRes 0
      , .requestDestroyRes 0
      , .reclaimRetiredRes 0
      , .reallocRes 0
      , .createDescSet 0
      , .updateDescSet 0 [{ resId := 0, gen := 2 }]
      , .beginCmdBuf 0
      , .bindDescSet 0 0
      , .submitCmdBuf 0 0 ]
    let st := execTrace VkState.empty setup
    let safeStaleUpdate := st.bind (fun s => stepVk s (.updateDescSet 0 [{ resId := 0, gen := 1 }]))
    let unsafeStaleGpu :=
      (st.bind (fun s => stepUnsafeUpdateDescSet s 0 [{ resId := 0, gen := 1 }])).map
        gpuExecuteAllSubmitted
    st.isSome = true ∧
    safeStaleUpdate = none ∧
    unsafeStaleGpu = some (.fault (.generationMismatch 0 { resId := 0, gen := 1 } 2)) := by decide

end ZedVerify.VroomVulkanDescriptorSetLifetimeSound
