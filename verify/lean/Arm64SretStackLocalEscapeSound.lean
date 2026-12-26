/-
  Wave 85 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Arm64SretStackLocalEscapeSound.lean

  ARM64 Tier-3 `sret` Stack-Local Allocation Zero-Alias Escape Soundness
  and AAPCS64 `x8` ABI Preservation:
  Formalizes `zed/backend/arm64_full/arm64_bitops_and_sret_lower.zed` and
  `zed/backend/abi/spec.zed` (AAPCS64 indirect result register `x8`), proving:
    1. Fail-closed AAPCS64 `sret` slot planning (`size_bytes > 16`, 16-byte stack
       alignment, `IMM12`/`UOFF` encoding bounds, word-count containment inside
       the 16-byte-aligned allocation).
    2. AAPCS64 ABI preservation across `SUB SP` / `ADD X8, SP, #off` / `BLR` /
       `LDP`+`LDR` reload / `ADD SP`:
         - `SP` remains 16-byte aligned at the `BLR` call boundary and is
           restored identically after the call.
         - `ADD X8, SP, #off` leaves all 8 AAPCS64 integer argument registers
           `x0..x7`, all callee-saved registers `x19..x30`, and the indirect
           call target `targetReg` (`≠ x8`) untouched.
         - Caller reload uses `SP + sretSpOff` rather than `x8`, so it remains
           exact even when an AAPCS64-compliant callee clobbers `x8` after
           completing its writeback.
         - `LDP` pair fusion never emits `UNPREDICTABLE` `LDP Xt, Xt, [Xn, #off]`.
    3. Zero-alias stack-local non-interference: when the planned `sret` stack
       slot is disjoint from every other live stack-local slot in the caller
       frame, callee writeback through `x8` and caller reload preserve every
       byte/word of all disjoint caller locals.
    4. Escape soundness & zero-overhead equivalence: under the fail-closed
       Tier-3 gate (`E1` callee direct return, `E0` frame-local caller use,
       zero-alias ownership), the lowered ARM64 `sret` sequence produces the
       exact return words of the reference heap-boxed return machine with
       ZERO heap allocations, ZERO RC operations, and ZERO dangling stack
       escapes.
    5. Constructive positive end-to-end witness and 6 concrete negative-control
       counterexample/refutation theorems proving that weakening any guard
       (`targetReg ≠ x8`, `SP`-relative reload vs clobbered `x8`, slot
       disjointness, `E0` non-escape, `> 16B` & 16B-alignment checks, or
       `LDP` distinct-destination guard) is rejected or breaks soundness.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64SretStackLocalEscapeSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Arm64SretStackLocalEscapeSound.lean
-/

namespace ZedVerify.Arm64SretStackLocalEscapeSound

/-! ## Section 0: Architectural Constants & Self-Contained Helpers -/

/-- Decidable equality for `Except` (standalone `Init` only). -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 =>
      if h : e1 = e2 then isTrue (by rw [h])
      else isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a1, .ok a2 =>
      if h : a1 = a2 then isTrue (by rw [h])
      else isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- AAPCS64 indirect result location register (`x8`). -/
def REG_X8 : Nat := 8

/-- ARM64 platform register (`x18`, reserved on Darwin/Windows). -/
def REG_X18 : Nat := 18

/-- ARM64 frame pointer (`x29`), link register (`x30`), stack pointer (`sp = 31`). -/
def REG_FP : Nat := 29
def REG_LR : Nat := 30
def REG_SP : Nat := 31

/-- AAPCS64 architectural alignment and immediate encoding limits
    (matching `zed/backend/arm64_full/arm64_bitops_and_sret_lower.zed`). -/
def STACK_ALIGN : Nat := 16
def WORD_BYTES : Nat := 8
def SRET_MIN_BYTES : Nat := 17
def IMM12_MAX : Nat := 4095
def UOFF_MAX_BYTES : Nat := 32760
def STP_OFF_MAX_BYTES : Nat := 504

/-- Valid general-purpose register `x0..x30` (excludes `sp/xzr = 31`). -/
def okGpr30 (r : Nat) : Bool := r < 31

/-- AAPCS64 integer argument registers `x0..x7` (strictly disjoint from `x8`). -/
def isAapcsArgReg (r : Nat) : Bool := r ≤ 7

/-- AAPCS64 callee-saved registers `x19..x28`, `x29 (fp)`, `x30 (lr)`. -/
def isAapcsCalleeSaved (r : Nat) : Bool := 19 ≤ r && r ≤ 30

/-- Rounds `n` up to the nearest 16-byte AAPCS64 stack alignment multiple. -/
def arm64Align16 (n : Nat) : Nat :=
  if n == 0 then 0 else ((n + 15) / 16) * 16

theorem arm64Align16_mod16 (n : Nat) : arm64Align16 n % 16 = 0 := by
  unfold arm64Align16
  by_cases h : n == 0
  · simp [h]
  · simp [h]

theorem arm64Align16_ge (n : Nat) : n ≤ arm64Align16 n := by
  unfold arm64Align16
  by_cases h : n == 0
  · have hn : n = 0 := beq_iff_eq.mp h
    subst hn
    simp
  · simp [h]
    omega

theorem arm64Align16_lt_add16 {n : Nat} (hn : n > 0) : arm64Align16 n < n + 16 := by
  unfold arm64Align16
  have hne : (n == 0) = false := by
    cases n with
    | zero => omega
    | succ k => rfl
  simp [hne]
  omega

theorem arm64Align16_wordBytes_le (n : Nat) : ((n + 7) / 8) * 8 ≤ arm64Align16 n := by
  unfold arm64Align16
  by_cases h : n == 0
  · have hn : n = 0 := beq_iff_eq.mp h
    subst hn
    simp
  · simp [h]
    omega

theorem aapcsArgReg_ne_x8 {r : Nat} (h : isAapcsArgReg r = true) : r ≠ REG_X8 := by
  unfold isAapcsArgReg REG_X8 at *
  simp only [decide_eq_true_eq] at h
  omega

theorem aapcsCalleeSaved_ne_x8 {r : Nat} (h : isAapcsCalleeSaved r = true) : r ≠ REG_X8 := by
  unfold isAapcsCalleeSaved REG_X8 at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Total 0-indexed list lookup. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Decidable pairwise-distinct predicate on a list of register numbers. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

theorem not_mem_of_contains_false {x : Nat} {xs : List Nat}
    (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have ht : xs.contains x = true := List.contains_iff_mem.mpr hmem
  rw [h] at ht
  cases ht

theorem allDistinct_cons {x : Nat} {xs : List Nat}
    (h : allDistinct (x :: xs) = true) : x ∉ xs ∧ allDistinct xs = true := by
  unfold allDistinct at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨not_mem_of_contains_false h.1, h.2⟩

theorem allDistinct_tail {x : Nat} {xs : List Nat}
    (h : allDistinct (x :: xs) = true) : allDistinct xs = true :=
  (allDistinct_cons h).2

theorem mem_of_listGet? {α : Type} :
    ∀ {xs : List α} {i : Nat} {v : α}, listGet? xs i = some v → v ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, _, h => by
      cases h
      exact List.Mem.head _
  | _ :: xs, i + 1, _, h => List.Mem.tail _ (mem_of_listGet? h)

theorem listGet?_lt_length {α : Type} :
    ∀ {xs : List α} {i : Nat} {v : α}, listGet? xs i = some v → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, _, h => Nat.succ_lt_succ (listGet?_lt_length h)

theorem listGet?_ne_of_allDistinct :
    ∀ {xs : List Nat} {i j vi vj : Nat},
      allDistinct xs = true →
      listGet? xs i = some vi →
      listGet? xs j = some vj →
      i ≠ j →
      vi ≠ vj
  | [], _, _, _, _, _, hi, _, _ => by cases hi
  | x :: xs, 0, 0, _, _, _, _, _, hne => absurd rfl hne
  | x :: xs, 0, j + 1, vi, vj, hd, hi, hj, _ => by
      cases hi
      have ⟨hnotmem, _⟩ := allDistinct_cons hd
      have hmem : vj ∈ xs := mem_of_listGet? hj
      intro heq
      subst heq
      exact hnotmem hmem
  | x :: xs, i + 1, 0, vi, vj, hd, hi, hj, _ => by
      cases hj
      have ⟨hnotmem, _⟩ := allDistinct_cons hd
      have hmem : vi ∈ xs := mem_of_listGet? hi
      intro heq
      subst heq
      exact hnotmem hmem
  | _ :: xs, i + 1, j + 1, vi, vj, hd, hi, hj, hne =>
      listGet?_ne_of_allDistinct (allDistinct_tail hd) hi hj (fun h => hne (congrArg Nat.succ h))

/-! ## Section 1: AAPCS64 `x8` Indirect `sret` Slot Planner & Register Validator -/

/-- Fail-closed error reasons for ARM64 Tier-3 `sret` lowering and escape/alias checking. -/
inductive Arm64SretErr where
  | invalidReg
  | invalidSize
  | misalignedOffset
  | offsetOutOfRange
  | sretTooSmall
  | sretAliasedX8
  | escapesFrame
  | aliasedSretSlot
  | unalignedSp
  deriving DecidableEq, Repr

/-- Planned AAPCS64 `x8` caller-owned indirect `sret` stack slot. -/
structure Arm64SretPlan where
  slotBytes    : Nat
  alignedBytes : Nat
  sretSpOff    : Nat
  wordCount    : Nat
  usesX8       : Bool
  deriving DecidableEq, Repr

/-- Plans an AAPCS64 `x8` caller-owned indirect `sret` stack slot
    (`sizeBytes > 16`, 16-byte aligned offset, `IMM12` / `UOFF` in range). -/
def planSretSlot (sizeBytes sretSpOff : Nat) : Except Arm64SretErr Arm64SretPlan :=
  if sizeBytes == 0 then
    .error .invalidSize
  else if sizeBytes < SRET_MIN_BYTES then
    .error .sretTooSmall
  else if sretSpOff % STACK_ALIGN != 0 then
    .error .misalignedOffset
  else if sretSpOff > IMM12_MAX || sretSpOff + arm64Align16 sizeBytes > UOFF_MAX_BYTES then
    .error .offsetOutOfRange
  else
    .ok {
      slotBytes    := sizeBytes
      alignedBytes := arm64Align16 sizeBytes
      sretSpOff    := sretSpOff
      wordCount    := (sizeBytes + WORD_BYTES - 1) / WORD_BYTES
      usesX8       := true
    }

/-- Validates that every register in `regs` is a valid GPR (`x0..x30`) and does not
    alias `x8`, and that `regs.length ≤ maxWords`. -/
def checkSretRegsLoop : List Nat → Except Arm64SretErr Unit
  | [] => .ok ()
  | r :: rs =>
      if !okGpr30 r then .error .invalidReg
      else if r == REG_X8 then .error .sretAliasedX8
      else checkSretRegsLoop rs

def checkSretRegs (regs : List Nat) (maxWords : Nat) : Except Arm64SretErr Unit :=
  if regs.length > maxWords then .error .invalidSize
  else checkSretRegsLoop regs

theorem planSretSlot_sound {sizeBytes sretSpOff : Nat} {plan : Arm64SretPlan}
    (h : planSretSlot sizeBytes sretSpOff = .ok plan) :
    plan.slotBytes = sizeBytes ∧
    plan.slotBytes ≥ SRET_MIN_BYTES ∧
    plan.alignedBytes = arm64Align16 sizeBytes ∧
    plan.alignedBytes % STACK_ALIGN = 0 ∧
    plan.slotBytes ≤ plan.alignedBytes ∧
    plan.sretSpOff = sretSpOff ∧
    plan.sretSpOff % STACK_ALIGN = 0 ∧
    plan.sretSpOff ≤ IMM12_MAX ∧
    plan.sretSpOff + plan.alignedBytes ≤ UOFF_MAX_BYTES ∧
    plan.wordCount * WORD_BYTES ≤ plan.alignedBytes ∧
    plan.usesX8 = true := by
  unfold planSretSlot at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          rename_i hne0 hnotlt hmod hrange
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hrange
          have hmod0 : sretSpOff % STACK_ALIGN = 0 := by
            simp only [bne_iff_ne, ne_eq] at hmod
            omega
          dsimp only
          refine ⟨rfl, by omega, rfl, arm64Align16_mod16 sizeBytes,
                  arm64Align16_ge sizeBytes, rfl, hmod0, by omega, by omega, ?_, rfl⟩
          exact arm64Align16_wordBytes_le sizeBytes

theorem checkSretRegsLoop_sound :
    ∀ {regs : List Nat},
      checkSretRegsLoop regs = .ok () →
      ∀ r, r ∈ regs → r < 31 ∧ r ≠ REG_X8
  | [], _, _, hmem => by cases hmem
  | x :: xs, h, r, hmem => by
      unfold checkSretRegsLoop at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hok hne8
          cases hmem with
          | head =>
              have hlt : x < 31 := by
                unfold okGpr30 at hok
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hok
                omega
              have hne : x ≠ REG_X8 := by
                simp only [beq_iff_eq] at hne8
                exact hne8
              exact ⟨hlt, hne⟩
          | tail _ htail =>
              exact checkSretRegsLoop_sound h r htail

theorem checkSretRegs_sound {regs : List Nat} {maxWords : Nat}
    (h : checkSretRegs regs maxWords = .ok ()) :
    regs.length ≤ maxWords ∧ ∀ r, r ∈ regs → r < 31 ∧ r ≠ REG_X8 := by
  unfold checkSretRegs at h
  split at h
  · cases h
  · rename_i hle
    exact ⟨by omega, checkSretRegsLoop_sound h⟩

/-! ## Section 2: Escape Lattice, Zero-Alias Ownership & Stack-Slot Disjointness -/

/-- Escape classification for callee/caller aggregate values. -/
inductive EscapeClass where
  | e0FrameLocal     -- never leaves the owning stack frame
  | e1DirectReturn   -- returned directly via caller-owned `sret` slot
  | e2HeapStore      -- address stored into heap object or global
  | e3ClosureCapture -- address captured by escaping closure
  | e4UnknownCall    -- address passed to opaque/escaping call
  deriving DecidableEq, Repr

/-- Aliasing classification for the caller-owned `sret` stack slot. -/
inductive SretAliasClass where
  | zeroAliasOwned    -- unique caller-owned stack slot, no alias with args or locals
  | mayAliasArg       -- may alias an incoming pointer parameter
  | mayAliasFrameSlot -- may overlap another live stack slot in caller frame
  deriving DecidableEq, Repr

/-- Half-open stack byte interval `[baseOff, baseOff + byteSize)` relative to `SP`. -/
structure StackSlotRange where
  baseOff  : Nat
  byteSize : Nat
  deriving DecidableEq, Repr

/-- Two stack slots are byte-disjoint iff one ends at or before the other begins. -/
def slotsDisjoint (a b : StackSlotRange) : Bool :=
  a.baseOff + a.byteSize ≤ b.baseOff || b.baseOff + b.byteSize ≤ a.baseOff

/-- Checks that `sretSlot` is disjoint from every live local slot in `liveSlots`. -/
def disjointFromAll (sretSlot : StackSlotRange) : List StackSlotRange → Bool
  | [] => true
  | s :: rest => slotsDisjoint sretSlot s && disjointFromAll sretSlot rest

theorem slotsDisjoint_symm (a b : StackSlotRange) :
    slotsDisjoint a b = slotsDisjoint b a := by
  unfold slotsDisjoint
  exact Bool.or_comm _ _

/-- Concrete byte-address non-overlap: if `slotsDisjoint a b = true`, no address `addr`
    lies inside both `[sp + a.baseOff, sp + a.baseOff + a.byteSize)` and
    `[sp + b.baseOff, sp + b.baseOff + b.byteSize)`. -/
theorem slotsDisjoint_no_addr_overlap {a b : StackSlotRange} {sp addr : Nat}
    (hdisj : slotsDisjoint a b = true)
    (ha : sp + a.baseOff ≤ addr ∧ addr < sp + a.baseOff + a.byteSize)
    (hb : sp + b.baseOff ≤ addr ∧ addr < sp + b.baseOff + b.byteSize) :
    False := by
  unfold slotsDisjoint at hdisj
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
  omega

theorem disjointFromAll_mem {sretSlot : StackSlotRange} :
    ∀ {liveSlots : List StackSlotRange},
      disjointFromAll sretSlot liveSlots = true →
      ∀ s, s ∈ liveSlots → slotsDisjoint sretSlot s = true
  | [], _, _, hmem => by cases hmem
  | x :: xs, h, s, hmem => by
      unfold disjointFromAll at h
      simp only [Bool.and_eq_true] at h
      cases hmem with
      | head => exact h.1
      | tail _ htail => exact disjointFromAll_mem h.2 s htail

/-- Full Tier-3 ARM64 `sret` stack-local allocation request metadata. -/
structure Tier3Arm64SretSpec where
  sizeBytes       : Nat
  sretSpOff       : Nat
  targetReg       : Nat
  dstRegs         : List Nat
  allocateSlot    : Bool
  calleeEscape    : EscapeClass
  callerEscape    : EscapeClass
  aliasClass      : SretAliasClass
  callerLiveSlots : List StackSlotRange
  deriving DecidableEq, Repr

/-- Fail-closed Tier-3 ARM64 `sret` eligibility & ABI gate. -/
def checkTier3Arm64SretGate (spec : Tier3Arm64SretSpec) : Except Arm64SretErr Arm64SretPlan :=
  if !okGpr30 spec.targetReg then
    .error .invalidReg
  else if spec.targetReg == REG_X8 then
    .error .sretAliasedX8
  else if spec.calleeEscape != .e1DirectReturn || spec.callerEscape != .e0FrameLocal then
    .error .escapesFrame
  else if spec.aliasClass != .zeroAliasOwned then
    .error .aliasedSretSlot
  else
    match planSretSlot spec.sizeBytes spec.sretSpOff with
    | .error e => .error e
    | .ok plan =>
        let sretRange : StackSlotRange :=
          { baseOff := plan.sretSpOff, byteSize := plan.alignedBytes }
        if !disjointFromAll sretRange spec.callerLiveSlots then
          .error .aliasedSretSlot
        else
          match checkSretRegs spec.dstRegs plan.wordCount with
          | .error e => .error e
          | .ok () => .ok plan

theorem checkTier3Arm64SretGate_sound {spec : Tier3Arm64SretSpec} {plan : Arm64SretPlan}
    (h : checkTier3Arm64SretGate spec = .ok plan) :
    spec.targetReg < 31 ∧
    spec.targetReg ≠ REG_X8 ∧
    spec.calleeEscape = .e1DirectReturn ∧
    spec.callerEscape = .e0FrameLocal ∧
    spec.aliasClass = .zeroAliasOwned ∧
    planSretSlot spec.sizeBytes spec.sretSpOff = .ok plan ∧
    disjointFromAll { baseOff := plan.sretSpOff, byteSize := plan.alignedBytes }
      spec.callerLiveSlots = true ∧
    checkSretRegs spec.dstRegs plan.wordCount = .ok () := by
  unfold checkTier3Arm64SretGate at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hokT hne8 hesc halias
          cases hplan : planSretSlot spec.sizeBytes spec.sretSpOff with
          | error e => rw [hplan] at h; cases h
          | ok p =>
              rw [hplan] at h
              simp only at h
              split at h
              · cases h
              · rename_i hdisj
                cases hregs : checkSretRegs spec.dstRegs p.wordCount with
                | error e => rw [hregs] at h; cases h
                | ok u =>
                    rw [hregs] at h
                    cases h
                    have htlt : spec.targetReg < 31 := by
                      unfold okGpr30 at hokT
                      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hokT
                      omega
                    have htne : spec.targetReg ≠ REG_X8 := by
                      simp only [beq_iff_eq] at hne8
                      exact hne8
                    have hesc1 : spec.calleeEscape = .e1DirectReturn := by
                      cases hce : spec.calleeEscape <;> simp [hce] at hesc
                      rfl
                    have hesc2 : spec.callerEscape = .e0FrameLocal := by
                      cases hce : spec.callerEscape <;> simp [hce] at hesc
                      rfl
                    have halias' : spec.aliasClass = .zeroAliasOwned := by
                      cases ha : spec.aliasClass <;> simp [ha] at halias
                      rfl
                    have hdisj' : disjointFromAll { baseOff := plan.sretSpOff, byteSize := plan.alignedBytes }
                        spec.callerLiveSlots = true := by
                      cases hd : disjointFromAll { baseOff := plan.sretSpOff, byteSize := plan.alignedBytes }
                        spec.callerLiveSlots <;> simp [hd] at hdisj ⊢
                    exact ⟨htlt, htne, hesc1, hesc2, halias', rfl, hdisj', hregs⟩

/-! ## Section 3: Concrete ARM64 Machine State, Transfer Lowering & Operational Semantics -/

/-- Concrete ARM64 architectural state tracking GPRs (`x0..x30`), `SP`,
    byte-addressed 64-bit word memory, heap allocation counter, Perceus RC
    operation counter, and escaped-address log. -/
structure Arm64State where
  regs         : Nat → Nat
  sp           : Nat
  mem          : Nat → Nat
  heapAllocs   : Nat
  rcOps        : Nat
  escapedAddrs : List Nat

/-- Update register `r` in `Arm64State` (no-op if `r = 31`, since `XZR` discards writes). -/
def setReg (st : Arm64State) (r v : Nat) : Arm64State :=
  if r < 31 then { st with regs := fun k => if k == r then v else st.regs k } else st

/-- Read base address from `rn`: `SP` when `rn == REG_SP`, otherwise `regs rn`. -/
def readBase (st : Arm64State) (rn : Nat) : Nat :=
  if rn == REG_SP then st.sp else st.regs rn

/-- Store a 64-bit word at byte address `addr`. -/
def storeWord (st : Arm64State) (addr v : Nat) : Arm64State :=
  { st with mem := fun a => if a == addr then v else st.mem a }

theorem setReg_same {st : Arm64State} {r v : Nat} (hr : r < 31) :
    (setReg st r v).regs r = v := by
  unfold setReg
  simp [hr]

theorem setReg_other {st : Arm64State} {r k v : Nat} (hne : k ≠ r) :
    (setReg st r v).regs k = st.regs k := by
  unfold setReg
  split
  · simp [beq_iff_eq, hne]
  · rfl

theorem setReg_sp (st : Arm64State) (r v : Nat) : (setReg st r v).sp = st.sp := by
  unfold setReg; split <;> rfl

theorem setReg_mem (st : Arm64State) (r v : Nat) : (setReg st r v).mem = st.mem := by
  unfold setReg; split <;> rfl

theorem setReg_heapAllocs (st : Arm64State) (r v : Nat) :
    (setReg st r v).heapAllocs = st.heapAllocs := by
  unfold setReg; split <;> rfl

theorem setReg_rcOps (st : Arm64State) (r v : Nat) :
    (setReg st r v).rcOps = st.rcOps := by
  unfold setReg; split <;> rfl

theorem setReg_escapedAddrs (st : Arm64State) (r v : Nat) :
    (setReg st r v).escapedAddrs = st.escapedAddrs := by
  unfold setReg; split <;> rfl

theorem storeWord_same (st : Arm64State) (addr v : Nat) :
    (storeWord st addr v).mem addr = v := by
  unfold storeWord
  simp

theorem storeWord_other {st : Arm64State} {addr a v : Nat} (hne : a ≠ addr) :
    (storeWord st addr v).mem a = st.mem a := by
  unfold storeWord
  simp [hne]

/-- Concrete ARM64 instruction set for `sret` caller/callee sequences
    (directly matching `arm64_bitops_and_sret_lower.zed`). -/
inductive Arm64Inst where
  | subSpImm   (bytes : Nat)
  | addSpImm   (bytes : Nat)
  | addX8SpImm (off : Nat)
  | strUoff    (rt rn off : Nat)
  | ldrUoff    (rt rn off : Nat)
  | stpOff     (rt1 rt2 rn off : Nat)
  | ldpOff     (rt1 rt2 rn off : Nat)
  deriving DecidableEq, Repr

/-- Single-instruction architectural step for straight-line ARM64 instructions. -/
def stepInst (st : Arm64State) : Arm64Inst → Arm64State
  | .subSpImm bytes => { st with sp := st.sp - bytes }
  | .addSpImm bytes => { st with sp := st.sp + bytes }
  | .addX8SpImm off => setReg st REG_X8 (st.sp + off)
  | .strUoff rt rn off =>
      storeWord st (readBase st rn + off) (st.regs rt)
  | .ldrUoff rt rn off =>
      setReg st rt (st.mem (readBase st rn + off))
  | .stpOff rt1 rt2 rn off =>
      let base := readBase st rn
      let st1 := storeWord st (base + off) (st.regs rt1)
      storeWord st1 (base + off + WORD_BYTES) (st.regs rt2)
  | .ldpOff rt1 rt2 rn off =>
      let base := readBase st rn
      let v1 := st.mem (base + off)
      let v2 := st.mem (base + off + WORD_BYTES)
      setReg (setReg st rt1 v1) rt2 v2

/-- Multi-instruction execution. -/
def execInsts (st : Arm64State) : List Arm64Inst → Arm64State
  | [] => st
  | i :: is => execInsts (stepInst st i) is

theorem execInsts_append (st : Arm64State) (xs ys : List Arm64Inst) :
    execInsts st (xs ++ ys) = execInsts (execInsts st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (stepInst st x)

/-- Fuel-indexed structurally recursive ARM64 `LDP`/`LDR` (when `isLoad = true`)
    or `STP`/`STR` (when `isLoad = false`) transfer emitter matching `emit_sret_xfer`
    in `zed/backend/arm64_full/arm64_bitops_and_sret_lower.zed`.
    Crucially, `LDP` pair fusion requires `r0 != r1` to avoid ARM64 `UNPREDICTABLE`
    duplicate-destination `LDP Xt, Xt, [Xn, #off]`. -/
def emitSretXferFuel : Nat → Nat → Nat → List Nat → Bool → List Arm64Inst
  | 0, _, _, _, _ => []
  | _ + 1, _, _, [], _ => []
  | _ + 1, baseReg, baseOff, [r0], isLoad =>
      [if isLoad then .ldrUoff r0 baseReg baseOff else .strUoff r0 baseReg baseOff]
  | fuel + 1, baseReg, baseOff, r0 :: r1 :: rest, isLoad =>
      let canPair := baseOff ≤ STP_OFF_MAX_BYTES && (!isLoad || r0 != r1)
      if canPair then
        let pairInst :=
          if isLoad then .ldpOff r0 r1 baseReg baseOff else .stpOff r0 r1 baseReg baseOff
        pairInst :: emitSretXferFuel fuel baseReg (baseOff + 2 * WORD_BYTES) rest isLoad
      else
        let oneInst :=
          if isLoad then .ldrUoff r0 baseReg baseOff else .strUoff r0 baseReg baseOff
        oneInst :: emitSretXferFuel fuel baseReg (baseOff + WORD_BYTES) (r1 :: rest) isLoad

def emitSretXfer (baseReg baseOff : Nat) (regs : List Nat) (isLoad : Bool) : List Arm64Inst :=
  emitSretXferFuel regs.length baseReg baseOff regs isLoad

/-- Callee-side `sret` writeback sequence (`STP`/`STR` through `[X8, #0..]`). -/
def lowerSretCalleeStore (sizeBytes : Nat) (srcRegs : List Nat) :
    Except Arm64SretErr (List Arm64Inst) :=
  match planSretSlot sizeBytes 0 with
  | .error e => .error e
  | .ok plan =>
      match checkSretRegs srcRegs plan.wordCount with
      | .error e => .error e
      | .ok () => .ok (emitSretXfer REG_X8 0 srcRegs false)

/-- Model of an AAPCS64-compliant `E1`-direct-return callee executing on `Arm64State`:
    1. Computes the aggregate's `srcWords : List Nat` from the incoming AAPCS64
       argument registers `x0..x7` (without touching caller's stack frame),
    2. Writes `srcWords` into `[x8 + 8*i]` using `emitSretXfer REG_X8 0`,
    3. May arbitrarily clobber caller-saved scratch registers `x0..x17` (INCLUDING `x8`!)
       while preserving AAPCS64 callee-saved registers `x19..x30` and `SP`,
    4. Performs zero heap allocations, zero RC ops, and leaks zero addresses. -/
structure Aapcs64CalleeSpec where
  entryAddr   : Nat
  srcRegs     : List Nat
  srcVals     : (Nat → Nat) → Nat → Nat   -- deterministic value produced in `srcRegs[i]`
  x8Clobber   : Nat                        -- arbitrary value callee leaves in `x8` on return
  callerClob  : Nat → Nat                  -- arbitrary values callee leaves in `x0..x17`

/-- Executes an AAPCS64-compliant `sret` callee:
    - Preserves `x8` during its own body so `emitSretXfer REG_X8 0` writes to `[x8 + 8*i]`,
    - Clobbers caller-saved registers `x0..x17` (including `x8 := callee.x8Clobber`) on return,
    - Preserves `x19..x30` and `SP`. -/
def execAapcs64Callee (st : Arm64State) (callee : Aapcs64CalleeSpec) : Arm64State :=
  let stPreStore : Arm64State :=
    { st with regs := fun r => if r == REG_X8 then st.regs REG_X8 else callee.srcVals st.regs r }
  let stStored := execInsts stPreStore (emitSretXfer REG_X8 0 callee.srcRegs false)
  { stStored with
      sp   := st.sp
      regs := fun r =>
        if isAapcsCalleeSaved r then st.regs r
        else if r == REG_X8 then callee.x8Clobber
        else callee.callerClob r }

/-- Full caller-side Tier-3 ARM64 `sret` call execution:
    1. Optional `SUB SP, SP, #aligned` (when `allocateSlot = true`)
    2. `ADD X8, SP, #sretSpOff`
    3. `BLR X<targetReg>` (invokes `execAapcs64Callee`)
    4. `LDP`/`LDR` reload from `[SP, #sretSpOff + 8*i]` into `dstRegs`
    5. Optional `ADD SP, SP, #aligned` (when `allocateSlot = true`). -/
def execLoweredSretCaller (spec : Tier3Arm64SretSpec) (plan : Arm64SretPlan)
    (callee : Aapcs64CalleeSpec) (st : Arm64State) : Arm64State :=
  let st0 := if spec.allocateSlot then stepInst st (.subSpImm plan.alignedBytes) else st
  let st1 := stepInst st0 (.addX8SpImm plan.sretSpOff)
  let st2 := execAapcs64Callee st1 callee
  let st3 := execInsts st2 (emitSretXfer REG_SP plan.sretSpOff spec.dstRegs true)
  if spec.allocateSlot then stepInst st3 (.addSpImm plan.alignedBytes) else st3

/-- Reference Perceus heap-boxed return model (allocates 1 heap object + 2 RC ops
    and returns the same `srcRegs.map (callee.srcVals st.regs)` words). -/
structure RefHeapReturnResult where
  words      : List Nat
  heapAllocs : Nat
  rcOps      : Nat
  deriving DecidableEq, Repr

def evalRefHeapReturn (st : Arm64State) (callee : Aapcs64CalleeSpec) : RefHeapReturnResult :=
  { words      := callee.srcRegs.map (callee.srcVals st.regs)
    heapAllocs := st.heapAllocs + 1
    rcOps      := st.rcOps + 2 }

/-! ## Section 4: Core Preservation, Zero-Alias, and Equivalence Theorems -/

/-! ### 4.1 `ADD X8, SP, #off` AAPCS64 Register Preservation -/

/-- `ADD X8, SP, #off` sets `x8 := sp + off` while preserving all 8 AAPCS64 integer
    argument registers `x0..x7`, all callee-saved registers `x19..x30`, and the
    indirect call target `targetReg` (when `targetReg ≠ x8`). -/
theorem addX8_preserves_abi_regs (st : Arm64State) (off targetReg : Nat)
    (htne : targetReg ≠ REG_X8) :
    let st' := stepInst st (.addX8SpImm off)
    st'.regs REG_X8 = st.sp + off ∧
    st'.sp = st.sp ∧
    st'.mem = st.mem ∧
    st'.regs targetReg = st.regs targetReg ∧
    (∀ r, isAapcsArgReg r = true → st'.regs r = st.regs r) ∧
    (∀ r, isAapcsCalleeSaved r = true → st'.regs r = st.regs r) := by
  dsimp [stepInst]
  refine ⟨setReg_same (by decide), setReg_sp st _ _, setReg_mem st _ _,
          setReg_other htne, ?_, ?_⟩
  · intro r hr
    exact setReg_other (aapcsArgReg_ne_x8 hr)
  · intro r hr
    exact setReg_other (aapcsCalleeSaved_ne_x8 hr)

/-! ### 4.2 `emitSretXfer` Store (`isLoad = false`) Exactness & Frame Isolation -/

theorem emitSretXferFuel_store_preserves_meta (baseReg : Nat) :
    ∀ (fuel : Nat) (srcRegs : List Nat) (baseOff : Nat) (st : Arm64State),
      let st' := execInsts st (emitSretXferFuel fuel baseReg baseOff srcRegs false)
      st'.regs = st.regs ∧
      st'.sp = st.sp ∧
      st'.heapAllocs = st.heapAllocs ∧
      st'.rcOps = st.rcOps ∧
      st'.escapedAddrs = st.escapedAddrs
  | 0, _, _, st => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [], _, st => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [_], _, st => by simp [emitSretXferFuel, execInsts, stepInst, storeWord]
  | fuel + 1, r0 :: r1 :: rest, baseOff, st => by
      unfold emitSretXferFuel
      dsimp only
      split
      · simp only [Bool.false_eq_true, ↓reduceIte, execInsts, stepInst, storeWord]
        exact emitSretXferFuel_store_preserves_meta baseReg fuel rest (baseOff + 2 * WORD_BYTES) _
      · simp only [Bool.false_eq_true, ↓reduceIte, execInsts, stepInst, storeWord]
        exact emitSretXferFuel_store_preserves_meta baseReg fuel (r1 :: rest) (baseOff + WORD_BYTES) _

/-- Executing `emitSretXfer baseReg baseOff srcRegs false` never changes registers,
    `SP`, `heapAllocs`, `rcOps`, or `escapedAddrs`. -/
theorem emitSretXfer_store_preserves_meta (baseReg : Nat) (srcRegs : List Nat)
    (baseOff : Nat) (st : Arm64State) :
    let st' := execInsts st (emitSretXfer baseReg baseOff srcRegs false)
    st'.regs = st.regs ∧
    st'.sp = st.sp ∧
    st'.heapAllocs = st.heapAllocs ∧
    st'.rcOps = st.rcOps ∧
    st'.escapedAddrs = st.escapedAddrs :=
  emitSretXferFuel_store_preserves_meta baseReg srcRegs.length srcRegs baseOff st

theorem emitSretXferFuel_store_preserves_outside (baseReg : Nat) :
    ∀ (fuel : Nat) (srcRegs : List Nat) (baseOff : Nat) (st : Arm64State) (addr : Nat),
      (addr < readBase st baseReg + baseOff ∨
       readBase st baseReg + baseOff + srcRegs.length * WORD_BYTES ≤ addr) →
      (execInsts st (emitSretXferFuel fuel baseReg baseOff srcRegs false)).mem addr = st.mem addr
  | 0, _, _, st, _, _ => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [], _, st, _, _ => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [_], baseOff, st, addr, hout => by
      simp only [emitSretXferFuel, Bool.false_eq_true, ↓reduceIte, execInsts, stepInst,
        List.length_singleton] at *
      have hne : addr ≠ readBase st baseReg + baseOff := by
        unfold WORD_BYTES at hout; omega
      exact storeWord_other hne
  | fuel + 1, r0 :: r1 :: rest, baseOff, st, addr, hout => by
      unfold emitSretXferFuel
      dsimp only
      split
      · simp only [Bool.false_eq_true, ↓reduceIte, execInsts, stepInst]
        let st1 := storeWord st (readBase st baseReg + baseOff) (st.regs r0)
        let st2 := storeWord st1 (readBase st baseReg + baseOff + WORD_BYTES) (st.regs r1)
        have hbase2 : readBase st2 baseReg = readBase st baseReg := by
          unfold readBase st2 st1 storeWord; split <;> rfl
        have hout2 : addr < readBase st2 baseReg + (baseOff + 2 * WORD_BYTES) ∨
            readBase st2 baseReg + (baseOff + 2 * WORD_BYTES) + rest.length * WORD_BYTES ≤ addr := by
          rw [hbase2]
          simp only [List.length_cons] at hout
          unfold WORD_BYTES at *; omega
        change (execInsts st2 (emitSretXferFuel fuel baseReg (baseOff + 2 * WORD_BYTES) rest false)).mem addr = _
        rw [emitSretXferFuel_store_preserves_outside baseReg fuel rest (baseOff + 2 * WORD_BYTES) st2 addr hout2]
        have hne2 : addr ≠ readBase st baseReg + baseOff + WORD_BYTES := by
          simp only [List.length_cons] at hout; unfold WORD_BYTES at *; omega
        have hne1 : addr ≠ readBase st baseReg + baseOff := by
          simp only [List.length_cons] at hout; unfold WORD_BYTES at *; omega
        change (storeWord st1 (readBase st baseReg + baseOff + WORD_BYTES) (st.regs r1)).mem addr = _
        rw [storeWord_other hne2]
        exact storeWord_other hne1
      · simp only [Bool.false_eq_true, ↓reduceIte, execInsts, stepInst]
        let st1 := storeWord st (readBase st baseReg + baseOff) (st.regs r0)
        have hbase1 : readBase st1 baseReg = readBase st baseReg := by
          unfold readBase st1 storeWord; split <;> rfl
        have hout1 : addr < readBase st1 baseReg + (baseOff + WORD_BYTES) ∨
            readBase st1 baseReg + (baseOff + WORD_BYTES) + (r1 :: rest).length * WORD_BYTES ≤ addr := by
          rw [hbase1]
          simp only [List.length_cons] at hout ⊢
          unfold WORD_BYTES at *; omega
        change (execInsts st1 (emitSretXferFuel fuel baseReg (baseOff + WORD_BYTES) (r1 :: rest) false)).mem addr = _
        rw [emitSretXferFuel_store_preserves_outside baseReg fuel (r1 :: rest) (baseOff + WORD_BYTES) st1 addr hout1]
        have hne1 : addr ≠ readBase st baseReg + baseOff := by
          simp only [List.length_cons] at hout; unfold WORD_BYTES at *; omega
        exact storeWord_other hne1

/-- Memory outside `[base + baseOff, base + baseOff + 8 * srcRegs.length)` is
    completely untouched by `emitSretXfer baseReg baseOff srcRegs false`. -/
theorem emitSretXfer_store_preserves_outside (baseReg : Nat) (srcRegs : List Nat)
    (baseOff : Nat) (st : Arm64State) (addr : Nat)
    (hout : addr < readBase st baseReg + baseOff ∨
            readBase st baseReg + baseOff + srcRegs.length * WORD_BYTES ≤ addr) :
    (execInsts st (emitSretXfer baseReg baseOff srcRegs false)).mem addr = st.mem addr :=
  emitSretXferFuel_store_preserves_outside baseReg srcRegs.length srcRegs baseOff st addr hout

theorem emitSretXferFuel_store_writes_exact (baseReg : Nat) :
    ∀ (fuel : Nat) (srcRegs : List Nat) (baseOff : Nat) (st : Arm64State) (i r : Nat),
      srcRegs.length ≤ fuel →
      listGet? srcRegs i = some r →
      (execInsts st (emitSretXferFuel fuel baseReg baseOff srcRegs false)).mem
        (readBase st baseReg + baseOff + i * WORD_BYTES) = st.regs r
  | 0, [], _, _, _, _, _, hi => by cases hi
  | 0, _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ + 1, [], _, _, _, _, _, hi => by cases hi
  | _ + 1, [_], baseOff, st, i, r, _, hi => by
      cases i with
      | zero =>
          cases hi
          simp [emitSretXferFuel, execInsts, stepInst, storeWord]
      | succ k => cases hi
  | fuel + 1, r0 :: r1 :: rest, baseOff, st, i, r, hlen, hi => by
      have hlenRest : rest.length ≤ fuel := by simp only [List.length_cons] at hlen; omega
      have hlenTail : (r1 :: rest).length ≤ fuel := by simp only [List.length_cons] at hlen ⊢; omega
      unfold emitSretXferFuel
      dsimp only
      split
      · simp only [Bool.false_eq_true, ↓reduceIte, execInsts, stepInst]
        let st1 := storeWord st (readBase st baseReg + baseOff) (st.regs r0)
        let st2 := storeWord st1 (readBase st baseReg + baseOff + WORD_BYTES) (st.regs r1)
        have hbase2 : readBase st2 baseReg = readBase st baseReg := by
          unfold readBase st2 st1 storeWord; split <;> rfl
        cases i with
        | zero =>
            cases hi
            have hout : readBase st baseReg + baseOff + 0 * WORD_BYTES <
                readBase st2 baseReg + (baseOff + 2 * WORD_BYTES) ∨
                readBase st2 baseReg + (baseOff + 2 * WORD_BYTES) + rest.length * WORD_BYTES ≤
                readBase st baseReg + baseOff + 0 * WORD_BYTES := by
              left; rw [hbase2]; unfold WORD_BYTES; omega
            change (execInsts st2 (emitSretXferFuel fuel baseReg (baseOff + 2 * WORD_BYTES) rest false)).mem _ = _
            rw [emitSretXferFuel_store_preserves_outside baseReg fuel rest (baseOff + 2 * WORD_BYTES) st2 _ hout]
            have hne : readBase st baseReg + baseOff + 0 * WORD_BYTES ≠
                readBase st baseReg + baseOff + WORD_BYTES := by unfold WORD_BYTES; omega
            change (storeWord st1 (readBase st baseReg + baseOff + WORD_BYTES) (st.regs r1)).mem _ = _
            rw [storeWord_other hne]
            have heq : readBase st baseReg + baseOff + 0 * WORD_BYTES =
                readBase st baseReg + baseOff := by omega
            rw [heq]
            exact storeWord_same st _ _
        | succ j =>
            cases j with
            | zero =>
                cases hi
                have hout : readBase st baseReg + baseOff + 1 * WORD_BYTES <
                    readBase st2 baseReg + (baseOff + 2 * WORD_BYTES) ∨
                    readBase st2 baseReg + (baseOff + 2 * WORD_BYTES) + rest.length * WORD_BYTES ≤
                    readBase st baseReg + baseOff + 1 * WORD_BYTES := by
                  left; rw [hbase2]; unfold WORD_BYTES; omega
                change (execInsts st2 (emitSretXferFuel fuel baseReg (baseOff + 2 * WORD_BYTES) rest false)).mem _ = _
                rw [emitSretXferFuel_store_preserves_outside baseReg fuel rest (baseOff + 2 * WORD_BYTES) st2 _ hout]
                have heq : readBase st baseReg + baseOff + 1 * WORD_BYTES =
                    readBase st baseReg + baseOff + WORD_BYTES := by omega
                rw [heq]
                exact storeWord_same st1 _ _
            | succ k =>
                have haddr : readBase st baseReg + baseOff + (k + 2) * WORD_BYTES =
                    readBase st2 baseReg + (baseOff + 2 * WORD_BYTES) + k * WORD_BYTES := by
                  rw [hbase2]; unfold WORD_BYTES; omega
                change (execInsts st2 (emitSretXferFuel fuel baseReg (baseOff + 2 * WORD_BYTES) rest false)).mem _ = _
                rw [haddr]
                have ih := emitSretXferFuel_store_writes_exact baseReg fuel rest (baseOff + 2 * WORD_BYTES) st2 k r hlenRest hi
                rw [ih]
                rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, execInsts, stepInst]
        let st1 := storeWord st (readBase st baseReg + baseOff) (st.regs r0)
        have hbase1 : readBase st1 baseReg = readBase st baseReg := by
          unfold readBase st1 storeWord; split <;> rfl
        cases i with
        | zero =>
            cases hi
            have hout : readBase st baseReg + baseOff + 0 * WORD_BYTES <
                readBase st1 baseReg + (baseOff + WORD_BYTES) ∨
                readBase st1 baseReg + (baseOff + WORD_BYTES) + (r1 :: rest).length * WORD_BYTES ≤
                readBase st baseReg + baseOff + 0 * WORD_BYTES := by
              left; rw [hbase1]; unfold WORD_BYTES; omega
            change (execInsts st1 (emitSretXferFuel fuel baseReg (baseOff + WORD_BYTES) (r1 :: rest) false)).mem _ = _
            rw [emitSretXferFuel_store_preserves_outside baseReg fuel (r1 :: rest) (baseOff + WORD_BYTES) st1 _ hout]
            have heq : readBase st baseReg + baseOff + 0 * WORD_BYTES =
                readBase st baseReg + baseOff := by omega
            rw [heq]
            exact storeWord_same st _ _
        | succ k =>
            have haddr : readBase st baseReg + baseOff + (k + 1) * WORD_BYTES =
                readBase st1 baseReg + (baseOff + WORD_BYTES) + k * WORD_BYTES := by
              rw [hbase1]; unfold WORD_BYTES; omega
            change (execInsts st1 (emitSretXferFuel fuel baseReg (baseOff + WORD_BYTES) (r1 :: rest) false)).mem _ = _
            rw [haddr]
            have ih := emitSretXferFuel_store_writes_exact baseReg fuel (r1 :: rest) (baseOff + WORD_BYTES) st1 k r hlenTail hi
            rw [ih]
            rfl

/-- Exactness of callee `STP`/`STR` writeback: for every `i < srcRegs.length` with
    `listGet? srcRegs i = some r`, memory at `base + baseOff + i * WORD_BYTES`
    holds `st.regs r` after executing `emitSretXfer baseReg baseOff srcRegs false`. -/
theorem emitSretXfer_store_writes_exact (baseReg : Nat) (srcRegs : List Nat)
    (baseOff : Nat) (st : Arm64State) (i r : Nat)
    (hi : listGet? srcRegs i = some r) :
    (execInsts st (emitSretXfer baseReg baseOff srcRegs false)).mem
      (readBase st baseReg + baseOff + i * WORD_BYTES) = st.regs r :=
  emitSretXferFuel_store_writes_exact baseReg srcRegs.length srcRegs baseOff st i r (Nat.le_refl _) hi

/-! ### 4.3 `emitSretXfer` Load (`isLoad = true`) Exactness, Non-Mutation & `LDP` Safety -/

/-- `emitSretXfer` with `isLoad = true` never emits `LDP Xt, Xt, [Xn, #off]` (duplicate
    destination register, architecturally `UNPREDICTABLE` on ARM64). -/
def noDuplicateLdp : List Arm64Inst → Bool
  | [] => true
  | (.ldpOff rt1 rt2 _ _) :: rest => (rt1 != rt2) && noDuplicateLdp rest
  | _ :: rest => noDuplicateLdp rest

theorem emitSretXferFuel_load_no_duplicate_ldp (baseReg : Nat) :
    ∀ (fuel : Nat) (dstRegs : List Nat) (baseOff : Nat),
      noDuplicateLdp (emitSretXferFuel fuel baseReg baseOff dstRegs true) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, [_], _ => by simp [emitSretXferFuel, noDuplicateLdp]
  | fuel + 1, r0 :: r1 :: rest, baseOff => by
      unfold emitSretXferFuel
      dsimp only
      split
      · rename_i hcan
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hcan
        simp only [↓reduceIte, noDuplicateLdp, Bool.and_eq_true]
        exact ⟨hcan.2, emitSretXferFuel_load_no_duplicate_ldp baseReg fuel rest (baseOff + 2 * WORD_BYTES)⟩
      · simp only [↓reduceIte, noDuplicateLdp]
        exact emitSretXferFuel_load_no_duplicate_ldp baseReg fuel (r1 :: rest) (baseOff + WORD_BYTES)

theorem emitSretXfer_load_no_duplicate_ldp (baseReg : Nat) (dstRegs : List Nat) (baseOff : Nat) :
    noDuplicateLdp (emitSretXfer baseReg baseOff dstRegs true) = true :=
  emitSretXferFuel_load_no_duplicate_ldp baseReg dstRegs.length dstRegs baseOff

theorem emitSretXferFuel_load_preserves_mem_sp :
    ∀ (fuel : Nat) (dstRegs : List Nat) (baseOff : Nat) (st : Arm64State),
      let st' := execInsts st (emitSretXferFuel fuel REG_SP baseOff dstRegs true)
      st'.mem = st.mem ∧
      st'.sp = st.sp ∧
      st'.heapAllocs = st.heapAllocs ∧
      st'.rcOps = st.rcOps ∧
      st'.escapedAddrs = st.escapedAddrs
  | 0, _, _, st => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [], _, st => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [_], baseOff, st => by
      simp only [emitSretXferFuel, ↓reduceIte, execInsts, stepInst]
      exact ⟨setReg_mem _ _ _, setReg_sp _ _ _, setReg_heapAllocs _ _ _,
             setReg_rcOps _ _ _, setReg_escapedAddrs _ _ _⟩
  | fuel + 1, r0 :: r1 :: rest, baseOff, st => by
      unfold emitSretXferFuel
      dsimp only
      split
      · simp only [↓reduceIte, execInsts, stepInst]
        have ih := emitSretXferFuel_load_preserves_mem_sp fuel rest (baseOff + 2 * WORD_BYTES)
          (setReg (setReg st r0 (st.mem (readBase st REG_SP + baseOff))) r1
            (st.mem (readBase st REG_SP + baseOff + WORD_BYTES)))
        simp only [setReg_mem, setReg_sp, setReg_heapAllocs, setReg_rcOps, setReg_escapedAddrs] at ih
        exact ih
      · simp only [↓reduceIte, execInsts, stepInst]
        have ih := emitSretXferFuel_load_preserves_mem_sp fuel (r1 :: rest) (baseOff + WORD_BYTES)
          (setReg st r0 (st.mem (readBase st REG_SP + baseOff)))
        simp only [setReg_mem, setReg_sp, setReg_heapAllocs, setReg_rcOps, setReg_escapedAddrs] at ih
        exact ih

/-- Executing `emitSretXfer REG_SP baseOff dstRegs true` never modifies memory, `SP`,
    `heapAllocs`, `rcOps`, or `escapedAddrs`. -/
theorem emitSretXfer_load_preserves_mem_sp (dstRegs : List Nat) (baseOff : Nat) (st : Arm64State) :
    let st' := execInsts st (emitSretXfer REG_SP baseOff dstRegs true)
    st'.mem = st.mem ∧
    st'.sp = st.sp ∧
    st'.heapAllocs = st.heapAllocs ∧
    st'.rcOps = st.rcOps ∧
    st'.escapedAddrs = st.escapedAddrs :=
  emitSretXferFuel_load_preserves_mem_sp dstRegs.length dstRegs baseOff st

theorem emitSretXferFuel_load_preserves_other_regs :
    ∀ (fuel : Nat) (dstRegs : List Nat) (baseOff : Nat) (st : Arm64State) (k : Nat),
      k ∉ dstRegs →
      (execInsts st (emitSretXferFuel fuel REG_SP baseOff dstRegs true)).regs k = st.regs k
  | 0, _, _, st, _, _ => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [], _, st, _, _ => by simp [emitSretXferFuel, execInsts]
  | _ + 1, [r0], baseOff, st, k, hk => by
      simp only [emitSretXferFuel, ↓reduceIte, execInsts, stepInst]
      have hne : k ≠ r0 := fun heq => hk (by subst heq; exact List.Mem.head _)
      exact setReg_other hne
  | fuel + 1, r0 :: r1 :: rest, baseOff, st, k, hk => by
      have hne0 : k ≠ r0 := fun heq => hk (by subst heq; exact List.Mem.head _)
      have hne1 : k ≠ r1 := fun heq => hk (by subst heq; exact List.Mem.tail _ (List.Mem.head _))
      have hnot1 : k ∉ r1 :: rest := fun hm => hk (List.Mem.tail _ hm)
      have hnot2 : k ∉ rest := fun hm => hk (List.Mem.tail _ (List.Mem.tail _ hm))
      unfold emitSretXferFuel
      dsimp only
      split
      · simp only [↓reduceIte, execInsts, stepInst]
        rw [emitSretXferFuel_load_preserves_other_regs fuel rest (baseOff + 2 * WORD_BYTES) _ k hnot2]
        rw [setReg_other hne1, setReg_other hne0]
      · simp only [↓reduceIte, execInsts, stepInst]
        rw [emitSretXferFuel_load_preserves_other_regs fuel (r1 :: rest) (baseOff + WORD_BYTES) _ k hnot1]
        exact setReg_other hne0

/-- Registers not in `dstRegs` are untouched by `emitSretXfer REG_SP baseOff dstRegs true`. -/
theorem emitSretXfer_load_preserves_other_regs (dstRegs : List Nat) (baseOff : Nat)
    (st : Arm64State) (k : Nat) (hk : k ∉ dstRegs) :
    (execInsts st (emitSretXfer REG_SP baseOff dstRegs true)).regs k = st.regs k :=
  emitSretXferFuel_load_preserves_other_regs dstRegs.length dstRegs baseOff st k hk

theorem emitSretXferFuel_load_reads_exact :
    ∀ (fuel : Nat) (dstRegs : List Nat) (baseOff : Nat) (st : Arm64State),
      dstRegs.length ≤ fuel →
      allDistinct dstRegs = true →
      (∀ r, r ∈ dstRegs → r < 31) →
      ∀ (i r : Nat),
        listGet? dstRegs i = some r →
        (execInsts st (emitSretXferFuel fuel REG_SP baseOff dstRegs true)).regs r =
          st.mem (st.sp + baseOff + i * WORD_BYTES)
  | 0, [], _, _, _, _, _, _, _, hi => by cases hi
  | 0, _ :: _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ + 1, [], _, _, _, _, _, _, _, hi => by cases hi
  | _ + 1, [r0], baseOff, st, _, _, hlt, i, r, hi => by
      cases i with
      | zero =>
          cases hi
          simp only [emitSretXferFuel, ↓reduceIte, execInsts, stepInst, readBase, beq_self_eq_true]
          rw [setReg_same (hlt r0 (List.Mem.head _))]
          have heq : st.sp + baseOff + 0 * WORD_BYTES = st.sp + baseOff := by omega
          rw [heq]
      | succ k => cases hi
  | fuel + 1, r0 :: r1 :: rest, baseOff, st, hlen, hd, hlt, i, r, hi => by
      have hlenRest : rest.length ≤ fuel := by simp only [List.length_cons] at hlen; omega
      have hlenTail : (r1 :: rest).length ≤ fuel := by simp only [List.length_cons] at hlen ⊢; omega
      have ⟨hnot0, hd1⟩ := allDistinct_cons hd
      have ⟨hnot1, hd2⟩ := allDistinct_cons hd1
      have hne01 : r0 ≠ r1 := fun heq => hnot0 (by subst heq; exact List.Mem.head _)
      have hnot0_rest : r0 ∉ rest := fun hm => hnot0 (List.Mem.tail _ hm)
      have hlt0 : r0 < 31 := hlt r0 (List.Mem.head _)
      have hlt1 : r1 < 31 := hlt r1 (List.Mem.tail _ (List.Mem.head _))
      have hlt_rest1 : ∀ x, x ∈ r1 :: rest → x < 31 := fun x hx => hlt x (List.Mem.tail _ hx)
      have hlt_rest2 : ∀ x, x ∈ rest → x < 31 := fun x hx => hlt x (List.Mem.tail _ (List.Mem.tail _ hx))
      unfold emitSretXferFuel
      dsimp only
      split
      · simp only [↓reduceIte, execInsts, stepInst, readBase, beq_self_eq_true]
        let st1 := setReg st r0 (st.mem (st.sp + baseOff))
        let st2 := setReg st1 r1 (st.mem (st.sp + baseOff + WORD_BYTES))
        cases i with
        | zero =>
            cases hi
            rw [emitSretXferFuel_load_preserves_other_regs fuel rest (baseOff + 2 * WORD_BYTES) st2 r0 hnot0_rest]
            change (setReg st1 r1 _).regs r0 = _
            rw [setReg_other hne01]
            rw [setReg_same hlt0]
            have heq : st.sp + baseOff + 0 * WORD_BYTES = st.sp + baseOff := by omega
            rw [heq]
        | succ j =>
            cases j with
            | zero =>
                cases hi
                rw [emitSretXferFuel_load_preserves_other_regs fuel rest (baseOff + 2 * WORD_BYTES) st2 r1 hnot1]
                change (setReg st1 r1 _).regs r1 = _
                rw [setReg_same hlt1]
                have heq : st.sp + baseOff + 1 * WORD_BYTES = st.sp + baseOff + WORD_BYTES := by omega
                rw [heq]
            | succ k =>
                have ih := emitSretXferFuel_load_reads_exact fuel rest (baseOff + 2 * WORD_BYTES) st2 hlenRest hd2 hlt_rest2 k r hi
                rw [ih]
                have hsp2 : st2.sp = st.sp := by simp [st2, st1, setReg_sp]
                have hmem2 : st2.mem = st.mem := by simp [st2, st1, setReg_mem]
                rw [hsp2, hmem2]
                have haddr : st.sp + (baseOff + 2 * WORD_BYTES) + k * WORD_BYTES =
                    st.sp + baseOff + (k + 2) * WORD_BYTES := by unfold WORD_BYTES; omega
                rw [haddr]
      · simp only [↓reduceIte, execInsts, stepInst, readBase, beq_self_eq_true]
        let st1 := setReg st r0 (st.mem (st.sp + baseOff))
        cases i with
        | zero =>
            cases hi
            rw [emitSretXferFuel_load_preserves_other_regs fuel (r1 :: rest) (baseOff + WORD_BYTES) st1 r0 hnot0]
            rw [setReg_same hlt0]
            have heq : st.sp + baseOff + 0 * WORD_BYTES = st.sp + baseOff := by omega
            rw [heq]
        | succ k =>
            have ih := emitSretXferFuel_load_reads_exact fuel (r1 :: rest) (baseOff + WORD_BYTES) st1 hlenTail hd1 hlt_rest1 k r hi
            rw [ih]
            have hsp1 : st1.sp = st.sp := setReg_sp _ _ _
            have hmem1 : st1.mem = st.mem := setReg_mem _ _ _
            rw [hsp1, hmem1]
            have haddr : st.sp + (baseOff + WORD_BYTES) + k * WORD_BYTES =
                st.sp + baseOff + (k + 1) * WORD_BYTES := by unfold WORD_BYTES; omega
            rw [haddr]

/-- Exactness of caller `SP`-relative `LDP`/`LDR` reload: when `dstRegs` are pairwise
    distinct valid GPRs (`< 31`), each `dstRegs[i]` receives `st.mem (st.sp + baseOff + i * 8)`
    regardless of what garbage value the callee left in `x8`! -/
theorem emitSretXfer_load_reads_exact (dstRegs : List Nat) (baseOff : Nat) (st : Arm64State)
    (hd : allDistinct dstRegs = true) (hlt : ∀ r, r ∈ dstRegs → r < 31)
    (i r : Nat) (hi : listGet? dstRegs i = some r) :
    (execInsts st (emitSretXfer REG_SP baseOff dstRegs true)).regs r =
      st.mem (st.sp + baseOff + i * WORD_BYTES) :=
  emitSretXferFuel_load_reads_exact dstRegs.length dstRegs baseOff st (Nat.le_refl _) hd hlt i r hi

/-! ### 4.4 End-to-End Callee + Caller AAPCS64 `sret` Soundness Theorems -/

/-- SP 16-byte alignment at the `BLR` call boundary and exact SP restoration after
    `execLoweredSretCaller`. -/
theorem caller_sret_sp_aligned_and_restored
    (spec : Tier3Arm64SretSpec) (plan : Arm64SretPlan) (callee : Aapcs64CalleeSpec)
    (st : Arm64State)
    (hgate : checkTier3Arm64SretGate spec = .ok plan)
    (hspAlign : st.sp % STACK_ALIGN = 0)
    (hspGe : spec.allocateSlot = true → plan.alignedBytes ≤ st.sp) :
    let st0 := if spec.allocateSlot then stepInst st (.subSpImm plan.alignedBytes) else st
    let st1 := stepInst st0 (.addX8SpImm plan.sretSpOff)
    st1.sp % STACK_ALIGN = 0 ∧
    (execLoweredSretCaller spec plan callee st).sp = st.sp := by
  have hgs := checkTier3Arm64SretGate_sound hgate
  have hps := planSretSlot_sound hgs.2.2.2.2.2.1
  have hmodA : plan.alignedBytes % STACK_ALIGN = 0 := hps.2.2.2.1
  dsimp only [execLoweredSretCaller]
  cases halloc : spec.allocateSlot with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, stepInst, setReg_sp]
      let st2 := execAapcs64Callee (setReg st REG_X8 (st.sp + plan.sretSpOff)) callee
      have hld := (emitSretXfer_load_preserves_mem_sp spec.dstRegs plan.sretSpOff st2).2.1
      refine ⟨hspAlign, ?_⟩
      simpa [st2, execAapcs64Callee, setReg_sp] using hld
  | true =>
      simp only [↓reduceIte, stepInst, setReg_sp]
      have hge := hspGe halloc
      have hspSub : (st.sp - plan.alignedBytes) % STACK_ALIGN = 0 := by
        unfold STACK_ALIGN at *; omega
      let st1 := setReg { st with sp := st.sp - plan.alignedBytes } REG_X8 (st.sp - plan.alignedBytes + plan.sretSpOff)
      let st2 := execAapcs64Callee st1 callee
      have hld := (emitSretXfer_load_preserves_mem_sp spec.dstRegs plan.sretSpOff st2).2.1
      refine ⟨hspSub, ?_⟩
      change (execInsts st2 (emitSretXfer REG_SP plan.sretSpOff spec.dstRegs true)).sp + plan.alignedBytes = st.sp
      rw [hld]
      simp only [st2, st1, execAapcs64Callee, setReg_sp]
      omega

/-- Zero-alias stack-local non-interference: every byte/word address inside any
    disjoint caller stack-local slot `otherSlot ∈ spec.callerLiveSlots` is
    completely preserved across `execLoweredSretCaller`! -/
theorem sret_zero_alias_preserves_live_slots
    (spec : Tier3Arm64SretSpec) (plan : Arm64SretPlan) (callee : Aapcs64CalleeSpec)
    (st : Arm64State)
    (hgate : checkTier3Arm64SretGate spec = .ok plan)
    (hcalleeLen : callee.srcRegs.length ≤ plan.wordCount)
    (otherSlot : StackSlotRange) (hmem : otherSlot ∈ spec.callerLiveSlots)
    (addr : Nat)
    (hInOther :
      let spCall := if spec.allocateSlot then st.sp - plan.alignedBytes else st.sp
      spCall + otherSlot.baseOff ≤ addr ∧
      addr < spCall + otherSlot.baseOff + otherSlot.byteSize) :
    (execLoweredSretCaller spec plan callee st).mem addr = st.mem addr := by
  have hgs := checkTier3Arm64SretGate_sound hgate
  have hps := planSretSlot_sound hgs.2.2.2.2.2.1
  have hdisjAll := hgs.2.2.2.2.2.2.1
  have hdisj : slotsDisjoint
      { baseOff := plan.sretSpOff, byteSize := plan.alignedBytes } otherSlot = true :=
    disjointFromAll_mem hdisjAll otherSlot hmem
  have hwordLe : callee.srcRegs.length * WORD_BYTES ≤ plan.alignedBytes :=
    Nat.le_trans (Nat.mul_le_mul_right WORD_BYTES hcalleeLen) hps.2.2.2.2.2.2.2.2.2.1
  dsimp only [execLoweredSretCaller]
  have hmem_addSp : ∀ s, (if spec.allocateSlot then stepInst s (.addSpImm plan.alignedBytes) else s).mem = s.mem := by
    intro s; cases spec.allocateSlot <;> rfl
  rw [hmem_addSp]
  rw [(emitSretXfer_load_preserves_mem_sp spec.dstRegs plan.sretSpOff _).1]
  dsimp only [execAapcs64Callee]
  let st0 := if spec.allocateSlot then stepInst st (.subSpImm plan.alignedBytes) else st
  let st1 := stepInst st0 (.addX8SpImm plan.sretSpOff)
  let stPre : Arm64State :=
    { st1 with regs := fun r => if r == REG_X8 then st1.regs REG_X8 else callee.srcVals st1.regs r }
  have hsp0 : st0.sp = if spec.allocateSlot then st.sp - plan.alignedBytes else st.sp := by
    dsimp only [st0]; cases spec.allocateSlot <;> rfl
  have hmem0 : st0.mem = st.mem := by
    dsimp only [st0]; cases spec.allocateSlot <;> rfl
  have hx8 : readBase stPre REG_X8 = st0.sp + plan.sretSpOff := by
    unfold readBase stPre st1 stepInst
    simp only [REG_X8, REG_SP]
    exact setReg_same (by decide)
  have hout : addr < readBase stPre REG_X8 + 0 ∨
      readBase stPre REG_X8 + 0 + callee.srcRegs.length * WORD_BYTES ≤ addr := by
    rw [hx8, hsp0]
    unfold slotsDisjoint at hdisj
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
    dsimp only at hInOther hdisj
    omega
  rw [emitSretXfer_store_preserves_outside REG_X8 callee.srcRegs 0 stPre addr hout]
  simpa [stPre, st1, stepInst, setReg_mem] using congrFun hmem0 addr

/-- Zero-heap, zero-RC, zero-escape, and exact return-word equivalence between
    the lowered ARM64 Tier-3 `sret` machine and the reference Perceus heap-boxed
    return model, even when the callee arbitrarily clobbers `x8` on return! -/
theorem arm64_sret_exact_value_and_zero_heap_sound
    (spec : Tier3Arm64SretSpec) (plan : Arm64SretPlan) (callee : Aapcs64CalleeSpec)
    (st : Arm64State)
    (hgate : checkTier3Arm64SretGate spec = .ok plan)
    (hcalleeRegs : checkSretRegs callee.srcRegs plan.wordCount = .ok ())
    (hdstDistinct : allDistinct spec.dstRegs = true)
    (hargOnly : ∀ r, r ∈ callee.srcRegs →
      callee.srcVals (stepInst (if spec.allocateSlot then stepInst st (.subSpImm plan.alignedBytes) else st)
        (.addX8SpImm plan.sretSpOff)).regs r = callee.srcVals st.regs r) :
    let stFinal := execLoweredSretCaller spec plan callee st
    let refRes := evalRefHeapReturn st callee
    -- (1) Exact word-for-word return value equivalence for every reloaded word
    (∀ i rDst rSrc,
      listGet? spec.dstRegs i = some rDst →
      listGet? callee.srcRegs i = some rSrc →
      stFinal.regs rDst = callee.srcVals st.regs rSrc) ∧
    -- (2) ZERO heap allocations (vs refRes.heapAllocs = st.heapAllocs + 1)
    stFinal.heapAllocs = st.heapAllocs ∧
    stFinal.heapAllocs + 1 = refRes.heapAllocs ∧
    -- (3) ZERO RC ops (vs refRes.rcOps = st.rcOps + 2)
    stFinal.rcOps = st.rcOps ∧
    stFinal.rcOps + 2 = refRes.rcOps ∧
    -- (4) ZERO escaped stack addresses
    stFinal.escapedAddrs = st.escapedAddrs ∧
    -- (5) Callee-saved registers `x19..x30` untouched if not in `dstRegs`
    (∀ r, isAapcsCalleeSaved r = true → r ∉ spec.dstRegs → stFinal.regs r = st.regs r) := by
  have hgs := checkTier3Arm64SretGate_sound hgate
  have hdstValid := (checkSretRegs_sound hgs.2.2.2.2.2.2.2).2
  have hsrcValid := (checkSretRegs_sound hcalleeRegs).2
  let st0 := if spec.allocateSlot then stepInst st (.subSpImm plan.alignedBytes) else st
  let st1 := stepInst st0 (.addX8SpImm plan.sretSpOff)
  let st2 := execAapcs64Callee st1 callee
  have hregs0 : st0.regs = st.regs := by dsimp only [st0]; cases spec.allocateSlot <;> rfl
  have hheap0 : st0.heapAllocs = st.heapAllocs := by dsimp only [st0]; cases spec.allocateSlot <;> rfl
  have hrc0 : st0.rcOps = st.rcOps := by dsimp only [st0]; cases spec.allocateSlot <;> rfl
  have hesc0 : st0.escapedAddrs = st.escapedAddrs := by dsimp only [st0]; cases spec.allocateSlot <;> rfl
  have hregs_addSp : ∀ s, (if spec.allocateSlot then stepInst s (.addSpImm plan.alignedBytes) else s).regs = s.regs := by
    intro s; cases spec.allocateSlot <;> rfl
  have hheap_addSp : ∀ s, (if spec.allocateSlot then stepInst s (.addSpImm plan.alignedBytes) else s).heapAllocs = s.heapAllocs := by
    intro s; cases spec.allocateSlot <;> rfl
  have hrc_addSp : ∀ s, (if spec.allocateSlot then stepInst s (.addSpImm plan.alignedBytes) else s).rcOps = s.rcOps := by
    intro s; cases spec.allocateSlot <;> rfl
  have hesc_addSp : ∀ s, (if spec.allocateSlot then stepInst s (.addSpImm plan.alignedBytes) else s).escapedAddrs = s.escapedAddrs := by
    intro s; cases spec.allocateSlot <;> rfl
  have hldMeta := emitSretXfer_load_preserves_mem_sp spec.dstRegs plan.sretSpOff st2
  have hstPreMeta := emitSretXfer_store_preserves_meta REG_X8 callee.srcRegs 0
    { st1 with regs := fun r => if r == REG_X8 then st1.regs REG_X8 else callee.srcVals st1.regs r }
  dsimp only [execLoweredSretCaller, evalRefHeapReturn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact return words
    intro i rDst rSrc hdst hsrc
    rw [hregs_addSp]
    have hltDst : ∀ r, r ∈ spec.dstRegs → r < 31 := fun r hr => (hdstValid r hr).1
    rw [emitSretXfer_load_reads_exact spec.dstRegs plan.sretSpOff st2 hdstDistinct hltDst i rDst hdst]
    dsimp only [st2, execAapcs64Callee]
    let stPre : Arm64State :=
      { st1 with regs := fun r => if r == REG_X8 then st1.regs REG_X8 else callee.srcVals st1.regs r }
    have hx8 : readBase stPre REG_X8 = st1.sp + plan.sretSpOff := by
      unfold readBase stPre st1 stepInst
      simp only [REG_X8, REG_SP, setReg_sp]
      exact setReg_same (by decide)
    have haddr : st1.sp + plan.sretSpOff + i * WORD_BYTES =
        readBase stPre REG_X8 + 0 + i * WORD_BYTES := by
      rw [hx8]; omega
    rw [haddr]
    rw [emitSretXfer_store_writes_exact REG_X8 callee.srcRegs 0 stPre i rSrc hsrc]
    have hsrcNe8 : rSrc ≠ REG_X8 := (hsrcValid rSrc (mem_of_listGet? hsrc)).2
    have hbeq : (rSrc == REG_X8) = false := beq_false_of_ne hsrcNe8
    dsimp only [stPre]
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hargOnly rSrc (mem_of_listGet? hsrc)
  · -- (2a) Zero heap allocations
    rw [hheap_addSp, hldMeta.2.2.1]
    dsimp only [st2, execAapcs64Callee]
    rw [hstPreMeta.2.2.1]
    simpa [st1, stepInst, setReg_heapAllocs] using hheap0
  · -- (2b) Strictly 1 fewer heap allocation than reference
    rw [hheap_addSp, hldMeta.2.2.1]
    dsimp only [st2, execAapcs64Callee]
    rw [hstPreMeta.2.2.1]
    have hh : st1.heapAllocs = st.heapAllocs := by
      simpa [st1, stepInst, setReg_heapAllocs] using hheap0
    rw [hh]
  · -- (3a) Zero RC ops
    rw [hrc_addSp, hldMeta.2.2.2.1]
    dsimp only [st2, execAapcs64Callee]
    rw [hstPreMeta.2.2.2.1]
    simpa [st1, stepInst, setReg_rcOps] using hrc0
  · -- (3b) Strictly 2 fewer RC ops than reference
    rw [hrc_addSp, hldMeta.2.2.2.1]
    dsimp only [st2, execAapcs64Callee]
    rw [hstPreMeta.2.2.2.1]
    have hr : st1.rcOps = st.rcOps := by
      simpa [st1, stepInst, setReg_rcOps] using hrc0
    rw [hr]
  · -- (4) Zero escaped stack addresses
    rw [hesc_addSp, hldMeta.2.2.2.2]
    dsimp only [st2, execAapcs64Callee]
    rw [hstPreMeta.2.2.2.2]
    simpa [st1, stepInst, setReg_escapedAddrs] using hesc0
  · -- (5) Callee-saved registers preserved
    intro r hcs hnotdst
    rw [hregs_addSp]
    rw [emitSretXfer_load_preserves_other_regs spec.dstRegs plan.sretSpOff st2 r hnotdst]
    dsimp only [st2, execAapcs64Callee]
    rw [hcs]
    simp only [↓reduceIte]
    have hr1 : st1.regs r = st0.regs r := setReg_other (aapcsCalleeSaved_ne_x8 hcs)
    rw [hr1, hregs0]

/-! ## Section 5: Positive End-to-End Witness & 6 Negative-Control Refutations -/

/-- Positive witness: 24-byte (3-word) struct returned via AAPCS64 `x8` `sret`
    into a 32-byte aligned caller stack slot at `[SP, #0..32)`, disjoint from a
    live local slot at `[SP, #32..48)`, with a callee that clobbers `x8 := 0xDEAD`. -/
def posSpec : Tier3Arm64SretSpec :=
  { sizeBytes       := 24
    sretSpOff       := 0
    targetReg       := 9
    dstRegs         := [0, 1, 2]
    allocateSlot    := true
    calleeEscape    := .e1DirectReturn
    callerEscape    := .e0FrameLocal
    aliasClass      := .zeroAliasOwned
    callerLiveSlots := [{ baseOff := 32, byteSize := 16 }] }

def posCallee : Aapcs64CalleeSpec :=
  { entryAddr  := 0x401000
    srcRegs    := [10, 11, 12]
    srcVals    := fun regs r =>
      if r == 10 then regs 0 + 1
      else if r == 11 then regs 1 + 2
      else if r == 12 then regs 2 + 3
      else 0
    x8Clobber  := 0xDEAD
    callerClob := fun _ => 0xBEEF }

def posInitState : Arm64State :=
  { regs := fun r =>
      if r == 0 then 100
      else if r == 1 then 200
      else if r == 2 then 300
      else if r == 9 then 0x401000
      else if r == 19 then 777
      else 0
    sp := 0x10000
    mem := fun a =>
      if a == 0x10000 then 4242 else 0
    heapAllocs := 0
    rcOps := 0
    escapedAddrs := [] }

theorem positive_witness_arm64_sret_exact :
    ∃ plan,
      checkTier3Arm64SretGate posSpec = .ok plan ∧
      plan.alignedBytes = 32 ∧
      plan.wordCount = 3 ∧
      let stFinal := execLoweredSretCaller posSpec plan posCallee posInitState
      stFinal.regs 0 = 101 ∧
      stFinal.regs 1 = 202 ∧
      stFinal.regs 2 = 303 ∧
      stFinal.regs 19 = 777 ∧
      stFinal.sp = 0x10000 ∧
      stFinal.mem 0x10000 = 4242 ∧
      stFinal.heapAllocs = 0 ∧
      stFinal.rcOps = 0 ∧
      stFinal.escapedAddrs = [] := by
  refine ⟨{ slotBytes := 24, alignedBytes := 32, sretSpOff := 0, wordCount := 3, usesX8 := true },
          by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩

/-! ### Negative Control 1: `targetReg = x8` clobbers indirect call target before `BLR` -/

def neg1Spec : Tier3Arm64SretSpec :=
  { posSpec with targetReg := REG_X8 }

/-- Refutation 1: `targetReg = x8` is rejected fail-closed with `.sretAliasedX8`,
    AND if unchecked execution runs `ADD X8, SP, #0`, the function pointer `0x401000`
    in `x8` is overwritten with the stack slot address `0xFFE0`! -/
theorem neg_ctrl_1_target_reg_aliases_x8 :
    checkTier3Arm64SretGate neg1Spec = .error .sretAliasedX8 ∧
    let stWithFnPtr : Arm64State := { posInitState with regs := fun r => if r == 8 then 0x401000 else 0 }
    let stAfterAddX8 := stepInst (stepInst stWithFnPtr (.subSpImm 32)) (.addX8SpImm 0)
    stAfterAddX8.regs REG_X8 ≠ 0x401000 ∧ stAfterAddX8.regs REG_X8 = 0xFFE0 := by
  decide

/-! ### Negative Control 2: Reloading from clobbered `x8` instead of `SP` corrupts return words -/

/-- Refutation 2: Under AAPCS64, `posCallee` is permitted to clobber `x8 := 0xDEAD`
    before returning. A buggy caller that reloads from `[X8, #0..]` instead of
    `[SP, #sretSpOff..]` reads `0` instead of `101`, whereas the verified `SP`-relative
    reload recovers the exact return word `101`. -/
theorem neg_ctrl_2_reloading_from_clobbered_x8_corrupts_result :
    let plan : Arm64SretPlan :=
      { slotBytes := 24, alignedBytes := 32, sretSpOff := 0, wordCount := 3, usesX8 := true }
    let st0 := stepInst posInitState (.subSpImm plan.alignedBytes)
    let st1 := stepInst st0 (.addX8SpImm plan.sretSpOff)
    let st2 := execAapcs64Callee st1 posCallee
    let stBuggy := execInsts st2 (emitSretXfer REG_X8 0 posSpec.dstRegs true)
    let stSound := execInsts st2 (emitSretXfer REG_SP plan.sretSpOff posSpec.dstRegs true)
    st2.regs REG_X8 = 0xDEAD ∧
    stBuggy.regs 0 ≠ 101 ∧
    stSound.regs 0 = 101 := by
  decide

/-! ### Negative Control 3: Overlapping caller stack slot corrupts live local variable -/

def neg3Spec : Tier3Arm64SretSpec :=
  { posSpec with callerLiveSlots := [{ baseOff := 8, byteSize := 16 }] }

/-- Refutation 3: If a live caller local at `[SP, #8..24)` overlaps the `sret` slot
    `[SP, #0..32)`, `checkTier3Arm64SretGate` rejects with `.aliasedSretSlot`, AND
    forcing unchecked execution overwrites the live local's value `9999` with `202`! -/
theorem neg_ctrl_3_overlapping_stack_slot_corrupts_live_local :
    checkTier3Arm64SretGate neg3Spec = .error .aliasedSretSlot ∧
    let plan : Arm64SretPlan :=
      { slotBytes := 24, alignedBytes := 32, sretSpOff := 0, wordCount := 3, usesX8 := true }
    let stLive : Arm64State := { posInitState with mem := fun a => if a == 0xFFE8 then 9999 else 0 }
    let stCorrupted := execLoweredSretCaller neg3Spec plan posCallee stLive
    stLive.mem 0xFFE8 = 9999 ∧ stCorrupted.mem 0xFFE8 = 202 ∧ stCorrupted.mem 0xFFE8 ≠ 9999 := by
  decide

/-! ### Negative Control 4: Escaping `sret` slot address becomes dangling after `ADD SP` -/

def neg4Spec : Tier3Arm64SretSpec :=
  { posSpec with callerEscape := .e2HeapStore }

/-- Refutation 4: If the caller leaks the `sret` slot address (`e2HeapStore`),
    `checkTier3Arm64SretGate` rejects fail-closed with `.escapesFrame`; if forced,
    the leaked pointer `0xFFE0` falls strictly below the restored stack pointer `0x10000`
    (dangling stack pointer). -/
theorem neg_ctrl_4_escaping_sret_address_dangling_after_sp_restore :
    checkTier3Arm64SretGate neg4Spec = .error .escapesFrame ∧
    let plan : Arm64SretPlan :=
      { slotBytes := 24, alignedBytes := 32, sretSpOff := 0, wordCount := 3, usesX8 := true }
    let leakedAddr := posInitState.sp - plan.alignedBytes + plan.sretSpOff
    let stFinal := execLoweredSretCaller neg4Spec plan posCallee posInitState
    leakedAddr < stFinal.sp := by
  decide

/-! ### Negative Control 5: Small aggregate (`≤ 16B`) & misaligned `sretSpOff` rejected -/

/-- Refutation 5: Aggregates `≤ 16` bytes belong in `x0..x1` per AAPCS64 (rejected
    with `.sretTooSmall`), and non-16-byte-aligned `sretSpOff = 8` is rejected with
    `.misalignedOffset`. -/
theorem neg_ctrl_5_small_aggregate_and_misaligned_offset_rejected :
    planSretSlot 16 0 = .error .sretTooSmall ∧
    planSretSlot 24 8 = .error .misalignedOffset ∧
    planSretSlot 0 0 = .error .invalidSize := by
  decide

/-! ### Negative Control 6: Duplicate `LDP` destination register prevented (`UNPREDICTABLE`) -/

/-- Refutation 6: When `dstRegs = [5, 5]`, `emitSretXfer` refuses to emit the
    architecturally `UNPREDICTABLE` ARM64 instruction `LDP X5, X5, [SP, #0]` and
    instead emits two sequential `LDR` instructions. -/
theorem neg_ctrl_6_duplicate_ldp_dst_reg_prevented :
    emitSretXfer REG_SP 0 [5, 5] true =
      [.ldrUoff 5 REG_SP 0, .ldrUoff 5 REG_SP 8] ∧
    noDuplicateLdp (emitSretXfer REG_SP 0 [5, 5] true) = true := by
  decide

/-! ## Section 6: Master Soundness Theorem & Axiom Audit -/

/-- Master Soundness Theorem for ARM64 Tier-3 `sret` Stack-Local Allocation
    Zero-Alias Escape Soundness & AAPCS64 `x8` ABI Preservation. -/
theorem arm64_sret_stack_local_escape_master_sound :
    -- (1) Slot planner & register validator soundness
    (∀ sizeBytes sretSpOff plan,
      planSretSlot sizeBytes sretSpOff = .ok plan →
      plan.slotBytes ≥ SRET_MIN_BYTES ∧
      plan.alignedBytes % STACK_ALIGN = 0 ∧
      plan.sretSpOff % STACK_ALIGN = 0 ∧
      plan.wordCount * WORD_BYTES ≤ plan.alignedBytes ∧
      plan.usesX8 = true) ∧
    -- (2) `ADD X8, SP, #off` preserves AAPCS64 `x0..x7`, `x19..x30`, and `targetReg ≠ x8`
    (∀ st off targetReg, targetReg ≠ REG_X8 →
      let st' := stepInst st (.addX8SpImm off)
      st'.regs REG_X8 = st.sp + off ∧
      st'.regs targetReg = st.regs targetReg ∧
      (∀ r, isAapcsArgReg r = true → st'.regs r = st.regs r) ∧
      (∀ r, isAapcsCalleeSaved r = true → st'.regs r = st.regs r)) ∧
    -- (3) 16-byte `SP` alignment at `BLR` boundary and exact `SP` restoration
    (∀ spec plan callee st,
      checkTier3Arm64SretGate spec = .ok plan →
      st.sp % STACK_ALIGN = 0 →
      (spec.allocateSlot = true → plan.alignedBytes ≤ st.sp) →
      let st0 := if spec.allocateSlot then stepInst st (.subSpImm plan.alignedBytes) else st
      (stepInst st0 (.addX8SpImm plan.sretSpOff)).sp % STACK_ALIGN = 0 ∧
      (execLoweredSretCaller spec plan callee st).sp = st.sp) ∧
    -- (4) `LDP` pair fusion never emits `UNPREDICTABLE` duplicate-destination `LDP Xt, Xt`
    (∀ baseReg dstRegs baseOff,
      noDuplicateLdp (emitSretXfer baseReg baseOff dstRegs true) = true) ∧
    -- (5) Zero-alias non-interference for all disjoint caller live stack slots
    (∀ spec plan callee st,
      checkTier3Arm64SretGate spec = .ok plan →
      callee.srcRegs.length ≤ plan.wordCount →
      ∀ otherSlot, otherSlot ∈ spec.callerLiveSlots →
      ∀ addr,
        (let spCall := if spec.allocateSlot then st.sp - plan.alignedBytes else st.sp
         spCall + otherSlot.baseOff ≤ addr ∧ addr < spCall + otherSlot.baseOff + otherSlot.byteSize) →
        (execLoweredSretCaller spec plan callee st).mem addr = st.mem addr) ∧
    -- (6) Exact value equivalence against Perceus heap-boxed return with 0 heap allocs,
    --     0 RC ops, and 0 escaped stack addresses (even under callee `x8` clobber)
    (∀ spec plan callee st,
      checkTier3Arm64SretGate spec = .ok plan →
      checkSretRegs callee.srcRegs plan.wordCount = .ok () →
      allDistinct spec.dstRegs = true →
      (∀ r, r ∈ callee.srcRegs →
        callee.srcVals (stepInst (if spec.allocateSlot then stepInst st (.subSpImm plan.alignedBytes) else st)
          (.addX8SpImm plan.sretSpOff)).regs r = callee.srcVals st.regs r) →
      let stFinal := execLoweredSretCaller spec plan callee st
      let refRes := evalRefHeapReturn st callee
      (∀ i rDst rSrc,
        listGet? spec.dstRegs i = some rDst →
        listGet? callee.srcRegs i = some rSrc →
        stFinal.regs rDst = callee.srcVals st.regs rSrc) ∧
      stFinal.heapAllocs = st.heapAllocs ∧
      stFinal.heapAllocs + 1 = refRes.heapAllocs ∧
      stFinal.rcOps = st.rcOps ∧
      stFinal.rcOps + 2 = refRes.rcOps ∧
      stFinal.escapedAddrs = st.escapedAddrs) ∧
    -- (7) Negative controls: all 6 refutations hold
    (checkTier3Arm64SretGate neg1Spec = .error .sretAliasedX8 ∧
     checkTier3Arm64SretGate neg3Spec = .error .aliasedSretSlot ∧
     checkTier3Arm64SretGate neg4Spec = .error .escapesFrame ∧
     planSretSlot 16 0 = .error .sretTooSmall ∧
     planSretSlot 24 8 = .error .misalignedOffset) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sizeBytes sretSpOff plan h
    have hs := planSretSlot_sound h
    exact ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2⟩
  · intro st off targetReg htne
    have h := addX8_preserves_abi_regs st off targetReg htne
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro spec plan callee st hgate hsp hge
    exact caller_sret_sp_aligned_and_restored spec plan callee st hgate hsp hge
  · intro baseReg dstRegs baseOff
    exact emitSretXfer_load_no_duplicate_ldp baseReg dstRegs baseOff
  · intro spec plan callee st hgate hlen otherSlot hmem addr hIn
    exact sret_zero_alias_preserves_live_slots spec plan callee st hgate hlen otherSlot hmem addr hIn
  · intro spec plan callee st hgate hcregs hdist harg
    have h := arm64_sret_exact_value_and_zero_heap_sound spec plan callee st hgate hcregs hdist harg
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · exact ⟨neg_ctrl_1_target_reg_aliases_x8.1,
           neg_ctrl_3_overlapping_stack_slot_corrupts_live_local.1,
           neg_ctrl_4_escaping_sret_address_dangling_after_sp_restore.1,
           neg_ctrl_5_small_aggregate_and_misaligned_offset_rejected.1,
           neg_ctrl_5_small_aggregate_and_misaligned_offset_rejected.2.1⟩

#print axioms arm64_sret_stack_local_escape_master_sound

end ZedVerify.Arm64SretStackLocalEscapeSound
