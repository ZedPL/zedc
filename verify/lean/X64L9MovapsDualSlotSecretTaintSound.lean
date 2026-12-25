/-!
# Soundness of 16-Byte `movaps` Dual-Slot Stack Taint & Exit-Scrub Verification

Zero-trust, self-contained Lean 4.36 formalization of `CLAUDE_AUDIT` L9/L10 in
`zed/backend/x64_full/mop_verify.zed`, `mop_verify_ct.zed`, and `mop_verify_types.zed`:
1. `movaps [rbp+off], xmm` with a secret XMM taints & marks dirty both `[off]` and `[off+8]`.
2. Loading `[off+8]` into a GPR and branching (`cmp` + `jcc`) is rejected by `verifyProg`.
3. Half-slot clear (`zeroWipe8 off` or `zeroWipe8 (off+8)`) fails the `ret` exit check.
4. Full non-interference (branch trace independence) and exit-scrub soundness hold.
5. Two concrete negative controls prove the buggy single-slot verifier leaks and misses scrub.
-/

namespace X64L9MovapsDualSlotSecretTaintSound

abbrev Word := Nat
abbrev Vec128 := Word × Word

structure ConcState where
  gpr   : Fin 16 → Word
  xmm   : Fin 16 → Vec128
  stack : Int → Word
  flags : Bool

inductive Inst where
  | movapsStore (src : Fin 16) (off : Int)
  | movapsLoad  (dst : Fin 16) (off : Int)
  | movStore8   (src : Fin 16) (off : Int)
  | movLoad8    (dst : Fin 16) (off : Int)
  | zeroWipe8   (off : Int)
  | zeroWipe16  (off : Int)
  | cmpZero     (src : Fin 16)
  | jcc         (target : Nat)
  | ret
  deriving DecidableEq, Repr

def updReg {α : Type} (f : Fin 16 → α) (r : Fin 16) (v : α) : Fin 16 → α :=
  fun i => if i = r then v else f i

def updStack (m : Int → Word) (off : Int) (v : Word) : Int → Word :=
  fun a => if a = off then v else m a

def stepConc (s : ConcState) : Inst → ConcState × Option Bool
  | .movapsStore src off => ({ s with stack := updStack (updStack s.stack off (s.xmm src).1) (off + 8) (s.xmm src).2 }, none)
  | .movapsLoad dst off => ({ s with xmm := updReg s.xmm dst (s.stack off, s.stack (off + 8)) }, none)
  | .movStore8 src off => ({ s with stack := updStack s.stack off (s.gpr src) }, none)
  | .movLoad8 dst off => ({ s with gpr := updReg s.gpr dst (s.stack off) }, none)
  | .zeroWipe8 off => ({ s with stack := updStack s.stack off 0 }, none)
  | .zeroWipe16 off => ({ s with stack := updStack (updStack s.stack off 0) (off + 8) 0 }, none)
  | .cmpZero src => ({ s with flags := decide (s.gpr src = 0) }, none)
  | .jcc _ => (s, some s.flags)
  | .ret => (s, none)

def execConc : List Inst → ConcState → ConcState × List Bool
  | [], s => (s, [])
  | ins :: rest, s =>
      let (s1, obs) := stepConc s ins
      let (sf, tr) := execConc rest s1
      match obs with
      | none   => (sf, tr)
      | some b => (sf, b :: tr)

def memSlot (off : Int) (xs : List Int) : Bool := xs.any (fun x => decide (x = off))

def setSlot (off : Int) (on : Bool) (xs : List Int) : List Int :=
  if on then (if memSlot off xs then xs else off :: xs)
  else xs.filter (fun x => !decide (x = off))

def setDualSlot (off : Int) (on : Bool) (xs : List Int) : List Int :=
  setSlot (off + 8) on (setSlot off on xs)

structure AbsState where
  gprSec      : Fin 16 → Bool
  xmmSec      : Fin 16 → Bool
  slotSec     : List Int
  dirtySpills : List Int
  flagsSec    : Bool

def slotsClean (a : AbsState) : Bool := a.slotSec.isEmpty && a.dirtySpills.isEmpty

/-- Fixed L9/L10 dual-slot verifier step (`mop_verify.zed` / `mop_verify_ct.zed`). -/
def stepAbs (a : AbsState) : Inst → Option AbsState
  | .movapsStore src off => some { a with slotSec := setDualSlot off (a.xmmSec src) a.slotSec, dirtySpills := setDualSlot off true a.dirtySpills }
  | .movapsLoad dst off => some { a with xmmSec := updReg a.xmmSec dst (memSlot off a.slotSec || memSlot (off + 8) a.slotSec) }
  | .movStore8 src off => some { a with slotSec := setSlot off (a.gprSec src) a.slotSec, dirtySpills := setSlot off true a.dirtySpills }
  | .movLoad8 dst off => some { a with gprSec := updReg a.gprSec dst (memSlot off a.slotSec) }
  | .zeroWipe8 off => some { a with slotSec := setSlot off false a.slotSec, dirtySpills := setSlot off false a.dirtySpills }
  | .zeroWipe16 off => some { a with slotSec := setDualSlot off false a.slotSec, dirtySpills := setDualSlot off false a.dirtySpills }
  | .cmpZero src => some { a with flagsSec := a.gprSec src }
  | .jcc _ => if a.flagsSec then none else some a
  | .ret => if slotsClean a then some a else none

def verifyProg : List Inst → AbsState → Option AbsState
  | [], a => some a
  | ins :: rest, a => match stepAbs a ins with | none => none | some a1 => verifyProg rest a1

/-- Buggy pre-L9/L10 verifier treating 16-byte `movaps` as a single 8-byte slot `[off]`. -/
def stepAbsBuggy (a : AbsState) : Inst → Option AbsState
  | .movapsStore src off => some { a with slotSec := setSlot off (a.xmmSec src) a.slotSec, dirtySpills := setSlot off true a.dirtySpills }
  | .movapsLoad dst off => some { a with xmmSec := updReg a.xmmSec dst (memSlot off a.slotSec) }
  | ins => stepAbs a ins

def verifyProgBuggy : List Inst → AbsState → Option AbsState
  | [], a => some a
  | ins :: rest, a => match stepAbsBuggy a ins with | none => none | some a1 => verifyProgBuggy rest a1

/-! ### Slot-List Lemmas -/

private theorem memSlot_filter_ne (a off : Int) (xs : List Int) :
    memSlot a (xs.filter (fun x => !decide (x = off))) =
      (if a = off then false else memSlot a xs) := by
  induction xs with
  | nil => simp [memSlot]
  | cons x tl ih =>
      by_cases hxo : x = off
      · subst hxo; simp [memSlot] at ih ⊢
        by_cases ha : a = x
        · subst ha; simp
        · have hxa : x ≠ a := fun h => ha h.symm; simpa [ha, hxa] using ih
      · simp [memSlot, hxo] at ih ⊢
        by_cases hxa : x = a
        · subst hxa; simp [hxo]
        · simpa [hxa] using ih

theorem memSlot_setSlot (a off : Int) (on : Bool) (xs : List Int) :
    memSlot a (setSlot off on xs) = if a = off then on else memSlot a xs := by
  cases on
  · simp [setSlot, memSlot_filter_ne]
  · simp only [setSlot, ↓reduceIte]
    split
    · rename_i hmem
      by_cases ha : a = off
      · subst ha; simp [hmem]
      · simp [ha]
    · by_cases ha : a = off
      · subst ha; simp [memSlot]
      · have hoa : off ≠ a := fun h => ha h.symm; simp [memSlot, ha, hoa]

theorem memSlot_setDualSlot (a off : Int) (on : Bool) (xs : List Int) :
    memSlot a (setDualSlot off on xs) =
      if a = off ∨ a = off + 8 then on else memSlot a xs := by
  unfold setDualSlot; rw [memSlot_setSlot, memSlot_setSlot]
  by_cases h2 : a = off + 8
  · simp [h2]
  · by_cases h1 : a = off
    · simp [h1]
    · simp [h1, h2]

theorem memSlot_eq_false_of_isEmpty {xs : List Int} (h : xs.isEmpty = true) (off : Int) :
    memSlot off xs = false := by
  cases xs with | nil => rfl | cons _ _ => simp at h

theorem slotsClean_spec {a : AbsState} (h : slotsClean a = true) (off : Int) :
    memSlot off a.slotSec = false ∧ memSlot off a.dirtySpills = false := by
  unfold slotsClean at h; simp only [Bool.and_eq_true] at h
  exact ⟨memSlot_eq_false_of_isEmpty h.1 off, memSlot_eq_false_of_isEmpty h.2 off⟩

theorem isEmpty_false_of_memSlot {xs : List Int} {off : Int} (h : memSlot off xs = true) :
    xs.isEmpty = false := by
  cases xs with | nil => simp [memSlot] at h | cons _ _ => rfl

/-! ### Relational Non-Interference & Exit-Scrub Invariants -/

structure LowEq (a : AbsState) (s₁ s₂ : ConcState) : Prop where
  gprEq   : ∀ r, a.gprSec r = false → s₁.gpr r = s₂.gpr r
  xmmEq   : ∀ x, a.xmmSec x = false → s₁.xmm x = s₂.xmm x
  stackEq : ∀ off, memSlot off a.slotSec = false → s₁.stack off = s₂.stack off
  flagsEq : a.flagsSec = false → s₁.flags = s₂.flags

def ScrubInv (s₀ : ConcState) (a : AbsState) (s : ConcState) : Prop :=
  ∀ off, memSlot off a.dirtySpills = false → s.stack off = 0 ∨ s.stack off = s₀.stack off

/-! ### Main Mechanized Theorems -/

/-- **Theorem 1**: `movapsStore` of a secret XMM taints & marks dirty both `[off]` and `[off+8]`. -/
theorem movapsStore_taints_dual_slots
    (a : AbsState) (src : Fin 16) (off : Int) (hsec : a.xmmSec src = true) :
    ∃ a', stepAbs a (.movapsStore src off) = some a' ∧
      memSlot off a'.slotSec = true ∧ memSlot (off + 8) a'.slotSec = true ∧
      memSlot off a'.dirtySpills = true ∧ memSlot (off + 8) a'.dirtySpills = true ∧
      (∀ k, k ≠ off → k ≠ off + 8 → memSlot k a'.slotSec = memSlot k a.slotSec) := by
  refine ⟨_, rfl, by simp [hsec, memSlot_setDualSlot], by simp [hsec, memSlot_setDualSlot],
    by simp [memSlot_setDualSlot], by simp [memSlot_setDualSlot], ?_⟩
  intro k hk1 hk2; simp [memSlot_setDualSlot, hk1, hk2]

/-- **Theorem 2**: Single-step non-interference preservation and observation equality. -/
theorem stepAbs_preserves_lowEq
    {a a' : AbsState} {s₁ s₂ : ConcState} {ins : Inst}
    (hstep : stepAbs a ins = some a') (hlow : LowEq a s₁ s₂) :
    LowEq a' (stepConc s₁ ins).1 (stepConc s₂ ins).1 ∧
      (stepConc s₁ ins).2 = (stepConc s₂ ins).2 := by
  cases ins with
  | movapsStore src off =>
      injection hstep with ha; subst ha
      refine ⟨⟨hlow.gprEq, hlow.xmmEq, ?_, hlow.flagsEq⟩, rfl⟩
      intro k hk; simp only [stepConc, updStack]; rw [memSlot_setDualSlot] at hk
      by_cases hk2 : k = off + 8
      · have hx := hlow.xmmEq src (by simpa [hk2] using hk); simp [hk2, hx]
      · by_cases hk1 : k = off
        · have hx := hlow.xmmEq src (by simpa [hk1] using hk); simp [hk1, hx]
        · simp [hk1, hk2, hlow.stackEq k (by simpa [hk1, hk2] using hk)]
  | movapsLoad dst off =>
      injection hstep with ha; subst ha
      refine ⟨⟨hlow.gprEq, ?_, hlow.stackEq, hlow.flagsEq⟩, rfl⟩
      intro x hx; simp only [stepConc, updReg]
      by_cases hxd : x = dst
      · subst hxd; simp only [updReg, ↓reduceIte, Bool.or_eq_false_iff] at hx ⊢
        rw [hlow.stackEq off hx.1, hlow.stackEq (off + 8) hx.2]
      · simp only [updReg, hxd, ↓reduceIte] at hx ⊢; exact hlow.xmmEq x hx
  | movStore8 src off =>
      injection hstep with ha; subst ha
      refine ⟨⟨hlow.gprEq, hlow.xmmEq, ?_, hlow.flagsEq⟩, rfl⟩
      intro k hk; simp only [stepConc, updStack]; rw [memSlot_setSlot] at hk
      by_cases hk1 : k = off
      · simp [hk1, hlow.gprEq src (by simpa [hk1] using hk)]
      · simp [hk1, hlow.stackEq k (by simpa [hk1] using hk)]
  | movLoad8 dst off =>
      injection hstep with ha; subst ha
      refine ⟨⟨?_, hlow.xmmEq, hlow.stackEq, hlow.flagsEq⟩, rfl⟩
      intro r hr; simp only [stepConc, updReg]
      by_cases hrd : r = dst
      · subst hrd; simp only [updReg, ↓reduceIte] at hr ⊢; exact hlow.stackEq off hr
      · simp only [updReg, hrd, ↓reduceIte] at hr ⊢; exact hlow.gprEq r hr
  | zeroWipe8 off =>
      injection hstep with ha; subst ha
      refine ⟨⟨hlow.gprEq, hlow.xmmEq, ?_, hlow.flagsEq⟩, rfl⟩
      intro k hk; simp only [stepConc, updStack]; rw [memSlot_setSlot] at hk
      by_cases hk1 : k = off
      · simp [hk1]
      · simp [hk1, hlow.stackEq k (by simpa [hk1] using hk)]
  | zeroWipe16 off =>
      injection hstep with ha; subst ha
      refine ⟨⟨hlow.gprEq, hlow.xmmEq, ?_, hlow.flagsEq⟩, rfl⟩
      intro k hk; simp only [stepConc, updStack]; rw [memSlot_setDualSlot] at hk
      by_cases hk2 : k = off + 8
      · simp [hk2]
      · by_cases hk1 : k = off
        · simp [hk1]
        · simp [hk1, hk2, hlow.stackEq k (by simpa [hk1, hk2] using hk)]
  | cmpZero src =>
      injection hstep with ha; subst ha
      refine ⟨⟨hlow.gprEq, hlow.xmmEq, hlow.stackEq, ?_⟩, rfl⟩
      intro hf; simp only [stepConc]; rw [hlow.gprEq src hf]
  | jcc _ =>
      simp only [stepAbs] at hstep; split at hstep
      · contradiction
      · injection hstep with ha; subst ha
        have hff : a.flagsSec = false := by cases h : a.flagsSec <;> simp_all
        exact ⟨hlow, by simp [stepConc, hlow.flagsEq hff]⟩
  | ret =>
      simp only [stepAbs] at hstep; split at hstep
      · injection hstep with ha; subst ha; exact ⟨hlow, rfl⟩
      · contradiction

/-- **Theorem 3**: Single-step exit-scrub invariant preservation. -/
theorem stepAbs_preserves_scrubInv
    {s₀ s : ConcState} {a a' : AbsState} {ins : Inst}
    (hstep : stepAbs a ins = some a') (hinv : ScrubInv s₀ a s) :
    ScrubInv s₀ a' (stepConc s ins).1 := by
  cases ins with
  | movapsStore src off =>
      injection hstep with ha; subst ha
      intro k hk; rw [memSlot_setDualSlot] at hk
      by_cases hk2 : k = off + 8
      · simp [hk2] at hk
      · by_cases hk1 : k = off
        · simp [hk1] at hk
        · simp only [stepConc, updStack, hk1, hk2, ↓reduceIte]
          exact hinv k (by simpa [hk1, hk2] using hk)
  | movapsLoad _ _ => injection hstep with ha; subst ha; exact hinv
  | movStore8 src off =>
      injection hstep with ha; subst ha
      intro k hk; rw [memSlot_setSlot] at hk
      by_cases hk1 : k = off
      · simp [hk1] at hk
      · simp only [stepConc, updStack, hk1, ↓reduceIte]
        exact hinv k (by simpa [hk1] using hk)
  | movLoad8 _ _ => injection hstep with ha; subst ha; exact hinv
  | zeroWipe8 off =>
      injection hstep with ha; subst ha
      intro k hk; rw [memSlot_setSlot] at hk
      by_cases hk1 : k = off
      · left; simp [stepConc, updStack, hk1]
      · simp only [stepConc, updStack, hk1, ↓reduceIte]
        exact hinv k (by simpa [hk1] using hk)
  | zeroWipe16 off =>
      injection hstep with ha; subst ha
      intro k hk; rw [memSlot_setDualSlot] at hk
      by_cases hk2 : k = off + 8
      · left; simp [stepConc, updStack, hk2]
      · by_cases hk1 : k = off
        · left; simp [stepConc, updStack, hk1]
        · simp only [stepConc, updStack, hk1, hk2, ↓reduceIte]
          exact hinv k (by simpa [hk1, hk2] using hk)
  | cmpZero _ => injection hstep with ha; subst ha; exact hinv
  | jcc _ =>
      simp only [stepAbs] at hstep; split at hstep
      · contradiction
      · injection hstep with ha; subst ha; exact hinv
  | ret =>
      simp only [stepAbs] at hstep; split at hstep
      · injection hstep with ha; subst ha; exact hinv
      · contradiction

/-- **Theorem 4**: Multi-step constant-time soundness (identical branch observation traces). -/
theorem verifyProg_ct_sound
    (prog : List Inst) {a a' : AbsState} {s₁ s₂ : ConcState}
    (hver : verifyProg prog a = some a') (hlow : LowEq a s₁ s₂) :
    LowEq a' (execConc prog s₁).1 (execConc prog s₂).1 ∧
      (execConc prog s₁).2 = (execConc prog s₂).2 := by
  induction prog generalizing a s₁ s₂ with
  | nil => injection hver with ha; subst ha; exact ⟨hlow, rfl⟩
  | cons ins rest ih =>
      simp only [verifyProg] at hver
      cases hst : stepAbs a ins with
      | none => simp [hst] at hver
      | some a1 =>
          simp only [hst] at hver
          have ⟨hlow1, hobs⟩ := stepAbs_preserves_lowEq hst hlow
          have ⟨hlowf, htr⟩ := ih hver hlow1
          simp only [execConc]; rw [hobs]
          cases (stepConc s₂ ins).2 with
          | none => exact ⟨hlowf, htr⟩
          | some b => exact ⟨hlowf, by simp [htr]⟩

/-- **Theorem 5**: Multi-step exit-scrub soundness at `ret`. -/
theorem verifyProg_exit_scrub_sound
    (prog : List Inst) {a a' : AbsState} {s₀ s₁ s₂ : ConcState}
    (hver : verifyProg (prog ++ [.ret]) a = some a')
    (hinv : ScrubInv s₀ a s₁) (hlow : LowEq a s₁ s₂) :
    (∀ off, (execConc (prog ++ [.ret]) s₁).1.stack off = 0 ∨
            (execConc (prog ++ [.ret]) s₁).1.stack off = s₀.stack off) ∧
      (∀ off, (execConc (prog ++ [.ret]) s₁).1.stack off =
              (execConc (prog ++ [.ret]) s₂).1.stack off) := by
  have hsplit : ∀ p a0 s0, verifyProg (p ++ [.ret]) a0 = some a' →
      ScrubInv s₀ a0 s0 →
      ScrubInv s₀ a' (execConc (p ++ [.ret]) s0).1 ∧ slotsClean a' = true := by
    intro p; induction p with
    | nil =>
        intro a0 s0 hv hi; simp only [List.nil_append, verifyProg, stepAbs] at hv
        by_cases hcl : slotsClean a0 = true
        · simp only [hcl, ↓reduceIte] at hv; injection hv with ha; subst ha; exact ⟨hi, hcl⟩
        · simp [hcl] at hv
    | cons ins rest ih =>
        intro a0 s0 hv hi; simp only [List.cons_append, verifyProg] at hv
        cases hst : stepAbs a0 ins with
        | none => simp [hst] at hv
        | some a1 =>
            simp only [hst] at hv
            have ⟨hif, hcl⟩ := ih a1 (stepConc s0 ins).1 hv (stepAbs_preserves_scrubInv hst hi)
            simp only [List.cons_append, execConc]
            cases (stepConc s0 ins).2 <;> exact ⟨hif, hcl⟩
  have ⟨hscrub, hclean⟩ := hsplit prog a s₁ hver hinv
  have ⟨hlowf, _⟩ := verifyProg_ct_sound (prog ++ [.ret]) hver hlow
  exact ⟨fun off => hscrub off (slotsClean_spec hclean off).2,
         fun off => hlowf.stackEq off (slotsClean_spec hclean off).1⟩

/-- **Theorem 6**: Branching on upper 8 bytes `[off+8]` of a 16-byte secret is rejected. -/
theorem branch_on_upper_8_bytes_rejected
    (a : AbsState) (src dst : Fin 16) (off : Int) (target : Nat)
    (hsec : a.xmmSec src = true) :
    verifyProg
      [.movapsStore src off, .movLoad8 dst (off + 8), .cmpZero dst, .jcc target] a = none := by
  simp [verifyProg, stepAbs, hsec, memSlot_setDualSlot, updReg]

/-- **Theorem 7**: Half-slot clear (lower-only or upper-only) fails the `ret` exit check. -/
theorem partial_slot_clear_fails_exit_check
    (a : AbsState) (src : Fin 16) (off : Int) (hsec : a.xmmSec src = true) :
    verifyProg [.movapsStore src off, .zeroWipe8 off, .ret] a = none ∧
      verifyProg [.movapsStore src off, .zeroWipe8 (off + 8), .ret] a = none := by
  have hne1 : off + 8 ≠ off := by omega
  have hne2 : off ≠ off + 8 := by omega
  constructor
  · have hmem : memSlot (off + 8) (setSlot off false (setDualSlot off true a.slotSec)) = true := by
      rw [memSlot_setSlot, memSlot_setDualSlot]; simp [hne1]
    simp [verifyProg, stepAbs, hsec, slotsClean, isEmpty_false_of_memSlot hmem]
  · have hmem : memSlot off (setSlot (off + 8) false (setDualSlot off true a.slotSec)) = true := by
      rw [memSlot_setSlot, memSlot_setDualSlot]; simp [hne2]
    simp [verifyProg, stepAbs, hsec, slotsClean, isEmpty_false_of_memSlot hmem]

/-- **Theorem 8**: Positive control — full dual-slot wipe passes `ret` and zeroes both slots. -/
theorem full_dual_slot_wipe_passes_exit_check
    (src : Fin 16) (off : Int) (s : ConcState) :
    let a0 : AbsState := ⟨fun _ => false, fun x => decide (x = src), [], [], false⟩
    (verifyProg [.movapsStore src off, .zeroWipe16 off, .ret] a0).isSome = true ∧
      (execConc [.movapsStore src off, .zeroWipe16 off, .ret] s).1.stack off = 0 ∧
      (execConc [.movapsStore src off, .zeroWipe16 off, .ret] s).1.stack (off + 8) = 0 := by
  have hne : off ≠ off + 8 := by omega
  exact ⟨by simp [verifyProg, stepAbs, setDualSlot, setSlot, memSlot, slotsClean, hne],
         by simp [execConc, stepConc, updStack, hne],
         by simp [execConc, stepConc, updStack]⟩

/-! ### Concrete Negative-Control Counterexamples (Buggy Single-Slot Verifier) -/

private def initSecretXmm0Abs : AbsState :=
  ⟨fun _ => false, fun x => decide (x = 0), [], [], false⟩

private def mkSecretXmm0State (lo hi : Word) : ConcState :=
  ⟨fun _ => 0, fun x => if x = 0 then (lo, hi) else (0, 0), fun _ => 0, false⟩

/-- **Theorem 9 (Negative Control #1)**: Buggy single-slot verifier accepts an upper-8-byte
    secret branch leak (`[true] ≠ [false]`), while the fixed L9/L10 verifier rejects it. -/
theorem buggy_single_slot_leaks_upper_branch :
    let prog : List Inst := [.movapsStore 0 (-16), .movLoad8 0 (-8), .cmpZero 0, .jcc 1]
    let s₁ := mkSecretXmm0State 0 0
    let s₂ := mkSecretXmm0State 0 1
    LowEq initSecretXmm0Abs s₁ s₂ ∧
      (verifyProgBuggy prog initSecretXmm0Abs).isSome = true ∧
      (execConc prog s₁).2 ≠ (execConc prog s₂).2 ∧
      verifyProg prog initSecretXmm0Abs = none := by
  refine ⟨⟨fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ => rfl⟩, by decide, by decide,
    branch_on_upper_8_bytes_rejected initSecretXmm0Abs 0 0 (-16) 1 (by decide)⟩
  intro x hx; have hx0 : x ≠ 0 := by simpa [initSecretXmm0Abs] using hx
  simp [mkSecretXmm0State, hx0]

/-- **Theorem 10 (Negative Control #2)**: Buggy single-slot verifier accepts half-slot clear
    at `ret` leaving secret upper 64 bits (`42 ≠ 0`) at `[-8]`, while L9/L10 rejects it. -/
theorem buggy_single_slot_misses_upper_scrub :
    let prog : List Inst := [.movapsStore 0 (-16), .zeroWipe8 (-16), .ret]
    let s := mkSecretXmm0State 17 42
    (verifyProgBuggy prog initSecretXmm0Abs).isSome = true ∧
      (execConc prog s).1.stack (-8) = 42 ∧
      verifyProg prog initSecretXmm0Abs = none :=
  ⟨by decide, rfl, (partial_slot_clear_fails_exit_check initSecretXmm0Abs 0 (-16) (by decide)).1⟩

end X64L9MovapsDualSlotSecretTaintSound

#print axioms X64L9MovapsDualSlotSecretTaintSound.movapsStore_taints_dual_slots
#print axioms X64L9MovapsDualSlotSecretTaintSound.stepAbs_preserves_lowEq
#print axioms X64L9MovapsDualSlotSecretTaintSound.stepAbs_preserves_scrubInv
#print axioms X64L9MovapsDualSlotSecretTaintSound.verifyProg_ct_sound
#print axioms X64L9MovapsDualSlotSecretTaintSound.verifyProg_exit_scrub_sound
#print axioms X64L9MovapsDualSlotSecretTaintSound.branch_on_upper_8_bytes_rejected
#print axioms X64L9MovapsDualSlotSecretTaintSound.partial_slot_clear_fails_exit_check
#print axioms X64L9MovapsDualSlotSecretTaintSound.full_dual_slot_wipe_passes_exit_check
#print axioms X64L9MovapsDualSlotSecretTaintSound.buggy_single_slot_leaks_upper_branch
#print axioms X64L9MovapsDualSlotSecretTaintSound.buggy_single_slot_misses_upper_scrub
