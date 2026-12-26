/-
  Wave 65 — Symbolic Parallel-Copy Verifier Soundness: Live-Through Disjointness &
  8-Byte-Aligned Stack-Slot Isolation on x86-64 and ARM64 (CLAUDE_AUDIT B20)
  (`verify/lean/BackendB20ParCopyLiveThroughDisjointSound.lean`).

  Aligned with `zed/backend/x64_full/par_copy_verify.zed` and
  `zed/backend/arm64_full/phi_moves_verify.zed`.
  Proves soundness of the B20-hardened symbolic parallel-copy verifier on x86-64 and ARM64:
    1. Rejects live-through overwrites unless self-move (`dst = src`), and checks live-through
       preservation unconditionally (closing the `!dst_set.contains(lk)` bypass).
    2. Enforces 8-byte alignment (`off % 8 = 0`) on all stack spill slots in specs and emitted
       instructions, proving byte-level disjointness (`[o1, o1+8) ∩ [o2, o2+8) = ∅`) in a
       byte-addressable concrete stack machine model.
    3. Includes executable concrete counterexamples (`rfl` / `decide`) proving a legacy
       verifier lacking either invariant falsely accepts corrupting programs on x64 and ARM64.

  Zero external dependencies (pure Lean 4 `Init`). Zero `sorry`/`admit`/`axiom`/`unsafe`/
  `partial`/`native_decide`. Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.BackendB20ParCopyLiveThroughDisjointSound

/-! === Part 1: Dual-ISA Machine Locations & 8-Byte Stack-Slot Disjointness === -/

inductive Isa where | x64 | arm64 deriving DecidableEq, Repr
def Isa.gprCount : Isa → Nat | .x64 => 16 | .arm64 => 31
def Isa.fpCount  : Isa → Nat | .x64 => 16 | .arm64 => 32
inductive Loc where | gpr (r : Nat) | fp (r : Nat) | spill (off : Int) | flags
  deriving DecidableEq, Repr
inductive Src where | loc (l : Loc) | imm (v : Int) deriving DecidableEq, Repr
def isAligned8 (off : Int) : Bool := off % 8 == 0
def byteInSlot (off b : Int) : Prop := off ≤ b ∧ b < off + 8
def slotsDisjoint (o1 o2 : Int) : Prop := ∀ b, ¬ (byteInSlot o1 b ∧ byteInSlot o2 b)
theorem aligned8_distinct_disjoint {o1 o2 : Int}
    (h1 : isAligned8 o1 = true) (h2 : isAligned8 o2 = true) (hne : o1 ≠ o2) :
    slotsDisjoint o1 o2 := by
  intro b ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩; simp only [isAligned8, beq_iff_eq] at h1 h2; omega
theorem overlap_not_disjoint {o1 o2 : Int} (hlo : o1 < o2) (hhi : o2 < o1 + 8) :
    ¬ slotsDisjoint o1 o2 := fun h => h o2 ⟨⟨by omega, hhi⟩, ⟨by omega, by omega⟩⟩
def isValidLoc (isa : Isa) : Loc → Bool
  | .gpr r => r < isa.gprCount | .fp r => r < isa.fpCount
  | .spill off => isAligned8 off | .flags => true

/-- Writable destinations exclude `rsp`/`rbp` on x64, `sp`/`zr` (`31`) on ARM64, and flags. -/
def isWritableDst (isa : Isa) : Loc → Bool
  | .gpr r => r < isa.gprCount && !(isa == .x64 && (r == 4 || r == 5))
  | .fp r => r < isa.fpCount | .spill off => isAligned8 off | .flags => false
def isValidSrc (isa : Isa) : Src → Bool
  | .loc .flags => false | .loc l => isValidLoc isa l | .imm _ => true
def isScratch : Isa → Loc → Bool
  | .x64, .gpr r => r == 10 || r == 11 | .x64, .fp r => r == 14 || r == 15
  | .arm64, .gpr r => r == 16 || r == 17 | .arm64, .fp r => r == 30 || r == 31
  | _, _ => false

/-! === Part 2: Byte-Addressable Concrete Machine State & Isolation Lemmas === -/

abbrev Word (Byte : Type) := Fin 8 → Byte
def read8 {Byte : Type} (mem : Int → Byte) (off : Int) : Word Byte :=
  fun i => mem (off + (i.val : Int))
def write8 {Byte : Type} (mem : Int → Byte) (off : Int) (w : Word Byte) : Int → Byte :=
  fun b => if h : off ≤ b ∧ b < off + 8 then w ⟨(b - off).toNat, by omega⟩ else mem b
theorem read8_write8_same {Byte : Type} (mem : Int → Byte) (off : Int) (w : Word Byte) :
    read8 (write8 mem off w) off = w := by
  funext i; have hi : i.val < 8 := i.isLt
  have hc : off ≤ off + (i.val : Int) ∧ off + (i.val : Int) < off + 8 := by omega
  simp only [read8, write8]; split
  · congr 1; apply Fin.ext; dsimp; omega
  · contradiction
theorem read8_write8_disjoint {Byte : Type} (mem : Int → Byte) {o1 o2 : Int} (w : Word Byte)
    (hd : slotsDisjoint o1 o2) : read8 (write8 mem o1 w) o2 = read8 mem o2 := by
  funext i; have hi : i.val < 8 := i.isLt
  have hn : ¬ (o1 ≤ o2 + (i.val : Int) ∧ o2 + (i.val : Int) < o1 + 8) :=
    fun h1 => hd (o2 + (i.val : Int)) ⟨h1, ⟨by omega, by omega⟩⟩
  simp only [read8, write8]; split
  · exact absurd ‹_› hn
  · rfl
structure MachState (Byte : Type) where
  gpr     : Nat → Word Byte
  fp      : Nat → Word Byte
  stack   : Int → Byte
  flags   : Word Byte
  immWord : Int → Word Byte
def readLoc {Byte : Type} (m : MachState Byte) : Loc → Word Byte
  | .gpr r => m.gpr r | .fp r => m.fp r | .spill off => read8 m.stack off | .flags => m.flags
def writeLoc {Byte : Type} (m : MachState Byte) (l : Loc) (w : Word Byte) : MachState Byte :=
  match l with
  | .gpr r     => { m with gpr := fun k => if k == r then w else m.gpr k }
  | .fp r      => { m with fp := fun k => if k == r then w else m.fp k }
  | .spill off => { m with stack := write8 m.stack off w }
  | .flags     => { m with flags := w }
def evalSrc {Byte : Type} (m : MachState Byte) : Src → Word Byte
  | .loc l => readLoc m l | .imm v => m.immWord v
theorem writeLoc_immWord {Byte : Type} (m : MachState Byte) (l : Loc) (w : Word Byte) :
    (writeLoc m l w).immWord = m.immWord := by cases l <;> rfl
theorem readLoc_writeLoc_same {Byte : Type} (m : MachState Byte) (l : Loc) (w : Word Byte) :
    readLoc (writeLoc m l w) l = w := by
  cases l with
  | gpr _ | fp _ => simp [readLoc, writeLoc]
  | spill off => exact read8_write8_same m.stack off w
  | flags => rfl
theorem readLoc_writeLoc_ne {Byte : Type} (isa : Isa) (m : MachState Byte)
    {l1 l2 : Loc} (w : Word Byte)
    (hv1 : isValidLoc isa l1 = true) (hv2 : isValidLoc isa l2 = true) (hne : l1 ≠ l2) :
    readLoc (writeLoc m l1 w) l2 = readLoc m l2 := by
  cases l1 <;> cases l2 <;> simp only [readLoc, writeLoc]
  · simp only [beq_iff_eq]; have hr : _ ≠ _ := fun h => hne (congrArg Loc.gpr h); simp [Ne.symm hr]
  · simp only [beq_iff_eq]; have hr : _ ≠ _ := fun h => hne (congrArg Loc.fp h); simp [Ne.symm hr]
  · exact read8_write8_disjoint m.stack w
      (aligned8_distinct_disjoint hv1 hv2 (fun h => hne (congrArg Loc.spill h)))
  · exact absurd rfl hne

/-! === Part 3: Edge-Transfer IR, Concrete & Symbolic Semantics === -/

inductive EdgeInst where
  | mov (dst src : Loc) | movImm (dst : Loc) (v : Int)
  | xchg (a b : Loc) | clobberFlags | nop
  deriving DecidableEq, Repr
def instWellFormed (isa : Isa) : EdgeInst → Bool
  | .mov dst src  => isWritableDst isa dst && isValidSrc isa (.loc src)
  | .movImm dst _ => isWritableDst isa dst
  | .xchg (.gpr a) (.gpr b) =>
      isa == .x64 && isWritableDst isa (.gpr a) && isWritableDst isa (.gpr b)
  | .xchg _ _ => false | .clobberFlags => true | .nop => true
def execInst {Byte : Type} (m : MachState Byte) : EdgeInst → MachState Byte
  | .mov dst src  => writeLoc m dst (readLoc m src)
  | .movImm dst v => writeLoc m dst (m.immWord v)
  | .xchg a b     => writeLoc (writeLoc m a (readLoc m b)) b (readLoc m a)
  | .clobberFlags => writeLoc m .flags (m.immWord 0)
  | .nop          => m
def execProg {Byte : Type} (m : MachState Byte) : List EdgeInst → MachState Byte
  | [] => m | i :: is => execProg (execInst m i) is
inductive SymVal where | init (l : Loc) | imm (v : Int) | uninit | clobbered
  deriving DecidableEq, Repr
abbrev SymState := Loc → SymVal
def symSet (st : SymState) (dst : Loc) (v : SymVal) : SymState :=
  fun l => if l == dst then v else st l
def symReadable : SymVal → Bool | .init _ => true | .imm _ => true | _ => false
def stepSym (isa : Isa) (st : SymState) (ins : EdgeInst) : Option SymState :=
  if !instWellFormed isa ins then none else
  match ins with
  | .mov dst src  => if symReadable (st src) then some (symSet st dst (st src)) else none
  | .movImm dst v => some (symSet st dst (.imm v))
  | .xchg a b     =>
      if symReadable (st a) && symReadable (st b) then
        some (symSet (symSet st a (st b)) b (st a))
      else none
  | .clobberFlags => some (symSet st .flags .clobbered)
  | .nop          => some st
def execSym (isa : Isa) (st : SymState) : List EdgeInst → Option SymState
  | [] => some st
  | i :: is => match stepSym isa st i with | none => none | some st' => execSym isa st' is
def SymAgrees {Byte : Type} (isa : Isa) (m0 m : MachState Byte) (st : SymState) : Prop :=
  m.immWord = m0.immWord ∧
  ∀ l, isValidLoc isa l = true →
    match st l with
    | .init l0 => isValidLoc isa l0 = true ∧ readLoc m l = readLoc m0 l0
    | .imm v   => readLoc m l = m0.immWord v | _ => True
theorem isWritableDst_valid {isa : Isa} {l : Loc} (h : isWritableDst isa l = true) :
    isValidLoc isa l = true := by
  cases l with
  | gpr _ => simp only [isWritableDst, Bool.and_eq_true] at h; exact h.1
  | fp _ | spill _ => exact h | flags => cases h
theorem isValidSrc_loc_valid {isa : Isa} {l : Loc} (h : isValidSrc isa (.loc l) = true) :
    isValidLoc isa l = true := by
  cases l with | flags => cases h | gpr _ | fp _ | spill _ => exact h
theorem symAgrees_write {Byte : Type} {isa : Isa} {m0 m : MachState Byte} {st : SymState}
    (hag : SymAgrees isa m0 m st) {dst : Loc} (hdv : isValidLoc isa dst = true)
    (w : Word Byte) (sv : SymVal)
    (hm : match sv with
      | .init l0 => isValidLoc isa l0 = true ∧ w = readLoc m0 l0
      | .imm v   => w = m0.immWord v | _ => True) :
    SymAgrees isa m0 (writeLoc m dst w) (symSet st dst sv) := by
  refine ⟨by rw [writeLoc_immWord, hag.1], fun l hlv => ?_⟩
  by_cases hEq : l = dst
  · subst hEq; simp only [symSet, beq_self_eq_true, ↓reduceIte, readLoc_writeLoc_same]; exact hm
  · have hne : (l == dst) = false := beq_false_of_ne hEq
    simp only [symSet, hne, Bool.false_eq_true, ↓reduceIte]
    rw [readLoc_writeLoc_ne isa m w hdv hlv (Ne.symm hEq)]; exact hag.2 l hlv
theorem symAgrees_copy {Byte : Type} {isa : Isa} {m0 m1 m : MachState Byte} {st1 st : SymState}
    (hag1 : SymAgrees isa m0 m1 st1) (hag : SymAgrees isa m0 m st)
    {dst src : Loc} (hdv : isValidLoc isa dst = true) (hsv : isValidLoc isa src = true)
    (hr : symReadable (st src) = true) :
    SymAgrees isa m0 (writeLoc m1 dst (readLoc m src)) (symSet st1 dst (st src)) := by
  have hsrc := hag.2 src hsv
  cases hst : st src with
  | init l0 => rw [hst] at hsrc; exact symAgrees_write hag1 hdv _ (.init l0) hsrc
  | imm v   => rw [hst] at hsrc; exact symAgrees_write hag1 hdv _ (.imm v) hsrc
  | uninit | clobbered => simp [hst, symReadable] at hr
theorem stepSym_sound {Byte : Type} {isa : Isa} {m0 m : MachState Byte} {st st' : SymState}
    {ins : EdgeInst} (hag : SymAgrees isa m0 m st) (hstep : stepSym isa st ins = some st') :
    SymAgrees isa m0 (execInst m ins) st' := by
  unfold stepSym at hstep
  cases hwf : instWellFormed isa ins with
  | false => simp [hwf] at hstep
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases ins with
    | mov dst src =>
      simp only [instWellFormed, Bool.and_eq_true] at hwf
      cases hr : symReadable (st src) with
      | false => simp [hr] at hstep
      | true =>
        simp only [hr, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
        exact symAgrees_copy hag hag (isWritableDst_valid hwf.1) (isValidSrc_loc_valid hwf.2) hr
    | movImm dst v =>
      simp only [Option.some.injEq] at hstep; subst hstep
      exact symAgrees_write hag (isWritableDst_valid hwf) (m.immWord v) (.imm v) (congrFun hag.1 v)
    | xchg a b =>
      cases a <;> cases b <;> simp only [instWellFormed, Bool.and_eq_true] at hwf
      all_goals try exact absurd hwf Bool.false_ne_true
      rename_i ra rb
      cases hra : symReadable (st (.gpr ra)) <;> cases hrb : symReadable (st (.gpr rb))
      · simp [hra, hrb] at hstep
      · simp [hra, hrb] at hstep
      · simp [hra, hrb] at hstep
      · simp only [hra, hrb, Bool.and_self, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
        have hav := isWritableDst_valid hwf.1.2; have hbv := isWritableDst_valid hwf.2
        exact symAgrees_copy (symAgrees_copy hag hag hav hbv hrb) hag hbv hav hra
    | clobberFlags =>
      simp only [Option.some.injEq] at hstep; subst hstep
      exact symAgrees_write hag rfl (m.immWord 0) .clobbered trivial
    | nop => simp only [Option.some.injEq] at hstep; subst hstep; exact hag
theorem execSym_sound {Byte : Type} {isa : Isa} {m0 : MachState Byte} (prog : List EdgeInst) :
    ∀ {m : MachState Byte} {st st' : SymState},
      SymAgrees isa m0 m st → execSym isa st prog = some st' →
      SymAgrees isa m0 (execProg m prog) st' := by
  induction prog with
  | nil => intro m st st' hag h; simp only [execSym, Option.some.injEq] at h; subst h; exact hag
  | cons i is ih =>
    intro m st st' hag h; simp only [execSym] at h
    cases hs : stepSym isa st i with
    | none => simp [hs] at h | some st1 => rw [hs] at h; exact ih (stepSym_sound hag hs) h

/-! === Part 4: B20 Parallel-Copy Spec, Verifier & Main Soundness Theorems === -/

structure ParCopySpec where
  moves       : List (Loc × Src)
  liveThrough : List Loc
  deriving DecidableEq, Repr
def expectedSym : Src → SymVal | .loc l => .init l | .imm v => .imm v
def hasNoDupDsts : List (Loc × Src) → Bool
  | [] => true | (d, _) :: rest => !rest.any (fun p => p.1 == d) && hasNoDupDsts rest

/-- B20 rule: live-through locations may only appear as destinations in self-moves (`d ← d`). -/
def liveThroughNoOverwrite (spec : ParCopySpec) : Bool :=
  spec.moves.all (fun p => !spec.liveThrough.contains p.1 || p.2 == .loc p.1)
def specValidB20 (isa : Isa) (spec : ParCopySpec) : Bool :=
  spec.moves.all (fun p => isWritableDst isa p.1 && isValidSrc isa p.2) &&
  hasNoDupDsts spec.moves && spec.liveThrough.all (isValidLoc isa) &&
  liveThroughNoOverwrite spec
def isUsedInSpec (spec : ParCopySpec) (l : Loc) : Bool :=
  spec.liveThrough.contains l || spec.moves.any (fun p => p.2 == .loc l)
def initSym (isa : Isa) (spec : ParCopySpec) : SymState :=
  fun l => if isScratch isa l && !isUsedInSpec spec l then .uninit else .init l
theorem initSym_agrees {Byte : Type} (isa : Isa) (spec : ParCopySpec) (m0 : MachState Byte) :
    SymAgrees isa m0 m0 (initSym isa spec) := by
  refine ⟨rfl, fun l hlv => ?_⟩; unfold initSym
  by_cases h : (isScratch isa l && !isUsedInSpec spec l) = true <;> simp [h, hlv]

/-- B20 postcondition: exact destinations AND unconditional live-through preservation. -/
def checkPostB20 (spec : ParCopySpec) (st : SymState) : Bool :=
  spec.moves.all (fun p => st p.1 == expectedSym p.2) &&
  spec.liveThrough.all (fun l => st l == .init l)
def verifyParCopyB20 (isa : Isa) (spec : ParCopySpec) (prog : List EdgeInst) : Bool :=
  if !specValidB20 isa spec then false
  else match execSym isa (initSym isa spec) prog with
    | none => false | some stFin => checkPostB20 spec stFin

/-- Main Soundness Theorem (CLAUDE_AUDIT B20): accepted x64/ARM64 programs guarantee
    exact destinations, unconditional live-through preservation, self-move-only live-through
    destinations, and 8-byte stack-slot disjointness across all spill slots in `spec`. -/
theorem verifyParCopyB20_sound {Byte : Type} (isa : Isa) (spec : ParCopySpec)
    (prog : List EdgeInst) (m0 : MachState Byte)
    (hok : verifyParCopyB20 isa spec prog = true) :
    let m1 := execProg m0 prog
    (∀ p ∈ spec.moves, readLoc m1 p.1 = evalSrc m0 p.2) ∧
    (∀ l ∈ spec.liveThrough, readLoc m1 l = readLoc m0 l) ∧
    (∀ p ∈ spec.moves, p.1 ∈ spec.liveThrough → p.2 = .loc p.1) ∧
    (∀ o1 o2,
      (Loc.spill o1 ∈ spec.liveThrough ∨ ∃ s, (Loc.spill o1, s) ∈ spec.moves) →
      (Loc.spill o2 ∈ spec.liveThrough ∨ ∃ s, (Loc.spill o2, s) ∈ spec.moves) →
      o1 ≠ o2 → slotsDisjoint o1 o2) := by
  unfold verifyParCopyB20 at hok
  cases hsv : specValidB20 isa spec with
  | false => simp [hsv] at hok
  | true =>
    simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hex : execSym isa (initSym isa spec) prog with
    | none => simp [hex] at hok
    | some stFin =>
      rw [hex] at hok
      have hag := execSym_sound prog (initSym_agrees isa spec m0) hex
      simp only [specValidB20, Bool.and_eq_true, List.all_eq_true] at hsv
      obtain ⟨⟨⟨hmv, _⟩, hltv⟩, hlto⟩ := hsv
      simp only [checkPostB20, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
      obtain ⟨hpostM, hpostL⟩ := hok
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        have hg := hag.2 p.1 (isWritableDst_valid (hmv p hp).1); rw [hpostM p hp] at hg
        cases hs : p.2 with
        | loc l0 => rw [hs] at hg; exact hg.2 | imm v => rw [hs] at hg; exact hg
      · intro l hl; have hg := hag.2 l (hltv l hl); rw [hpostL l hl] at hg; exact hg.2
      · intro p hp hlt
        simp only [liveThroughNoOverwrite, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hlto
        cases hlto p hp with
        | inl hnot => rw [List.contains_iff_mem.mpr hlt] at hnot; cases hnot
        | inr heq => exact heq
      · intro o1 o2 ho1 ho2 hne
        have ha1 : isAligned8 o1 = true := by
          cases ho1 with
          | inl h => exact hltv (.spill o1) h
          | inr h => obtain ⟨s, hs⟩ := h; exact (hmv (.spill o1, s) hs).1
        have ha2 : isAligned8 o2 = true := by
          cases ho2 with
          | inl h => exact hltv (.spill o2) h
          | inr h => obtain ⟨s, hs⟩ := h; exact (hmv (.spill o2, s) hs).1
        exact aligned8_distinct_disjoint ha1 ha2 hne

/-! === Part 5: Fail-Closed Rejection Theorems === -/

theorem verifyParCopyB20_rejects_liveThrough_overwrite (isa : Isa) (spec : ParCopySpec)
    (prog : List EdgeInst) {d : Loc} {s : Src}
    (hm : (d, s) ∈ spec.moves) (hl : d ∈ spec.liveThrough) (hne : s ≠ .loc d) :
    verifyParCopyB20 isa spec prog = false := by
  cases hb : verifyParCopyB20 isa spec prog with
  | false => rfl
  | true =>
    have hself := (verifyParCopyB20_sound isa spec prog
      ({ gpr := fun _ _ => (0 : Nat), fp := fun _ _ => 0, stack := fun _ => 0,
         flags := fun _ => 0, immWord := fun _ _ => 0 }) hb).2.2.1 (d, s) hm hl
    exact absurd hself hne
theorem verifyParCopyB20_rejects_unaligned_dst (isa : Isa) (spec : ParCopySpec)
    (prog : List EdgeInst) {off : Int} {s : Src}
    (hm : (.spill off, s) ∈ spec.moves) (hun : isAligned8 off = false) :
    verifyParCopyB20 isa spec prog = false := by
  unfold verifyParCopyB20
  cases hsf : specValidB20 isa spec with
  | false => rfl
  | true =>
    simp only [specValidB20, Bool.and_eq_true, List.all_eq_true] at hsf
    have ha : isAligned8 off = true := (hsf.1.1.1 (.spill off, s) hm).1
    rw [hun] at ha; cases ha
theorem verifyParCopyB20_rejects_unaligned_liveThrough (isa : Isa) (spec : ParCopySpec)
    (prog : List EdgeInst) {off : Int}
    (hl : .spill off ∈ spec.liveThrough) (hun : isAligned8 off = false) :
    verifyParCopyB20 isa spec prog = false := by
  unfold verifyParCopyB20
  cases hsf : specValidB20 isa spec with
  | false => rfl
  | true =>
    simp only [specValidB20, Bool.and_eq_true, List.all_eq_true] at hsf
    have ha : isAligned8 off = true := hsf.1.2 (.spill off) hl
    rw [hun] at ha; cases ha

/-! === Part 6: Concrete Counterexamples (Legacy Buggy vs. B20) & Positive Witnesses === -/

def legacyExecSym (st : SymState) : List EdgeInst → SymState
  | [] => st
  | i :: is =>
    let st1 := match i with
      | .mov d s => symSet st d (st s) | .movImm d v => symSet st d (.imm v)
      | .xchg a b => symSet (symSet st a (st b)) b (st a)
      | .clobberFlags => symSet st .flags .clobbered | .nop => st
    legacyExecSym st1 is

/-- Pre-B20 legacy verifier: omits `isAligned8` AND skips live-through checks when `l ∈ dsts`. -/
def verifyLegacyBuggy (spec : ParCopySpec) (prog : List EdgeInst) : Bool :=
  let stFin := legacyExecSym SymVal.init prog
  let dsts := spec.moves.map Prod.fst
  spec.moves.all (fun p => stFin p.1 == expectedSym p.2) &&
  spec.liveThrough.all (fun l => dsts.contains l || stFin l == .init l)
def sampleMach : MachState Nat :=
  { gpr := fun r _ => r + 10, fp := fun r _ => r + 100, stack := fun _ => 1,
    flags := fun _ => 7, immWord := fun v _ => v.toNat + 50 }
theorem ce1_x64_liveThrough_overwrite :
    let spec : ParCopySpec := { moves := [(.gpr 3, .loc (.gpr 0))], liveThrough := [.gpr 3] }
    let prog : List EdgeInst := [.mov (.gpr 3) (.gpr 0)]
    verifyLegacyBuggy spec prog = true ∧
    readLoc (execProg sampleMach prog) (.gpr 3) ⟨0, by decide⟩ ≠
      readLoc sampleMach (.gpr 3) ⟨0, by decide⟩ ∧
    verifyParCopyB20 .x64 spec prog = false := by decide
theorem ce2_arm64_liveThrough_overwrite :
    let spec : ParCopySpec := { moves := [(.gpr 19, .loc (.gpr 0))], liveThrough := [.gpr 19] }
    let prog : List EdgeInst := [.mov (.gpr 19) (.gpr 0)]
    verifyLegacyBuggy spec prog = true ∧
    readLoc (execProg sampleMach prog) (.gpr 19) ⟨0, by decide⟩ ≠
      readLoc sampleMach (.gpr 19) ⟨0, by decide⟩ ∧
    verifyParCopyB20 .arm64 spec prog = false := by decide
theorem ce3_x64_unaligned_spill_overlap :
    let spec : ParCopySpec := { moves := [(.spill (-4), .imm 5)], liveThrough := [.spill (-8)] }
    let prog : List EdgeInst := [.movImm (.spill (-4)) 5]
    verifyLegacyBuggy spec prog = true ∧
    readLoc (execProg sampleMach prog) (.spill (-8)) ⟨4, by decide⟩ ≠
      readLoc sampleMach (.spill (-8)) ⟨4, by decide⟩ ∧
    verifyParCopyB20 .x64 spec prog = false := by decide
theorem ce4_arm64_unaligned_spill_overlap :
    let spec : ParCopySpec := { moves := [(.spill 4, .imm 9)], liveThrough := [.spill 0] }
    let prog : List EdgeInst := [.movImm (.spill 4) 9]
    verifyLegacyBuggy spec prog = true ∧
    readLoc (execProg sampleMach prog) (.spill 0) ⟨4, by decide⟩ ≠
      readLoc sampleMach (.spill 0) ⟨4, by decide⟩ ∧
    verifyParCopyB20 .arm64 spec prog = false := by decide
theorem pw1_x64_valid_selfMove_cycle_alignedSpill :
    let spec : ParCopySpec :=
      { moves := [(.gpr 3, .loc (.gpr 3)), (.gpr 0, .loc (.gpr 1)),
                  (.gpr 1, .loc (.gpr 0)), (.spill (-16), .loc (.spill (-8)))]
        liveThrough := [.gpr 3, .spill (-8), .flags] }
    let prog : List EdgeInst :=
      [.xchg (.gpr 0) (.gpr 1), .mov (.gpr 11) (.spill (-8)), .mov (.spill (-16)) (.gpr 11)]
    verifyParCopyB20 .x64 spec prog = true := rfl
theorem pw2_arm64_valid_selfMove_cycle_alignedSpill :
    let spec : ParCopySpec :=
      { moves := [(.gpr 19, .loc (.gpr 19)), (.gpr 0, .loc (.gpr 1)),
                  (.gpr 1, .loc (.gpr 0)), (.spill 8, .loc (.spill 0))]
        liveThrough := [.gpr 19, .spill 0, .flags] }
    let prog : List EdgeInst :=
      [.mov (.gpr 16) (.gpr 0), .mov (.gpr 0) (.gpr 1), .mov (.gpr 1) (.gpr 16),
       .mov (.gpr 17) (.spill 0), .mov (.spill 8) (.gpr 17)]
    verifyParCopyB20 .arm64 spec prog = true := rfl

end ZedVerify.BackendB20ParCopyLiveThroughDisjointSound
