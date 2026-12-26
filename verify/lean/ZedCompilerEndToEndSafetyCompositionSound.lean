/-
  ZedCompilerEndToEndSafetyCompositionSound.lean
  Master Compositional Memory & Crash Safety Theorem for Zed's Verified Pipeline.
  Pure Lean 4 core + Init (self-contained, zero external dependencies, zero trusted escapes).
  Composes Stage 1 (Static Checker), Stage 2 (Beyond-Perceus RC & Ownership),
  Stage 3 (Verified IR Opts), and Stage 4 (Backend ABI & CT Verifier) into
  `zed_pipeline_e2e_safety`, with a concrete witness and 5 negative controls.
-/

namespace ZedCompilerEndToEndSafetyCompositionSound

/-! ## 1. Core Types, IR, and Operational Semantics -/
inductive SecLabel where | pub | sec deriving DecidableEq, Repr
inductive Cell where | freed | live (rc : Nat) (lbl : SecLabel) (val : Int) deriving DecidableEq, Repr
inductive Obs where | branch (taken : Bool) deriving DecidableEq, Repr
inductive Fault where | crashFault | uafFault | abiFault deriving DecidableEq, Repr
inductive Instr where
  | nop | loadConst (dst : Nat) (val : Int) | safeDiv (dst lhs rhs : Nat)
  | alloc (dst : Nat) (lbl : SecLabel) (val : Int) | dup (r : Nat) | drop (r : Nat)
  | reuse (r : Nat) (lbl : SecLabel) (val : Int) | ctSelect (dst cond tReg fReg : Nat)
  | pubBranch (cond : Nat) | adjSp (delta : Int)
  deriving DecidableEq, Repr
abbrev Prog := List Instr
abbrev Trace := List Obs
structure MachineState where
  regs : Nat → Int
  ptrs : Nat → Nat
  heap : Nat → Cell
  nextAddr : Nat
  owners : List Nat
  sp : Int
inductive StepResult where | ok (st : MachineState) (tr : Trace) | err (f : Fault)
def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x = k then v else f x
def cellRc : Cell → Nat | .freed => 0 | .live rc _ _ => rc
def countAddr (a : Nat) : List Nat → Nat | [] => 0 | x :: xs => (if x = a then 1 else 0) + countAddr a xs
def removeOne (a : Nat) : List Nat → List Nat | [] => [] | x :: xs => if x = a then xs else x :: removeOne a xs
def stepInstr (s : MachineState) : Instr → StepResult
  | .nop => .ok s []
  | .loadConst dst v => .ok { s with regs := upd s.regs dst v } []
  | .safeDiv dst lhs rhs =>
      if s.regs rhs = 0 then .err .crashFault
      else .ok { s with regs := upd s.regs dst (s.regs lhs / s.regs rhs) } []
  | .alloc dst lbl v =>
      let a := s.nextAddr
      .ok { s with ptrs := upd s.ptrs dst a, heap := upd s.heap a (.live 1 lbl v),
                   nextAddr := a + 1, owners := a :: s.owners } []
  | .dup r =>
      let a := s.ptrs r; match s.heap a with
      | .live rc lbl v => if rc > 0 then .ok { s with heap := upd s.heap a (.live (rc + 1) lbl v), owners := a :: s.owners } [] else .err .uafFault
      | .freed => .err .uafFault
  | .drop r =>
      let a := s.ptrs r; match s.heap a with
      | .live rc lbl v => if rc > 0 then .ok { s with heap := upd s.heap a (if rc = 1 then .freed else .live (rc - 1) lbl v), owners := removeOne a s.owners } [] else .err .uafFault
      | .freed => .err .uafFault
  | .reuse r lbl v =>
      let a := s.ptrs r; match s.heap a with
      | .live 1 _ _ => .ok { s with heap := upd s.heap a (.live 1 lbl v) } [] | _ => .err .uafFault
  | .ctSelect dst cond tReg fReg =>
      .ok { s with regs := upd s.regs dst (if s.regs cond ≠ 0 then s.regs tReg else s.regs fReg) } []
  | .pubBranch cond => .ok s [.branch (s.regs cond ≠ 0)]
  | .adjSp delta =>
      if s.sp % 16 = 0 ∧ (s.sp + delta) % 16 = 0 then .ok { s with sp := s.sp + delta } [] else .err .abiFault
def execProg (s : MachineState) : Prog → StepResult
  | [] => .ok s []
  | i :: rest => match stepInstr s i with
      | .err f => .err f | .ok s1 tr1 => match execProg s1 rest with | .err f => .err f | .ok s2 tr2 => .ok s2 (tr1 ++ tr2)
/-- Theorem 1: Program execution decomposes sequentially over append. -/
theorem execProg_append (s : MachineState) (p1 p2 : Prog) :
    execProg s (p1 ++ p2) =
      match execProg s p1 with
      | .err f => .err f
      | .ok s1 tr1 => match execProg s1 p2 with | .err f => .err f | .ok s2 tr2 => .ok s2 (tr1 ++ tr2) := by
  induction p1 generalizing s with
  | nil => simp only [List.nil_append, execProg]; cases execProg s p2 <;> simp
  | cons i rest ih =>
      simp only [List.cons_append, execProg]
      cases stepInstr s i with
      | err f => rfl
      | ok s1 tr1 =>
          dsimp only; rw [ih s1]
          cases execProg s1 rest with
          | err f => rfl
          | ok s2 tr2 => dsimp only; cases execProg s2 p2 with | err f => rfl | ok s3 tr3 => simp [List.append_assoc]
/-- Theorem 2: Removing one occurrence of `a` decrements `countAddr a` by 1. -/
theorem countAddr_removeOne_eq (a : Nat) (l : List Nat) (h : countAddr a l > 0) :
    countAddr a (removeOne a l) = countAddr a l - 1 := by
  induction l with
  | nil => simp [countAddr] at h
  | cons x xs ih =>
      simp only [removeOne, countAddr] at h ⊢
      by_cases hxa : x = a
      · subst hxa; simp
      · simp only [hxa, ↓reduceIte, Nat.zero_add] at h ⊢
        simp only [countAddr, hxa, ↓reduceIte, Nat.zero_add]; exact ih h
/-- Theorem 3: Removing `a` preserves `countAddr b` for `b ≠ a`. -/
theorem countAddr_removeOne_ne (a b : Nat) (l : List Nat) (hne : b ≠ a) :
    countAddr b (removeOne a l) = countAddr b l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [removeOne]
      by_cases hxa : x = a
      · subst hxa; have hbx : ¬ (x = b) := fun h => hne h.symm; simp [countAddr, hbx]
      · simp only [hxa, ↓reduceIte, countAddr]; omega
/-- Theorem 4: `removeOne a (a :: l) = l`. -/
theorem removeOne_cons_self (a : Nat) (l : List Nat) : removeOne a (a :: l) = l := by simp [removeOne]
/-- Theorem 5: Restoring an updated map slot yields the original map. -/
theorem upd_restore {α : Type} (f : Nat → α) (a : Nat) (v : α) : upd (upd f a v) a (f a) = f := by
  funext x; simp only [upd]; by_cases h : x = a <;> simp [h]

/-! ## 2. Stage 1: Static Checker (Crash Freedom) -/
structure StaticEnv where
  regLbl : Nat → SecLabel
  nonZero : Nat → Bool
def StaticValid (env : StaticEnv) (s : MachineState) : Prop :=
  ∀ r, env.nonZero r = true → s.regs r ≠ 0
def staticCheckInstr (env : StaticEnv) : Instr → Option StaticEnv
  | .nop | .alloc _ _ _ | .dup _ | .drop _ | .reuse _ _ _ | .pubBranch _ | .adjSp _ => some env
  | .loadConst dst v => some ⟨upd env.regLbl dst .pub, upd env.nonZero dst (decide (v ≠ 0))⟩
  | .safeDiv dst _ rhs => if env.nonZero rhs then some ⟨upd env.regLbl dst .sec, upd env.nonZero dst false⟩ else none
  | .ctSelect dst _ _ _ => some ⟨upd env.regLbl dst .sec, upd env.nonZero dst false⟩
def staticCheckProg (env : StaticEnv) : Prog → Option StaticEnv
  | [] => some env
  | i :: rest => match staticCheckInstr env i with | some env' => staticCheckProg env' rest | none => none
private theorem staticValid_clear_reg {env : StaticEnv} {s : MachineState} (hval : StaticValid env s)
    (dst : Nat) (v : Int) (l : SecLabel) :
    StaticValid ⟨upd env.regLbl dst l, upd env.nonZero dst false⟩ { s with regs := upd s.regs dst v } := by
  intro r hr; simp only [upd] at hr ⊢
  by_cases h : r = dst
  · subst h; simp at hr
  · simp only [h, ↓reduceIte] at hr ⊢; exact hval r hr
/-- Theorem 6: A statically checked instruction never triggers `crashFault`. -/
theorem staticCheckInstr_no_crash {env env' : StaticEnv} {s : MachineState} {i : Instr}
    (hchk : staticCheckInstr env i = some env') (hval : StaticValid env s) :
    stepInstr s i ≠ .err .crashFault := by
  cases i with
  | nop | loadConst _ _ | alloc _ _ _ | ctSelect _ _ _ _ | pubBranch _ => simp [stepInstr]
  | safeDiv _ _ rhs =>
      simp only [staticCheckInstr] at hchk; split at hchk
      · rename_i hnz; simp [stepInstr, hval rhs hnz]
      · cases hchk
  | dup r | drop r =>
      simp only [stepInstr]; cases s.heap (s.ptrs r) with | freed => simp | live _ _ _ => dsimp only; split <;> simp
  | reuse r _ _ =>
      simp only [stepInstr]; cases s.heap (s.ptrs r) with
      | freed => simp | live rc _ _ => cases rc with | zero => simp | succ n => cases n <;> simp
  | adjSp _ => simp only [stepInstr]; split <;> simp
/-- Theorem 7: Stepping a statically checked instruction preserves `StaticValid`. -/
theorem staticCheckInstr_preserves_valid {env env' : StaticEnv} {s s' : MachineState} {i : Instr} {tr : Trace}
    (hchk : staticCheckInstr env i = some env') (hval : StaticValid env s)
    (hstep : stepInstr s i = .ok s' tr) : StaticValid env' s' := by
  cases i with
  | nop | alloc _ _ _ | pubBranch _ =>
      simp [staticCheckInstr] at hchk; subst hchk; simp [stepInstr] at hstep; rcases hstep with ⟨rfl, _⟩; exact hval
  | loadConst dst v =>
      simp only [staticCheckInstr, Option.some.injEq] at hchk; subst hchk
      simp only [stepInstr, StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      intro r hr; simp only [upd] at hr ⊢
      by_cases h : r = dst
      · subst h; simp only [↓reduceIte, decide_eq_true_eq] at hr ⊢; exact hr
      · simp only [h, ↓reduceIte] at hr ⊢; exact hval r hr
  | safeDiv dst _ _ =>
      simp only [staticCheckInstr] at hchk; split at hchk
      · simp only [Option.some.injEq] at hchk; subst hchk
        simp only [stepInstr] at hstep; split at hstep
        · cases hstep
        · simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩; exact staticValid_clear_reg hval dst _ .sec
      · cases hchk
  | dup r | drop r =>
      simp [staticCheckInstr] at hchk; subst hchk; simp only [stepInstr] at hstep
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at hstep
      | live _ _ _ =>
          simp only [hc] at hstep; split at hstep
          · simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩; exact hval
          · cases hstep
  | reuse r _ _ =>
      simp [staticCheckInstr] at hchk; subst hchk; simp only [stepInstr] at hstep
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at hstep
      | live rc _ _ =>
          simp only [hc] at hstep
          cases rc with | zero => cases hstep | succ n => cases n with
            | zero => simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩; exact hval
            | succ _ => cases hstep
  | ctSelect dst _ _ _ =>
      simp only [staticCheckInstr, Option.some.injEq] at hchk; subst hchk
      simp only [stepInstr, StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩; exact staticValid_clear_reg hval dst _ .sec
  | adjSp _ =>
      simp [staticCheckInstr] at hchk; subst hchk; simp only [stepInstr] at hstep; split at hstep
      · simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩; exact hval
      · cases hstep
/-- Theorem 8: A statically checked program never terminates with `crashFault`. -/
theorem staticCheckProg_no_crash {env env' : StaticEnv} {s : MachineState} {p : Prog}
    (hchk : staticCheckProg env p = some env') (hval : StaticValid env s) :
    execProg s p ≠ .err .crashFault := by
  induction p generalizing env s with
  | nil => simp [execProg]
  | cons i rest ih =>
      simp only [staticCheckProg] at hchk
      cases h1 : staticCheckInstr env i with
      | none => simp [h1] at hchk
      | some env1 =>
          simp only [h1] at hchk; simp only [execProg]
          cases hstep : stepInstr s i with
          | err f => intro hEq; cases hEq; exact staticCheckInstr_no_crash h1 hval hstep
          | ok s1 tr1 =>
              dsimp only; have hrest := ih hchk (staticCheckInstr_preserves_valid h1 hval hstep)
              cases hrec : execProg s1 rest with | ok _ _ => simp | err _ => intro hEq; cases hEq; exact hrest hrec

/-! ## 3. Stage 2: Beyond-Perceus RC & Ownership (UAF-Freedom & Leak-Freedom) -/
structure HeapWellFormed (s : MachineState) : Prop where
  fresh_above : ∀ a, a ≥ s.nextAddr → s.heap a = .freed
  live_rc_pos : ∀ a rc lbl v, s.heap a = .live rc lbl v → rc > 0
  rc_eq_owners : ∀ a, cellRc (s.heap a) = countAddr a s.owners
def RcSafeInstr (s : MachineState) : Instr → Prop
  | .dup r | .drop r => ∃ rc lbl v, s.heap (s.ptrs r) = .live rc lbl v ∧ rc > 0
  | .reuse r _ _ => ∃ lbl v, s.heap (s.ptrs r) = .live 1 lbl v
  | _ => True
def RcSafeProg : MachineState → Prog → Prop
  | _, [] => True
  | s, i :: rest => RcSafeInstr s i ∧ (∀ s' tr, stepInstr s i = .ok s' tr → RcSafeProg s' rest)
/-- Theorem 9: Positive owner count implies a live heap cell. -/
theorem live_of_owner_pos {s : MachineState} (hwf : HeapWellFormed s) {a : Nat}
    (hpos : countAddr a s.owners > 0) : ∃ rc lbl v, s.heap a = .live rc lbl v ∧ rc > 0 := by
  have heq := hwf.rc_eq_owners a
  cases hc : s.heap a with
  | freed => simp [hc, cellRc] at heq; omega
  | live rc lbl v => simp only [hc, cellRc] at heq; exact ⟨rc, lbl, v, rfl, by omega⟩
/-- Theorem 10: Fresh addresses (`≥ nextAddr`) have zero owners in a well-formed heap. -/
theorem countAddr_fresh_zero {s : MachineState} (hwf : HeapWellFormed s) {a : Nat}
    (hge : a ≥ s.nextAddr) : countAddr a s.owners = 0 := by
  have heq := hwf.rc_eq_owners a; rw [hwf.fresh_above a hge] at heq; exact heq.symm
/-- Theorem 11: Leak-freedom — empty owner set implies every heap cell is freed. -/
theorem zero_leaks_of_empty_owners {s : MachineState} (hwf : HeapWellFormed s)
    (hempty : s.owners = []) : ∀ a, s.heap a = .freed := by
  intro a; have heq := hwf.rc_eq_owners a; rw [hempty] at heq
  cases hc : s.heap a with
  | freed => rfl
  | live rc lbl v => have hpos := hwf.live_rc_pos a rc lbl v hc; simp only [hc, cellRc, countAddr] at heq; omega
/-- Theorem 12: An RC-safe instruction never triggers `uafFault`. -/
theorem rcSafe_no_uaf {s : MachineState} {i : Instr} (hrc : RcSafeInstr s i) :
    stepInstr s i ≠ .err .uafFault := by
  cases i with
  | nop | loadConst _ _ | alloc _ _ _ | ctSelect _ _ _ _ | pubBranch _ => simp [stepInstr]
  | safeDiv _ _ _ | adjSp _ => simp only [stepInstr]; split <;> simp
  | dup r | drop r => rcases hrc with ⟨rc, lbl, v, hc, hpos⟩; simp [stepInstr, hc, hpos]
  | reuse r _ _ => rcases hrc with ⟨lbl0, v0, hc⟩; simp [stepInstr, hc]
private theorem hwf_update_existing {s : MachineState} (hwf : HeapWellFormed s)
    {a : Nat} {c' : Cell} {owners' : List Nat} (hlt : a < s.nextAddr)
    (hpos : ∀ rc lbl v, c' = .live rc lbl v → rc > 0)
    (hcnt_a : cellRc c' = countAddr a owners')
    (hcnt_ne : ∀ b, b ≠ a → countAddr b owners' = countAddr b s.owners) :
    HeapWellFormed { s with heap := upd s.heap a c', owners := owners' } := by
  constructor
  · intro b hge; dsimp only at hge ⊢; have hba : b ≠ a := by omega
    simp only [upd, hba, ↓reduceIte]; exact hwf.fresh_above b hge
  · intro b rc lbl v hb; simp only [upd] at hb
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte] at hb; exact hpos rc lbl v hb
    · simp only [hba, ↓reduceIte] at hb; exact hwf.live_rc_pos b rc lbl v hb
  · intro b; dsimp only; simp only [upd]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte]; exact hcnt_a
    · simp only [hba, ↓reduceIte]; rw [hcnt_ne b hba]; exact hwf.rc_eq_owners b
private theorem live_addr_lt {s : MachineState} (hwf : HeapWellFormed s) {a rc : Nat} {lbl : SecLabel} {v : Int}
    (hc : s.heap a = .live rc lbl v) : a < s.nextAddr := by
  apply Nat.lt_of_not_ge; intro hge; have hf := hwf.fresh_above a hge; rw [hc] at hf; cases hf
/-- Theorem 13: Every valid single-instruction step preserves `HeapWellFormed`. -/
theorem stepInstr_preserves_hwf {s s' : MachineState} {i : Instr} {tr : Trace}
    (hwf : HeapWellFormed s) (hstep : stepInstr s i = .ok s' tr) : HeapWellFormed s' := by
  cases i with
  | nop | pubBranch _ => simp [stepInstr] at hstep; rcases hstep with ⟨rfl, _⟩; exact hwf
  | loadConst _ _ | ctSelect _ _ _ _ =>
      simp [stepInstr] at hstep; rcases hstep with ⟨rfl, _⟩; exact ⟨hwf.fresh_above, hwf.live_rc_pos, hwf.rc_eq_owners⟩
  | safeDiv _ _ _ | adjSp _ =>
      simp only [stepInstr] at hstep; split at hstep <;> cases hstep; exact ⟨hwf.fresh_above, hwf.live_rc_pos, hwf.rc_eq_owners⟩
  | alloc dst lbl v =>
      simp only [stepInstr, StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
      constructor
      · intro a hge; dsimp only at hge ⊢; have hne : a ≠ s.nextAddr := by omega
        simp only [upd, hne, ↓reduceIte]; exact hwf.fresh_above a (by omega)
      · intro a rc lbl' v' ha; simp only [upd] at ha
        by_cases h : a = s.nextAddr
        · subst h; simp only [↓reduceIte, Cell.live.injEq] at ha; omega
        · simp only [h, ↓reduceIte] at ha; exact hwf.live_rc_pos a rc lbl' v' ha
      · intro a; dsimp only; simp only [upd, countAddr]
        by_cases h : a = s.nextAddr
        · subst h; have hz := countAddr_fresh_zero hwf (Nat.le_refl s.nextAddr); simp [cellRc, hz]
        · have h' : ¬ (s.nextAddr = a) := fun heq => h heq.symm
          simp only [h, h', ↓reduceIte, Nat.zero_add]; exact hwf.rc_eq_owners a
  | dup r =>
      simp only [stepInstr] at hstep
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at hstep
      | live rc lbl v =>
          simp only [hc] at hstep; split at hstep
          · rename_i hpos; simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
            have hrc := hwf.rc_eq_owners (s.ptrs r); simp only [hc, cellRc] at hrc; exact hwf_update_existing hwf (live_addr_lt hwf hc)
              (fun _ _ _ heq => by cases heq; omega) (by simp [cellRc, countAddr]; omega)
              (fun b hne => by have hne' : ¬ (s.ptrs r = b) := fun h => hne h.symm; simp [countAddr, hne'])
          · cases hstep
  | drop r =>
      simp only [stepInstr] at hstep
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at hstep
      | live rc lbl v =>
          simp only [hc] at hstep; split at hstep
          · rename_i hpos; simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
            have hrc := hwf.rc_eq_owners (s.ptrs r); simp only [hc, cellRc] at hrc
            have hrem := countAddr_removeOne_eq (s.ptrs r) s.owners (by omega); exact hwf_update_existing hwf (live_addr_lt hwf hc)
              (fun _ _ _ heq => by by_cases h1 : rc = 1 <;> simp [h1] at heq; omega)
              (by by_cases h1 : rc = 1 <;> simp [h1, cellRc] <;> omega)
              (fun b hne => countAddr_removeOne_ne (s.ptrs r) b s.owners hne)
          · cases hstep
  | reuse r lbl v =>
      simp only [stepInstr] at hstep
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at hstep
      | live rc _ _ =>
          simp only [hc] at hstep
          cases rc with | zero => cases hstep | succ n => cases n with
            | zero =>
                simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩
                have hrc := hwf.rc_eq_owners (s.ptrs r); simp only [hc, cellRc] at hrc; exact hwf_update_existing hwf (live_addr_lt hwf hc)
                  (fun _ _ _ heq => by cases heq; omega) (by simp only [cellRc]; omega) (fun _ _ => rfl)
            | succ _ => cases hstep
/-- Theorem 14: Executing any program preserves `HeapWellFormed`. -/
theorem execProg_preserves_hwf {s s' : MachineState} {p : Prog} {tr : Trace}
    (hwf : HeapWellFormed s) (hex : execProg s p = .ok s' tr) : HeapWellFormed s' := by
  induction p generalizing s tr with
  | nil => simp [execProg] at hex; rcases hex with ⟨rfl, _⟩; exact hwf
  | cons i rest ih =>
      simp only [execProg] at hex
      cases h1 : stepInstr s i with | err _ => simp [h1] at hex | ok s1 tr1 =>
      simp only [h1] at hex
      cases h2 : execProg s1 rest with | err _ => simp [h2] at hex | ok s2 tr2 =>
      simp only [h2, StepResult.ok.injEq] at hex; rcases hex with ⟨rfl, _⟩; exact ih (stepInstr_preserves_hwf hwf h1) h2
/-- Theorem 15: An RC-safe program never terminates with `uafFault`. -/
theorem rcSafeProg_no_uaf {s : MachineState} {p : Prog} (hrc : RcSafeProg s p) :
    execProg s p ≠ .err .uafFault := by
  induction p generalizing s with
  | nil => simp [execProg]
  | cons i rest ih =>
      rcases hrc with ⟨h1, h2⟩; simp only [execProg]
      cases hstep : stepInstr s i with
      | err f => intro hEq; cases hEq; exact rcSafe_no_uaf h1 hstep
      | ok s1 tr1 =>
          dsimp only; have hrest := ih (h2 s1 tr1 hstep)
          cases hrec : execProg s1 rest with | ok _ _ => simp | err _ => intro hEq; cases hEq; exact hrest hrec

/-! ## 4. Stage 4: Backend ABI & Constant-Time (CT) Verifier -/
def isCalleeSaved (r : Nat) : Bool := decide (16 ≤ r ∧ r < 24)
def spDeltaInstr : Instr → Int | .adjSp d => d | _ => 0
def spDelta : Prog → Int | [] => 0 | i :: rest => spDeltaInstr i + spDelta rest
def abiCheckInstr : Instr → Bool
  | .loadConst dst _ | .safeDiv dst _ _ | .ctSelect dst _ _ _ => !isCalleeSaved dst
  | .adjSp delta => decide (delta % 16 = 0)
  | _ => true
def abiCheckProg (p : Prog) : Bool := p.all abiCheckInstr && decide (spDelta p = 0)
/-- Theorem 16: `spDelta` is additive over program concatenation. -/
theorem spDelta_append (p1 p2 : Prog) : spDelta (p1 ++ p2) = spDelta p1 + spDelta p2 := by
  induction p1 with | nil => simp [spDelta] | cons i rest ih => simp [spDelta, ih, Int.add_assoc]
/-- Theorem 17: An ABI-checked instruction from an aligned stack never triggers `abiFault`. -/
theorem abiCheckInstr_no_fault {s : MachineState} {i : Instr}
    (habi : abiCheckInstr i = true) (hsp : s.sp % 16 = 0) : stepInstr s i ≠ .err .abiFault := by
  cases i with
  | nop | loadConst _ _ | alloc _ _ _ | ctSelect _ _ _ _ | pubBranch _ => simp [stepInstr]
  | safeDiv _ _ _ => simp only [stepInstr]; split <;> simp
  | dup r | drop r =>
      simp only [stepInstr]; cases s.heap (s.ptrs r) with | freed => simp | live _ _ _ => dsimp only; split <;> simp
  | reuse r _ _ =>
      simp only [stepInstr]; cases s.heap (s.ptrs r) with
      | freed => simp | live rc _ _ => cases rc with | zero => simp | succ n => cases n <;> simp
  | adjSp delta =>
      simp only [abiCheckInstr, decide_eq_true_eq] at habi; simp [stepInstr, hsp, (by omega : (s.sp + delta) % 16 = 0)]
private theorem callee_saved_upd {regs : Nat → Int} {dst : Nat} {v : Int} (hnot : (!isCalleeSaved dst) = true) :
    ∀ r, isCalleeSaved r = true → upd regs dst v r = regs r := by
  simp only [Bool.not_eq_true'] at hnot
  intro r hr; have hne : r ≠ dst := fun h => by subst h; rw [hnot] at hr; cases hr
  simp [upd, hne]
/-- Theorem 18: Stepping an ABI-checked instruction maintains `spDeltaInstr`, 16-byte alignment, and callee-saved registers. -/
theorem abiCheckInstr_preserves_invariants {s s' : MachineState} {i : Instr} {tr : Trace}
    (habi : abiCheckInstr i = true) (hsp : s.sp % 16 = 0) (hstep : stepInstr s i = .ok s' tr) :
    s'.sp = s.sp + spDeltaInstr i ∧ s'.sp % 16 = 0 ∧ (∀ r, isCalleeSaved r = true → s'.regs r = s.regs r) := by
  cases i with
  | nop | alloc _ _ _ | pubBranch _ =>
      simp [stepInstr] at hstep; rcases hstep with ⟨rfl, _⟩; exact ⟨by simp [spDeltaInstr], hsp, fun _ _ => rfl⟩
  | loadConst dst _ | ctSelect dst _ _ _ =>
      simp [stepInstr] at hstep; rcases hstep with ⟨rfl, _⟩; exact ⟨by simp [spDeltaInstr], hsp, callee_saved_upd habi⟩
  | safeDiv dst _ _ =>
      simp only [stepInstr] at hstep; split at hstep <;> cases hstep; exact ⟨by simp [spDeltaInstr], hsp, callee_saved_upd habi⟩
  | dup r | drop r =>
      simp only [stepInstr] at hstep
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at hstep
      | live _ _ _ => simp only [hc] at hstep; split at hstep <;> cases hstep; exact ⟨by simp [spDeltaInstr], hsp, fun _ _ => rfl⟩
  | reuse r _ _ =>
      simp only [stepInstr] at hstep
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at hstep
      | live rc _ _ =>
          simp only [hc] at hstep
          cases rc with | zero => cases hstep | succ n => cases n with
            | zero => simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩; exact ⟨by simp [spDeltaInstr], hsp, fun _ _ => rfl⟩
            | succ _ => cases hstep
  | adjSp delta =>
      simp only [stepInstr] at hstep; split at hstep
      · rename_i hcond; simp only [StepResult.ok.injEq] at hstep; rcases hstep with ⟨rfl, _⟩; exact ⟨rfl, hcond.2, fun _ _ => rfl⟩
      · cases hstep
/-- Theorem 19: Multi-step ABI invariant preservation. -/
theorem execProg_abi_invariants {s s' : MachineState} {p : Prog} {tr : Trace}
    (hall : p.all abiCheckInstr = true) (hsp : s.sp % 16 = 0) (hex : execProg s p = .ok s' tr) :
    s'.sp = s.sp + spDelta p ∧ s'.sp % 16 = 0 ∧ (∀ r, isCalleeSaved r = true → s'.regs r = s.regs r) := by
  induction p generalizing s tr with
  | nil => simp [execProg] at hex; rcases hex with ⟨rfl, _⟩; exact ⟨by simp [spDelta], hsp, fun _ _ => rfl⟩
  | cons i rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall; rcases hall with ⟨hi, hrest⟩; simp only [execProg] at hex
      cases h1 : stepInstr s i with | err _ => simp [h1] at hex | ok s1 tr1 =>
      simp only [h1] at hex
      cases h2 : execProg s1 rest with | err _ => simp [h2] at hex | ok s2 tr2 =>
      simp only [h2, StepResult.ok.injEq] at hex; rcases hex with ⟨rfl, _⟩
      have ⟨hsp1, hal1, hcs1⟩ := abiCheckInstr_preserves_invariants hi hsp h1; have ⟨hsp2, hal2, hcs2⟩ := ih hrest hal1 h2
      exact ⟨by simp [spDelta, hsp2, hsp1, Int.add_assoc], hal2, fun r hr => by rw [hcs2 r hr, hcs1 r hr]⟩
/-- Theorem 20: Full ABI soundness — balanced `sp`, 16-byte alignment, callee-saved preserved. -/
theorem abiCheckProg_sound {s s' : MachineState} {p : Prog} {tr : Trace}
    (habi : abiCheckProg p = true) (hsp : s.sp % 16 = 0) (hex : execProg s p = .ok s' tr) :
    s'.sp = s.sp ∧ s'.sp % 16 = 0 ∧ (∀ r, isCalleeSaved r = true → s'.regs r = s.regs r) := by
  simp only [abiCheckProg, Bool.and_eq_true, decide_eq_true_eq] at habi; have ⟨hspEq, hal, hcs⟩ := execProg_abi_invariants habi.1 hsp hex
  rw [habi.2, Int.add_zero] at hspEq; exact ⟨hspEq, hal, hcs⟩
/-- Theorem 21: An ABI-checked program never terminates with `abiFault`. -/
theorem abiCheckProg_no_fault {s : MachineState} {p : Prog}
    (hall : p.all abiCheckInstr = true) (hsp : s.sp % 16 = 0) : execProg s p ≠ .err .abiFault := by
  induction p generalizing s with
  | nil => simp [execProg]
  | cons i rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall; rcases hall with ⟨hi, hrest⟩; simp only [execProg]
      cases h1 : stepInstr s i with
      | err f => intro hEq; cases hEq; exact abiCheckInstr_no_fault hi hsp h1
      | ok s1 tr1 =>
          dsimp only; have ⟨_, hal1, _⟩ := abiCheckInstr_preserves_invariants hi hsp h1; have hno := ih hrest hal1
          cases h2 : execProg s1 rest with | ok _ _ => simp | err _ => intro hEq; cases hEq; exact hno h2

/-! ### Constant-Time (CT) Security & Non-Interference -/
inductive CellLowEquiv : Cell → Cell → Prop where
  | freed : CellLowEquiv .freed .freed
  | livePub (rc : Nat) (v : Int) : CellLowEquiv (.live rc .pub v) (.live rc .pub v)
  | liveSec (rc : Nat) (v1 v2 : Int) : CellLowEquiv (.live rc .sec v1) (.live rc .sec v2)
/-- Theorem 22: `CellLowEquiv` is reflexive. -/
theorem CellLowEquiv.refl : ∀ c, CellLowEquiv c c
  | .freed => .freed | .live rc .pub v => .livePub rc v | .live rc .sec v => .liveSec rc v v
/-- Theorem 23: `CellLowEquiv` is symmetric. -/
theorem CellLowEquiv.symm {c1 c2 : Cell} (h : CellLowEquiv c1 c2) : CellLowEquiv c2 c1 := by
  cases h with
  | freed => exact .freed | livePub rc v => exact .livePub rc v | liveSec rc v1 v2 => exact .liveSec rc v2 v1
structure LowEquiv (lbl : Nat → SecLabel) (s1 s2 : MachineState) : Prop where
  pub_regs : ∀ r, lbl r = .pub → s1.regs r = s2.regs r
  ptrs_eq : s1.ptrs = s2.ptrs
  heap_eq : ∀ a, CellLowEquiv (s1.heap a) (s2.heap a)
  nextAddr_eq : s1.nextAddr = s2.nextAddr
  owners_eq : s1.owners = s2.owners
  sp_eq : s1.sp = s2.sp
/-- Theorem 24: `LowEquiv` is reflexive. -/
theorem LowEquiv.refl (lbl : Nat → SecLabel) (s : MachineState) : LowEquiv lbl s s :=
  ⟨fun _ _ => rfl, rfl, fun a => CellLowEquiv.refl (s.heap a), rfl, rfl, rfl⟩
/-- Theorem 25: `LowEquiv` is symmetric. -/
theorem LowEquiv.symm {lbl : Nat → SecLabel} {s1 s2 : MachineState} (h : LowEquiv lbl s1 s2) : LowEquiv lbl s2 s1 :=
  ⟨fun r hr => (h.pub_regs r hr).symm, h.ptrs_eq.symm, fun a => (h.heap_eq a).symm,
   h.nextAddr_eq.symm, h.owners_eq.symm, h.sp_eq.symm⟩
def ctCheckInstr (lbl : Nat → SecLabel) : Instr → Option (Nat → SecLabel)
  | .nop | .alloc _ _ _ | .dup _ | .drop _ | .reuse _ _ _ | .adjSp _ => some lbl
  | .loadConst dst _ => some (upd lbl dst .pub)
  | .safeDiv dst lhs rhs => if lbl lhs = .pub ∧ lbl rhs = .pub then some (upd lbl dst .pub) else none
  | .ctSelect dst _ _ _ => some (upd lbl dst .sec)
  | .pubBranch cond => if lbl cond = .pub then some lbl else none
def ctCheckProg (lbl : Nat → SecLabel) : Prog → Option (Nat → SecLabel)
  | [] => some lbl
  | i :: rest => match ctCheckInstr lbl i with | some lbl' => ctCheckProg lbl' rest | none => none
private theorem lowEquiv_upd_reg {lbl : Nat → SecLabel} {s1 s2 : MachineState} (hlo : LowEquiv lbl s1 s2)
    {dst : Nat} {l : SecLabel} {v1 v2 : Int} (hv : l = .pub → v1 = v2) :
    LowEquiv (upd lbl dst l) { s1 with regs := upd s1.regs dst v1 } { s2 with regs := upd s2.regs dst v2 } := by
  refine ⟨?_, hlo.ptrs_eq, hlo.heap_eq, hlo.nextAddr_eq, hlo.owners_eq, hlo.sp_eq⟩
  intro r hr; simp only [upd] at hr ⊢
  by_cases h : r = dst
  · subst h; simp only [↓reduceIte] at hr ⊢; exact hv hr
  · simp only [h, ↓reduceIte] at hr ⊢; exact hlo.pub_regs r hr
private theorem lowEquiv_upd_heap {lbl : Nat → SecLabel} {s1 s2 : MachineState} (hlo : LowEquiv lbl s1 s2)
    {a : Nat} {c1 c2 : Cell} (hc : CellLowEquiv c1 c2) {p1 p2 : Nat → Nat} (hp : p1 = p2)
    {n1 n2 : Nat} (hn : n1 = n2) {o1 o2 : List Nat} (ho : o1 = o2) :
    LowEquiv lbl { s1 with ptrs := p1, heap := upd s1.heap a c1, nextAddr := n1, owners := o1 }
                 { s2 with ptrs := p2, heap := upd s2.heap a c2, nextAddr := n2, owners := o2 } := by
  refine ⟨hlo.pub_regs, hp, ?_, hn, ho, hlo.sp_eq⟩
  intro b; simp only [upd]; by_cases h : b = a
  · subst h; simp only [↓reduceIte]; exact hc
  · simp only [h, ↓reduceIte]; exact hlo.heap_eq b
/-- Theorem 26: Single-step CT non-interference. -/
theorem ct_step_noninterference {lbl lbl' : Nat → SecLabel}
    {s1 s2 s1' s2' : MachineState} {i : Instr} {tr1 tr2 : Trace}
    (hct : ctCheckInstr lbl i = some lbl') (hlo : LowEquiv lbl s1 s2)
    (h1 : stepInstr s1 i = .ok s1' tr1) (h2 : stepInstr s2 i = .ok s2' tr2) :
    tr1 = tr2 ∧ LowEquiv lbl' s1' s2' := by
  cases i with
  | nop => simp [ctCheckInstr] at hct; subst hct; simp [stepInstr] at h1 h2; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; exact ⟨rfl, hlo⟩
  | loadConst dst _ =>
      simp [ctCheckInstr] at hct; subst hct; simp [stepInstr] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; exact ⟨rfl, lowEquiv_upd_reg hlo (fun _ => rfl)⟩
  | safeDiv dst lhs rhs =>
      simp only [ctCheckInstr] at hct; split at hct
      · rename_i hpub; simp only [Option.some.injEq] at hct; subst hct
        have hl := hlo.pub_regs lhs hpub.1; have hr := hlo.pub_regs rhs hpub.2
        simp only [stepInstr] at h1 h2; split at h1 <;> cases h1; split at h2 <;> cases h2
        exact ⟨rfl, lowEquiv_upd_reg hlo (fun _ => by rw [hl, hr])⟩
      · cases hct
  | alloc _ _ _ =>
      simp [ctCheckInstr] at hct; subst hct; simp [stepInstr] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hlo.nextAddr_eq]
      exact ⟨rfl, lowEquiv_upd_heap hlo (CellLowEquiv.refl _) (by rw [hlo.ptrs_eq]) rfl (by rw [hlo.owners_eq])⟩
  | dup r =>
      simp [ctCheckInstr] at hct; subst hct; simp only [stepInstr] at h1 h2; have hptr : s1.ptrs r = s2.ptrs r := congrFun hlo.ptrs_eq r
      have hcell := hlo.heap_eq (s2.ptrs r); rw [hptr] at h1
      generalize hc1 : s1.heap (s2.ptrs r) = c1 at h1 hcell; generalize hc2 : s2.heap (s2.ptrs r) = c2 at h2 hcell
      cases hcell with
      | freed => dsimp only at h1; cases h1
      | livePub rc v =>
          dsimp only at h1 h2; split at h1; · (rename_i hp; simp only [hp, ↓reduceIte] at h2; cases h1; cases h2; exact ⟨rfl, lowEquiv_upd_heap hlo (.livePub (rc + 1) v) hlo.ptrs_eq hlo.nextAddr_eq (by rw [hlo.owners_eq])⟩)
          · cases h1
      | liveSec rc v1 v2 =>
          dsimp only at h1 h2; split at h1; · (rename_i hp; simp only [hp, ↓reduceIte] at h2; cases h1; cases h2; exact ⟨rfl, lowEquiv_upd_heap hlo (.liveSec (rc + 1) v1 v2) hlo.ptrs_eq hlo.nextAddr_eq (by rw [hlo.owners_eq])⟩)
          · cases h1
  | drop r =>
      simp [ctCheckInstr] at hct; subst hct; simp only [stepInstr] at h1 h2; have hptr : s1.ptrs r = s2.ptrs r := congrFun hlo.ptrs_eq r
      have hcell := hlo.heap_eq (s2.ptrs r); rw [hptr] at h1
      generalize hc1 : s1.heap (s2.ptrs r) = c1 at h1 hcell; generalize hc2 : s2.heap (s2.ptrs r) = c2 at h2 hcell
      cases hcell with
      | freed => dsimp only at h1; cases h1
      | livePub rc v =>
          dsimp only at h1 h2; split at h1
          · rename_i hp; simp only [hp, ↓reduceIte] at h2; cases h1; cases h2
            refine ⟨rfl, lowEquiv_upd_heap hlo ?_ hlo.ptrs_eq hlo.nextAddr_eq (by rw [hlo.owners_eq])⟩
            by_cases h1eq : rc = 1 <;> simp only [h1eq, ↓reduceIte]
            · exact .freed
            · exact .livePub (rc - 1) v
          · cases h1
      | liveSec rc v1 v2 =>
          dsimp only at h1 h2; split at h1
          · rename_i hp; simp only [hp, ↓reduceIte] at h2; cases h1; cases h2
            refine ⟨rfl, lowEquiv_upd_heap hlo ?_ hlo.ptrs_eq hlo.nextAddr_eq (by rw [hlo.owners_eq])⟩
            by_cases h1eq : rc = 1 <;> simp only [h1eq, ↓reduceIte]
            · exact .freed
            · exact .liveSec (rc - 1) v1 v2
          · cases h1
  | reuse r _ _ =>
      simp [ctCheckInstr] at hct; subst hct; simp only [stepInstr] at h1 h2; have hptr : s1.ptrs r = s2.ptrs r := congrFun hlo.ptrs_eq r
      have hcell := hlo.heap_eq (s2.ptrs r); rw [hptr] at h1
      generalize hc1 : s1.heap (s2.ptrs r) = c1 at h1 hcell; generalize hc2 : s2.heap (s2.ptrs r) = c2 at h2 hcell
      cases hcell with
      | freed => dsimp only at h1; cases h1
      | livePub rc _ | liveSec rc _ _ =>
          cases rc with | zero => cases h1 | succ n => cases n with
            | zero =>
                simp only [StepResult.ok.injEq] at h1 h2; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
                exact ⟨rfl, lowEquiv_upd_heap hlo (CellLowEquiv.refl _) hlo.ptrs_eq hlo.nextAddr_eq hlo.owners_eq⟩
            | succ _ => cases h1
  | ctSelect _ _ _ _ =>
      simp [ctCheckInstr] at hct; subst hct; simp [stepInstr] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; exact ⟨rfl, lowEquiv_upd_reg hlo (fun h => nomatch h)⟩
  | pubBranch cond =>
      simp only [ctCheckInstr] at hct; split at hct
      · rename_i hpub; simp only [Option.some.injEq] at hct; subst hct
        simp [stepInstr] at h1 h2; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hlo.pub_regs cond hpub]; exact ⟨rfl, hlo⟩
      · cases hct
  | adjSp _ =>
      simp [ctCheckInstr] at hct; subst hct; simp only [stepInstr] at h1 h2
      split at h1 <;> cases h1; split at h2 <;> cases h2
      exact ⟨rfl, ⟨hlo.pub_regs, hlo.ptrs_eq, hlo.heap_eq, hlo.nextAddr_eq, hlo.owners_eq, by rw [hlo.sp_eq]⟩⟩
/-- Theorem 27: Multi-step CT non-interference for any CT-checked program. -/
theorem ct_prog_noninterference {lbl lbl' : Nat → SecLabel}
    {s1 s2 s1' s2' : MachineState} {p : Prog} {tr1 tr2 : Trace}
    (hct : ctCheckProg lbl p = some lbl') (hlo : LowEquiv lbl s1 s2)
    (h1 : execProg s1 p = .ok s1' tr1) (h2 : execProg s2 p = .ok s2' tr2) :
    tr1 = tr2 ∧ LowEquiv lbl' s1' s2' := by
  induction p generalizing lbl s1 s2 tr1 tr2 with
  | nil => simp [ctCheckProg] at hct; subst hct; simp [execProg] at h1 h2; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; exact ⟨rfl, hlo⟩
  | cons i rest ih =>
      simp only [ctCheckProg] at hct
      cases hci : ctCheckInstr lbl i with
      | none => simp [hci] at hct
      | some lbl1 =>
          simp only [hci] at hct; simp only [execProg] at h1 h2
          cases hs1 : stepInstr s1 i with | err _ => simp [hs1] at h1 | ok m1 t1 =>
          simp only [hs1] at h1
          cases hs2 : stepInstr s2 i with | err _ => simp [hs2] at h2 | ok m2 t2 =>
          simp only [hs2] at h2
          cases hr1 : execProg m1 rest with | err _ => simp [hr1] at h1 | ok e1 u1 =>
          simp only [hr1, StepResult.ok.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
          cases hr2 : execProg m2 rest with | err _ => simp [hr2] at h2 | ok e2 u2 =>
          simp only [hr2, StepResult.ok.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩; have ⟨hteq, hlo1⟩ := ct_step_noninterference hci hlo hs1 hs2
          have ⟨hueq, hlo2⟩ := ih hct hlo1 hr1 hr2; exact ⟨by rw [hteq, hueq], hlo2⟩

/-! ## 5. Stage 3: Verified IR Optimizations & Pass Composition -/
structure VerifiedOptPass where
  run : Prog → Prog
  preserves_exec : ∀ p s s' tr, execProg s p = .ok s' tr → execProg s (run p) = .ok s' tr
  preserves_abi : ∀ p, abiCheckProg p = true → abiCheckProg (run p) = true
  preserves_ct : ∀ p lbl lbl', ctCheckProg lbl p = some lbl' → ctCheckProg lbl (run p) = some lbl'
/-- Theorem 28: Composing two verified optimization passes yields a verified pass. -/
def optCompose (pass2 pass1 : VerifiedOptPass) : VerifiedOptPass where
  run := fun p => pass2.run (pass1.run p)
  preserves_exec := fun p s s' tr hex => pass2.preserves_exec _ s s' tr (pass1.preserves_exec p s s' tr hex)
  preserves_abi := fun p habi => pass2.preserves_abi _ (pass1.preserves_abi p habi)
  preserves_ct := fun p lbl lbl' hct => pass2.preserves_ct _ lbl lbl' (pass1.preserves_ct p lbl lbl' hct)
def elimNop : Prog → Prog | [] => [] | .nop :: rest => elimNop rest | i :: rest => i :: elimNop rest
/-- Theorem 29: `elimNop` preserves exact execution state and observation trace. -/
theorem elimNop_preserves_exec (p : Prog) (s s' : MachineState) (tr : Trace)
    (hex : execProg s p = .ok s' tr) : execProg s (elimNop p) = .ok s' tr := by
  induction p generalizing s tr with
  | nil => exact hex
  | cons i rest ih =>
      cases i with
      | nop =>
          simp only [execProg, stepInstr] at hex
          cases hr : execProg s rest with
          | err _ => simp [hr] at hex
          | ok s2 tr2 => simp only [hr, List.nil_append, StepResult.ok.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; exact ih s tr2 hr
      | _ =>
          simp only [elimNop, execProg] at hex ⊢
          cases h1 : stepInstr s _ with | err _ => simp [h1] at hex | ok s1 tr1 =>
          simp only [h1] at hex
          cases h2 : execProg s1 rest with | err _ => simp [h2] at hex | ok s2 tr2 =>
          simp only [h2, StepResult.ok.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; dsimp only; rw [ih s1 tr2 h2]
/-- Theorem 30: `elimNop` preserves ABI verification. -/
theorem elimNop_preserves_abi (p : Prog) (habi : abiCheckProg p = true) : abiCheckProg (elimNop p) = true := by
  have h1 : ∀ q, q.all abiCheckInstr = true → (elimNop q).all abiCheckInstr = true := by
    intro q; induction q with
    | nil => intro _; rfl
    | cons i rest ih => cases i with
      | nop => simp only [elimNop, List.all_cons, Bool.and_eq_true]; intro h; exact ih h.2
      | _ => simp only [elimNop, List.all_cons, Bool.and_eq_true]; intro h; exact ⟨h.1, ih h.2⟩
  have h2 : ∀ q, spDelta (elimNop q) = spDelta q := by
    intro q; induction q with
    | nil => rfl
    | cons i rest ih => cases i with | nop => simp [elimNop, spDelta, spDeltaInstr, ih] | _ => simp [elimNop, spDelta, ih]
  simp only [abiCheckProg, Bool.and_eq_true, decide_eq_true_eq] at habi ⊢; exact ⟨h1 p habi.1, by rw [h2 p]; exact habi.2⟩
/-- Theorem 31: `elimNop` preserves CT verification. -/
theorem elimNop_preserves_ct (p : Prog) (lbl lbl' : Nat → SecLabel)
    (hct : ctCheckProg lbl p = some lbl') : ctCheckProg lbl (elimNop p) = some lbl' := by
  induction p generalizing lbl with
  | nil => exact hct
  | cons i rest ih =>
      cases i with
      | nop => simp only [ctCheckProg, ctCheckInstr] at hct; exact ih lbl hct
      | _ =>
          simp only [elimNop, ctCheckProg] at hct ⊢
          cases h1 : ctCheckInstr lbl _ with | none => simp [h1] at hct | some lbl1 => simp only [h1] at hct; exact ih lbl1 hct
def elimNopPass : VerifiedOptPass := ⟨elimNop, elimNop_preserves_exec, elimNop_preserves_abi, elimNop_preserves_ct⟩
def peepholeDupDrop : Prog → Prog
  | [] => []
  | .dup r1 :: .drop r2 :: rest => if r1 = r2 then peepholeDupDrop rest else .dup r1 :: .drop r2 :: peepholeDupDrop rest
  | i :: rest => i :: peepholeDupDrop rest
/-- Theorem 32: Adjacent `dup r; drop r` cancels identically on any live cell. -/
theorem dup_drop_state_cancel {s s2 : MachineState} {r : Nat} {tr : Trace}
    (hex : execProg s [.dup r, .drop r] = .ok s2 tr) : s2 = s ∧ tr = [] := by
  simp only [execProg] at hex
  cases h1 : stepInstr s (.dup r) with
  | err _ => simp [h1] at hex
  | ok s1 tr1 =>
      simp only [h1] at hex; simp only [stepInstr] at h1
      cases hc : s.heap (s.ptrs r) with
      | freed => simp [hc] at h1
      | live rc lbl v =>
          simp only [hc] at h1; split at h1
          · rename_i hpos; simp only [StepResult.ok.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
            have hgt0 : rc + 1 > 0 := by omega
            have hne1 : ¬ (rc + 1 = 1) := by omega
            have hlookup : upd s.heap (s.ptrs r) (.live (rc + 1) lbl v) (s.ptrs r) = .live (rc + 1) lbl v := by simp [upd]
            have h2 : stepInstr { s with heap := upd s.heap (s.ptrs r) (.live (rc + 1) lbl v),
                                         owners := s.ptrs r :: s.owners } (.drop r) = .ok s [] := by
              simp only [stepInstr, hlookup, hgt0, ↓reduceIte, hne1, removeOne_cons_self, Nat.add_sub_cancel, ← hc, upd_restore]
            simp only [h2, List.nil_append, StepResult.ok.injEq] at hex; exact ⟨hex.1.symm, hex.2.symm⟩
          · cases h1
/-- Theorem 33: `peepholeDupDrop` preserves exact execution state and observation trace. -/
theorem peepholeDupDrop_preserves_exec (p : Prog) (s s' : MachineState) (tr : Trace)
    (hex : execProg s p = .ok s' tr) : execProg s (peepholeDupDrop p) = .ok s' tr := by
  fun_induction peepholeDupDrop p generalizing s tr with
  | case1 => exact hex
  | case2 r1 rest ih =>
      have hsplit : ([Instr.dup r1, Instr.drop r1] ++ rest) = Instr.dup r1 :: Instr.drop r1 :: rest := rfl
      rw [← hsplit, execProg_append] at hex
      cases hdd : execProg s [.dup r1, .drop r1] with
      | err _ => simp [hdd] at hex
      | ok sm tm =>
          simp only [hdd] at hex; have ⟨hsm, htm⟩ := dup_drop_state_cancel hdd
          rw [hsm, htm] at hex
          cases hrest : execProg s rest with
          | err _ => simp [hrest] at hex
          | ok sf tf => simp only [hrest, List.nil_append, StepResult.ok.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; exact ih s tf hrest
  | case3 r1 r2 rest _ ih =>
      simp only [execProg] at hex ⊢
      cases h1 : stepInstr s (.dup r1) with | err _ => simp [h1] at hex | ok s1 tr1 =>
      simp only [h1] at hex
      cases h2 : stepInstr s1 (.drop r2) with | err _ => simp [h2] at hex | ok s2 tr2 =>
      simp only [h2] at hex
      cases h3 : execProg s2 rest with | err _ => simp [h3] at hex | ok s3 tr3 =>
      simp only [h3, StepResult.ok.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; dsimp only; rw [h2]; dsimp only; rw [ih s2 tr3 h3]
  | case4 i rest _ ih =>
      simp only [execProg] at hex ⊢
      cases h1 : stepInstr s i with | err _ => simp [h1] at hex | ok s1 tr1 =>
      simp only [h1] at hex
      cases h2 : execProg s1 rest with | err _ => simp [h2] at hex | ok s2 tr2 =>
      simp only [h2, StepResult.ok.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; dsimp only; rw [ih s1 tr2 h2]
/-- Theorem 34: `peepholeDupDrop` preserves ABI verification. -/
theorem peepholeDupDrop_preserves_abi (p : Prog) (habi : abiCheckProg p = true) : abiCheckProg (peepholeDupDrop p) = true := by
  have h1 : ∀ q, q.all abiCheckInstr = true → (peepholeDupDrop q).all abiCheckInstr = true := by
    intro q; fun_induction peepholeDupDrop q with
    | case1 => intro _; rfl
    | case2 _ _ ih => simp only [List.all_cons, Bool.and_eq_true]; intro h; exact ih h.2.2
    | case3 _ _ _ _ ih => simp only [List.all_cons, Bool.and_eq_true]; intro h; exact ⟨h.1, h.2.1, ih h.2.2⟩
    | case4 _ _ _ ih => simp only [List.all_cons, Bool.and_eq_true]; intro h; exact ⟨h.1, ih h.2⟩
  have h2 : ∀ q, spDelta (peepholeDupDrop q) = spDelta q := by
    intro q; fun_induction peepholeDupDrop q with
    | case1 => rfl
    | case2 _ _ ih => simp [spDelta, spDeltaInstr, ih]
    | case3 _ _ _ _ ih => simp [spDelta, spDeltaInstr, ih]
    | case4 _ _ _ ih => simp [spDelta, ih]
  simp only [abiCheckProg, Bool.and_eq_true, decide_eq_true_eq] at habi ⊢; exact ⟨h1 p habi.1, by rw [h2 p]; exact habi.2⟩
/-- Theorem 35: `peepholeDupDrop` preserves CT verification. -/
theorem peepholeDupDrop_preserves_ct (p : Prog) (lbl lbl' : Nat → SecLabel)
    (hct : ctCheckProg lbl p = some lbl') : ctCheckProg lbl (peepholeDupDrop p) = some lbl' := by
  fun_induction peepholeDupDrop p generalizing lbl with
  | case1 => exact hct
  | case2 _ _ ih => simp only [ctCheckProg, ctCheckInstr] at hct; exact ih lbl hct
  | case3 _ _ _ _ ih => simp only [ctCheckProg, ctCheckInstr] at hct ⊢; exact ih lbl hct
  | case4 i _ _ ih =>
      simp only [ctCheckProg] at hct ⊢
      cases h1 : ctCheckInstr lbl i with | none => simp [h1] at hct | some lbl1 => simp only [h1] at hct; exact ih lbl1 hct
def peepholeDupDropPass : VerifiedOptPass :=
  ⟨peepholeDupDrop, peepholeDupDrop_preserves_exec, peepholeDupDrop_preserves_abi, peepholeDupDrop_preserves_ct⟩
def optPipeline : VerifiedOptPass := optCompose peepholeDupDropPass elimNopPass

/-! ## 6. Master End-to-End Compositional Safety Theorem -/
structure VerifiedPipelineCert (p : Prog) (env : StaticEnv) (s : MachineState) : Prop where
  static_ok : ∃ env', staticCheckProg env p = some env'
  static_valid : StaticValid env s
  hwf_init : HeapWellFormed s
  rc_safe : RcSafeProg s p
  abi_ok : abiCheckProg p = true
  sp_aligned : s.sp % 16 = 0
  ct_ok : ∃ lbl', ctCheckProg env.regLbl p = some lbl'
/-- Theorem 36: Any pipeline-certified source program terminates without faults. -/
theorem certified_source_terminates_safely {p : Prog} {env : StaticEnv} {s : MachineState}
    (cert : VerifiedPipelineCert p env s) : ∃ s' tr, execProg s p = .ok s' tr := by
  rcases cert.static_ok with ⟨env', hst⟩; have hnc := staticCheckProg_no_crash hst cert.static_valid
  have hnu := rcSafeProg_no_uaf cert.rc_safe; have habiAll : p.all abiCheckInstr = true := by
    have h := cert.abi_ok; simp only [abiCheckProg, Bool.and_eq_true] at h; exact h.1
  have hna := abiCheckProg_no_fault habiAll cert.sp_aligned
  cases hex : execProg s p with
  | ok s' tr => exact ⟨s', tr, rfl⟩
  | err f => cases f with
    | crashFault => exact False.elim (hnc hex)
    | uafFault => exact False.elim (hnu hex)
    | abiFault => exact False.elim (hna hex)

/-- Theorem 37 (MASTER COMPOSITIONAL THEOREM):
    Composes Static Checker + Beyond-Perceus RC + Verified IR Opts + Backend ABI/CT Verifier
    to guarantee crash-free, UAF-free, ABI-safe, leak-free (on empty owners), and CT
    non-interfering execution of any optimized certified program. -/
theorem zed_pipeline_e2e_safety
    {p : Prog} {env : StaticEnv} {s1 s2 : MachineState} (opt : VerifiedOptPass)
    (cert1 : VerifiedPipelineCert p env s1) (cert2 : VerifiedPipelineCert p env s2)
    (hlo : LowEquiv env.regLbl s1 s2) :
    ∃ s1' s2' tr1 tr2 lbl',
      execProg s1 (opt.run p) = .ok s1' tr1 ∧ execProg s2 (opt.run p) = .ok s2' tr2 ∧
      HeapWellFormed s1' ∧ HeapWellFormed s2' ∧
      (s1'.owners = [] → ∀ a, s1'.heap a = .freed) ∧ (s2'.owners = [] → ∀ a, s2'.heap a = .freed) ∧
      s1'.sp = s1.sp ∧ s1'.sp % 16 = 0 ∧ (∀ r, isCalleeSaved r = true → s1'.regs r = s1.regs r) ∧
      s2'.sp = s2.sp ∧ s2'.sp % 16 = 0 ∧ (∀ r, isCalleeSaved r = true → s2'.regs r = s2.regs r) ∧
      tr1 = tr2 ∧ LowEquiv lbl' s1' s2' := by
  rcases certified_source_terminates_safely cert1 with ⟨s1', tr1, hex1⟩; rcases certified_source_terminates_safely cert2 with ⟨s2', tr2, hex2⟩
  rcases cert1.ct_ok with ⟨lbl', hct⟩; have hopt1 := opt.preserves_exec p s1 s1' tr1 hex1
  have hopt2 := opt.preserves_exec p s2 s2' tr2 hex2; have habiOpt := opt.preserves_abi p cert1.abi_ok
  have hctOpt := opt.preserves_ct p env.regLbl lbl' hct; have hwf1 := execProg_preserves_hwf cert1.hwf_init hopt1
  have hwf2 := execProg_preserves_hwf cert2.hwf_init hopt2; have ⟨hsp1, hal1, hcs1⟩ := abiCheckProg_sound habiOpt cert1.sp_aligned hopt1
  have ⟨hsp2, hal2, hcs2⟩ := abiCheckProg_sound habiOpt cert2.sp_aligned hopt2
  have ⟨htr, hlo'⟩ := ct_prog_noninterference hctOpt hlo hopt1 hopt2; exact ⟨s1', s2', tr1, tr2, lbl', hopt1, hopt2, hwf1, hwf2,
    zero_leaks_of_empty_owners hwf1, zero_leaks_of_empty_owners hwf2,
    hsp1, hal1, hcs1, hsp2, hal2, hcs2, htr, hlo'⟩

/-! ## 7. Concrete Certified Witness & Negative-Control Counterexamples -/
def initEnv : StaticEnv := ⟨fun r => if r = 0 then .sec else .pub, fun _ => false⟩
def initState (secretVal : Int) : MachineState :=
  ⟨fun r => if r = 0 then secretVal else 0, fun _ => 0, fun _ => .freed, 0, [], 64⟩
def demoProg : Prog :=
  [ .adjSp (-16), .loadConst 1 10, .loadConst 2 2, .safeDiv 3 1 2,
    .alloc 0 .sec 99, .dup 0, .drop 0, .reuse 0 .sec 42, .drop 0,
    .ctSelect 4 0 1 2, .pubBranch 2, .nop, .adjSp 16 ]
/-- Theorem 38 (Concrete Witness): `demoProg` is certified on any secret input and executes under `optPipeline` with zero leaks, balanced `sp = 64`, and identical CT traces. -/
theorem witness_e2e_safe (sec1 sec2 : Int) :
    ∃ s1' s2' tr1 tr2 lbl',
      execProg (initState sec1) (optPipeline.run demoProg) = .ok s1' tr1 ∧
      execProg (initState sec2) (optPipeline.run demoProg) = .ok s2' tr2 ∧
      (∀ a, s1'.heap a = .freed) ∧ (∀ a, s2'.heap a = .freed) ∧
      s1'.sp = 64 ∧ s2'.sp = 64 ∧ tr1 = tr2 ∧ LowEquiv lbl' s1' s2' := by
  have hcert : ∀ sec, VerifiedPipelineCert demoProg initEnv (initState sec) := fun sec => by
    refine ⟨⟨_, rfl⟩, (fun _ h => by simp [initEnv] at h), ?_, ?_, by decide, rfl, ⟨_, rfl⟩⟩
    · exact ⟨fun _ _ => rfl, (fun _ _ _ _ h => nomatch h), fun _ => rfl⟩
    · simp only [RcSafeProg, RcSafeInstr, demoProg, stepInstr, initState]
      refine ⟨trivial, fun _ _ h => ?_⟩; simp at h; rcases h with ⟨rfl, _⟩
      refine ⟨trivial, fun _ _ h => ?_⟩; cases h; refine ⟨trivial, fun _ _ h => ?_⟩; cases h
      refine ⟨trivial, fun _ _ h => ?_⟩; simp [upd] at h; rcases h with ⟨rfl, _⟩
      refine ⟨trivial, fun _ _ h => ?_⟩; cases h
      refine ⟨⟨1, .sec, 99, by simp [upd], by omega⟩, fun _ _ h => ?_⟩; simp [upd] at h; rcases h with ⟨rfl, _⟩
      refine ⟨⟨2, .sec, 99, by simp [upd], by omega⟩, fun _ _ h => ?_⟩; simp [upd, removeOne] at h; rcases h with ⟨rfl, _⟩
      refine ⟨⟨.sec, 99, by simp [upd]⟩, fun _ _ h => ?_⟩; simp [upd] at h; rcases h with ⟨rfl, _⟩
      refine ⟨⟨1, .sec, 42, by simp [upd], by omega⟩, fun _ _ h => ?_⟩; simp [upd, removeOne] at h; rcases h with ⟨rfl, _⟩
      refine ⟨trivial, fun _ _ h => ?_⟩; cases h; refine ⟨trivial, fun _ _ h => ?_⟩; cases h
      refine ⟨trivial, fun _ _ h => ?_⟩; cases h
      exact ⟨trivial, fun _ _ _ => trivial⟩
  have hlo : LowEquiv initEnv.regLbl (initState sec1) (initState sec2) := by
    refine ⟨?_, rfl, fun _ => .freed, rfl, rfl, rfl⟩
    intro r hr; simp only [initEnv] at hr
    by_cases h0 : r = 0 <;> simp [initState, h0] at hr ⊢
  rcases zed_pipeline_e2e_safety optPipeline (hcert sec1) (hcert sec2) hlo with
    ⟨s1', s2', tr1, tr2, lbl', h1, h2, _, _, hlk1, hlk2, hsp1, _, _, hsp2, _, _, htr, hlo'⟩
  have hemp : ∀ sec s' tr, execProg (initState sec) (optPipeline.run demoProg) = .ok s' tr → s'.owners = [] := by
    intro sec s' tr hex; simp only [optPipeline, optCompose, peepholeDupDropPass, elimNopPass, demoProg,
               elimNop, peepholeDupDrop, execProg, stepInstr, initState, upd] at hex
    simp at hex; rcases hex with ⟨rfl, _⟩; rfl
  exact ⟨s1', s2', tr1, tr2, lbl', h1, h2, hlk1 (hemp sec1 s1' tr1 h1), hlk2 (hemp sec2 s2' tr2 h2),
         hsp1, hsp2, htr, hlo'⟩
/-- Theorem 39 (Negative Control 1 — Stage 1): Division by zero is rejected statically and crashes. -/
theorem neg_div_zero_crashes : staticCheckProg initEnv [.safeDiv 3 1 2] = none ∧ execProg (initState 0) [.safeDiv 3 1 2] = .err .crashFault := ⟨rfl, rfl⟩
/-- Theorem 40 (Negative Control 2 — Stage 2): Double-drop triggers `uafFault`. -/
theorem neg_uaf_after_drop : execProg (initState 0) [.alloc 0 .pub 1, .drop 0, .drop 0] = .err .uafFault := rfl
/-- Theorem 41 (Negative Control 3 — Stage 2): Missing `drop` leaves a live heap leak. -/
theorem neg_leak_missing_drop : ∃ s' tr, execProg (initState 0) [.alloc 0 .pub 7] = .ok s' tr ∧ s'.heap 0 ≠ .freed := ⟨_, _, rfl, by simp [upd, initState]⟩
/-- Theorem 42 (Negative Control 4 — Stage 4 CT): Branching on secret `r0` is rejected and leaks. -/
theorem neg_ct_secret_branch_leaks :
    ctCheckProg initEnv.regLbl [.pubBranch 0] = none ∧
    ∃ s1' s2' tr1 tr2,
      execProg (initState 0) [.pubBranch 0] = .ok s1' tr1 ∧
      execProg (initState 1) [.pubBranch 0] = .ok s2' tr2 ∧ tr1 ≠ tr2 :=
  ⟨rfl, _, _, _, _, rfl, rfl, by decide⟩
/-- Theorem 43 (Negative Control 5 — Stage 4 ABI): Unaligned stack shift is rejected and faults. -/
theorem neg_abi_unaligned_sp : abiCheckProg [.adjSp (-8)] = false ∧ execProg (initState 0) [.adjSp (-8)] = .err .abiFault := ⟨rfl, rfl⟩

end ZedCompilerEndToEndSafetyCompositionSound
