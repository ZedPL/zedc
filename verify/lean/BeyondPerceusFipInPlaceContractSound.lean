/-
  Beyond-Perceus — Opt-In @inPlace (FP^2 / FIP) Static Contract Soundness (ZedPL/zedc)
  Module: verify/lean/BeyondPerceusFipInPlaceContractSound.lean
  Formalizes Zed's opt-in `@inPlace` linear-credit & reuse-token verifier (`inplace_contract.zed`,
  `ir_opt_inplace_contract.zed`): operational heap/RC/reuse-token/COW semantics, static contract
  checker, refinement invariant (`StateRel`), master theorem (`inplace_contract_sound`: zero fresh
  allocations, zero net heap growth, exact conservation when drop-free, zero O(n) COW copies),
  opt-in non-interference (`unannotated_never_fails`), and executable witnesses / CE1–CE6.
  Pure Lean 4 `Init` (zero imports, zero `sorry`, zero `axiom`, zero `admit`).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusFipInPlaceContractSound.lean
-/
namespace ZedVerify.BeyondPerceusFipInPlaceContractSound
/-! ## Section 1: Runtime Heap, Ownership Cardinality, and Reuse Tokens -/
abbrev Var := Nat
abbrev Loc := Nat
abbrev TokId := Nat
abbrev SizeClass := Nat
inductive Card where | uniq | shared deriving DecidableEq, Repr
structure HeapCell where
  rc : Nat
  sizeClass : SizeClass
  len : Nat
  payload : Nat
  alive : Bool
  deriving DecidableEq, Repr
structure ReuseTok where
  loc : Loc
  sizeClass : SizeClass
  deriving DecidableEq, Repr
structure RuntimeState where
  heap : Loc → Option HeapCell
  env : Var → Option Loc
  toks : TokId → Option ReuseTok
  nextLoc : Loc
  liveCount : Nat
  freshAllocs : Nat
  reusedAllocs : Nat
  cowCopies : Nat
  cowElemsCopied : Nat
def updMap {α β : Type} [DecidableEq α] (m : α → Option β) (k : α) (v : Option β) : α → Option β :=
  fun x => if x = k then v else m x
theorem updMap_eq {α β : Type} [DecidableEq α] (m : α → Option β) (k : α) (v : Option β) : updMap m k v k = v := by simp [updMap]
theorem updMap_ne {α β : Type} [DecidableEq α] (m : α → Option β) (k x : α) (v : Option β) (h : x ≠ k) : updMap m k v x = m x := by simp [updMap, h]
/-! ## Section 2: FIP IR Instructions, Statements, and Operational Semantics -/
inductive FipInstr where
  | updateInPlace (dst src : Var) (delta : Nat) | dismantleReset (tok : TokId) (src : Var)
  | allocReuse (dst : Var) (tok : TokId) (sc : SizeClass) (len payload : Nat)
  | freshAlloc (dst : Var) (sc : SizeClass) (len payload : Nat)
  | rcDup (dst src : Var) | rcDrop (src : Var) | borrowRead (src : Var)
  deriving DecidableEq, Repr
inductive FipStmt where
  | noop | instr (i : FipInstr) | seq (s1 s2 : FipStmt)
  | ite (cond : Bool) (tBranch eBranch : FipStmt) | loop (iters : Nat) (body : FipStmt)
  deriving DecidableEq, Repr
def allocFreshCell (dst : Var) (sc : SizeClass) (len payload : Nat) (st : RuntimeState) : RuntimeState :=
  let nl := st.nextLoc
  { st with heap := updMap st.heap nl (some { rc := 1, sizeClass := sc, len := len, payload := payload, alive := true })
            env := updMap st.env dst (some nl), nextLoc := nl + 1, liveCount := st.liveCount + 1, freshAllocs := st.freshAllocs + 1 }
def withCell (st : RuntimeState) (src : Var) (f : Loc → HeapCell → RuntimeState) : RuntimeState :=
  match st.env src with | some loc => (match st.heap loc with | some c => f loc c | none => st) | none => st
def execInstr (i : FipInstr) (st : RuntimeState) : RuntimeState :=
  match i with
  | .updateInPlace dst src delta => withCell st src fun loc c =>
      if c.alive && c.rc == 1 then
        { st with heap := updMap st.heap loc (some { c with payload := c.payload + delta }), env := updMap (updMap st.env src none) dst (some loc) }
      else if c.alive then
        let nl := st.nextLoc
        let h2 := updMap (updMap st.heap loc (some { c with rc := c.rc - 1 })) nl (some { c with rc := 1, payload := c.payload + delta })
        { st with heap := h2, env := updMap (updMap st.env src none) dst (some nl), nextLoc := nl + 1, liveCount := st.liveCount + 1
                  freshAllocs := st.freshAllocs + 1, cowCopies := st.cowCopies + 1, cowElemsCopied := st.cowElemsCopied + c.len }
      else st
  | .dismantleReset tok src => withCell st src fun loc c =>
      if c.alive && c.rc == 1 then
        { st with heap := updMap st.heap loc (some { c with rc := 0, alive := false }), env := updMap st.env src none
                  toks := updMap st.toks tok (some { loc := loc, sizeClass := c.sizeClass }), liveCount := st.liveCount - 1 }
      else if c.alive then { st with heap := updMap st.heap loc (some { c with rc := c.rc - 1 }), env := updMap st.env src none }
      else st
  | .allocReuse dst tok sc len payload => match st.toks tok with
      | some rt => (match st.heap rt.loc with
          | some c => if !c.alive && rt.sizeClass == sc && c.sizeClass == sc then
                let c' : HeapCell := { rc := 1, sizeClass := sc, len := len, payload := payload, alive := true }
                { st with heap := updMap st.heap rt.loc (some c'), env := updMap st.env dst (some rt.loc)
                          toks := updMap st.toks tok none, liveCount := st.liveCount + 1, reusedAllocs := st.reusedAllocs + 1 }
              else allocFreshCell dst sc len payload { st with toks := updMap st.toks tok none }
          | none => allocFreshCell dst sc len payload { st with toks := updMap st.toks tok none })
      | none => allocFreshCell dst sc len payload st
  | .freshAlloc dst sc len payload => allocFreshCell dst sc len payload st
  | .rcDup dst src => withCell st src fun loc c =>
      { st with heap := updMap st.heap loc (some { c with rc := c.rc + 1 }), env := updMap st.env dst (some loc) }
  | .rcDrop src => withCell st src fun loc c =>
      if c.alive && c.rc == 1 then { st with heap := updMap st.heap loc (some { c with rc := 0, alive := false }), env := updMap st.env src none, liveCount := st.liveCount - 1 }
      else if c.alive then { st with heap := updMap st.heap loc (some { c with rc := c.rc - 1 }), env := updMap st.env src none }
      else st
  | .borrowRead _ => st
def execLoop (step : RuntimeState → RuntimeState) : Nat → RuntimeState → RuntimeState
  | 0, st => st | n + 1, st => execLoop step n (step st)
def execStmt : FipStmt → RuntimeState → RuntimeState
  | .noop, st => st | .instr i, st => execInstr i st | .seq s1 s2, st => execStmt s2 (execStmt s1 st)
  | .ite c tB eB, st => if c then execStmt tB st else execStmt eB st | .loop n b, st => execLoop (execStmt b) n st
def isDropFree : FipStmt → Bool
  | .noop => true | .instr (.rcDrop _) => false | .instr _ => true
  | .seq s1 s2 => isDropFree s1 && isDropFree s2 | .ite _ tB eB => isDropFree tB && isDropFree eB | .loop _ b => isDropFree b
/-! ## Section 3: Opt-In `@inPlace` Linear Credit & Reuse-Token Static Checker -/
inductive ContractErr where
  | rcDupForbidden (src : Var) | nonUniqueUpdate (src : Var) | nonUniqueReset (src : Var)
  | nonUniqueDrop (src : Var) | overwriteLiveVar (dst : Var) | unmatchedFreshAlloc (dst : Var)
  | missingOrSpentToken (tok : TokId) | sizeClassMismatch (tok : TokId) (haveSc wantSc : SizeClass)
  | tokenOverwriteLeak (tok : TokId) | unconsumedTokenLeak (remaining : Nat)
  | branchCreditMismatch | loopCreditDrift | unboundVar (v : Var)
  deriving DecidableEq, Repr
def assocLookup {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none | (k, v) :: r, x => if x = k then some v else assocLookup r x
def assocRemove {α β : Type} [DecidableEq α] : List (α × β) → α → List (α × β)
  | [], _ => [] | (k, v) :: r, x => if x = k then assocRemove r x else (k, v) :: assocRemove r x
def countUniq : List (Var × (Card × SizeClass)) → Nat
  | [] => 0 | (_, (.uniq, _)) :: r => countUniq r + 1 | (_, (.shared, _)) :: r => countUniq r
structure StaticEnv where
  vars : List (Var × (Card × SizeClass))
  credits : List (TokId × SizeClass)
  deriving DecidableEq, Repr
def checkInstr (se : StaticEnv) (i : FipInstr) : Except ContractErr StaticEnv :=
  match i with
  | .updateInPlace dst src _ => match assocLookup se.vars src with
      | none => .error (.unboundVar src) | some (.shared, _) => .error (.nonUniqueUpdate src)
      | some (.uniq, sc) => if dst ≠ src ∧ (assocLookup se.vars dst).isSome then .error (.overwriteLiveVar dst)
          else .ok { se with vars := (dst, (.uniq, sc)) :: assocRemove se.vars src }
  | .dismantleReset tok src => match assocLookup se.vars src with
      | none => .error (.unboundVar src) | some (.shared, _) => .error (.nonUniqueReset src)
      | some (.uniq, sc) => if (assocLookup se.credits tok).isSome then .error (.tokenOverwriteLeak tok)
          else .ok { vars := assocRemove se.vars src, credits := (tok, sc) :: se.credits }
  | .allocReuse dst tok sc _ _ =>
      if (assocLookup se.vars dst).isSome then .error (.overwriteLiveVar dst)
      else match assocLookup se.credits tok with
        | none => .error (.missingOrSpentToken tok)
        | some hSc => if hSc = sc then .ok { vars := (dst, (.uniq, sc)) :: se.vars, credits := assocRemove se.credits tok }
            else .error (.sizeClassMismatch tok hSc sc)
  | .freshAlloc dst _ _ _ => .error (.unmatchedFreshAlloc dst)
  | .rcDup _ src => .error (.rcDupForbidden src)
  | .rcDrop src => match assocLookup se.vars src with
      | none => .error (.unboundVar src) | some (.shared, _) => .error (.nonUniqueDrop src)
      | some (.uniq, _) => .ok { se with vars := assocRemove se.vars src }
  | .borrowRead src => match assocLookup se.vars src with | none => .error (.unboundVar src) | some _ => .ok se
def checkStmt (se : StaticEnv) : FipStmt → Except ContractErr StaticEnv
  | .noop => .ok se | .instr i => checkInstr se i
  | .seq s1 s2 => do let se1 ← checkStmt se s1; checkStmt se1 s2
  | .ite _ tB eB => do let seT ← checkStmt se tB; let seE ← checkStmt se eB; if seT = seE then .ok seT else .error .branchCreditMismatch
  | .loop _ body => do let se' ← checkStmt se body; if se' = se then .ok se else .error .loopCreditDrift
structure FipFunc where
  isInPlace : Bool
  params : List (Var × SizeClass)
  body : FipStmt
  deriving DecidableEq, Repr
def initStaticEnv (params : List (Var × SizeClass)) : StaticEnv :=
  { vars := params.map (fun (v, sc) => (v, (.uniq, sc))), credits := [] }
def checkFunction (fn : FipFunc) : Except ContractErr Unit :=
  if !fn.isInPlace then .ok ()
  else match checkStmt (initStaticEnv fn.params) fn.body with
    | .error e => .error e
    | .ok seF => if seF.credits.isEmpty then .ok () else .error (.unconsumedTokenLeak seF.credits.length)
/-! ## Section 4: Association-List & Linear Credit Arithmetic Lemmas -/
theorem assocLookup_remove_eq {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) : assocLookup (assocRemove l k) k = none := by
  induction l with | nil => rfl | cons hd tl ih => rcases hd with ⟨k', v'⟩; simp only [assocRemove]; split <;> simp_all [assocLookup]
theorem assocLookup_remove_ne {α β : Type} [DecidableEq α] (l : List (α × β)) (k x : α) (hne : x ≠ k) : assocLookup (assocRemove l k) x = assocLookup l x := by
  induction l with | nil => rfl | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩; by_cases hk : k = k'
    · subst hk; simp [assocRemove, assocLookup, hne, ih]
    · by_cases hx : x = k'
      · subst hx; simp [assocRemove, assocLookup, hk]
      · simp [assocRemove, assocLookup, hk, hx, ih]
theorem assocRemove_eq_of_not_mem {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) (h : k ∉ l.map Prod.fst) : assocRemove l k = l := by
  induction l with | nil => rfl | cons hd tl ih => rcases hd with ⟨k', v'⟩; simp only [List.map_cons, List.mem_cons, not_or] at h; simp [assocRemove, h.1, ih h.2]
theorem assocRemove_length_nodup {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) (v : β)
    (hnd : (l.map Prod.fst).Nodup) (hl : assocLookup l k = some v) : (assocRemove l k).length + 1 = l.length := by
  induction l with | nil => simp [assocLookup] at hl | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩; simp only [List.map_cons, List.nodup_cons] at hnd; by_cases hk : k = k'
    · subst hk; simp [assocRemove, assocRemove_eq_of_not_mem tl k hnd.1]
    · simp only [assocLookup, hk, ↓reduceIte] at hl; simp only [assocRemove, hk, ↓reduceIte, List.length_cons]; have := ih hnd.2 hl; omega
theorem mem_map_fst_of_assocRemove {α β : Type} [DecidableEq α] (l : List (α × β)) (k x : α)
    (h : x ∈ (assocRemove l k).map Prod.fst) : x ∈ l.map Prod.fst := by
  induction l with | nil => simp [assocRemove] at h | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩; by_cases hk : k = k'
    · subst hk; simp only [assocRemove, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)
    · simp only [assocRemove, hk, ↓reduceIte, List.map_cons, List.mem_cons] at h; rcases h with rfl | hr; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih hr)
theorem nodup_assocRemove {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α)
    (hnd : (l.map Prod.fst).Nodup) : ((assocRemove l k).map Prod.fst).Nodup := by
  induction l with | nil => exact hnd | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩; simp only [List.map_cons, List.nodup_cons] at hnd; by_cases hk : k = k'
    · subst hk; simp only [assocRemove, ↓reduceIte]; exact ih hnd.2
    · simp only [assocRemove, hk, ↓reduceIte, List.map_cons, List.nodup_cons]; exact ⟨fun hm => hnd.1 (mem_map_fst_of_assocRemove tl k k' hm), ih hnd.2⟩
theorem not_mem_of_assocLookup_none {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) (h : assocLookup l k = none) : k ∉ l.map Prod.fst := by
  induction l with | nil => simp | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩; by_cases hk : k = k'
    · simp [assocLookup, hk] at h
    · simp only [assocLookup, hk, ↓reduceIte] at h; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hk, ih h⟩
private theorem nodup_cons_of_none {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) (v : β)
    (hnone : assocLookup l k = none) (hnd : (l.map Prod.fst).Nodup) : (((k, v) :: l).map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨not_mem_of_assocLookup_none l k hnone, hnd⟩
theorem countUniq_remove_uniq (l : List (Var × (Card × SizeClass))) (k : Var) (sc : SizeClass)
    (hnd : (l.map Prod.fst).Nodup) (hl : assocLookup l k = some (.uniq, sc)) : countUniq (assocRemove l k) + 1 = countUniq l := by
  induction l with | nil => simp [assocLookup] at hl | cons hd tl ih =>
    rcases hd with ⟨k', ⟨c', sc'⟩⟩; simp only [List.map_cons, List.nodup_cons] at hnd; by_cases hk : k = k'
    · subst hk; simp only [assocLookup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨hc, _⟩; subst hc; simp [assocRemove, assocRemove_eq_of_not_mem tl k hnd.1, countUniq]
    · simp only [assocLookup, hk, ↓reduceIte] at hl; have := ih hnd.2 hl; cases c' <;> simp [assocRemove, hk, countUniq] <;> omega
/-! ## Section 5: Heap-to-Static Refinement Invariant & Single-Step Soundness -/
structure StateRel (se : StaticEnv) (st : RuntimeState) : Prop where
  varsNodup  : (se.vars.map Prod.fst).Nodup
  credsNodup : (se.credits.map Prod.fst).Nodup
  uniqLive   : ∀ v sc, assocLookup se.vars v = some (.uniq, sc) →
      ∃ loc cell, st.env v = some loc ∧ st.heap loc = some cell ∧ cell.alive = true ∧ cell.rc = 1 ∧ cell.sizeClass = sc
  uniqInj    : ∀ v1 v2 sc1 sc2 loc1 loc2, assocLookup se.vars v1 = some (.uniq, sc1) →
      assocLookup se.vars v2 = some (.uniq, sc2) → st.env v1 = some loc1 → st.env v2 = some loc2 → loc1 = loc2 → v1 = v2
  credValid  : ∀ t sc, assocLookup se.credits t = some sc →
      ∃ rtok cell, st.toks t = some rtok ∧ rtok.sizeClass = sc ∧ st.heap rtok.loc = some cell ∧ cell.alive = false ∧ cell.sizeClass = sc
  credInj    : ∀ t1 t2 sc1 sc2 r1 r2, assocLookup se.credits t1 = some sc1 →
      assocLookup se.credits t2 = some sc2 → st.toks t1 = some r1 → st.toks t2 = some r2 → r1.loc = r2.loc → t1 = t2
  liveBound  : countUniq se.vars ≤ st.liveCount
private theorem rem_uniqLive_pres (se : StaticEnv) (st : RuntimeState) (hrel : StateRel se st)
    (src : Var) (sc : SizeClass) (loc : Loc) (cNew : HeapCell)
    (hlu : assocLookup se.vars src = some (.uniq, sc)) (henv : st.env src = some loc) :
    ∀ v scv, assocLookup (assocRemove se.vars src) v = some (.uniq, scv) →
      ∃ lv cv, updMap st.env src none v = some lv ∧ updMap st.heap loc (some cNew) lv = some cv ∧ cv.alive = true ∧ cv.rc = 1 ∧ cv.sizeClass = scv := by
  intro v scv hlv; have hvs : v ≠ src := fun h => by subst h; rw [assocLookup_remove_eq] at hlv; cases hlv
  rw [assocLookup_remove_ne se.vars src v hvs] at hlv; obtain ⟨lv, cv, hvE, hvH, hvA, hvR, hvS⟩ := hrel.uniqLive v scv hlv
  have hne : lv ≠ loc := fun h => hvs (hrel.uniqInj v src scv sc lv loc hlv hlu hvE henv h)
  exact ⟨lv, cv, by rw [updMap_ne _ src v _ hvs]; exact hvE, by rw [updMap_ne _ loc lv _ hne]; exact hvH, hvA, hvR, hvS⟩
private theorem rem_inj_pres {α β γ : Type} [DecidableEq α] (l : List (α × β)) (m : α → Option γ) (proj : γ → Loc) (k0 : α) (p : β → Prop)
    (hinj : ∀ a1 a2 b1 b2 g1 g2, assocLookup l a1 = some b1 → p b1 → assocLookup l a2 = some b2 → p b2 →
      m a1 = some g1 → m a2 = some g2 → proj g1 = proj g2 → a1 = a2) :
    ∀ a1 a2 b1 b2 g1 g2, assocLookup (assocRemove l k0) a1 = some b1 → p b1 → assocLookup (assocRemove l k0) a2 = some b2 → p b2 →
      updMap m k0 none a1 = some g1 → updMap m k0 none a2 = some g2 → proj g1 = proj g2 → a1 = a2 := by
  intro a1 a2 b1 b2 g1 g2 hl1 hp1 hl2 hp2 hm1 hm2 eq
  have h1 : a1 ≠ k0 := fun h => by subst h; rw [assocLookup_remove_eq] at hl1; cases hl1
  have h2 : a2 ≠ k0 := fun h => by subst h; rw [assocLookup_remove_eq] at hl2; cases hl2
  rw [assocLookup_remove_ne l k0 a1 h1] at hl1; rw [assocLookup_remove_ne l k0 a2 h2] at hl2
  rw [updMap_ne _ k0 a1 _ h1] at hm1; rw [updMap_ne _ k0 a2 _ h2] at hm2; exact hinj a1 a2 b1 b2 g1 g2 hl1 hp1 hl2 hp2 hm1 hm2 eq
private theorem credValid_pres_alive (se : StaticEnv) (st : RuntimeState) (hrel : StateRel se st)
    (loc : Loc) (cell cNew : HeapCell) (hheap : st.heap loc = some cell) (halive : cell.alive = true) :
    ∀ t sct, assocLookup se.credits t = some sct → ∃ rt ct, st.toks t = some rt ∧ rt.sizeClass = sct ∧
      updMap st.heap loc (some cNew) rt.loc = some ct ∧ ct.alive = false ∧ ct.sizeClass = sct := by
  intro t sct hlt; obtain ⟨rt, ct, hT, hS, hH, hD, hCS⟩ := hrel.credValid t sct hlt
  have hne : rt.loc ≠ loc := fun h => by rw [h, hheap] at hH; injection hH with e; rw [← e, halive] at hD; cases hD
  exact ⟨rt, ct, hT, hS, by rw [updMap_ne _ loc rt.loc _ hne]; exact hH, hD, hCS⟩
private theorem ins_inj {α β γ : Type} [DecidableEq α] (l : List (α × β)) (m : α → Option γ) (proj : γ → Loc)
    (k0 : α) (b0 : β) (g0 : γ) (p : β → Prop)
    (hinj : ∀ a1 a2 b1 b2 g1 g2, assocLookup l a1 = some b1 → p b1 → assocLookup l a2 = some b2 → p b2 →
      m a1 = some g1 → m a2 = some g2 → proj g1 = proj g2 → a1 = a2)
    (hdisj : ∀ a b g, a ≠ k0 → assocLookup l a = some b → p b → m a = some g → proj g ≠ proj g0) :
    ∀ a1 a2 b1 b2 g1 g2, assocLookup ((k0, b0) :: l) a1 = some b1 → p b1 → assocLookup ((k0, b0) :: l) a2 = some b2 → p b2 →
      updMap m k0 (some g0) a1 = some g1 → updMap m k0 (some g0) a2 = some g2 → proj g1 = proj g2 → a1 = a2 := by
  intro a1 a2 b1 b2 g1 g2 hl1 hp1 hl2 hp2 hm1 hm2 hpeq; by_cases h1 : a1 = k0 <;> by_cases h2 : a2 = k0
  · rw [h1, h2]
  · subst h1; simp only [assocLookup, h2, ↓reduceIte] at hl2; rw [updMap_eq] at hm1; injection hm1 with e1; subst e1
    rw [updMap_ne _ _ a2 _ h2] at hm2; exact absurd hpeq.symm (hdisj a2 b2 g2 h2 hl2 hp2 hm2)
  · subst h2; simp only [assocLookup, h1, ↓reduceIte] at hl1; rw [updMap_eq] at hm2; injection hm2 with e2; subst e2
    rw [updMap_ne _ _ a1 _ h1] at hm1; exact absurd hpeq (hdisj a1 b1 g1 h1 hl1 hp1 hm1)
  · simp only [assocLookup, h1, h2, ↓reduceIte] at hl1 hl2; rw [updMap_ne _ k0 a1 _ h1] at hm1; rw [updMap_ne _ k0 a2 _ h2] at hm2
    exact hinj a1 a2 b1 b2 g1 g2 hl1 hp1 hl2 hp2 hm1 hm2 hpeq
theorem checkInstr_sound (se se' : StaticEnv) (i : FipInstr) (st : RuntimeState)
    (hchk : checkInstr se i = .ok se') (hrel : StateRel se st) :
    let st' := execInstr i st
    StateRel se' st' ∧ st'.freshAllocs = st.freshAllocs ∧ st'.cowCopies = st.cowCopies ∧
    st'.cowElemsCopied = st.cowElemsCopied ∧ st'.liveCount + se'.credits.length ≤ st.liveCount + se.credits.length ∧
    ((∀ v, i ≠ .rcDrop v) → st'.liveCount + se'.credits.length = st.liveCount + se.credits.length) := by
  have hvInj : ∀ a1 a2 b1 b2 g1 g2, assocLookup se.vars a1 = some b1 → b1.1 = .uniq → assocLookup se.vars a2 = some b2 → b2.1 = .uniq →
      st.env a1 = some g1 → st.env a2 = some g2 → id g1 = id g2 → a1 = a2 := by
    intro a1 a2 ⟨c1, s1⟩ ⟨c2, s2⟩ g1 g2 h1 hc1 h2 hc2 e1 e2 eq; dsimp only [id] at hc1 hc2 eq; subst hc1; subst hc2; exact hrel.uniqInj a1 a2 s1 s2 g1 g2 h1 h2 e1 e2 eq
  cases i with
  | freshAlloc _ _ _ _ | rcDup _ _ => simp [checkInstr] at hchk
  | borrowRead src => simp only [checkInstr] at hchk; cases hlu : assocLookup se.vars src with
      | none => simp [hlu] at hchk | some _ => simp only [hlu, Except.ok.injEq] at hchk; subst hchk; exact ⟨hrel, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
  | updateInPlace dst src delta =>
      simp only [checkInstr] at hchk; cases hlu : assocLookup se.vars src with | none => simp [hlu] at hchk | some val =>
      rcases val with ⟨c, sc⟩; cases c with | shared => simp [hlu] at hchk | uniq =>
      simp only [hlu] at hchk; by_cases hov : dst ≠ src ∧ (assocLookup se.vars dst).isSome = true
      · simp [hov] at hchk
      · simp only [hov, ↓reduceIte, Except.ok.injEq] at hchk; subst hchk
        obtain ⟨loc, cell, henv, hheap, halive, hrc, hsc⟩ := hrel.uniqLive src sc hlu
        let c' : HeapCell := { cell with payload := cell.payload + delta }
        have hexec : execInstr (.updateInPlace dst src delta) st = { st with heap := updMap st.heap loc (some c'), env := updMap (updMap st.env src none) dst (some loc) } := by
          simp [execInstr, withCell, henv, hheap, halive, hrc, c']
        rw [hexec]; dsimp only
        have hdstN : assocLookup (assocRemove se.vars src) dst = none := by
          by_cases hds : dst = src
          · subst hds; exact assocLookup_remove_eq se.vars dst
          · rw [assocLookup_remove_ne se.vars src dst hds]; cases hd : assocLookup se.vars dst with | none => rfl | some _ => exact absurd ⟨hds, by simp [hd]⟩ hov
        have hcnt : countUniq ((dst, (.uniq, sc)) :: assocRemove se.vars src) = countUniq se.vars := countUniq_remove_uniq se.vars src sc hrel.varsNodup hlu
        refine ⟨⟨nodup_cons_of_none _ _ _ hdstN (nodup_assocRemove _ _ hrel.varsNodup), hrel.credsNodup, ?_, ?_,
                 credValid_pres_alive se st hrel loc cell c' hheap halive, hrel.credInj, by dsimp only; rw [hcnt]; exact hrel.liveBound⟩,
                rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
        · intro v scv hlv; dsimp only at hlv ⊢; by_cases hvd : v = dst
          · subst hvd; simp only [assocLookup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv; exact ⟨loc, c', updMap_eq _ _ _, updMap_eq _ _ _, halive, hrc, hlv.2 ▸ hsc⟩
          · simp only [assocLookup, hvd, ↓reduceIte] at hlv
            obtain ⟨lv, cv, hvE, hvH, hvA, hvR, hvS⟩ := rem_uniqLive_pres se st hrel src sc loc c' hlu henv v scv hlv
            exact ⟨lv, cv, by rw [updMap_ne _ dst v _ hvd]; exact hvE, hvH, hvA, hvR, hvS⟩
        · intro v1 v2 sc1 sc2 l1 l2 hl1 hl2 he1 he2 hleq; dsimp only at hl1 hl2 he1 he2
          exact ins_inj (assocRemove se.vars src) (updMap st.env src none) id dst (.uniq, sc) loc (fun x => x.1 = .uniq)
            (rem_inj_pres se.vars st.env id src (fun x => x.1 = .uniq) hvInj)
            (fun a ⟨ca, sa⟩ g _ ha hca hm eq => by
              dsimp only [id] at hca eq; subst hca; have hne : a ≠ src := fun h => by subst h; rw [assocLookup_remove_eq] at ha; cases ha
              rw [assocLookup_remove_ne se.vars src a hne] at ha; rw [updMap_ne _ src a _ hne] at hm; exact hne (hrel.uniqInj a src sa sc g loc ha hlu hm henv eq))
            v1 v2 (.uniq, sc1) (.uniq, sc2) l1 l2 hl1 rfl hl2 rfl he1 he2 hleq
  | dismantleReset tok src =>
      simp only [checkInstr] at hchk; cases hlu : assocLookup se.vars src with | none => simp [hlu] at hchk | some val =>
      rcases val with ⟨c, sc⟩; cases c with | shared => simp [hlu] at hchk | uniq =>
      simp only [hlu] at hchk; cases htok : assocLookup se.credits tok with | some _ => simp [htok] at hchk | none =>
      simp only [htok, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hchk; subst hchk
      obtain ⟨loc, cell, henv, hheap, halive, hrc, hsc⟩ := hrel.uniqLive src sc hlu
      let c' : HeapCell := { cell with rc := 0, alive := false }; let rt0 : ReuseTok := { loc := loc, sizeClass := cell.sizeClass }
      have hexec : execInstr (.dismantleReset tok src) st = { st with heap := updMap st.heap loc (some c'), env := updMap st.env src none, toks := updMap st.toks tok (some rt0), liveCount := st.liveCount - 1 } := by
        simp [execInstr, withCell, henv, hheap, halive, hrc, c', rt0]
      rw [hexec]; dsimp only; have hcnt := countUniq_remove_uniq se.vars src sc hrel.varsNodup hlu; have hlb := hrel.liveBound
      have hpot : (st.liveCount - 1) + ((tok, sc) :: se.credits).length = st.liveCount + se.credits.length := by simp only [List.length_cons]; omega
      refine ⟨⟨nodup_assocRemove _ _ hrel.varsNodup, nodup_cons_of_none _ _ _ htok hrel.credsNodup,
               rem_uniqLive_pres se st hrel src sc loc c' hlu henv,
               fun v1 v2 s1 s2 l1 l2 h1 h2 e1 e2 eq => rem_inj_pres se.vars st.env id src (fun x => x.1 = .uniq) hvInj v1 v2 (.uniq, s1) (.uniq, s2) l1 l2 h1 rfl h2 rfl e1 e2 eq,
               ?_, ?_, by dsimp only; omega⟩, rfl, rfl, rfl, Nat.le_of_eq hpot, fun _ => hpot⟩
      · intro t sct hlt; dsimp only at hlt ⊢; by_cases htt : t = tok
        · subst htt; simp only [assocLookup, ↓reduceIte, Option.some.injEq] at hlt; subst hlt; exact ⟨rt0, c', updMap_eq _ _ _, hsc, updMap_eq _ _ _, rfl, hsc⟩
        · simp only [assocLookup, htt, ↓reduceIte] at hlt
          obtain ⟨rt, ct, hT, hS, hH, hD, hCS⟩ := credValid_pres_alive se st hrel loc cell c' hheap halive t sct hlt
          exact ⟨rt, ct, by rw [updMap_ne _ tok t _ htt]; exact hT, hS, hH, hD, hCS⟩
      · intro t1 t2 sc1 sc2 r1 r2 hl1 hl2 ht1 ht2 hleq; dsimp only at hl1 hl2 ht1 ht2
        exact ins_inj se.credits st.toks ReuseTok.loc tok sc rt0 (fun _ => True) (fun a1 a2 s1 s2 g1 g2 h1 _ h2 _ e1 e2 eq => hrel.credInj a1 a2 s1 s2 g1 g2 h1 h2 e1 e2 eq)
          (fun a sa g _ ha _ hm eq => by
            obtain ⟨rt', ct', hT', _, hH', hD', _⟩ := hrel.credValid a sa ha
            rw [hm] at hT'; injection hT' with er; subst er; dsimp only [rt0] at eq; rw [eq, hheap] at hH'; injection hH' with ec; rw [← ec, halive] at hD'; cases hD')
          t1 t2 sc1 sc2 r1 r2 hl1 trivial hl2 trivial ht1 ht2 hleq
  | allocReuse dst tok sc len payload =>
      simp only [checkInstr] at hchk; cases hdst : assocLookup se.vars dst with | some _ => simp [hdst] at hchk | none =>
      simp only [hdst, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hchk; cases htok : assocLookup se.credits tok with | none => simp [htok] at hchk | some hSc =>
      simp only [htok] at hchk; by_cases hscEq : hSc = sc
      · subst hscEq; simp only [↓reduceIte, Except.ok.injEq] at hchk; subst hchk
        obtain ⟨rtok, cell, htTok, htSc, htHeap, htDead, htCellSc⟩ := hrel.credValid tok hSc htok
        let c' : HeapCell := { rc := 1, sizeClass := hSc, len := len, payload := payload, alive := true }
        have hexec : execInstr (.allocReuse dst tok hSc len payload) st =
            { st with heap := updMap st.heap rtok.loc (some c'), env := updMap st.env dst (some rtok.loc), toks := updMap st.toks tok none, liveCount := st.liveCount + 1, reusedAllocs := st.reusedAllocs + 1 } := by
          simp [execInstr, htTok, htHeap, htDead, htSc, htCellSc, c']
        rw [hexec]; dsimp only; have hclen := assocRemove_length_nodup se.credits tok hSc hrel.credsNodup htok
        have hpot : (st.liveCount + 1) + (assocRemove se.credits tok).length = st.liveCount + se.credits.length := by omega
        refine ⟨⟨nodup_cons_of_none _ _ _ hdst hrel.varsNodup, nodup_assocRemove _ _ hrel.credsNodup, ?_, ?_, ?_,
                 fun t1 t2 s1 s2 r1 r2 h1 h2 e1 e2 eq => rem_inj_pres se.credits st.toks ReuseTok.loc tok (fun _ => True)
                   (fun a1 a2 b1 b2 g1 g2 ha1 _ ha2 _ he1 he2 heq => hrel.credInj a1 a2 b1 b2 g1 g2 ha1 ha2 he1 he2 heq) t1 t2 s1 s2 r1 r2 h1 trivial h2 trivial e1 e2 eq,
                 by dsimp only; simp only [countUniq]; have := hrel.liveBound; omega⟩, rfl, rfl, rfl, Nat.le_of_eq hpot, fun _ => hpot⟩
        · intro v scv hlv; dsimp only at hlv ⊢; by_cases hvd : v = dst
          · subst hvd; simp only [assocLookup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv; exact ⟨rtok.loc, c', updMap_eq _ _ _, updMap_eq _ _ _, rfl, rfl, hlv.2⟩
          · simp only [assocLookup, hvd, ↓reduceIte] at hlv; obtain ⟨lv, cv, hvE, hvH, hvA, hvR, hvS⟩ := hrel.uniqLive v scv hlv
            have hne : lv ≠ rtok.loc := fun h => by rw [h, htHeap] at hvH; injection hvH with e; rw [← e, htDead] at hvA; cases hvA
            exact ⟨lv, cv, by rw [updMap_ne _ dst v _ hvd]; exact hvE, by rw [updMap_ne _ rtok.loc lv _ hne]; exact hvH, hvA, hvR, hvS⟩
        · intro v1 v2 sc1 sc2 l1 l2 hl1 hl2 he1 he2 hleq; dsimp only at hl1 hl2 he1 he2
          exact ins_inj se.vars st.env id dst (.uniq, hSc) rtok.loc (fun x => x.1 = .uniq) hvInj
            (fun a ⟨ca, sa⟩ g _ ha hca hm eq => by
              dsimp only [id] at hca eq; subst hca; obtain ⟨lv, cv, hvE, hvH, hvA, _, _⟩ := hrel.uniqLive a sa ha
              rw [hm] at hvE; injection hvE with el; subst el; rw [eq, htHeap] at hvH; injection hvH with ec; rw [← ec, htDead] at hvA; cases hvA)
            v1 v2 (.uniq, sc1) (.uniq, sc2) l1 l2 hl1 rfl hl2 rfl he1 he2 hleq
        · intro t sct hlt; dsimp only at hlt ⊢; have htt : t ≠ tok := fun h => by subst h; rw [assocLookup_remove_eq] at hlt; cases hlt
          rw [assocLookup_remove_ne se.credits tok t htt] at hlt; obtain ⟨rt, ct, hT, hS, hH, hD, hCS⟩ := hrel.credValid t sct hlt
          have hne : rt.loc ≠ rtok.loc := fun h => htt (hrel.credInj t tok sct hSc rt rtok hlt htok hT htTok h)
          exact ⟨rt, ct, by rw [updMap_ne _ tok t _ htt]; exact hT, hS, by rw [updMap_ne _ rtok.loc rt.loc _ hne]; exact hH, hD, hCS⟩
      · simp [hscEq] at hchk
  | rcDrop src =>
      simp only [checkInstr] at hchk; cases hlu : assocLookup se.vars src with | none => simp [hlu] at hchk | some val =>
      rcases val with ⟨c, sc⟩; cases c with | shared => simp [hlu] at hchk | uniq =>
      simp only [hlu, Except.ok.injEq] at hchk; subst hchk
      obtain ⟨loc, cell, henv, hheap, halive, hrc, _⟩ := hrel.uniqLive src sc hlu; let c' : HeapCell := { cell with rc := 0, alive := false }
      have hexec : execInstr (.rcDrop src) st = { st with heap := updMap st.heap loc (some c'), env := updMap st.env src none, liveCount := st.liveCount - 1 } := by
        simp [execInstr, withCell, henv, hheap, halive, hrc, c']
      rw [hexec]; dsimp only; have hcnt := countUniq_remove_uniq se.vars src sc hrel.varsNodup hlu; have hlb := hrel.liveBound
      exact ⟨⟨nodup_assocRemove _ _ hrel.varsNodup, hrel.credsNodup, rem_uniqLive_pres se st hrel src sc loc c' hlu henv,
              fun v1 v2 s1 s2 l1 l2 h1 h2 e1 e2 eq => rem_inj_pres se.vars st.env id src (fun x => x.1 = .uniq) hvInj v1 v2 (.uniq, s1) (.uniq, s2) l1 l2 h1 rfl h2 rfl e1 e2 eq,
              credValid_pres_alive se st hrel loc cell c' hheap halive, hrel.credInj, by dsimp only; omega⟩, rfl, rfl, rfl, by omega, fun hnd => absurd rfl (hnd src)⟩
/-! ## Section 6: Structural Statement & Master `@inPlace` Contract Soundness -/
theorem checkStmt_sound (stmt : FipStmt) :
    ∀ (se se' : StaticEnv) (st : RuntimeState), checkStmt se stmt = .ok se' → StateRel se st →
      let st' := execStmt stmt st
      StateRel se' st' ∧ st'.freshAllocs = st.freshAllocs ∧ st'.cowCopies = st.cowCopies ∧
      st'.cowElemsCopied = st.cowElemsCopied ∧ st'.liveCount + se'.credits.length ≤ st.liveCount + se.credits.length ∧
      (isDropFree stmt = true → st'.liveCount + se'.credits.length = st.liveCount + se.credits.length) := by
  induction stmt with
  | noop => intro se se' st hchk hrel; simp only [checkStmt, Except.ok.injEq] at hchk; subst hchk; exact ⟨hrel, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
  | instr i => intro se se' st hchk hrel; have h := checkInstr_sound se se' i st hchk hrel
               exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hdf => h.2.2.2.2.2 (fun v heq => by subst heq; simp [isDropFree] at hdf)⟩
  | seq s1 s2 ih1 ih2 =>
      intro se se' st hchk hrel; simp only [checkStmt, bind, Except.bind] at hchk; cases h1 : checkStmt se s1 with | error _ => simp [h1] at hchk | ok se1 =>
      simp only [h1] at hchk; have r1 := ih1 se se1 st h1 hrel; have r2 := ih2 se1 se' (execStmt s1 st) hchk r1.1
      exact ⟨r2.1, by simp [execStmt, r2.2.1, r1.2.1], by simp [execStmt, r2.2.2.1, r1.2.2.1], by simp [execStmt, r2.2.2.2.1, r1.2.2.2.1],
             Nat.le_trans r2.2.2.2.2.1 r1.2.2.2.2.1, fun hdf => by simp only [isDropFree, Bool.and_eq_true] at hdf; exact Eq.trans (r2.2.2.2.2.2 hdf.2) (r1.2.2.2.2.2 hdf.1)⟩
  | ite c tB eB ihT ihE =>
      intro se se' st hchk hrel; simp only [checkStmt, bind, Except.bind] at hchk; cases ht : checkStmt se tB with | error _ => simp [ht] at hchk | ok seT =>
      simp only [ht] at hchk; cases he : checkStmt se eB with | error _ => simp [he] at hchk | ok seE =>
      simp only [he] at hchk; by_cases hte : seT = seE
      · subst hte; simp only [↓reduceIte, Except.ok.injEq] at hchk; subst hchk; cases c with
        | true => have r := ihT se seT st ht hrel; exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, fun hdf => by simp only [isDropFree, Bool.and_eq_true] at hdf; exact r.2.2.2.2.2 hdf.1⟩
        | false => have r := ihE se seT st he hrel; exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, fun hdf => by simp only [isDropFree, Bool.and_eq_true] at hdf; exact r.2.2.2.2.2 hdf.2⟩
      · simp [hte] at hchk
  | loop iters body ihBody =>
      intro se se' st hchk hrel; simp only [checkStmt, bind, Except.bind] at hchk; cases hb : checkStmt se body with | error _ => simp [hb] at hchk | ok seB =>
      simp only [hb] at hchk; by_cases hinv : seB = se
      · subst hinv; simp only [↓reduceIte, Except.ok.injEq] at hchk; subst hchk
        induction iters generalizing st with
        | zero => exact ⟨hrel, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
        | succ n ihn =>
            have r1 := ihBody seB seB st hb hrel; have rn := ihn (execStmt body st) r1.1
            exact ⟨rn.1, Eq.trans rn.2.1 r1.2.1, Eq.trans rn.2.2.1 r1.2.2.1, Eq.trans rn.2.2.2.1 r1.2.2.2.1,
                   Nat.le_trans rn.2.2.2.2.1 r1.2.2.2.2.1, fun hdf => Eq.trans (rn.2.2.2.2.2 hdf) (r1.2.2.2.2.2 hdf)⟩
      · simp [hinv] at hchk
/-- **Master Theorem (`inplace_contract_sound`)**: Any `@inPlace`-annotated function passing
    `checkFunction` executes with ZERO fresh heap allocations, ZERO net heap growth (exact
    conservation when drop-free), ZERO accidental O(n) COW copies, and ZERO copied elements. -/
theorem inplace_contract_sound (fn : FipFunc) (st0 : RuntimeState)
    (hAnn : fn.isInPlace = true) (hOk : checkFunction fn = .ok ()) (hRel : StateRel (initStaticEnv fn.params) st0) :
    let stF := execStmt fn.body st0
    stF.freshAllocs = st0.freshAllocs ∧ stF.liveCount ≤ st0.liveCount ∧
    (isDropFree fn.body = true → stF.liveCount = st0.liveCount) ∧
    stF.cowCopies = st0.cowCopies ∧ stF.cowElemsCopied = st0.cowElemsCopied := by
  simp only [checkFunction, hAnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  cases hchk : checkStmt (initStaticEnv fn.params) fn.body with | error _ => simp [hchk] at hOk | ok seF =>
  simp only [hchk] at hOk; cases hemp : seF.credits.isEmpty with | false => simp [hemp] at hOk | true =>
  have hcl0 : seF.credits.length = 0 := by cases hc : seF.credits with | nil => rfl | cons _ _ => simp [hc] at hemp
  have hinit0 : (initStaticEnv fn.params).credits.length = 0 := rfl
  have hs := checkStmt_sound fn.body (initStaticEnv fn.params) seF st0 hchk hRel
  refine ⟨hs.2.1, by have := hs.2.2.2.2.1; rw [hcl0, hinit0] at this; omega, ?_, hs.2.2.1, hs.2.2.2.1⟩
  intro hdf; have heq := hs.2.2.2.2.2 hdf; rw [hcl0, hinit0] at heq; omega
theorem unannotated_never_fails (fn : FipFunc) (hUn : fn.isInPlace = false) :
    checkFunction fn = .ok () := by simp [checkFunction, hUn]
/-! ## Section 7: Executable Positive Witnesses & Negative Controls (CE1–CE6) -/
def mkSingleArrayState (n : Nat) (sc : SizeClass) : RuntimeState :=
  { heap := updMap (fun _ => none) 0 (some { rc := 1, sizeClass := sc, len := n, payload := 7, alive := true })
  , env := updMap (fun _ => none) 0 (some 0), toks := fun _ => none
  , nextLoc := 1, liveCount := 1, freshAllocs := 0, reusedAllocs := 0, cowCopies := 0, cowElemsCopied := 0 }
def wfLoopFunc : FipFunc :=
  { isInPlace := true, params := [(0, 4)]
  , body := .loop 8 (.seq (.instr (.borrowRead 0)) (.seq (.instr (.updateInPlace 0 0 1))
              (.seq (.instr (.dismantleReset 0 0)) (.instr (.allocReuse 0 0 4 1024 99))))) }
theorem witness_wfLoop_passes_and_zero_alloc :
    checkFunction wfLoopFunc = .ok () ∧ let stF := execStmt wfLoopFunc.body (mkSingleArrayState 1024 4)
    stF.freshAllocs = 0 ∧ stF.liveCount = 1 ∧ stF.reusedAllocs = 8 ∧ stF.cowCopies = 0 ∧ stF.cowElemsCopied = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
def wfBranchFunc (b : Bool) : FipFunc :=
  { isInPlace := true, params := [(0, 2)], body := .ite b (.seq (.instr (.dismantleReset 0 0)) (.instr (.allocReuse 0 0 2 64 11))) (.instr (.updateInPlace 0 0 5)) }
theorem witness_wfBranch_both_arms_sound :
    checkFunction (wfBranchFunc true) = .ok () ∧ checkFunction (wfBranchFunc false) = .ok () ∧
    (execStmt (wfBranchFunc true).body (mkSingleArrayState 64 2)).freshAllocs = 0 ∧
    (execStmt (wfBranchFunc false).body (mkSingleArrayState 64 2)).cowCopies = 0 := ⟨rfl, rfl, rfl, rfl⟩
def ce1DupCowFunc : FipFunc := { isInPlace := true, params := [(0, 4)], body := .seq (.instr (.rcDup 1 0)) (.instr (.updateInPlace 0 0 1)) }
theorem ce1_dup_triggers_cow_and_is_rejected :
    checkFunction ce1DupCowFunc = .error (.rcDupForbidden 0) ∧ let stF := execStmt ce1DupCowFunc.body (mkSingleArrayState 1024 4)
    stF.cowCopies = 1 ∧ stF.cowElemsCopied = 1024 ∧ stF.freshAllocs = 1 := ⟨rfl, rfl, rfl, rfl⟩
def ce2FreshAllocFunc : FipFunc := { isInPlace := true, params := [(0, 4)], body := .instr (.freshAlloc 1 4 256 0) }
theorem ce2_fresh_alloc_rejected : checkFunction ce2FreshAllocFunc = .error (.unmatchedFreshAlloc 1) ∧ (execStmt ce2FreshAllocFunc.body (mkSingleArrayState 1024 4)).freshAllocs = 1 := ⟨rfl, rfl⟩
def ce3SizeMismatchFunc : FipFunc := { isInPlace := true, params := [(0, 2)], body := .seq (.instr (.dismantleReset 0 0)) (.instr (.allocReuse 0 0 4 64 1)) }
theorem ce3_size_mismatch_rejected : checkFunction ce3SizeMismatchFunc = .error (.sizeClassMismatch 0 2 4) ∧ (execStmt ce3SizeMismatchFunc.body (mkSingleArrayState 64 2)).freshAllocs = 1 := ⟨rfl, rfl⟩
def ce4TokenLeakFunc : FipFunc := { isInPlace := true, params := [(0, 2)], body := .instr (.dismantleReset 0 0) }
theorem ce4_token_leak_rejected : checkFunction ce4TokenLeakFunc = .error (.unconsumedTokenLeak 1) := rfl
def ce5BranchMismatchFunc : FipFunc := { isInPlace := true, params := [(0, 2)], body := .ite true (.instr (.dismantleReset 0 0)) .noop }
theorem ce5_branch_mismatch_rejected : checkFunction ce5BranchMismatchFunc = .error .branchCreditMismatch := rfl
def ce6LoopDriftFunc : FipFunc := { isInPlace := true, params := [(0, 2)], body := .loop 4 (.instr (.dismantleReset 0 0)) }
theorem ce6_loop_drift_rejected : checkFunction ce6LoopDriftFunc = .error .loopCreditDrift := rfl
end ZedVerify.BeyondPerceusFipInPlaceContractSound
