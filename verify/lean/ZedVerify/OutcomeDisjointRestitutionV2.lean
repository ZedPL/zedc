/-
  ZedVerify.OutcomeDisjointRestitutionV2 — Zero-trust Lean 4 (`--trust=0`) soundness proofs for
  multi-arm and nested `ElseHandle` Outcome-Disjoint Restitution in ZedPL Perceus RC
  (`zed/selfhost/zir/rc_restitute_else.zed`, `zed/selfhost/zir/rc_restitute_plan.zed`, `zed/selfhost/zir/rc_verify_restitute.zed`):
  1. `restitute_success_preserves_unique_rc1` & `restitute_err_restores_exact_heap_and_live_handle`
  2. `evalElseMulti_restitute_equiv_dup_ref` & `nested_else_chain_zero_leak`
  3. Negative controls: `neg_ctrl_mutating_before_oob_corrupts_restituted_xs` &
     `neg_ctrl_non_disjoint_success_use_causes_uaf`.
-/

namespace ZedVerify.OutcomeDisjointRestitutionV2

/-! ## Section 1: Reference-Counted Heap Model & Fallible In-Place Mutators -/

abbrev Addr := Nat
inductive Atom where | outOfBounds | invalidHandle | uaf | custom (id : Nat)
  deriving DecidableEq, Repr
/-- Array object: `rc = 0` freed, `rc = 1` unique/linear, `rc >= 2` shared. -/
structure Obj where data : List Int
                    rc   : Nat
  deriving DecidableEq, Repr
structure Heap where objs   : List Obj
                     copies : Nat := 0
  deriving DecidableEq, Repr

def Obj.isLive (o : Obj) : Bool := decide (o.rc > 0)
def countLive : List Obj → Nat
  | [] => 0 | o :: rest => (if o.isLive then 1 else 0) + countLive rest
def Heap.liveObjects (h : Heap) : Nat := countLive h.objs
def Heap.isLive (h : Heap) (a : Addr) : Bool := (h.objs[a]?).any Obj.isLive
def Heap.read (h : Heap) (a : Addr) : Option (List Int) :=
  match h.objs[a]? with | some o => if o.isLive then some o.data else none | none => none
def Heap.rcOf (h : Heap) (a : Addr) : Nat :=
  match h.objs[a]? with | some o => o.rc | none => 0
def Heap.writeSlot (h : Heap) (a : Addr) (o : Obj) : Heap := { h with objs := h.objs.set a o }
def Heap.allocObj (h : Heap) (o : Obj) : Addr × Heap :=
  (h.objs.length, { objs := h.objs ++ [o], copies := h.copies + 1 })
def Heap.dup (h : Heap) (a : Addr) : Heap := match h.objs[a]? with
  | some o => if o.rc > 0 then h.writeSlot a { o with rc := o.rc + 1 } else h | none => h
def Heap.drop (h : Heap) (a : Addr) : Heap := match h.objs[a]? with
  | some o => if o.rc > 0 then h.writeSlot a { o with rc := o.rc - 1 } else h | none => h
def Heap.addRc (h : Heap) (a : Addr) (k : Nat) : Heap :=
  match h.objs[a]? with | some o => h.writeSlot a { o with rc := o.rc + k } | none => h

inductive EvalRes where | ok (h : Heap) (addr : Addr) | err (atom : Atom) (h : Heap)
  deriving DecidableEq, Repr
/-- Fallible in-place mutator: in-place at `rc = 1` (`0` copies), CoW at `rc >= 2`,
    and restitutes `addr` unchanged with `h` untouched on error (`idx >= len`). -/
def arraySetRestitute (h : Heap) (addr : Addr) (idx : Nat) (val : Int) : EvalRes :=
  match h.objs[addr]? with
  | none => .err .invalidHandle h
  | some o =>
    if o.rc == 0 then .err .invalidHandle h
    else if idx < o.data.length then
      if o.rc == 1 then .ok (h.writeSlot addr { data := o.data.set idx val, rc := 1 }) addr
      else let (a', h') := (h.writeSlot addr { o with rc := o.rc - 1 }).allocObj
             { data := o.data.set idx val, rc := 1 }; .ok h' a'
    else .err .outOfBounds h
/-- Consuming-on-error counterpart for naive `Dup`+`Drop`: drops `addr` on `#outOfBounds`. -/
def arraySetConsuming (h : Heap) (addr : Addr) (idx : Nat) (val : Int) : EvalRes :=
  match arraySetRestitute h addr idx val with
  | .ok h' res => .ok h' res | .err .outOfBounds h' => .err .outOfBounds (h'.drop addr)
  | .err a h' => .err a h'

/-! ## Section 2: Multi-Arm & Nested `ElseHandle` Semantics and Buggy Controls -/

mutual
  inductive ElseExpr where
    | retCur | setOp (idx : Nat) (val : Int)
    | guardAtom (cond : Bool) (a : Atom) (next : ElseExpr)
    | elseMulti (body : ElseExpr) (arms : ElseArms) deriving Repr
  inductive ElseArms where
    | propagate | defaultArm (d : ElseExpr)
    | arm (pat : Atom) (handler : ElseExpr) (rest : ElseArms) deriving Repr
end

def ElseArms.lookup : ElseArms → Atom → Option ElseExpr
  | .propagate, _ | .defaultArm _, _ => none
  | .arm pat handler rest, a => if pat == a then some handler else rest.lookup a
-- Restituted multi-arm and nested `ElseHandle` evaluator (NO `Dup` before `body`).
mutual
  def evalElseMulti (e : ElseExpr) (h : Heap) (addr : Addr) : EvalRes := match e with
    | .retCur => if h.isLive addr then .ok h addr else .err .invalidHandle h
    | .setOp idx val => arraySetRestitute h addr idx val
    | .guardAtom cond a next =>
      if !h.isLive addr then .err .invalidHandle h
      else if cond then evalElseMulti next h addr else .err a h
    | .elseMulti body arms => match evalElseMulti body h addr with
      | .ok h' res => .ok h' res | .err a hErr => evalArms arms a hErr addr
  def evalArms (arms : ElseArms) (a : Atom) (h : Heap) (addr : Addr) : EvalRes := match arms with
    | .propagate => .err a h | .defaultArm d => evalElseMulti d h addr
    | .arm pat hArm rest => if pat == a then evalElseMulti hArm h addr else evalArms rest a h addr
end
-- Naive `Dup`+`Drop` reference evaluator: `Dup(addr)` before every `elseMulti` body,
-- `Drop(addr)` on success or unhandled propagation.
mutual
  def evalElseMultiDupRef (e : ElseExpr) (h : Heap) (addr : Addr) : EvalRes := match e with
    | .retCur => if h.isLive addr then .ok h addr else .err .invalidHandle h
    | .setOp idx val => arraySetConsuming h addr idx val
    | .guardAtom cond a next =>
      if !h.isLive addr then .err .invalidHandle h
      else if cond then evalElseMultiDupRef next h addr else .err a (h.drop addr)
    | .elseMulti body arms =>
      if !h.isLive addr then .err .invalidHandle h
      else match evalElseMultiDupRef body (h.dup addr) addr with
        | .ok h' res => .ok (h'.drop addr) res | .err a hErr => evalArmsDupRef arms a hErr addr
  def evalArmsDupRef (arms : ElseArms) (a : Atom) (h : Heap) (addr : Addr) : EvalRes := match arms with
    | .propagate => .err a (h.drop addr) | .defaultArm d => evalElseMultiDupRef d h addr
    | .arm pat hArm rest =>
      if pat == a then evalElseMultiDupRef hArm h addr else evalArmsDupRef rest a h addr
end
def evalChain : List ElseExpr → Heap → Addr → EvalRes
  | [], h, addr => if h.isLive addr then .ok h addr else .err .invalidHandle h
  | e :: rest, h, addr =>
    match evalElseMulti e h addr with | .ok h' res => evalChain rest h' res | .err a hE => .err a hE
/-- Negative-control buggy mutator: mutates slot `0` in-place BEFORE checking `idx < len`. -/
def buggyArraySetMutateBeforeOob (h : Heap) (addr : Addr) (idx : Nat) (val : Int) : EvalRes :=
  match h.objs[addr]? with
  | none => .err .invalidHandle h
  | some o =>
    if o.rc == 0 then .err .invalidHandle h
    else let hPre := if o.rc == 1 then h.writeSlot addr { o with data := o.data.set 0 val } else h
         if idx < o.data.length then arraySetRestitute hPre addr idx val else .err .outOfBounds hPre
/-- Negative-control continuation: consumes `ys` and ALSO reads old `xs` on success path. -/
def useOldXsAfterConsumingYs (h : Heap) (ys xs : Addr) : EvalRes :=
  let hPost := h.drop ys; if hPost.isLive xs then .ok hPost xs else .err .uaf hPost

/-! ## Section 3: Heap Accounting, `lookup`, and `dup`/`drop`/`addRc` Lemmas -/

theorem countLive_append (xs ys : List Obj) : countLive (xs ++ ys) = countLive xs + countLive ys := by
  induction xs with
  | nil => simp [countLive] | cons _ _ ih => simp only [List.cons_append, countLive, ih, Nat.add_assoc]
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.countLive_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.countLive_append
theorem countLive_set (xs : List Obj) (p : Nat) (o o' : Obj) (hp : xs[p]? = some o) :
    countLive (xs.set p o') + (if o.isLive then 1 else 0) =
    countLive xs + (if o'.isLive then 1 else 0) := by
  induction xs generalizing p with
  | nil => simp at hp
  | cons _ _ ih => cases p with
    | zero => simp at hp; subst hp; simp [countLive]; omega
    | succ k => simp at hp; simp only [List.set_cons_succ, countLive]; have := ih k hp; omega
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.countLive_set'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.countLive_set
theorem heap_addRc_laws (h : Heap) (addr : Addr) (o : Obj) (k : Nat)
    (hp : h.objs[addr]? = some o) (hpos : o.rc > 0) :
    h.addRc addr 0 = h ∧ (h.addRc addr k).dup addr = h.addRc addr (k + 1) ∧
    (h.addRc addr (k + 1)).drop addr = h.addRc addr k ∧
    (h.addRc addr k).objs[addr]? = some { o with rc := o.rc + k } ∧
    h.isLive addr = true ∧ (h.addRc addr k).isLive addr = true := by
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hp
  have hAt : (h.addRc addr k).objs[addr]? = some { o with rc := o.rc + k } := by
    simp [Heap.addRc, Heap.writeSlot, hp, List.getElem?_set_self hlt]
  cases h with | mk objs _ =>
    simp only [Heap.addRc, Heap.dup, Heap.drop, Heap.writeSlot] at *
    refine ⟨by rw [hp]; simp [← hval, List.set_getElem_self hlt], ?_, ?_, hAt,
      by simp [Heap.isLive, hp, Obj.isLive, hpos], by simp [Heap.isLive, hAt, Obj.isLive]; omega⟩
    · rw [hp]; dsimp only; rw [List.getElem?_set_self hlt]; dsimp only
      rw [ite_eq_left (by omega : o.rc + k > 0), List.set_set, Nat.add_assoc]
    · rw [hp]; dsimp only; rw [List.getElem?_set_self hlt]; dsimp only
      rw [ite_eq_left (by omega : o.rc + (k + 1) > 0), List.set_set,
        show o.rc + (k + 1) - 1 = o.rc + k by omega]
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.heap_addRc_laws'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.heap_addRc_laws
theorem heap_drop_cow_append (objs : List Obj) (addr : Addr) (o fresh : Obj) (rcNew copies : Nat)
    (hlt : addr < objs.length) (hpos : rcNew > 0) :
    ({ objs := (objs.set addr { o with rc := rcNew }) ++ [fresh], copies := copies } : Heap).drop addr =
    { objs := (objs.set addr { o with rc := rcNew - 1 }) ++ [fresh], copies := copies } := by
  have hlen : (objs.set addr { o with rc := rcNew }).length = objs.length := List.length_set
  simp only [Heap.drop, Heap.writeSlot]
  rw [List.getElem?_append_left (hlen.symm ▸ hlt), List.getElem?_set_self hlt]; dsimp only
  rw [ite_eq_left hpos, List.set_append_left addr _ (hlen.symm ▸ hlt), List.set_set]
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.heap_drop_cow_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.heap_drop_cow_append
theorem evalArms_of_lookup (arms : ElseArms) (a : Atom) (handler : ElseExpr) (h : Heap) (addr : Addr)
    (hlook : arms.lookup a = some handler) : evalArms arms a h addr = evalElseMulti handler h addr := by
  match arms with
  | .propagate | .defaultArm _ => simp [ElseArms.lookup] at hlook
  | .arm pat hArm rest =>
    simp only [ElseArms.lookup] at hlook; simp only [evalArms]
    cases hEq : (pat == a) with
    | true => rw [hEq] at hlook; simp at hlook; subst hlook; rfl
    | false => rw [hEq] at hlook; simp only [Bool.false_eq_true, ↓reduceIte] at hlook ⊢
               exact evalArms_of_lookup rest a handler h addr hlook
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.evalArms_of_lookup' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.evalArms_of_lookup

/-! ## Section 4: Core Soundness Theorems (Multi-Arm, Nested & Chained Restitution) -/

/-- Theorem 1: Under outcome-disjoint restitution, no `Dup` is emitted before `arraySet`,
    preserving `rc = 1`, `liveObjects`, and `0` copies on success (while naive `Dup` copies). -/
theorem restitute_success_preserves_unique_rc1
    (h : Heap) (addr : Addr) (o : Obj) (idx : Nat) (val : Int) (arms : ElseArms)
    (hp : h.objs[addr]? = some o) (hRc : o.rc = 1) (hIn : idx < o.data.length) :
    let e := ElseExpr.elseMulti (.setOp idx val) arms
    ∃ h' hR resR,
      evalElseMulti e h addr = .ok h' addr ∧ h'.read addr = some (o.data.set idx val) ∧
      h'.rcOf addr = 1 ∧ h'.copies = h.copies ∧ h'.liveObjects = h.liveObjects ∧
      (∀ q, q ≠ addr → h'.objs[q]? = h.objs[q]?) ∧
      evalElseMultiDupRef e h addr = .ok hR resR ∧ hR.copies = h.copies + 1 := by
  have hlt := (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨hZ, hD, _, _, hHlive, _⟩ := heap_addRc_laws h addr o 0 hp (by omega); rw [hZ] at hD
  have hDupAt := (heap_addRc_laws h addr o 1 hp (by omega)).2.2.2.1; rw [hRc] at hDupAt
  let upd : Obj := { data := o.data.set idx val, rc := 1 }
  let hCow : Heap := { objs := (h.objs.set addr { o with rc := 1 }) ++ [upd], copies := h.copies + 1 }
  refine ⟨h.writeSlot addr upd, hCow.drop addr, h.objs.length,
    by simp only [evalElseMulti, arraySetRestitute, hp, hRc, hIn, ↓reduceIte, upd]; rfl,
    by simp only [Heap.read, Heap.writeSlot, List.getElem?_set_self hlt, Obj.isLive, upd]; rfl,
    by simp only [Heap.rcOf, Heap.writeSlot, List.getElem?_set_self hlt, upd], rfl, ?_,
    fun q hne => List.getElem?_set_ne (Ne.symm hne), ?_,
    by rw [heap_drop_cow_append h.objs addr o upd 1 (h.copies + 1) hlt (by omega)]⟩
  · have hc := countLive_set h.objs addr o upd hp
    simp only [Heap.liveObjects, Heap.writeSlot]; simp [Obj.isLive, hRc, upd] at hc; omega
  · simp only [evalElseMultiDupRef, hHlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD]
    rw [show arraySetConsuming (h.addRc addr 1) addr idx val = .ok hCow h.objs.length by
      simp only [arraySetConsuming, arraySetRestitute]; rw [hDupAt]
      simp only [hIn, ↓reduceIte, Heap.allocObj, Heap.writeSlot, Heap.addRc, hp,
        List.set_set, List.length_set, hCow, upd]; rfl]
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.restitute_success_preserves_unique_rc1'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms
  ZedVerify.OutcomeDisjointRestitutionV2.restitute_success_preserves_unique_rc1

/-- Theorem 2: On `#outOfBounds`, `addr` stays live with unchanged contents and `rc = 1`,
    so any multi-arm `else #outOfBounds -> xs` returns the exact original array and heap. -/
theorem restitute_err_restores_exact_heap_and_live_handle
    (h : Heap) (addr : Addr) (o : Obj) (idx : Nat) (val : Int) (arms : ElseArms)
    (hp : h.objs[addr]? = some o) (hRc : o.rc = 1) (hOob : o.data.length ≤ idx)
    (hArm : arms.lookup .outOfBounds = some .retCur) :
    arraySetRestitute h addr idx val = .err .outOfBounds h ∧ h.isLive addr = true ∧
    h.read addr = some o.data ∧ h.rcOf addr = 1 ∧
    evalElseMulti (.elseMulti (.setOp idx val) arms) h addr = .ok h addr := by
  have hLive : o.isLive = true := by simp [Obj.isLive, hRc]
  have hHlive : h.isLive addr = true := by simp [Heap.isLive, hp, hLive]
  have hErr : arraySetRestitute h addr idx val = .err .outOfBounds h := by
    simp [arraySetRestitute, hp, hRc, Nat.not_lt.mpr hOob]
  refine ⟨hErr, hHlive, by simp [Heap.read, hp, hLive], by simp [Heap.rcOf, hp, hRc], ?_⟩
  simp only [evalElseMulti, hErr, evalArms_of_lookup arms .outOfBounds .retCur h addr hArm,
    hHlive, ↓reduceIte]
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.restitute_err_restores_exact_heap_and_live_handle'
depends on axioms: [propext] -/
#guard_msgs in #print axioms
  ZedVerify.OutcomeDisjointRestitutionV2.restitute_err_restores_exact_heap_and_live_handle

def OutcomeSim (h : Heap) (addr : Addr) (o : Obj) (k : Nat) (rRest rRef : EvalRes) : Prop :=
  (∃ a, rRest = .err a h ∧ rRef = .err a ((h.addRc addr k).drop addr)) ∨
  (rRest = .ok h addr ∧ rRef = .ok (h.addRc addr k) addr) ∨
  (∃ nd cR cF, cR ≤ cF ∧
    (if o.rc = 1 then rRest = .ok { objs := h.objs.set addr { data := nd, rc := 1 }, copies := cR } addr
     else rRest = .ok { objs := (h.objs.set addr { o with rc := o.rc - 1 }) ++ [{ data := nd, rc := 1 }],
                        copies := cR } h.objs.length) ∧
    ((o.rc = 1 ∧ k = 0 ∧
      rRef = .ok { objs := h.objs.set addr { data := nd, rc := 1 }, copies := cF } addr) ∨
     rRef = .ok { objs := (h.objs.set addr { o with rc := o.rc + k - 1 }) ++ [{ data := nd, rc := 1 }],
                  copies := cF } h.objs.length))

theorem evalElseMulti_shift_sim (e : ElseExpr) :
    ∀ (h : Heap) (addr : Addr) (o : Obj) (k : Nat), h.objs[addr]? = some o → o.rc > 0 →
      OutcomeSim h addr o k (evalElseMulti e h addr) (evalElseMultiDupRef e (h.addRc addr k) addr) := by
  refine @ElseExpr.rec
    (motive_1 := fun e => ∀ h addr o k, h.objs[addr]? = some o → o.rc > 0 →
      OutcomeSim h addr o k (evalElseMulti e h addr) (evalElseMultiDupRef e (h.addRc addr k) addr))
    (motive_2 := fun arms => ∀ a h addr o k, h.objs[addr]? = some o → o.rc > 0 →
      OutcomeSim h addr o k (evalArms arms a h addr) (evalArmsDupRef arms a (h.addRc addr k) addr))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · intro h addr o k hp hpos
    obtain ⟨_, _, _, _, hL, hAL⟩ := heap_addRc_laws h addr o k hp hpos
    exact Or.inr (Or.inl ⟨by simp [evalElseMulti, hL], by simp [evalElseMultiDupRef, hAL]⟩)
  · intro idx val h addr o k hp hpos
    have hAddAt := (heap_addRc_laws h addr o k hp hpos).2.2.2.1
    simp only [evalElseMulti, evalElseMultiDupRef]
    refine Decidable.byCases (p := idx < o.data.length) (fun hIn => ?_) (fun hOut => ?_)
    · refine Or.inr (Or.inr ⟨o.data.set idx val, if o.rc = 1 then h.copies else h.copies + 1,
        if o.rc + k = 1 then h.copies else h.copies + 1, by split <;> split <;> omega, ?_, ?_⟩)
      · split
        · next h1 => simp [arraySetRestitute, hp, h1, hIn, Heap.writeSlot]
        · next hne => simp [arraySetRestitute, hp, beq_false_of_ne (by omega : o.rc ≠ 0),
            beq_false_of_ne hne, hIn, Heap.allocObj, Heap.writeSlot]
      · split
        · next h1 => left; refine ⟨by omega, by omega, ?_⟩
                     simp only [arraySetConsuming, arraySetRestitute]; rw [hAddAt]
                     simp [beq_false_of_ne (by omega : o.rc + k ≠ 0), beq_iff_eq.mpr h1, hIn,
                       Heap.addRc, Heap.writeSlot, hp, List.set_set]
        · next hne => right; simp only [arraySetConsuming, arraySetRestitute]; rw [hAddAt]
                      simp [beq_false_of_ne (by omega : o.rc + k ≠ 0), beq_false_of_ne hne, hIn,
                        Heap.allocObj, Heap.writeSlot, Heap.addRc, hp, List.set_set]
    · exact Or.inl ⟨.outOfBounds,
        by simp [arraySetRestitute, hp, beq_false_of_ne (by omega : o.rc ≠ 0), hOut],
        by simp only [arraySetConsuming, arraySetRestitute]; rw [hAddAt]
           simp [beq_false_of_ne (by omega : o.rc + k ≠ 0), hOut]⟩
  · intro cond a next ih h addr o k hp hpos
    obtain ⟨_, _, _, _, hL, hAL⟩ := heap_addRc_laws h addr o k hp hpos
    cases cond with
    | false => exact Or.inl ⟨a, by simp [evalElseMulti, hL], by simp [evalElseMultiDupRef, hAL]⟩
    | true => simp only [evalElseMulti, evalElseMultiDupRef, hL, hAL, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]; exact ih h addr o k hp hpos
  · intro body arms ihBody ihArms h addr o k hp hpos
    have hlt := (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨_, hDup, hDrp, _, _, hAL⟩ := heap_addRc_laws h addr o k hp hpos
    simp only [evalElseMulti, evalElseMultiDupRef, hAL, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hDup]
    rcases ihBody h addr o (k + 1) hp hpos with
      ⟨a, hRE, hFE⟩ | ⟨hRI, hFI⟩ | ⟨nd, cR, cF, hLe, hRU, hFU⟩
    · rw [hRE, hFE]; dsimp only; rw [hDrp]; exact ihArms a h addr o k hp hpos
    · rw [hRI, hFI]; dsimp only; rw [hDrp]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases hFU with ⟨_, hK0, _⟩ | hFCow
      · omega
      · rw [hFCow, show o.rc + (k + 1) - 1 = o.rc + k by omega]; dsimp only
        refine Or.inr (Or.inr ⟨nd, cR, cF, hLe, Decidable.byCases (p := o.rc = 1)
          (fun h1 => by rw [ite_eq_left h1] at hRU ⊢; rw [hRU])
          (fun hne => by rw [ite_eq_right hne] at hRU ⊢; rw [hRU]),
          Or.inr (congrArg (fun x => EvalRes.ok x h.objs.length)
            (heap_drop_cow_append h.objs addr o { data := nd, rc := 1 } (o.rc + k) cF hlt (by omega)))⟩)
  · intro a _ _ _ _ _ _; exact Or.inl ⟨a, rfl, rfl⟩
  · intro d ihD _ h addr o k hp hpos; exact ihD h addr o k hp hpos
  · intro pat _ _ ihH ihR a h addr o k hp hpos
    simp only [evalArms, evalArmsDupRef]
    cases (pat == a) with | true => exact ihH h addr o k hp hpos | false => exact ihR a h addr o k hp hpos
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.evalElseMulti_shift_sim'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.evalElseMulti_shift_sim

/-- Theorem 3: Exact observational equivalence, alias/frame preservation, and exact live-object
    conservation between restituted execution (no `Dup`) and naive `Dup`+`Drop` reference
    execution across all multi-arm and arbitrarily nested `ElseHandle` outcomes. -/
theorem evalElseMulti_restitute_equiv_dup_ref
    (e : ElseExpr) (h : Heap) (addr : Addr) (o : Obj)
    (hp : h.objs[addr]? = some o) (hpos : o.rc > 0) :
    (∃ a, evalElseMulti e h addr = .err a h ∧ evalElseMultiDupRef e h addr = .err a (h.drop addr)) ∨
    (∃ hRest resRest hRef resRef,
      evalElseMulti e h addr = .ok hRest resRest ∧ evalElseMultiDupRef e h addr = .ok hRef resRef ∧
      hRest.read resRest = hRef.read resRef ∧ hRest.rcOf resRest = hRef.rcOf resRef ∧
      (∀ q, q < h.objs.length → q ≠ addr → hRest.read q = hRef.read q ∧ hRest.rcOf q = hRef.rcOf q) ∧
      (o.rc ≥ 2 → hRest.read addr = hRef.read addr ∧ hRest.rcOf addr = hRef.rcOf addr) ∧
      hRest.liveObjects = hRef.liveObjects ∧ hRest.copies ≤ hRef.copies) := by
  have hlt := (List.getElem?_eq_some_iff.mp hp).1
  have hLive : o.isLive = true := by simp [Obj.isLive, hpos]
  have hSim := evalElseMulti_shift_sim e h addr o 0 hp hpos
  simp only [OutcomeSim, (heap_addRc_laws h addr o 0 hp hpos).1] at hSim
  rcases hSim with ⟨a, hRE, hFE⟩ | ⟨hRI, hFI⟩ | ⟨nd, cR, cF, hLe, hRU, hFU⟩
  · exact Or.inl ⟨a, hRE, hFE⟩
  · exact Or.inr ⟨h, addr, h, addr, hRI, hFI, rfl, rfl,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl, Nat.le_refl _⟩
  · refine Or.inr (Decidable.byCases (p := o.rc = 1) (fun hRc1 => ?_) (fun hRcNe1 => ?_))
    · rw [ite_eq_left hRc1] at hRU
      rcases hFU with ⟨_, _, hFIn⟩ | hFCow
      · exact ⟨_, addr, _, addr, hRU, hFIn, rfl, rfl,
          fun _ _ _ => ⟨rfl, rfl⟩, fun hge => by omega, rfl, hLe⟩
      · have hLen : (h.objs.set addr { o with rc := o.rc + 0 - 1 }).length = h.objs.length := List.length_set
        have hDead : ({ o with rc := o.rc + 0 - 1 } : Obj).isLive = false := by simp [Obj.isLive, hRc1]
        have hUpdL : ({ data := nd, rc := 1 } : Obj).isLive = true := rfl
        refine ⟨_, addr, _, h.objs.length, hRU, hFCow, ?_, ?_, ?_, fun hge => by omega, ?_, hLe⟩
        · simp only [Heap.read, List.getElem?_set_self hlt, hUpdL, ↓reduceIte]
          rw [List.getElem?_append_right (Nat.le_of_eq hLen), hLen, Nat.sub_self]; rfl
        · simp only [Heap.rcOf, List.getElem?_set_self hlt]
          rw [List.getElem?_append_right (Nat.le_of_eq hLen), hLen, Nat.sub_self]; rfl
        · intro q hq hne
          simp only [Heap.read, Heap.rcOf, List.getElem?_set_ne (Ne.symm hne),
            List.getElem?_append_left (hLen.symm ▸ hq), and_self]
        · simp only [Heap.liveObjects, countLive_append, countLive, hUpdL, ↓reduceIte]
          have hA := countLive_set h.objs addr o { data := nd, rc := 1 } hp
          have hB := countLive_set h.objs addr o { o with rc := o.rc + 0 - 1 } hp
          simp only [hLive, hUpdL, ↓reduceIte] at hA
          simp only [hLive, hDead, Bool.false_eq_true, ↓reduceIte] at hB; omega
    · rw [ite_eq_right hRcNe1] at hRU
      rcases hFU with ⟨h1, _, _⟩ | hFCow
      · exact False.elim (hRcNe1 h1)
      · rw [Nat.add_zero] at hFCow; exact ⟨_, h.objs.length, _, h.objs.length, hRU, hFCow,
          rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl, hLe⟩
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.evalElseMulti_restitute_equiv_dup_ref'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms
  ZedVerify.OutcomeDisjointRestitutionV2.evalElseMulti_restitute_equiv_dup_ref

theorem elseSetFallback_step_unique
    (h : Heap) (addr : Addr) (d : List Int) (idx : Nat) (val : Int)
    (hp : h.objs[addr]? = some { data := d, rc := 1 }) :
    let step := ElseExpr.elseMulti (.setOp idx val) (.arm .outOfBounds .retCur (.defaultArm .retCur))
    let want := if idx < d.length then d.set idx val else d
    let h' : Heap := h.writeSlot addr { data := want, rc := 1 }
    evalElseMulti step h addr = .ok h' addr ∧ h'.objs[addr]? = some { data := want, rc := 1 } ∧
    h'.isLive addr = true ∧ h'.read addr = some want ∧ h'.rcOf addr = 1 ∧
    h'.liveObjects = h.liveObjects ∧ h'.copies = h.copies := by
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hp
  refine Decidable.byCases (p := idx < d.length) (fun hIn => ?_) (fun hOut => ?_)
  · dsimp only; rw [ite_eq_left hIn]
    refine ⟨by simp [evalElseMulti, arraySetRestitute, hp, hIn],
      by simp [Heap.writeSlot, List.getElem?_set_self hlt],
      by simp [Heap.isLive, Heap.writeSlot, List.getElem?_set_self hlt, Obj.isLive],
      by simp [Heap.read, Heap.writeSlot, List.getElem?_set_self hlt, Obj.isLive],
      by simp [Heap.rcOf, Heap.writeSlot, List.getElem?_set_self hlt], ?_, rfl⟩
    have hc := countLive_set h.objs addr { data := d, rc := 1 } { data := d.set idx val, rc := 1 } hp
    simp only [Heap.liveObjects, Heap.writeSlot]; simp [Obj.isLive] at hc; omega
  · have hEq := (restitute_err_restores_exact_heap_and_live_handle h addr { data := d, rc := 1 }
      idx val (.arm .outOfBounds .retCur (.defaultArm .retCur)) hp rfl (Nat.le_of_not_lt hOut) rfl).2.2.2.2
    have hSelf : h.writeSlot addr { data := d, rc := 1 } = h := by
      cases h with | mk _ _ => simp only [Heap.writeSlot] at *; simp [← hval, List.set_getElem_self hlt]
    dsimp only; rw [ite_eq_right hOut, hSelf]
    exact ⟨hEq, hp, by simp [Heap.isLive, hp, Obj.isLive], by simp [Heap.read, hp, Obj.isLive],
      by simp [Heap.rcOf, hp], rfl, rfl⟩
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.elseSetFallback_step_unique'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.elseSetFallback_step_unique

/-- Theorem 4: Chained `s1 = xs.set(i, v) else #outOfBounds -> xs;
    s2 = s1.set(j, w) else #outOfBounds -> s1` preserves `liveObjects`, `rc = 1`, and `0` copies. -/
theorem nested_else_chain_zero_leak
    (h : Heap) (addr : Addr) (o : Obj) (i j : Nat) (v w : Int)
    (hp : h.objs[addr]? = some o) (hRc : o.rc = 1) :
    let step1 := ElseExpr.elseMulti (.setOp i v) (.arm .outOfBounds .retCur (.defaultArm .retCur))
    let step2 := ElseExpr.elseMulti (.setOp j w) (.arm .outOfBounds .retCur (.defaultArm .retCur))
    let d1 := if i < o.data.length then o.data.set i v else o.data
    let d2 := if j < d1.length then d1.set j w else d1
    ∃ h1 h2,
      evalElseMulti step1 h addr = .ok h1 addr ∧ h1.read addr = some d1 ∧ h1.rcOf addr = 1 ∧
      h1.liveObjects = h.liveObjects ∧ h1.copies = h.copies ∧
      evalElseMulti step2 h1 addr = .ok h2 addr ∧ evalChain [step1, step2] h addr = .ok h2 addr ∧
      h2.read addr = some d2 ∧ h2.rcOf addr = 1 ∧
      h2.liveObjects = h.liveObjects ∧ h2.copies = h.copies := by
  cases o with | mk d _ =>
    subst hRc
    obtain ⟨hE1, hAt1, _, hRd1, hRc1, hL1, hC1⟩ := elseSetFallback_step_unique h addr d i v hp
    obtain ⟨hE2, _, hLive2, hRd2, hRc2, hL2, hC2⟩ := elseSetFallback_step_unique _ addr _ j w hAt1
    exact ⟨_, _, hE1, hRd1, hRc1, hL1, hC1, hE2, by simp only [evalChain, hE1, hE2, hLive2, ↓reduceIte],
      hRd2, hRc2, hL2.trans hL1, hC2.trans hC1⟩
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.nested_else_chain_zero_leak'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OutcomeDisjointRestitutionV2.nested_else_chain_zero_leak

/-! ## Section 5: Fail-Closed Negative Controls -/

/-- Negative Control 1: Mutating `xs` in-place BEFORE checking OOB silently corrupts restituted
    `xs` (`[10, 20, 30]` -> `[99, 20, 30]`), whereas safe restitution & `Dup`+`Drop` preserve it. -/
theorem neg_ctrl_mutating_before_oob_corrupts_restituted_xs :
    let h0 : Heap := { objs := [{ data := [10, 20, 30], rc := 1 }], copies := 0 }
    let hCorrupt : Heap := { objs := [{ data := [99, 20, 30], rc := 1 }], copies := 0 }
    let e := ElseExpr.elseMulti (.setOp 5 99) (.arm .outOfBounds .retCur (.defaultArm .retCur))
    buggyArraySetMutateBeforeOob h0 0 5 99 = .err .outOfBounds hCorrupt ∧
    hCorrupt.read 0 = some [99, 20, 30] ∧ hCorrupt.read 0 ≠ h0.read 0 ∧
    evalElseMulti e h0 0 = .ok h0 0 ∧ evalElseMultiDupRef e h0 0 = .ok h0 0 ∧
    h0.read 0 = some [10, 20, 30] := by decide
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.neg_ctrl_mutating_before_oob_corrupts_restituted_xs'
depends on axioms: [propext] -/
#guard_msgs in #print axioms
  ZedVerify.OutcomeDisjointRestitutionV2.neg_ctrl_mutating_before_oob_corrupts_restituted_xs

/-- Negative Control 2: Omitting `Dup` when `xs` is NOT outcome-disjoint (used on success
    continuation after `ys` is dropped) causes Use-After-Free (`.err .uaf`, `rc = 0`), whereas
    emitting `Dup` preserves live `xs` (`[10, 20, 30]`, `rc = 1`). -/
theorem neg_ctrl_non_disjoint_success_use_causes_uaf :
    let h0 : Heap := { objs := [{ data := [10, 20, 30], rc := 1 }], copies := 0 }
    let e := ElseExpr.elseMulti (.setOp 1 99) (.arm .outOfBounds .retCur (.defaultArm .retCur))
    let hBugMut : Heap := { objs := [{ data := [10, 99, 30], rc := 1 }], copies := 0 }
    let hBugUaf : Heap := { objs := [{ data := [10, 99, 30], rc := 0 }], copies := 0 }
    let hSafeCow : Heap := { objs := [{ data := [10, 20, 30], rc := 1 },
      { data := [10, 99, 30], rc := 1 }], copies := 1 }
    let hSafePost : Heap := { objs := [{ data := [10, 20, 30], rc := 1 },
      { data := [10, 99, 30], rc := 0 }], copies := 1 }
    evalElseMulti e h0 0 = .ok hBugMut 0 ∧ useOldXsAfterConsumingYs hBugMut 0 0 = .err .uaf hBugUaf ∧
    hBugUaf.read 0 = none ∧ hBugUaf.rcOf 0 = 0 ∧
    arraySetConsuming (h0.dup 0) 0 1 99 = .ok hSafeCow 1 ∧
    useOldXsAfterConsumingYs hSafeCow 1 0 = .ok hSafePost 0 ∧
    hSafePost.read 0 = some [10, 20, 30] ∧ hSafePost.rcOf 0 = 1 ∧ hSafePost.liveObjects = 1 := by decide
/-- info: 'ZedVerify.OutcomeDisjointRestitutionV2.neg_ctrl_non_disjoint_success_use_causes_uaf'
depends on axioms: [propext] -/
#guard_msgs in #print axioms
  ZedVerify.OutcomeDisjointRestitutionV2.neg_ctrl_non_disjoint_success_use_causes_uaf

end ZedVerify.OutcomeDisjointRestitutionV2
