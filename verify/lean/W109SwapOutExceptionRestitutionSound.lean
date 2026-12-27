/-!
# W109 Auto Swap-Out Exception & Early-Exit Restitution Soundness Proof (ZedPL)

Zero-trust, standalone Lean 4 soundness proof for auto swap-out
`s1_arr_take_slot` / `s1_arr_put_slot` / `s1_arr_restore_slot` failure and
early-exit restitution (`design/05-compilation-and-runtime/09-perceus-resources-and-idempotency.md` §5):
1. **Zero Tombstone Escape**: Tombstone `0` never escapes observable array state
   across normal commit, `else #atom` failure, early `return`, early `break`,
   abnormal stop-release unwind, abort teardown, and 2-level nested swap-out.
2. **Happy-Path `RC == 1` & `0` CoW Copies**: `s1_arr_take_slot` preserves
   `rc(e) == 1` with `0` CoW copies for flat-array in-place mutation and FIP
   boxed-struct reuse before `s1_arr_put_slot`.
3. **Exact Failure/Early-Exit Restitution & RC Balance**: Every failure/early-exit
   arm executes `s1_arr_restore_slot`, restoring the exact original element and
   heap (`hFinal = h`) with balanced refcounts (`liveObjects == 0` on teardown);
   abort teardown while tombstoned never double-frees `e`.
4. **Negative Controls**: Concrete witnesses proving omitting `restore_slot`,
   aliasing `cs`, naive `dup` (`rc == 2`), or opaque mutating failure breaks
   soundness or `0`-CoW reuse.
-/

namespace W109SwapOutExceptionRestitutionSound

abbrev ObjId := Nat

/-- Slot value: `.tombstone` models raw `0` (immortal non-RC sentinel). -/
inductive Val where | tombstone | ptr (id : ObjId) deriving DecidableEq

inductive Payload where | flatArr (elems : List Int) | boxedStruct (tag : Nat) (fields : List Int) deriving DecidableEq

structure ElemObj where
  rc : Nat
  payload : Payload
  deriving DecidableEq

structure OuterObj where
  rc : Nat
  slots : List Val
  deriving DecidableEq

structure Heap where
  outers : ObjId → Option OuterObj
  elems : ObjId → Option ElemObj
  cowCopies : Nat
  fipReuses : Nat
  inPlaceFlatMut : Nat
  nextFresh : ObjId

def setOuter (h : Heap) (id : ObjId) (v : Option OuterObj) : Heap :=
  { h with outers := fun k => if k = id then v else h.outers k }

def setElem (h : Heap) (id : ObjId) (v : Option ElemObj) : Heap :=
  { h with elems := fun k => if k = id then v else h.elems k }

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => listGet? xs n

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => [] | _ :: xs, 0, v => v :: xs | x :: xs, n + 1, v => x :: listSet xs n v

/-! ### List & Heap Algebraic Lemmas -/

theorem listGet?_lt_length {α : Type} : ∀ (xs : List α) (i : Nat) (v : α), listGet? xs i = some v → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, n + 1, v, h => Nat.succ_lt_succ (listGet?_lt_length xs n v h)

theorem listGet?_listSet_eq {α : Type} : ∀ (xs : List α) (i : Nat) (v : α), i < xs.length → listGet? (listSet xs i v) i = some v
  | [], _, _, h => absurd h (Nat.not_lt_zero _) | _ :: _, 0, _, _ => rfl
  | _ :: xs, n + 1, v, h => listGet?_listSet_eq xs n v (Nat.lt_of_succ_lt_succ h)

theorem listSet_listSet_same {α : Type} : ∀ (xs : List α) (i : Nat) (v1 v2 : α), listSet (listSet xs i v1) i v2 = listSet xs i v2
  | [], _, _, _ => rfl | _ :: _, 0, _, _ => rfl
  | _ :: xs, n + 1, v1, v2 => congrArg (List.cons _) (listSet_listSet_same xs n v1 v2)

theorem listSet_get_same {α : Type} : ∀ (xs : List α) (i : Nat) (v : α), listGet? xs i = some v → listSet xs i v = xs
  | [], _, _, h => by cases h
  | x :: xs, 0, v, h => by injection h with hxv; subst hxv; rfl
  | x :: xs, n + 1, v, h => congrArg (List.cons x) (listSet_get_same xs n v h)

theorem listSet_not_mem_other {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (i : Nat) (v t : α), v ≠ t → (∀ j, j ≠ i → listGet? xs j ≠ some t) → t ∉ listSet xs i v
  | [], _, _, _, _, _ => by simp [listSet]
  | x :: xs, 0, v, t, hvt, hother => by
      simp only [listSet, List.mem_cons, not_or]; refine ⟨Ne.symm hvt, fun hmem => ?_⟩
      have hidx : ∃ k, listGet? xs k = some t := by
        clear hvt hother x
        induction xs with
        | nil => cases hmem
        | cons y ys ih => cases hmem with | head => exact ⟨0, rfl⟩ | tail _ htl => rcases ih htl with ⟨k, hk⟩; exact ⟨k + 1, hk⟩
      rcases hidx with ⟨k, hk⟩; exact hother (k + 1) (Nat.succ_ne_zero k) hk
  | x :: xs, n + 1, v, t, hvt, hother => by
      simp only [listSet, List.mem_cons, not_or]
      refine ⟨fun htx => hother 0 (Nat.zero_ne_add_one n) (by simp [listGet?, htx]),
              listSet_not_mem_other xs n v t hvt (fun j hj => hother (j + 1) (fun h => hj (Nat.succ.inj h)))⟩

theorem setOuter_self_same (h : Heap) (id : ObjId) (v : Option OuterObj) (hv : h.outers id = v) :
    setOuter h id v = h := by
  cases h; simp only [setOuter, Heap.mk.injEq, and_true]; funext k
  by_cases hk : k = id
  · subst hk; simp [hv.symm]
  · simp [hk]

theorem setOuter_setOuter_same (h : Heap) (id : ObjId) (v1 v2 : Option OuterObj) :
    setOuter (setOuter h id v1) id v2 = setOuter h id v2 := by
  cases h; simp only [setOuter, Heap.mk.injEq, and_true]; funext k; by_cases hk : k = id <;> simp [hk]

/-! ### Perceus RC & Auto Swap-Out Slot Primitives -/

def dupElem (h : Heap) (e : ObjId) : Heap :=
  match h.elems e with | none => h | some obj => setElem h e (some { obj with rc := obj.rc + 1 })

def dropElem (h : Heap) (e : ObjId) : Heap :=
  match h.elems e with
  | none => h
  | some obj => if obj.rc ≤ 1 then setElem h e none else setElem h e (some { obj with rc := obj.rc - 1 })

def dropVal (h : Heap) : Val → Heap | .tombstone => h | .ptr e => dropElem h e
def dropVals (h : Heap) : List Val → Heap | [] => h | v :: vs => dropVals (dropVal h v) vs

def dropOuter (h : Heap) (cs : ObjId) : Heap :=
  match h.outers cs with
  | none => h
  | some o => if o.rc ≤ 1 then dropVals (setOuter h cs none) o.slots else setOuter h cs (some { o with rc := o.rc - 1 })

/-- `s1_arr_take_slot(cs, c)`: moves `e` out of `cs[c]` with 0 RC increments and writes tombstone `0`. -/
def s1ArrTakeSlot (h : Heap) (cs : ObjId) (c : Nat) : Option (ObjId × Heap) :=
  match h.outers cs with
  | none => none
  | some o =>
      if o.rc = 1 then
        match listGet? o.slots c with
        | some (.ptr e) => some (e, setOuter h cs (some { o with slots := listSet o.slots c .tombstone }))
        | _ => none
      else none

/-- `s1_arr_put_slot(cs, c, e')`: normal-exit commit overwriting tombstone `0` in `cs[c]`. -/
def s1ArrPutSlot (h : Heap) (cs : ObjId) (c : Nat) (e' : ObjId) : Option Heap :=
  match h.outers cs with
  | none => none
  | some o =>
      if o.rc = 1 ∧ listGet? o.slots c = some .tombstone then
        some (setOuter h cs (some { o with slots := listSet o.slots c (.ptr e') }))
      else none

/-- `s1_arr_restore_slot(cs, c, saved)`: failure/early-exit restitution overwriting tombstone `0`. -/
def s1ArrRestoreSlot (h : Heap) (cs : ObjId) (c : Nat) (saved : ObjId) : Option Heap :=
  match h.outers cs with
  | none => none
  | some o =>
      if o.rc = 1 ∧ listGet? o.slots c = some .tombstone then
        some (setOuter h cs (some { o with slots := listSet o.slots c (.ptr saved) }))
      else none

/-- Observable array invariant: no tombstone (`0`) is present in any slot of `cs`. -/
def ObservableNoTombstone (h : Heap) (cs : ObjId) : Prop :=
  ∀ o, h.outers cs = some o → Val.tombstone ∉ o.slots

def readSlot (h : Heap) (cs : ObjId) (c : Nat) : Option Val :=
  match h.outers cs with | none => none | some o => listGet? o.slots c

def readSlotPayload (h : Heap) (cs : ObjId) (c : Nat) : Option Payload :=
  match readSlot h cs c with
  | some (.ptr e) => match h.elems e with | none => none | some obj => some obj.payload
  | _ => none

def liveObjects (outerIds elemIds : List ObjId) (h : Heap) : Nat :=
  (outerIds.filter (fun k => (h.outers k).isSome)).length + (elemIds.filter (fun k => (h.elems k).isSome)).length

/-! ### Control-Flow Outcomes, Non-Aliasing & Disjoint Restitution -/

inductive ExitOutcome where
  | normal (newPayload : Payload) | failAtom (atomId : Nat)
  | earlyReturn (retVal : Int) | earlyBreak (loopTag : Nat) | stopUnwind (reason : Nat)
  deriving DecidableEq

inductive RegionExit where
  | committed | failedAtom (atomId : Nat) | returnedEarly (retVal : Int)
  | brokeEarly (loopTag : Nat) | unwound (reason : Nat)
  deriving DecidableEq

abbrev MethodBody := Payload → List Val → (ObjId → Option OuterObj) → ExitOutcome

def NonAliasing (cs : ObjId) (body : MethodBody) (args : List Val) : Prop :=
  Val.ptr cs ∉ args ∧
  ∀ (o1 o2 : ObjId → Option OuterObj), (∀ k, k ≠ cs → o1 k = o2 k) → ∀ p, body p args o1 = body p args o2

def execMethodBody (h : Heap) (e : ObjId) (body : MethodBody) (args : List Val) :
    Option (ObjId × RegionExit × Heap) :=
  match h.elems e with
  | none => none
  | some obj =>
      match body obj.payload args h.outers with
      | .normal p' =>
          if obj.rc = 1 then
            let h1 := setElem h e (some { rc := 1, payload := p' })
            let h2 := match obj.payload with
              | .flatArr _ => { h1 with inPlaceFlatMut := h1.inPlaceFlatMut + 1 }
              | .boxedStruct _ _ => { h1 with fipReuses := h1.fipReuses + 1 }
            some (e, .committed, h2)
          else
            let h1 := setElem h e (some { obj with rc := obj.rc - 1 })
            let e' := h1.nextFresh
            some (e', .committed, { setElem h1 e' (some { rc := 1, payload := p' }) with
                                    cowCopies := h1.cowCopies + 1, nextFresh := e' + 1 })
      | .failAtom a => some (e, .failedAtom a, h)
      | .earlyReturn rv => some (e, .returnedEarly rv, h)
      | .earlyBreak lt => some (e, .brokeEarly lt, h)
      | .stopUnwind r => some (e, .unwound r, h)

def execSwapOutRegion (h : Heap) (cs : ObjId) (c : Nat) (body : MethodBody) (args : List Val) :
    Option (RegionExit × Heap) :=
  match s1ArrTakeSlot h cs c with
  | none => none
  | some (e, h1) =>
      match execMethodBody h1 e body args with
      | none => none
      | some (e', .committed, h2) =>
          match s1ArrPutSlot h2 cs c e' with | none => none | some h3 => some (.committed, h3)
      | some (_, exitTag, h2) =>
          match s1ArrRestoreSlot h2 cs c e with | none => none | some h3 => some (exitTag, h3)

/-! ### Pillar 1 & 2: Happy Path `RC == 1`, Zero CoW Copies, and Zero Tombstone Escape -/

theorem nonAliasing_tombstone_unobservable (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj)
    (body : MethodBody) (args : List Val) (p : Payload)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (hna : NonAliasing cs body args) :
    ∀ h1, s1ArrTakeSlot h cs c = some (e, h1) → body p args h1.outers = body p args h.outers := by
  intro h1 htake; simp [s1ArrTakeSlot, ho, hrco, hslot] at htake; rcases htake with ⟨_, rfl⟩
  exact hna.2 _ _ (fun k hk => by simp [setOuter, hk]) p

theorem happy_path_rc1_zero_cow_no_tombstone (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (body : MethodBody) (args : List Val) (p' : Payload)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrce : obj.rc = 1)
    (hnoTomb : ObservableNoTombstone h cs) (hna : NonAliasing cs body args)
    (hbody : body obj.payload args h.outers = .normal p') :
    ∃ h3, execSwapOutRegion h cs c body args = some (.committed, h3) ∧
      h3.cowCopies = h.cowCopies ∧ h3.elems e = some { rc := 1, payload := p' } ∧
      readSlot h3 cs c = some (.ptr e) ∧ readSlotPayload h3 cs c = some p' ∧
      ObservableNoTombstone h3 cs ∧
      (match obj.payload with | .flatArr _ => h3.inPlaceFlatMut = h.inPlaceFlatMut + 1 | .boxedStruct _ _ => h3.fipReuses = h.fipReuses + 1) := by
  have hlt : c < o.slots.length := listGet?_lt_length o.slots c (.ptr e) hslot
  have hnotmem : Val.tombstone ∉ o.slots := hnoTomb o ho
  let h1 := setOuter h cs (some { o with slots := listSet o.slots c .tombstone })
  have htake : s1ArrTakeSlot h cs c = some (e, h1) := by simp [s1ArrTakeSlot, ho, hrco, hslot, h1]
  have h1e : h1.elems e = some obj := he
  have hobs : body obj.payload args h1.outers = .normal p' := by
    rw [nonAliasing_tombstone_unobservable h cs e c o body args obj.payload ho hrco hslot hna h1 htake]; exact hbody
  have hrest : listSet (listSet o.slots c .tombstone) c (.ptr e) = o.slots := by
    rw [listSet_listSet_same, listSet_get_same o.slots c (.ptr e) hslot]
  cases hp : obj.payload with
  | flatArr xs =>
      rw [hp] at hobs
      let h2 := { setElem h1 e (some { rc := 1, payload := p' }) with inPlaceFlatMut := h1.inPlaceFlatMut + 1 }
      have hexec : execMethodBody h1 e body args = some (e, .committed, h2) := by
        simp only [execMethodBody, h1e, hp, hobs, hrce, ↓reduceIte, h2]; rfl
      let h3 := setOuter h2 cs (some { rc := 1, slots := o.slots })
      have hput : s1ArrPutSlot h2 cs c e = some h3 := by
        simp [s1ArrPutSlot, h2, h1, setOuter, setElem, hrco, listGet?_listSet_eq _ _ _ hlt, hrest, h3]
      refine ⟨h3, by simp [execSwapOutRegion, htake, hexec, hput], rfl, by simp [h3, h2, setOuter, setElem],
              by simp [readSlot, h3, setOuter, hslot], by simp [readSlotPayload, readSlot, h3, h2, setOuter, setElem, hslot], ?_, rfl⟩
      intro o' ho'; simp [h3, setOuter] at ho'; subst ho'; exact hnotmem
  | boxedStruct tag fields =>
      rw [hp] at hobs
      let h2 := { setElem h1 e (some { rc := 1, payload := p' }) with fipReuses := h1.fipReuses + 1 }
      have hexec : execMethodBody h1 e body args = some (e, .committed, h2) := by
        simp only [execMethodBody, h1e, hp, hobs, hrce, ↓reduceIte, h2]; rfl
      let h3 := setOuter h2 cs (some { rc := 1, slots := o.slots })
      have hput : s1ArrPutSlot h2 cs c e = some h3 := by
        simp [s1ArrPutSlot, h2, h1, setOuter, setElem, hrco, listGet?_listSet_eq _ _ _ hlt, hrest, h3]
      refine ⟨h3, by simp [execSwapOutRegion, htake, hexec, hput], rfl, by simp [h3, h2, setOuter, setElem],
              by simp [readSlot, h3, setOuter, hslot], by simp [readSlotPayload, readSlot, h3, h2, setOuter, setElem, hslot], ?_, rfl⟩
      intro o' ho'; simp [h3, setOuter] at ho'; subst ho'; exact hnotmem

/-! ### Pillar 3: Failure & Early-Exit Restitution (`s1_arr_restore_slot`) & RC Balance -/

theorem restore_after_take_is_identity (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e)) :
    ∀ h1, s1ArrTakeSlot h cs c = some (e, h1) → s1ArrRestoreSlot h1 cs c e = some h := by
  intro h1 htake
  have hlt : c < o.slots.length := listGet?_lt_length o.slots c (.ptr e) hslot
  simp [s1ArrTakeSlot, ho, hrco, hslot] at htake; rcases htake with ⟨_, rfl⟩
  simp only [s1ArrRestoreSlot, setOuter, ↓reduceIte, listGet?_listSet_eq _ _ _ hlt, and_self, Option.some.injEq]
  rw [listSet_listSet_same, listSet_get_same o.slots c (.ptr e) hslot]
  have hEq : ({ rc := 1, slots := o.slots } : OuterObj) = o := by cases o; simp at hrco; subst hrco; rfl
  rw [hEq]
  have hDouble : setOuter (setOuter h cs (some { rc := 1, slots := listSet o.slots c .tombstone })) cs (some o) = h := by
    rw [setOuter_setOuter_same]; exact setOuter_self_same h cs (some o) ho
  exact hDouble

theorem failure_or_early_exit_restores_exact_state (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (body : MethodBody) (args : List Val) (out : ExitOutcome)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hnoTomb : ObservableNoTombstone h cs)
    (hna : NonAliasing cs body args) (hbody : body obj.payload args h.outers = out)
    (hnonNormal : ∀ p', out ≠ .normal p') :
    ∃ tag, tag ≠ .committed ∧ execSwapOutRegion h cs c body args = some (tag, h) ∧
      readSlot h cs c = some (.ptr e) ∧ h.elems e = some obj ∧ ObservableNoTombstone h cs := by
  let h1 := setOuter h cs (some { o with slots := listSet o.slots c .tombstone })
  have htake : s1ArrTakeSlot h cs c = some (e, h1) := by simp [s1ArrTakeSlot, ho, hrco, hslot, h1]
  have h1e : h1.elems e = some obj := he
  have hrest : s1ArrRestoreSlot h1 cs c e = some h :=
    restore_after_take_is_identity h cs e c o ho hrco hslot h1 htake
  have hobs : body obj.payload args h1.outers = out := by
    rw [nonAliasing_tombstone_unobservable h cs e c o body args obj.payload ho hrco hslot hna h1 htake]; exact hbody
  cases out with
  | normal p' => exact absurd rfl (hnonNormal p')
  | failAtom a =>
      have hexec : execMethodBody h1 e body args = some (e, .failedAtom a, h1) := by simp only [execMethodBody, h1e, hobs]
      exact ⟨.failedAtom a, by simp, by simp [execSwapOutRegion, htake, hexec, hrest], by simp [readSlot, ho, hslot], he, hnoTomb⟩
  | earlyReturn rv =>
      have hexec : execMethodBody h1 e body args = some (e, .returnedEarly rv, h1) := by simp only [execMethodBody, h1e, hobs]
      exact ⟨.returnedEarly rv, by simp, by simp [execSwapOutRegion, htake, hexec, hrest], by simp [readSlot, ho, hslot], he, hnoTomb⟩
  | earlyBreak lt =>
      have hexec : execMethodBody h1 e body args = some (e, .brokeEarly lt, h1) := by simp only [execMethodBody, h1e, hobs]
      exact ⟨.brokeEarly lt, by simp, by simp [execSwapOutRegion, htake, hexec, hrest], by simp [readSlot, ho, hslot], he, hnoTomb⟩
  | stopUnwind r =>
      have hexec : execMethodBody h1 e body args = some (e, .unwound r, h1) := by simp only [execMethodBody, h1e, hobs]
      exact ⟨.unwound r, by simp, by simp [execSwapOutRegion, htake, hexec, hrest], by simp [readSlot, ho, hslot], he, hnoTomb⟩

/-! ### Abort Teardown While Tombstoned (No Double-Free & `liveObjects == 0`) -/

theorem dropVals_outers_eq (h : Heap) (vs : List Val) : (dropVals h vs).outers = h.outers := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
      simp only [dropVals]; rw [ih]
      cases v with
      | tombstone => rfl
      | ptr e => simp only [dropVal, dropElem]; cases h.elems e with | none => rfl | some obj => by_cases hle : obj.rc ≤ 1 <;> simp [hle, setElem]

theorem dropVals_skip_not_mem (h : Heap) (vs : List Val) (e : ObjId) (hnot : Val.ptr e ∉ vs) :
    (dropVals h vs).elems e = h.elems e := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.mem_cons, not_or] at hnot; simp only [dropVals]; rw [ih (dropVal h v) hnot.2]
      cases v with
      | tombstone => rfl
      | ptr e' =>
          have hne : e ≠ e' := fun hEq => hnot.1 (congrArg Val.ptr hEq)
          simp only [dropVal, dropElem]
          cases h.elems e' with | none => rfl | some obj => by_cases hle : obj.rc ≤ 1 <;> simp [hle, setElem, hne]

theorem abort_teardown_tombstone_no_double_free_rc_zero (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrce : obj.rc = 1)
    (huniq : ∀ j, j ≠ c → listGet? o.slots j ≠ some (.ptr e)) :
    ∀ h1, s1ArrTakeSlot h cs c = some (e, h1) →
      let hDropOuter := dropOuter h1 cs
      let hFinal := dropElem hDropOuter e
      hDropOuter.outers cs = none ∧ hDropOuter.elems e = some obj ∧
      hFinal.outers cs = none ∧ hFinal.elems e = none ∧
      liveObjects [cs] [e] hFinal = 0 ∧ ObservableNoTombstone hFinal cs := by
  intro h1 htake; simp [s1ArrTakeSlot, ho, hrco, hslot] at htake; rcases htake with ⟨_, rfl⟩
  have hnotmem : Val.ptr e ∉ listSet o.slots c .tombstone :=
    listSet_not_mem_other o.slots c .tombstone (.ptr e) (fun h => by cases h) huniq
  have hout : (dropOuter (setOuter h cs (some { rc := 1, slots := listSet o.slots c .tombstone })) cs).outers cs = none := by
    simp [dropOuter, setOuter, dropVals_outers_eq]
  have helm : (dropOuter (setOuter h cs (some { rc := 1, slots := listSet o.slots c .tombstone })) cs).elems e = some obj := by
    simp only [dropOuter, setOuter, ↓reduceIte, Nat.le_refl]
    rw [dropVals_skip_not_mem _ _ e hnotmem]; exact he
  dsimp only
  refine ⟨hout, helm, by simp [dropElem, helm, hrce, setElem, hout], by simp [dropElem, helm, hrce, setElem],
          by simp [liveObjects, dropElem, helm, hrce, setElem, hout], ?_⟩
  intro o' ho'; simp [dropElem, helm, hrce, setElem, hout] at ho'

/-! ### 2-Level Nested Swap-Out Failure Restitution (`grid[r][c]*.method`) -/

def execNested2FailureRestitution (h : Heap) (grid inner : ObjId) (r c : Nat) : Option Heap :=
  match s1ArrTakeSlot h grid r with
  | none => none
  | some (innerId, h1) =>
      if innerId = inner then
        match s1ArrTakeSlot h1 inner c with
        | none => none
        | some (elemId, h2) =>
            match s1ArrRestoreSlot h2 inner c elemId with
            | none => none
            | some h3 => s1ArrRestoreSlot h3 grid r innerId
      else none

theorem nested2_failure_restores_both_levels_no_tombstone (h : Heap) (grid inner e : ObjId) (r c : Nat)
    (oGrid oInner : OuterObj) (hne : grid ≠ inner)
    (hGrid : h.outers grid = some oGrid) (hrcG : oGrid.rc = 1) (hSlotG : listGet? oGrid.slots r = some (.ptr inner))
    (hInner : h.outers inner = some oInner) (hrcI : oInner.rc = 1) (hSlotI : listGet? oInner.slots c = some (.ptr e))
    (hNoTombG : ObservableNoTombstone h grid) (hNoTombI : ObservableNoTombstone h inner) :
    execNested2FailureRestitution h grid inner r c = some h ∧
    ObservableNoTombstone h grid ∧ ObservableNoTombstone h inner := by
  let h1 := setOuter h grid (some { oGrid with slots := listSet oGrid.slots r .tombstone })
  have htake1 : s1ArrTakeSlot h grid r = some (inner, h1) := by simp [s1ArrTakeSlot, hGrid, hrcG, hSlotG, h1]
  have h1Inner : h1.outers inner = some oInner := by simp [h1, setOuter, Ne.symm hne, hInner]
  let h2 := setOuter h1 inner (some { oInner with slots := listSet oInner.slots c .tombstone })
  have htake2 : s1ArrTakeSlot h1 inner c = some (e, h2) := by simp [s1ArrTakeSlot, h1Inner, hrcI, hSlotI, h2]
  have hrest2 : s1ArrRestoreSlot h2 inner c e = some h1 :=
    restore_after_take_is_identity h1 inner e c oInner h1Inner hrcI hSlotI h2 htake2
  have hrest1 : s1ArrRestoreSlot h1 grid r inner = some h :=
    restore_after_take_is_identity h grid inner r oGrid hGrid hrcG hSlotG h1 htake1
  exact ⟨by simp [execNested2FailureRestitution, htake1, htake2, hrest2, hrest1], hNoTombG, hNoTombI⟩

/-! ### Unified Master Soundness Theorem -/

theorem w109_swap_out_exception_restitution_master (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (body : MethodBody) (args : List Val)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrce : obj.rc = 1)
    (hnoTomb : ObservableNoTombstone h cs) (hna : NonAliasing cs body args) :
    match body obj.payload args h.outers with
    | .normal p' =>
        ∃ h3, execSwapOutRegion h cs c body args = some (.committed, h3) ∧ h3.cowCopies = h.cowCopies ∧
          h3.elems e = some { rc := 1, payload := p' } ∧ readSlotPayload h3 cs c = some p' ∧ ObservableNoTombstone h3 cs
    | _ =>
        ∃ tag, tag ≠ .committed ∧ execSwapOutRegion h cs c body args = some (tag, h) ∧
          h.elems e = some obj ∧ readSlot h cs c = some (.ptr e) ∧ ObservableNoTombstone h cs := by
  cases hbody : body obj.payload args h.outers with
  | normal p' =>
      rcases happy_path_rc1_zero_cow_no_tombstone h cs e c o obj body args p'
        ho hrco hslot he hrce hnoTomb hna hbody with ⟨h3, hex, hcow, helm, _, hpay, hnt, _⟩
      exact ⟨h3, hex, hcow, helm, hpay, hnt⟩
  | failAtom a =>
      rcases failure_or_early_exit_restores_exact_state h cs e c o obj body args (.failAtom a)
        ho hrco hslot he hnoTomb hna hbody (by intro p' h'; cases h') with ⟨tag, hne, hex, hread, helm, hnt⟩
      exact ⟨tag, hne, hex, helm, hread, hnt⟩
  | earlyReturn rv =>
      rcases failure_or_early_exit_restores_exact_state h cs e c o obj body args (.earlyReturn rv)
        ho hrco hslot he hnoTomb hna hbody (by intro p' h'; cases h') with ⟨tag, hne, hex, hread, helm, hnt⟩
      exact ⟨tag, hne, hex, helm, hread, hnt⟩
  | earlyBreak lt =>
      rcases failure_or_early_exit_restores_exact_state h cs e c o obj body args (.earlyBreak lt)
        ho hrco hslot he hnoTomb hna hbody (by intro p' h'; cases h') with ⟨tag, hne, hex, hread, helm, hnt⟩
      exact ⟨tag, hne, hex, helm, hread, hnt⟩
  | stopUnwind r =>
      rcases failure_or_early_exit_restores_exact_state h cs e c o obj body args (.stopUnwind r)
        ho hrco hslot he hnoTomb hna hbody (by intro p' h'; cases h') with ⟨tag, hne, hex, hread, helm, hnt⟩
      exact ⟨tag, hne, hex, helm, hread, hnt⟩

/-! ### Negative-Control Counterexamples (Necessity of Every Precondition) -/

def baseWitnessHeap : Heap :=
  { outers := fun k => if k = 1 then some { rc := 1, slots := [.ptr 10] } else none
    elems := fun k => if k = 10 then some { rc := 1, payload := .flatArr [1, 2] } else none
    cowCopies := 0, fipReuses := 0, inPlaceFlatMut := 0, nextFresh := 100 }

def buggyOmitRestoreOnFail (h : Heap) (cs : ObjId) (c : Nat) : Option Heap :=
  match s1ArrTakeSlot h cs c with | none => none | some (_, h1) => some h1

theorem neg_missing_restore_leaks_tombstone_and_elem :
    ∃ hBad, buggyOmitRestoreOnFail baseWitnessHeap 1 0 = some hBad ∧
      ¬ ObservableNoTombstone hBad 1 ∧ liveObjects [1] [10] (dropOuter hBad 1) = 1 := by
  refine ⟨setOuter baseWitnessHeap 1 (some { rc := 1, slots := [.tombstone] }), ?_, ?_, ?_⟩
  · simp [buggyOmitRestoreOnFail, s1ArrTakeSlot, baseWitnessHeap, listGet?, listSet]
  · intro hnt; exact hnt { rc := 1, slots := [.tombstone] } (by simp [setOuter]) (List.Mem.head _)
  · simp [liveObjects, dropOuter, dropVals, dropVal, setOuter, baseWitnessHeap]

def aliasedSpyBody : MethodBody :=
  fun _ _ outers =>
    match outers 1 with
    | some o => match listGet? o.slots 0 with | some .tombstone => .failAtom 999 | _ => .normal (.flatArr [9])
    | none => .normal (.flatArr [9])

theorem neg_aliasing_exposes_tombstone :
    ∃ h1, s1ArrTakeSlot baseWitnessHeap 1 0 = some (10, h1) ∧
      aliasedSpyBody (.flatArr [1, 2]) [] baseWitnessHeap.outers = .normal (.flatArr [9]) ∧
      aliasedSpyBody (.flatArr [1, 2]) [] h1.outers = .failAtom 999 := by
  refine ⟨setOuter baseWitnessHeap 1 (some { rc := 1, slots := [.tombstone] }), ?_, ?_, ?_⟩
  · simp [s1ArrTakeSlot, baseWitnessHeap, listGet?, listSet]
  · simp [aliasedSpyBody, baseWitnessHeap, listGet?]
  · simp [aliasedSpyBody, setOuter, listGet?]

def pushBody : MethodBody
  | .flatArr xs, _, _ => .normal (.flatArr (xs ++ [3]))
  | .boxedStruct t fs, _, _ => .normal (.boxedStruct t fs)

theorem neg_naive_dup_triggers_cow :
    match execMethodBody (dupElem baseWitnessHeap 10) 10 pushBody [] with
    | some (_, .committed, h2) => h2.cowCopies = 1
    | _ => False := by
  simp [dupElem, baseWitnessHeap, execMethodBody, pushBody, setElem]

def opaqueMutatingFail (h : Heap) (cs : ObjId) (c : Nat) : Option Heap :=
  match s1ArrTakeSlot h cs c with
  | none => none
  | some (e, h1) => s1ArrRestoreSlot (setElem h1 e (some { rc := 1, payload := .flatArr [999] })) cs c e

theorem neg_opaque_failure_corrupts_restitution :
    ∃ hCorrupt, opaqueMutatingFail baseWitnessHeap 1 0 = some hCorrupt ∧
      readSlotPayload hCorrupt 1 0 ≠ readSlotPayload baseWitnessHeap 1 0 := by
  refine ⟨setOuter (setElem (setOuter baseWitnessHeap 1 (some { rc := 1, slots := [.tombstone] }))
            10 (some { rc := 1, payload := .flatArr [999] })) 1 (some { rc := 1, slots := [.ptr 10] }), ?_, ?_⟩
  · simp [opaqueMutatingFail, s1ArrTakeSlot, s1ArrRestoreSlot, baseWitnessHeap, setOuter, setElem, listGet?, listSet]
  · simp [readSlotPayload, readSlot, baseWitnessHeap, setOuter, setElem, listGet?]

end W109SwapOutExceptionRestitutionSound
