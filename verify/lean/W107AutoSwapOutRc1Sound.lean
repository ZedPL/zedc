/-!
# W107 Auto Swap-Out / `RC == 1` Preservation Soundness Proof (ZedPL)

Zero-trust, standalone Lean 4 soundness proof for auto swap-out on nested
`cs[c]*.method(args)` in ZedPL:
1. Linear take/put `RC == 1` preservation (`s1_arr_take_slot` stores immortal
   non-RC sentinel `0`, preserving `rc(e) == 1` for 0-CoW flat-array in-place
   mutation and FIP boxed-struct reuse).
2. Non-aliasing safety (`cs` absent from `args` and uncaptured by `method`
   implies `cs[c] == 0` is unobservable during `method`).
3. Fail-safe abort & `#err` restitution (dropping `cs` while `cs[c] == 0` never
   double-frees `e`, dropping `e` yields `live_objects == 0`, and `#err`
   restores `cs[c] := e` with exact state and RC balance).
4. Shared fallback (`rc(cs) >= 2` or `rc(e) >= 2` dispatches to `dup` + CoW
   `s1_arr_set_checked_rc` with identical semantic result).
-/

namespace W107AutoSwapOutRc1Sound

abbrev ObjId := Nat
inductive Val where | sentinel | ptr (id : ObjId) deriving DecidableEq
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

theorem listGet?_lt_length {α : Type} : ∀ (xs : List α) (i : Nat) (v : α), listGet? xs i = some v → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, n + 1, v, h => Nat.succ_lt_succ (listGet?_lt_length xs n v h)

theorem listSet_length {α : Type} : ∀ (xs : List α) (i : Nat) (v : α), (listSet xs i v).length = xs.length
  | [], _, _ => rfl | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, v => congrArg Nat.succ (listSet_length xs n v)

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

/-! ### Perceus RC & Auto Swap-Out Primitives -/

def dupElem (h : Heap) (e : ObjId) : Heap :=
  match h.elems e with | none => h | some obj => setElem h e (some { obj with rc := obj.rc + 1 })

def dropElem (h : Heap) (e : ObjId) : Heap :=
  match h.elems e with
  | none => h
  | some obj => if obj.rc ≤ 1 then setElem h e none else setElem h e (some { obj with rc := obj.rc - 1 })

def dupVal (h : Heap) : Val → Heap | .sentinel => h | .ptr e => dupElem h e
def dropVal (h : Heap) : Val → Heap | .sentinel => h | .ptr e => dropElem h e
def dupVals (h : Heap) : List Val → Heap | [] => h | v :: vs => dupVals (dupVal h v) vs
def dropVals (h : Heap) : List Val → Heap | [] => h | v :: vs => dropVals (dropVal h v) vs

def dropOuter (h : Heap) (cs : ObjId) : Heap :=
  match h.outers cs with
  | none => h
  | some o => if o.rc ≤ 1 then dropVals (setOuter h cs none) o.slots else setOuter h cs (some { o with rc := o.rc - 1 })

def s1ArrTakeSlot (h : Heap) (cs : ObjId) (c : Nat) : Option (ObjId × Heap) :=
  match h.outers cs with
  | none => none
  | some o =>
      if o.rc = 1 then
        match listGet? o.slots c with
        | some (.ptr e) => some (e, setOuter h cs (some { o with slots := listSet o.slots c .sentinel }))
        | _ => none
      else none

def s1ArrPutSlot (h : Heap) (cs : ObjId) (c : Nat) (v : Val) : Option Heap :=
  match h.outers cs with
  | none => none
  | some o => if o.rc = 1 ∧ c < o.slots.length then some (setOuter h cs (some { o with slots := listSet o.slots c v })) else none

def s1ArrSetCheckedRc (h : Heap) (cs : ObjId) (c : Nat) (v : Val) : Option (ObjId × Heap) :=
  match h.outers cs with
  | none => none
  | some o =>
      match listGet? o.slots c with
      | none => none
      | some oldV =>
          if o.rc = 1 then some (cs, setOuter (dropVal h oldV) cs (some { o with slots := listSet o.slots c v }))
          else
            let h2 := dupVals (setOuter h cs (some { o with rc := o.rc - 1 })) (listSet o.slots c .sentinel)
            let cs' := h2.nextFresh
            some (cs', { setOuter h2 cs' (some { rc := 1, slots := listSet o.slots c v }) with
                         cowCopies := h2.cowCopies + 1, nextFresh := cs' + 1 })

/-! ### Method Execution & Dispatch -/

inductive MethodOutcome where | ok (newPayload : Payload) | err (code : Nat) deriving DecidableEq
abbrev MethodFn := Payload → List Val → (ObjId → Option OuterObj) → MethodOutcome

def NonAliasing (cs : ObjId) (fn : MethodFn) (args : List Val) : Prop :=
  Val.ptr cs ∉ args ∧
  ∀ (o1 o2 : ObjId → Option OuterObj), (∀ k, k ≠ cs → o1 k = o2 k) → ∀ p, fn p args o1 = fn p args o2

def execMethod (h : Heap) (e : ObjId) (fn : MethodFn) (args : List Val) : Option (ObjId × Option Nat × Heap) :=
  match h.elems e with
  | none => none
  | some obj =>
      match fn obj.payload args h.outers with
      | .err code => some (e, some code, h)
      | .ok p' =>
          if obj.rc = 1 then
            let h1 := setElem h e (some { rc := 1, payload := p' })
            let h2 := match obj.payload with
              | .flatArr _ => { h1 with inPlaceFlatMut := h1.inPlaceFlatMut + 1 }
              | .boxedStruct _ _ => { h1 with fipReuses := h1.fipReuses + 1 }
            some (e, none, h2)
          else
            let h1 := setElem h e (some { obj with rc := obj.rc - 1 })
            let e' := h1.nextFresh
            some (e', none, { setElem h1 e' (some { rc := 1, payload := p' }) with
                              cowCopies := h1.cowCopies + 1, nextFresh := e' + 1 })

def autoSwapOutExec (h : Heap) (cs : ObjId) (c : Nat) (fn : MethodFn) (args : List Val) :
    Option (ObjId × Option Nat × Heap) :=
  match s1ArrTakeSlot h cs c with
  | none => none
  | some (e, h1) =>
      match execMethod h1 e fn args with
      | none => none
      | some (e', none, h2) => match s1ArrPutSlot h2 cs c (.ptr e') with | none => none | some h3 => some (cs, none, h3)
      | some (_, some code, h2) => match s1ArrPutSlot h2 cs c (.ptr e) with | none => none | some h3 => some (cs, some code, h3)

def sharedFallbackExec (h : Heap) (cs : ObjId) (c : Nat) (fn : MethodFn) (args : List Val) :
    Option (ObjId × Option Nat × Heap) :=
  match h.outers cs with
  | none => none
  | some o =>
      match listGet? o.slots c with
      | some (.ptr e) =>
          match execMethod (dupElem h e) e fn args with
          | none => none
          | some (e', none, h2) => match s1ArrSetCheckedRc h2 cs c (.ptr e') with | none => none | some (cs', h3) => some (cs', none, h3)
          | some (_, some code, h2) => some (cs, some code, dropElem h2 e)
      | _ => none

def autoSwapOutDispatch (h : Heap) (cs : ObjId) (c : Nat) (fn : MethodFn) (args : List Val) :
    Option (ObjId × Option Nat × Heap) :=
  match h.outers cs with
  | none => none
  | some o =>
      match listGet? o.slots c with
      | some (.ptr e) =>
          match h.elems e with
          | none => none
          | some obj => if o.rc = 1 ∧ obj.rc = 1 then autoSwapOutExec h cs c fn args else sharedFallbackExec h cs c fn args
      | _ => none

def readSlotPayload (h : Heap) (cs : ObjId) (c : Nat) : Option Payload :=
  match h.outers cs with
  | none => none
  | some o =>
      match listGet? o.slots c with
      | some (.ptr e) => match h.elems e with | none => none | some obj => some obj.payload
      | _ => none

def liveObjects (outerIds elemIds : List ObjId) (h : Heap) : Nat :=
  (outerIds.filter (fun k => (h.outers k).isSome)).length + (elemIds.filter (fun k => (h.elems k).isSome)).length

/-! ### Helper Lemmas -/

theorem setOuter_self_same (h : Heap) (id : ObjId) (v : Option OuterObj) (hv : h.outers id = v) :
    setOuter h id v = h := by
  cases h; simp only [setOuter, Heap.mk.injEq, and_true]; funext k
  by_cases hk : k = id
  · subst hk; simp [hv.symm]
  · simp [hk]

theorem setElem_self_same (h : Heap) (id : ObjId) (v : Option ElemObj) (hv : h.elems id = v) :
    setElem h id v = h := by
  cases h; simp only [setElem, Heap.mk.injEq, true_and, and_true]; funext k
  by_cases hk : k = id
  · subst hk; simp [hv.symm]
  · simp [hk]

theorem setOuter_setOuter_same (h : Heap) (id : ObjId) (v1 v2 : Option OuterObj) :
    setOuter (setOuter h id v1) id v2 = setOuter h id v2 := by
  cases h; simp only [setOuter, Heap.mk.injEq, and_true]; funext k; by_cases hk : k = id <;> simp [hk]

theorem setElem_setElem_same (h : Heap) (id : ObjId) (v1 v2 : Option ElemObj) :
    setElem (setElem h id v1) id v2 = setElem h id v2 := by
  cases h; simp only [setElem, Heap.mk.injEq, true_and, and_true]; funext k; by_cases hk : k = id <;> simp [hk]

theorem dropVals_outers_eq (h : Heap) (vs : List Val) : (dropVals h vs).outers = h.outers := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
      simp only [dropVals]; rw [ih]; cases v with
      | sentinel => rfl
      | ptr e => simp only [dropVal, dropElem]; cases h.elems e with | none => rfl | some obj => by_cases hle : obj.rc ≤ 1 <;> simp [hle, setElem]

theorem dupElem_preserves_payload (h : Heap) (e k : ObjId) (obj : ElemObj) (hk : h.elems k = some obj) :
    ∃ obj', (dupElem h e).elems k = some obj' ∧ obj'.payload = obj.payload := by
  simp only [dupElem]; cases he : h.elems e with
  | none => exact ⟨obj, hk, rfl⟩
  | some obje =>
      by_cases hke : k = e
      · subst hke; rw [he] at hk; injection hk with hEq; subst hEq; exact ⟨{ obje with rc := obje.rc + 1 }, by simp [setElem], rfl⟩
      · exact ⟨obj, by simp [setElem, hke, hk], rfl⟩

theorem dupVals_preserves_payload (h : Heap) (vs : List Val) (k : ObjId) (obj : ElemObj) (hk : h.elems k = some obj) :
    ∃ obj', (dupVals h vs).elems k = some obj' ∧ obj'.payload = obj.payload := by
  induction vs generalizing h obj with
  | nil => exact ⟨obj, hk, rfl⟩
  | cons v vs ih =>
      simp only [dupVals]; cases v with
      | sentinel => exact ih h obj hk
      | ptr e =>
          rcases dupElem_preserves_payload h e k obj hk with ⟨obj1, h1, hp1⟩
          rcases ih (dupElem h e) obj1 h1 with ⟨obj2, h2, hp2⟩
          exact ⟨obj2, h2, hp2.trans hp1⟩

/-! ### Pillar 1 & Pillar 2: Linear Take/Put RC==1 & Non-Aliasing Safety -/

theorem s1ArrTakeSlot_preserves_rc1 (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrce : obj.rc = 1) :
    ∃ h1, s1ArrTakeSlot h cs c = some (e, h1) ∧ h1.elems e = some obj ∧ obj.rc = 1 ∧ h1.cowCopies = h.cowCopies ∧
      (∀ k, k ≠ cs → h1.outers k = h.outers k) ∧ h1.outers cs = some { o with slots := listSet o.slots c .sentinel } := by
  refine ⟨setOuter h cs (some { o with slots := listSet o.slots c .sentinel }), ?_, he, hrce, rfl, ?_, ?_⟩
  · simp [s1ArrTakeSlot, ho, hrco, hslot]
  · intro k hk; simp [setOuter, hk]
  · simp [setOuter]

theorem nonAliasing_sentinel_unobservable (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj)
    (fn : MethodFn) (args : List Val) (p : Payload)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (hna : NonAliasing cs fn args) :
    ∀ h1, s1ArrTakeSlot h cs c = some (e, h1) → fn p args h1.outers = fn p args h.outers := by
  intro h1 htake; simp [s1ArrTakeSlot, ho, hrco, hslot] at htake; rcases htake with ⟨_, rfl⟩
  exact hna.2 _ _ (fun k hk => by simp [setOuter, hk]) p

theorem linear_take_put_rc1_zero_cow (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (fn : MethodFn) (args : List Val) (p' : Payload)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrce : obj.rc = 1) (hna : NonAliasing cs fn args)
    (hfn : fn obj.payload args h.outers = .ok p') :
    ∃ h3, autoSwapOutExec h cs c fn args = some (cs, none, h3) ∧ h3.cowCopies = h.cowCopies ∧
      h3.elems e = some { rc := 1, payload := p' } ∧ readSlotPayload h3 cs c = some p' ∧
      (match obj.payload with | .flatArr _ => h3.inPlaceFlatMut = h.inPlaceFlatMut + 1 | .boxedStruct _ _ => h3.fipReuses = h.fipReuses + 1) := by
  have hlt : c < o.slots.length := listGet?_lt_length o.slots c (.ptr e) hslot
  let h1 := setOuter h cs (some { o with slots := listSet o.slots c .sentinel })
  have htake : s1ArrTakeSlot h cs c = some (e, h1) := by simp [s1ArrTakeSlot, ho, hrco, hslot, h1]
  have h1e : h1.elems e = some obj := he
  have hobs : fn obj.payload args h1.outers = .ok p' := by
    rw [nonAliasing_sentinel_unobservable h cs e c o fn args obj.payload ho hrco hslot hna h1 htake]; exact hfn
  cases hp : obj.payload with
  | flatArr xs =>
      rw [hp] at hobs
      let h2 := { setElem h1 e (some { rc := 1, payload := p' }) with inPlaceFlatMut := h1.inPlaceFlatMut + 1 }
      have hexec : execMethod h1 e fn args = some (e, none, h2) := by
        simp only [execMethod, h1e, hp, hobs, hrce, ↓reduceIte, h2]; rfl
      let h3 := setOuter h2 cs (some { o with slots := listSet (listSet o.slots c .sentinel) c (.ptr e) })
      have hput : s1ArrPutSlot h2 cs c (.ptr e) = some h3 := by
        simp [s1ArrPutSlot, h2, h1, setOuter, setElem, hrco, listSet_length, hlt, h3]
      exact ⟨h3, by simp [autoSwapOutExec, htake, hexec, hput], rfl, by simp [h3, h2, setOuter, setElem],
             by simp [readSlotPayload, h3, h2, setOuter, setElem, listSet_listSet_same, listGet?_listSet_eq _ _ _ hlt], rfl⟩
  | boxedStruct tag fields =>
      rw [hp] at hobs
      let h2 := { setElem h1 e (some { rc := 1, payload := p' }) with fipReuses := h1.fipReuses + 1 }
      have hexec : execMethod h1 e fn args = some (e, none, h2) := by
        simp only [execMethod, h1e, hp, hobs, hrce, ↓reduceIte, h2]; rfl
      let h3 := setOuter h2 cs (some { o with slots := listSet (listSet o.slots c .sentinel) c (.ptr e) })
      have hput : s1ArrPutSlot h2 cs c (.ptr e) = some h3 := by
        simp [s1ArrPutSlot, h2, h1, setOuter, setElem, hrco, listSet_length, hlt, h3]
      exact ⟨h3, by simp [autoSwapOutExec, htake, hexec, hput], rfl, by simp [h3, h2, setOuter, setElem],
             by simp [readSlotPayload, h3, h2, setOuter, setElem, listSet_listSet_same, listGet?_listSet_eq _ _ _ hlt], rfl⟩

/-! ### Pillar 3: Fail-Safe Abort & Error Restitution -/

theorem dropVals_skip_not_mem (h : Heap) (vs : List Val) (e : ObjId) (hnot : Val.ptr e ∉ vs) :
    (dropVals h vs).elems e = h.elems e := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.mem_cons, not_or] at hnot; simp only [dropVals]; rw [ih (dropVal h v) hnot.2]
      cases v with
      | sentinel => rfl
      | ptr e' =>
          have hne : e ≠ e' := fun hEq => hnot.1 (congrArg Val.ptr hEq)
          simp only [dropVal, dropElem]; cases h.elems e' with | none => rfl | some obj => by_cases hle : obj.rc ≤ 1 <;> simp [hle, setElem, hne]

theorem abort_drop_outer_sentinel_never_double_frees (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (huniq : ∀ j, j ≠ c → listGet? o.slots j ≠ some (.ptr e)) :
    ∀ h1, s1ArrTakeSlot h cs c = some (e, h1) → (dropOuter h1 cs).outers cs = none ∧ (dropOuter h1 cs).elems e = some obj := by
  intro h1 htake; simp [s1ArrTakeSlot, ho, hrco, hslot] at htake; rcases htake with ⟨_, rfl⟩
  have hnotmem : Val.ptr e ∉ listSet o.slots c .sentinel :=
    listSet_not_mem_other o.slots c .sentinel (.ptr e) (fun h => by cases h) huniq
  exact ⟨by simp [dropOuter, setOuter, dropVals_outers_eq],
         by simp only [dropOuter, setOuter, ↓reduceIte, Nat.le_refl]; rw [dropVals_skip_not_mem _ _ e hnotmem]; exact he⟩

theorem abort_drop_outer_then_elem_rc_balance (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrce : obj.rc = 1) (huniq : ∀ j, j ≠ c → listGet? o.slots j ≠ some (.ptr e)) :
    ∀ h1, s1ArrTakeSlot h cs c = some (e, h1) →
      let hFinal := dropElem (dropOuter h1 cs) e
      hFinal.outers cs = none ∧ hFinal.elems e = none ∧ liveObjects [cs] [e] hFinal = 0 := by
  intro h1 htake
  rcases abort_drop_outer_sentinel_never_double_frees h cs e c o obj ho hrco hslot he huniq h1 htake with ⟨hout, helm⟩
  dsimp only
  exact ⟨by simp [dropElem, helm, hrce, setElem, hout], by simp [dropElem, helm, hrce, setElem],
         by simp [liveObjects, dropElem, helm, hrce, setElem, hout]⟩

theorem error_restitution_exact_state (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (fn : MethodFn) (args : List Val) (code : Nat)
    (ho : h.outers cs = some o) (hrco : o.rc = 1) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hna : NonAliasing cs fn args) (herr : fn obj.payload args h.outers = .err code) :
    autoSwapOutExec h cs c fn args = some (cs, some code, h) := by
  have hlt : c < o.slots.length := listGet?_lt_length o.slots c (.ptr e) hslot
  let h1 := setOuter h cs (some { o with slots := listSet o.slots c .sentinel })
  have htake : s1ArrTakeSlot h cs c = some (e, h1) := by simp [s1ArrTakeSlot, ho, hrco, hslot, h1]
  have h1e : h1.elems e = some obj := he
  have hobs : fn obj.payload args h1.outers = .err code := by
    rw [nonAliasing_sentinel_unobservable h cs e c o fn args obj.payload ho hrco hslot hna h1 htake]; exact herr
  have hexec : execMethod h1 e fn args = some (e, some code, h1) := by simp only [execMethod, h1e, hobs]
  have hput : s1ArrPutSlot h1 cs c (.ptr e) = some h := by
    have h1o : h1.outers cs = some { o with slots := listSet o.slots c .sentinel } := by simp [h1, setOuter]
    simp only [s1ArrPutSlot, h1o, hrco, listSet_length, hlt, and_self, ↓reduceIte, Option.some.injEq]
    rw [listSet_listSet_same, listSet_get_same o.slots c (.ptr e) hslot]
    have hEq : ({ rc := 1, slots := o.slots } : OuterObj) = o := by cases o; simp at hrco; subst hrco; rfl
    rw [hEq, setOuter_setOuter_same]
    exact setOuter_self_same h cs (some o) ho
  simp [autoSwapOutExec, htake, hexec, hput]

/-! ### Pillar 4: Shared Fallback (`rc(cs) >= 2` or `rc(e) >= 2`) -/

theorem shared_fallback_dispatches_on_shared (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (fn : MethodFn) (args : List Val)
    (ho : h.outers cs = some o) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hshared : o.rc ≥ 2 ∨ obj.rc ≥ 2) :
    autoSwapOutDispatch h cs c fn args = sharedFallbackExec h cs c fn args := by
  have hnot1 : ¬ (o.rc = 1 ∧ obj.rc = 1) := by intro ⟨h1, h2⟩; rcases hshared with hge | hge <;> omega
  simp [autoSwapOutDispatch, ho, hslot, he, hnot1]

theorem shared_fallback_err_preserves_state (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (fn : MethodFn) (args : List Val) (code : Nat)
    (ho : h.outers cs = some o) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrcpos : obj.rc ≥ 1) (herr : fn obj.payload args h.outers = .err code) :
    sharedFallbackExec h cs c fn args = some (cs, some code, h) := by
  have h1e : (dupElem h e).elems e = some { obj with rc := obj.rc + 1 } := by simp [dupElem, he, setElem]
  have h1o : (dupElem h e).outers = h.outers := by simp [dupElem, he, setElem]
  have hexec : execMethod (dupElem h e) e fn args = some (e, some code, dupElem h e) := by simp [execMethod, h1e, h1o, herr]
  have hnotle : ¬ (obj.rc + 1 ≤ 1) := by omega
  have hdrop : dropElem (dupElem h e) e = h := by
    simp only [dropElem, h1e, hnotle, ↓reduceIte, Nat.add_sub_cancel]; simp only [dupElem, he]
    rw [setElem_setElem_same]; exact setElem_self_same h e (some obj) he
  simp [sharedFallbackExec, ho, hslot, hexec, hdrop]

theorem shared_fallback_ok_semantic_equiv (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (fn : MethodFn) (args : List Val) (p' : Payload)
    (ho : h.outers cs = some o) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrcpos : obj.rc ≥ 1) (hfresh : h.nextFresh ≠ e)
    (hfn : fn obj.payload args h.outers = .ok p') :
    ∃ cs' h3, sharedFallbackExec h cs c fn args = some (cs', none, h3) ∧ readSlotPayload h3 cs' c = some p' := by
  have hlt : c < o.slots.length := listGet?_lt_length o.slots c (.ptr e) hslot
  let h1 := dupElem h e
  have h1e : h1.elems e = some { obj with rc := obj.rc + 1 } := by simp [h1, dupElem, he, setElem]
  have h1o : h1.outers = h.outers := by simp [h1, dupElem, he, setElem]
  have hne0 : obj.rc ≠ 0 := by omega
  let h1a := setElem h1 e (some { obj with rc := obj.rc })
  let e' := h1a.nextFresh
  have hee' : e' ≠ e := by simpa [e', h1a, h1, dupElem, he, setElem] using hfresh
  let h2 := { setElem h1a e' (some { rc := 1, payload := p' }) with cowCopies := h1a.cowCopies + 1, nextFresh := e' + 1 }
  have hexec : execMethod h1 e fn args = some (e', none, h2) := by
    simp [execMethod, h1e, h1o, hfn, hne0, h1a, e', h2]
  have h2o : h2.outers cs = some o := by simp [h2, h1a, setElem, h1o, ho]
  have h2e' : h2.elems e' = some { rc := 1, payload := p' } := by simp [h2, setElem]
  by_cases horc : o.rc = 1
  · let h2d := dropVal h2 (.ptr e)
    let h3 := setOuter h2d cs (some { o with slots := listSet o.slots c (.ptr e') })
    have hset : s1ArrSetCheckedRc h2 cs c (.ptr e') = some (cs, h3) := by simp [s1ArrSetCheckedRc, h2o, hslot, horc, h2d, h3]
    have h2de' : h2d.elems e' = some { rc := 1, payload := p' } := by
      simp only [h2d, dropVal, dropElem]; cases h2.elems e with
      | none => exact h2e'
      | some ob => by_cases hle : ob.rc ≤ 1 <;> simp [hle, setElem, hee', h2e']
    exact ⟨cs, h3, by simp [sharedFallbackExec, ho, hslot, h1, hexec, hset],
           by simp [readSlotPayload, h3, setOuter, listGet?_listSet_eq _ _ _ hlt, h2de']⟩
  · let h2a := setOuter h2 cs (some { o with rc := o.rc - 1 })
    let h2b := dupVals h2a (listSet o.slots c .sentinel)
    let cs' := h2b.nextFresh
    let h3 := { setOuter h2b cs' (some { rc := 1, slots := listSet o.slots c (.ptr e') }) with
                cowCopies := h2b.cowCopies + 1, nextFresh := cs' + 1 }
    have hset : s1ArrSetCheckedRc h2 cs c (.ptr e') = some (cs', h3) := by
      simp [s1ArrSetCheckedRc, h2o, hslot, horc, h2a, h2b, cs', h3]
    rcases dupVals_preserves_payload h2a (listSet o.slots c .sentinel) e'
      { rc := 1, payload := p' } (by simpa [h2a, setOuter] using h2e') with ⟨ob, hob, hpay⟩
    refine ⟨cs', h3, by simp [sharedFallbackExec, ho, hslot, h1, hexec, hset], ?_⟩
    dsimp only [readSlotPayload, h3, setOuter]
    simp [listGet?_listSet_eq _ _ _ hlt, h2b, hob, hpay]

/-! ### Unified Master Soundness Theorem & Concrete Witnesses -/

theorem w107_auto_swap_out_master_soundness (h : Heap) (cs e : ObjId) (c : Nat) (o : OuterObj) (obj : ElemObj)
    (fn : MethodFn) (args : List Val)
    (ho : h.outers cs = some o) (hslot : listGet? o.slots c = some (.ptr e))
    (he : h.elems e = some obj) (hrcpos : obj.rc ≥ 1) (hfresh : h.nextFresh ≠ e) (hna : NonAliasing cs fn args) :
    match fn obj.payload args h.outers with
    | .ok p' => ∃ cs' h3, autoSwapOutDispatch h cs c fn args = some (cs', none, h3) ∧
                  readSlotPayload h3 cs' c = some p' ∧ (o.rc = 1 → obj.rc = 1 → h3.cowCopies = h.cowCopies)
    | .err code => autoSwapOutDispatch h cs c fn args = some (cs, some code, h) := by
  cases hfn : fn obj.payload args h.outers with
  | ok p' =>
      by_cases hfast : o.rc = 1 ∧ obj.rc = 1
      · rcases hfast with ⟨hrco, hrce⟩
        rcases linear_take_put_rc1_zero_cow h cs e c o obj fn args p' ho hrco hslot he hrce hna hfn with ⟨h3, hexec, hcow, _, hread, _⟩
        exact ⟨cs, h3, by simp [autoSwapOutDispatch, ho, hslot, he, hrco, hrce, hexec], hread, fun _ _ => hcow⟩
      · rcases shared_fallback_ok_semantic_equiv h cs e c o obj fn args p' ho hslot he hrcpos hfresh hfn with ⟨cs', h3, hexec, hread⟩
        exact ⟨cs', h3, by simp [autoSwapOutDispatch, ho, hslot, he, hfast, hexec], hread, fun h1 h2 => absurd ⟨h1, h2⟩ hfast⟩
  | err code =>
      by_cases hfast : o.rc = 1 ∧ obj.rc = 1
      · rcases hfast with ⟨hrco, hrce⟩
        have herr := error_restitution_exact_state h cs e c o obj fn args code ho hrco hslot he hna hfn
        simp [autoSwapOutDispatch, ho, hslot, he, hrco, hrce, herr]
      · have herr := shared_fallback_err_preserves_state h cs e c o obj fn args code ho hslot he hrcpos hfn
        simp [autoSwapOutDispatch, ho, hslot, he, hfast, herr]

def witnessFlatHeap : Heap :=
  { outers := fun k => if k = 1 then some { rc := 1, slots := [.ptr 10] } else none
    elems := fun k => if k = 10 then some { rc := 1, payload := .flatArr [1, 2, 3] } else none
    cowCopies := 0, fipReuses := 0, inPlaceFlatMut := 0, nextFresh := 100 }

def witnessStructHeap : Heap :=
  { outers := fun k => if k = 1 then some { rc := 1, slots := [.ptr 20] } else none
    elems := fun k => if k = 20 then some { rc := 1, payload := .boxedStruct 7 [10, 20] } else none
    cowCopies := 0, fipReuses := 0, inPlaceFlatMut := 0, nextFresh := 100 }

def witnessPushFn : MethodFn
  | .flatArr xs, _, _ => .ok (.flatArr (xs ++ [4]))
  | .boxedStruct t fs, _, _ => .ok (.boxedStruct t (fs.map (· + 1)))

theorem witness_flat_arr_rc1_zero_cow :
    match autoSwapOutDispatch witnessFlatHeap 1 0 witnessPushFn [] with
    | some (cs', none, h3) =>
        cs' = 1 ∧ h3.cowCopies = 0 ∧ h3.inPlaceFlatMut = 1 ∧ readSlotPayload h3 1 0 = some (.flatArr [1, 2, 3, 4])
    | _ => False := by
  simp [autoSwapOutDispatch, witnessFlatHeap, witnessPushFn, autoSwapOutExec, s1ArrTakeSlot, s1ArrPutSlot,
        execMethod, readSlotPayload, setOuter, setElem, listGet?, listSet]

theorem witness_boxed_struct_rc1_fip_reuse :
    match autoSwapOutDispatch witnessStructHeap 1 0 witnessPushFn [] with
    | some (cs', none, h3) =>
        cs' = 1 ∧ h3.cowCopies = 0 ∧ h3.fipReuses = 1 ∧ readSlotPayload h3 1 0 = some (.boxedStruct 7 [11, 21])
    | _ => False := by
  simp [autoSwapOutDispatch, witnessStructHeap, witnessPushFn, autoSwapOutExec, s1ArrTakeSlot, s1ArrPutSlot,
        execMethod, readSlotPayload, setOuter, setElem, listGet?, listSet]

end W107AutoSwapOutRc1Sound
