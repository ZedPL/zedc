/-
  Beyond-Perceus Wave 57 — Static Uniqueness Elimination Under Zero Value Aliasing
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusStaticUniqueElimSound.lean

  Zero-trust, pure Lean 4.36 formalization proving soundness of Beyond-Perceus
  static uniqueness elimination under Zed's zero-aliasing SSA value graph:
    1. Static ownership/uniqueness lattice (`Unique < Shared`) with join/meet laws.
    2. Zero-aliasing SSA value graph, finite live-reference counting, and abstract
       uniqueness transfer (`analyzeOp`, `analyzeProg`).
    3. Baseline Perceus RC semantics (`stepPerceus`, `execPerceus`) vs. Beyond-Perceus
       lowering (`elideUniqueDups`, `lowerOp`, `lowerProg`) that elides `dup`+`drop`
       pairs into `move`, lowers `Unique` updates to direct in-place mutation without
       `rc == 1` branch checks, and lowers `Unique` drops to direct unconditional free.
    4. Preservation, progress, termination, exact heap/env equivalence, zero
       use-after-free, zero leaks, non-interference, and negative-control counterexamples.
-/

namespace ZedVerify.BeyondPerceusStaticUniqueElimSound

/-! ## Section 1: Static Ownership / Uniqueness Lattice (`Unique < Shared`) -/

inductive Uniq where | unique | shared deriving DecidableEq, Repr

namespace Uniq
def le : Uniq → Uniq → Prop | .unique, _ => True | .shared, .shared => True | .shared, .unique => False
def lt (a b : Uniq) : Prop := le a b ∧ a ≠ b
def join : Uniq → Uniq → Uniq | .unique, .unique => .unique | _, _ => .shared
def meet : Uniq → Uniq → Uniq | .shared, .shared => .shared | _, _ => .unique

theorem le_refl (a : Uniq) : le a a := by cases a <;> trivial
theorem le_antisymm {a b : Uniq} (hab : le a b) (hba : le b a) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba
theorem le_trans {a b c : Uniq} (hab : le a b) (hbc : le b c) : le a c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim hab | exact False.elim hbc
theorem unique_lt_shared : lt .unique .shared := ⟨trivial, fun h => by cases h⟩
theorem join_comm (a b : Uniq) : join a b = join b a := by cases a <;> cases b <;> rfl
theorem join_assoc (a b c : Uniq) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem join_ub_left (a b : Uniq) : le a (join a b) := by cases a <;> cases b <;> trivial
theorem join_ub_right (a b : Uniq) : le b (join a b) := by cases a <;> cases b <;> trivial
theorem join_lub {a b c : Uniq} (hac : le a c) (hbc : le b c) : le (join a b) c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim hac | exact False.elim hbc
theorem join_mono {a1 a2 b1 b2 : Uniq} (ha : le a1 a2) (hb : le b1 b2) : le (join a1 b1) (join a2 b2) :=
  join_lub (le_trans ha (join_ub_left a2 b2)) (le_trans hb (join_ub_right a2 b2))
theorem join_eq_unique_iff {a b : Uniq} : join a b = .unique ↔ a = .unique ∧ b = .unique := by
  cases a <;> cases b <;> simp [join]
end Uniq

/-! ## Section 2: Zero-Aliasing SSA Value Graph, Heap Model, and Abstract Analysis -/

abbrev ValId := Nat
abbrev Addr := Nat
abbrev Payload := Nat
abbrev REnv := ValId → Option Addr
abbrev UEnv := ValId → Option Uniq

structure Cell where
  rc : Nat
  payload : Payload
  alive : Bool
  deriving DecidableEq, Repr

structure Heap where
  nextAddr : Addr
  cells : Addr → Option Cell

structure State where
  heap : Heap
  env : REnv

def envSet {α : Type} (f : ValId → Option α) (x : ValId) (v : Option α) : ValId → Option α :=
  fun y => if y == x then v else f y
def cellSet (cells : Addr → Option Cell) (a : Addr) (c : Option Cell) : Addr → Option Cell :=
  fun b => if b == a then c else cells b

@[simp] theorem envSet_same {α : Type} (f : ValId → Option α) (x : ValId) (v : Option α) :
    envSet f x v x = v := by simp [envSet]
theorem envSet_other {α : Type} (f : ValId → Option α) {x y : ValId} (h : y ≠ x) (v : Option α) :
    envSet f x v y = f y := by simp [envSet, beq_false_of_ne h]
@[simp] theorem cellSet_same (cells : Addr → Option Cell) (a : Addr) (c : Option Cell) :
    cellSet cells a c a = c := by simp [cellSet]
theorem cellSet_other (cells : Addr → Option Cell) {a b : Addr} (h : b ≠ a) (c : Option Cell) :
    cellSet cells a c b = cells b := by simp [cellSet, beq_false_of_ne h]

inductive SsaOp where
  | alloc (dst : ValId) (v : Payload)
  | dup (src dst : ValId)
  | move (src dst : ValId)
  | update (src dst : ValId) (fn : Payload → Payload)
  | drop (v : ValId)
  | selectPhi (cond : Bool) (lhs rhs dst : ValId)

inductive LoweredOp where
  | lAlloc (dst : ValId) (v : Payload)
  | lDup (src dst : ValId)
  | lMove (src dst : ValId)
  | lCowUpdate (src dst : ValId) (fn : Payload → Payload)
  | lInPlaceUpdate (src dst : ValId) (fn : Payload → Payload)
  | lDropRc (v : ValId)
  | lFreeDirect (v : ValId)
  | lSelectPhi (cond : Bool) (lhs rhs dst : ValId)

def analyzeOp (uenv : UEnv) : SsaOp → UEnv
  | .alloc dst _ => envSet uenv dst (some .unique)
  | .dup src dst => envSet (envSet uenv src (some .shared)) dst (some .shared)
  | .move src dst => envSet (envSet uenv src none) dst (uenv src)
  | .update src dst _ => envSet (envSet uenv src none) dst (some .unique)
  | .drop v => envSet uenv v none
  | .selectPhi _ lhs rhs dst =>
      let u := match uenv lhs, uenv rhs with
        | some ul, some ur => some (Uniq.join ul ur) | _, _ => some .shared
      envSet (envSet (envSet uenv lhs none) rhs none) dst u

def analyzeProg (uenv : UEnv) : List SsaOp → UEnv
  | [] => uenv | op :: ops => analyzeProg (analyzeOp uenv op) ops

def UEnvLe (u1 u2 : UEnv) : Prop :=
  ∀ v, match u1 v, u2 v with | none, none => True | some a, some b => Uniq.le a b | _, _ => False

theorem uEnvLe_refl (u : UEnv) : UEnvLe u u := fun v => by
  cases u v with | none => trivial | some a => exact Uniq.le_refl a

theorem uEnvLe_trans {u1 u2 u3 : UEnv} (h12 : UEnvLe u1 u2) (h23 : UEnvLe u2 u3) : UEnvLe u1 u3 := by
  intro v; have h1 := h12 v; have h2 := h23 v
  cases hu1 : u1 v <;> cases hu2 : u2 v <;> cases hu3 : u3 v <;> simp only [hu1, hu2, hu3] at h1 h2 ⊢
  all_goals first | trivial | exact False.elim h1 | exact False.elim h2 | exact Uniq.le_trans h1 h2

def ValidOp (dom : List ValId) (uenv : UEnv) : SsaOp → Prop
  | .alloc dst _ => dst ∈ dom ∧ uenv dst = none
  | .dup src dst | .move src dst | .update src dst _ =>
      src ∈ dom ∧ dst ∈ dom ∧ uenv src ≠ none ∧ uenv dst = none
  | .drop v => v ∈ dom ∧ uenv v ≠ none
  | .selectPhi _ lhs rhs dst =>
      lhs ∈ dom ∧ rhs ∈ dom ∧ dst ∈ dom ∧ lhs ≠ rhs ∧
      uenv lhs ≠ none ∧ uenv rhs ≠ none ∧ uenv dst = none

def ValidProg (dom : List ValId) : UEnv → List SsaOp → Prop
  | _, [] => True | uenv, op :: ops => ValidOp dom uenv op ∧ ValidProg dom (analyzeOp uenv op) ops

theorem analyzeOp_mono {u1 u2 : UEnv} (hle : UEnvLe u1 u2) (op : SsaOp) :
    UEnvLe (analyzeOp u1 op) (analyzeOp u2 op) := by
  intro v; cases op with
  | alloc dst _ => if h : v = dst then subst h; simp [analyzeOp, Uniq.le_refl] else simp only [analyzeOp, envSet_other _ h]; exact hle v
  | dup src dst =>
      if hd : v = dst then subst hd; simp [analyzeOp, Uniq.le_refl]
      else if hs : v = src then subst hs; simp [analyzeOp, envSet_other _ hd, Uniq.le_refl]
      else simp only [analyzeOp, envSet_other _ hd, envSet_other _ hs]; exact hle v
  | move src dst =>
      if hd : v = dst then subst hd; simp only [analyzeOp, envSet_same]; exact hle src
      else if hs : v = src then subst hs; simp [analyzeOp, envSet_other _ hd]
      else simp only [analyzeOp, envSet_other _ hd, envSet_other _ hs]; exact hle v
  | update src dst _ =>
      if hd : v = dst then subst hd; simp [analyzeOp, Uniq.le_refl]
      else if hs : v = src then subst hs; simp [analyzeOp, envSet_other _ hd]
      else simp only [analyzeOp, envSet_other _ hd, envSet_other _ hs]; exact hle v
  | drop x => if hx : v = x then subst hx; simp [analyzeOp] else simp only [analyzeOp, envSet_other _ hx]; exact hle v
  | selectPhi _ lhs rhs dst =>
      if hd : v = dst then
        subst hd; simp only [analyzeOp, envSet_same]; have hl := hle lhs; have hr := hle rhs
        cases h1l : u1 lhs <;> cases h2l : u2 lhs <;> cases h1r : u1 rhs <;> cases h2r : u2 rhs <;>
          simp only [h1l, h2l, h1r, h2r] at hl hr ⊢
        all_goals first | exact False.elim hl | exact False.elim hr | exact Uniq.le_refl _ | exact Uniq.join_mono hl hr
      else if hr : v = rhs then subst hr; simp [analyzeOp, envSet_other _ hd]
      else if hl : v = lhs then subst hl; simp [analyzeOp, envSet_other _ hd, envSet_other _ hr]
      else simp only [analyzeOp, envSet_other _ hd, envSet_other _ hr, envSet_other _ hl]; exact hle v

/-! ## Section 3: Perceus Semantics and Beyond-Perceus Static Uniqueness Lowering -/

def heapAlloc (h : Heap) (v : Payload) : Addr × Heap :=
  (h.nextAddr, { nextAddr := h.nextAddr + 1
                 cells := cellSet h.cells h.nextAddr (some { rc := 1, payload := v, alive := true }) })

def heapIncRc (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | some c => if c.alive then some { h with cells := cellSet h.cells a (some { c with rc := c.rc + 1 }) } else none
  | none => none

def heapDecRc (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | some c =>
      if c.alive then
        if c.rc == 1 then some { h with cells := cellSet h.cells a (some { c with rc := 0, alive := false }) }
        else if c.rc > 1 then some { h with cells := cellSet h.cells a (some { c with rc := c.rc - 1 }) }
        else none
      else none
  | none => none

def heapFreeDirect (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | some c => if c.alive then some { h with cells := cellSet h.cells a (some { c with rc := 0, alive := false }) } else none
  | none => none

def heapWriteInPlace (h : Heap) (a : Addr) (fn : Payload → Payload) : Option Heap :=
  match h.cells a with
  | some c => if c.alive then some { h with cells := cellSet h.cells a (some { c with payload := fn c.payload }) } else none
  | none => none

def stepPerceus (st : State) : SsaOp → Option State
  | .alloc dst v => let (a, h') := heapAlloc st.heap v; some { heap := h', env := envSet st.env dst (some a) }
  | .dup src dst => match st.env src with
      | some a => (heapIncRc st.heap a).map fun h' => { heap := h', env := envSet st.env dst (some a) }
      | none => none
  | .move src dst => (st.env src).map fun a => { heap := st.heap, env := envSet (envSet st.env src none) dst (some a) }
  | .update src dst fn => match st.env src with
      | some a => match st.heap.cells a with
          | some c =>
              if c.alive then
                if c.rc == 1 then
                  some { heap := { st.heap with cells := cellSet st.heap.cells a (some { c with payload := fn c.payload }) }
                         env := envSet (envSet st.env src none) dst (some a) }
                else
                  (heapDecRc st.heap a).map fun h1 =>
                    let (aNew, h2) := heapAlloc h1 (fn c.payload)
                    { heap := h2, env := envSet (envSet st.env src none) dst (some aNew) }
              else none
          | none => none
      | none => none
  | .drop v => match st.env v with
      | some a => (heapDecRc st.heap a).map fun h' => { heap := h', env := envSet st.env v none }
      | none => none
  | .selectPhi cond lhs rhs dst =>
      let keep := if cond then lhs else rhs; let dropV := if cond then rhs else lhs
      match st.env keep, st.env dropV with
      | some ak, some ad => (heapDecRc st.heap ad).map fun h' =>
            { heap := h', env := envSet (envSet (envSet st.env dropV none) keep none) dst (some ak) }
      | _, _ => none

def execPerceus (st : State) : List SsaOp → Option State
  | [] => some st | op :: ops => match stepPerceus st op with | some st' => execPerceus st' ops | none => none

def stepLowered (st : State) : LoweredOp → Option State
  | .lAlloc dst v => stepPerceus st (.alloc dst v)
  | .lDup src dst => stepPerceus st (.dup src dst)
  | .lMove src dst => stepPerceus st (.move src dst)
  | .lCowUpdate src dst fn => stepPerceus st (.update src dst fn)
  | .lInPlaceUpdate src dst fn => match st.env src with
      | some a => (heapWriteInPlace st.heap a fn).map fun h' =>
          { heap := h', env := envSet (envSet st.env src none) dst (some a) }
      | none => none
  | .lDropRc v => stepPerceus st (.drop v)
  | .lFreeDirect v => match st.env v with
      | some a => (heapFreeDirect st.heap a).map fun h' => { heap := h', env := envSet st.env v none }
      | none => none
  | .lSelectPhi cond lhs rhs dst => stepPerceus st (.selectPhi cond lhs rhs dst)

def execLowered (st : State) : List LoweredOp → Option State
  | [] => some st | op :: ops => match stepLowered st op with | some st' => execLowered st' ops | none => none

def lowerOp (uenv : UEnv) : SsaOp → LoweredOp
  | .alloc dst v => .lAlloc dst v
  | .dup src dst => .lDup src dst
  | .move src dst => .lMove src dst
  | .update src dst fn => match uenv src with | some .unique => .lInPlaceUpdate src dst fn | _ => .lCowUpdate src dst fn
  | .drop v => match uenv v with | some .unique => .lFreeDirect v | _ => .lDropRc v
  | .selectPhi cond lhs rhs dst => .lSelectPhi cond lhs rhs dst

def elideUniqueDups (uenv : UEnv) : List SsaOp → List SsaOp
  | [] => []
  | .dup src dst :: .drop v :: tail =>
      if v == src && uenv src == some .unique then
        SsaOp.move src dst :: elideUniqueDups (analyzeOp uenv (.move src dst)) tail
      else
        SsaOp.dup src dst :: elideUniqueDups (analyzeOp uenv (.dup src dst)) (.drop v :: tail)
  | op :: rest => op :: elideUniqueDups (analyzeOp uenv op) rest
termination_by prog => prog.length

def lowerOps (uenv : UEnv) : List SsaOp → List LoweredOp
  | [] => [] | op :: rest => lowerOp uenv op :: lowerOps (analyzeOp uenv op) rest

def lowerProg (uenv : UEnv) (prog : List SsaOp) : List LoweredOp :=
  lowerOps uenv (elideUniqueDups uenv prog)

/-! ## Section 4: Finite Reference-Count Accounting, Zero Aliasing, Safety, and Leaks -/

def liveRefCount (dom : List ValId) (env : REnv) (a : Addr) : Nat :=
  (dom.filter (fun v => env v == some a)).length

def NoUAF (st : State) : Prop :=
  ∀ v a, st.env v = some a → ∃ c, st.heap.cells a = some c ∧ c.alive = true ∧ c.rc > 0
def NoLeak (dom : List ValId) (st : State) : Prop :=
  ∀ a c, st.heap.cells a = some c → c.alive = true → ∃ v, v ∈ dom ∧ st.env v = some a
def AllFreed (h : Heap) : Prop :=
  ∀ a c, h.cells a = some c → c.alive = false ∧ c.rc = 0

structure WellFormed (dom : List ValId) (st : State) (uenv : UEnv) : Prop where
  domNodup : dom.Nodup
  envInDom : ∀ v, st.env v ≠ none → v ∈ dom
  domAgree : ∀ v, st.env v = none ↔ uenv v = none
  freshAbove : ∀ a, a ≥ st.heap.nextAddr → st.heap.cells a = none
  rcExact : ∀ a c, st.heap.cells a = some c → c.rc = liveRefCount dom st.env a ∧ (c.alive = true ↔ c.rc > 0)
  liveCellExists : ∀ v a, st.env v = some a → a < st.heap.nextAddr ∧ ∃ c, st.heap.cells a = some c
  uniqSound : ∀ v a, uenv v = some .unique → st.env v = some a → liveRefCount dom st.env a = 1

theorem filter_length_eq_zero_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length = 0 ↔ ∀ x ∈ xs, p x = false
  | [] => by simp
  | x :: xs => by
      cases hp : p x with
      | true =>
          simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, Nat.add_one_ne_zero, false_iff]
          intro hall; have hx := hall x (List.mem_cons_self ..); rw [hp] at hx; cases hx
      | false =>
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, filter_length_eq_zero_iff]
          exact ⟨fun h y hy => (List.mem_cons.mp hy).elim (fun h1 => h1 ▸ hp) (h y), fun h y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem liveRefCount_eq_zero_iff (dom : List ValId) (env : REnv) (a : Addr) :
    liveRefCount dom env a = 0 ↔ ∀ v ∈ dom, env v ≠ some a := by
  unfold liveRefCount; rw [filter_length_eq_zero_iff]
  refine ⟨fun h v hv heq => by have hf := h v hv; rw [heq] at hf; simp at hf, fun h v hv => ?_⟩
  cases heq : env v with
  | none => rfl | some b => exact beq_false_of_ne (fun hs => h v hv (by rw [heq, Option.some.inj hs]))

theorem liveRefCount_pos_of_mem {dom : List ValId} {env : REnv} {v : ValId} {a : Addr}
    (hv : v ∈ dom) (heq : env v = some a) : liveRefCount dom env a ≥ 1 := by
  cases h : liveRefCount dom env a with
  | zero => exact False.elim ((liveRefCount_eq_zero_iff dom env a).mp h v hv heq)
  | succ n => exact Nat.succ_le_succ (Nat.zero_le n)

theorem liveRefCount_pos_exists {dom : List ValId} {env : REnv} {a : Addr}
    (hpos : liveRefCount dom env a > 0) : ∃ v, v ∈ dom ∧ env v = some a := by
  unfold liveRefCount at hpos
  have hne : dom.filter (fun v => env v == some a) ≠ [] := fun hemp => by rw [hemp] at hpos; cases hpos
  rcases List.exists_mem_of_ne_nil _ hne with ⟨v, hv⟩; rw [List.mem_filter] at hv; exact ⟨v, hv.1, beq_iff_eq.mp hv.2⟩

theorem filter_length_eq_one_unique {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).length = 1 →
      ∀ x y, x ∈ xs → y ∈ xs → p x = true → p y = true → x = y
  | [], _, _, _, _, hx, _, _, _ => by cases hx
  | z :: zs, hnd, hlen, x, y, hx, hy, hpx, hpy => by
      have ⟨_, hndz⟩ := List.nodup_cons.mp hnd
      cases hpz : p z with
      | true =>
          simp only [List.filter_cons, hpz, ↓reduceIte, List.length_cons] at hlen
          have hall := (filter_length_eq_zero_iff p zs).mp (Nat.succ.inj hlen)
          rcases List.mem_cons.mp hx with rfl | hxz
          · rcases List.mem_cons.mp hy with rfl | hyz
            · rfl
            · rw [hall y hyz] at hpy; cases hpy
          · rw [hall x hxz] at hpx; cases hpx
      | false =>
          simp only [List.filter_cons, hpz, Bool.false_eq_true, ↓reduceIte] at hlen
          rcases List.mem_cons.mp hx with rfl | hxz
          · rw [hpz] at hpx; cases hpx
          · rcases List.mem_cons.mp hy with rfl | hyz
            · rw [hpz] at hpy; cases hpy
            · exact filter_length_eq_one_unique hndz hlen x y hxz hyz hpx hpy

theorem unique_zero_aliasing {dom : List ValId} {st : State} {uenv : UEnv}
    (hwf : WellFormed dom st uenv) {v1 v2 : ValId} {a : Addr}
    (hu : uenv v1 = some .unique) (h1 : st.env v1 = some a) (h2 : st.env v2 = some a) : v1 = v2 :=
  filter_length_eq_one_unique hwf.domNodup (hwf.uniqSound v1 a hu h1) v1 v2
    (hwf.envInDom v1 (by rw [h1]; exact Option.some_ne_none a))
    (hwf.envInDom v2 (by rw [h2]; exact Option.some_ne_none a)) (by simp [h1]) (by simp [h2])

theorem unique_implies_rc_eq_one {dom : List ValId} {st : State} {uenv : UEnv}
    (hwf : WellFormed dom st uenv) {v : ValId} {a : Addr}
    (hu : uenv v = some .unique) (hv : st.env v = some a) :
    ∃ c, st.heap.cells a = some c ∧ c.alive = true ∧ c.rc = 1 := by
  rcases (hwf.liveCellExists v a hv).2 with ⟨c, hc⟩
  have ⟨hrc, halive⟩ := hwf.rcExact a c hc
  have hcrc : c.rc = 1 := by rw [hrc, hwf.uniqSound v a hu hv]
  exact ⟨c, hc, halive.mpr (by rw [hcrc]; exact Nat.zero_lt_one), hcrc⟩

theorem wf_no_uaf {dom : List ValId} {st : State} {uenv : UEnv} (hwf : WellFormed dom st uenv) : NoUAF st := by
  intro v a hv; rcases (hwf.liveCellExists v a hv).2 with ⟨c, hc⟩
  have ⟨hrc, halive⟩ := hwf.rcExact a c hc
  have hcpos : c.rc > 0 := by rw [hrc]; exact liveRefCount_pos_of_mem (hwf.envInDom v (by rw [hv]; exact Option.some_ne_none a)) hv
  exact ⟨c, hc, halive.mpr hcpos, hcpos⟩

theorem wf_no_leak {dom : List ValId} {st : State} {uenv : UEnv} (hwf : WellFormed dom st uenv) : NoLeak dom st :=
  fun a c hc halive => let ⟨hrc, hal⟩ := hwf.rcExact a c hc; liveRefCount_pos_exists (by rw [← hrc]; exact hal.mp halive)

theorem wf_empty_env_all_freed {dom : List ValId} {st : State} {uenv : UEnv}
    (hwf : WellFormed dom st uenv) (hempty : ∀ v, st.env v = none) : AllFreed st.heap := by
  intro a c hc; have ⟨hrc, hal⟩ := hwf.rcExact a c hc
  have hcrc0 : c.rc = 0 := by rw [hrc, (liveRefCount_eq_zero_iff dom st.env a).mpr (fun v _ => by rw [hempty v]; intro h; cases h)]
  cases hcal : c.alive with
  | false => exact ⟨rfl, hcrc0⟩ | true => have hpos := hal.mp hcal; rw [hcrc0] at hpos; cases hpos

theorem filter_length_congr {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → (xs.filter p).length = (xs.filter q).length
  | [], _ => rfl
  | x :: xs, h => by
      have hx := h x (List.mem_cons_self ..)
      have hxs := filter_length_congr (xs := xs) (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.filter_cons, hx]; cases q x <;> simp [hxs]

theorem liveRefCount_unbind_same :
    ∀ {dom : List ValId} {env : REnv} {v : ValId} {a : Addr},
      dom.Nodup → v ∈ dom → env v = some a →
      liveRefCount dom (envSet env v none) a + 1 = liveRefCount dom env a
  | [], _, _, _, _, hv, _ => by cases hv
  | x :: xs, env, v, a, hnd, hv, heq => by
      have ⟨hxnot, hndxs⟩ := List.nodup_cons.mp hnd; unfold liveRefCount
      rcases List.mem_cons.mp hv with rfl | hvxs
      · have hxsEq := filter_length_congr (xs := xs) (p := fun y => envSet env v none y == some a)
          (q := fun y => env y == some a) (fun y hy => by rw [envSet_other env (fun (h : y = v) => hxnot (h ▸ hy))])
        have hnone : ((none : Option Addr) == some a) = false := rfl
        simp only [List.filter_cons, envSet_same, heq, beq_self_eq_true, ↓reduceIte, hnone, Bool.false_eq_true, List.length_cons]
        exact congrArg (· + 1) hxsEq
      · have ih := liveRefCount_unbind_same hndxs hvxs heq; unfold liveRefCount at ih
        simp only [List.filter_cons, envSet_other env (fun (h : x = v) => hxnot (h ▸ hvxs))]; cases (env x == some a) <;> simp [ih]

theorem liveRefCount_unbind_other {dom : List ValId} {env : REnv} {v : ValId} {a b : Addr}
    (heq : env v = some a) (hne : b ≠ a) : liveRefCount dom (envSet env v none) b = liveRefCount dom env b := by
  unfold liveRefCount; apply filter_length_congr; intro y _
  if hy : y = v then subst hy; rw [envSet_same, heq, beq_false_of_ne (fun h => hne (Option.some.inj h).symm)]; rfl
  else rw [envSet_other env hy]

theorem liveRefCount_bind_same :
    ∀ {dom : List ValId} {env : REnv} {v : ValId} {a : Addr},
      dom.Nodup → v ∈ dom → env v = none →
      liveRefCount dom (envSet env v (some a)) a = liveRefCount dom env a + 1
  | [], _, _, _, _, hv, _ => by cases hv
  | x :: xs, env, v, a, hnd, hv, heq => by
      have ⟨hxnot, hndxs⟩ := List.nodup_cons.mp hnd; unfold liveRefCount
      rcases List.mem_cons.mp hv with rfl | hvxs
      · have hxsEq := filter_length_congr (xs := xs) (p := fun y => envSet env v (some a) y == some a)
          (q := fun y => env y == some a) (fun y hy => by rw [envSet_other env (fun (h : y = v) => hxnot (h ▸ hy))])
        have hnone : ((none : Option Addr) == some a) = false := rfl
        simp only [List.filter_cons, envSet_same, heq, beq_self_eq_true, ↓reduceIte, hnone, Bool.false_eq_true, List.length_cons]
        exact congrArg (· + 1) hxsEq
      · have ih := @liveRefCount_bind_same xs env v a hndxs hvxs heq; unfold liveRefCount at ih
        simp only [List.filter_cons, envSet_other env (fun (h : x = v) => hxnot (h ▸ hvxs))]; cases (env x == some a) <;> simp [ih]

theorem liveRefCount_bind_other {dom : List ValId} {env : REnv} {v : ValId} {a b : Addr}
    (heq : env v = none) (hne : b ≠ a) : liveRefCount dom (envSet env v (some a)) b = liveRefCount dom env b := by
  unfold liveRefCount; apply filter_length_congr; intro y _
  if hy : y = v then subst hy; rw [envSet_same, heq, beq_false_of_ne (fun h => hne (Option.some.inj h).symm)]; rfl
  else rw [envSet_other env hy]

theorem liveRefCount_move {dom : List ValId} {env : REnv} {src dst : ValId} {a : Addr}
    (hnd : dom.Nodup) (hsrc : src ∈ dom) (hdst : dst ∈ dom) (heq : env src = some a) (hnone : env dst = none) (b : Addr) :
    liveRefCount dom (envSet (envSet env src none) dst (some a)) b = liveRefCount dom env b := by
  have hnone' : envSet env src none dst = none := by rw [envSet_other env (fun h => by rw [h, heq] at hnone; cases hnone), hnone]
  if hba : b = a then subst hba; rw [liveRefCount_bind_same hnd hdst hnone']; exact liveRefCount_unbind_same hnd hsrc heq
  else rw [liveRefCount_bind_other hnone' hba]; exact liveRefCount_unbind_other heq hba

theorem wf_weaken_uenv {dom : List ValId} {st : State} {u1 u2 : UEnv}
    (hwf : WellFormed dom st u1) (hle : UEnvLe u1 u2) : WellFormed dom st u2 := by
  refine ⟨hwf.domNodup, hwf.envInDom, ?_, hwf.freshAbove, hwf.rcExact, hwf.liveCellExists, ?_⟩
  · intro v; have h := hle v; rw [hwf.domAgree v]
    cases h1 : u1 v <;> cases h2 : u2 v <;> simp only [h1, h2] at h ⊢
    all_goals first | exact False.elim h | simp
  · intro v a hu2 hv; have h := hle v; rw [hu2] at h
    cases h1 : u1 v with
    | none => simp only [h1] at h
    | some u => simp only [h1] at h; cases u with | unique => exact hwf.uniqSound v a h1 hv | shared => exact False.elim h

/-! ## Section 5: Preservation and Progress for Perceus Semantics -/

theorem stepPerceus_preserves_wf_alloc {dom : List ValId} {st : State} {uenv : UEnv} {dst : ValId} {val : Payload}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv (.alloc dst val)) :
    ∃ st', stepPerceus st (.alloc dst val) = some st' ∧ WellFormed dom st' (analyzeOp uenv (.alloc dst val)) := by
  rcases hval with ⟨hdst, hunone⟩; have henone : st.env dst = none := (hwf.domAgree dst).mpr hunone
  have hzero : liveRefCount dom st.env st.heap.nextAddr = 0 :=
    (liveRefCount_eq_zero_iff ..).mpr (fun v _ hv => Nat.lt_irrefl _ (hwf.liveCellExists v _ hv).1)
  refine ⟨{ heap := (heapAlloc st.heap val).2, env := envSet st.env dst (some st.heap.nextAddr) }, rfl, ⟨hwf.domNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv; dsimp only at hv; if hvd : v = dst then exact hvd ▸ hdst else rw [envSet_other _ hvd] at hv; exact hwf.envInDom v hv
  · intro v; dsimp only; if hvd : v = dst then subst hvd; simp [analyzeOp] else simp only [analyzeOp, envSet_other _ hvd]; exact hwf.domAgree v
  · intro b hb; dsimp only [heapAlloc] at hb ⊢
    rw [cellSet_other _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb))]; exact hwf.freshAbove b (Nat.le_trans (Nat.le_succ _) hb)
  · intro b c hc; dsimp only [heapAlloc] at hc ⊢
    if hba : b = st.heap.nextAddr then subst hba; rw [cellSet_same] at hc; cases hc; exact ⟨(by rw [liveRefCount_bind_same hwf.domNodup hdst henone, hzero]), by simp⟩
    else rw [cellSet_other _ hba] at hc; rw [liveRefCount_bind_other henone hba]; exact hwf.rcExact b c hc
  · intro v b hv; dsimp only [heapAlloc] at hv ⊢
    if hvd : v = dst then subst hvd; rw [envSet_same] at hv; cases hv; exact ⟨Nat.lt_succ_self _, { rc := 1, payload := val, alive := true }, by simp⟩
    else rw [envSet_other _ hvd] at hv; rcases hwf.liveCellExists v b hv with ⟨hlt, c, hc⟩; exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), c, by rw [cellSet_other _ (Nat.ne_of_lt hlt), hc]⟩
  · intro v b hu hv; dsimp only at hv ⊢
    if hvd : v = dst then subst hvd; rw [envSet_same] at hv; cases hv; rw [liveRefCount_bind_same hwf.domNodup hdst henone, hzero]
    else simp only [analyzeOp, envSet_other _ hvd] at hu; rw [envSet_other _ hvd] at hv; rw [liveRefCount_bind_other henone (Nat.ne_of_lt (hwf.liveCellExists v b hv).1)]; exact hwf.uniqSound v b hu hv

theorem stepPerceus_preserves_wf_dup {dom : List ValId} {st : State} {uenv : UEnv} {src dst : ValId}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv (.dup src dst)) :
    ∃ st', stepPerceus st (.dup src dst) = some st' ∧ WellFormed dom st' (analyzeOp uenv (.dup src dst)) := by
  rcases hval with ⟨hsrc, hdst, husrc, hudst⟩; have henone : st.env dst = none := (hwf.domAgree dst).mpr hudst
  cases hsrcEq : st.env src with
  | none => exact False.elim (husrc ((hwf.domAgree src).mp hsrcEq))
  | some a =>
      have ⟨hlt, c, hc⟩ := hwf.liveCellExists src a hsrcEq; have ⟨hrc, hal⟩ := hwf.rcExact a c hc
      have hcal : c.alive = true := hal.mpr (by rw [hrc]; exact liveRefCount_pos_of_mem hsrc hsrcEq)
      refine ⟨{ heap := { st.heap with cells := cellSet st.heap.cells a (some { c with rc := c.rc + 1 }) }, env := envSet st.env dst (some a) },
              by simp [stepPerceus, hsrcEq, heapIncRc, hc, hcal], ⟨hwf.domNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro v hv; dsimp only at hv; if hvd : v = dst then exact hvd ▸ hdst else rw [envSet_other _ hvd] at hv; exact hwf.envInDom v hv
      · intro v; dsimp only; if hvd : v = dst then subst hvd; simp [analyzeOp] else if hvs : v = src then subst hvs; simp [analyzeOp, envSet_other _ hvd, hsrcEq] else simp only [analyzeOp, envSet_other _ hvd, envSet_other _ hvs]; exact hwf.domAgree v
      · intro b hb; dsimp only at hb ⊢; rw [cellSet_other _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb))]; exact hwf.freshAbove b hb
      · intro b c' hc'; dsimp only at hc' ⊢
        if hba : b = a then subst hba; rw [cellSet_same] at hc'; cases hc'; rw [liveRefCount_bind_same hwf.domNodup hdst henone, ← hrc]; exact ⟨rfl, by simp [hcal]⟩
        else rw [cellSet_other _ hba] at hc'; rw [liveRefCount_bind_other henone hba]; exact hwf.rcExact b c' hc'
      · intro v b hv; dsimp only at hv ⊢
        if hvd : v = dst then subst hvd; rw [envSet_same] at hv; cases hv; exact ⟨hlt, { c with rc := c.rc + 1 }, by simp⟩
        else rw [envSet_other _ hvd] at hv; rcases hwf.liveCellExists v b hv with ⟨hltb, cb, hcb⟩; if hba : b = a then subst hba; exact ⟨hlt, { c with rc := c.rc + 1 }, by simp⟩ else exact ⟨hltb, cb, by rw [cellSet_other _ hba, hcb]⟩
      · intro v b hu hv; dsimp only at hv ⊢
        if hvd : v = dst then subst hvd; simp [analyzeOp] at hu
        else if hvs : v = src then subst hvs; simp [analyzeOp, envSet_other _ hvd] at hu
        else simp only [analyzeOp, envSet_other _ hvd, envSet_other _ hvs] at hu; rw [envSet_other _ hvd] at hv
             rw [liveRefCount_bind_other henone (fun (hba : b = a) => hvs (unique_zero_aliasing hwf hu (hba ▸ hv) hsrcEq))]; exact hwf.uniqSound v b hu hv

theorem stepPerceus_preserves_wf_move {dom : List ValId} {st : State} {uenv : UEnv} {src dst : ValId}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv (.move src dst)) :
    ∃ st', stepPerceus st (.move src dst) = some st' ∧ WellFormed dom st' (analyzeOp uenv (.move src dst)) := by
  rcases hval with ⟨hsrc, hdst, husrc, hudst⟩; have henone : st.env dst = none := (hwf.domAgree dst).mpr hudst
  cases hsrcEq : st.env src with
  | none => exact False.elim (husrc ((hwf.domAgree src).mp hsrcEq))
  | some a =>
      refine ⟨{ heap := st.heap, env := envSet (envSet st.env src none) dst (some a) }, by simp [stepPerceus, hsrcEq], ⟨hwf.domNodup, ?_, ?_, hwf.freshAbove, ?_, ?_, ?_⟩⟩
      · intro v hv; dsimp only at hv; if hvd : v = dst then exact hvd ▸ hdst else if hvs : v = src then subst hvs; rw [envSet_other _ hvd, envSet_same] at hv; exact False.elim (hv rfl) else rw [envSet_other _ hvd, envSet_other _ hvs] at hv; exact hwf.envInDom v hv
      · intro v; dsimp only
        if hvd : v = dst then subst hvd; simp only [analyzeOp, envSet_same]; exact ⟨(fun h => by cases h), fun h => False.elim (husrc h)⟩
        else if hvs : v = src then subst hvs; simp [analyzeOp, envSet_other _ hvd]
        else simp only [analyzeOp, envSet_other _ hvd, envSet_other _ hvs]; exact hwf.domAgree v
      · intro b c hc; dsimp only at hc ⊢; rw [liveRefCount_move hwf.domNodup hsrc hdst hsrcEq henone b]; exact hwf.rcExact b c hc
      · intro v b hv; dsimp only at hv ⊢
        if hvd : v = dst then subst hvd; rw [envSet_same] at hv; cases hv; exact hwf.liveCellExists src a hsrcEq
        else if hvs : v = src then subst hvs; rw [envSet_other _ hvd, envSet_same] at hv; cases hv
        else rw [envSet_other _ hvd, envSet_other _ hvs] at hv; exact hwf.liveCellExists v b hv
      · intro v b hu hv; dsimp only at hv ⊢; rw [liveRefCount_move hwf.domNodup hsrc hdst hsrcEq henone b]
        if hvd : v = dst then subst hvd; simp only [analyzeOp, envSet_same] at hu; rw [envSet_same] at hv; cases hv; exact hwf.uniqSound src a hu hsrcEq
        else if hvs : v = src then subst hvs; simp [analyzeOp, envSet_other _ hvd] at hu
        else simp only [analyzeOp, envSet_other _ hvd, envSet_other _ hvs] at hu; rw [envSet_other _ hvd, envSet_other _ hvs] at hv; exact hwf.uniqSound v b hu hv

theorem stepPerceus_preserves_wf_drop {dom : List ValId} {st : State} {uenv : UEnv} {x : ValId}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv (.drop x)) :
    ∃ st', stepPerceus st (.drop x) = some st' ∧ WellFormed dom st' (analyzeOp uenv (.drop x)) := by
  rcases hval with ⟨hxdom, hux⟩
  cases hxEq : st.env x with
  | none => exact False.elim (hux ((hwf.domAgree x).mp hxEq))
  | some a =>
      have ⟨hlt, c, hc⟩ := hwf.liveCellExists x a hxEq; have ⟨hrc, hal⟩ := hwf.rcExact a c hc
      have hcPos : c.rc ≥ 1 := by rw [hrc]; exact liveRefCount_pos_of_mem hxdom hxEq
      have hcal : c.alive = true := hal.mpr hcPos; have hunb := liveRefCount_unbind_same hwf.domNodup hxdom hxEq
      have hcommon : ∀ (cNew : Cell),
          (cNew.rc = liveRefCount dom (envSet st.env x none) a ∧ (cNew.alive = true ↔ cNew.rc > 0)) →
          WellFormed dom { heap := { st.heap with cells := cellSet st.heap.cells a (some cNew) }, env := envSet st.env x none } (analyzeOp uenv (.drop x)) := by
        intro cNew hcNew; refine ⟨hwf.domNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv; dsimp only at hv; if hvx : v = x then subst hvx; rw [envSet_same] at hv; exact False.elim (hv rfl) else rw [envSet_other _ hvx] at hv; exact hwf.envInDom v hv
        · intro v; dsimp only; if hvx : v = x then subst hvx; simp [analyzeOp] else simp only [analyzeOp, envSet_other _ hvx]; exact hwf.domAgree v
        · intro b hb; dsimp only at hb ⊢; rw [cellSet_other _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb))]; exact hwf.freshAbove b hb
        · intro b c' hc'; dsimp only at hc' ⊢
          if hba : b = a then subst hba; rw [cellSet_same] at hc'; cases hc'; exact hcNew
          else rw [cellSet_other _ hba] at hc'; rw [liveRefCount_unbind_other hxEq hba]; exact hwf.rcExact b c' hc'
        · intro v b hv; dsimp only at hv ⊢
          if hvx : v = x then subst hvx; rw [envSet_same] at hv; cases hv
          else rw [envSet_other _ hvx] at hv; rcases hwf.liveCellExists v b hv with ⟨hltb, cb, hcb⟩; if hba : b = a then subst hba; exact ⟨hlt, cNew, by simp⟩ else exact ⟨hltb, cb, by rw [cellSet_other _ hba, hcb]⟩
        · intro v b hu hv; dsimp only at hv ⊢
          if hvx : v = x then subst hvx; simp [analyzeOp] at hu
          else simp only [analyzeOp, envSet_other _ hvx] at hu; rw [envSet_other _ hvx] at hv
               rw [liveRefCount_unbind_other hxEq (fun (hba : b = a) => hvx (unique_zero_aliasing hwf hu (hba ▸ hv) hxEq))]; exact hwf.uniqSound v b hu hv
      if hrc1 : c.rc = 1 then
        have hnewZero : liveRefCount dom (envSet st.env x none) a = 0 := by omega
        exact ⟨_, by simp [stepPerceus, hxEq, heapDecRc, hc, hcal, hrc1], hcommon { c with rc := 0, alive := false } ⟨hnewZero.symm, by simp⟩⟩
      else
        have hgt1 : c.rc > 1 := Nat.lt_of_le_of_ne hcPos (Ne.symm hrc1); have hbeq1 : (c.rc == 1) = false := beq_false_of_ne hrc1
        have hnewRc : liveRefCount dom (envSet st.env x none) a = c.rc - 1 := by omega
        have hposSub : c.rc - 1 > 0 := by omega
        exact ⟨_, by simp [stepPerceus, hxEq, heapDecRc, hc, hcal, hbeq1, hgt1], hcommon { c with rc := c.rc - 1 } ⟨hnewRc.symm, by dsimp only; simp [hcal, hposSub]⟩⟩

theorem stepPerceus_preserves_wf_update {dom : List ValId} {st : State} {uenv : UEnv} {src dst : ValId} {fn : Payload → Payload}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv (.update src dst fn)) :
    ∃ st', stepPerceus st (.update src dst fn) = some st' ∧ WellFormed dom st' (analyzeOp uenv (.update src dst fn)) := by
  rcases hval with ⟨hsrc, hdst, husrc, hudst⟩; have henone : st.env dst = none := (hwf.domAgree dst).mpr hudst
  cases hsrcEq : st.env src with
  | none => exact False.elim (husrc ((hwf.domAgree src).mp hsrcEq))
  | some a =>
      have ⟨hlt, c, hc⟩ := hwf.liveCellExists src a hsrcEq; have ⟨hrc, hal⟩ := hwf.rcExact a c hc
      have hcPos : c.rc ≥ 1 := by rw [hrc]; exact liveRefCount_pos_of_mem hsrc hsrcEq
      have hcal : c.alive = true := hal.mpr hcPos
      if hrc1 : c.rc = 1 then
        refine ⟨{ heap := { st.heap with cells := cellSet st.heap.cells a (some { c with payload := fn c.payload }) }, env := envSet (envSet st.env src none) dst (some a) },
                by simp [stepPerceus, hsrcEq, hc, hcal, hrc1], ⟨hwf.domNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro v hv; dsimp only at hv; if hvd : v = dst then exact hvd ▸ hdst else if hvs : v = src then subst hvs; rw [envSet_other _ hvd, envSet_same] at hv; exact False.elim (hv rfl) else rw [envSet_other _ hvd, envSet_other _ hvs] at hv; exact hwf.envInDom v hv
        · intro v; dsimp only; if hvd : v = dst then subst hvd; simp [analyzeOp] else if hvs : v = src then subst hvs; simp [analyzeOp, envSet_other _ hvd] else simp only [analyzeOp, envSet_other _ hvd, envSet_other _ hvs]; exact hwf.domAgree v
        · intro b hb; dsimp only at hb ⊢; rw [cellSet_other _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb))]; exact hwf.freshAbove b hb
        · intro b c' hc'; dsimp only at hc' ⊢; rw [liveRefCount_move hwf.domNodup hsrc hdst hsrcEq henone b]
          if hba : b = a then subst hba; rw [cellSet_same] at hc'; cases hc'; exact ⟨hrc, hal⟩ else rw [cellSet_other _ hba] at hc'; exact hwf.rcExact b c' hc'
        · intro v b hv; dsimp only at hv ⊢
          if hvd : v = dst then subst hvd; rw [envSet_same] at hv; cases hv; exact ⟨hlt, { c with payload := fn c.payload }, by simp⟩
          else if hvs : v = src then subst hvs; rw [envSet_other _ hvd, envSet_same] at hv; cases hv
          else rw [envSet_other _ hvd, envSet_other _ hvs] at hv; rcases hwf.liveCellExists v b hv with ⟨hltb, cb, hcb⟩; if hba : b = a then subst hba; exact ⟨hlt, { c with payload := fn c.payload }, by simp⟩ else exact ⟨hltb, cb, by rw [cellSet_other _ hba, hcb]⟩
        · intro v b hu hv; dsimp only at hv ⊢; rw [liveRefCount_move hwf.domNodup hsrc hdst hsrcEq henone b]
          if hvd : v = dst then subst hvd; rw [envSet_same] at hv; cases hv; rw [← hrc, hrc1]
          else if hvs : v = src then subst hvs; simp [analyzeOp, envSet_other _ hvd] at hu
          else simp only [analyzeOp, envSet_other _ hvd, envSet_other _ hvs] at hu; rw [envSet_other _ hvd, envSet_other _ hvs] at hv; exact hwf.uniqSound v b hu hv
      else
        have hgt1 : c.rc > 1 := Nat.lt_of_le_of_ne hcPos (Ne.symm hrc1); have hbeq1 : (c.rc == 1) = false := beq_false_of_ne hrc1
        rcases stepPerceus_preserves_wf_drop hwf ⟨hsrc, husrc⟩ with ⟨st1, hstep1, hwf1⟩
        have hsd : dst ≠ src := fun h => by rw [h, hsrcEq] at henone; cases henone
        rcases stepPerceus_preserves_wf_alloc (val := fn c.payload) hwf1 ⟨hdst, by simp [analyzeOp, envSet_other _ hsd, hudst]⟩ with ⟨st2, hstep2, hwf2⟩
        have hst1Eq : st1 = { heap := { st.heap with cells := cellSet st.heap.cells a (some { c with rc := c.rc - 1 }) }, env := envSet st.env src none } :=
          Option.some.inj (hstep1.symm.trans (by simp [stepPerceus, hsrcEq, heapDecRc, hc, hcal, hbeq1, hgt1]))
        exact ⟨st2, by rw [← hstep2]; simp [stepPerceus, hsrcEq, hc, hcal, hbeq1, heapDecRc, hgt1, hst1Eq], hwf2⟩

theorem stepPerceus_preserves_wf_selectPhi {dom : List ValId} {st : State} {uenv : UEnv} {cond : Bool} {lhs rhs dst : ValId}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv (.selectPhi cond lhs rhs dst)) :
    ∃ st', stepPerceus st (.selectPhi cond lhs rhs dst) = some st' ∧ WellFormed dom st' (analyzeOp uenv (.selectPhi cond lhs rhs dst)) := by
  rcases hval with ⟨hlhs, hrhs, hdst, hlr, hul, hur, hud⟩
  cases hlu : uenv lhs with
  | none => exact False.elim (hul hlu)
  | some ul => cases hru : uenv rhs with
    | none => exact False.elim (hur hru)
    | some ur =>
      have hld : lhs ≠ dst := fun h => by rw [h, hud] at hlu; cases hlu
      have hrd : rhs ≠ dst := fun h => by rw [h, hud] at hru; cases hru
      let keep := if cond then lhs else rhs; let dropV := if cond then rhs else lhs
      have hkd : keep ≠ dropV := by cases cond <;> simp [keep, dropV, hlr, hlr.symm]
      have hkDom : keep ∈ dom := by cases cond <;> simp [keep, hlhs, hrhs]
      have hdDom : dropV ∈ dom := by cases cond <;> simp [dropV, hlhs, hrhs]
      have huk : uenv keep ≠ none := by cases cond <;> simp [keep, hlu, hru]
      have hudV : uenv dropV ≠ none := by cases cond <;> simp [dropV, hlu, hru]
      have hdDst : dst ≠ dropV := by cases cond <;> simp [dropV, hld.symm, hrd.symm]
      rcases stepPerceus_preserves_wf_drop hwf ⟨hdDom, hudV⟩ with ⟨st1, hstep1, hwf1⟩
      rcases stepPerceus_preserves_wf_move hwf1 ⟨hkDom, hdst, by simp [analyzeOp, envSet_other _ hkd, huk], by simp [analyzeOp, envSet_other _ hdDst, hud]⟩ with ⟨st2, hstep2, hwf2⟩
      cases hkEq : st.env keep with
      | none => exact False.elim (huk ((hwf.domAgree keep).mp hkEq))
      | some ak => cases hdEq : st.env dropV with
        | none => exact False.elim (hudV ((hwf.domAgree dropV).mp hdEq))
        | some ad =>
          simp only [stepPerceus, hdEq] at hstep1
          cases hdec : heapDecRc st.heap ad with
          | none => simp [hdec] at hstep1
          | some h1 =>
              simp only [hdec, Option.map_some, Option.some.injEq] at hstep1; subst hstep1
              simp only [stepPerceus, envSet_other _ hkd, hkEq, Option.map_some, Option.some.injEq] at hstep2; subst hstep2
              refine ⟨_, by simp [stepPerceus, keep, dropV, hkEq, hdEq, hdec], wf_weaken_uenv hwf2 (fun v => ?_)⟩
              if hvd : v = dst then subst hvd; cases cond <;> simp [analyzeOp, keep, dropV, envSet_other _ hlr, envSet_other _ hlr.symm, hlu, hru, Uniq.join_ub_left, Uniq.join_ub_right]
              else if hvr : v = rhs then subst hvr; cases cond <;> simp [analyzeOp, keep, dropV, envSet_other _ hvd, envSet_other _ hlr.symm]
              else if hvl : v = lhs then subst hvl; cases cond <;> simp [analyzeOp, keep, dropV, envSet_other _ hvd, envSet_other _ hvr]
              else cases cond <;> simp only [analyzeOp, keep, dropV, ↓reduceIte, Bool.false_eq_true, envSet_other _ hvd, envSet_other _ hvr, envSet_other _ hvl] <;> exact uEnvLe_refl uenv v

theorem stepPerceus_progress_and_preservation {dom : List ValId} {st : State} {uenv : UEnv} {op : SsaOp}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv op) :
    ∃ st', stepPerceus st op = some st' ∧ WellFormed dom st' (analyzeOp uenv op) := by
  cases op with
  | alloc _ _ => exact stepPerceus_preserves_wf_alloc hwf hval
  | dup _ _ => exact stepPerceus_preserves_wf_dup hwf hval
  | move _ _ => exact stepPerceus_preserves_wf_move hwf hval
  | update _ _ _ => exact stepPerceus_preserves_wf_update hwf hval
  | drop _ => exact stepPerceus_preserves_wf_drop hwf hval
  | selectPhi _ _ _ _ => exact stepPerceus_preserves_wf_selectPhi hwf hval

theorem execPerceus_preserves_wf {dom : List ValId} :
    ∀ {prog : List SsaOp} {st : State} {uenv : UEnv}, WellFormed dom st uenv → ValidProg dom uenv prog →
      ∃ st', execPerceus st prog = some st' ∧ WellFormed dom st' (analyzeProg uenv prog)
  | [], st, _, hwf, _ => ⟨st, rfl, hwf⟩
  | op :: ops, st, uenv, hwf, ⟨hvalOp, hvalOps⟩ => by
      rcases stepPerceus_progress_and_preservation hwf hvalOp with ⟨st1, hstep1, hwf1⟩
      rcases execPerceus_preserves_wf hwf1 hvalOps with ⟨st2, hexec2, hwf2⟩
      exact ⟨st2, by simp [execPerceus, hstep1, hexec2], hwf2⟩

/-! ## Section 6: Beyond-Perceus Static Uniqueness Elimination Soundness & Equivalence -/

theorem unique_update_inplace_equiv {dom : List ValId} {st : State} {uenv : UEnv} {src dst : ValId} {fn : Payload → Payload}
    (hwf : WellFormed dom st uenv) (hu : uenv src = some .unique) :
    stepLowered st (.lInPlaceUpdate src dst fn) = stepPerceus st (.update src dst fn) := by
  cases hsrcEq : st.env src with
  | none => have h := (hwf.domAgree src).mp hsrcEq; rw [hu] at h; cases h
  | some a => rcases unique_implies_rc_eq_one hwf hu hsrcEq with ⟨c, hc, hcal, hrc1⟩; simp [stepLowered, stepPerceus, heapWriteInPlace, hsrcEq, hc, hcal, hrc1]

theorem unique_drop_free_direct_equiv {dom : List ValId} {st : State} {uenv : UEnv} {v : ValId}
    (hwf : WellFormed dom st uenv) (hu : uenv v = some .unique) :
    stepLowered st (.lFreeDirect v) = stepPerceus st (.drop v) := by
  cases hvEq : st.env v with
  | none => have h := (hwf.domAgree v).mp hvEq; rw [hu] at h; cases h
  | some a => rcases unique_implies_rc_eq_one hwf hu hvEq with ⟨c, hc, hcal, hrc1⟩; simp [stepLowered, stepPerceus, heapFreeDirect, heapDecRc, hvEq, hc, hcal, hrc1]

theorem lowerOp_exact_equiv {dom : List ValId} {st : State} {uenv : UEnv} {op : SsaOp}
    (hwf : WellFormed dom st uenv) : stepLowered st (lowerOp uenv op) = stepPerceus st op := by
  cases op with
  | alloc _ _ | dup _ _ | move _ _ | selectPhi _ _ _ _ => rfl
  | update src dst fn => simp only [lowerOp]; cases hu : uenv src with | none => rfl | some u => cases u with | unique => exact unique_update_inplace_equiv hwf hu | shared => rfl
  | drop v => simp only [lowerOp]; cases hu : uenv v with | none => rfl | some u => cases u with | unique => exact unique_drop_free_direct_equiv hwf hu | shared => rfl

theorem unique_dup_drop_elision_equiv {dom : List ValId} {st : State} {uenv : UEnv} {src dst : ValId}
    (hwf : WellFormed dom st uenv) (hval : ValidOp dom uenv (.dup src dst)) :
    execPerceus st [.dup src dst, .drop src] = stepPerceus st (.move src dst) := by
  cases st with | mk heap env => cases heap with | mk nextAddr cells =>
    rcases hval with ⟨hsrc, _, husrc, hudst⟩; have henone : env dst = none := (hwf.domAgree dst).mpr hudst
    cases hsrcEq : env src with
    | none => exact False.elim (husrc ((hwf.domAgree src).mp hsrcEq))
    | some a =>
        have hsd : src ≠ dst := fun h => by rw [h, henone] at hsrcEq; cases hsrcEq
        have ⟨_, c, hc⟩ := hwf.liveCellExists src a hsrcEq; have ⟨hrc, hal⟩ := hwf.rcExact a c hc; dsimp only at hc hrc
        have hcPos : c.rc ≥ 1 := by rw [hrc]; exact liveRefCount_pos_of_mem hsrc hsrcEq
        have hcal : c.alive = true := hal.mpr hcPos; have hgt1 : c.rc + 1 > 1 := Nat.succ_lt_succ hcPos
        have hne1 : (c.rc + 1 == 1) = false := beq_false_of_ne (Nat.ne_of_gt hgt1); have hsub : c.rc + 1 - 1 = c.rc := Nat.add_sub_cancel c.rc 1
        simp only [execPerceus, stepPerceus, hsrcEq, heapIncRc, hc, hcal, ↓reduceIte, Option.map_some, envSet_other _ hsd, heapDecRc, cellSet_same, hne1, Bool.false_eq_true, hgt1, hsub, Option.some.injEq, State.mk.injEq, Heap.mk.injEq, true_and]
        constructor
        · funext b; if hba : b = a then subst hba; rw [cellSet_same, hc]; congr 1; cases c; simp_all else rw [cellSet_other _ hba, cellSet_other _ hba]
        · funext v; if hvd : v = dst then subst hvd; simp [envSet_other _ hsd.symm] else if hvs : v = src then subst hvs; simp [envSet_other _ hvd] else simp [envSet_other _ hvd, envSet_other _ hvs]

theorem dup_drop_move_uenv_le (uenv : UEnv) (src dst : ValId) (hsd : src ≠ dst) (hu : uenv src = some .unique) :
    UEnvLe (analyzeOp uenv (.move src dst)) (analyzeOp (analyzeOp uenv (.dup src dst)) (.drop src)) := by
  intro v; if hvd : v = dst then subst hvd; simp [analyzeOp, envSet_other _ hsd.symm, hu, Uniq.le]
  else if hvs : v = src then subst hvs; simp [analyzeOp, envSet_other _ hvd]
  else simp only [analyzeOp, envSet_other _ hvd, envSet_other _ hvs]; exact uEnvLe_refl uenv v

theorem validOp_of_uEnvLe {dom : List ValId} {u1 u2 : UEnv} {op : SsaOp}
    (hle : UEnvLe u1 u2) (hval : ValidOp dom u2 op) : ValidOp dom u1 op := by
  have hnone : ∀ v, u1 v = none ↔ u2 v = none := fun v => by
    have h := hle v; cases h1 : u1 v <;> cases h2 : u2 v <;> simp only [h1, h2] at h ⊢
    all_goals first | exact False.elim h | simp
  cases op with
  | alloc dst _ => exact ⟨hval.1, (hnone dst).mpr hval.2⟩
  | dup src dst | move src dst | update src dst _ => rcases hval with ⟨hs, hd, hns, hn⟩; exact ⟨hs, hd, fun h => hns ((hnone src).mp h), (hnone dst).mpr hn⟩
  | drop x => exact ⟨hval.1, fun h => hval.2 ((hnone x).mp h)⟩
  | selectPhi _ lhs rhs dst => rcases hval with ⟨hl, hr, hd, hlr, hnl, hnr, hnd⟩; exact ⟨hl, hr, hd, hlr, fun h => hnl ((hnone lhs).mp h), fun h => hnr ((hnone rhs).mp h), (hnone dst).mpr hnd⟩

theorem validProg_of_uEnvLe {dom : List ValId} :
    ∀ {prog : List SsaOp} {u1 u2 : UEnv}, UEnvLe u1 u2 → ValidProg dom u2 prog → ValidProg dom u1 prog
  | [], _, _, _, _ => trivial
  | op :: _, _, _, hle, ⟨hvalOp, hvalOps⟩ => ⟨validOp_of_uEnvLe hle hvalOp, validProg_of_uEnvLe (analyzeOp_mono hle op) hvalOps⟩

theorem elideUniqueDups_sound_aux {dom : List ValId} :
    ∀ (n : Nat) (prog : List SsaOp) (st : State) (uenv : UEnv),
      prog.length ≤ n → WellFormed dom st uenv → ValidProg dom uenv prog →
      execPerceus st (elideUniqueDups uenv prog) = execPerceus st prog ∧
      ValidProg dom uenv (elideUniqueDups uenv prog) ∧ (elideUniqueDups uenv prog).length ≤ prog.length
  | _, [], _, _, _, _, _ => by simp [elideUniqueDups, ValidProg]
  | 0, _ :: _, _, _, hlen, _, _ => by cases hlen
  | n + 1, op :: rest, st, uenv, hlen, hwf, ⟨hvalOp, hvalRest⟩ => by
      have hrestLen : rest.length ≤ n := Nat.le_of_succ_le_succ hlen
      cases op with
      | dup src dst =>
          cases rest with
          | nil => simp [elideUniqueDups, ValidProg, hvalOp]
          | cons op2 tail =>
              cases op2 with
              | drop v =>
                  if hcond : (v == src && uenv src == some .unique) = true then
                    have hvEq : v = src := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).1
                    have huSrc : uenv src = some .unique := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).2
                    have hsd : src ≠ dst := fun h => by rw [h, hvalOp.2.2.2] at huSrc; cases huSrc
                    rcases stepPerceus_preserves_wf_move hwf hvalOp with ⟨st1, hstepMove, hwf1⟩
                    have hvalTail : ValidProg dom (analyzeOp uenv (.move src dst)) tail := by rw [hvEq] at hvalRest; exact validProg_of_uEnvLe (dup_drop_move_uenv_le uenv src dst hsd huSrc) hvalRest.2
                    have ⟨ih1, ih2, ih3⟩ := elideUniqueDups_sound_aux n tail st1 (analyzeOp uenv (.move src dst)) (Nat.le_trans (Nat.le_succ _) hrestLen) hwf1 hvalTail
                    have helide : execPerceus st [.dup src dst, .drop src] = some st1 := by rw [unique_dup_drop_elision_equiv hwf hvalOp, hstepMove]
                    have hbase : execPerceus st (.dup src dst :: .drop v :: tail) = execPerceus st1 tail := by
                      rw [hvEq]; simp only [execPerceus] at helide ⊢
                      cases h1 : stepPerceus st (.dup src dst) with
                      | none => simp [h1] at helide
                      | some s1 => simp only [h1] at helide ⊢; cases h2 : stepPerceus s1 (.drop src) with
                          | none => simp [h2] at helide | some s2 => simp only [h2, Option.some.injEq] at helide; subst helide; rfl
                    have hunf : elideUniqueDups uenv (.dup src dst :: .drop v :: tail) = .move src dst :: elideUniqueDups (analyzeOp uenv (.move src dst)) tail := by rw [elideUniqueDups]; simp [hcond]
                    rw [hunf]; simp only [execPerceus, hstepMove, ValidProg, List.length_cons]; exact ⟨by rw [ih1, ← hbase]; rfl, ⟨hvalOp, ih2⟩, by omega⟩
                  else
                    have hcf : (v == src && uenv src == some .unique) = false := Bool.eq_false_iff.mpr hcond
                    rcases stepPerceus_preserves_wf_dup hwf hvalOp with ⟨st1, hstep1, hwf1⟩
                    have ⟨ih1, ih2, ih3⟩ := elideUniqueDups_sound_aux n (.drop v :: tail) st1 (analyzeOp uenv (.dup src dst)) hrestLen hwf1 hvalRest
                    have hunf : elideUniqueDups uenv (.dup src dst :: .drop v :: tail) = .dup src dst :: elideUniqueDups (analyzeOp uenv (.dup src dst)) (.drop v :: tail) := by rw [elideUniqueDups]; simp [hcf]
                    rw [hunf]; simp only [execPerceus, hstep1, ValidProg, List.length_cons]; exact ⟨ih1, ⟨hvalOp, ih2⟩, Nat.succ_le_succ ih3⟩
              | alloc _ _ | dup _ _ | move _ _ | update _ _ _ | selectPhi _ _ _ _ =>
                  rcases stepPerceus_preserves_wf_dup hwf hvalOp with ⟨st1, hstep1, hwf1⟩
                  have ⟨ih1, ih2, ih3⟩ := elideUniqueDups_sound_aux n (_ :: tail) st1 (analyzeOp uenv (.dup src dst)) hrestLen hwf1 hvalRest
                  rw [elideUniqueDups]; · simp only [execPerceus, hstep1, ValidProg, List.length_cons]; exact ⟨ih1, ⟨hvalOp, ih2⟩, Nat.succ_le_succ ih3⟩
                  · intro _ _ _ _ _ h2; cases h2
      | alloc _ _ | move _ _ | update _ _ _ | drop _ | selectPhi _ _ _ _ =>
          rcases stepPerceus_progress_and_preservation hwf hvalOp with ⟨st1, hstep1, hwf1⟩
          have ⟨ih1, ih2, ih3⟩ := elideUniqueDups_sound_aux n rest st1 (analyzeOp uenv _) hrestLen hwf1 hvalRest
          rw [elideUniqueDups]; · simp only [execPerceus, hstep1, ValidProg, List.length_cons]; exact ⟨ih1, ⟨hvalOp, ih2⟩, Nat.succ_le_succ ih3⟩
          · intro _ _ _ _ h1 _; cases h1

theorem elideUniqueDups_sound {dom : List ValId} {prog : List SsaOp} {st : State} {uenv : UEnv}
    (hwf : WellFormed dom st uenv) (hval : ValidProg dom uenv prog) :
    execPerceus st (elideUniqueDups uenv prog) = execPerceus st prog ∧ ValidProg dom uenv (elideUniqueDups uenv prog) :=
  let ⟨h1, h2, _⟩ := elideUniqueDups_sound_aux prog.length prog st uenv (Nat.le_refl _) hwf hval; ⟨h1, h2⟩

theorem elideUniqueDups_length_le {dom : List ValId} {prog : List SsaOp} {st : State} {uenv : UEnv}
    (hwf : WellFormed dom st uenv) (hval : ValidProg dom uenv prog) :
    (elideUniqueDups uenv prog).length ≤ prog.length :=
  (elideUniqueDups_sound_aux prog.length prog st uenv (Nat.le_refl _) hwf hval).2.2

theorem lowerOps_exact_equiv {dom : List ValId} :
    ∀ (prog : List SsaOp) (st : State) (uenv : UEnv),
      WellFormed dom st uenv → ValidProg dom uenv prog → execLowered st (lowerOps uenv prog) = execPerceus st prog
  | [], _, _, _, _ => rfl
  | op :: ops, st, uenv, hwf, ⟨hvalOp, hvalOps⟩ => by
      rcases stepPerceus_progress_and_preservation hwf hvalOp with ⟨st1, hstep1, hwf1⟩
      have heq1 : stepLowered st (lowerOp uenv op) = some st1 := by rw [lowerOp_exact_equiv hwf, hstep1]
      simp only [lowerOps, execLowered, execPerceus, heq1, hstep1]; exact lowerOps_exact_equiv ops st1 (analyzeOp uenv op) hwf1 hvalOps

theorem lowerProg_exact_heap_equiv {dom : List ValId} {prog : List SsaOp} {st : State} {uenv : UEnv}
    (hwf : WellFormed dom st uenv) (hval : ValidProg dom uenv prog) :
    execLowered st (lowerProg uenv prog) = execPerceus st prog := by
  have ⟨helideEq, helideVal⟩ := elideUniqueDups_sound hwf hval; unfold lowerProg
  rw [lowerOps_exact_equiv (elideUniqueDups uenv prog) st uenv hwf helideVal, helideEq]

theorem lowerProg_safe_no_uaf_no_leak_terminates {dom : List ValId} {prog : List SsaOp} {st : State} {uenv : UEnv}
    (hwf : WellFormed dom st uenv) (hval : ValidProg dom uenv prog) :
    ∃ st', execLowered st (lowerProg uenv prog) = some st' ∧ NoUAF st' ∧ NoLeak dom st' := by
  rcases execPerceus_preserves_wf hwf hval with ⟨st', hexec, hwf'⟩
  exact ⟨st', by rw [lowerProg_exact_heap_equiv hwf hval, hexec], wf_no_uaf hwf', wf_no_leak hwf'⟩

/-! ## Section 7: Non-Interference (Framing) and Negative-Control Counterexamples -/

theorem unique_inplace_update_non_interference {dom : List ValId} {st st' : State} {uenv : UEnv}
    {src dst w : ValId} {aw : Addr} {fn : Payload → Payload}
    (hwf : WellFormed dom st uenv) (hu : uenv src = some .unique)
    (hstep : stepLowered st (.lInPlaceUpdate src dst fn) = some st')
    (hwne : w ≠ src) (hwdst : w ≠ dst) (hw : st.env w = some aw) :
    st'.env w = some aw ∧ st'.heap.cells aw = st.heap.cells aw := by
  cases hsrcEq : st.env src with
  | none => have h := (hwf.domAgree src).mp hsrcEq; rw [hu] at h; cases h
  | some a =>
      rcases unique_implies_rc_eq_one hwf hu hsrcEq with ⟨c, hc, hcal, _⟩
      simp only [stepLowered, hsrcEq, heapWriteInPlace, hc, hcal, ↓reduceIte, Option.map_some, Option.some.injEq] at hstep; subst hstep
      have hawNe : aw ≠ a := fun heq => hwne (unique_zero_aliasing hwf hu hsrcEq (heq ▸ hw)).symm
      exact ⟨by simp [envSet_other _ hwdst, envSet_other _ hwne, hw], by simp [cellSet_other _ hawNe]⟩

theorem unique_free_direct_non_interference {dom : List ValId} {st st' : State} {uenv : UEnv}
    {v w : ValId} {aw : Addr} (hwf : WellFormed dom st uenv) (hu : uenv v = some .unique)
    (hstep : stepLowered st (.lFreeDirect v) = some st') (hwne : w ≠ v) (hw : st.env w = some aw) :
    st'.env w = some aw ∧ st'.heap.cells aw = st.heap.cells aw := by
  cases hvEq : st.env v with
  | none => have h := (hwf.domAgree v).mp hvEq; rw [hu] at h; cases h
  | some a =>
      rcases unique_implies_rc_eq_one hwf hu hvEq with ⟨c, hc, hcal, _⟩
      simp only [stepLowered, hvEq, heapFreeDirect, hc, hcal, ↓reduceIte, Option.map_some, Option.some.injEq] at hstep; subst hstep
      have hawNe : aw ≠ a := fun heq => hwne (unique_zero_aliasing hwf hu hvEq (heq ▸ hw)).symm
      exact ⟨by simp [envSet_other _ hwne, hw], by simp [cellSet_other _ hawNe]⟩

def sharedAliasState : State :=
  { heap := { nextAddr := 1, cells := cellSet (fun _ => none) 0 (some { rc := 2, payload := 10, alive := true }) }
    env := envSet (envSet (fun _ => none) 0 (some 0)) 1 (some 0) }

theorem shared_inplace_unsound_counterexample :
    ∃ stBad stGood,
      stepLowered sharedAliasState (.lInPlaceUpdate 0 2 (· + 1)) = some stBad ∧
      stepPerceus sharedAliasState (.update 0 2 (· + 1)) = some stGood ∧
      stBad.heap.cells 0 = some { rc := 2, payload := 11, alive := true } ∧
      stGood.heap.cells 0 = some { rc := 1, payload := 10, alive := true } ∧
      stBad.heap.cells 0 ≠ stGood.heap.cells 0 :=
  ⟨_, _, rfl, rfl, rfl, rfl, fun h => by cases h⟩

theorem shared_free_direct_unsound_counterexample :
    ∃ stBad stGood,
      stepLowered sharedAliasState (.lFreeDirect 0) = some stBad ∧
      stepPerceus sharedAliasState (.drop 0) = some stGood ∧
      ¬ NoUAF stBad ∧ stGood.heap.cells 0 = some { rc := 1, payload := 10, alive := true } := by
  refine ⟨_, _, rfl, rfl, ?_, rfl⟩; intro hnouaf
  rcases hnouaf 1 0 rfl with ⟨c, hc, halive, _⟩
  have hcEq : c = { rc := 0, payload := 10, alive := false } := Option.some.inj hc.symm
  rw [hcEq] at halive; cases halive

end ZedVerify.BeyondPerceusStaticUniqueElimSound
