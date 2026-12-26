/-
  Wave 68 — Zero-Trust Soundness of Beyond-Perceus Static Uniqueness (Card == 1)
  Header-Free Linear Allocation (`verify/lean/BeyondPerceusCard1HeaderFreeLinearSound.lean`).
  Proves soundness of lowering statically unique (`Card == 1`) allocations from RcHeader-boxed
  Perceus RC to header-free linear allocation: zero RcHeader overhead, zero RC branches/COW copies,
  exact single-deallocation (`countGet deallocs a = 1` iff `a < nextAddr`), zero leaks, zero UAF.
  Pure Lean 4 `Init`; zero imports, zero `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`.
-/
namespace BeyondPerceusCard1

/-! ## 1. Cardinality Lattice (`Card`) and RcHeader Layout Overhead Model -/
inductive Card where | zero | one | many deriving DecidableEq, Repr
namespace Card
def le : Card → Card → Prop | .zero, _ => True | .one, .one => True | .one, .many => True | .many, .many => True | _, _ => False
def join : Card → Card → Card | .zero, c => c | c, .zero => c | .one, .one => .one | _, _ => .many
def add : Card → Card → Card | .zero, c => c | c, .zero => c | _, _ => .many
theorem le_refl (c : Card) : le c c := by cases c <;> trivial
theorem le_antisymm {a b : Card} (h1 : le a b) (h2 : le b a) : a = b := by cases a <;> cases b <;> first | rfl | exact False.elim h1 | exact False.elim h2
theorem le_trans {a b c : Card} (h1 : le a b) (h2 : le b c) : le a c := by cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim h1 | exact False.elim h2
theorem join_comm (a b : Card) : join a b = join b a := by cases a <;> cases b <;> rfl
theorem join_assoc (a b c : Card) : join (join a b) c = join a (join b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem join_lub {a b c : Card} (h1 : le a c) (h2 : le b c) : le (join a b) c := by cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim h1 | exact False.elim h2
theorem add_comm (a b : Card) : add a b = add b a := by cases a <;> cases b <;> rfl
theorem add_one_one_many : add .one .one = .many := rfl
end Card

def rcHeaderBytes : Nat := 16
inductive AllocLayout where | rcBoxed | headerFreeLinear deriving DecidableEq, Repr
def headerBytes : AllocLayout → Nat | .rcBoxed => rcHeaderBytes | .headerFreeLinear => 0
def allocFootprint (lay : AllocLayout) (b : Nat) : Nat := headerBytes lay + b
def layoutOfCard : Card → AllocLayout | .one => .headerFreeLinear | _ => .rcBoxed
theorem card1_headerBytes_zero : headerBytes (layoutOfCard .one) = 0 := rfl
theorem card1_allocFootprint_exact (b : Nat) : allocFootprint (layoutOfCard .one) b = b := by simp [allocFootprint, layoutOfCard, headerBytes]
theorem card1_saves_rcHeader (b : Nat) : allocFootprint (layoutOfCard .one) b + rcHeaderBytes = allocFootprint .rcBoxed b := by
  simp [allocFootprint, layoutOfCard, headerBytes, Nat.add_comm]

/-! ## 2. Finite Association Maps, Source IR, Static Checker, and Lowering -/
abbrev Var := Nat
abbrev Addr := Nat
abbrev Payload := Nat
def mapGet {α : Type} : List (Nat × α) → Nat → Option α | [], _ => none | (k, v) :: r, q => if k == q then some v else mapGet r q
def mapDel {α : Type} : List (Nat × α) → Nat → List (Nat × α) | [], _ => [] | (k, v) :: r, q => if k == q then mapDel r q else (k, v) :: mapDel r q
def mapPut {α : Type} (m : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) := (k, v) :: mapDel m k
def countGet (m : List (Addr × Nat)) (a : Addr) : Nat := (mapGet m a).getD 0
def countInc (m : List (Addr × Nat)) (a : Addr) : List (Addr × Nat) := mapPut m a (countGet m a + 1)

theorem mapGet_del_eq {α : Type} (m : List (Nat × α)) (k : Nat) : mapGet (mapDel m k) k = none := by
  induction m with | nil => rfl | cons kv r ih => rcases kv with ⟨k', v⟩; by_cases h : k' = k <;> simp [mapDel, mapGet, h, ih]
theorem mapGet_del_ne {α : Type} (m : List (Nat × α)) {k q : Nat} (hne : q ≠ k) : mapGet (mapDel m k) q = mapGet m q := by
  induction m with
  | nil => rfl
  | cons kv r ih =>
    rcases kv with ⟨k', v⟩; by_cases hk : k' = k; { subst hk; simp [mapDel, mapGet, beq_false_of_ne (Ne.symm hne), ih] }
    by_cases hq : k' = q <;> simp [mapDel, mapGet, hk, hq, hne, ih]
theorem mapGet_put_eq {α : Type} (m : List (Nat × α)) (k : Nat) (v : α) : mapGet (mapPut m k v) k = some v := by simp [mapPut, mapGet]
theorem mapGet_put_ne {α : Type} (m : List (Nat × α)) {k q : Nat} (hne : q ≠ k) (v : α) :
    mapGet (mapPut m k v) q = mapGet m q := by simp [mapPut, mapGet, beq_false_of_ne (Ne.symm hne), mapGet_del_ne m hne]
theorem countGet_inc_eq (m : List (Addr × Nat)) (a : Addr) : countGet (countInc m a) a = countGet m a + 1 := by simp [countInc, countGet, mapGet_put_eq]
theorem countGet_inc_ne (m : List (Addr × Nat)) {a b : Addr} (hne : b ≠ a) : countGet (countInc m a) b = countGet m b := by
  simp [countInc, countGet, mapGet_put_ne m hne]

inductive SrcOp where
  | alloc (dst : Var) (payloadBytes : Nat) (initVal : Payload)
  | dup (dst src : Var) | move (dst src : Var) | read (src : Var)
  | cowUpdate (dst src : Var) (delta : Payload) | drop (src : Var)
  deriving DecidableEq, Repr
inductive LinOp where
  | allocRaw (dst : Var) (payloadBytes : Nat) (initVal : Payload)
  | moveRaw (dst src : Var) | readRaw (src : Var)
  | directMutate (dst src : Var) (delta : Payload) | directFree (src : Var)
  deriving DecidableEq, Repr

def varDel : List Var → Var → List Var | [], _ => [] | v :: r, x => if v == x then varDel r x else v :: varDel r x
theorem mem_varDel_iff (xs : List Var) (x y : Var) : y ∈ varDel xs x ↔ y ∈ xs ∧ y ≠ x := by
  induction xs with
  | nil => simp [varDel]
  | cons v r ih =>
    by_cases hv : v = x
    · subst hv; simp only [varDel, beq_self_eq_true, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun ⟨hy, hne⟩ => ⟨Or.inr hy, hne⟩, fun ⟨h, hne⟩ => ⟨h.resolve_left hne, hne⟩⟩
    · simp only [varDel, beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hv⟩) (fun ⟨hy, hne⟩ => ⟨Or.inr hy, hne⟩),
             fun ⟨h, hne⟩ => h.elim Or.inl (fun hy => Or.inr ⟨hy, hne⟩)⟩

def checkCard1Op (live : List Var) : SrcOp → Option (List Var)
  | .alloc dst _ _ => if dst ∈ live then none else some (dst :: live)
  | .dup _ _ => none
  | .move dst src | .cowUpdate dst src _ =>
      if src ∈ live then let l' := varDel live src; if dst ∈ l' then none else some (dst :: l') else none
  | .read src => if src ∈ live then some live else none
  | .drop src => if src ∈ live then some (varDel live src) else none
def checkCard1Prog : List Var → List SrcOp → Option (List Var)
  | live, [] => some live
  | live, op :: rest => match checkCard1Op live op with | none => none | some l' => checkCard1Prog l' rest
def lowerCard1Op : SrcOp → Option LinOp
  | .alloc dst b v => some (.allocRaw dst b v) | .dup _ _ => none
  | .move dst src => some (.moveRaw dst src) | .read src => some (.readRaw src)
  | .cowUpdate dst src d => some (.directMutate dst src d) | .drop src => some (.directFree src)
def lowerCard1Prog : List SrcOp → Option (List LinOp)
  | [] => some []
  | op :: rest => match lowerCard1Op op, lowerCard1Prog rest with | some lop, some lrest => some (lop :: lrest) | _, _ => none

theorem checkCard1Op_lower_some {live live' : List Var} {op : SrcOp} (h : checkCard1Op live op = some live') :
    ∃ lop, lowerCard1Op op = some lop := by cases op <;> simp [checkCard1Op, lowerCard1Op] at h ⊢
theorem checkCard1Prog_lower_some {live live' : List Var} {prog : List SrcOp} (h : checkCard1Prog live prog = some live') :
    ∃ lprog, lowerCard1Prog prog = some lprog := by
  induction prog generalizing live with
  | nil => exact ⟨[], rfl⟩
  | cons op rest ih =>
    simp only [checkCard1Prog] at h; cases hop : checkCard1Op live op with
    | none => simp [hop] at h
    | some mid =>
      simp [hop] at h; obtain ⟨lop, hlop⟩ := checkCard1Op_lower_some hop
      obtain ⟨lrest, hlrest⟩ := ih h; exact ⟨lop :: lrest, by simp [lowerCard1Prog, hlop, hlrest]⟩

/-! ## 3. Baseline Perceus RC Machine vs. Header-Free Linear Machine -/
structure RcCell where
  rc : Nat
  payloadBytes : Nat
  val : Payload
  deriving DecidableEq, Repr
/-- Header-free heap cell: stores ONLY raw payload bytes & value, with zero `rc` header. -/
structure RawCell where
  payloadBytes : Nat
  val : Payload
  deriving DecidableEq, Repr
structure MachineState (Cell : Type) where
  env : List (Var × Addr)
  heap : List (Addr × Cell)
  nextAddr : Addr
  headerBytesTotal : Nat
  rcBranches : Nat
  cowCopies : Nat
  deallocs : List (Addr × Nat)
  uafFaults : Nat
  readLog : List Payload
  deriving DecidableEq, Repr

abbrev RcState := MachineState RcCell
abbrev LinState := MachineState RawCell
def initState (Cell : Type) : MachineState Cell := ⟨[], [], 0, 0, 0, 0, [], 0, []⟩
def bumpUaf {C : Type} (st : MachineState C) : MachineState C := { st with uafFaults := st.uafFaults + 1 }
def withCell {C : Type} (st : MachineState C) (src : Var) (f : Addr → C → MachineState C) : MachineState C :=
  match mapGet st.env src with | none => bumpUaf st | some a => match mapGet st.heap a with | none => bumpUaf st | some c => f a c

def stepRc (st : RcState) : SrcOp → RcState
  | .alloc dst b v => { st with env := mapPut st.env dst st.nextAddr, heap := mapPut st.heap st.nextAddr ⟨1, b, v⟩,
                                nextAddr := st.nextAddr + 1, headerBytesTotal := st.headerBytesTotal + rcHeaderBytes }
  | .dup dst src => withCell st src fun a c => { st with env := mapPut st.env dst a, heap := mapPut st.heap a { c with rc := c.rc + 1 } }
  | .move dst src => match mapGet st.env src with | none => bumpUaf st | some a => { st with env := mapPut (mapDel st.env src) dst a }
  | .read src => withCell st src fun _ c => { st with readLog := st.readLog ++ [c.val] }
  | .cowUpdate dst src d => withCell st src fun a c =>
      if c.rc == 1 then
        { st with env := mapPut (mapDel st.env src) dst a, heap := mapPut st.heap a { c with val := c.val + d }, rcBranches := st.rcBranches + 1 }
      else
        { st with env := mapPut (mapDel st.env src) dst st.nextAddr,
                  heap := mapPut (mapPut st.heap a { c with rc := c.rc - 1 }) st.nextAddr ⟨1, c.payloadBytes, c.val + d⟩,
                  nextAddr := st.nextAddr + 1, headerBytesTotal := st.headerBytesTotal + rcHeaderBytes,
                  rcBranches := st.rcBranches + 1, cowCopies := st.cowCopies + 1 }
  | .drop src => withCell st src fun a c =>
      if c.rc == 1 then
        { st with env := mapDel st.env src, heap := mapDel st.heap a, rcBranches := st.rcBranches + 1, deallocs := countInc st.deallocs a }
      else
        { st with env := mapDel st.env src, heap := mapPut st.heap a { c with rc := c.rc - 1 }, rcBranches := st.rcBranches + 1 }

def stepLin (st : LinState) : LinOp → LinState
  | .allocRaw dst b v => { st with env := mapPut st.env dst st.nextAddr, heap := mapPut st.heap st.nextAddr ⟨b, v⟩, nextAddr := st.nextAddr + 1 }
  | .moveRaw dst src => match mapGet st.env src with | none => bumpUaf st | some a => { st with env := mapPut (mapDel st.env src) dst a }
  | .readRaw src => withCell st src fun _ c => { st with readLog := st.readLog ++ [c.val] }
  | .directMutate dst src d => withCell st src fun a c => { st with env := mapPut (mapDel st.env src) dst a, heap := mapPut st.heap a { c with val := c.val + d } }
  | .directFree src => withCell st src fun a _ => { st with env := mapDel st.env src, heap := mapDel st.heap a, deallocs := countInc st.deallocs a }

def execRc (st : RcState) : List SrcOp → RcState | [] => st | op :: r => execRc (stepRc st op) r
def execLin (st : LinState) : List LinOp → LinState | [] => st | op :: r => execLin (stepLin st op) r

/-! ## 4. Simulation Invariant, Lockstep Bisimulation, and Master Soundness -/
def stripRc (c : RcCell) : RawCell := ⟨c.payloadBytes, c.val⟩
structure LinearInv (live : List Var) (rcSt : RcState) (linSt : LinState) : Prop where
  sync : rcSt.env = linSt.env ∧ rcSt.nextAddr = linSt.nextAddr ∧ rcSt.deallocs = linSt.deallocs ∧ rcSt.readLog = linSt.readLog
  liveDom : ∀ x, (mapGet rcSt.env x).isSome ↔ x ∈ live
  envInj : ∀ x y a, mapGet rcSt.env x = some a → mapGet rcSt.env y = some a → x = y
  heapSim : ∀ a, (mapGet rcSt.heap a).map stripRc = mapGet linSt.heap a
  rcIsOne : ∀ a c, mapGet rcSt.heap a = some c → c.rc = 1
  envLive : ∀ x a, mapGet rcSt.env x = some a → (mapGet rcSt.heap a).isSome
  heapOwned : ∀ a, (mapGet rcSt.heap a).isSome → ∃ x, mapGet rcSt.env x = some a
  heapFresh : ∀ a, (mapGet rcSt.heap a).isSome → a < rcSt.nextAddr
  deallocFresh : ∀ a, countGet rcSt.deallocs a > 0 → a < rcSt.nextAddr
  liveNotFreed : ∀ a, (mapGet rcSt.heap a).isSome → countGet rcSt.deallocs a = 0
  allocPartition : ∀ a, a < rcSt.nextAddr → (mapGet rcSt.heap a).isSome ∨ countGet rcSt.deallocs a = 1
  rcHeaderExact : rcSt.headerBytesTotal = rcHeaderBytes * rcSt.nextAddr
  linZero : linSt.headerBytesTotal = 0 ∧ linSt.rcBranches = 0 ∧ linSt.cowCopies = 0 ∧ linSt.uafFaults = 0 ∧ rcSt.cowCopies = 0 ∧ rcSt.uafFaults = 0

theorem linearInv_init : LinearInv [] (initState RcCell) (initState RawCell) :=
  { sync := ⟨rfl, rfl, rfl, rfl⟩, liveDom := fun _ => by simp [initState, mapGet],
    envInj := fun _ _ _ h => by simp [initState, mapGet] at h, heapSim := fun _ => rfl,
    rcIsOne := fun _ _ h => by simp [initState, mapGet] at h, envLive := fun _ _ h => by simp [initState, mapGet] at h,
    heapOwned := fun _ h => by simp [initState, mapGet] at h, heapFresh := fun _ h => by simp [initState, mapGet] at h,
    deallocFresh := fun _ h => by simp [initState, countGet, mapGet] at h,
    liveNotFreed := fun _ h => by simp [initState, mapGet] at h, allocPartition := fun _ h => by simp [initState] at h,
    rcHeaderExact := rfl, linZero := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ }

private theorem lookup_live_pair {l : List Var} {r : RcState} {s : LinState} (inv : LinearInv l r s)
    {x : Var} (hx : x ∈ l) : ∃ a c, mapGet r.env x = some a ∧ mapGet r.heap a = some c ∧
      c.rc = 1 ∧ mapGet s.env x = some a ∧ mapGet s.heap a = some (stripRc c) := by
  have hs := (inv.liveDom x).2 hx
  cases ha : mapGet r.env x with
  | none => simp [ha] at hs
  | some a =>
    have hh := inv.envLive x a ha
    cases hc : mapGet r.heap a with
    | none => simp [hc] at hh
    | some c => have hsim := inv.heapSim a; simp [hc] at hsim; exact ⟨a, c, rfl, hc, inv.rcIsOne a c hc, inv.sync.1 ▸ ha, hsim.symm⟩

private theorem transfer_liveDom {env : List (Var × Addr)} {live : List Var} {dst src : Var} {a0 : Addr}
    (hdom : ∀ x, (mapGet env x).isSome ↔ x ∈ live) (x : Var) :
    (mapGet (mapPut (mapDel env src) dst a0) x).isSome ↔ x ∈ dst :: varDel live src := by
  by_cases hxd : x = dst; { subst hxd; simp [mapGet_put_eq] }
  by_cases hxs : x = src; { subst hxs; simp [mapGet_put_ne _ hxd, mapGet_del_eq, mem_varDel_iff, hxd] }
  simp [mapGet_put_ne _ hxd, mapGet_del_ne _ hxs, hdom x, mem_varDel_iff, hxd, hxs]

private theorem transfer_envInj {env : List (Var × Addr)} {dst src : Var} {a0 : Addr}
    (hinj : ∀ x y a, mapGet env x = some a → mapGet env y = some a → x = y) (ha0 : mapGet env src = some a0)
    (x y : Var) (a : Addr) (hx : mapGet (mapPut (mapDel env src) dst a0) x = some a)
    (hy : mapGet (mapPut (mapDel env src) dst a0) y = some a) : x = y := by
  by_cases hxd : x = dst <;> by_cases hyd : y = dst
  · exact hxd.trans hyd.symm
  · subst hxd; simp [mapGet_put_eq] at hx; subst hx; simp [mapGet_put_ne _ hyd] at hy
    by_cases hys : y = src; { subst hys; simp [mapGet_del_eq] at hy }; simp [mapGet_del_ne _ hys] at hy; exact False.elim (hys (hinj y src a0 hy ha0))
  · subst hyd; simp [mapGet_put_eq] at hy; subst hy; simp [mapGet_put_ne _ hxd] at hx
    by_cases hxs : x = src; { subst hxs; simp [mapGet_del_eq] at hx }; simp [mapGet_del_ne _ hxs] at hx; exact False.elim (hxs (hinj x src a0 hx ha0))
  · simp [mapGet_put_ne _ hxd] at hx; simp [mapGet_put_ne _ hyd] at hy
    by_cases hxs : x = src; { subst hxs; simp [mapGet_del_eq] at hx }
    by_cases hys : y = src; { subst hys; simp [mapGet_del_eq] at hy }
    simp [mapGet_del_ne _ hxs] at hx; simp [mapGet_del_ne _ hys] at hy; exact hinj x y a hx hy

private theorem transfer_owned {env : List (Var × Addr)} {live : List Var} {dst src : Var} {a0 a : Addr}
    (hdom : ∀ x, (mapGet env x).isSome ↔ x ∈ live) (ha0 : mapGet env src = some a0)
    (hdstNot : dst ∉ varDel live src) (hex : ∃ x, mapGet env x = some a) :
    ∃ x, mapGet (mapPut (mapDel env src) dst a0) x = some a := by
  obtain ⟨x, hx⟩ := hex; by_cases hxs : x = src; { subst hxs; cases hx.symm.trans ha0; exact ⟨dst, mapGet_put_eq _ _ _⟩ }
  have hxd : x ≠ dst := fun h => hdstNot ((mem_varDel_iff live src dst).2 ⟨(hdom dst).1 (by simp [h ▸ hx]), fun e => hxs (h.trans e)⟩)
  exact ⟨x, by simp [mapGet_put_ne _ hxd, mapGet_del_ne _ hxs, hx]⟩

theorem step_bisim {live live' : List Var} {op : SrcOp} {lop : LinOp} {rcSt : RcState} {linSt : LinState}
    (inv : LinearInv live rcSt linSt) (hchk : checkCard1Op live op = some live')
    (hlo : lowerCard1Op op = some lop) : LinearInv live' (stepRc rcSt op) (stepLin linSt lop) := by
  rcases inv.sync with ⟨hEnv, hNext, hDealloc, hRead⟩
  cases op with
  | alloc dst b v =>
    simp only [checkCard1Op] at hchk; split at hchk; { cases hchk }
    rename_i hnot; cases hchk; simp only [lowerCard1Op] at hlo; cases hlo
    have hfh : mapGet rcSt.heap rcSt.nextAddr = none := by
      cases h : mapGet rcSt.heap rcSt.nextAddr with
      | none => rfl | some _ => exact False.elim (Nat.lt_irrefl _ (inv.heapFresh _ (by rw [h]; rfl)))
    have hfd : countGet rcSt.deallocs rcSt.nextAddr = 0 := by
      cases h : countGet rcSt.deallocs rcSt.nextAddr with
      | zero => rfl | succ n => exact False.elim (Nat.lt_irrefl _ (inv.deallocFresh _ (by rw [h]; exact Nat.succ_pos n)))
    simp only [stepRc, stepLin]
    refine { inv with
      sync := ⟨by rw [hEnv, hNext], by rw [hNext], hDealloc, hRead⟩
      liveDom := fun x => by by_cases hx : x = dst <;> simp [hx, mapGet_put_eq, mapGet_put_ne, inv.liveDom x]
      envInj := fun x y a hx hy => by
        by_cases hxd : x = dst <;> by_cases hyd : y = dst
        · exact hxd.trans hyd.symm
        · subst hxd; simp [mapGet_put_eq] at hx; subst hx; simp [mapGet_put_ne _ hyd] at hy; have := inv.envLive y _ hy; simp [hfh] at this
        · subst hyd; simp [mapGet_put_eq] at hy; subst hy; simp [mapGet_put_ne _ hxd] at hx; have := inv.envLive x _ hx; simp [hfh] at this
        · simp [mapGet_put_ne _ hxd] at hx; simp [mapGet_put_ne _ hyd] at hy; exact inv.envInj x y a hx hy
      heapSim := fun a => by by_cases ha : a = rcSt.nextAddr; { subst ha; simp [hNext, mapGet_put_eq, stripRc] }; simp [mapGet_put_ne _ ha, mapGet_put_ne _ (hNext ▸ ha), inv.heapSim a]
      rcIsOne := fun a c hc => by by_cases ha : a = rcSt.nextAddr; { subst ha; simp [mapGet_put_eq] at hc; cases hc; rfl }; simp [mapGet_put_ne _ ha] at hc; exact inv.rcIsOne a c hc
      envLive := fun x a hx => by
        by_cases hxd : x = dst; { subst hxd; simp [mapGet_put_eq] at hx; subst hx; simp [mapGet_put_eq] }
        simp [mapGet_put_ne _ hxd] at hx; have hne : a ≠ rcSt.nextAddr := fun h => by subst h; have := inv.envLive x _ hx; simp [hfh] at this
        simp [mapGet_put_ne _ hne, inv.envLive x a hx]
      heapOwned := fun a ha => by
        by_cases hna : a = rcSt.nextAddr; { subst hna; exact ⟨dst, mapGet_put_eq _ _ _⟩ }
        simp [mapGet_put_ne _ hna] at ha; obtain ⟨x, hx⟩ := inv.heapOwned a ha
        have hxd : x ≠ dst := fun h => hnot ((inv.liveDom dst).1 (by simp [h ▸ hx])); exact ⟨x, by simp [mapGet_put_ne _ hxd, hx]⟩
      heapFresh := fun a ha => by by_cases hna : a = rcSt.nextAddr; { subst hna; exact Nat.lt_succ_self _ }; simp [mapGet_put_ne _ hna] at ha; exact Nat.lt_succ_of_lt (inv.heapFresh a ha)
      deallocFresh := fun a ha => Nat.lt_succ_of_lt (inv.deallocFresh a ha)
      liveNotFreed := fun a ha => by by_cases hna : a = rcSt.nextAddr; { subst hna; exact hfd }; simp [mapGet_put_ne _ hna] at ha; exact inv.liveNotFreed a ha
      allocPartition := fun a hlt => by
        by_cases hna : a = rcSt.nextAddr; { subst hna; left; simp [mapGet_put_eq] }
        rcases inv.allocPartition a (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hna) with hl | hd; { left; simp [mapGet_put_ne _ hna, hl] }; exact Or.inr hd
      rcHeaderExact := by rw [inv.rcHeaderExact, Nat.mul_add, Nat.mul_one] }
  | dup _ _ => simp [checkCard1Op] at hchk
  | move dst src =>
    simp only [checkCard1Op] at hchk; split at hchk
    · rename_i hsrc; split at hchk; { cases hchk }
      rename_i hdstNot; cases hchk; simp only [lowerCard1Op] at hlo; cases hlo
      obtain ⟨a0, _, ha0, _, _, ha0L, _⟩ := lookup_live_pair inv hsrc
      simp only [stepRc, stepLin, ha0, ha0L]
      refine { inv with
        sync := ⟨by rw [hEnv], hNext, hDealloc, hRead⟩
        liveDom := transfer_liveDom inv.liveDom, envInj := transfer_envInj inv.envInj ha0
        envLive := fun x a hx => by
          by_cases hxd : x = dst; { subst hxd; simp [mapGet_put_eq] at hx; subst hx; exact inv.envLive src a0 ha0 }
          simp [mapGet_put_ne _ hxd] at hx; by_cases hxs : x = src; { subst hxs; simp [mapGet_del_eq] at hx }
          simp [mapGet_del_ne _ hxs] at hx; exact inv.envLive x a hx
        heapOwned := fun a ha => transfer_owned inv.liveDom ha0 hdstNot (inv.heapOwned a ha) }
    · cases hchk
  | read src =>
    simp only [checkCard1Op] at hchk; split at hchk
    · rename_i hsrc; cases hchk; simp only [lowerCard1Op] at hlo; cases hlo
      obtain ⟨_, _, ha0, hc0, _, ha0L, hc0L⟩ := lookup_live_pair inv hsrc
      simp only [stepRc, stepLin, withCell, ha0, ha0L, hc0, hc0L]
      exact { inv with sync := ⟨hEnv, hNext, hDealloc, by simp [stripRc, hRead]⟩ }
    · cases hchk
  | cowUpdate dst src d =>
    simp only [checkCard1Op] at hchk; split at hchk
    · rename_i hsrc; split at hchk; { cases hchk }
      rename_i hdstNot; cases hchk; simp only [lowerCard1Op] at hlo; cases hlo
      obtain ⟨a0, c0, ha0, hc0, hrc1, ha0L, hc0L⟩ := lookup_live_pair inv hsrc
      simp only [stepRc, stepLin, withCell, ha0, ha0L, hc0, hc0L, hrc1, beq_self_eq_true, ↓reduceIte]
      refine { inv with
        sync := ⟨by rw [hEnv], hNext, hDealloc, hRead⟩
        liveDom := transfer_liveDom inv.liveDom, envInj := transfer_envInj inv.envInj ha0
        heapSim := fun a => by by_cases ha : a = a0 <;> simp [ha, mapGet_put_eq, mapGet_put_ne, stripRc, inv.heapSim a]
        rcIsOne := fun a c hc => by by_cases ha : a = a0; { subst ha; simp [mapGet_put_eq] at hc; cases hc; rfl }; simp [mapGet_put_ne _ ha] at hc; exact inv.rcIsOne a c hc
        envLive := fun x a hx => by
          by_cases hxd : x = dst; { subst hxd; simp [mapGet_put_eq] at hx; subst hx; simp [mapGet_put_eq] }
          simp [mapGet_put_ne _ hxd] at hx; by_cases hxs : x = src; { subst hxs; simp [mapGet_del_eq] at hx }
          simp [mapGet_del_ne _ hxs] at hx; by_cases ha : a = a0 <;> simp [ha, mapGet_put_eq, mapGet_put_ne, inv.envLive x a hx]
        heapOwned := fun a ha => by
          by_cases haeq : a = a0; { subst haeq; exact ⟨dst, mapGet_put_eq _ _ _⟩ }
          simp [mapGet_put_ne _ haeq] at ha; exact transfer_owned inv.liveDom ha0 hdstNot (inv.heapOwned a ha)
        heapFresh := fun a ha => by by_cases haeq : a = a0; { subst haeq; exact inv.heapFresh a (by rw [hc0]; rfl) }; simp [mapGet_put_ne _ haeq] at ha; exact inv.heapFresh a ha
        liveNotFreed := fun a ha => by by_cases haeq : a = a0; { subst haeq; exact inv.liveNotFreed a (by rw [hc0]; rfl) }; simp [mapGet_put_ne _ haeq] at ha; exact inv.liveNotFreed a ha
        allocPartition := fun a hlt => by by_cases haeq : a = a0; { subst haeq; left; simp [mapGet_put_eq] }; simp [mapGet_put_ne _ haeq]; exact inv.allocPartition a hlt }
    · cases hchk
  | drop src =>
    simp only [checkCard1Op] at hchk; split at hchk
    · rename_i hsrc; cases hchk; simp only [lowerCard1Op] at hlo; cases hlo
      obtain ⟨a0, c0, ha0, hc0, hrc1, ha0L, hc0L⟩ := lookup_live_pair inv hsrc
      have hnf0 : countGet rcSt.deallocs a0 = 0 := inv.liveNotFreed a0 (by rw [hc0]; rfl)
      simp only [stepRc, stepLin, withCell, ha0, ha0L, hc0, hc0L, hrc1, beq_self_eq_true, ↓reduceIte]
      refine { inv with
        sync := ⟨by rw [hEnv], hNext, by rw [hDealloc], hRead⟩
        liveDom := fun x => by by_cases hxs : x = src <;> simp [hxs, mapGet_del_eq, mapGet_del_ne, inv.liveDom x, mem_varDel_iff]
        envInj := fun x y a hx hy => by
          by_cases hxs : x = src; { subst hxs; simp [mapGet_del_eq] at hx }
          by_cases hys : y = src; { subst hys; simp [mapGet_del_eq] at hy }
          simp [mapGet_del_ne _ hxs] at hx; simp [mapGet_del_ne _ hys] at hy; exact inv.envInj x y a hx hy
        heapSim := fun a => by by_cases ha : a = a0 <;> simp [ha, mapGet_del_eq, mapGet_del_ne, inv.heapSim a]
        rcIsOne := fun a c hc => by by_cases ha : a = a0; { subst ha; simp [mapGet_del_eq] at hc }; simp [mapGet_del_ne _ ha] at hc; exact inv.rcIsOne a c hc
        envLive := fun x a hx => by
          by_cases hxs : x = src; { subst hxs; simp [mapGet_del_eq] at hx }
          simp [mapGet_del_ne _ hxs] at hx; have ha : a ≠ a0 := fun h => hxs (inv.envInj x src a0 (h ▸ hx) ha0); simp [mapGet_del_ne _ ha, inv.envLive x a hx]
        heapOwned := fun a ha => by
          by_cases haeq : a = a0; { subst haeq; simp [mapGet_del_eq] at ha }
          simp [mapGet_del_ne _ haeq] at ha; obtain ⟨x, hx⟩ := inv.heapOwned a ha
          have hxs : x ≠ src := fun h => haeq (Option.some.inj ((h ▸ hx).symm.trans ha0)); exact ⟨x, by simp [mapGet_del_ne _ hxs, hx]⟩
        heapFresh := fun a ha => by by_cases haeq : a = a0; { subst haeq; simp [mapGet_del_eq] at ha }; simp [mapGet_del_ne _ haeq] at ha; exact inv.heapFresh a ha
        deallocFresh := fun a ha => by by_cases haeq : a = a0; { subst haeq; exact inv.heapFresh a (by rw [hc0]; rfl) }; rw [countGet_inc_ne _ haeq] at ha; exact inv.deallocFresh a ha
        liveNotFreed := fun a ha => by by_cases haeq : a = a0; { subst haeq; simp [mapGet_del_eq] at ha }; simp [mapGet_del_ne _ haeq] at ha; rw [countGet_inc_ne _ haeq]; exact inv.liveNotFreed a ha
        allocPartition := fun a hlt => by by_cases haeq : a = a0; { subst haeq; right; rw [countGet_inc_eq, hnf0] }; simp [mapGet_del_ne _ haeq, countGet_inc_ne _ haeq]; exact inv.allocPartition a hlt }
    · cases hchk

theorem exec_bisim {live live' : List Var} {prog : List SrcOp} {lprog : List LinOp}
    {rcSt : RcState} {linSt : LinState} (inv : LinearInv live rcSt linSt)
    (hchk : checkCard1Prog live prog = some live') (hlo : lowerCard1Prog prog = some lprog) :
    LinearInv live' (execRc rcSt prog) (execLin linSt lprog) := by
  induction prog generalizing live lprog rcSt linSt with
  | nil => simp [checkCard1Prog] at hchk; subst hchk; simp [lowerCard1Prog] at hlo; subst hlo; exact inv
  | cons op rest ih =>
    simp only [checkCard1Prog] at hchk; cases hop : checkCard1Op live op with
    | none => simp [hop] at hchk
    | some mid =>
      simp [hop] at hchk; simp only [lowerCard1Prog] at hlo; cases hlop : lowerCard1Op op with
      | none => simp [hlop] at hlo
      | some lop => cases hlrest : lowerCard1Prog rest with
        | none => simp [hlop, hlrest] at hlo
        | some lrest => simp [hlop, hlrest] at hlo; cases hlo; simp only [execRc, execLin]; exact ih (step_bisim inv hop hlop) hchk hlrest

/-- Master Soundness Theorem: every statically certified closed `Card == 1` program lowers to
    header-free linear IR with zero RcHeader overhead, zero RC branches/COW copies, exact
    observable & deallocation parity, exact single-deallocation, zero leaks, and zero UAF. -/
theorem card1_headerFree_sound {prog : List SrcOp} (hcert : checkCard1Prog [] prog = some []) :
    ∃ lprog, lowerCard1Prog prog = some lprog ∧
      let rcF := execRc (initState RcCell) prog; let linF := execLin (initState RawCell) lprog
      linF.headerBytesTotal = 0 ∧ linF.rcBranches = 0 ∧ linF.cowCopies = 0 ∧
      linF.readLog = rcF.readLog ∧ linF.deallocs = rcF.deallocs ∧
      (∀ a, a < linF.nextAddr → countGet linF.deallocs a = 1) ∧
      (∀ a, linF.nextAddr ≤ a → countGet linF.deallocs a = 0) ∧
      (∀ a, mapGet linF.heap a = none) ∧ linF.uafFaults = 0 ∧ rcF.uafFaults = 0 := by
  obtain ⟨lprog, hlo⟩ := checkCard1Prog_lower_some hcert
  have inv := exec_bisim linearInv_init hcert hlo
  have hEmptyRc : ∀ a, mapGet (execRc (initState RcCell) prog).heap a = none := fun a => by
    cases hg : mapGet (execRc (initState RcCell) prog).heap a with
    | none => rfl | some _ => obtain ⟨x, hx⟩ := inv.heapOwned a (by rw [hg]; rfl); cases (inv.liveDom x).1 (by simp [hx])
  have hEmptyLin : ∀ a, mapGet (execLin (initState RawCell) lprog).heap a = none := fun a => by rw [← inv.heapSim a, hEmptyRc a]; rfl
  rcases inv.sync with ⟨_, hNext, hDealloc, hRead⟩; rcases inv.linZero with ⟨hH, hB, hC, hU, _, hRU⟩
  refine ⟨lprog, hlo, hH, hB, hC, hRead.symm, hDealloc.symm, ?_, ?_, hEmptyLin, hU, hRU⟩
  · intro a hlt; rw [← hNext] at hlt; rw [← hDealloc]
    rcases inv.allocPartition a hlt with hl | hd; { simp [hEmptyRc a] at hl }; exact hd
  · intro a hge; rw [← hNext] at hge; rw [← hDealloc]
    cases hd : countGet (execRc (initState RcCell) prog).deallocs a with
    | zero => rfl | succ n => exact False.elim (Nat.not_lt.mpr hge (inv.deallocFresh a (by rw [hd]; exact Nat.succ_pos n)))

/-! ## 5. Executable Positive Witness, Counterexamples CE1–CE5, and Axiom Audit -/
theorem witness_card1_headerFree_pipeline :
    let prog : List SrcOp :=
      [ .alloc 0 64 10, .cowUpdate 0 0 5, .move 1 0, .read 1,
        .alloc 2 32 100, .cowUpdate 3 2 25, .read 3, .drop 1, .drop 3 ]
    let lprog := (lowerCard1Prog prog).getD []
    let rcF := execRc (initState RcCell) prog; let linF := execLin (initState RawCell) lprog
    checkCard1Prog [] prog = some [] ∧ lowerCard1Prog prog = some lprog ∧
    linF.headerBytesTotal = 0 ∧ rcF.headerBytesTotal = 32 ∧
    linF.rcBranches = 0 ∧ rcF.rcBranches = 4 ∧ linF.cowCopies = 0 ∧
    linF.readLog = [15, 125] ∧ linF.readLog = rcF.readLog ∧
    countGet linF.deallocs 0 = 1 ∧ countGet linF.deallocs 1 = 1 ∧ linF.uafFaults = 0 := by decide

theorem ce1_dup_breaks_card1_triggers_cow_and_header :
    let prog : List SrcOp := [ .alloc 0 64 10, .dup 1 0, .cowUpdate 2 0 5, .drop 1, .drop 2 ]
    let rcF := execRc (initState RcCell) prog
    checkCard1Prog [] prog = none ∧ rcF.cowCopies = 1 ∧ rcF.headerBytesTotal = 32 := by decide
theorem ce2_overwrite_live_var_leaks :
    let prog : List SrcOp := [ .alloc 0 64 10, .alloc 0 64 20, .drop 0 ]
    let rcF := execRc (initState RcCell) prog
    checkCard1Prog [] prog = none ∧ countGet rcF.deallocs 0 = 0 ∧ (mapGet rcF.heap 0).isSome = true := by decide
theorem ce3_missing_drop_leaks :
    let prog : List SrcOp := [ .alloc 0 64 10, .read 0 ]
    let rcF := execRc (initState RcCell) prog
    checkCard1Prog [] prog ≠ some [] ∧ countGet rcF.deallocs 0 = 0 ∧ (mapGet rcF.heap 0).isSome = true := by decide
theorem ce4_read_after_drop_uaf :
    let prog : List SrcOp := [ .alloc 0 64 10, .drop 0, .read 0 ]
    checkCard1Prog [] prog = none ∧ (execRc (initState RcCell) prog).uafFaults = 1 := by decide
theorem ce5_double_drop_faults :
    let prog : List SrcOp := [ .alloc 0 64 10, .drop 0, .drop 0 ]
    checkCard1Prog [] prog = none ∧ (execRc (initState RcCell) prog).uafFaults = 1 := by decide

/-- info: 'BeyondPerceusCard1.step_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_bisim
/-- info: 'BeyondPerceusCard1.exec_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_bisim
/-- info: 'BeyondPerceusCard1.card1_headerFree_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card1_headerFree_sound
end BeyondPerceusCard1
