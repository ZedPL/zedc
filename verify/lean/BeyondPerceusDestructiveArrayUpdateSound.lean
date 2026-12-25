/-
  Beyond-Perceus In-Place Array .set/.push Equivalence Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusDestructiveArrayUpdateSound.lean
  Zero-trust, pure Lean 4.36 formalization proving functional observational
  equivalence between pure functional persistent array updates and Beyond-Perceus
  reference-counted destructive in-place updates (`rc == 1`) vs. copy-on-write
  (`rc > 1`) across arbitrary chains of `.set`, `.push`, `.pop`, slice reads,
  aliasing (`dup`), deallocation (`drop`), and fresh array creation (`new`).
-/
namespace ZedVerify.BeyondPerceusDestructiveArrayUpdateSound

/-! ## Section 1: Pure Functional Persistent Array Model -/
abbrev Val := Nat
abbrev Addr := Nat
abbrev Var := Nat
abbrev Arr := List Val
def pureGet (a : Arr) (i : Nat) : Option Val := a[i]?
def pureSet (a : Arr) (i : Nat) (v : Val) : Arr := a.set i v
def purePush (a : Arr) (v : Val) : Arr := a ++ [v]
def purePop (a : Arr) : Arr × Option Val := (a.dropLast, a.getLast?)
def pureSlice (a : Arr) (lo hi : Nat) : Arr := (a.drop lo).take (hi - lo)
theorem pureSet_length (a : Arr) (i : Nat) (v : Val) :
    (pureSet a i v).length = a.length := by simp [pureSet]
theorem pureGet_pureSet_same {a : Arr} {i : Nat} (v : Val) (hi : i < a.length) :
    pureGet (pureSet a i v) i = some v := by simp [pureGet, pureSet, hi]
theorem pureGet_pureSet_other (a : Arr) {i j : Nat} (v : Val) (hne : j ≠ i) :
    pureGet (pureSet a i v) j = pureGet a j := by
  simp [pureGet, pureSet, List.getElem?_set_ne (Ne.symm hne)]
theorem pureSet_out_of_bounds {a : Arr} {i : Nat} (v : Val) (hge : a.length ≤ i) :
    pureSet a i v = a := by simp [pureSet, List.set_eq_of_length_le hge]
theorem purePush_length (a : Arr) (v : Val) :
    (purePush a v).length = a.length + 1 := by simp [purePush]
theorem pureGet_purePush_last (a : Arr) (v : Val) :
    pureGet (purePush a v) a.length = some v := by simp [pureGet, purePush]
theorem pureGet_purePush_lt {a : Arr} {i : Nat} (v : Val) (hi : i < a.length) :
    pureGet (purePush a v) i = pureGet a i := by
  simp [pureGet, purePush, List.getElem?_append_left hi]
theorem purePop_purePush (a : Arr) (v : Val) :
    purePop (purePush a v) = (a, some v) := by simp [purePop, purePush]
theorem pureSlice_length_le (a : Arr) (lo hi : Nat) : (pureSlice a lo hi).length ≤ hi - lo := by
  simp only [pureSlice, List.length_take]; exact Nat.min_le_left _ _
theorem pureGet_pureSlice (a : Arr) (lo hi k : Nat) (hk : k < hi - lo) :
    pureGet (pureSlice a lo hi) k = pureGet a (lo + k) := by
  simp [pureGet, pureSlice, List.getElem?_take_of_lt hk]
theorem pureSlice_pureSet_disjoint (a : Arr) (i lo hi : Nat) (v : Val)
    (hdisj : i < lo ∨ hi ≤ i) :
    pureSlice (pureSet a i v) lo hi = pureSlice a lo hi := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < hi - lo
  · have hne : lo + k ≠ i := by omega
    calc (pureSlice (pureSet a i v) lo hi)[k]?
        = pureGet (pureSet a i v) (lo + k) := pureGet_pureSlice _ lo hi k hk
      _ = pureGet a (lo + k) := pureGet_pureSet_other a v hne
      _ = (pureSlice a lo hi)[k]? := (pureGet_pureSlice a lo hi k hk).symm
  · have hle : hi - lo ≤ k := Nat.le_of_not_lt hk
    rw [List.getElem?_eq_none (Nat.le_trans (pureSlice_length_le _ _ _) hle),
        List.getElem?_eq_none (Nat.le_trans (pureSlice_length_le _ _ _) hle)]
theorem pureSlice_purePush_before (a : Arr) (lo hi : Nat) (v : Val) (hhi : hi ≤ a.length) :
    pureSlice (purePush a v) lo hi = pureSlice a lo hi := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < hi - lo
  · have hlt : lo + k < a.length := by omega
    calc (pureSlice (purePush a v) lo hi)[k]?
        = pureGet (purePush a v) (lo + k) := pureGet_pureSlice _ lo hi k hk
      _ = pureGet a (lo + k) := pureGet_purePush_lt v hlt
      _ = (pureSlice a lo hi)[k]? := (pureGet_pureSlice a lo hi k hk).symm
  · have hle : hi - lo ≤ k := Nat.le_of_not_lt hk
    rw [List.getElem?_eq_none (Nat.le_trans (pureSlice_length_le _ _ _) hle),
        List.getElem?_eq_none (Nat.le_trans (pureSlice_length_le _ _ _) hle)]

/-! ## Section 2: Perceus Reference-Counted Heap, Environment, and Invariants -/

/-- A reference-counted heap cell holding a persistent array buffer. -/
structure Cell where
  rc   : Nat
  data : Arr
deriving DecidableEq, Repr

/-- Perceus heap with monotonic fresh-address allocator. -/
structure Heap where
  cells    : Addr → Option Cell
  nextAddr : Addr
abbrev PureEnv := Var → Option Arr
abbrev RcEnv   := Var → Option Addr
def Heap.empty : Heap := { cells := fun _ => none, nextAddr := 0 }
def PureEnv.empty : PureEnv := fun _ => none
def RcEnv.empty : RcEnv := fun _ => none
def updatePure (σ : PureEnv) (x : Var) (ov : Option Arr) : PureEnv :=
  fun y => if y = x then ov else σ y
def updateRc (ρ : RcEnv) (x : Var) (oa : Option Addr) : RcEnv :=
  fun y => if y = x then oa else ρ y
def readVar (h : Heap) (ρ : RcEnv) (x : Var) : Option Arr :=
  match ρ x with
  | none => none
  | some a => (h.cells a).map Cell.data

/-- Count of live variable references in `dom` pointing to heap address `a`. -/
def envRefs (ρ : RcEnv) (dom : List Var) (a : Addr) : Nat :=
  (dom.filter (fun x => decide (ρ x = some a))).length
def addDom (dom : List Var) (x : Var) : List Var :=
  if x ∈ dom then dom else x :: dom
theorem mem_addDom {dom : List Var} {x y : Var} : y ∈ addDom dom x ↔ y = x ∨ y ∈ dom := by
  unfold addDom; by_cases hx : x ∈ dom
  · simp only [hx, ↓reduceIte]; exact ⟨Or.inr, fun h => h.elim (fun hEq => hEq ▸ hx) id⟩
  · simp only [hx, ↓reduceIte, List.mem_cons]
theorem addDom_nodup {dom : List Var} (hnd : dom.Nodup) (x : Var) : (addDom dom x).Nodup := by
  unfold addDom; by_cases hx : x ∈ dom
  · simp only [hx, ↓reduceIte]; exact hnd
  · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, hnd⟩
theorem envRefs_eq_zero_iff (ρ : RcEnv) (dom : List Var) (a : Addr) :
    envRefs ρ dom a = 0 ↔ ∀ x ∈ dom, ρ x ≠ some a := by
  unfold envRefs; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact ⟨fun h x hx hEq => h x hx (by simp [hEq]),
         fun h x hx hDec => h x hx (of_decide_eq_true hDec)⟩
theorem envRefs_pos_of_mem {ρ : RcEnv} {dom : List Var} {x : Var} {a : Addr}
    (hx : x ∈ dom) (hρ : ρ x = some a) :
    0 < envRefs ρ dom a := by
  cases h : envRefs ρ dom a with
  | zero => exact False.elim ((envRefs_eq_zero_iff ρ dom a).mp h x hx hρ)
  | succ k => exact Nat.succ_pos k
theorem envRefs_congr {ρ₁ ρ₂ : RcEnv} {dom : List Var} {a : Addr}
    (h : ∀ y ∈ dom, ρ₁ y = ρ₂ y) :
    envRefs ρ₁ dom a = envRefs ρ₂ dom a := by
  unfold envRefs; congr 1; exact List.filter_congr fun y hy => by rw [h y hy]

/-- Master reference-count conservation identity under single-variable environment update. -/
theorem envRefs_update (dom : List Var) (hnd : dom.Nodup) {x : Var} (hx : x ∈ dom)
    (ρ : RcEnv) (oa : Option Addr) (a : Addr) :
    envRefs (updateRc ρ x oa) dom a + (if ρ x = some a then 1 else 0) =
    envRefs ρ dom a + (if oa = some a then 1 else 0) := by
  induction dom with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hy_not_in, hnd_ys⟩
    rcases List.mem_cons.mp hx with rfl | hx_ys
    · have hfilt : ys.filter (fun z => decide (updateRc ρ x oa z = some a)) =
          ys.filter (fun z => decide (ρ z = some a)) :=
        List.filter_congr fun z hz => by simp [updateRc, show z ≠ x from fun h => hy_not_in (h ▸ hz)]
      have hupd : updateRc ρ x oa x = oa := by simp [updateRc]
      unfold envRefs; simp only [List.filter_cons, hupd, hfilt]
      by_cases h1 : oa = some a <;> by_cases h2 : ρ x = some a <;>
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
    · have hne : y ≠ x := fun h => hy_not_in (h ▸ hx_ys)
      have hupd : updateRc ρ x oa y = ρ y := by simp [updateRc, hne]
      have hih := ih hnd_ys hx_ys
      unfold envRefs at hih ⊢; simp only [List.filter_cons, hupd]
      by_cases hy : ρ y = some a <;>
        simp only [hy, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega

/-- Well-formedness invariant for a Perceus heap and environment over domain `dom`. -/
structure WfState (dom : List Var) (h : Heap) (ρ : RcEnv) : Prop where
  nodup      : dom.Nodup
  freshBound : ∀ a c, h.cells a = some c → a < h.nextAddr
  domClosed  : ∀ x, ρ x ≠ none → x ∈ dom
  noDangling : ∀ x a, ρ x = some a → ∃ c, h.cells a = some c
  rcExact    : ∀ a c, h.cells a = some c → c.rc = envRefs ρ dom a
  livePos    : ∀ a c, h.cells a = some c → 0 < c.rc
theorem wf_empty : WfState [] Heap.empty RcEnv.empty :=
  ⟨List.nodup_nil,
   fun _ _ h => by simp [Heap.empty] at h,
   fun _ h => by simp [RcEnv.empty] at h,
   fun _ _ h => by simp [RcEnv.empty] at h,
   fun _ _ h => by simp [Heap.empty] at h,
   fun _ _ h => by simp [Heap.empty] at h⟩
theorem wf_addDom {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) (x : Var) : WfState (addDom dom x) h ρ := by
  refine ⟨addDom_nodup hwf.nodup x, hwf.freshBound,
    fun y hy => mem_addDom.mpr (Or.inr (hwf.domClosed y hy)),
    hwf.noDangling, ?_, hwf.livePos⟩
  intro a c hc; rw [hwf.rcExact a c hc]; unfold addDom; by_cases hx : x ∈ dom
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hnone : ρ x = none := by
      cases hρx : ρ x with
      | none => rfl
      | some _ => exact False.elim (hx (hwf.domClosed x (by simp [hρx])))
    unfold envRefs; simp [hnone]

/-- Memory-safety / zero-leak invariant: every live heap cell is owned by at least one variable. -/
theorem no_memory_leak {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) {a : Addr} {c : Cell} (hc : h.cells a = some c) :
    ∃ x ∈ dom, ρ x = some a := by
  have hpos : 0 < envRefs ρ dom a := by rw [← hwf.rcExact a c hc]; exact hwf.livePos a c hc
  unfold envRefs at hpos; cases hfilt : dom.filter (fun x => decide (ρ x = some a)) with
  | nil => simp [hfilt] at hpos
  | cons x xs =>
    have hmem : x ∈ dom.filter (fun y => decide (ρ y = some a)) := by
      rw [hfilt]; exact List.mem_cons_self
    rcases List.mem_filter.mp hmem with ⟨hx_dom, hx_dec⟩
    exact ⟨x, hx_dom, of_decide_eq_true hx_dec⟩

/-- Key Perceus uniqueness theorem: `rc == 1` guarantees zero aliases anywhere in the environment. -/
theorem unique_rc_implies_no_alias {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) {x : Var} {a : Addr} {c : Cell}
    (hρx : ρ x = some a) (hc : h.cells a = some c) (hrc : c.rc = 1) :
    ∀ y, y ≠ x → ρ y ≠ some a := by
  intro y hne hρy
  have hx_dom : x ∈ dom := hwf.domClosed x (by simp [hρx])
  have hy_dom : y ∈ dom := hwf.domClosed y (by simp [hρy])
  have hrefs : envRefs ρ dom a = 1 := by rw [← hwf.rcExact a c hc, hrc]
  have hupd := envRefs_update dom hwf.nodup hx_dom ρ none a
  simp only [hρx, ↓reduceIte, reduceCtorEq] at hupd
  have hno := (envRefs_eq_zero_iff (updateRc ρ x none) dom a).mp (by omega) y hy_dom
  simp only [updateRc, hne, ↓reduceIte] at hno; exact hno hρy

/-- Dual sharing theorem: `rc > 1` guarantees at least one distinct aliased variable exists. -/
theorem shared_rc_implies_alias_exists {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) {x : Var} {a : Addr} {c : Cell}
    (hρx : ρ x = some a) (hc : h.cells a = some c) (hrc : 1 < c.rc) :
    ∃ y ∈ dom, y ≠ x ∧ ρ y = some a := by
  have hx_dom : x ∈ dom := hwf.domClosed x (by simp [hρx])
  have hrefs : 1 < envRefs ρ dom a := by rw [← hwf.rcExact a c hc]; exact hrc
  have hupd := envRefs_update dom hwf.nodup hx_dom ρ none a
  simp only [hρx, ↓reduceIte, reduceCtorEq] at hupd
  have hpos : 0 < envRefs (updateRc ρ x none) dom a := by omega
  unfold envRefs at hpos; cases hfilt : dom.filter (fun z => decide (updateRc ρ x none z = some a)) with
  | nil => simp [hfilt] at hpos
  | cons y ys =>
    have hmem : y ∈ dom.filter (fun z => decide (updateRc ρ x none z = some a)) := by
      rw [hfilt]; exact List.mem_cons_self
    rcases List.mem_filter.mp hmem with ⟨hy_dom, hy_dec⟩
    have hy_eq : updateRc ρ x none y = some a := of_decide_eq_true hy_dec
    by_cases hxy : y = x
    · subst hxy; simp [updateRc] at hy_eq
    · simp only [updateRc, hxy, ↓reduceIte] at hy_eq; exact ⟨y, hy_dom, hxy, hy_eq⟩

/-! ## Section 3: Perceus Heap Primitives and Beyond-Perceus In-Place vs. COW Update -/
def Heap.writeCell (h : Heap) (a : Addr) (oc : Option Cell) : Heap :=
  { h with cells := fun b => if b = a then oc else h.cells b }
def Heap.alloc (h : Heap) (arr : Arr) : Heap × Addr :=
  ({ cells := fun b => if b = h.nextAddr then some ⟨1, arr⟩ else h.cells b
     nextAddr := h.nextAddr + 1 }, h.nextAddr)
def Heap.incRc (h : Heap) (a : Addr) : Heap :=
  match h.cells a with
  | none => h
  | some c => h.writeCell a (some ⟨c.rc + 1, c.data⟩)
def Heap.decRc (h : Heap) (a : Addr) : Heap :=
  match h.cells a with
  | none => h
  | some c => if c.rc ≤ 1 then h.writeCell a none else h.writeCell a (some ⟨c.rc - 1, c.data⟩)
def dropVar (h : Heap) (ρ : RcEnv) (x : Var) : Heap × RcEnv :=
  match ρ x with
  | none => (h, ρ)
  | some a => (h.decRc a, updateRc ρ x none)
def bindFresh (h : Heap) (ρ : RcEnv) (x : Var) (arr : Arr) : Heap × RcEnv :=
  let (h1, ρ1) := dropVar h ρ x
  let (h2, a') := h1.alloc arr
  (h2, updateRc ρ1 x (some a'))
def dupVar (h : Heap) (ρ : RcEnv) (dst src : Var) : Heap × RcEnv :=
  if dst = src then (h, ρ)
  else
    let (h1, ρ1) := dropVar h ρ dst
    match ρ1 src with
    | none => (h1, ρ1)
    | some a => (h1.incRc a, updateRc ρ1 dst (some a))

/--
  Core Beyond-Perceus consuming array update:
  - `rc == 1`: destructive in-place mutation (zero allocation, address reused).
  - `rc > 1`: copy-on-write (decrement shared cell's `rc`, allocate fresh `rc = 1` cell).
-/
def updateVar (h : Heap) (ρ : RcEnv) (x : Var) (f : Arr → Arr) : Heap × RcEnv :=
  match ρ x with
  | none => (h, ρ)
  | some a =>
    match h.cells a with
    | none => (h, ρ)
    | some c =>
      if c.rc = 1 then (h.writeCell a (some ⟨1, f c.data⟩), ρ)
      else
        let h1 := h.decRc a
        let (h2, a') := h1.alloc (f c.data)
        (h2, updateRc ρ x (some a'))
def Simulates (dom : List Var) (σ : PureEnv) (h : Heap) (ρ : RcEnv) : Prop :=
  WfState dom h ρ ∧ ∀ x, readVar h ρ x = σ x
theorem sim_addDom {dom : List Var} {σ : PureEnv} {h : Heap} {ρ : RcEnv}
    (hsim : Simulates dom σ h ρ) (x : Var) : Simulates (addDom dom x) σ h ρ :=
  ⟨wf_addDom hsim.1 x, hsim.2⟩
theorem dropVar_clears_self (h : Heap) (ρ : RcEnv) (x : Var) : (dropVar h ρ x).2 x = none := by
  unfold dropVar; cases hρx : ρ x with | none => exact hρx | some _ => simp [updateRc]

/-! ## Section 4: Preservation, Non-Interference, and Allocation Guarantees -/
theorem dropVar_preserves_wf {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) (x : Var) :
    WfState dom (dropVar h ρ x).1 (dropVar h ρ x).2 := by
  unfold dropVar; cases hρx : ρ x with
  | none => exact hwf
  | some a0 =>
    simp only; obtain ⟨c0, hc0⟩ := hwf.noDangling x a0 hρx
    have hx_dom : x ∈ dom := hwf.domClosed x (by simp [hρx])
    have hrc0 : c0.rc = envRefs ρ dom a0 := hwf.rcExact a0 c0 hc0
    have hpos0 : 0 < c0.rc := hwf.livePos a0 c0 hc0; simp only [Heap.decRc, hc0]
    by_cases hle : c0.rc ≤ 1
    · simp only [hle, ↓reduceIte]
      have hno := unique_rc_implies_no_alias hwf hρx hc0 (by omega)
      refine ⟨hwf.nodup, ?_, ?_, ?_, ?_, ?_⟩
      · intro a c hc; by_cases ha : a = a0
        · subst a; simp [Heap.writeCell] at hc
        · simp [Heap.writeCell, ha] at hc; exact hwf.freshBound a c hc
      · intro y hy; by_cases hyx : y = x
        · subst y; simp [updateRc] at hy
        · simp [updateRc, hyx] at hy; exact hwf.domClosed y hy
      · intro y a hya; by_cases hyx : y = x
        · subst y; simp [updateRc] at hya
        · simp only [updateRc, hyx, ↓reduceIte] at hya
          have hne : a ≠ a0 := fun hEq => hno y hyx (hEq ▸ hya)
          simp only [Heap.writeCell, hne, ↓reduceIte]; exact hwf.noDangling y a hya
      · intro a c hc; by_cases ha : a = a0
        · subst a; simp [Heap.writeCell] at hc
        · simp only [Heap.writeCell, ha, ↓reduceIte] at hc
          have hupd := envRefs_update dom hwf.nodup hx_dom ρ none a
          have hne : ρ x ≠ some a := by rw [hρx]; intro hEq; exact ha (Option.some.inj hEq).symm
          simp only [hne, ↓reduceIte, reduceCtorEq] at hupd
          have hrc := hwf.rcExact a c hc; omega
      · intro a c hc; by_cases ha : a = a0
        · subst a; simp [Heap.writeCell] at hc
        · simp only [Heap.writeCell, ha, ↓reduceIte] at hc; exact hwf.livePos a c hc
    · simp only [hle, ↓reduceIte]
      refine ⟨hwf.nodup, ?_, ?_, ?_, ?_, ?_⟩
      · intro a c hc; by_cases ha : a = a0
        · subst a; exact hwf.freshBound a0 c0 hc0
        · simp [Heap.writeCell, ha] at hc; exact hwf.freshBound a c hc
      · intro y hy; by_cases hyx : y = x
        · subst y; simp [updateRc] at hy
        · simp [updateRc, hyx] at hy; exact hwf.domClosed y hy
      · intro y a hya; by_cases hyx : y = x
        · subst y; simp [updateRc] at hya
        · simp only [updateRc, hyx, ↓reduceIte] at hya
          by_cases ha : a = a0
          · subst a; exact ⟨⟨c0.rc - 1, c0.data⟩, by simp [Heap.writeCell]⟩
          · simp only [Heap.writeCell, ha, ↓reduceIte]; exact hwf.noDangling y a hya
      · intro a c hc; by_cases ha : a = a0
        · subst a; simp only [Heap.writeCell, ↓reduceIte, Option.some.injEq] at hc; subst c
          have hupd := envRefs_update dom hwf.nodup hx_dom ρ none a0
          simp only [hρx, ↓reduceIte, reduceCtorEq] at hupd; dsimp only; omega
        · simp only [Heap.writeCell, ha, ↓reduceIte] at hc
          have hupd := envRefs_update dom hwf.nodup hx_dom ρ none a
          have hne : ρ x ≠ some a := by rw [hρx]; intro hEq; exact ha (Option.some.inj hEq).symm
          simp only [hne, ↓reduceIte, reduceCtorEq] at hupd
          have hrc := hwf.rcExact a c hc; omega
      · intro a c hc; by_cases ha : a = a0
        · subst a; simp only [Heap.writeCell, ↓reduceIte, Option.some.injEq] at hc; subst c
          dsimp only; omega
        · simp only [Heap.writeCell, ha, ↓reduceIte] at hc; exact hwf.livePos a c hc
theorem dropVar_preserves_sim {dom : List Var} {σ : PureEnv} {h : Heap} {ρ : RcEnv}
    (hsim : Simulates dom σ h ρ) (x : Var) :
    Simulates dom (updatePure σ x none) (dropVar h ρ x).1 (dropVar h ρ x).2 := by
  refine ⟨dropVar_preserves_wf hsim.1 x, fun y => ?_⟩
  unfold dropVar; cases hρx : ρ x with
  | none =>
    by_cases hyx : y = x
    · subst y; simp [readVar, updatePure, hρx]
    · simp only [updatePure, hyx, ↓reduceIte]; exact hsim.2 y
  | some a0 =>
    by_cases hyx : y = x
    · subst y; simp [readVar, updateRc, updatePure]
    · simp only [updatePure, hyx, ↓reduceIte]; rw [← hsim.2 y]
      unfold readVar; simp only [updateRc, hyx, ↓reduceIte]; cases hρy : ρ y with
      | none => rfl
      | some ay =>
        obtain ⟨c0, hc0⟩ := hsim.1.noDangling x a0 hρx
        by_cases hay : ay = a0
        · subst ay; have hgt : ¬ c0.rc ≤ 1 := fun hle =>
            unique_rc_implies_no_alias hsim.1 hρx hc0
              (by have := hsim.1.livePos a0 c0 hc0; omega) y hyx hρy
          simp [Heap.decRc, hc0, hgt, Heap.writeCell]
        · simp only [Heap.decRc, hc0]; split <;> simp [Heap.writeCell, hay]
theorem alloc_bind_preserves_wf {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) {x : Var} (hx : x ∈ dom) (hnone : ρ x = none) (arr : Arr) :
    WfState dom (h.alloc arr).1 (updateRc ρ x (some (h.alloc arr).2)) := by
  simp only [Heap.alloc]
  refine ⟨hwf.nodup, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c hc; by_cases ha : a = h.nextAddr
    · subst a; exact Nat.lt_succ_self _
    · simp only [ha, ↓reduceIte] at hc; exact Nat.lt_trans (hwf.freshBound a c hc) (Nat.lt_succ_self _)
  · intro y hy; by_cases hyx : y = x
    · subst y; exact hx
    · simp only [updateRc, hyx, ↓reduceIte] at hy; exact hwf.domClosed y hy
  · intro y a hya; by_cases hyx : y = x
    · subst y; simp only [updateRc, ↓reduceIte, Option.some.injEq] at hya; subst a
      exact ⟨⟨1, arr⟩, by simp⟩
    · simp only [updateRc, hyx, ↓reduceIte] at hya
      obtain ⟨c, hc⟩ := hwf.noDangling y a hya
      exact ⟨c, by simp [Nat.ne_of_lt (hwf.freshBound a c hc), hc]⟩
  · intro a c hc
    have hupd := envRefs_update dom hwf.nodup hx ρ (some h.nextAddr) a
    simp only [hnone, reduceCtorEq, ↓reduceIte] at hupd
    by_cases ha : a = h.nextAddr
    · subst a; simp only [↓reduceIte, Option.some.injEq] at hc; subst c
      have hzero : envRefs ρ dom h.nextAddr = 0 := by
        rw [envRefs_eq_zero_iff]; intro y _ hρy
        obtain ⟨cy, hcy⟩ := hwf.noDangling y h.nextAddr hρy
        exact Nat.lt_irrefl _ (hwf.freshBound h.nextAddr cy hcy)
      simp only [↓reduceIte] at hupd; dsimp only; omega
    · simp only [ha, ↓reduceIte] at hc
      have hne : some h.nextAddr ≠ some a := fun hEq => ha (Option.some.inj hEq).symm
      simp only [hne, ↓reduceIte] at hupd; have hrc := hwf.rcExact a c hc; omega
  · intro a c hc; by_cases ha : a = h.nextAddr
    · subst a; simp only [↓reduceIte, Option.some.injEq] at hc; subst c; exact Nat.zero_lt_one
    · simp only [ha, ↓reduceIte] at hc; exact hwf.livePos a c hc
theorem bindFresh_preserves_sim {dom : List Var} {σ : PureEnv} {h : Heap} {ρ : RcEnv}
    (hsim : Simulates dom σ h ρ) (x : Var) (arr : Arr) :
    Simulates (addDom dom x) (updatePure σ x (some arr))
      (bindFresh h ρ x arr).1 (bindFresh h ρ x arr).2 := by
  have hdrop := dropVar_preserves_sim (sim_addDom hsim x) x
  refine ⟨alloc_bind_preserves_wf hdrop.1 (mem_addDom.mpr (Or.inl rfl))
            (dropVar_clears_self h ρ x) arr, fun y => ?_⟩
  unfold bindFresh; by_cases hyx : y = x
  · subst y; simp [readVar, updateRc, updatePure, Heap.alloc]
  · simp only [updatePure, hyx, ↓reduceIte]
    have hprev := hdrop.2 y; simp only [updatePure, hyx, ↓reduceIte] at hprev; rw [← hprev]
    unfold readVar; simp only [updateRc, hyx, ↓reduceIte, Heap.alloc]; cases hρ1y : (dropVar h ρ x).2 y with
    | none => rfl
    | some ay =>
      obtain ⟨cy, hcy⟩ := hdrop.1.noDangling y ay hρ1y
      simp [Nat.ne_of_lt (hdrop.1.freshBound ay cy hcy)]
theorem dupVar_preserves_sim {dom : List Var} {σ : PureEnv} {h : Heap} {ρ : RcEnv}
    (hsim : Simulates dom σ h ρ) (dst src : Var) :
    Simulates (addDom dom dst) (updatePure σ dst (σ src))
      (dupVar h ρ dst src).1 (dupVar h ρ dst src).2 := by
  have hsim0 := sim_addDom hsim dst; unfold dupVar
  by_cases hEq : dst = src
  · subst hEq; simp only [↓reduceIte]
    exact ⟨hsim0.1, fun y => by by_cases hy : y = dst <;> simp [updatePure, hy, hsim0.2]⟩
  · simp only [hEq, ↓reduceIte]
    have hdrop := dropVar_preserves_sim hsim0 dst
    have hdst_dom : dst ∈ addDom dom dst := mem_addDom.mpr (Or.inl rfl)
    have hnone := dropVar_clears_self h ρ dst
    cases hsrc : (dropVar h ρ dst).2 src with
    | none =>
      have hσsrc : σ src = none := by
        have h1 := hdrop.2 src; simp only [updatePure, Ne.symm hEq, ↓reduceIte] at h1
        rw [← h1]; simp [readVar, hsrc]
      rw [hσsrc]; exact hdrop
    | some a0 =>
      obtain ⟨c0, hc0⟩ := hdrop.1.noDangling src a0 hsrc
      have hwf2 : WfState (addDom dom dst) ((dropVar h ρ dst).1.incRc a0)
          (updateRc (dropVar h ρ dst).2 dst (some a0)) := by
        simp only [Heap.incRc, hc0]
        refine ⟨hdrop.1.nodup, ?_, ?_, ?_, ?_, ?_⟩
        · intro a c hc; by_cases ha : a = a0
          · subst a; exact hdrop.1.freshBound a0 c0 hc0
          · simp [Heap.writeCell, ha] at hc; exact hdrop.1.freshBound a c hc
        · intro y hy; by_cases hyd : y = dst
          · subst y; exact hdst_dom
          · simp [updateRc, hyd] at hy; exact hdrop.1.domClosed y hy
        · intro y a hya; by_cases hyd : y = dst
          · subst y; simp only [updateRc, ↓reduceIte, Option.some.injEq] at hya; subst a
            exact ⟨⟨c0.rc + 1, c0.data⟩, by simp [Heap.writeCell]⟩
          · simp only [updateRc, hyd, ↓reduceIte] at hya; by_cases ha : a = a0
            · subst a; exact ⟨⟨c0.rc + 1, c0.data⟩, by simp [Heap.writeCell]⟩
            · simp only [Heap.writeCell, ha, ↓reduceIte]; exact hdrop.1.noDangling y a hya
        · intro a c hc
          have hupd := envRefs_update (addDom dom dst) hdrop.1.nodup hdst_dom
            (dropVar h ρ dst).2 (some a0) a
          simp only [hnone, reduceCtorEq, ↓reduceIte] at hupd
          by_cases ha : a = a0
          · subst a; simp only [Heap.writeCell, ↓reduceIte, Option.some.injEq] at hc; subst c
            have hrc0 := hdrop.1.rcExact a0 c0 hc0; simp only [↓reduceIte] at hupd; dsimp only; omega
          · simp only [Heap.writeCell, ha, ↓reduceIte] at hc
            have hne : some a0 ≠ some a := fun h => ha (Option.some.inj h).symm
            simp only [hne, ↓reduceIte] at hupd; have hrc := hdrop.1.rcExact a c hc; omega
        · intro a c hc; by_cases ha : a = a0
          · subst a; simp only [Heap.writeCell, ↓reduceIte, Option.some.injEq] at hc; subst c
            exact Nat.succ_pos _
          · simp only [Heap.writeCell, ha, ↓reduceIte] at hc; exact hdrop.1.livePos a c hc
      refine ⟨hwf2, fun y => ?_⟩
      have hσsrc : σ src = some c0.data := by
        have h1 := hdrop.2 src; simp only [updatePure, Ne.symm hEq, ↓reduceIte] at h1
        rw [← h1]; simp [readVar, hsrc, hc0]
      by_cases hyd : y = dst
      · subst y; simp [readVar, updateRc, updatePure, Heap.incRc, hc0, Heap.writeCell, hσsrc]
      · simp only [updatePure, hyd, ↓reduceIte]
        have hprev := hdrop.2 y; simp only [updatePure, hyd, ↓reduceIte] at hprev; rw [← hprev]
        unfold readVar; simp only [updateRc, hyd, ↓reduceIte, Heap.incRc, hc0]
        cases hρy : (dropVar h ρ dst).2 y with
        | none => rfl
        | some ay => by_cases hay : ay = a0
                     · subst ay; simp [Heap.writeCell, hc0]
                     · simp [Heap.writeCell, hay]

/-- In-place fast-path allocation theorem: when `rc == 1`, `updateVar` allocates ZERO cells. -/
theorem inplace_update_zero_alloc {h : Heap} {ρ : RcEnv} {x : Var} {a : Addr} {c : Cell}
    (hρx : ρ x = some a) (hc : h.cells a = some c) (hrc : c.rc = 1) (f : Arr → Arr) :
    (updateVar h ρ x f).1.nextAddr = h.nextAddr ∧
    (updateVar h ρ x f).2 = ρ ∧
    (updateVar h ρ x f).1.cells a = some ⟨1, f c.data⟩ := by
  simp [updateVar, hρx, hc, hrc, Heap.writeCell]

/-- In-place non-interference: when `rc == 1`, mutating `x` leaves all other variables untouched. -/
theorem inplace_update_non_interference {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) {x : Var} {a : Addr} {c : Cell}
    (hρx : ρ x = some a) (hc : h.cells a = some c) (hrc : c.rc = 1) (f : Arr → Arr) :
    ∀ y, y ≠ x → readVar (updateVar h ρ x f).1 (updateVar h ρ x f).2 y = readVar h ρ y := by
  intro y hne
  have hno := unique_rc_implies_no_alias hwf hρx hc hrc y hne
  simp only [updateVar, hρx, hc, hrc, ↓reduceIte]; unfold readVar
  cases hρy : ρ y with
  | none => rfl
  | some ay =>
    have hay : ay ≠ a := fun hEq => hno (hEq ▸ hρy); simp [Heap.writeCell, hay]

/-- Copy-on-write alias preservation: when `rc > 1`, `updateVar` allocates one fresh `rc = 1` cell
    for `x` while preserving the original address and unmodified data for every alias `y ≠ x`. -/
theorem cow_update_preserves_aliases {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) {x : Var} {a : Addr} {c : Cell}
    (hρx : ρ x = some a) (hc : h.cells a = some c) (hrc : 1 < c.rc) (f : Arr → Arr) :
    (updateVar h ρ x f).1.nextAddr = h.nextAddr + 1 ∧
    (updateVar h ρ x f).2 x = some h.nextAddr ∧
    (updateVar h ρ x f).1.cells h.nextAddr = some ⟨1, f c.data⟩ ∧
    (∀ y, y ≠ x → (updateVar h ρ x f).2 y = ρ y ∧
      readVar (updateVar h ρ x f).1 (updateVar h ρ x f).2 y = readVar h ρ y) := by
  have hne1 : c.rc ≠ 1 := by omega
  have hnotle : ¬ c.rc ≤ 1 := by omega
  have hupd_eq : updateVar h ρ x f =
      (((h.decRc a).alloc (f c.data)).1, updateRc ρ x (some ((h.decRc a).alloc (f c.data)).2)) := by
    simp [updateVar, hρx, hc, hne1]
  have hnext : (h.decRc a).nextAddr = h.nextAddr := by
    simp [Heap.decRc, hc, hnotle, Heap.writeCell]
  refine ⟨by rw [hupd_eq]; simp [Heap.alloc, hnext],
          by rw [hupd_eq]; simp [Heap.alloc, updateRc, hnext],
          by rw [hupd_eq]; simp [Heap.alloc, hnext],
          fun y hyx => ⟨by rw [hupd_eq]; simp [updateRc, hyx], ?_⟩⟩
  rw [hupd_eq]; unfold readVar; simp only [updateRc, hyx, ↓reduceIte, Heap.alloc, hnext]
  cases hρy : ρ y with
  | none => rfl
  | some ay =>
    obtain ⟨cy, hcy⟩ := hwf.noDangling y ay hρy
    simp only [Nat.ne_of_lt (hwf.freshBound ay cy hcy), ↓reduceIte, Heap.decRc, hc, hnotle]
    by_cases hay : ay = a
    · subst ay; simp [Heap.writeCell, hc]
    · simp [Heap.writeCell, hay]

/-- Main single-operation soundness theorem for `updateVar` covering both `rc == 1` (in-place)
    and `rc > 1` (copy-on-write) branches. -/
theorem updateVar_preserves_sim {dom : List Var} {σ : PureEnv} {h : Heap} {ρ : RcEnv}
    (hsim : Simulates dom σ h ρ) (x : Var) (f : Arr → Arr) :
    Simulates dom (updatePure σ x ((σ x).map f)) (updateVar h ρ x f).1 (updateVar h ρ x f).2 := by
  have hwf := hsim.1; unfold updateVar
  cases hρx : ρ x with
  | none =>
    have hσx : σ x = none := by rw [← hsim.2 x]; simp [readVar, hρx]
    refine ⟨hwf, fun y => ?_⟩
    by_cases hyx : y = x
    · subst y; simp [updatePure, hσx, readVar, hρx]
    · simp only [updatePure, hyx, ↓reduceIte]; exact hsim.2 y
  | some a0 =>
    obtain ⟨c0, hc0⟩ := hwf.noDangling x a0 hρx; simp only [hc0]
    have hσx : σ x = some c0.data := by rw [← hsim.2 x]; simp [readVar, hρx, hc0]
    by_cases hrc : c0.rc = 1
    · simp only [hrc, ↓reduceIte]
      have hwf' : WfState dom (h.writeCell a0 (some ⟨1, f c0.data⟩)) ρ :=
        ⟨hwf.nodup,
         fun a c hc => by by_cases ha : a = a0
                          · subst a; exact hwf.freshBound a0 c0 hc0
                          · simp [Heap.writeCell, ha] at hc; exact hwf.freshBound a c hc,
         hwf.domClosed,
         fun y a hya => by by_cases ha : a = a0
                           · subst a; exact ⟨⟨1, f c0.data⟩, by simp [Heap.writeCell]⟩
                           · simp only [Heap.writeCell, ha, ↓reduceIte]; exact hwf.noDangling y a hya,
         fun a c hc => by by_cases ha : a = a0
                          · subst a; simp only [Heap.writeCell, ↓reduceIte, Option.some.injEq] at hc
                            subst c; rw [← hrc]; exact hwf.rcExact a0 c0 hc0
                          · simp only [Heap.writeCell, ha, ↓reduceIte] at hc; exact hwf.rcExact a c hc,
         fun a c hc => by by_cases ha : a = a0
                          · subst a; simp only [Heap.writeCell, ↓reduceIte, Option.some.injEq] at hc
                            subst c; exact Nat.zero_lt_one
                          · simp only [Heap.writeCell, ha, ↓reduceIte] at hc; exact hwf.livePos a c hc⟩
      refine ⟨hwf', fun y => ?_⟩
      by_cases hyx : y = x
      · subst y; simp [readVar, hρx, Heap.writeCell, updatePure, hσx]
      · simp only [updatePure, hyx, ↓reduceIte]
        have hni := inplace_update_non_interference hwf hρx hc0 hrc f y hyx
        simp only [updateVar, hρx, hc0, hrc, ↓reduceIte] at hni; rw [hni, hsim.2 y]
    · simp only [hrc, ↓reduceIte]
      have hgt1 : 1 < c0.rc := by have := hwf.livePos a0 c0 hc0; omega
      have hx_dom : x ∈ dom := hwf.domClosed x (by simp [hρx])
      have hdrop_wf := dropVar_preserves_wf hwf x
      have hdrop_eq : dropVar h ρ x = (h.decRc a0, updateRc ρ x none) := by simp [dropVar, hρx]
      rw [hdrop_eq] at hdrop_wf
      have hwf_cow := alloc_bind_preserves_wf hdrop_wf hx_dom (by simp [updateRc]) (f c0.data)
      have hupd_id : updateRc (updateRc ρ x none) x (some ((h.decRc a0).alloc (f c0.data)).2) =
          updateRc ρ x (some ((h.decRc a0).alloc (f c0.data)).2) := by
        funext y; by_cases hyx : y = x <;> simp [updateRc, hyx]
      rw [hupd_id] at hwf_cow
      refine ⟨hwf_cow, fun y => ?_⟩
      have hcow := cow_update_preserves_aliases hwf hρx hc0 hgt1 f
      simp only [updateVar, hρx, hc0, hrc, ↓reduceIte] at hcow
      by_cases hyx : y = x
      · subst y; simp only [updatePure, ↓reduceIte, hσx, Option.map_some]
        unfold readVar; rw [hcow.2.1]; simp only [hcow.2.2.1, Option.map_some]
      · simp only [updatePure, hyx, ↓reduceIte]; rw [(hcow.2.2.2 y hyx).2, hsim.2 y]

/-! ## Section 5: Array Command Language, Semantics, and Chain Equivalence -/
inductive Op where
  | newArr    (x : Var) (init : Arr)
  | dup       (dst src : Var)
  | drop      (x : Var)
  | set       (x : Var) (idx : Nat) (val : Val)
  | push      (x : Var) (val : Val)
  | pop       (x : Var)
  | readSlice (x : Var) (lo hi : Nat)
  | sliceBind (dst src : Var) (lo hi : Nat)
deriving DecidableEq, Repr
inductive Obs where
  | unit
  | popped   (ov : Option Val)
  | sliceVal (os : Option Arr)
deriving DecidableEq, Repr
def stepDom (dom : List Var) : Op → List Var
  | .newArr x _          => addDom dom x
  | .dup dst _           => addDom dom dst
  | .sliceBind dst _ _ _ => addDom dom dst
  | _                    => dom
def runDom (dom : List Var) : List Op → List Var
  | []        => dom
  | op :: ops => runDom (stepDom dom op) ops
def stepPure (σ : PureEnv) : Op → PureEnv × Obs
  | .newArr x init => (updatePure σ x (some init), .unit)
  | .dup dst src   => (updatePure σ dst (σ src), .unit)
  | .drop x        => (updatePure σ x none, .unit)
  | .set x idx val => (updatePure σ x ((σ x).map (fun a => pureSet a idx val)), .unit)
  | .push x val    => (updatePure σ x ((σ x).map (fun a => purePush a val)), .unit)
  | .pop x =>
    (updatePure σ x ((σ x).map (fun a => (purePop a).1)),
     .popped ((σ x).bind (fun a => (purePop a).2)))
  | .readSlice x lo hi => (σ, .sliceVal ((σ x).map (fun a => pureSlice a lo hi)))
  | .sliceBind dst src lo hi =>
    let os := (σ src).map (fun a => pureSlice a lo hi)
    (updatePure σ dst os, .sliceVal os)
def stepRc (h : Heap) (ρ : RcEnv) : Op → Heap × RcEnv × Obs
  | .newArr x init => let (h', ρ') := bindFresh h ρ x init; (h', ρ', .unit)
  | .dup dst src   => let (h', ρ') := dupVar h ρ dst src; (h', ρ', .unit)
  | .drop x        => let (h', ρ') := dropVar h ρ x; (h', ρ', .unit)
  | .set x idx val => let (h', ρ') := updateVar h ρ x (fun a => pureSet a idx val); (h', ρ', .unit)
  | .push x val    => let (h', ρ') := updateVar h ρ x (fun a => purePush a val); (h', ρ', .unit)
  | .pop x =>
    let popped := (readVar h ρ x).bind (fun a => (purePop a).2)
    let (h', ρ') := updateVar h ρ x (fun a => (purePop a).1)
    (h', ρ', .popped popped)
  | .readSlice x lo hi =>
    (h, ρ, .sliceVal ((readVar h ρ x).map (fun a => pureSlice a lo hi)))
  | .sliceBind dst src lo hi =>
    match readVar h ρ src with
    | none => let (h', ρ') := dropVar h ρ dst; (h', ρ', .sliceVal none)
    | some arr =>
      let s := pureSlice arr lo hi
      let (h', ρ') := bindFresh h ρ dst s; (h', ρ', .sliceVal (some s))
def runPure (σ : PureEnv) : List Op → PureEnv × List Obs
  | []        => (σ, [])
  | op :: ops => let (σ1, o1) := stepPure σ op; let (σ2, os) := runPure σ1 ops; (σ2, o1 :: os)
def runRc (h : Heap) (ρ : RcEnv) : List Op → Heap × RcEnv × List Obs
  | []        => (h, ρ, [])
  | op :: ops => let (h1, ρ1, o1) := stepRc h ρ op; let (h2, ρ2, os) := runRc h1 ρ1 ops; (h2, ρ2, o1 :: os)

/-- Single-step bisimulation soundness for every operation in the array language. -/
theorem step_simulates {dom : List Var} {σ : PureEnv} {h : Heap} {ρ : RcEnv}
    (hsim : Simulates dom σ h ρ) (op : Op) :
    Simulates (stepDom dom op) (stepPure σ op).1 (stepRc h ρ op).1 (stepRc h ρ op).2.1 ∧
    (stepRc h ρ op).2.2 = (stepPure σ op).2 := by
  cases op with
  | newArr x init => exact ⟨bindFresh_preserves_sim hsim x init, rfl⟩
  | dup dst src   => exact ⟨dupVar_preserves_sim hsim dst src, rfl⟩
  | drop x        => exact ⟨dropVar_preserves_sim hsim x, rfl⟩
  | set x idx val => exact ⟨updateVar_preserves_sim hsim x (fun a => pureSet a idx val), rfl⟩
  | push x val    => exact ⟨updateVar_preserves_sim hsim x (fun a => purePush a val), rfl⟩
  | pop x         => exact ⟨updateVar_preserves_sim hsim x (fun a => (purePop a).1), by simp [stepRc, stepPure, hsim.2 x]⟩
  | readSlice x lo hi => exact ⟨hsim, by simp [stepRc, stepPure, hsim.2 x]⟩
  | sliceBind dst src lo hi =>
    simp only [stepRc, stepPure, stepDom]
    cases hsrc : readVar h ρ src with
    | none =>
      have hσ : σ src = none := by rw [← hsim.2 src, hsrc]
      simp only [hσ, Option.map_none]; exact ⟨sim_addDom (dropVar_preserves_sim hsim dst) dst, trivial⟩
    | some arr =>
      have hσ : σ src = some arr := by rw [← hsim.2 src, hsrc]
      simp only [hσ, Option.map_some]; exact ⟨bindFresh_preserves_sim hsim dst (pureSlice arr lo hi), trivial⟩

/-- Preservation corollary: every Perceus step preserves `WfState`. -/
theorem step_preserves_wf {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) (op : Op) :
    WfState (stepDom dom op) (stepRc h ρ op).1 (stepRc h ρ op).2.1 :=
  (step_simulates ⟨hwf, fun _ => rfl⟩ op).1.1

/-- Multi-step simulation theorem across arbitrary chains of operations. -/
theorem chain_simulates {dom : List Var} {σ : PureEnv} {h : Heap} {ρ : RcEnv}
    (hsim : Simulates dom σ h ρ) (ops : List Op) :
    Simulates (runDom dom ops) (runPure σ ops).1 (runRc h ρ ops).1 (runRc h ρ ops).2.1 ∧
    (runRc h ρ ops).2.2 = (runPure σ ops).2 := by
  induction ops generalizing dom σ h ρ with
  | nil => exact ⟨hsim, rfl⟩
  | cons op ops ih =>
    simp only [runPure, runRc, runDom]
    have hstep := step_simulates hsim op
    have hrest := ih hstep.1
    refine ⟨hrest.1, ?_⟩
    rw [hstep.2, hrest.2]

/-- End-to-end Functional Observational Equivalence Theorem across arbitrary chains of
    `.newArr`, `.dup`, `.drop`, `.set`, `.push`, `.pop`, `.readSlice`, and `.sliceBind`. -/
theorem chain_observational_equivalence (ops : List Op) :
    (runRc Heap.empty RcEnv.empty ops).2.2 = (runPure PureEnv.empty ops).2 ∧
    (∀ x, readVar (runRc Heap.empty RcEnv.empty ops).1
            (runRc Heap.empty RcEnv.empty ops).2.1 x =
          (runPure PureEnv.empty ops).1 x) ∧
    WfState (runDom [] ops) (runRc Heap.empty RcEnv.empty ops).1
      (runRc Heap.empty RcEnv.empty ops).2.1 := by
  have hchain := chain_simulates (⟨wf_empty, fun _ => rfl⟩ : Simulates [] PureEnv.empty Heap.empty RcEnv.empty) ops
  exact ⟨hchain.2, hchain.1.2, hchain.1.1⟩

/-- Progress and termination: `runRc` terminates in `ops.length` steps with one observation per op. -/
theorem runRc_trace_length (h : Heap) (ρ : RcEnv) (ops : List Op) :
    (runRc h ρ ops).2.2.length = ops.length := by
  induction ops generalizing h ρ with
  | nil => rfl
  | cons op ops ih => simp [runRc, ih]

/-- Determinism of Perceus execution traces and final states. -/
theorem runRc_deterministic (h : Heap) (ρ : RcEnv) (ops : List Op) :
    ∀ h1 ρ1 t1 h2 ρ2 t2,
      runRc h ρ ops = (h1, ρ1, t1) → runRc h ρ ops = (h2, ρ2, t2) →
      h1 = h2 ∧ ρ1 = ρ2 ∧ t1 = t2 := by
  intro h1 ρ1 t1 h2 ρ2 t2 hEq1 hEq2
  have hEq : (h1, ρ1, t1) = (h2, ρ2, t2) := hEq1.symm.trans hEq2
  exact ⟨congrArg Prod.fst hEq, congrArg (fun p => p.2.1) hEq, congrArg (fun p => p.2.2) hEq⟩

/-! ## Section 6: Zero-Allocation Uniqueness Chains and Full Deallocation Zero-Leak -/
def IsUniqueOpOn (x : Var) : Op → Prop
  | .set y _ _       => y = x
  | .push y _        => y = x
  | .pop y           => y = x
  | .readSlice _ _ _ => True
  | _                => False
theorem unique_step_zero_alloc {h : Heap} {ρ : RcEnv} {x : Var} {a : Addr} {c : Cell}
    (hρx : ρ x = some a) (hc : h.cells a = some c) (hrc : c.rc = 1)
    {op : Op} (hop : IsUniqueOpOn x op) :
    (stepRc h ρ op).1.nextAddr = h.nextAddr ∧
    (stepRc h ρ op).2.1 = ρ ∧
    ∃ c', (stepRc h ρ op).1.cells a = some c' ∧ c'.rc = 1 := by
  cases op with
  | set y idx val =>
    simp only [IsUniqueOpOn] at hop; subst hop
    have h0 := inplace_update_zero_alloc hρx hc hrc (fun arr => pureSet arr idx val)
    exact ⟨h0.1, h0.2.1, ⟨1, pureSet c.data idx val⟩, h0.2.2, rfl⟩
  | push y val =>
    simp only [IsUniqueOpOn] at hop; subst hop
    have h0 := inplace_update_zero_alloc hρx hc hrc (fun arr => purePush arr val)
    exact ⟨h0.1, h0.2.1, ⟨1, purePush c.data val⟩, h0.2.2, rfl⟩
  | pop y =>
    simp only [IsUniqueOpOn] at hop; subst hop
    have h0 := inplace_update_zero_alloc hρx hc hrc (fun arr => (purePop arr).1)
    exact ⟨h0.1, h0.2.1, ⟨1, (purePop c.data).1⟩, h0.2.2, rfl⟩
  | readSlice _ _ _ => exact ⟨rfl, rfl, c, hc, hrc⟩
  | newArr _ _ => cases hop
  | dup _ _ => cases hop
  | drop _ => cases hop
  | sliceBind _ _ _ _ => cases hop

/-- Arbitrary-length uniqueness chain theorem: any sequence of `.set`, `.push`, `.pop`, and
    `.readSlice` on a uniquely-owned (`rc == 1`) variable performs ZERO heap allocations. -/
theorem unique_chain_zero_alloc {h : Heap} {ρ : RcEnv} {x : Var} {a : Addr} {c : Cell}
    (hρx : ρ x = some a) (hc : h.cells a = some c) (hrc : c.rc = 1)
    (ops : List Op) (hall : ∀ op ∈ ops, IsUniqueOpOn x op) :
    (runRc h ρ ops).1.nextAddr = h.nextAddr ∧ (runRc h ρ ops).2.1 = ρ := by
  induction ops generalizing h ρ c with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨hnext, hρ', c', hc', hrc'⟩ :=
      unique_step_zero_alloc hρx hc hrc (hall op List.mem_cons_self)
    have hρx' : (stepRc h ρ op).2.1 x = some a := by rw [hρ', hρx]
    have hih := ih hρx' hc' hrc' (fun o ho => hall o (List.mem_cons_of_mem op ho))
    simp only [runRc]; exact ⟨hih.1.trans hnext, hih.2.trans hρ'⟩
def dropAll (h : Heap) (ρ : RcEnv) : List Var → Heap × RcEnv
  | []      => (h, ρ)
  | x :: xs => let (h1, ρ1) := dropVar h ρ x; dropAll h1 ρ1 xs
theorem dropAll_preserves_wf {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) (xs : List Var) :
    WfState dom (dropAll h ρ xs).1 (dropAll h ρ xs).2 := by
  induction xs generalizing h ρ with
  | nil => exact hwf
  | cons x xs ih => exact ih (dropVar_preserves_wf hwf x)
theorem dropAll_preserves_none (h : Heap) (ρ : RcEnv) (xs : List Var) {x : Var}
    (hnone : ρ x = none) : (dropAll h ρ xs).2 x = none := by
  induction xs generalizing h ρ with
  | nil => exact hnone
  | cons y ys ih =>
    apply ih
    cases hρy : ρ y with
    | none => simp [hnone]
    | some _ => by_cases hxy : x = y
                · subst x; simp [updateRc]
                · simp [updateRc, hxy, hnone]
theorem dropAll_clears_mem (h : Heap) (ρ : RcEnv) (xs : List Var) {x : Var} (hx : x ∈ xs) :
    (dropAll h ρ xs).2 x = none := by
  induction xs generalizing h ρ with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact dropAll_preserves_none _ _ ys (dropVar_clears_self h ρ x)
    · exact ih (dropVar h ρ y).1 (dropVar h ρ y).2 hmem

/-- Full deallocation zero-leak theorem: dropping every variable in `dom` frees all heap cells. -/
theorem dropAll_empties_heap {dom : List Var} {h : Heap} {ρ : RcEnv}
    (hwf : WfState dom h ρ) : ∀ a, (dropAll h ρ dom).1.cells a = none := by
  intro a
  have hwf' := dropAll_preserves_wf hwf dom
  cases hc : (dropAll h ρ dom).1.cells a with
  | none => rfl
  | some c =>
    obtain ⟨x, hx_dom, hx_eq⟩ := no_memory_leak hwf' hc
    rw [dropAll_clears_mem h ρ dom hx_dom] at hx_eq; cases hx_eq

/-! ## Section 7: Negative Control — Unsoundness of Unguarded In-Place Mutation -/

/-- Buggy update that mutates in place without checking `rc == 1`. -/
def buggyInPlaceSet (h : Heap) (ρ : RcEnv) (x : Var) (idx : Nat) (val : Val) : Heap × RcEnv :=
  match ρ x with
  | none => (h, ρ)
  | some a =>
    match h.cells a with
    | none => (h, ρ)
    | some c => (h.writeCell a (some ⟨c.rc, pureSet c.data idx val⟩), ρ)

/-- Negative control: omitting the `rc == 1` uniqueness guard breaks observational equivalence
    on shared (`rc == 2`) arrays because mutating `x = 0` corrupts its alias `y = 1`. -/
theorem unguarded_inplace_unsound :
    ∃ (h : Heap) (ρ : RcEnv) (σ : PureEnv),
      Simulates [1, 0] σ h ρ ∧
      readVar (buggyInPlaceSet h ρ 0 0 99).1 (buggyInPlaceSet h ρ 0 0 99).2 1 ≠
        (stepPure σ (.set 0 0 99)).1 1 := by
  let h0 := (bindFresh Heap.empty RcEnv.empty 0 [10, 20]).1
  let ρ0 := (bindFresh Heap.empty RcEnv.empty 0 [10, 20]).2
  let σ0 := updatePure PureEnv.empty 0 (some [10, 20])
  let h1 := (dupVar h0 ρ0 1 0).1
  let ρ1 := (dupVar h0 ρ0 1 0).2
  let σ1 := updatePure σ0 1 (σ0 0)
  have hsim0 : Simulates [0] σ0 h0 ρ0 :=
    bindFresh_preserves_sim ⟨wf_empty, fun _ => rfl⟩ 0 [10, 20]
  have hsim1 : Simulates [1, 0] σ1 h1 ρ1 := dupVar_preserves_sim hsim0 1 0
  refine ⟨h1, ρ1, σ1, hsim1, ?_⟩
  decide

end ZedVerify.BeyondPerceusDestructiveArrayUpdateSound
