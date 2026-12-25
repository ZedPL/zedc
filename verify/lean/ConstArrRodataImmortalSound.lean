/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Promoting Immutable Compile-Time Constant Literal Arrays to Static `.rodata`
  with Immortal `RC = -1` (No-Op `dup`/`drop`, Zero Heap Allocation, COW Safety)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ConstArrRodataImmortalSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c
        (`S1_RC_IMMORTAL`, `S1_KIND_ARR`, `S1_ARR_AUX_FLAT`, `S1_ARR_META_FLAT`,
         `S1RcHdr`, `S1Arr`, `s1_rc_dup`, `s1_rc_drop`, `s1_arr_push_rc`)
    - verify/lean/ImmortalRcInlineGuardSound.lean
        (Perceus immortal sentinel `RC = -1 = UINT64_MAX` algebra)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    Part 1 — 64-Bit Perceus RC Constants, Array Layout & `.rodata` Header Algebra
    Part 2 — Store Model, Perceus Reference-Count Exactness & Well-Formedness
    Part 3 — Operational Semantics (`mkArrLit`, `loadRodataArr`, `dup`/`drop`, COW `set`/`push`)
    Part 4 — No-Op `dup`/`drop`, Zero Heap Alloc, `.rodata` Immutability & Invariant Preservation
    Part 5 — Observational Equivalence Bisimulation & Program Promotion Soundness
    Part 6 — Negative Counterexample / Boundary Theorems (Side-Condition Necessity)
    Part 7 — Master Soundness Theorem, Kernel Witnesses & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ConstArrRodataImmortalSound.lean
-/

namespace ZedVerify.ConstArrRodataImmortalSound

/-! ============================================================================
    Part 1: 64-Bit Perceus RC Constants, Array Layout & `.rodata` Header Algebra
    ============================================================================ -/

/-- Perceus immortal reference-count sentinel (`S1_RC_IMMORTAL = UINT64_MAX = -1`). -/
def RC_IMMORTAL : BitVec 64 := BitVec.ofInt 64 (-1)

/-- Perceus unique ownership reference count (`rc = 1`). -/
def RC_UNIQUE : BitVec 64 := BitVec.ofNat 64 1

/-- Perceus zero reference count (`rc = 0`). -/
def RC_ZERO : BitVec 64 := BitVec.ofNat 64 0

/-- Perceus unit increment/decrement step (`1`). -/
def RC_STEP : BitVec 64 := BitVec.ofNat 64 1

/-- Maximum safe live heap reference count (`2^63 - 1`), strictly below `RC_IMMORTAL`. -/
def RC_MAX_HEAP : Nat := 2 ^ 63 - 1

/-- `S1_KIND_ARR = 1` header kind tag. -/
def S1_KIND_ARR : Nat := 1

/-- `S1_ARR_AUX_FLAT = 0x800` aux flag indicating a flat contiguous `.rodata`/heap buffer. -/
def S1_ARR_AUX_FLAT : Nat := 0x800

/-- Packed `S1RcHdr.meta` word for a flat scalar array (`kind = 1`, `aux = 0x800`, `hi48 = 0`). -/
def S1_ARR_META_FLAT_SCALAR : BitVec 64 :=
  BitVec.ofNat 64 (S1_KIND_ARR ||| (S1_ARR_AUX_FLAT <<< 3))

theorem rc_immortal_toNat : RC_IMMORTAL.toNat = 2 ^ 64 - 1 := by decide
theorem rc_immortal_toInt : RC_IMMORTAL.toInt = -1 := by decide
theorem rc_unique_toNat : RC_UNIQUE.toNat = 1 := by decide
theorem rc_zero_toNat : RC_ZERO.toNat = 0 := by decide
theorem rc_immortal_ne_unique : RC_IMMORTAL ≠ RC_UNIQUE := by decide
theorem rc_immortal_ne_zero : RC_IMMORTAL ≠ RC_ZERO := by decide
theorem rc_unique_ne_zero : RC_UNIQUE ≠ RC_ZERO := by decide
theorem rc_immortal_add_one_eq_zero : RC_IMMORTAL + RC_STEP = RC_ZERO := by decide
theorem rc_immortal_sub_one_ne_zero : RC_IMMORTAL - RC_STEP ≠ RC_ZERO := by decide
theorem s1_arr_meta_flat_scalar_kind : (S1_ARR_META_FLAT_SCALAR.toNat &&& 7) = S1_KIND_ARR := by
  decide
theorem s1_arr_meta_flat_scalar_aux :
    ((S1_ARR_META_FLAT_SCALAR.toNat >>> 3) &&& 0xFFF) = S1_ARR_AUX_FLAT := by
  decide

/-- Any non-overflowing heap reference count (`n ≤ RC_MAX_HEAP`) never collides with `RC_IMMORTAL`. -/
theorem ofNat_ne_rc_immortal {n : Nat} (h : n ≤ RC_MAX_HEAP) :
    BitVec.ofNat 64 n ≠ RC_IMMORTAL := by
  intro heq
  have h1 : (BitVec.ofNat 64 n).toNat = RC_IMMORTAL.toNat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, rc_immortal_toNat] at h1
  have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by unfold RC_MAX_HEAP at h; omega)
  rw [hmod] at h1
  unfold RC_MAX_HEAP at h
  omega

/-- Any heap reference count `n ≤ RC_MAX_HEAP` has exact `.toNat = n`. -/
theorem ofNat_toNat_exact {n : Nat} (h : n ≤ RC_MAX_HEAP) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold RC_MAX_HEAP at h; omega)

/-- Incrementing `BitVec.ofNat 64 n` equals `BitVec.ofNat 64 (n + 1)`. -/
theorem ofNat_add_step (n : Nat) :
    BitVec.ofNat 64 n + RC_STEP = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [RC_STEP, BitVec.toNat_add, BitVec.toNat_ofNat]

/-- Decrementing `BitVec.ofNat 64 (n + 1)` equals `BitVec.ofNat 64 n`. -/
theorem ofNat_succ_sub_step (n : Nat) :
    BitVec.ofNat 64 (n + 1) - RC_STEP = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [RC_STEP, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `BitVec.ofNat 64 n = RC_UNIQUE` iff `n = 1` for `n ≤ RC_MAX_HEAP`. -/
theorem ofNat_eq_rc_unique_iff {n : Nat} (h : n ≤ RC_MAX_HEAP) :
    BitVec.ofNat 64 n = RC_UNIQUE ↔ n = 1 := by
  constructor
  · intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [ofNat_toNat_exact h, rc_unique_toNat] at h1
    exact h1
  · intro hn
    subst hn
    rfl

/-! ============================================================================
    Part 2: Values, Array Objects, Store Model & Perceus Well-Formedness
    ============================================================================ -/

/-- Memory segment hosting an array object: static read-only `.rodata` or dynamic heap. -/
inductive MemRegion where
  | rodata
  | heap
  deriving DecidableEq, Repr

/-- Compile-time constant scalar element eligible for static `.rodata` placement. -/
inductive ConstElem where
  | cInt  (n : Int)
  | cBool (b : Bool)
  | cUnit
  deriving DecidableEq, Repr

/-- Runtime value stored in a register or array slot. -/
inductive Val where
  | vInt  (n : Int)
  | vBool (b : Bool)
  | vUnit
  | vArr  (ptr : Nat)
  deriving DecidableEq, Repr

/-- Lower a compile-time constant scalar to a runtime value. -/
def ConstElem.toVal : ConstElem → Val
  | .cInt n  => .vInt n
  | .cBool b => .vBool b
  | .cUnit   => .vUnit

/-- True iff `v` is an unboxed scalar carrying no Perceus heap reference. -/
def Val.isScalar : Val → Bool
  | .vArr _ => false
  | _       => true

theorem constElem_toVal_isScalar (c : ConstElem) : c.toVal.isScalar = true := by
  cases c <;> rfl

theorem map_constElem_all_scalar (cs : List ConstElem) :
    ∀ v ∈ cs.map ConstElem.toVal, v.isScalar = true := by
  intro v hv
  induction cs with
  | nil => simp at hv
  | cons c rest ih =>
    simp only [List.map_cons, List.mem_cons] at hv
    cases hv with
    | inl h => rw [h]; exact constElem_toVal_isScalar c
    | inr h => exact ih h

/-- Runtime array object combining the 16-byte `S1RcHdr` (`rc`, `meta`) and flat payload `elems`. -/
structure ArrObj where
  region : MemRegion
  rc     : BitVec 64
  hdrMeta : BitVec 64
  elems  : List Val
  alive  : Bool
  deriving DecidableEq, Repr

/-- Memory store separating static `.rodata` (`ptr < rodataBound`) from heap (`rodataBound ≤ ptr < nextHeapPtr`). -/
structure Store where
  rodataBound  : Nat
  nextHeapPtr  : Nat
  objs         : Nat → Option ArrObj
  heapAllocs   : Nat
  heapFrees    : Nat
  rodataWrites : Nat

/-- Update a single address in the store's object map. -/
def Store.writeObj (s : Store) (p : Nat) (o : ArrObj) : Store :=
  { s with objs := fun q => if q = p then some o else s.objs q }

/-- Allocate a fresh heap array with `rc = RC_UNIQUE (1)`. -/
def Store.allocHeapArr (s : Store) (elems : List Val) : Store × Nat :=
  let p := s.nextHeapPtr
  let obj : ArrObj :=
    { region := .heap
      rc     := RC_UNIQUE
      hdrMeta := S1_ARR_META_FLAT_SCALAR
      elems  := elems
      alive  := true }
  let s' : Store :=
    { s with
      nextHeapPtr := p + 1
      objs        := fun q => if q = p then some obj else s.objs q
      heapAllocs  := s.heapAllocs + 1 }
  (s', p)

/-- Build a `.rodata` immortal array object from compile-time constant scalar elements. -/
def mkRodataObj (cs : List ConstElem) : ArrObj :=
  { region := .rodata
    rc     := RC_IMMORTAL
    hdrMeta := S1_ARR_META_FLAT_SCALAR
    elems  := cs.map ConstElem.toVal
    alive  := true }

/-- Build an initial store populated with static `.rodata` constant arrays at addresses `0 .. table.length - 1`. -/
def Store.initWithRodata (table : List (List ConstElem)) : Store :=
  { rodataBound  := table.length
    nextHeapPtr  := table.length
    objs         := fun p =>
      match table[p]? with
      | some cs => some (mkRodataObj cs)
      | none    => none
    heapAllocs   := 0
    heapFrees    := 0
    rodataWrites := 0 }

/-- Machine state: store, finite register file, and trap flag. -/
structure State where
  store   : Store
  regs    : List Val
  trapped : Bool

/-- Count how many registers currently hold `Val.vArr p`. -/
def refCount (regs : List Val) (p : Nat) : Nat :=
  regs.count (Val.vArr p)

/-- Well-formedness of a store's `.rodata` / `.heap` separation and immortal sentinel invariants. -/
structure StoreWF (s : Store) : Prop where
  bound_le       : s.rodataBound ≤ s.nextHeapPtr
  no_rodata_wr   : s.rodataWrites = 0
  rodata_inv     : ∀ p o, p < s.rodataBound → s.objs p = some o →
                     o.region = .rodata ∧ o.rc = RC_IMMORTAL ∧ o.alive = true ∧
                     (∀ v ∈ o.elems, v.isScalar = true)
  heap_inv       : ∀ p o, s.rodataBound ≤ p → s.objs p = some o →
                     p < s.nextHeapPtr ∧ o.region = .heap ∧ o.rc ≠ RC_IMMORTAL ∧
                     (∀ v ∈ o.elems, v.isScalar = true)
  unalloc_none   : ∀ p, s.nextHeapPtr ≤ p → s.objs p = none

/-- Exact Perceus reference-count invariant linking live heap objects to register references. -/
structure PerceusStateInv (st : State) : Prop where
  wf            : StoreWF st.store
  regs_in_bound : ∀ (r p : Nat), st.regs[r]? = some (Val.vArr p) →
                    ∃ o, st.store.objs p = some o ∧ o.alive = true
  heap_rc_exact : ∀ p o, st.store.rodataBound ≤ p → st.store.objs p = some o →
                    (o.alive = true →
                      refCount st.regs p ≤ RC_MAX_HEAP ∧
                      o.rc = BitVec.ofNat 64 (refCount st.regs p) ∧
                      0 < refCount st.regs p) ∧
                    (o.alive = false →
                      o.rc = RC_ZERO ∧ refCount st.regs p = 0)
  regs_len_safe : st.regs.length ≤ RC_MAX_HEAP

/-! ### Helper Lemmas on `List.count` and `List.set` -/

theorem count_le_length (l : List Val) (x : Val) : l.count x ≤ l.length :=
  List.count_le_length

theorem count_set_eq {l : List Val} {i : Nat} {v x : Val} (hi : i < l.length) :
    (l.set i v).count x =
      l.count x - (if l[i] == x then 1 else 0) + (if v == x then 1 else 0) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.count_cons, List.getElem_cons_zero]
      omega
    | succ j =>
      simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
      have hj : j < t.length := Nat.lt_of_succ_lt_succ hi
      have hih := ih hj
      have hle : (if t[j] == x then 1 else 0) ≤ t.count x := by
        cases hc : (t[j] == x)
        · simp
        · simp only [↓reduceIte]
          have hmem : t[j] ∈ t := List.getElem_mem hj
          have heq : t[j] = x := eq_of_beq hc
          rw [heq] at hmem
          exact List.count_pos_iff.mpr hmem
      omega

theorem count_pos_of_getElem? {l : List Val} {i : Nat} {x : Val} (h : l[i]? = some x) :
    0 < l.count x := by
  have hi : i < l.length := by
    cases hlt : decide (i < l.length)
    · have hge : l.length ≤ i := by simpa using hlt
      rw [List.getElem?_eq_none hge] at h
      cases h
    · simpa using hlt
  rw [List.getElem?_eq_getElem hi] at h
  injection h with hx
  have hmem : x ∈ l := hx ▸ List.getElem_mem hi
  exact List.count_pos_iff.mpr hmem

theorem getElem?_ne_of_count_zero {l : List Val} {i : Nat} {x : Val} (hc : l.count x = 0) :
    l[i]? ≠ some x := by
  intro h
  have hpos := count_pos_of_getElem? h
  omega

/-- Specialized uniqueness lemma for array pointers (`Val.vArr p`), completely clean and general. -/
theorem unique_arr_ref_no_alias {l : List Val} {i j p : Nat}
    (hc : refCount l p = 1) (hi : l[i]? = some (.vArr p)) (hne : j ≠ i) :
    l[j]? ≠ some (.vArr p) := by
  intro hj
  have hilt : i < l.length := by
    cases hlt : decide (i < l.length)
    · rw [List.getElem?_eq_none (by simpa using hlt)] at hi; cases hi
    · simpa using hlt
  have hset_count : refCount (l.set i .vUnit) p = 0 := by
    unfold refCount at hc ⊢
    rw [count_set_eq hilt]
    rw [List.getElem?_eq_getElem hilt] at hi
    injection hi with hix
    have h1 : (l[i] == Val.vArr p) = true := by rw [hix]; exact beq_self_eq_true _
    have h2 : (Val.vUnit == Val.vArr p) = false := rfl
    rw [h1, h2, hc]
    simp
  have hget : (l.set i .vUnit)[j]? = some (.vArr p) := by
    rw [List.getElem?_set_ne hne.symm]
    exact hj
  have hpos : 0 < refCount (l.set i .vUnit) p := count_pos_of_getElem? hget
  omega

theorem list_set_all_scalar {elems : List Val} {idx : Nat} {v : Val}
    (hall : ∀ u ∈ elems, u.isScalar = true) (hv : v.isScalar = true) :
    ∀ u ∈ elems.set idx v, u.isScalar = true := by
  induction elems generalizing idx with
  | nil => intro u hu; simp at hu
  | cons a t ih =>
    cases idx with
    | zero =>
      intro u hu
      simp only [List.set_cons_zero, List.mem_cons] at hu
      cases hu with
      | inl h => rw [h]; exact hv
      | inr h => exact hall u (List.mem_cons_of_mem a h)
    | succ j =>
      intro u hu
      simp only [List.set_cons_succ, List.mem_cons] at hu
      cases hu with
      | inl h => rw [h]; exact hall a (List.mem_cons_self ..)
      | inr h => exact ih (fun w hw => hall w (List.mem_cons_of_mem a hw)) u h

theorem list_append_scalar {elems : List Val} {v : Val}
    (hall : ∀ u ∈ elems, u.isScalar = true) (hv : v.isScalar = true) :
    ∀ u ∈ elems ++ [v], u.isScalar = true := by
  intro u hu
  simp only [List.mem_append, List.mem_singleton] at hu
  cases hu with
  | inl h => exact hall u h
  | inr h => rw [h]; exact hv

/-! ============================================================================
    Part 3: Operational Semantics (`mkArrLit`, `loadRodataArr`, `dup`/`drop`, COW)
    ============================================================================ -/

/-- Register-machine IR with Perceus ownership and COW array operations. -/
inductive Op where
  /-- Load a compile-time scalar constant into empty register `dst`. -/
  | movConst      (dst : Nat) (c : ConstElem)
  /-- Unoptimized literal array construction: allocates a fresh heap array (`rc = 1`). -/
  | mkArrLit      (dst : Nat) (elems : List ConstElem)
  /-- Promoted literal array load: loads static `.rodata` pointer (`rc = RC_IMMORTAL`, 0 heap alloc). -/
  | loadRodataArr (dst : Nat) (roPtr : Nat)
  /-- Perceus `dup`: copy `src` into empty `dst`, incrementing `rc` (no-op if `RC_IMMORTAL`). -/
  | dupInto       (dst : Nat) (src : Nat)
  /-- Perceus `drop`: consume `r` (set to `vUnit`), decrementing `rc` and freeing at 0 (no-op if `RC_IMMORTAL`). -/
  | dropReg       (r : Nat)
  /-- Borrow `src` and store its length in empty `dst`. -/
  | arrLen        (dst : Nat) (src : Nat)
  /-- Borrow `src` and store `elems[idx]` in empty `dst`. -/
  | arrGet        (dst : Nat) (src : Nat) (idx : Nat)
  /-- Perceus COW update: consumes `src`, updates `idx` to scalar `valReg` (in-place iff `rc = 1`, else heap clone), writes result to `dst`. -/
  | arrSet        (dst : Nat) (src : Nat) (idx : Nat) (valReg : Nat)
  /-- Perceus COW append: consumes `src`, appends scalar `valReg` (in-place iff `rc = 1`, else heap clone), writes result to `dst`. -/
  | arrPush       (dst : Nat) (src : Nat) (valReg : Nat)
  deriving DecidableEq, Repr

/-- Perceus guarded `s1_rc_dup` on a store address `p`: exact no-op when `rc = RC_IMMORTAL`. -/
def storeDup (s : Store) (p : Nat) : Store × Bool :=
  match s.objs p with
  | none => (s, true)
  | some o =>
    if !o.alive then
      (s, true)
    else if o.rc == RC_IMMORTAL then
      (s, false)
    else
      let o' := { o with rc := o.rc + RC_STEP }
      let rw := if o.region == .rodata then s.rodataWrites + 1 else s.rodataWrites
      ({ (s.writeObj p o') with rodataWrites := rw }, false)

/-- Perceus guarded `s1_rc_drop` on a store address `p`: exact no-op when `rc = RC_IMMORTAL`. -/
def storeDrop (s : Store) (p : Nat) : Store × Bool :=
  match s.objs p with
  | none => (s, true)
  | some o =>
    if !o.alive then
      (s, true)
    else if o.rc == RC_IMMORTAL then
      (s, false)
    else
      let newRc := o.rc - RC_STEP
      let stillAlive := newRc != RC_ZERO
      let o' := { o with rc := newRc, alive := stillAlive }
      let rw := if o.region == .rodata then s.rodataWrites + 1 else s.rodataWrites
      let frees := if stillAlive then s.heapFrees else s.heapFrees + 1
      ({ (s.writeObj p o') with rodataWrites := rw, heapFrees := frees }, false)

/-- Perceus COW write helper shared by `arrSet` and `arrPush`. -/
def storeCowWrite (s : Store) (p : Nat) (newElems : List Val) : Store × Nat × Bool :=
  match s.objs p with
  | none => (s, 0, true)
  | some o =>
    if !o.alive then
      (s, 0, true)
    else if o.rc == RC_UNIQUE then
      -- Unique owner (`rc = 1`): mutate in place without allocating!
      let o' := { o with elems := newElems }
      let rw := if o.region == .rodata then s.rodataWrites + 1 else s.rodataWrites
      ({ (s.writeObj p o') with rodataWrites := rw }, p, false)
    else
      -- Shared heap (`rc ≥ 2`) OR immortal `.rodata` (`rc = RC_IMMORTAL`):
      -- clone into a fresh heap object (`rc = 1`) and drop the consumed reference `p`.
      let (s1, pNew) := s.allocHeapArr newElems
      let (s2, tr) := storeDrop s1 p
      (s2, pNew, tr)

/-- Single-step operational semantics of `Op`. -/
def step (op : Op) (st : State) : State :=
  if st.trapped then st else
  match op with
  | .movConst dst c =>
    if dst < st.regs.length && st.regs[dst]? == some .vUnit then
      { st with regs := st.regs.set dst c.toVal }
    else
      { st with trapped := true }

  | .mkArrLit dst cs =>
    if dst < st.regs.length && st.regs[dst]? == some .vUnit then
      let (s', p) := st.store.allocHeapArr (cs.map ConstElem.toVal)
      { st with store := s', regs := st.regs.set dst (.vArr p) }
    else
      { st with trapped := true }

  | .loadRodataArr dst roPtr =>
    if dst < st.regs.length && st.regs[dst]? == some .vUnit then
      match st.store.objs roPtr with
      | some o =>
        if o.alive && o.region == .rodata && o.rc == RC_IMMORTAL then
          { st with regs := st.regs.set dst (.vArr roPtr) }
        else
          { st with trapped := true }
      | none => { st with trapped := true }
    else
      { st with trapped := true }

  | .dupInto dst src =>
    if dst < st.regs.length && src < st.regs.length && dst != src &&
       st.regs[dst]? == some .vUnit then
      match st.regs[src]? with
      | some (.vArr p) =>
        let (s', tr) := storeDup st.store p
        if tr then { st with store := s', trapped := true }
        else { st with store := s', regs := st.regs.set dst (.vArr p) }
      | some v =>
        { st with regs := st.regs.set dst v }
      | none => { st with trapped := true }
    else
      { st with trapped := true }

  | .dropReg r =>
    if r < st.regs.length then
      match st.regs[r]? with
      | some (.vArr p) =>
        let (s', tr) := storeDrop st.store p
        if tr then { st with store := s', trapped := true }
        else { st with store := s', regs := st.regs.set r .vUnit }
      | some _ =>
        { st with regs := st.regs.set r .vUnit }
      | none => { st with trapped := true }
    else
      { st with trapped := true }

  | .arrLen dst src =>
    if dst < st.regs.length && src < st.regs.length &&
       st.regs[dst]? == some .vUnit then
      match st.regs[src]? with
      | some (.vArr p) =>
        match st.store.objs p with
        | some o =>
          if o.alive then
            { st with regs := st.regs.set dst (.vInt o.elems.length) }
          else
            { st with trapped := true }
        | none => { st with trapped := true }
      | _ => { st with trapped := true }
    else
      { st with trapped := true }

  | .arrGet dst src idx =>
    if dst < st.regs.length && src < st.regs.length &&
       st.regs[dst]? == some .vUnit then
      match st.regs[src]? with
      | some (.vArr p) =>
        match st.store.objs p with
        | some o =>
          if o.alive then
            match o.elems[idx]? with
            | some v =>
              if v.isScalar then
                { st with regs := st.regs.set dst v }
              else
                { st with trapped := true }
            | none => { st with trapped := true }
          else
            { st with trapped := true }
        | none => { st with trapped := true }
      | _ => { st with trapped := true }
    else
      { st with trapped := true }

  | .arrSet dst src idx valReg =>
    if dst < st.regs.length && src < st.regs.length && valReg < st.regs.length &&
       (dst == src || st.regs[dst]? == some .vUnit) then
      match st.regs[src]?, st.regs[valReg]? with
      | some (.vArr p), some v =>
        if v.isScalar then
          match st.store.objs p with
          | some o =>
            if o.alive && idx < o.elems.length then
              let newElems := o.elems.set idx v
              let (s', pNew, tr) := storeCowWrite st.store p newElems
              if tr then { st with store := s', trapped := true }
              else
                let regs1 := st.regs.set src .vUnit
                let regs2 := regs1.set dst (.vArr pNew)
                { st with store := s', regs := regs2 }
            else
              { st with trapped := true }
          | none => { st with trapped := true }
        else
          { st with trapped := true }
      | _, _ => { st with trapped := true }
    else
      { st with trapped := true }

  | .arrPush dst src valReg =>
    if dst < st.regs.length && src < st.regs.length && valReg < st.regs.length &&
       (dst == src || st.regs[dst]? == some .vUnit) then
      match st.regs[src]?, st.regs[valReg]? with
      | some (.vArr p), some v =>
        if v.isScalar then
          match st.store.objs p with
          | some o =>
            if o.alive then
              let newElems := o.elems ++ [v]
              let (s', pNew, tr) := storeCowWrite st.store p newElems
              if tr then { st with store := s', trapped := true }
              else
                let regs1 := st.regs.set src .vUnit
                let regs2 := regs1.set dst (.vArr pNew)
                { st with store := s', regs := regs2 }
            else
              { st with trapped := true }
          | none => { st with trapped := true }
        else
          { st with trapped := true }
      | _, _ => { st with trapped := true }
    else
      { st with trapped := true }

/-- Multi-step execution of an instruction sequence. -/
def exec : List Op → State → State
  | [], st => st
  | op :: rest, st => exec rest (step op st)

theorem exec_nil (st : State) : exec [] st = st := rfl
theorem exec_cons (op : Op) (rest : List Op) (st : State) :
    exec (op :: rest) st = exec rest (step op st) := rfl

theorem exec_append (p1 p2 : List Op) (st : State) :
    exec (p1 ++ p2) st = exec p2 (exec p1 st) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons op rest ih => simp [exec_cons, ih]

/-! ============================================================================
    Part 4: No-Op `dup`/`drop`, Zero Heap Alloc, `.rodata` Immutability & Safety
    ============================================================================ -/

/-- `storeDup` on an alive immortal `.rodata` array is an exact store no-op. -/
theorem storeDup_immortal_noop {s : Store} {p : Nat} {o : ArrObj}
    (ho : s.objs p = some o) (halive : o.alive = true) (hrc : o.rc = RC_IMMORTAL) :
    storeDup s p = (s, false) := by
  simp [storeDup, ho, halive, hrc]

/-- `storeDrop` on an alive immortal `.rodata` array is an exact store no-op (never frees). -/
theorem storeDrop_immortal_noop {s : Store} {p : Nat} {o : ArrObj}
    (ho : s.objs p = some o) (halive : o.alive = true) (hrc : o.rc = RC_IMMORTAL) :
    storeDrop s p = (s, false) := by
  simp [storeDrop, ho, halive, hrc]

/-- `loadRodataArr` performs strictly zero heap allocations and zero `.rodata` writes. -/
theorem loadRodataArr_zero_heap_alloc (st : State) (dst roPtr : Nat) :
    (step (.loadRodataArr dst roPtr) st).store = st.store := by
  simp only [step]
  split
  · rfl
  · split
    · cases h : st.store.objs roPtr with
      | none => rfl
      | some o =>
        simp only []
        split <;> rfl
    · rfl

/-- `movConst` never modifies `st.store`. -/
theorem movConst_preserves_store (st : State) (dst : Nat) (c : ConstElem) :
    (step (.movConst dst c) st).store = st.store := by
  simp only [step]
  repeat (first | split | rfl)

/-- `arrLen` never modifies `st.store`. -/
theorem arrLen_preserves_store (st : State) (dst src : Nat) :
    (step (.arrLen dst src) st).store = st.store := by
  simp only [step]
  repeat (first | split | rfl)

/-- `arrGet` never modifies `st.store`. -/
theorem arrGet_preserves_store (st : State) (dst src idx : Nat) :
    (step (.arrGet dst src idx) st).store = st.store := by
  simp only [step]
  repeat (first | split | rfl)

/-- `mkArrLit` allocates exactly 1 heap object when it succeeds. -/
theorem mkArrLit_allocates_one {st : State} {dst : Nat} {cs : List ConstElem}
    (htr : st.trapped = false) (hlt : dst < st.regs.length) (hunit : st.regs[dst]? = some .vUnit) :
    (step (.mkArrLit dst cs) st).store.heapAllocs = st.store.heapAllocs + 1 := by
  simp only [step, htr, Bool.false_eq_true, ↓reduceIte, hlt, decide_true, hunit, beq_self_eq_true,
             Bool.and_self, Store.allocHeapArr]

/-- `storeCowWrite` on an immortal `.rodata` array NEVER writes to `.rodata`:
    it clones to a fresh heap array with `rc = RC_UNIQUE` and leaves the `.rodata` object intact. -/
theorem storeCowWrite_immortal_clones_to_heap {s : Store} {p : Nat} {o : ArrObj}
    {newElems : List Val}
    (hwf : StoreWF s) (hlt : p < s.rodataBound) (ho : s.objs p = some o) :
    let res := storeCowWrite s p newElems
    res.2.2 = false ∧
    res.2.1 = s.nextHeapPtr ∧
    res.1.objs p = some o ∧
    res.1.objs s.nextHeapPtr = some
      { region := .heap
        rc     := RC_UNIQUE
        hdrMeta := S1_ARR_META_FLAT_SCALAR
        elems  := newElems
        alive  := true } ∧
    res.1.rodataWrites = s.rodataWrites ∧
    res.1.heapAllocs = s.heapAllocs + 1 := by
  have ⟨hreg, hrc, halive, _⟩ := hwf.rodata_inv p o hlt ho
  have hne_uniq : (o.rc == RC_UNIQUE) = false := by
    rw [hrc]; decide
  have hp_ne_next : p ≠ s.nextHeapPtr := by
    have := hwf.bound_le; omega
  have hobj_after_alloc : (s.allocHeapArr newElems).1.objs p = some o := by
    simp [Store.allocHeapArr, hp_ne_next, ho]
  have hdrop : storeDrop (s.allocHeapArr newElems).1 p = ((s.allocHeapArr newElems).1, false) :=
    storeDrop_immortal_noop hobj_after_alloc halive hrc
  have hres : storeCowWrite s p newElems = ((s.allocHeapArr newElems).1, s.nextHeapPtr, false) := by
    simp only [storeCowWrite, ho, halive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne_uniq]
    have h2 : (s.allocHeapArr newElems).2 = s.nextHeapPtr := rfl
    rw [hdrop, h2]
  rw [hres]
  refine ⟨rfl, rfl, hobj_after_alloc, ?_, rfl, rfl⟩
  simp [Store.allocHeapArr]

/-- Every single step leaves all `.rodata` objects (`p < rodataBound`) completely immutable
    and preserves `rodataWrites = 0` under `StoreWF`. -/
theorem step_rodata_immutable {op : Op} {st : State} (hwf : StoreWF st.store) :
    (∀ p, p < st.store.rodataBound → (step op st).store.objs p = st.store.objs p) ∧
    (step op st).store.rodataBound = st.store.rodataBound ∧
    (step op st).store.rodataWrites = 0 := by
  have h0 : st.store.rodataWrites = 0 := hwf.no_rodata_wr
  have hble : st.store.rodataBound ≤ st.store.nextHeapPtr := hwf.bound_le
  -- Helper for storeDup
  have hdup : ∀ q,
      (∀ p, p < st.store.rodataBound → (storeDup st.store q).1.objs p = st.store.objs p) ∧
      (storeDup st.store q).1.rodataBound = st.store.rodataBound ∧
      (storeDup st.store q).1.rodataWrites = 0 := by
    intro q
    unfold storeDup
    cases hq : st.store.objs q with
    | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
    | some o =>
      by_cases hal : o.alive = true
      · by_cases hrc : o.rc = RC_IMMORTAL
        · simp [hal, hrc, h0]
        · have hqge : st.store.rodataBound ≤ q := by
            by_cases hlt : q < st.store.rodataBound
            · exfalso; exact hrc (hwf.rodata_inv q o hlt hq).2.1
            · omega
          have hreg : o.region = .heap := (hwf.heap_inv q o hqge hq).2.1
          have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hreg]; rfl
          have hbeq : (o.rc == RC_IMMORTAL) = false := by
            cases hc : (o.rc == RC_IMMORTAL)
            · rfl
            · exfalso; exact hrc (eq_of_beq hc)
          simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq, hne_ro, h0,
                     Store.writeObj]
          refine ⟨fun p hp => ?_, trivial, trivial⟩
          have hne : p ≠ q := by omega
          simp [hne]
      · simp [hal, h0]
  -- Helper for storeDrop
  have hdrop : ∀ s q, StoreWF s →
      (∀ p, p < s.rodataBound → (storeDrop s q).1.objs p = s.objs p) ∧
      (storeDrop s q).1.rodataBound = s.rodataBound ∧
      (storeDrop s q).1.rodataWrites = 0 := by
    intro s q hwfs
    unfold storeDrop
    cases hq : s.objs q with
    | none => exact ⟨fun _ _ => rfl, rfl, hwfs.no_rodata_wr⟩
    | some o =>
      by_cases hal : o.alive = true
      · by_cases hrc : o.rc = RC_IMMORTAL
        · simp [hal, hrc, hwfs.no_rodata_wr]
        · have hqge : s.rodataBound ≤ q := by
            by_cases hlt : q < s.rodataBound
            · exfalso; exact hrc (hwfs.rodata_inv q o hlt hq).2.1
            · omega
          have hreg : o.region = .heap := (hwfs.heap_inv q o hqge hq).2.1
          have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hreg]; rfl
          have hbeq : (o.rc == RC_IMMORTAL) = false := by
            cases hc : (o.rc == RC_IMMORTAL)
            · rfl
            · exfalso; exact hrc (eq_of_beq hc)
          simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq, hne_ro,
                     hwfs.no_rodata_wr, Store.writeObj]
          refine ⟨fun p hp => ?_, trivial, trivial⟩
          have hne : p ≠ q := by omega
          simp [hne]
      · simp [hal, hwfs.no_rodata_wr]
  -- Helper for allocHeapArr preserving StoreWF
  have halloc_wf : ∀ elems, (∀ v ∈ elems, v.isScalar = true) →
      StoreWF (st.store.allocHeapArr elems).1 := by
    intro elems hsc
    refine ⟨by simp [Store.allocHeapArr]; omega, by simp [Store.allocHeapArr, h0], ?_, ?_, ?_⟩
    · intro p o hp ho
      have hne : p ≠ st.store.nextHeapPtr := by simp [Store.allocHeapArr] at hp; omega
      simp [Store.allocHeapArr, hne] at ho
      exact hwf.rodata_inv p o hp ho
    · intro p o hp ho
      simp only [Store.allocHeapArr] at hp ho ⊢
      by_cases hpeq : p = st.store.nextHeapPtr
      · subst hpeq
        simp only [↓reduceIte, Option.some.injEq] at ho
        subst ho
        exact ⟨Nat.lt_succ_self _, rfl, rc_immortal_ne_unique.symm, hsc⟩
      · simp only [hpeq, ↓reduceIte] at ho
        have ⟨h1, h2, h3, h4⟩ := hwf.heap_inv p o hp ho
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
    · intro p hp
      simp only [Store.allocHeapArr] at hp ⊢
      have hne : p ≠ st.store.nextHeapPtr := by omega
      simp only [hne, ↓reduceIte]
      exact hwf.unalloc_none p (by omega)
  -- Helper for storeCowWrite
  have hcow : ∀ q elems, (∀ v ∈ elems, v.isScalar = true) →
      (∀ p, p < st.store.rodataBound → (storeCowWrite st.store q elems).1.objs p = st.store.objs p) ∧
      (storeCowWrite st.store q elems).1.rodataBound = st.store.rodataBound ∧
      (storeCowWrite st.store q elems).1.rodataWrites = 0 := by
    intro q elems hsc
    unfold storeCowWrite
    cases hq : st.store.objs q with
    | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
    | some o =>
      by_cases hal : o.alive = true
      · by_cases huniq : o.rc = RC_UNIQUE
        · have hqge : st.store.rodataBound ≤ q := by
            by_cases hlt : q < st.store.rodataBound
            · exfalso
              have hrc := (hwf.rodata_inv q o hlt hq).2.1
              exact rc_immortal_ne_unique (hrc.symm.trans huniq)
            · omega
          have hreg : o.region = .heap := (hwf.heap_inv q o hqge hq).2.1
          have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hreg]; rfl
          simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, huniq, beq_self_eq_true,
                     hne_ro, h0, Store.writeObj]
          refine ⟨fun p hp => ?_, trivial, trivial⟩
          have hne : p ≠ q := by omega
          simp [hne]
        · have hbeq : (o.rc == RC_UNIQUE) = false := by
            cases hc : (o.rc == RC_UNIQUE)
            · rfl
            · exfalso; exact huniq (eq_of_beq hc)
          simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq]
          have hwfa := halloc_wf elems hsc
          have ⟨hd1, hd2, hd3⟩ := hdrop (st.store.allocHeapArr elems).1 q hwfa
          refine ⟨fun p hp => ?_, by simpa [Store.allocHeapArr] using hd2, hd3⟩
          have h1 := hd1 p (by simpa [Store.allocHeapArr] using hp)
          have hne : p ≠ st.store.nextHeapPtr := by omega
          simpa [Store.allocHeapArr, hne] using h1
      · simp [hal, h0]
  -- Now dispatch on `op`
  by_cases htr : st.trapped = true
  · simp [step, htr, h0]
  · simp only [Bool.not_eq_true] at htr
    cases op with
    | movConst dst c =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split <;> exact ⟨fun _ _ => rfl, rfl, h0⟩
    | mkArrLit dst cs =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split
      · refine ⟨fun p hp => ?_, rfl, h0⟩
        have hne : p ≠ st.store.nextHeapPtr := by omega
        simp [Store.allocHeapArr, hne]
      · exact ⟨fun _ _ => rfl, rfl, h0⟩
    | loadRodataArr dst roPtr =>
      rw [loadRodataArr_zero_heap_alloc]
      exact ⟨fun _ _ => rfl, rfl, h0⟩
    | dupInto dst src =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split
      · cases hsr : st.regs[src]? with
        | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
        | some v =>
          cases v with
          | vArr q =>
            simp only []
            have hd := hdup q
            cases hsd : storeDup st.store q with
            | mk s' tr =>
              simp only [hsd] at hd ⊢
              split <;> exact hd
          | _ => exact ⟨fun _ _ => rfl, rfl, h0⟩
      · exact ⟨fun _ _ => rfl, rfl, h0⟩
    | dropReg r =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split
      · cases hrr : st.regs[r]? with
        | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
        | some v =>
          cases v with
          | vArr q =>
            simp only []
            have hd := hdrop st.store q hwf
            cases hsd : storeDrop st.store q with
            | mk s' tr =>
              simp only [hsd] at hd ⊢
              split <;> exact hd
          | _ => exact ⟨fun _ _ => rfl, rfl, h0⟩
      · exact ⟨fun _ _ => rfl, rfl, h0⟩
    | arrLen dst src =>
      rw [arrLen_preserves_store]
      exact ⟨fun _ _ => rfl, rfl, h0⟩
    | arrGet dst src idx =>
      rw [arrGet_preserves_store]
      exact ⟨fun _ _ => rfl, rfl, h0⟩
    | arrSet dst src idx valReg =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split
      · cases hsr : st.regs[src]? with
        | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
        | some sv =>
          cases sv with
          | vArr q =>
            cases hvr : st.regs[valReg]? with
            | some v =>
              by_cases hvsc : v.isScalar = true
              · simp only [hvsc, ↓reduceIte]
                cases hqo : st.store.objs q with
                | some o =>
                  by_cases hcond : (o.alive && decide (idx < o.elems.length)) = true
                  · simp only [hcond, ↓reduceIte]
                    have hall : ∀ u ∈ o.elems, u.isScalar = true := by
                      by_cases hlt : q < st.store.rodataBound
                      · exact (hwf.rodata_inv q o hlt hqo).2.2.2
                      · exact (hwf.heap_inv q o (by omega) hqo).2.2.2
                    have hsc' := list_set_all_scalar (idx := idx) hall hvsc
                    split <;> exact hcow q (o.elems.set idx v) hsc'
                  · simp only [Bool.not_eq_true] at hcond
                    simp [hcond, h0]
                | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
              · simp only [Bool.not_eq_true] at hvsc
                simp [hvsc, h0]
            | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
          | _ => exact ⟨fun _ _ => rfl, rfl, h0⟩
      · exact ⟨fun _ _ => rfl, rfl, h0⟩
    | arrPush dst src valReg =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split
      · cases hsr : st.regs[src]? with
        | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
        | some sv =>
          cases sv with
          | vArr q =>
            cases hvr : st.regs[valReg]? with
            | some v =>
              by_cases hvsc : v.isScalar = true
              · simp only [hvsc, ↓reduceIte]
                cases hqo : st.store.objs q with
                | some o =>
                  by_cases hal : o.alive = true
                  · simp only [hal, ↓reduceIte]
                    have hall : ∀ u ∈ o.elems, u.isScalar = true := by
                      by_cases hlt : q < st.store.rodataBound
                      · exact (hwf.rodata_inv q o hlt hqo).2.2.2
                      · exact (hwf.heap_inv q o (by omega) hqo).2.2.2
                    have hsc' := list_append_scalar hall hvsc
                    split <;> exact hcow q (o.elems ++ [v]) hsc'
                  · simp only [Bool.not_eq_true] at hal
                    simp [hal, h0]
                | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
              · simp only [Bool.not_eq_true] at hvsc
                simp [hvsc, h0]
            | none => exact ⟨fun _ _ => rfl, rfl, h0⟩
          | _ => exact ⟨fun _ _ => rfl, rfl, h0⟩
      · exact ⟨fun _ _ => rfl, rfl, h0⟩

/-- Helper: `Store.initWithRodata` satisfies `StoreWF`. -/
theorem initWithRodata_wf (table : List (List ConstElem)) :
    StoreWF (Store.initWithRodata table) := by
  refine ⟨Nat.le_refl _, rfl, ?_, ?_, ?_⟩
  · intro p o hp ho
    simp only [Store.initWithRodata] at hp ho
    rw [List.getElem?_eq_getElem hp] at ho
    injection ho with hoeq
    subst hoeq
    exact ⟨rfl, rfl, rfl, map_constElem_all_scalar _⟩
  · intro p o hp ho
    simp only [Store.initWithRodata] at hp ho
    rw [List.getElem?_eq_none hp] at ho
    cases ho
  · intro p hp
    simp only [Store.initWithRodata] at hp ⊢
    rw [List.getElem?_eq_none hp]

/-- Initial empty-register state with `.rodata` table satisfies `PerceusStateInv`. -/
theorem initState_PerceusStateInv (table : List (List ConstElem)) (numRegs : Nat)
    (hregs : numRegs ≤ RC_MAX_HEAP) :
    PerceusStateInv
      { store := Store.initWithRodata table
        regs := List.replicate numRegs .vUnit
        trapped := false } := by
  refine ⟨initWithRodata_wf table, ?_, ?_, by simp [hregs]⟩
  · intro r p hr
    by_cases hlt : r < numRegs
    · rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_replicate] at hr
      cases hr
    · rw [List.getElem?_eq_none (by simp; omega)] at hr
      cases hr
  · intro p o hp ho
    simp only [Store.initWithRodata] at hp ho
    rw [List.getElem?_eq_none hp] at ho
    cases ho

/-- A read-only instruction performs zero heap allocations (no `mkArrLit`, `arrSet`, `arrPush`). -/
def Op.isReadOnly : Op → Bool
  | .movConst _ _      => true
  | .loadRodataArr _ _ => true
  | .dupInto _ _       => true
  | .dropReg _         => true
  | .arrLen _ _        => true
  | .arrGet _ _ _      => true
  | .mkArrLit _ _      => false
  | .arrSet _ _ _ _    => false
  | .arrPush _ _ _     => false

theorem step_readOnly_zero_heap_alloc {op : Op} {st : State} (hro : op.isReadOnly = true) :
    (step op st).store.heapAllocs = st.store.heapAllocs := by
  by_cases htr : st.trapped = true
  · simp [step, htr]
  · simp only [Bool.not_eq_true] at htr
    cases op with
    | movConst dst c =>
      rw [movConst_preserves_store]
    | loadRodataArr dst roPtr =>
      rw [loadRodataArr_zero_heap_alloc]
    | dupInto dst src =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split
      · cases st.regs[src]? with
        | none => rfl
        | some v =>
          cases v with
          | vArr p =>
            have hdup_ha : (storeDup st.store p).1.heapAllocs = st.store.heapAllocs := by
              unfold storeDup
              repeat (first | split | rfl)
            cases hsd : storeDup st.store p with
            | mk s' tr =>
              simp only [hsd] at hdup_ha ⊢
              split <;> exact hdup_ha
          | _ => rfl
      · rfl
    | dropReg r =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      split
      · cases st.regs[r]? with
        | none => rfl
        | some v =>
          cases v with
          | vArr p =>
            have hdrop_ha : (storeDrop st.store p).1.heapAllocs = st.store.heapAllocs := by
              unfold storeDrop
              repeat (first | split | rfl)
            cases hsd : storeDrop st.store p with
            | mk s' tr =>
              simp only [hsd] at hdrop_ha ⊢
              split <;> exact hdrop_ha
          | _ => rfl
      · rfl
    | arrLen dst src =>
      rw [arrLen_preserves_store]
    | arrGet dst src idx =>
      rw [arrGet_preserves_store]
    | mkArrLit _ _ => cases hro
    | arrSet _ _ _ _ => cases hro
    | arrPush _ _ _ => cases hro

/-- Any read-only program using promoted `.rodata` arrays performs strictly ZERO heap allocations. -/
theorem exec_readOnly_zero_heap_alloc {ops : List Op} {st : State}
    (hro : ∀ op ∈ ops, op.isReadOnly = true) :
    (exec ops st).store.heapAllocs = st.store.heapAllocs := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    rw [exec_cons]
    have h1 := step_readOnly_zero_heap_alloc (st := st) (hro op (List.mem_cons_self ..))
    have h2 := ih (st := step op st) (fun o ho => hro o (List.mem_cons_of_mem _ ho))
    exact h2.trans h1

/-! ### Preservation of `PerceusStateInv` Across `step` and `exec` -/

/-- Updating a single register from `vUnit` to a scalar preserves `refCount` for every `p`. -/
theorem refCount_set_unit_to_scalar {regs : List Val} {dst : Nat} {v : Val}
    (hlt : dst < regs.length) (hunit : regs[dst]? = some .vUnit) (hsc : v.isScalar = true) (p : Nat) :
    refCount (regs.set dst v) p = refCount regs p := by
  unfold refCount
  rw [count_set_eq hlt]
  rw [List.getElem?_eq_getElem hlt] at hunit
  injection hunit with hu
  have h1 : (regs[dst] == Val.vArr p) = false := by rw [hu]; rfl
  have h2 : (v == Val.vArr p) = false := by
    cases v <;> simp [Val.isScalar] at hsc ⊢
  rw [h1, h2]
  simp

/-- Updating a single register from `vUnit` to `vArr q` increments `refCount` at `q` by 1
    and leaves `refCount` at all `p ≠ q` unchanged. -/
theorem refCount_set_unit_to_arr {regs : List Val} {dst q : Nat}
    (hlt : dst < regs.length) (hunit : regs[dst]? = some .vUnit) (p : Nat) :
    refCount (regs.set dst (.vArr q)) p =
      if p = q then refCount regs p + 1 else refCount regs p := by
  unfold refCount
  rw [count_set_eq hlt]
  rw [List.getElem?_eq_getElem hlt] at hunit
  injection hunit with hu
  have h1 : (regs[dst] == Val.vArr p) = false := by rw [hu]; rfl
  rw [h1]
  by_cases hpq : p = q
  · subst hpq; simp
  · have h2 : (Val.vArr q == Val.vArr p) = false := by
      cases hc : (Val.vArr q == Val.vArr p)
      · rfl
      · exfalso; have := eq_of_beq hc; injection this with h; exact hpq h.symm
    simp [hpq, h2]

/-- Clearing a register holding `vArr q` to `vUnit` decrements `refCount` at `q` by 1
    and leaves `refCount` at all `p ≠ q` unchanged. -/
theorem refCount_clear_arr {regs : List Val} {r q : Nat}
    (hlt : r < regs.length) (harr : regs[r]? = some (.vArr q)) (p : Nat) :
    refCount (regs.set r .vUnit) p =
      if p = q then refCount regs p - 1 else refCount regs p := by
  unfold refCount
  rw [count_set_eq hlt]
  rw [List.getElem?_eq_getElem hlt] at harr
  injection harr with ha
  have h2 : (Val.vUnit == Val.vArr p) = false := rfl
  rw [h2]
  by_cases hpq : p = q
  · subst hpq
    have h1 : (regs[r] == Val.vArr p) = true := by rw [ha]; exact beq_self_eq_true _
    simp [h1]
  · have h1 : (regs[r] == Val.vArr p) = false := by
      rw [ha]
      cases hc : (Val.vArr q == Val.vArr p)
      · rfl
      · exfalso; have := eq_of_beq hc; injection this with h; exact hpq h.symm
    simp [hpq, h1]

/-- Helper: `step` preserves `PerceusStateInv` whenever the step does not trap (and trivially if it traps without mutating? Actually, let's check both trapped and non-trapped!).
    Notice that in `step`, whenever a trap occurs, `store` and `regs` are unchanged (for `dupInto`/`dropReg`/`arrSet`/`arrPush`, a trap only occurs on missing/dead object where `storeDup`/`storeDrop`/`storeCowWrite` returns `(st.store, true)` unchanged!). -/
theorem storeDup_preserves_on_trap {s : Store} {p : Nat}
    (htr : (storeDup s p).2 = true) : (storeDup s p).1 = s := by
  unfold storeDup at htr ⊢
  cases ho : s.objs p with
  | none => rfl
  | some o =>
    simp only [ho] at htr ⊢
    by_cases hal : o.alive = true
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htr ⊢
      by_cases hrc : o.rc = RC_IMMORTAL
      · simp [hrc] at htr
      · have hbeq : (o.rc == RC_IMMORTAL) = false := by
          cases hc : (o.rc == RC_IMMORTAL)
          · rfl
          · exfalso; exact hrc (eq_of_beq hc)
        simp [hbeq] at htr
    · simp [hal]

theorem storeDrop_preserves_on_trap {s : Store} {p : Nat}
    (htr : (storeDrop s p).2 = true) : (storeDrop s p).1 = s := by
  unfold storeDrop at htr ⊢
  cases ho : s.objs p with
  | none => rfl
  | some o =>
    simp only [ho] at htr ⊢
    by_cases hal : o.alive = true
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htr ⊢
      by_cases hrc : o.rc = RC_IMMORTAL
      · simp [hrc] at htr
      · have hbeq : (o.rc == RC_IMMORTAL) = false := by
          cases hc : (o.rc == RC_IMMORTAL)
          · rfl
          · exfalso; exact hrc (eq_of_beq hc)
        simp [hbeq] at htr
    · simp [hal]

/-- Helper: `PerceusStateInv` is preserved by setting `trapped := true` with unchanged store/regs. -/
theorem perceusInv_set_trapped {st : State} (h : PerceusStateInv st) :
    PerceusStateInv { st with trapped := true } :=
  ⟨h.wf, h.regs_in_bound, h.heap_rc_exact, h.regs_len_safe⟩

/-- Helper: `storeCowWrite` preserves `PerceusStateInv` when consuming `src` and writing to `dst`. -/
theorem cowWrite_preserves_PerceusStateInv
    {st : State} {dst src q : Nat} {newElems : List Val} {o : ArrObj}
    (hinv : PerceusStateInv st)
    (hdlt : dst < st.regs.length) (hslt : src < st.regs.length)
    (hdst_ok : dst = src ∨ st.regs[dst]? = some .vUnit)
    (hsrc : st.regs[src]? = some (.vArr q))
    (hqo : st.store.objs q = some o) (hal : o.alive = true)
    (hsc : ∀ u ∈ newElems, u.isScalar = true) :
    let res := storeCowWrite st.store q newElems
    res.2.2 = false ∧
    PerceusStateInv
      { store := res.1
        regs := (st.regs.set src .vUnit).set dst (.vArr res.2.1)
        trapped := st.trapped } := by
  have hwf := hinv.wf
  have hlen1 : (st.regs.set src .vUnit).length = st.regs.length := List.length_set
  have hlen2 : ((st.regs.set src .vUnit).set dst (.vArr (storeCowWrite st.store q newElems).2.1)).length =
               st.regs.length := by simp
  have hdst_unit_after_clear : (st.regs.set src .vUnit)[dst]? = some .vUnit := by
    cases hdst_ok with
    | inl heq => subst heq; rw [List.getElem?_set_self hslt]
    | inr hunit =>
      by_cases hds : dst = src
      · subst hds; rw [List.getElem?_set_self hslt]
      · rw [List.getElem?_set_ne (Ne.symm hds)]; exact hunit
  -- Case split on whether `o.rc = RC_UNIQUE`
  by_cases huniq : o.rc = RC_UNIQUE
  · -- Unique heap owner (`rc = 1`): in-place mutation
    have hqge : st.store.rodataBound ≤ q := by
      by_cases hlt : q < st.store.rodataBound
      · exfalso; exact rc_immortal_ne_unique ((hwf.rodata_inv q o hlt hqo).2.1.symm.trans huniq)
      · omega
    have ⟨hqlt, hqreg, hqneimm, _⟩ := hwf.heap_inv q o hqge hqo
    have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hqreg]; rfl
    have hres : storeCowWrite st.store q newElems =
        (st.store.writeObj q { o with elems := newElems }, q, false) := by
      simp only [storeCowWrite, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 huniq, beq_self_eq_true, hne_ro, Store.writeObj]
    rw [hres]
    refine ⟨rfl, ?_⟩
    have hrc_cnt : refCount ((st.regs.set src .vUnit).set dst (.vArr q)) = refCount st.regs := by
      funext p
      rw [refCount_set_unit_to_arr (by rw [hlen1]; exact hdlt) hdst_unit_after_clear p]
      rw [refCount_clear_arr hslt hsrc p]
      by_cases hpq : p = q
      · subst hpq
        have hpos : 0 < refCount st.regs p := count_pos_of_getElem? hsrc
        simp; omega
      · simp [hpq]
    refine ⟨?_, ?_, ?_, by simp [hinv.regs_len_safe]⟩
    · -- StoreWF
      refine ⟨hwf.bound_le, hwf.no_rodata_wr, ?_, ?_, ?_⟩
      · intro p ob hp hob
        simp only [Store.writeObj] at hp hob
        have hne : p ≠ q := by omega
        simp only [hne, ↓reduceIte] at hob
        exact hwf.rodata_inv p ob hp hob
      · intro p ob hp hob
        simp only [Store.writeObj] at hob
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte, Option.some.injEq] at hob
          subst hob
          exact ⟨hqlt, hqreg, hqneimm, hsc⟩
        · simp only [hpq, ↓reduceIte] at hob
          exact hwf.heap_inv p ob hp hob
      · intro p hp
        simp only [Store.writeObj] at hp ⊢
        have hne : p ≠ q := by omega
        simp only [hne, ↓reduceIte]
        exact hwf.unalloc_none p hp
    · -- regs_in_bound
      intro r p hr
      by_cases hrd : r = dst
      · subst hrd
        rw [List.getElem?_set_self (by rw [hlen1]; exact hdlt)] at hr
        injection hr with hpeq; injection hpeq with hpq; subst hpq
        exact ⟨{ o with elems := newElems }, by simp [Store.writeObj], hal⟩
      · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
        by_cases hrs : r = src
        · subst hrs; rw [List.getElem?_set_self hslt] at hr; cases hr
        · rw [List.getElem?_set_ne (Ne.symm hrs)] at hr
          have ⟨ob, hob, hobal⟩ := hinv.regs_in_bound r p hr
          by_cases hpq : p = q
          · subst hpq
            exact ⟨{ o with elems := newElems }, by simp [Store.writeObj], hal⟩
          · exact ⟨ob, by simp [Store.writeObj, hpq, hob], hobal⟩
    · -- heap_rc_exact
      intro p ob hp hob
      rw [hrc_cnt]
      simp only [Store.writeObj] at hob
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, Option.some.injEq] at hob
        subst hob
        exact hinv.heap_rc_exact p o hp hqo
      · simp only [hpq, ↓reduceIte] at hob
        exact hinv.heap_rc_exact p ob hp hob
  · -- Non-unique (`rc ≥ 2` on heap OR `rc = RC_IMMORTAL` on `.rodata`): COW clone to fresh heap ptr
    have hbeq_uniq : (o.rc == RC_UNIQUE) = false := by
      cases hc : (o.rc == RC_UNIQUE)
      · rfl
      · exfalso; exact huniq (eq_of_beq hc)
    let pNew := st.store.nextHeapPtr
    let s1 := (st.store.allocHeapArr newElems).1
    have hq_ne_new : q ≠ pNew := by
      by_cases hlt : q < st.store.rodataBound
      · have := hwf.bound_le; omega
      · have := (hwf.heap_inv q o (by omega) hqo).1; omega
    have hqo_s1 : s1.objs q = some o := by
      simp only [s1, Store.allocHeapArr]
      have hne : q ≠ st.store.nextHeapPtr := hq_ne_new
      simp [hne, hqo]
    -- Count refs in new register file
    have hrc_cnt : ∀ p, refCount ((st.regs.set src .vUnit).set dst (.vArr pNew)) p =
        if p = pNew then 1
        else if p = q then refCount st.regs p - 1
        else refCount st.regs p := by
      intro p
      rw [refCount_set_unit_to_arr (by rw [hlen1]; exact hdlt) hdst_unit_after_clear p]
      rw [refCount_clear_arr hslt hsrc p]
      by_cases hpn : p = pNew
      · subst hpn
        have hzero : refCount st.regs pNew = 0 := by
          by_cases hc : refCount st.regs pNew = 0
          · exact hc
          · exfalso
            have hmem : Val.vArr pNew ∈ st.regs := List.count_pos_iff.mp (by unfold refCount at hc; omega)
            have ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
            have ⟨ob, hob, _⟩ := hinv.regs_in_bound idx pNew (by rw [List.getElem?_eq_getElem hidx, hget])
            have hnone := hwf.unalloc_none pNew (Nat.le_refl _)
            rw [hnone] at hob; cases hob
        simp [hq_ne_new.symm, hzero]
      · simp [hpn]
    -- Sub-split: `o.rc = RC_IMMORTAL` (`.rodata`) vs heap `rc ≥ 2`
    by_cases himm : o.rc = RC_IMMORTAL
    · have hqlt : q < st.store.rodataBound := by
        by_cases hlt : q < st.store.rodataBound
        · exact hlt
        · exfalso; exact (hwf.heap_inv q o (by omega) hqo).2.2.1 himm
      have hdrop : storeDrop s1 q = (s1, false) := storeDrop_immortal_noop hqo_s1 hal himm
      have hres : storeCowWrite st.store q newElems = (s1, pNew, false) := by
        simp only [storeCowWrite, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq_uniq]
        have h1 : (st.store.allocHeapArr newElems).1 = s1 := rfl
        have h2 : (st.store.allocHeapArr newElems).2 = pNew := rfl
        rw [h1, h2, hdrop]
      rw [hres]
      refine ⟨rfl, ?_⟩
      refine ⟨?_, ?_, ?_, by simp [hinv.regs_len_safe]⟩
      · -- StoreWF for s1
        refine ⟨by simp [s1, Store.allocHeapArr]; have := hwf.bound_le; omega,
                by simp [s1, Store.allocHeapArr, hwf.no_rodata_wr], ?_, ?_, ?_⟩
        · intro p ob hp hob
          simp only [s1, Store.allocHeapArr] at hp hob
          have hne : p ≠ st.store.nextHeapPtr := by have := hwf.bound_le; omega
          simp only [hne, ↓reduceIte] at hob
          exact hwf.rodata_inv p ob hp hob
        · intro p ob hp hob
          simp only [s1, Store.allocHeapArr] at hp hob ⊢
          by_cases hpn : p = pNew
          · subst hpn
            simp only [pNew, ↓reduceIte, Option.some.injEq] at hob
            subst hob
            exact ⟨Nat.lt_succ_self _, rfl, rc_immortal_ne_unique.symm, hsc⟩
          · simp only [pNew, hpn, ↓reduceIte] at hob
            have ⟨h1, h2, h3, h4⟩ := hwf.heap_inv p ob hp hob
            exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
        · intro p hp
          simp only [s1, Store.allocHeapArr] at hp ⊢
          have hne : p ≠ st.store.nextHeapPtr := by omega
          simp only [hne, ↓reduceIte]
          exact hwf.unalloc_none p (by omega)
      · -- regs_in_bound
        intro r p hr
        by_cases hrd : r = dst
        · subst hrd
          rw [List.getElem?_set_self (by rw [hlen1]; exact hdlt)] at hr
          injection hr with h1; injection h1 with hp; subst hp
          exact ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                   elems := newElems, alive := true },
                 by simp [s1, Store.allocHeapArr, pNew], rfl⟩
        · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
          by_cases hrs : r = src
          · subst hrs; rw [List.getElem?_set_self hslt] at hr; cases hr
          · rw [List.getElem?_set_ne (Ne.symm hrs)] at hr
            have ⟨ob, hob, hobal⟩ := hinv.regs_in_bound r p hr
            have hne : p ≠ pNew := by
              intro hpeq; subst hpeq
              rw [hwf.unalloc_none pNew (Nat.le_refl _)] at hob; cases hob
            exact ⟨ob, by simp [s1, Store.allocHeapArr, pNew, hne, hob], hobal⟩
      · -- heap_rc_exact
        intro p ob hp hob
        rw [hrc_cnt p]
        simp only [s1, Store.allocHeapArr] at hp hob
        by_cases hpn : p = pNew
        · subst hpn
          simp only [pNew, ↓reduceIte, Option.some.injEq] at hob ⊢
          subst hob
          refine ⟨fun _ => ⟨by unfold RC_MAX_HEAP; omega, rfl, by omega⟩, fun h => by cases h⟩
        · simp only [pNew, hpn, ↓reduceIte] at hob
          have hpne_q : p ≠ q := by omega
          simp only [hpn, hpne_q, ↓reduceIte]
          exact hinv.heap_rc_exact p ob hp hob
    · -- Heap object with `rc ≥ 2`: clone to `pNew` and decrement `q`'s `rc`
      have hqge : st.store.rodataBound ≤ q := by
        by_cases hlt : q < st.store.rodataBound
        · exfalso; exact himm (hwf.rodata_inv q o hlt hqo).2.1
        · omega
      have ⟨hqlt, hqreg, hqneimm, hqsc⟩ := hwf.heap_inv q o hqge hqo
      have ⟨hq_le, hq_rc, hq_pos⟩ := (hinv.heap_rc_exact q o hqge hqo).1 hal
      have hq_ge2 : 2 ≤ refCount st.regs q := by
        have hne1 : refCount st.regs q ≠ 1 := by
          intro h1
          have := (ofNat_eq_rc_unique_iff hq_le).mpr h1
          exact huniq (hq_rc.trans this)
        omega
      have hrc_sub : o.rc - RC_STEP = BitVec.ofNat 64 (refCount st.regs q - 1) := by
        rw [hq_rc]
        have hsucc : refCount st.regs q = (refCount st.regs q - 1) + 1 := by omega
        conv => lhs; rw [hsucc]
        exact ofNat_succ_sub_step _
      have hstill_alive : (o.rc - RC_STEP != RC_ZERO) = true := by
        rw [hrc_sub]
        have hne0 : BitVec.ofNat 64 (refCount st.regs q - 1) ≠ RC_ZERO := by
          intro h0
          have ht := congrArg BitVec.toNat h0
          rw [ofNat_toNat_exact (by omega), rc_zero_toNat] at ht
          omega
        cases hc : (BitVec.ofNat 64 (refCount st.regs q - 1) == RC_ZERO)
        · simp [bne, hc]
        · exfalso; exact hne0 (eq_of_beq hc)
      have hbeq_imm : (o.rc == RC_IMMORTAL) = false := by
        cases hc : (o.rc == RC_IMMORTAL) with
          | false => rfl
          | true => exfalso; exact himm (eq_of_beq hc)
      have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hqreg]; rfl
      let o' : ArrObj := { o with rc := o.rc - RC_STEP, alive := true }
      let s2 := s1.writeObj q o'
      have hdrop : storeDrop s1 q = (s2, false) := by
        simp only [storeDrop, hqo_s1, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   hbeq_imm, hstill_alive, hne_ro, s2, Store.writeObj, o']
      have hres : storeCowWrite st.store q newElems = (s2, pNew, false) := by
        simp only [storeCowWrite, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq_uniq]
        have h1 : (st.store.allocHeapArr newElems).1 = s1 := rfl
        have h2 : (st.store.allocHeapArr newElems).2 = pNew := rfl
        rw [h1, h2, hdrop]
      rw [hres]
      refine ⟨rfl, ?_⟩
      refine ⟨?_, ?_, ?_, by simp [hinv.regs_len_safe]⟩
      · -- StoreWF for s2
        refine ⟨by simp [s2, Store.writeObj, s1, Store.allocHeapArr]; have := hwf.bound_le; omega,
                by simp [s2, Store.writeObj, s1, Store.allocHeapArr, hwf.no_rodata_wr], ?_, ?_, ?_⟩
        · intro p ob hp hob
          simp only [s2, Store.writeObj, s1, Store.allocHeapArr] at hp hob
          have hpne_q : p ≠ q := by omega
          have hpne_new : p ≠ st.store.nextHeapPtr := by have := hwf.bound_le; omega
          simp only [hpne_q, hpne_new, ↓reduceIte] at hob
          exact hwf.rodata_inv p ob hp hob
        · intro p ob hp hob
          simp only [s2, Store.writeObj, s1, Store.allocHeapArr] at hp hob ⊢
          by_cases hpq : p = q
          · subst hpq
            simp only [↓reduceIte, Option.some.injEq] at hob
            subst hob
            refine ⟨Nat.lt_succ_of_lt hqlt, hqreg, ?_, hqsc⟩
            simp only [o']; rw [hrc_sub]; exact ofNat_ne_rc_immortal (by omega)
          · simp only [hpq, ↓reduceIte] at hob
            by_cases hpn : p = pNew
            · subst hpn
              simp only [pNew, ↓reduceIte, Option.some.injEq] at hob
              subst hob
              exact ⟨Nat.lt_succ_self _, rfl, rc_immortal_ne_unique.symm, hsc⟩
            · simp only [pNew, hpn, ↓reduceIte] at hob
              have ⟨h1, h2, h3, h4⟩ := hwf.heap_inv p ob hp hob
              exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
        · intro p hp
          simp only [s2, Store.writeObj, s1, Store.allocHeapArr] at hp ⊢
          have hpne_q : p ≠ q := by omega
          have hpne_new : p ≠ st.store.nextHeapPtr := by omega
          simp only [hpne_q, hpne_new, ↓reduceIte]
          exact hwf.unalloc_none p (by omega)
      · -- regs_in_bound
        intro r p hr
        by_cases hrd : r = dst
        · subst hrd
          rw [List.getElem?_set_self (by rw [hlen1]; exact hdlt)] at hr
          injection hr with h1; injection h1 with hp; subst hp
          have hne_sym : st.store.nextHeapPtr ≠ q := hq_ne_new.symm
          exact ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                   elems := newElems, alive := true },
                 by simp [s2, Store.writeObj, s1, Store.allocHeapArr, pNew, hne_sym], rfl⟩
        · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
          by_cases hrs : r = src
          · subst hrs; rw [List.getElem?_set_self hslt] at hr; cases hr
          · rw [List.getElem?_set_ne (Ne.symm hrs)] at hr
            have ⟨ob, hob, hobal⟩ := hinv.regs_in_bound r p hr
            by_cases hpq : p = q
            · subst hpq
              exact ⟨o', by simp [s2, Store.writeObj], rfl⟩
            · have hne : p ≠ st.store.nextHeapPtr := by
                intro hpeq; subst hpeq
                rw [hwf.unalloc_none st.store.nextHeapPtr (Nat.le_refl _)] at hob; cases hob
              exact ⟨ob, by simp [s2, Store.writeObj, s1, Store.allocHeapArr, hpq, hne, hob],
                     hobal⟩
      · -- heap_rc_exact
        intro p ob hp hob
        rw [hrc_cnt p]
        simp only [s2, Store.writeObj, s1, Store.allocHeapArr] at hp hob
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte, Option.some.injEq] at hob
          subst hob
          simp only [hq_ne_new, ↓reduceIte]
          refine ⟨fun _ => ⟨by omega, hrc_sub, by omega⟩, fun h => by cases h⟩
        · simp only [hpq, ↓reduceIte] at hob
          by_cases hpn : p = pNew
          · subst hpn
            simp only [pNew, ↓reduceIte, Option.some.injEq] at hob ⊢
            subst hob
            refine ⟨fun _ => ⟨by unfold RC_MAX_HEAP; omega, rfl, by omega⟩, fun h => by cases h⟩
          · simp only [pNew, hpn, ↓reduceIte] at hob
            simp only [hpn, hpq, ↓reduceIte]
            exact hinv.heap_rc_exact p ob hp hob

/-- Every `Op` preserves `PerceusStateInv`. -/
theorem step_preserves_PerceusStateInv {op : Op} {st : State} (hinv : PerceusStateInv st) :
    PerceusStateInv (step op st) := by
  by_cases htr : st.trapped = true
  · simpa [step, htr] using hinv
  · simp only [Bool.not_eq_true] at htr
    have hwf := hinv.wf
    cases op with
    | movConst dst c =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && (st.regs[dst]? == some .vUnit)) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hlt, hunit⟩ := Bool.and_eq_true_iff.mp hcond
        have hdlt : dst < st.regs.length := of_decide_eq_true hlt
        have hdunit : st.regs[dst]? = some .vUnit := eq_of_beq hunit
        refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
        · intro r p hr
          by_cases hrd : r = dst
          · subst hrd
            rw [List.getElem?_set_self hdlt] at hr
            cases c <;> cases hr
          · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
            exact hinv.regs_in_bound r p hr
        · intro p ob hp hob
          rw [refCount_set_unit_to_scalar hdlt hdunit (constElem_toVal_isScalar c) p]
          exact hinv.heap_rc_exact p ob hp hob
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

    | mkArrLit dst cs =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && (st.regs[dst]? == some .vUnit)) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hlt, hunit⟩ := Bool.and_eq_true_iff.mp hcond
        have hdlt : dst < st.regs.length := of_decide_eq_true hlt
        have hdunit : st.regs[dst]? = some .vUnit := eq_of_beq hunit
        let pNew := st.store.nextHeapPtr
        have hzero : refCount st.regs pNew = 0 := by
          by_cases hc : refCount st.regs pNew = 0
          · exact hc
          · exfalso
            have hmem : Val.vArr pNew ∈ st.regs := List.count_pos_iff.mp (by unfold refCount at hc; omega)
            have ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
            have ⟨ob, hob, _⟩ := hinv.regs_in_bound idx pNew (by rw [List.getElem?_eq_getElem hidx, hget])
            rw [hwf.unalloc_none pNew (Nat.le_refl _)] at hob; cases hob
        refine ⟨?_, ?_, ?_, by simp [hinv.regs_len_safe]⟩
        · refine ⟨by simp [Store.allocHeapArr]; have := hwf.bound_le; omega,
                  by simp [Store.allocHeapArr, hwf.no_rodata_wr], ?_, ?_, ?_⟩
          · intro p ob hp hob
            have hne : p ≠ pNew := by simp [Store.allocHeapArr] at hp; have := hwf.bound_le; omega
            simp [Store.allocHeapArr, pNew, hne] at hob
            exact hwf.rodata_inv p ob hp hob
          · intro p ob hp hob
            simp only [Store.allocHeapArr] at hp hob ⊢
            by_cases hpn : p = pNew
            · subst hpn
              simp only [pNew, ↓reduceIte, Option.some.injEq] at hob
              subst hob
              exact ⟨Nat.lt_succ_self _, rfl, rc_immortal_ne_unique.symm,
                     map_constElem_all_scalar cs⟩
            · simp only [pNew, hpn, ↓reduceIte] at hob
              have ⟨h1, h2, h3, h4⟩ := hwf.heap_inv p ob hp hob
              exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩
          · intro p hp
            simp only [Store.allocHeapArr] at hp ⊢
            have hne : p ≠ st.store.nextHeapPtr := by omega
            simp only [hne, ↓reduceIte]
            exact hwf.unalloc_none p (by omega)
        · intro r p hr
          by_cases hrd : r = dst
          · subst hrd
            rw [List.getElem?_set_self hdlt] at hr
            injection hr with h1; injection h1 with hp; subst hp
            exact ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                     elems := cs.map ConstElem.toVal, alive := true },
                   by simp [Store.allocHeapArr], rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
            have ⟨ob, hob, hobal⟩ := hinv.regs_in_bound r p hr
            have hne : p ≠ pNew := by
              intro hpeq; subst hpeq
              rw [hwf.unalloc_none pNew (Nat.le_refl _)] at hob; cases hob
            exact ⟨ob, by simp [Store.allocHeapArr, pNew, hne, hob], hobal⟩
        · intro p ob hp hob
          simp only [Store.allocHeapArr] at hp hob ⊢
          rw [refCount_set_unit_to_arr hdlt hdunit p]
          by_cases hpn : p = pNew
          · subst hpn
            simp only [pNew, ↓reduceIte, Option.some.injEq] at hob ⊢
            subst hob
            rw [hzero]
            refine ⟨fun _ => ⟨by unfold RC_MAX_HEAP; omega, rfl, by omega⟩, fun h => by cases h⟩
          · simp only [pNew, hpn, ↓reduceIte] at hob ⊢
            exact hinv.heap_rc_exact p ob hp hob
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

    | loadRodataArr dst roPtr =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && (st.regs[dst]? == some .vUnit)) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hlt, hunit⟩ := Bool.and_eq_true_iff.mp hcond
        have hdlt : dst < st.regs.length := of_decide_eq_true hlt
        have hdunit : st.regs[dst]? = some .vUnit := eq_of_beq hunit
        cases hro : st.store.objs roPtr with
        | none => exact perceusInv_set_trapped hinv
        | some o =>
          by_cases hok : (o.alive && (o.region == .rodata) && (o.rc == RC_IMMORTAL)) = true
          · simp only [hok, ↓reduceIte]
            have ⟨h1, hrc⟩ := Bool.and_eq_true_iff.mp hok
            have ⟨hal, hreg⟩ := Bool.and_eq_true_iff.mp h1
            have hrolt : roPtr < st.store.rodataBound := by
              by_cases hlt : roPtr < st.store.rodataBound
              · exact hlt
              · exfalso
                have hreg_heap := (hwf.heap_inv roPtr o (by omega) hro).2.1
                have hreg_ro := eq_of_beq hreg
                rw [hreg_heap] at hreg_ro; cases hreg_ro
            refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
            · intro r p hr
              by_cases hrd : r = dst
              · subst hrd
                rw [List.getElem?_set_self hdlt] at hr
                injection hr with h1; injection h1 with hp; subst hp
                exact ⟨o, hro, hal⟩
              · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
                exact hinv.regs_in_bound r p hr
            · intro p ob hp hob
              dsimp only at hp hob ⊢
              rw [refCount_set_unit_to_arr hdlt hdunit p]
              have hpne : p ≠ roPtr := by omega
              simp only [hpne, ↓reduceIte]
              exact hinv.heap_rc_exact p ob hp hob
          · simp only [Bool.not_eq_true] at hok
            simp only [hok, Bool.false_eq_true, ↓reduceIte]
            exact perceusInv_set_trapped hinv
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

    | dupInto dst src =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && decide (src < st.regs.length) &&
                        (dst != src) && (st.regs[dst]? == some .vUnit)) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨h1, hunit⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨h2, _⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨hdlt_b, _⟩ := Bool.and_eq_true_iff.mp h2
        have hdlt : dst < st.regs.length := of_decide_eq_true hdlt_b
        have hdunit : st.regs[dst]? = some .vUnit := eq_of_beq hunit
        cases hsr : st.regs[src]? with
        | none => exact perceusInv_set_trapped hinv
        | some v =>
          cases v with
          | vArr q =>
            have ⟨o, hqo, hal⟩ := hinv.regs_in_bound src q hsr
            by_cases himm : o.rc = RC_IMMORTAL
            · have hdup := storeDup_immortal_noop hqo hal himm
              dsimp only
              rw [hdup]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hqlt : q < st.store.rodataBound := by
                by_cases hlt : q < st.store.rodataBound
                · exact hlt
                · exfalso; exact (hwf.heap_inv q o (by omega) hqo).2.2.1 himm
              refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
              · intro r p hr
                by_cases hrd : r = dst
                · subst hrd
                  rw [List.getElem?_set_self hdlt] at hr
                  injection hr with h1; injection h1 with hp; subst hp
                  exact ⟨o, hqo, hal⟩
                · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
                  exact hinv.regs_in_bound r p hr
              · intro p ob hp hob
                dsimp only at hp hob ⊢
                rw [refCount_set_unit_to_arr hdlt hdunit p]
                have hpne : p ≠ q := by omega
                simp only [hpne, ↓reduceIte]
                exact hinv.heap_rc_exact p ob hp hob
            · have hqge : st.store.rodataBound ≤ q := by
                by_cases hlt : q < st.store.rodataBound
                · exfalso; exact himm (hwf.rodata_inv q o hlt hqo).2.1
                · omega
              have ⟨hqlt, hqreg, _, hqsc⟩ := hwf.heap_inv q o hqge hqo
              have ⟨_, hq_rc, _⟩ := (hinv.heap_rc_exact q o hqge hqo).1 hal
              have hbeq_imm : (o.rc == RC_IMMORTAL) = false := by
                cases hc : (o.rc == RC_IMMORTAL) with
          | false => rfl
          | true => exfalso; exact himm (eq_of_beq hc)
              have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hqreg]; rfl
              let o' := { o with rc := o.rc + RC_STEP }
              have hdup : storeDup st.store q = (st.store.writeObj q o', false) := by
                simp only [storeDup, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                           hbeq_imm, hne_ro, Store.writeObj, o']
              dsimp only
              rw [hdup]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hcnt_le : refCount st.regs q + 1 ≤ RC_MAX_HEAP := by
                have h1 : refCount (st.regs.set dst (.vArr q)) q ≤ (st.regs.set dst (.vArr q)).length :=
                  count_le_length _ _
                rw [refCount_set_unit_to_arr hdlt hdunit q] at h1
                simp only [↓reduceIte, List.length_set] at h1
                have := hinv.regs_len_safe; omega
              have hrc_add : o'.rc = BitVec.ofNat 64 (refCount st.regs q + 1) := by
                simp only [o', hq_rc, ofNat_add_step]
              refine ⟨?_, ?_, ?_, by simp [hinv.regs_len_safe]⟩
              · refine ⟨hwf.bound_le, hwf.no_rodata_wr, ?_, ?_, ?_⟩
                · intro p ob hp hob
                  simp only [Store.writeObj] at hp hob
                  have hne : p ≠ q := by omega
                  simp only [hne, ↓reduceIte] at hob
                  exact hwf.rodata_inv p ob hp hob
                · intro p ob hp hob
                  simp only [Store.writeObj] at hob
                  by_cases hpq : p = q
                  · subst hpq
                    simp only [↓reduceIte, Option.some.injEq] at hob
                    subst hob
                    exact ⟨hqlt, hqreg, by rw [hrc_add]; exact ofNat_ne_rc_immortal hcnt_le, hqsc⟩
                  · simp only [hpq, ↓reduceIte] at hob
                    exact hwf.heap_inv p ob hp hob
                · intro p hp
                  simp only [Store.writeObj] at hp ⊢
                  have hne : p ≠ q := by omega
                  simp only [hne, ↓reduceIte]
                  exact hwf.unalloc_none p hp
              · intro r p hr
                by_cases hrd : r = dst
                · subst hrd
                  rw [List.getElem?_set_self hdlt] at hr
                  injection hr with h1; injection h1 with hp; subst hp
                  exact ⟨o', by simp [Store.writeObj], hal⟩
                · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
                  have ⟨ob, hob, hobal⟩ := hinv.regs_in_bound r p hr
                  by_cases hpq : p = q
                  · subst hpq; exact ⟨o', by simp [Store.writeObj], hal⟩
                  · exact ⟨ob, by simp [Store.writeObj, hpq, hob], hobal⟩
              · intro p ob hp hob
                rw [refCount_set_unit_to_arr hdlt hdunit p]
                simp only [Store.writeObj] at hob
                by_cases hpq : p = q
                · subst hpq
                  simp only [↓reduceIte, Option.some.injEq] at hob ⊢
                  subst hob
                  refine ⟨fun _ => ⟨hcnt_le, hrc_add, by omega⟩, fun h => by rw [hal] at h; cases h⟩
                · simp only [hpq, ↓reduceIte] at hob ⊢
                  exact hinv.heap_rc_exact p ob hp hob
          | vInt n =>
            refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
            · intro r p hr
              by_cases hrd : r = dst
              · subst hrd; rw [List.getElem?_set_self hdlt] at hr; cases hr
              · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr; exact hinv.regs_in_bound r p hr
            · intro p ob hp hob
              rw [refCount_set_unit_to_scalar hdlt hdunit rfl p]
              exact hinv.heap_rc_exact p ob hp hob
          | vBool b =>
            refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
            · intro r p hr
              by_cases hrd : r = dst
              · subst hrd; rw [List.getElem?_set_self hdlt] at hr; cases hr
              · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr; exact hinv.regs_in_bound r p hr
            · intro p ob hp hob
              rw [refCount_set_unit_to_scalar hdlt hdunit rfl p]
              exact hinv.heap_rc_exact p ob hp hob
          | vUnit =>
            refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
            · intro r p hr
              by_cases hrd : r = dst
              · subst hrd; rw [List.getElem?_set_self hdlt] at hr; cases hr
              · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr; exact hinv.regs_in_bound r p hr
            · intro p ob hp hob
              rw [refCount_set_unit_to_scalar hdlt hdunit rfl p]
              exact hinv.heap_rc_exact p ob hp hob
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

    | dropReg r =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hrlt : r < st.regs.length
      · simp only [hrlt, ↓reduceIte]
        cases hrr : st.regs[r]? with
        | none => exact perceusInv_set_trapped hinv
        | some v =>
          cases v with
          | vArr q =>
            have ⟨o, hqo, hal⟩ := hinv.regs_in_bound r q hrr
            by_cases himm : o.rc = RC_IMMORTAL
            · have hdrop := storeDrop_immortal_noop hqo hal himm
              dsimp only
              rw [hdrop]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hqlt : q < st.store.rodataBound := by
                by_cases hlt : q < st.store.rodataBound
                · exact hlt
                · exfalso; exact (hwf.heap_inv q o (by omega) hqo).2.2.1 himm
              refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
              · intro r' p hr'
                by_cases heq : r' = r
                · subst heq; rw [List.getElem?_set_self hrlt] at hr'; cases hr'
                · rw [List.getElem?_set_ne (Ne.symm heq)] at hr'
                  exact hinv.regs_in_bound r' p hr'
              · intro p ob hp hob
                dsimp only at hp hob ⊢
                rw [refCount_clear_arr hrlt hrr p]
                have hpne : p ≠ q := by omega
                simp only [hpne, ↓reduceIte]
                exact hinv.heap_rc_exact p ob hp hob
            · have hqge : st.store.rodataBound ≤ q := by
                by_cases hlt : q < st.store.rodataBound
                · exfalso; exact himm (hwf.rodata_inv q o hlt hqo).2.1
                · omega
              have ⟨hqlt, hqreg, _, hqsc⟩ := hwf.heap_inv q o hqge hqo
              have ⟨hq_le, hq_rc, hq_pos⟩ := (hinv.heap_rc_exact q o hqge hqo).1 hal
              have hbeq_imm : (o.rc == RC_IMMORTAL) = false := by
                cases hc : (o.rc == RC_IMMORTAL) with
          | false => rfl
          | true => exfalso; exact himm (eq_of_beq hc)
              have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hqreg]; rfl
              have hrc_sub : o.rc - RC_STEP = BitVec.ofNat 64 (refCount st.regs q - 1) := by
                rw [hq_rc]
                have hsucc : refCount st.regs q = (refCount st.regs q - 1) + 1 := by omega
                conv => lhs; rw [hsucc]
                exact ofNat_succ_sub_step _
              let stillAlive := (o.rc - RC_STEP != RC_ZERO)
              let o' : ArrObj := { o with rc := o.rc - RC_STEP, alive := stillAlive }
              let frees := if stillAlive then st.store.heapFrees else st.store.heapFrees + 1
              have hdrop : storeDrop st.store q =
                  ({ (st.store.writeObj q o') with heapFrees := frees }, false) := by
                simp only [storeDrop, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                           hbeq_imm, hne_ro, Store.writeObj, stillAlive, o', frees]
              dsimp only
              rw [hdrop]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hstill_iff : stillAlive = true ↔ 0 < refCount st.regs q - 1 := by
                simp only [stillAlive, hrc_sub, bne_iff_ne]
                constructor
                · intro hne
                  by_cases hz : refCount st.regs q - 1 = 0
                  · exfalso; exact hne (by rw [hz]; rfl)
                  · omega
                · intro hpos heq
                  have ht := congrArg BitVec.toNat heq
                  rw [ofNat_toNat_exact (by omega), rc_zero_toNat] at ht
                  omega
              refine ⟨?_, ?_, ?_, by simp [hinv.regs_len_safe]⟩
              · refine ⟨hwf.bound_le, hwf.no_rodata_wr, ?_, ?_, ?_⟩
                · intro p ob hp hob
                  simp only [Store.writeObj] at hp hob
                  have hne : p ≠ q := by omega
                  simp only [hne, ↓reduceIte] at hob
                  exact hwf.rodata_inv p ob hp hob
                · intro p ob hp hob
                  simp only [Store.writeObj] at hob
                  by_cases hpq : p = q
                  · subst hpq
                    simp only [↓reduceIte, Option.some.injEq] at hob
                    subst hob
                    exact ⟨hqlt, hqreg,
                           by simp only [o']; rw [hrc_sub]; exact ofNat_ne_rc_immortal (by omega), hqsc⟩
                  · simp only [hpq, ↓reduceIte] at hob
                    exact hwf.heap_inv p ob hp hob
                · intro p hp
                  simp only [Store.writeObj] at hp ⊢
                  have hne : p ≠ q := by omega
                  simp only [hne, ↓reduceIte]
                  exact hwf.unalloc_none p hp
              · intro r' p hr'
                by_cases heq : r' = r
                · subst heq; rw [List.getElem?_set_self hrlt] at hr'; cases hr'
                · rw [List.getElem?_set_ne (Ne.symm heq)] at hr'
                  have ⟨ob, hob, hobal⟩ := hinv.regs_in_bound r' p hr'
                  by_cases hpq : p = q
                  · subst hpq
                    have hcnt_ge2 : 2 ≤ refCount st.regs p := by
                      by_cases h1 : refCount st.regs p = 1
                      · exfalso; exact unique_arr_ref_no_alias h1 hrr heq hr'
                      · omega
                    have hsa : stillAlive = true := hstill_iff.mpr (by omega)
                    exact ⟨o', by simp [Store.writeObj], hsa⟩
                  · exact ⟨ob, by simp [Store.writeObj, hpq, hob], hobal⟩
              · intro p ob hp hob
                rw [refCount_clear_arr hrlt hrr p]
                simp only [Store.writeObj] at hob
                by_cases hpq : p = q
                · subst hpq
                  simp only [↓reduceIte, Option.some.injEq] at hob ⊢
                  subst hob
                  constructor
                  · intro hsa
                    exact ⟨by omega, hrc_sub, hstill_iff.mp hsa⟩
                  · intro hdead
                    simp only [o'] at hdead ⊢
                    have hz : refCount st.regs p - 1 = 0 := by
                      by_cases hpos : 0 < refCount st.regs p - 1
                      · exfalso; have := hstill_iff.mpr hpos; rw [hdead] at this; cases this
                      · omega
                    exact ⟨by rw [hrc_sub, hz]; rfl, hz⟩
                · simp only [hpq, ↓reduceIte] at hob ⊢
                  exact hinv.heap_rc_exact p ob hp hob
          | vInt n =>
            refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
            · intro r' p hr'
              by_cases heq : r' = r
              · subst heq; rw [List.getElem?_set_self hrlt] at hr'; cases hr'
              · rw [List.getElem?_set_ne (Ne.symm heq)] at hr'; exact hinv.regs_in_bound r' p hr'
            · intro p ob hp hob
              have hrc : refCount (st.regs.set r .vUnit) p = refCount st.regs p := by
                unfold refCount; rw [count_set_eq hrlt]
                rw [List.getElem?_eq_getElem hrlt] at hrr; injection hrr with h; rw [h]; simp
              rw [hrc]; exact hinv.heap_rc_exact p ob hp hob
          | vBool b =>
            refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
            · intro r' p hr'
              by_cases heq : r' = r
              · subst heq; rw [List.getElem?_set_self hrlt] at hr'; cases hr'
              · rw [List.getElem?_set_ne (Ne.symm heq)] at hr'; exact hinv.regs_in_bound r' p hr'
            · intro p ob hp hob
              have hrc : refCount (st.regs.set r .vUnit) p = refCount st.regs p := by
                unfold refCount; rw [count_set_eq hrlt]
                rw [List.getElem?_eq_getElem hrlt] at hrr; injection hrr with h; rw [h]; simp
              rw [hrc]; exact hinv.heap_rc_exact p ob hp hob
          | vUnit =>
            refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
            · intro r' p hr'
              by_cases heq : r' = r
              · subst heq; rw [List.getElem?_set_self hrlt] at hr'; cases hr'
              · rw [List.getElem?_set_ne (Ne.symm heq)] at hr'; exact hinv.regs_in_bound r' p hr'
            · intro p ob hp hob
              have hrc : refCount (st.regs.set r .vUnit) p = refCount st.regs p := by
                unfold refCount; rw [count_set_eq hrlt]
                rw [List.getElem?_eq_getElem hrlt] at hrr; injection hrr with h; rw [h]; simp
              rw [hrc]; exact hinv.heap_rc_exact p ob hp hob
      · simp only [hrlt, ↓reduceIte]; exact perceusInv_set_trapped hinv

    | arrLen dst src =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && decide (src < st.regs.length) &&
                        (st.regs[dst]? == some .vUnit)) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨h1, hunit⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨hdlt_b, _⟩ := Bool.and_eq_true_iff.mp h1
        have hdlt : dst < st.regs.length := of_decide_eq_true hdlt_b
        have hdunit : st.regs[dst]? = some .vUnit := eq_of_beq hunit
        cases hsr : st.regs[src]? with
        | none => exact perceusInv_set_trapped hinv
        | some sv =>
          cases sv with
          | vArr q =>
            cases hqo : st.store.objs q with
            | some o =>
              simp only [hqo]
              by_cases hal : o.alive = true
              · simp only [hal, ↓reduceIte]
                refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
                · intro r p hr
                  by_cases hrd : r = dst
                  · subst hrd; rw [List.getElem?_set_self hdlt] at hr; cases hr
                  · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr; exact hinv.regs_in_bound r p hr
                · intro p ob hp hob
                  rw [refCount_set_unit_to_scalar hdlt hdunit rfl p]
                  exact hinv.heap_rc_exact p ob hp hob
              · simp only [Bool.not_eq_true] at hal
                simp only [hal, Bool.false_eq_true, ↓reduceIte]
                exact perceusInv_set_trapped hinv
            | none => simp only [hqo]; exact perceusInv_set_trapped hinv
          | _ => exact perceusInv_set_trapped hinv
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

    | arrGet dst src idx =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && decide (src < st.regs.length) &&
                        (st.regs[dst]? == some .vUnit)) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨h1, hunit⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨hdlt_b, _⟩ := Bool.and_eq_true_iff.mp h1
        have hdlt : dst < st.regs.length := of_decide_eq_true hdlt_b
        have hdunit : st.regs[dst]? = some .vUnit := eq_of_beq hunit
        cases hsr : st.regs[src]? with
        | none => exact perceusInv_set_trapped hinv
        | some sv =>
          cases sv with
          | vArr q =>
            cases hqo : st.store.objs q with
            | some o =>
              simp only [hqo]
              by_cases hal : o.alive = true
              · simp only [hal, ↓reduceIte]
                cases hget : o.elems[idx]? with
                | none => exact perceusInv_set_trapped hinv
                | some v =>
                  by_cases hvsc : v.isScalar = true
                  · simp only [hvsc, ↓reduceIte]
                    refine ⟨hwf, ?_, ?_, by simp [hinv.regs_len_safe]⟩
                    · intro r p hr
                      by_cases hrd : r = dst
                      · subst hrd; rw [List.getElem?_set_self hdlt] at hr
                        injection hr with hveq; subst hveq; cases hvsc
                      · rw [List.getElem?_set_ne (Ne.symm hrd)] at hr
                        exact hinv.regs_in_bound r p hr
                    · intro p ob hp hob
                      rw [refCount_set_unit_to_scalar hdlt hdunit hvsc p]
                      exact hinv.heap_rc_exact p ob hp hob
                  · simp only [Bool.not_eq_true] at hvsc
                    simp only [hvsc, Bool.false_eq_true, ↓reduceIte]
                    exact perceusInv_set_trapped hinv
              · simp only [Bool.not_eq_true] at hal
                simp only [hal, Bool.false_eq_true, ↓reduceIte]
                exact perceusInv_set_trapped hinv
            | none => simp only [hqo]; exact perceusInv_set_trapped hinv
          | _ => exact perceusInv_set_trapped hinv
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

    | arrSet dst src idx valReg =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && decide (src < st.regs.length) &&
                        decide (valReg < st.regs.length) &&
                        ((dst == src) || (st.regs[dst]? == some .vUnit))) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨h1, hdst_or⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨h2, _⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨hdlt_b, hslt_b⟩ := Bool.and_eq_true_iff.mp h2
        have hdlt : dst < st.regs.length := of_decide_eq_true hdlt_b
        have hslt : src < st.regs.length := of_decide_eq_true hslt_b
        have hdst_ok : dst = src ∨ st.regs[dst]? = some .vUnit := by
          cases Bool.or_eq_true_iff.mp hdst_or with
          | inl h => exact Or.inl (eq_of_beq h)
          | inr h => exact Or.inr (eq_of_beq h)
        cases hsr : st.regs[src]? with
        | none => exact perceusInv_set_trapped hinv
        | some sv =>
          cases sv with
          | vArr q =>
            cases hvr : st.regs[valReg]? with
            | some v =>
              by_cases hvsc : v.isScalar = true
              · simp only [hvsc, ↓reduceIte]
                cases hqo : st.store.objs q with
                | none => exact perceusInv_set_trapped hinv
                | some o =>
                  by_cases hok : (o.alive && decide (idx < o.elems.length)) = true
                  · simp only [hok, ↓reduceIte]
                    have ⟨hal, _⟩ := Bool.and_eq_true_iff.mp hok
                    have hall : ∀ u ∈ o.elems, u.isScalar = true := by
                      by_cases hlt : q < st.store.rodataBound
                      · exact (hwf.rodata_inv q o hlt hqo).2.2.2
                      · exact (hwf.heap_inv q o (by omega) hqo).2.2.2
                    have hsc' := list_set_all_scalar (idx := idx) hall hvsc
                    have ⟨hnotr, hinv'⟩ :=
                      cowWrite_preserves_PerceusStateInv hinv hdlt hslt hdst_ok hsr hqo hal hsc'
                    simpa [hnotr, htr] using hinv'
                  · simp only [Bool.not_eq_true] at hok
                    simp only [hok, Bool.false_eq_true, ↓reduceIte]
                    exact perceusInv_set_trapped hinv
              · simp only [Bool.not_eq_true] at hvsc
                simp only [hvsc, Bool.false_eq_true, ↓reduceIte]
                exact perceusInv_set_trapped hinv
            | none => exact perceusInv_set_trapped hinv
          | _ => exact perceusInv_set_trapped hinv
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

    | arrPush dst src valReg =>
      simp only [step, htr, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (decide (dst < st.regs.length) && decide (src < st.regs.length) &&
                        decide (valReg < st.regs.length) &&
                        ((dst == src) || (st.regs[dst]? == some .vUnit))) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨h1, hdst_or⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨h2, _⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨hdlt_b, hslt_b⟩ := Bool.and_eq_true_iff.mp h2
        have hdlt : dst < st.regs.length := of_decide_eq_true hdlt_b
        have hslt : src < st.regs.length := of_decide_eq_true hslt_b
        have hdst_ok : dst = src ∨ st.regs[dst]? = some .vUnit := by
          cases Bool.or_eq_true_iff.mp hdst_or with
          | inl h => exact Or.inl (eq_of_beq h)
          | inr h => exact Or.inr (eq_of_beq h)
        cases hsr : st.regs[src]? with
        | none => exact perceusInv_set_trapped hinv
        | some sv =>
          cases sv with
          | vArr q =>
            cases hvr : st.regs[valReg]? with
            | some v =>
              by_cases hvsc : v.isScalar = true
              · simp only [hvsc, ↓reduceIte]
                cases hqo : st.store.objs q with
                | none => exact perceusInv_set_trapped hinv
                | some o =>
                  by_cases hal : o.alive = true
                  · simp only [hal, ↓reduceIte]
                    have hall : ∀ u ∈ o.elems, u.isScalar = true := by
                      by_cases hlt : q < st.store.rodataBound
                      · exact (hwf.rodata_inv q o hlt hqo).2.2.2
                      · exact (hwf.heap_inv q o (by omega) hqo).2.2.2
                    have hsc' := list_append_scalar hall hvsc
                    have ⟨hnotr, hinv'⟩ :=
                      cowWrite_preserves_PerceusStateInv hinv hdlt hslt hdst_ok hsr hqo hal hsc'
                    simpa [hnotr, htr] using hinv'
                  · simp only [Bool.not_eq_true] at hal
                    simp only [hal, Bool.false_eq_true, ↓reduceIte]
                    exact perceusInv_set_trapped hinv
              · simp only [Bool.not_eq_true] at hvsc
                simp only [hvsc, Bool.false_eq_true, ↓reduceIte]
                exact perceusInv_set_trapped hinv
            | none => exact perceusInv_set_trapped hinv
          | _ => exact perceusInv_set_trapped hinv
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact perceusInv_set_trapped hinv

/-- Multi-step execution preserves `PerceusStateInv` and `.rodata` immutability. -/
theorem exec_preserves_PerceusStateInv {ops : List Op} {st : State} (hinv : PerceusStateInv st) :
    PerceusStateInv (exec ops st) ∧
    (∀ p, p < st.store.rodataBound → (exec ops st).store.objs p = st.store.objs p) ∧
    (exec ops st).store.rodataBound = st.store.rodataBound ∧
    (exec ops st).store.rodataWrites = 0 := by
  induction ops generalizing st with
  | nil => exact ⟨hinv, fun _ _ => rfl, rfl, hinv.wf.no_rodata_wr⟩
  | cons op rest ih =>
    rw [exec_cons]
    have hinv1 := step_preserves_PerceusStateInv (op := op) hinv
    have ⟨himm1, hrb1, _⟩ := step_rodata_immutable (op := op) hinv.wf
    have ⟨hinv2, himm2, hrb2, hrw2⟩ := ih hinv1
    refine ⟨hinv2, fun p hp => ?_, hrb2.trans hrb1, hrw2⟩
    rw [himm2 p (by rw [hrb1]; exact hp), himm1 p hp]

/-- Zero-leak theorem: when all registers have been dropped to `vUnit`, every heap object
    has `alive = false` and `rc = 0`, while every `.rodata` object remains alive and immortal. -/
theorem zero_heap_leak_when_regs_cleared {st : State} (hinv : PerceusStateInv st)
    (hcleared : ∀ r, r < st.regs.length → st.regs[r]? = some .vUnit) :
    (∀ p o, st.store.rodataBound ≤ p → st.store.objs p = some o →
      o.alive = false ∧ o.rc = RC_ZERO) ∧
    (∀ p o, p < st.store.rodataBound → st.store.objs p = some o →
      o.alive = true ∧ o.rc = RC_IMMORTAL) := by
  constructor
  · intro p o hp ho
    have hcnt0 : refCount st.regs p = 0 := by
      by_cases hc : refCount st.regs p = 0
      · exact hc
      · exfalso
        have hmem : Val.vArr p ∈ st.regs := List.count_pos_iff.mp (by unfold refCount at hc; omega)
        have ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        have hu := hcleared idx hidx
        rw [List.getElem?_eq_getElem hidx, hget] at hu
        cases hu
    have ⟨hal_iff, hdead_iff⟩ := hinv.heap_rc_exact p o hp ho
    cases hal : o.alive with
    | false => exact ⟨rfl, (hdead_iff hal).1⟩
    | true =>
      have ⟨_, _, hpos⟩ := hal_iff hal
      omega
  · intro p o hp ho
    have ⟨_, hrc, hal, _⟩ := hinv.wf.rodata_inv p o hp ho
    exact ⟨hal, hrc⟩

/-! ============================================================================
    Part 5: Observational Equivalence Bisimulation & Program Promotion Soundness
    ============================================================================ -/

/-- Observational equivalence of two runtime values across two stores:
    scalars are identical; array pointers resolve to alive arrays with identical elements. -/
def ValObsEquiv (s1 s2 : Store) : Val → Val → Prop
  | .vInt a,  .vInt b  => a = b
  | .vBool a, .vBool b => a = b
  | .vUnit,   .vUnit   => True
  | .vArr p1, .vArr p2 =>
    ∃ o1 o2, s1.objs p1 = some o1 ∧ s2.objs p2 = some o2 ∧
             o1.alive = true ∧ o2.alive = true ∧ o1.elems = o2.elems
  | _, _               => False

/-- Observational equivalence of two machine states (same trap status, same register count,
    and register-wise `ValObsEquiv`, plus shared `.rodata` segment). -/
structure StateObsEquiv (st1 st2 : State) : Prop where
  trapped_eq : st1.trapped = st2.trapped
  regs_len   : st1.regs.length = st2.regs.length
  rodata_eq  : st1.store.rodataBound = st2.store.rodataBound ∧
               ∀ p, p < st1.store.rodataBound → st1.store.objs p = st2.store.objs p
  regs_equiv : ∀ r, r < st1.regs.length →
                 ∃ v1 v2, st1.regs[r]? = some v1 ∧ st2.regs[r]? = some v2 ∧
                          ValObsEquiv st1.store st2.store v1 v2

theorem valObsEquiv_refl {s : Store} {v : Val}
    (harr : ∀ p, v = .vArr p → ∃ o, s.objs p = some o ∧ o.alive = true) :
    ValObsEquiv s s v v := by
  cases v with
  | vInt _ => rfl
  | vBool _ => rfl
  | vUnit => trivial
  | vArr p =>
    have ⟨o, ho, hal⟩ := harr p rfl
    exact ⟨o, o, ho, ho, hal, hal, rfl⟩

theorem stateObsEquiv_refl {st : State} (hinv : PerceusStateInv st) :
    StateObsEquiv st st := by
  refine ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩, fun r hr => ?_⟩
  refine ⟨st.regs[r], st.regs[r], List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr, ?_⟩
  apply valObsEquiv_refl
  intro p hp
  exact hinv.regs_in_bound r p (by rw [List.getElem?_eq_getElem hr, hp])

theorem valObsEquiv_unit_iff {s1 s2 : Store} {v1 v2 : Val} (heq : ValObsEquiv s1 s2 v1 v2) :
    v1 = .vUnit ↔ v2 = .vUnit := by
  cases v1 <;> cases v2 <;> simp [ValObsEquiv] at heq ⊢

theorem valObsEquiv_isScalar_eq {s1 s2 : Store} {v1 v2 : Val} (heq : ValObsEquiv s1 s2 v1 v2) :
    v1.isScalar = v2.isScalar := by
  cases v1 <;> cases v2 <;> simp [ValObsEquiv, Val.isScalar] at heq ⊢

theorem valObsEquiv_scalar_eq {s1 s2 : Store} {v1 v2 : Val}
    (heq : ValObsEquiv s1 s2 v1 v2) (hsc : v1.isScalar = true) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp [ValObsEquiv, Val.isScalar] at heq hsc ⊢ <;> exact heq

/-- Helper: `storeCowWrite` preserves `o.elems` for every live object NOT equal to `q` (and for `q` itself unless `o.rc = RC_UNIQUE`), and produces `newElems` at `pNew`. -/
theorem cowWrite_result_and_frame
    {st : State} {q : Nat} {newElems : List Val} {o : ArrObj}
    (hinv : PerceusStateInv st) (hqo : st.store.objs q = some o) (hal : o.alive = true) :
    let res := storeCowWrite st.store q newElems
    res.2.2 = false ∧
    (∃ oNew, res.1.objs res.2.1 = some oNew ∧ oNew.alive = true ∧ oNew.elems = newElems) ∧
    (∀ p op, p ≠ q → st.store.objs p = some op → op.alive = true →
      ∃ op', res.1.objs p = some op' ∧ op'.alive = true ∧ op'.elems = op.elems) ∧
    (o.rc ≠ RC_UNIQUE →
      ∃ oq', res.1.objs q = some oq' ∧ oq'.alive = true ∧ oq'.elems = o.elems) := by
  have hwf := hinv.wf
  by_cases huniq : o.rc = RC_UNIQUE
  · have hqge : st.store.rodataBound ≤ q := by
      by_cases hlt : q < st.store.rodataBound
      · exfalso; exact rc_immortal_ne_unique ((hwf.rodata_inv q o hlt hqo).2.1.symm.trans huniq)
      · omega
    have hqreg := (hwf.heap_inv q o hqge hqo).2.1
    have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hqreg]; rfl
    have hres : storeCowWrite st.store q newElems =
        (st.store.writeObj q { o with elems := newElems }, q, false) := by
      simp only [storeCowWrite, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 huniq, beq_self_eq_true, hne_ro, Store.writeObj]
    rw [hres]
    refine ⟨rfl, ⟨{ o with elems := newElems }, by simp [Store.writeObj], hal, rfl⟩,
            ?_, fun hne => absurd huniq hne⟩
    intro p op hpne hpo hopal
    exact ⟨op, by simp [Store.writeObj, hpne, hpo], hopal, rfl⟩
  · have hbeq_uniq : (o.rc == RC_UNIQUE) = false := by
      cases hc : (o.rc == RC_UNIQUE)
      · rfl
      · exfalso; exact huniq (eq_of_beq hc)
    let pNew := st.store.nextHeapPtr
    let s1 := (st.store.allocHeapArr newElems).1
    have hq_ne_new : q ≠ pNew := by
      by_cases hlt : q < st.store.rodataBound
      · have := hwf.bound_le; omega
      · have := (hwf.heap_inv q o (by omega) hqo).1; omega
    have hqo_s1 : s1.objs q = some o := by
      simp only [s1, Store.allocHeapArr]
      have hne : q ≠ st.store.nextHeapPtr := hq_ne_new
      simp [hne, hqo]
    by_cases himm : o.rc = RC_IMMORTAL
    · have hdrop : storeDrop s1 q = (s1, false) := storeDrop_immortal_noop hqo_s1 hal himm
      have hres : storeCowWrite st.store q newElems = (s1, pNew, false) := by
        simp only [storeCowWrite, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq_uniq]
        have h1 : (st.store.allocHeapArr newElems).1 = s1 := rfl
        have h2 : (st.store.allocHeapArr newElems).2 = pNew := rfl
        rw [h1, h2, hdrop]
      rw [hres]
      refine ⟨rfl,
              ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                 elems := newElems, alive := true },
               by simp [s1, Store.allocHeapArr, pNew], rfl, rfl⟩,
              ?_, fun _ => ⟨o, hqo_s1, hal, rfl⟩⟩
      intro p op hpne hpo hopal
      have hp_ne_new : p ≠ pNew := by
        intro heq; subst heq; rw [hwf.unalloc_none pNew (Nat.le_refl _)] at hpo; cases hpo
      exact ⟨op, by simp [s1, Store.allocHeapArr, pNew, hp_ne_new, hpo], hopal, rfl⟩
    · have hqge : st.store.rodataBound ≤ q := by
        by_cases hlt : q < st.store.rodataBound
        · exfalso; exact himm (hwf.rodata_inv q o hlt hqo).2.1
        · omega
      have hqreg := (hwf.heap_inv q o hqge hqo).2.1
      have ⟨hq_le, hq_rc, hq_pos⟩ := (hinv.heap_rc_exact q o hqge hqo).1 hal
      have hq_ge2 : 2 ≤ refCount st.regs q := by
        have hne1 : refCount st.regs q ≠ 1 := by
          intro h1; exact huniq (hq_rc.trans ((ofNat_eq_rc_unique_iff hq_le).mpr h1))
        omega
      have hrc_sub : o.rc - RC_STEP = BitVec.ofNat 64 (refCount st.regs q - 1) := by
        rw [hq_rc]
        have hsucc : refCount st.regs q = (refCount st.regs q - 1) + 1 := by omega
        conv => lhs; rw [hsucc]
        exact ofNat_succ_sub_step _
      have hstill_alive : (o.rc - RC_STEP != RC_ZERO) = true := by
        rw [hrc_sub]
        have hne0 : BitVec.ofNat 64 (refCount st.regs q - 1) ≠ RC_ZERO := by
          intro h0
          have ht := congrArg BitVec.toNat h0
          rw [ofNat_toNat_exact (by omega), rc_zero_toNat] at ht; omega
        cases hc : (BitVec.ofNat 64 (refCount st.regs q - 1) == RC_ZERO)
        · simp [bne, hc]
        · exfalso; exact hne0 (eq_of_beq hc)
      have hbeq_imm : (o.rc == RC_IMMORTAL) = false := by
        cases hc : (o.rc == RC_IMMORTAL) with
          | false => rfl
          | true => exfalso; exact himm (eq_of_beq hc)
      have hne_ro : (o.region == MemRegion.rodata) = false := by rw [hqreg]; rfl
      let o' : ArrObj := { o with rc := o.rc - RC_STEP, alive := true }
      let s2 := s1.writeObj q o'
      have hdrop : storeDrop s1 q = (s2, false) := by
        simp only [storeDrop, hqo_s1, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   hbeq_imm, hstill_alive, hne_ro, s2, Store.writeObj, o']
      have hres : storeCowWrite st.store q newElems = (s2, pNew, false) := by
        simp only [storeCowWrite, hqo, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq_uniq]
        have h1 : (st.store.allocHeapArr newElems).1 = s1 := rfl
        have h2 : (st.store.allocHeapArr newElems).2 = pNew := rfl
        rw [h1, h2, hdrop]
      rw [hres]
      refine ⟨rfl,
              ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                 elems := newElems, alive := true },
               by simp [s2, Store.writeObj, s1, Store.allocHeapArr, pNew, hq_ne_new.symm], rfl, rfl⟩,
              ?_, fun _ => ⟨o', by simp [s2, Store.writeObj], rfl, rfl⟩⟩
      intro p op hpne hpo hopal
      have hp_ne_new : p ≠ pNew := by
        intro heq; subst heq; rw [hwf.unalloc_none pNew (Nat.le_refl _)] at hpo; cases hpo
      exact ⟨op, by simp [s2, Store.writeObj, s1, Store.allocHeapArr, pNew, hpne, hp_ne_new, hpo],
             hopal, rfl⟩

/-- **Core Promotion Bisimulation Lemma**:
    Executing unoptimized `mkArrLit dst cs` on `st1` vs. promoted `loadRodataArr dst roPtr` on `st2`
    (when `roPtr` points to the matching immortal `.rodata` array) preserves `StateObsEquiv`,
    while `st2` incurs strictly **0** heap allocations vs. `st1`'s **+1** heap allocation! -/
theorem mkArrLit_vs_loadRodataArr_bisim
    {st1 st2 : State} {dst roPtr : Nat} {cs : List ConstElem}
    (hinv1 : PerceusStateInv st1) (_hinv2 : PerceusStateInv st2)
    (heq : StateObsEquiv st1 st2)
    (_hro_bound : roPtr < st2.store.rodataBound)
    (hro_obj : st2.store.objs roPtr = some (mkRodataObj cs)) :
    StateObsEquiv (step (.mkArrLit dst cs) st1) (step (.loadRodataArr dst roPtr) st2) ∧
    (step (.loadRodataArr dst roPtr) st2).store.heapAllocs = st2.store.heapAllocs := by
  refine ⟨?_, by rw [loadRodataArr_zero_heap_alloc]⟩
  by_cases htr : st1.trapped = true
  · have htr2 : st2.trapped = true := heq.trapped_eq.symm.trans htr
    simpa [step, htr, htr2] using heq
  · simp only [Bool.not_eq_true] at htr
    have htr2 : st2.trapped = false := heq.trapped_eq.symm.trans htr
    simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
    by_cases hdlt1 : dst < st1.regs.length
    · have hdlt2 : dst < st2.regs.length := heq.regs_len ▸ hdlt1
      have ⟨v1, v2, hv1, hv2, hv_eq⟩ := heq.regs_equiv dst hdlt1
      by_cases hu1 : v1 = .vUnit
      · have hu2 : v2 = .vUnit := (valObsEquiv_unit_iff hv_eq).mp hu1
        rw [hu1] at hv1; rw [hu2] at hv2
        simp only [hdlt1, hdlt2, decide_true, hv1, hv2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                   hro_obj, mkRodataObj]
        dsimp only [Store.allocHeapArr]
        refine ⟨rfl, by simp [heq.regs_len], ?_, ?_⟩
        · constructor
          · exact heq.rodata_eq.1
          · intro p hp
            dsimp only at hp ⊢
            have hne : p ≠ st1.store.nextHeapPtr := by have := hinv1.wf.bound_le; omega
            simpa [hne] using heq.rodata_eq.2 p hp
        · intro r hr
          simp only [List.length_set] at hr
          by_cases hrd : r = dst
          · subst hrd
            refine ⟨.vArr st1.store.nextHeapPtr, .vArr roPtr,
                    List.getElem?_set_self hdlt1, List.getElem?_set_self hdlt2, ?_⟩
            exact ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                     elems := cs.map ConstElem.toVal, alive := true },
                   mkRodataObj cs,
                   by simp, hro_obj, rfl, rfl, rfl⟩
          · have ⟨w1, w2, hw1, hw2, hw_eq⟩ := heq.regs_equiv r hr
            refine ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw1,
                    by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw2, ?_⟩
            cases w1 <;> cases w2 <;> simp only [ValObsEquiv] at hw_eq ⊢
            · exact hw_eq
            · exact hw_eq
            · rename_i p1 p2
              have ⟨o1, o2, ho1, ho2, hal1, hal2, hel⟩ := hw_eq
              have hne : p1 ≠ st1.store.nextHeapPtr := by
                intro hpeq; subst hpeq
                rw [hinv1.wf.unalloc_none st1.store.nextHeapPtr (Nat.le_refl _)] at ho1; cases ho1
              exact ⟨o1, o2, by simp [hne, ho1], ho2, hal1, hal2, hel⟩
      · have hu2 : v2 ≠ .vUnit := fun h => hu1 ((valObsEquiv_unit_iff hv_eq).mpr h)
        have hb1 : (st1.regs[dst]? == some .vUnit) = false := by
          rw [hv1]; cases hc : (some v1 == some .vUnit)
          · rfl
          · exfalso; have := eq_of_beq hc; injection this with h; exact hu1 h
        have hb2 : (st2.regs[dst]? == some .vUnit) = false := by
          rw [hv2]; cases hc : (some v2 == some .vUnit)
          · rfl
          · exfalso; have := eq_of_beq hc; injection this with h; exact hu2 h
        simp only [hb1, hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
    · have hdlt2 : ¬ (dst < st2.regs.length) := fun h => hdlt1 (heq.regs_len.symm ▸ h)
      simp only [hdlt1, hdlt2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

/-- Helper: `storeDup` preserves `ValObsEquiv` for all existing live objects. -/
theorem storeDup_preserves_elem {s : Store} {q p : Nat} {op : ArrObj}
    (_hwf : StoreWF s) (hpo : s.objs p = some op) (hal : op.alive = true) :
    ∃ op', (storeDup s q).1.objs p = some op' ∧ op'.alive = true ∧ op'.elems = op.elems := by
  unfold storeDup
  cases hqo : s.objs q with
  | none => exact ⟨op, hpo, hal, rfl⟩
  | some o =>
    by_cases hoal : o.alive = true
    · by_cases himm : o.rc = RC_IMMORTAL
      · simp [hoal, himm]; exact ⟨op, hpo, hal, rfl⟩
      · have hbeq : (o.rc == RC_IMMORTAL) = false := by
          cases hc : (o.rc == RC_IMMORTAL) with
          | false => rfl
          | true => exfalso; exact himm (eq_of_beq hc)
        simp only [hoal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq, Store.writeObj]
        by_cases hpq : p = q
        · subst hpq; rw [hqo] at hpo; injection hpo with h; subst h
          exact ⟨{ o with rc := o.rc + RC_STEP }, by simp [hoal], hoal, rfl⟩
        · exact ⟨op, by simp [hpq, hpo], hal, rfl⟩
    · simp [hoal]; exact ⟨op, hpo, hal, rfl⟩

/-- Helper: `storeDrop` on `q` preserves `ValObsEquiv` for any `p` that still has a live register reference after clearing `r`. -/
theorem storeDrop_preserves_live_elem {st : State} {r q p : Nat} {op : ArrObj}
    (hinv : PerceusStateInv st) (_hrlt : r < st.regs.length)
    (hrr : st.regs[r]? = some (.vArr q))
    (hpo : st.store.objs p = some op) (hal : op.alive = true)
    (hstill_ref : ∃ r', r' ≠ r ∧ st.regs[r']? = some (.vArr p)) :
    ∃ op', (storeDrop st.store q).1.objs p = some op' ∧ op'.alive = true ∧ op'.elems = op.elems := by
  have hwf := hinv.wf
  have ⟨o, hqo, hoal⟩ := hinv.regs_in_bound r q hrr
  unfold storeDrop
  rw [hqo]
  by_cases himm : o.rc = RC_IMMORTAL
  · simp [hoal, himm]; exact ⟨op, hpo, hal, rfl⟩
  · have hbeq : (o.rc == RC_IMMORTAL) = false := by
      cases hc : (o.rc == RC_IMMORTAL) with
          | false => rfl
          | true => exfalso; exact himm (eq_of_beq hc)
    simp only [hoal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq, Store.writeObj]
    by_cases hpq : p = q
    · subst hpq
      rw [hqo] at hpo; injection hpo with h; subst h
      have hqge : st.store.rodataBound ≤ p := by
        by_cases hlt : p < st.store.rodataBound
        · exfalso; exact himm (hwf.rodata_inv p o hlt hqo).2.1
        · omega
      have ⟨hq_le, hq_rc, _⟩ := (hinv.heap_rc_exact p o hqge hqo).1 hoal
      have ⟨r', hr'ne, hr'get⟩ := hstill_ref
      have hge2 : 2 ≤ refCount st.regs p := by
        by_cases h1 : refCount st.regs p = 1
        · exfalso; exact unique_arr_ref_no_alias h1 hrr hr'ne hr'get
        · have hpos := count_pos_of_getElem? hrr; omega
      have hrc_sub : o.rc - RC_STEP = BitVec.ofNat 64 (refCount st.regs p - 1) := by
        rw [hq_rc]
        have hsucc : refCount st.regs p = (refCount st.regs p - 1) + 1 := by omega
        conv => lhs; rw [hsucc]
        exact ofNat_succ_sub_step _
      have hsa : (o.rc - RC_STEP != RC_ZERO) = true := by
        rw [hrc_sub]
        have hne0 : BitVec.ofNat 64 (refCount st.regs p - 1) ≠ RC_ZERO := by
          intro h0
          have ht := congrArg BitVec.toNat h0
          rw [ofNat_toNat_exact (by omega), rc_zero_toNat] at ht; omega
        cases hc : (BitVec.ofNat 64 (refCount st.regs p - 1) == RC_ZERO)
        · simp [bne, hc]
        · exfalso; exact hne0 (eq_of_beq hc)
      exact ⟨{ o with rc := o.rc - RC_STEP, alive := (o.rc - RC_STEP != RC_ZERO) },
             by simp, hsa, rfl⟩
    · exact ⟨op, by simp [hpq, hpo], hal, rfl⟩

/-- **Step Bisimulation Theorem**: Executing the SAME instruction `op` on two observationally
    equivalent states satisfying `PerceusStateInv` yields observationally equivalent states. -/
theorem step_preserves_StateObsEquiv
    {op : Op} {st1 st2 : State}
    (hinv1 : PerceusStateInv st1) (hinv2 : PerceusStateInv st2)
    (heq : StateObsEquiv st1 st2) :
    StateObsEquiv (step op st1) (step op st2) := by
  by_cases htr : st1.trapped = true
  · have htr2 : st2.trapped = true := heq.trapped_eq.symm.trans htr
    simpa [step, htr, htr2] using heq
  · simp only [Bool.not_eq_true] at htr
    have htr2 : st2.trapped = false := heq.trapped_eq.symm.trans htr
    have hro_step : (step op st1).store.rodataBound = (step op st2).store.rodataBound ∧
        ∀ p, p < (step op st1).store.rodataBound →
          (step op st1).store.objs p = (step op st2).store.objs p := by
      have ⟨hi1, hb1, _⟩ := step_rodata_immutable (op := op) hinv1.wf
      have ⟨hi2, hb2, _⟩ := step_rodata_immutable (op := op) hinv2.wf
      refine ⟨by rw [hb1, hb2, heq.rodata_eq.1], fun p hp => ?_⟩
      rw [hb1] at hp
      rw [hi1 p hp, hi2 p (heq.rodata_eq.1 ▸ hp), heq.rodata_eq.2 p hp]
    -- Helper for common unit-check
    have hunit_eq : ∀ d, d < st1.regs.length →
        (st1.regs[d]? == some .vUnit) = (st2.regs[d]? == some .vUnit) := by
      intro d hd
      have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv d hd
      rw [hv1, hv2]
      cases h1 : (some v1 == some .vUnit)
      · cases h2 : (some v2 == some .vUnit)
        · rfl
        · exfalso
          have : v2 = .vUnit := by injection (eq_of_beq h2)
          have : v1 = .vUnit := (valObsEquiv_unit_iff hve).mpr this
          rw [this] at h1; simp at h1
      · have : v1 = .vUnit := by injection (eq_of_beq h1)
        have : v2 = .vUnit := (valObsEquiv_unit_iff hve).mp this
        rw [this]; simp
    cases op with
    | movConst dst c =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hd1 : dst < st1.regs.length
      · have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hueq := hunit_eq dst hd1
        by_cases hu : (st1.regs[dst]? == some .vUnit) = true
        · have hu2 : (st2.regs[dst]? == some .vUnit) = true := hueq.symm.trans hu
          simp only [hd1, hd2, hu, hu2, decide_true, Bool.and_self, ↓reduceIte]
          refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r hr => ?_⟩
          simp only [List.length_set] at hr
          by_cases hrd : r = dst
          · subst hrd
            refine ⟨c.toVal, c.toVal, List.getElem?_set_self hd1, List.getElem?_set_self hd2, ?_⟩
            cases c <;> simp [ConstElem.toVal, ValObsEquiv]
          · have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv r hr
            exact ⟨v1, v2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hv1,
                   by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hv2, hve⟩
        · simp only [Bool.not_eq_true] at hu
          have hu2 : (st2.regs[dst]? == some .vUnit) = false := hueq.symm.trans hu
          simp only [hu, hu2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
      · have hd2 : ¬ (dst < st2.regs.length) := fun h => hd1 (heq.regs_len.symm ▸ h)
        simp only [hd1, hd2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | mkArrLit dst cs =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hd1 : dst < st1.regs.length
      · have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hueq := hunit_eq dst hd1
        by_cases hu : (st1.regs[dst]? == some .vUnit) = true
        · have hu2 : (st2.regs[dst]? == some .vUnit) = true := hueq.symm.trans hu
          simp only [hd1, hd2, hu, hu2, decide_true, Bool.and_self, ↓reduceIte]
          dsimp only [Store.allocHeapArr]
          refine ⟨rfl, by simp [heq.regs_len], ?_, fun r hr => ?_⟩
          · constructor
            · exact heq.rodata_eq.1
            · intro p hp
              dsimp only at hp ⊢
              have hne1 : p ≠ st1.store.nextHeapPtr := by have := hinv1.wf.bound_le; omega
              have hne2 : p ≠ st2.store.nextHeapPtr := by
                have := hinv2.wf.bound_le; rw [← heq.rodata_eq.1] at this; omega
              simpa [hne1, hne2] using heq.rodata_eq.2 p hp
          · simp only [List.length_set] at hr
            by_cases hrd : r = dst
            · subst hrd
              refine ⟨.vArr st1.store.nextHeapPtr, .vArr st2.store.nextHeapPtr,
                      List.getElem?_set_self hd1, List.getElem?_set_self hd2, ?_⟩
              exact ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                       elems := cs.map ConstElem.toVal, alive := true },
                     { region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                       elems := cs.map ConstElem.toVal, alive := true },
                     by simp, by simp, rfl, rfl, rfl⟩
            · have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv r hr
              refine ⟨v1, v2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hv1,
                      by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hv2, ?_⟩
              cases v1 <;> cases v2 <;> simp only [ValObsEquiv] at hve ⊢
              · exact hve
              · exact hve
              · rename_i p1 p2
                have ⟨o1, o2, ho1, ho2, hal1, hal2, hel⟩ := hve
                have hne1 : p1 ≠ st1.store.nextHeapPtr := by
                  intro h; subst h; rw [hinv1.wf.unalloc_none _ (Nat.le_refl _)] at ho1; cases ho1
                have hne2 : p2 ≠ st2.store.nextHeapPtr := by
                  intro h; subst h; rw [hinv2.wf.unalloc_none _ (Nat.le_refl _)] at ho2; cases ho2
                exact ⟨o1, o2, by simp [hne1, ho1],
                       by simp [hne2, ho2], hal1, hal2, hel⟩
        · simp only [Bool.not_eq_true] at hu
          have hu2 : (st2.regs[dst]? == some .vUnit) = false := hueq.symm.trans hu
          simp only [hu, hu2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
      · have hd2 : ¬ (dst < st2.regs.length) := fun h => hd1 (heq.regs_len.symm ▸ h)
        simp only [hd1, hd2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | loadRodataArr dst roPtr =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hd1 : dst < st1.regs.length
      · have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hueq := hunit_eq dst hd1
        by_cases hu : (st1.regs[dst]? == some .vUnit) = true
        · have hu2 : (st2.regs[dst]? == some .vUnit) = true := hueq.symm.trans hu
          simp only [hd1, hd2, hu, hu2, decide_true, Bool.and_self, ↓reduceIte]
          by_cases hrolt : roPtr < st1.store.rodataBound
          · have hobj_eq := heq.rodata_eq.2 roPtr hrolt
            rw [hobj_eq]
            cases ho : st2.store.objs roPtr with
            | none => exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
            | some o =>
              by_cases hok : (o.alive && (o.region == .rodata) && (o.rc == RC_IMMORTAL)) = true
              · simp only [hok, ↓reduceIte]
                have hal : o.alive = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1
                refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r hr => ?_⟩
                simp only [List.length_set] at hr
                by_cases hrd : r = dst
                · subst hrd
                  refine ⟨.vArr roPtr, .vArr roPtr, List.getElem?_set_self hd1,
                          List.getElem?_set_self hd2, ?_⟩
                  exact ⟨o, o, hobj_eq.trans ho, ho, hal, hal, rfl⟩
                · have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv r hr
                  exact ⟨v1, v2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hv1,
                         by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hv2, hve⟩
              · simp only [Bool.not_eq_true] at hok
                simp only [hok, Bool.false_eq_true, ↓reduceIte]
                exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
          · -- roPtr ≥ rodataBound: neither store has a `.rodata` object there, so both trap!
            have hnot1 : ∀ o, st1.store.objs roPtr = some o →
                (o.alive && (o.region == .rodata) && (o.rc == RC_IMMORTAL)) = false := by
              intro o ho
              have hreg := (hinv1.wf.heap_inv roPtr o (by omega) ho).2.1
              simp [hreg]
            have hnot2 : ∀ o, st2.store.objs roPtr = some o →
                (o.alive && (o.region == .rodata) && (o.rc == RC_IMMORTAL)) = false := by
              intro o ho
              have hreg := (hinv2.wf.heap_inv roPtr o (by rw [← heq.rodata_eq.1]; omega) ho).2.1
              simp [hreg]
            cases ho1 : st1.store.objs roPtr <;> cases ho2 : st2.store.objs roPtr
            · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
            · simp [hnot2 _ ho2]; exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
            · simp [hnot1 _ ho1]; exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
            · simp [hnot1 _ ho1, hnot2 _ ho2]; exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · simp only [Bool.not_eq_true] at hu
          have hu2 : (st2.regs[dst]? == some .vUnit) = false := hueq.symm.trans hu
          simp only [hu, hu2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
      · have hd2 : ¬ (dst < st2.regs.length) := fun h => hd1 (heq.regs_len.symm ▸ h)
        simp only [hd1, hd2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | dupInto dst src =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hok1 : (decide (dst < st1.regs.length) && decide (src < st1.regs.length) &&
                       (dst != src) && (st1.regs[dst]? == some .vUnit)) = true
      · have ⟨h1, hu1⟩ := Bool.and_eq_true_iff.mp hok1
        have ⟨h2, hne⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨hd1_b, hs1_b⟩ := Bool.and_eq_true_iff.mp h2
        have hd1 : dst < st1.regs.length := of_decide_eq_true hd1_b
        have hs1 : src < st1.regs.length := of_decide_eq_true hs1_b
        have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hs2 : src < st2.regs.length := heq.regs_len ▸ hs1
        have hu2 : (st2.regs[dst]? == some .vUnit) = true := (hunit_eq dst hd1).symm.trans hu1
        have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     (dst != src) && (st2.regs[dst]? == some .vUnit)) = true := by
          simp only [hd2, hs2, decide_true, hne, hu2, Bool.and_self]
        simp only [hok1, hok2, ↓reduceIte]
        have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv src hs1
        rw [hv1, hv2]
        cases v1 <;> cases v2 <;> simp only [ValObsEquiv] at hve
        · subst hve
          refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r hr => ?_⟩
          simp only [List.length_set] at hr
          by_cases hrd : r = dst
          · subst hrd; exact ⟨_, _, List.getElem?_set_self hd1, List.getElem?_set_self hd2, rfl⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
            exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw1,
                   by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw2, hwe⟩
        · subst hve
          refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r hr => ?_⟩
          simp only [List.length_set] at hr
          by_cases hrd : r = dst
          · subst hrd; exact ⟨_, _, List.getElem?_set_self hd1, List.getElem?_set_self hd2, rfl⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
            exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw1,
                   by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw2, hwe⟩
        · refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r hr => ?_⟩
          simp only [List.length_set] at hr
          by_cases hrd : r = dst
          · subst hrd; exact ⟨_, _, List.getElem?_set_self hd1, List.getElem?_set_self hd2, trivial⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
            exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw1,
                   by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw2, hwe⟩
        · rename_i q1 q2
          have ⟨o1, o2, ho1, ho2, hal1, hal2, hel⟩ := hve
          have hnt1 : (storeDup st1.store q1).2 = false := by
            unfold storeDup; rw [ho1]; simp [hal1]; split <;> rfl
          have hnt2 : (storeDup st2.store q2).2 = false := by
            unfold storeDup; rw [ho2]; simp [hal2]; split <;> rfl
          simp only [hnt1, hnt2, Bool.false_eq_true, ↓reduceIte]
          have hro_dup : (storeDup st1.store q1).1.rodataBound = (storeDup st2.store q2).1.rodataBound ∧
              ∀ p, p < (storeDup st1.store q1).1.rodataBound →
                (storeDup st1.store q1).1.objs p = (storeDup st2.store q2).1.objs p := by
            simpa [step, htr, htr2, hok1, hok2, hv1, hv2, hnt1, hnt2] using hro_step
          refine ⟨rfl, by simp [heq.regs_len], hro_dup, fun r hr => ?_⟩
          simp only [List.length_set] at hr
          by_cases hrd : r = dst
          · subst hrd
            refine ⟨.vArr q1, .vArr q2, List.getElem?_set_self hd1, List.getElem?_set_self hd2, ?_⟩
            have ⟨o1', ho1', hal1', hel1'⟩ := storeDup_preserves_elem (q := q1) hinv1.wf ho1 hal1
            have ⟨o2', ho2', hal2', hel2'⟩ := storeDup_preserves_elem (q := q2) hinv2.wf ho2 hal2
            exact ⟨o1', o2', ho1', ho2', hal1', hal2', by rw [hel1', hel2', hel]⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
            refine ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw1,
                    by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw2, ?_⟩
            cases w1 <;> cases w2 <;> simp only [ValObsEquiv] at hwe ⊢
            · exact hwe
            · exact hwe
            · rename_i p1 p2
              have ⟨ob1, ob2, hob1, hob2, hab1, hab2, heb⟩ := hwe
              have ⟨ob1', hob1', hab1', heb1'⟩ := storeDup_preserves_elem (q := q1) hinv1.wf hob1 hab1
              have ⟨ob2', hob2', hab2', heb2'⟩ := storeDup_preserves_elem (q := q2) hinv2.wf hob2 hab2
              exact ⟨ob1', ob2', hob1', hob2', hab1', hab2', by rw [heb1', heb2', heb]⟩
      · have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     (dst != src) && (st2.regs[dst]? == some .vUnit)) = false := by
          cases hc : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                      (dst != src) && (st2.regs[dst]? == some .vUnit))
          · rfl
          · exfalso
            have ⟨h1, hu2⟩ := Bool.and_eq_true_iff.mp hc
            have ⟨h2, hne⟩ := Bool.and_eq_true_iff.mp h1
            have ⟨hd2_b, hs2_b⟩ := Bool.and_eq_true_iff.mp h2
            have hd1 : dst < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hd2_b)
            have hs1 : src < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hs2_b)
            have hu1 : (st1.regs[dst]? == some .vUnit) = true := (hunit_eq dst hd1).trans hu2
            exact hok1 (by simp only [hd1, hs1, decide_true, hne, hu1, Bool.and_self])
        simp only [Bool.not_eq_true] at hok1
        simp only [hok1, hok2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | dropReg r =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hr1 : r < st1.regs.length
      · have hr2 : r < st2.regs.length := heq.regs_len ▸ hr1
        simp only [hr1, hr2, ↓reduceIte]
        have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv r hr1
        rw [hv1, hv2]
        cases v1 <;> cases v2 <;> simp only [ValObsEquiv] at hve
        · refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r' hr' => ?_⟩
          simp only [List.length_set] at hr'
          by_cases he : r' = r
          · subst he; exact ⟨.vUnit, .vUnit, List.getElem?_set_self hr1, List.getElem?_set_self hr2, trivial⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r' hr'
            exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw1,
                   by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw2, hwe⟩
        · refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r' hr' => ?_⟩
          simp only [List.length_set] at hr'
          by_cases he : r' = r
          · subst he; exact ⟨.vUnit, .vUnit, List.getElem?_set_self hr1, List.getElem?_set_self hr2, trivial⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r' hr'
            exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw1,
                   by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw2, hwe⟩
        · refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r' hr' => ?_⟩
          simp only [List.length_set] at hr'
          by_cases he : r' = r
          · subst he; exact ⟨.vUnit, .vUnit, List.getElem?_set_self hr1, List.getElem?_set_self hr2, trivial⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r' hr'
            exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw1,
                   by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw2, hwe⟩
        · rename_i q1 q2
          have ⟨o1, o2, ho1, ho2, hal1, hal2, _⟩ := hve
          have hnt1 : (storeDrop st1.store q1).2 = false := by
            unfold storeDrop; rw [ho1]; simp [hal1]; split <;> rfl
          have hnt2 : (storeDrop st2.store q2).2 = false := by
            unfold storeDrop; rw [ho2]; simp [hal2]; split <;> rfl
          simp only [hnt1, hnt2, Bool.false_eq_true, ↓reduceIte]
          have hro_drop : (storeDrop st1.store q1).1.rodataBound = (storeDrop st2.store q2).1.rodataBound ∧
              ∀ p, p < (storeDrop st1.store q1).1.rodataBound →
                (storeDrop st1.store q1).1.objs p = (storeDrop st2.store q2).1.objs p := by
            simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte, hr1, hr2, hv1, hv2, hnt1, hnt2] at hro_step
            exact hro_step
          refine ⟨rfl, by simp [heq.regs_len], hro_drop, fun r' hr' => ?_⟩
          simp only [List.length_set] at hr'
          by_cases he : r' = r
          · subst he; exact ⟨.vUnit, .vUnit, List.getElem?_set_self hr1, List.getElem?_set_self hr2, trivial⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r' hr'
            refine ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw1,
                    by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw2, ?_⟩
            cases w1 <;> cases w2 <;> simp only [ValObsEquiv] at hwe ⊢
            · exact hwe
            · exact hwe
            · rename_i p1 p2
              have ⟨ob1, ob2, hob1, hob2, hab1, hab2, heb⟩ := hwe
              have ⟨ob1', hob1', hab1', heb1'⟩ :=
                storeDrop_preserves_live_elem hinv1 hr1 hv1 hob1 hab1 ⟨r', he, hw1⟩
              have ⟨ob2', hob2', hab2', heb2'⟩ :=
                storeDrop_preserves_live_elem hinv2 hr2 hv2 hob2 hab2 ⟨r', he, hw2⟩
              exact ⟨ob1', ob2', hob1', hob2', hab1', hab2', by rw [heb1', heb2', heb]⟩
      · have hr2 : ¬ (r < st2.regs.length) := fun h => hr1 (heq.regs_len.symm ▸ h)
        simp only [hr1, hr2, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | arrLen dst src =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hok1 : (decide (dst < st1.regs.length) && decide (src < st1.regs.length) &&
                       (st1.regs[dst]? == some .vUnit)) = true
      · have ⟨h1, hu1⟩ := Bool.and_eq_true_iff.mp hok1
        have ⟨hd1_b, hs1_b⟩ := Bool.and_eq_true_iff.mp h1
        have hd1 : dst < st1.regs.length := of_decide_eq_true hd1_b
        have hs1 : src < st1.regs.length := of_decide_eq_true hs1_b
        have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hs2 : src < st2.regs.length := heq.regs_len ▸ hs1
        have hu2 : (st2.regs[dst]? == some .vUnit) = true := (hunit_eq dst hd1).symm.trans hu1
        have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     (st2.regs[dst]? == some .vUnit)) = true := by simp only [hd2, hs2, decide_true, hu2, Bool.and_self]
        simp only [hok1, hok2, ↓reduceIte]
        have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv src hs1
        rw [hv1, hv2]
        cases v1 <;> cases v2 <;> simp only [ValObsEquiv] at hve
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · rename_i q1 q2
          have ⟨o1, o2, ho1, ho2, hal1, hal2, hel⟩ := hve
          simp only [ho1, ho2, hal1, hal2, ↓reduceIte]
          refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r hr => ?_⟩
          simp only [List.length_set] at hr
          by_cases hrd : r = dst
          · subst hrd
            exact ⟨.vInt o1.elems.length, .vInt o2.elems.length,
                   List.getElem?_set_self hd1, List.getElem?_set_self hd2, by simp [ValObsEquiv, hel]⟩
          · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
            exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw1,
                   by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw2, hwe⟩
      · have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     (st2.regs[dst]? == some .vUnit)) = false := by
          cases hc : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                      (st2.regs[dst]? == some .vUnit))
          · rfl
          · exfalso
            have ⟨h1, hu2⟩ := Bool.and_eq_true_iff.mp hc
            have ⟨hd2_b, hs2_b⟩ := Bool.and_eq_true_iff.mp h1
            have hd1 : dst < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hd2_b)
            have hs1 : src < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hs2_b)
            have hu1 : (st1.regs[dst]? == some .vUnit) = true := (hunit_eq dst hd1).trans hu2
            exact hok1 (by simp only [hd1, hs1, decide_true, hu1, Bool.and_self])
        simp only [Bool.not_eq_true] at hok1
        simp only [hok1, hok2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | arrGet dst src idx =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hok1 : (decide (dst < st1.regs.length) && decide (src < st1.regs.length) &&
                       (st1.regs[dst]? == some .vUnit)) = true
      · have ⟨h1, hu1⟩ := Bool.and_eq_true_iff.mp hok1
        have ⟨hd1_b, hs1_b⟩ := Bool.and_eq_true_iff.mp h1
        have hd1 : dst < st1.regs.length := of_decide_eq_true hd1_b
        have hs1 : src < st1.regs.length := of_decide_eq_true hs1_b
        have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hs2 : src < st2.regs.length := heq.regs_len ▸ hs1
        have hu2 : (st2.regs[dst]? == some .vUnit) = true := (hunit_eq dst hd1).symm.trans hu1
        have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     (st2.regs[dst]? == some .vUnit)) = true := by simp only [hd2, hs2, decide_true, hu2, Bool.and_self]
        simp only [hok1, hok2, ↓reduceIte]
        have ⟨v1, v2, hv1, hv2, hve⟩ := heq.regs_equiv src hs1
        rw [hv1, hv2]
        cases v1 <;> cases v2 <;> simp only [ValObsEquiv] at hve
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · rename_i q1 q2
          have ⟨o1, o2, ho1, ho2, hal1, hal2, hel⟩ := hve
          simp only [ho1, ho2, hal1, hal2, ↓reduceIte, hel]
          cases hg : o2.elems[idx]? with
          | none => exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
          | some ev =>
            by_cases hev : ev.isScalar = true
            · simp only [hev, ↓reduceIte]
              refine ⟨rfl, by simp [heq.regs_len], heq.rodata_eq, fun r hr => ?_⟩
              simp only [List.length_set] at hr
              by_cases hrd : r = dst
              · subst hrd
                refine ⟨ev, ev, List.getElem?_set_self hd1, List.getElem?_set_self hd2, ?_⟩
                cases ev <;> simp [Val.isScalar, ValObsEquiv] at hev ⊢
              · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
                exact ⟨w1, w2, by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw1,
                       by rw [List.getElem?_set_ne (Ne.symm hrd)]; exact hw2, hwe⟩
            · simp only [Bool.not_eq_true] at hev
              simp only [hev, Bool.false_eq_true, ↓reduceIte]
              exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
      · have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     (st2.regs[dst]? == some .vUnit)) = false := by
          cases hc : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                      (st2.regs[dst]? == some .vUnit))
          · rfl
          · exfalso
            have ⟨h1, hu2⟩ := Bool.and_eq_true_iff.mp hc
            have ⟨hd2_b, hs2_b⟩ := Bool.and_eq_true_iff.mp h1
            have hd1 : dst < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hd2_b)
            have hs1 : src < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hs2_b)
            have hu1 : (st1.regs[dst]? == some .vUnit) = true := (hunit_eq dst hd1).trans hu2
            exact hok1 (by simp only [hd1, hs1, decide_true, hu1, Bool.and_self])
        simp only [Bool.not_eq_true] at hok1
        simp only [hok1, hok2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | arrSet dst src idx valReg =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hok1 : (decide (dst < st1.regs.length) && decide (src < st1.regs.length) &&
                       decide (valReg < st1.regs.length) &&
                       ((dst == src) || (st1.regs[dst]? == some .vUnit))) = true
      · have ⟨h1, hor1⟩ := Bool.and_eq_true_iff.mp hok1
        have ⟨h2, hv1_b⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨hd1_b, hs1_b⟩ := Bool.and_eq_true_iff.mp h2
        have hd1 : dst < st1.regs.length := of_decide_eq_true hd1_b
        have hs1 : src < st1.regs.length := of_decide_eq_true hs1_b
        have hvl1 : valReg < st1.regs.length := of_decide_eq_true hv1_b
        have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hs2 : src < st2.regs.length := heq.regs_len ▸ hs1
        have hvl2 : valReg < st2.regs.length := heq.regs_len ▸ hvl1
        have hor2 : ((dst == src) || (st2.regs[dst]? == some .vUnit)) = true := by
          rw [← hunit_eq dst hd1]; exact hor1
        have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     decide (valReg < st2.regs.length) &&
                     ((dst == src) || (st2.regs[dst]? == some .vUnit))) = true := by
          simp only [hd2, hs2, hvl2, decide_true, hor2, Bool.and_self]
        simp only [hok1, hok2, ↓reduceIte]
        have ⟨s1v, s2v, hs1v, hs2v, hsve⟩ := heq.regs_equiv src hs1
        have ⟨u1v, u2v, hu1v, hu2v, huve⟩ := heq.regs_equiv valReg hvl1
        rw [hs1v, hs2v, hu1v, hu2v]
        cases s1v <;> cases s2v <;> simp only [ValObsEquiv] at hsve
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · rename_i q1 q2
          have ⟨o1, o2, ho1, ho2, hal1, hal2, hel⟩ := hsve
          by_cases hsc1 : u1v.isScalar = true
          · have hsc2 : u2v.isScalar = true := (valObsEquiv_isScalar_eq huve).symm.trans hsc1
            have hu_eq : u1v = u2v := valObsEquiv_scalar_eq huve hsc1
            subst hu_eq
            simp only [hsc1, ↓reduceIte, ho1, ho2, hal1, hal2, hel]
            by_cases hidx : idx < o2.elems.length
            · simp only [hidx, decide_true, Bool.and_self, ↓reduceIte]
              have ⟨hnt1, ⟨on1, hon1, haln1, heln1⟩, hfr1, hsh1⟩ :=
                cowWrite_result_and_frame (newElems := o2.elems.set idx u1v) hinv1 ho1 hal1
              have ⟨hnt2, ⟨on2, hon2, haln2, heln2⟩, hfr2, hsh2⟩ :=
                cowWrite_result_and_frame (newElems := o2.elems.set idx u1v) hinv2 ho2 hal2
              simp only [hnt1, hnt2, Bool.false_eq_true, ↓reduceIte]
              have hro_cow : (storeCowWrite st1.store q1 (o2.elems.set idx u1v)).1.rodataBound =
                  (storeCowWrite st2.store q2 (o2.elems.set idx u1v)).1.rodataBound ∧
                  ∀ p, p < (storeCowWrite st1.store q1 (o2.elems.set idx u1v)).1.rodataBound →
                    (storeCowWrite st1.store q1 (o2.elems.set idx u1v)).1.objs p =
                    (storeCowWrite st2.store q2 (o2.elems.set idx u1v)).1.objs p := by
                simpa [step, htr, htr2, hok1, hok2, hs1v, hs2v, hu1v, hu2v, hsc1, ho1, ho2,
                       hal1, hal2, hel, hidx, hnt1, hnt2] using hro_step
              refine ⟨rfl, by simp [heq.regs_len], hro_cow, fun r hr => ?_⟩
              simp only [List.length_set] at hr
              by_cases hrd : r = dst
              · subst hrd
                refine ⟨.vArr (storeCowWrite st1.store q1 (o2.elems.set idx u1v)).2.1,
                        .vArr (storeCowWrite st2.store q2 (o2.elems.set idx u1v)).2.1,
                        List.getElem?_set_self (by simp [hd1]),
                        List.getElem?_set_self (by simp [hd2]), ?_⟩
                exact ⟨on1, on2, hon1, hon2, haln1, haln2, heln1.trans heln2.symm⟩
              · by_cases hrs : r = src
                · subst hrs
                  refine ⟨.vUnit, .vUnit,
                          by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_self hs1],
                          by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_self hs2],
                          trivial⟩
                · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
                  refine ⟨w1, w2,
                          by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_ne (Ne.symm hrs)]; exact hw1,
                          by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_ne (Ne.symm hrs)]; exact hw2,
                          ?_⟩
                  cases w1 <;> cases w2 <;> simp only [ValObsEquiv] at hwe ⊢
                  · exact hwe
                  · exact hwe
                  · rename_i p1 p2
                    have ⟨ob1, ob2, hob1, hob2, hab1, hab2, heb⟩ := hwe
                    have h1' : ∃ ob1', (storeCowWrite st1.store q1 (o2.elems.set idx u1v)).1.objs p1 = some ob1' ∧
                                       ob1'.alive = true ∧ ob1'.elems = ob1.elems := by
                      by_cases hp1 : p1 = q1
                      · subst hp1
                        rw [ho1] at hob1; injection hob1 with h; subst h
                        have hne_u : o1.rc ≠ RC_UNIQUE := by
                          intro hu
                          have hqge : st1.store.rodataBound ≤ p1 := by
                            by_cases hlt : p1 < st1.store.rodataBound
                            · exfalso; exact rc_immortal_ne_unique ((hinv1.wf.rodata_inv p1 o1 hlt ho1).2.1.symm.trans hu)
                            · omega
                          have ⟨hle, hrc, _⟩ := (hinv1.heap_rc_exact p1 o1 hqge ho1).1 hal1
                          have hc1 : refCount st1.regs p1 = 1 :=
                            (ofNat_eq_rc_unique_iff hle).mp (hrc.symm.trans hu)
                          exact unique_arr_ref_no_alias hc1 hs1v hrs hw1
                        exact hsh1 hne_u
                      · exact hfr1 p1 ob1 hp1 hob1 hab1
                    have h2' : ∃ ob2', (storeCowWrite st2.store q2 (o2.elems.set idx u1v)).1.objs p2 = some ob2' ∧
                                       ob2'.alive = true ∧ ob2'.elems = ob2.elems := by
                      by_cases hp2 : p2 = q2
                      · subst hp2
                        rw [ho2] at hob2; injection hob2 with h; subst h
                        have hne_u : o2.rc ≠ RC_UNIQUE := by
                          intro hu
                          have hqge : st2.store.rodataBound ≤ p2 := by
                            by_cases hlt : p2 < st2.store.rodataBound
                            · exfalso; exact rc_immortal_ne_unique ((hinv2.wf.rodata_inv p2 o2 hlt ho2).2.1.symm.trans hu)
                            · omega
                          have ⟨hle, hrc, _⟩ := (hinv2.heap_rc_exact p2 o2 hqge ho2).1 hal2
                          have hc1 : refCount st2.regs p2 = 1 :=
                            (ofNat_eq_rc_unique_iff hle).mp (hrc.symm.trans hu)
                          exact unique_arr_ref_no_alias hc1 hs2v hrs hw2
                        exact hsh2 hne_u
                      · exact hfr2 p2 ob2 hp2 hob2 hab2
                    have ⟨ob1', hob1', hab1', heb1'⟩ := h1'
                    have ⟨ob2', hob2', hab2', heb2'⟩ := h2'
                    exact ⟨ob1', ob2', hob1', hob2', hab1', hab2', by rw [heb1', heb2', heb]⟩
            · simp only [hidx, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
          · simp only [Bool.not_eq_true] at hsc1
            have hsc2 : u2v.isScalar = false := (valObsEquiv_isScalar_eq huve).symm.trans hsc1
            simp only [hsc1, hsc2, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
      · have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     decide (valReg < st2.regs.length) &&
                     ((dst == src) || (st2.regs[dst]? == some .vUnit))) = false := by
          cases hc : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                      decide (valReg < st2.regs.length) &&
                      ((dst == src) || (st2.regs[dst]? == some .vUnit)))
          · rfl
          · exfalso
            have ⟨h1, hor2⟩ := Bool.and_eq_true_iff.mp hc
            have ⟨h2, hv2_b⟩ := Bool.and_eq_true_iff.mp h1
            have ⟨hd2_b, hs2_b⟩ := Bool.and_eq_true_iff.mp h2
            have hd1 : dst < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hd2_b)
            have hs1 : src < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hs2_b)
            have hvl1 : valReg < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hv2_b)
            have hor1 : ((dst == src) || (st1.regs[dst]? == some .vUnit)) = true := by
              rw [hunit_eq dst hd1]; exact hor2
            exact hok1 (by simp only [hd1, hs1, hvl1, decide_true, hor1, Bool.and_self])
        simp only [Bool.not_eq_true] at hok1
        simp only [hok1, hok2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

    | arrPush dst src valReg =>
      simp only [step, htr, htr2, Bool.false_eq_true, ↓reduceIte]
      by_cases hok1 : (decide (dst < st1.regs.length) && decide (src < st1.regs.length) &&
                       decide (valReg < st1.regs.length) &&
                       ((dst == src) || (st1.regs[dst]? == some .vUnit))) = true
      · have ⟨h1, hor1⟩ := Bool.and_eq_true_iff.mp hok1
        have ⟨h2, hv1_b⟩ := Bool.and_eq_true_iff.mp h1
        have ⟨hd1_b, hs1_b⟩ := Bool.and_eq_true_iff.mp h2
        have hd1 : dst < st1.regs.length := of_decide_eq_true hd1_b
        have hs1 : src < st1.regs.length := of_decide_eq_true hs1_b
        have hvl1 : valReg < st1.regs.length := of_decide_eq_true hv1_b
        have hd2 : dst < st2.regs.length := heq.regs_len ▸ hd1
        have hs2 : src < st2.regs.length := heq.regs_len ▸ hs1
        have hvl2 : valReg < st2.regs.length := heq.regs_len ▸ hvl1
        have hor2 : ((dst == src) || (st2.regs[dst]? == some .vUnit)) = true := by
          rw [← hunit_eq dst hd1]; exact hor1
        have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     decide (valReg < st2.regs.length) &&
                     ((dst == src) || (st2.regs[dst]? == some .vUnit))) = true := by
          simp only [hd2, hs2, hvl2, decide_true, hor2, Bool.and_self]
        simp only [hok1, hok2, ↓reduceIte]
        have ⟨s1v, s2v, hs1v, hs2v, hsve⟩ := heq.regs_equiv src hs1
        have ⟨u1v, u2v, hu1v, hu2v, huve⟩ := heq.regs_equiv valReg hvl1
        rw [hs1v, hs2v, hu1v, hu2v]
        cases s1v <;> cases s2v <;> simp only [ValObsEquiv] at hsve
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
        · rename_i q1 q2
          have ⟨o1, o2, ho1, ho2, hal1, hal2, hel⟩ := hsve
          by_cases hsc1 : u1v.isScalar = true
          · have hsc2 : u2v.isScalar = true := (valObsEquiv_isScalar_eq huve).symm.trans hsc1
            have hu_eq : u1v = u2v := valObsEquiv_scalar_eq huve hsc1
            subst hu_eq
            simp only [hsc1, ↓reduceIte, ho1, ho2, hal1, hal2, hel]
            have ⟨hnt1, ⟨on1, hon1, haln1, heln1⟩, hfr1, hsh1⟩ :=
              cowWrite_result_and_frame (newElems := o2.elems ++ [u1v]) hinv1 ho1 hal1
            have ⟨hnt2, ⟨on2, hon2, haln2, heln2⟩, hfr2, hsh2⟩ :=
              cowWrite_result_and_frame (newElems := o2.elems ++ [u1v]) hinv2 ho2 hal2
            simp only [hnt1, hnt2, Bool.false_eq_true, ↓reduceIte]
            have hro_cow : (storeCowWrite st1.store q1 (o2.elems ++ [u1v])).1.rodataBound =
                (storeCowWrite st2.store q2 (o2.elems ++ [u1v])).1.rodataBound ∧
                ∀ p, p < (storeCowWrite st1.store q1 (o2.elems ++ [u1v])).1.rodataBound →
                  (storeCowWrite st1.store q1 (o2.elems ++ [u1v])).1.objs p =
                  (storeCowWrite st2.store q2 (o2.elems ++ [u1v])).1.objs p := by
              simpa [step, htr, htr2, hok1, hok2, hs1v, hs2v, hu1v, hu2v, hsc1, ho1, ho2,
                     hal1, hal2, hel, hnt1, hnt2] using hro_step
            refine ⟨rfl, by simp [heq.regs_len], hro_cow, fun r hr => ?_⟩
            simp only [List.length_set] at hr
            by_cases hrd : r = dst
            · subst hrd
              refine ⟨.vArr (storeCowWrite st1.store q1 (o2.elems ++ [u1v])).2.1,
                      .vArr (storeCowWrite st2.store q2 (o2.elems ++ [u1v])).2.1,
                      List.getElem?_set_self (by simp [hd1]),
                      List.getElem?_set_self (by simp [hd2]), ?_⟩
              exact ⟨on1, on2, hon1, hon2, haln1, haln2, heln1.trans heln2.symm⟩
            · by_cases hrs : r = src
              · subst hrs
                refine ⟨.vUnit, .vUnit,
                        by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_self hs1],
                        by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_self hs2],
                        trivial⟩
              · have ⟨w1, w2, hw1, hw2, hwe⟩ := heq.regs_equiv r hr
                refine ⟨w1, w2,
                        by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_ne (Ne.symm hrs)]; exact hw1,
                        by rw [List.getElem?_set_ne (Ne.symm hrd), List.getElem?_set_ne (Ne.symm hrs)]; exact hw2,
                        ?_⟩
                cases w1 <;> cases w2 <;> simp only [ValObsEquiv] at hwe ⊢
                · exact hwe
                · exact hwe
                · rename_i p1 p2
                  have ⟨ob1, ob2, hob1, hob2, hab1, hab2, heb⟩ := hwe
                  have h1' : ∃ ob1', (storeCowWrite st1.store q1 (o2.elems ++ [u1v])).1.objs p1 = some ob1' ∧
                                     ob1'.alive = true ∧ ob1'.elems = ob1.elems := by
                    by_cases hp1 : p1 = q1
                    · subst hp1
                      rw [ho1] at hob1; injection hob1 with h; subst h
                      have hne_u : o1.rc ≠ RC_UNIQUE := by
                        intro hu
                        have hqge : st1.store.rodataBound ≤ p1 := by
                          by_cases hlt : p1 < st1.store.rodataBound
                          · exfalso; exact rc_immortal_ne_unique ((hinv1.wf.rodata_inv p1 o1 hlt ho1).2.1.symm.trans hu)
                          · omega
                        have ⟨hle, hrc, _⟩ := (hinv1.heap_rc_exact p1 o1 hqge ho1).1 hal1
                        have hc1 : refCount st1.regs p1 = 1 :=
                          (ofNat_eq_rc_unique_iff hle).mp (hrc.symm.trans hu)
                        exact unique_arr_ref_no_alias hc1 hs1v hrs hw1
                      exact hsh1 hne_u
                    · exact hfr1 p1 ob1 hp1 hob1 hab1
                  have h2' : ∃ ob2', (storeCowWrite st2.store q2 (o2.elems ++ [u1v])).1.objs p2 = some ob2' ∧
                                     ob2'.alive = true ∧ ob2'.elems = ob2.elems := by
                    by_cases hp2 : p2 = q2
                    · subst hp2
                      rw [ho2] at hob2; injection hob2 with h; subst h
                      have hne_u : o2.rc ≠ RC_UNIQUE := by
                        intro hu
                        have hqge : st2.store.rodataBound ≤ p2 := by
                          by_cases hlt : p2 < st2.store.rodataBound
                          · exfalso; exact rc_immortal_ne_unique ((hinv2.wf.rodata_inv p2 o2 hlt ho2).2.1.symm.trans hu)
                          · omega
                        have ⟨hle, hrc, _⟩ := (hinv2.heap_rc_exact p2 o2 hqge ho2).1 hal2
                        have hc1 : refCount st2.regs p2 = 1 :=
                          (ofNat_eq_rc_unique_iff hle).mp (hrc.symm.trans hu)
                        exact unique_arr_ref_no_alias hc1 hs2v hrs hw2
                      exact hsh2 hne_u
                    · exact hfr2 p2 ob2 hp2 hob2 hab2
                  have ⟨ob1', hob1', hab1', heb1'⟩ := h1'
                  have ⟨ob2', hob2', hab2', heb2'⟩ := h2'
                  exact ⟨ob1', ob2', hob1', hob2', hab1', hab2', by rw [heb1', heb2', heb]⟩
          · simp only [Bool.not_eq_true] at hsc1
            have hsc2 : u2v.isScalar = false := (valObsEquiv_isScalar_eq huve).symm.trans hsc1
            simp only [hsc1, hsc2, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩
      · have hok2 : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                     decide (valReg < st2.regs.length) &&
                     ((dst == src) || (st2.regs[dst]? == some .vUnit))) = false := by
          cases hc : (decide (dst < st2.regs.length) && decide (src < st2.regs.length) &&
                      decide (valReg < st2.regs.length) &&
                      ((dst == src) || (st2.regs[dst]? == some .vUnit)))
          · rfl
          · exfalso
            have ⟨h1, hor2⟩ := Bool.and_eq_true_iff.mp hc
            have ⟨h2, hv2_b⟩ := Bool.and_eq_true_iff.mp h1
            have ⟨hd2_b, hs2_b⟩ := Bool.and_eq_true_iff.mp h2
            have hd1 : dst < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hd2_b)
            have hs1 : src < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hs2_b)
            have hvl1 : valReg < st1.regs.length := heq.regs_len.symm ▸ (of_decide_eq_true hv2_b)
            have hor1 : ((dst == src) || (st1.regs[dst]? == some .vUnit)) = true := by
              rw [hunit_eq dst hd1]; exact hor2
            exact hok1 (by simp only [hd1, hs1, hvl1, decide_true, hor1, Bool.and_self])
        simp only [Bool.not_eq_true] at hok1
        simp only [hok1, hok2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, heq.regs_len, heq.rodata_eq, heq.regs_equiv⟩

/-! ### Compiler Pass: Constant Literal Array `.rodata` Promotion -/

/-- Find the index of a compile-time constant array in the `.rodata` table. -/
def findRodataSlot (table : List (List ConstElem)) (cs : List ConstElem) : Option Nat :=
  let rec go (idx : Nat) : List (List ConstElem) → Option Nat
    | [] => none
    | x :: xs => if x == cs then some idx else go (idx + 1) xs
  go 0 table

theorem findRodataSlot_sound {table : List (List ConstElem)} {cs : List ConstElem} {p : Nat}
    (h : findRodataSlot table cs = some p) :
    p < table.length ∧ table[p]? = some cs := by
  unfold findRodataSlot at h
  suffices ∀ (idx : Nat) (l : List (List ConstElem)),
      findRodataSlot.go cs idx l = some p →
      idx ≤ p ∧ p - idx < l.length ∧ l[p - idx]? = some cs by
    have ⟨_, hlt, hget⟩ := this 0 table h
    simpa using ⟨hlt, hget⟩
  intro idx l
  induction l generalizing idx with
  | nil => intro hgo; simp [findRodataSlot.go] at hgo
  | cons x xs ih =>
    intro hgo
    simp only [findRodataSlot.go] at hgo
    by_cases heq : (x == cs) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hgo
      subst hgo
      have hx : x = cs := eq_of_beq heq
      simp [hx]
    · simp only [Bool.not_eq_true] at heq
      simp only [heq, Bool.false_eq_true, ↓reduceIte] at hgo
      have ⟨hle, hlt, hget⟩ := ih (idx + 1) hgo
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : p - idx = (p - (idx + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget

/-- Promote a single instruction: rewrite eligible `mkArrLit dst cs` to `loadRodataArr dst roPtr`. -/
def promoteOp (table : List (List ConstElem)) : Op → Op
  | .mkArrLit dst cs =>
    match findRodataSlot table cs with
    | some roPtr => .loadRodataArr dst roPtr
    | none       => .mkArrLit dst cs
  | op => op

/-- Promote an entire instruction sequence using static `.rodata` table `table`. -/
def promoteProg (table : List (List ConstElem)) (prog : List Op) : List Op :=
  prog.map (promoteOp table)

/-- **Main Program Soundness Theorem**:
    Promoting all table-registered compile-time constant literal arrays in `prog` to static
    `.rodata` with immortal `RC = -1` produces an observationally equivalent final state,
    preserves `PerceusStateInv`, keeps `.rodata` completely immutable (`rodataWrites = 0`),
    and incurs zero heap allocations for every read-only promoted trace! -/
theorem promoteProg_sound
    (table : List (List ConstElem)) (prog : List Op)
    (st1 st2 : State)
    (hinv1 : PerceusStateInv st1) (hinv2 : PerceusStateInv st2)
    (heq : StateObsEquiv st1 st2)
    (htable : st2.store.rodataBound = table.length ∧
              ∀ i cs, table[i]? = some cs → st2.store.objs i = some (mkRodataObj cs)) :
    StateObsEquiv (exec prog st1) (exec (promoteProg table prog) st2) ∧
    PerceusStateInv (exec prog st1) ∧
    PerceusStateInv (exec (promoteProg table prog) st2) ∧
    (exec (promoteProg table prog) st2).store.rodataWrites = 0 := by
  induction prog generalizing st1 st2 with
  | nil =>
    exact ⟨heq, hinv1, hinv2, hinv2.wf.no_rodata_wr⟩
  | cons op rest ih =>
    simp only [promoteProg, List.map_cons, exec_cons]
    have hinv1' := step_preserves_PerceusStateInv (op := op) hinv1
    have hinv2' := step_preserves_PerceusStateInv (op := promoteOp table op) hinv2
    have ⟨himm2, hrb2, _⟩ := step_rodata_immutable (op := promoteOp table op) hinv2.wf
    have htable' : (step (promoteOp table op) st2).store.rodataBound = table.length ∧
        ∀ i cs, table[i]? = some cs →
          (step (promoteOp table op) st2).store.objs i = some (mkRodataObj cs) := by
      refine ⟨hrb2.trans htable.1, fun i cs hi => ?_⟩
      have hilt : i < st2.store.rodataBound := by
        rw [htable.1]
        cases hlt : decide (i < table.length)
        · rw [List.getElem?_eq_none (by simpa using hlt)] at hi; cases hi
        · simpa using hlt
      rw [himm2 i hilt, htable.2 i cs hi]
    have heq' : StateObsEquiv (step op st1) (step (promoteOp table op) st2) := by
      cases op with
      | mkArrLit dst cs =>
        simp only [promoteOp]
        cases hslot : findRodataSlot table cs with
        | none =>
          exact step_preserves_StateObsEquiv hinv1 hinv2 heq
        | some roPtr =>
          have ⟨hplt, hpget⟩ := findRodataSlot_sound hslot
          have hro_b : roPtr < st2.store.rodataBound := htable.1.symm ▸ hplt
          have hro_o : st2.store.objs roPtr = some (mkRodataObj cs) := htable.2 roPtr cs hpget
          exact (mkArrLit_vs_loadRodataArr_bisim hinv1 hinv2 heq hro_b hro_o).1
      | _ =>
        exact step_preserves_StateObsEquiv hinv1 hinv2 heq
    exact ih (step op st1) (step (promoteOp table op) st2) hinv1' hinv2' heq' htable'

/-! ============================================================================
    Part 6: Negative Counterexample / Boundary Theorems (Side-Condition Necessity)
    ============================================================================ -/

/-- Buggy `dup` that omits the `rc == RC_IMMORTAL` guard and unconditionally adds `1`. -/
def buggyDupNoGuard (s : Store) (p : Nat) : Store :=
  match s.objs p with
  | none => s
  | some o =>
    let o' := { o with rc := o.rc + RC_STEP }
    let rw := if o.region == .rodata then s.rodataWrites + 1 else s.rodataWrites
    { (s.writeObj p o') with rodataWrites := rw }

/-- **Negative Control 1**: Omitting the `rc == RC_IMMORTAL` guard in `dup` wraps `RC_IMMORTAL (-1)`
    to `RC_ZERO (0)` AND writes to read-only `.rodata` (`rodataWrites = 1 ≠ 0`)! -/
theorem neg_unguarded_dup_corrupts_rodata_and_wraps_to_zero :
    let s0 := Store.initWithRodata [[.cInt 10, .cInt 20]]
    let s1 := buggyDupNoGuard s0 0
    s1.rodataWrites = 1 ∧
    (∃ o, s1.objs 0 = some o ∧ o.rc = RC_ZERO) ∧
    ¬ StoreWF s1 := by
  refine ⟨rfl, ⟨{ (mkRodataObj [.cInt 10, .cInt 20]) with rc := RC_ZERO }, by decide, rfl⟩, ?_⟩
  intro hwf
  have h0 := hwf.no_rodata_wr
  cases h0

/-- Buggy `.rodata` object erroneously initialized with `rc = RC_UNIQUE (1)` instead of `RC_IMMORTAL (-1)`. -/
def buggyRodataWithRcOne (cs : List ConstElem) : Store :=
  { rodataBound  := 1
    nextHeapPtr  := 1
    objs         := fun p =>
      if p = 0 then
        some { region := .rodata, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
               elems := cs.map ConstElem.toVal, alive := true }
      else none
    heapAllocs   := 0
    heapFrees    := 0
    rodataWrites := 0 }

/-- **Negative Control 2**: Initializing a `.rodata` array with `rc = 1` instead of `RC_IMMORTAL (-1)`
    causes a single `storeDrop` to write to `.rodata`, decrement `rc` to `0`, mark it dead, and
    attempt to `free()` static `.rodata` (`heapFrees = 1`, `rodataWrites = 1`)! -/
theorem neg_rodata_without_immortal_rc_freed_on_drop :
    let s0 := buggyRodataWithRcOne [.cInt 1, .cInt 2]
    let (s1, tr) := storeDrop s0 0
    tr = false ∧ s1.rodataWrites = 1 ∧ s1.heapFrees = 1 ∧
    (∃ o, s1.objs 0 = some o ∧ o.alive = false ∧ o.rc = RC_ZERO) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact ⟨{ region := .rodata, rc := RC_ZERO, hdrMeta := S1_ARR_META_FLAT_SCALAR,
           elems := [.vInt 1, .vInt 2], alive := false }, rfl, rfl, rfl⟩

/-- **Negative Control 3**: Initializing a `.rodata` array with `rc = RC_UNIQUE (1)` (or omitting
    the COW uniqueness guard) causes `storeCowWrite` to mutate `.rodata` in place
    (`rodataWrites = 1`, corrupting the shared static constant for all subsequent readers)! -/
theorem neg_rodata_without_immortal_rc_corrupted_by_cow_write :
    let s0 := buggyRodataWithRcOne [.cInt 1, .cInt 2]
    let res := storeCowWrite s0 0 [.vInt 99, .vInt 2]
    res.2.2 = false ∧ res.2.1 = 0 ∧ res.1.rodataWrites = 1 ∧
    res.1.objs 0 ≠ s0.objs 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro heq
  have h : (storeCowWrite (buggyRodataWithRcOne [.cInt 1, .cInt 2]) 0 [.vInt 99, .vInt 2]).1.objs 0 ≠
           (buggyRodataWithRcOne [.cInt 1, .cInt 2]).objs 0 := by decide
  exact h heq

/-- **Negative Control 4**: Promoting a dynamic (non-constant) array literal `[x]` to a single
    static `.rodata` array violates observational equivalence across distinct runtime values `x`! -/
theorem neg_dynamic_elem_cannot_be_single_rodata :
    ¬ (∃ roElems : List Val, ∀ x : Int, roElems = [.vInt x]) := by
  rintro ⟨roElems, hall⟩
  have h1 := hall 1
  have h2 := hall 2
  rw [h1] at h2
  cases h2

/-- **Negative Control 5**: Placing a reference-counted heap pointer (`vArr childPtr`) inside an
    immortal `.rodata` array (`rc = RC_IMMORTAL`) leaks the child heap object forever when all
    references to the parent are dropped (because `storeDrop` on the immortal parent is a no-op)! -/
theorem neg_heap_rc_child_in_immortal_rodata_leaks :
    let s0 : Store :=
      { rodataBound  := 1
        nextHeapPtr  := 2
        objs         := fun p =>
          if p = 0 then
            -- Immortal `.rodata` array holding a heap child pointer `vArr 1`!
            some { region := .rodata, rc := RC_IMMORTAL, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                   elems := [.vArr 1], alive := true }
          else if p = 1 then
            -- Heap child with `rc = 1` owned only by the `.rodata` array
            some { region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
                   elems := [.vInt 42], alive := true }
          else none
        heapAllocs   := 1
        heapFrees    := 0
        rodataWrites := 0 }
    let st0 : State := { store := s0, regs := [.vArr 0], trapped := false }
    let st1 := step (.dropReg 0) st0
    -- Register 0 is cleared (`vUnit`), `refCount` of heap child 1 is 0, yet heap child 1 is STILL ALIVE with `rc = 1` (leaked)!
    st1.regs = [.vUnit] ∧
    refCount st1.regs 1 = 0 ∧
    (∃ child, st1.store.objs 1 = some child ∧ child.alive = true ∧ child.rc = RC_UNIQUE) ∧
    st1.store.heapFrees = 0 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  exact ⟨{ region := .heap, rc := RC_UNIQUE, hdrMeta := S1_ARR_META_FLAT_SCALAR,
           elems := [.vInt 42], alive := true }, rfl, rfl, rfl⟩

/-! ============================================================================
    Part 7: Master Soundness Theorem, Kernel Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- **Master Soundness Theorem** for promoting immutable compile-time constant literal arrays
    to static `.rodata` with immortal `RC = -1`:
    1. Semantic observational equivalence (`StateObsEquiv`) between unoptimized heap allocation
       and `.rodata` promotion across arbitrary multi-step Perceus + COW programs.
    2. Full `PerceusStateInv` preservation on both unoptimized and promoted executions.
    3. Absolute `.rodata` immutability (`rodataWrites = 0` and bit-for-bit preserved `.rodata` slots).
    4. Strictly zero heap allocations for read-only promoted traces.
    5. Exact no-op `dup`/`drop` on immortal `.rodata` arrays. -/
theorem const_arr_rodata_immortal_master_soundness
    (table : List (List ConstElem)) (prog : List Op) (numRegs : Nat)
    (hregs : numRegs ≤ RC_MAX_HEAP) :
    let st0 : State :=
      { store   := Store.initWithRodata table
        regs    := List.replicate numRegs .vUnit
        trapped := false }
    let stHeap := exec prog st0
    let stRo   := exec (promoteProg table prog) st0
    StateObsEquiv stHeap stRo ∧
    PerceusStateInv stHeap ∧
    PerceusStateInv stRo ∧
    stRo.store.rodataWrites = 0 ∧
    (∀ p, p < st0.store.rodataBound → stRo.store.objs p = st0.store.objs p) ∧
    ((∀ op ∈ promoteProg table prog, op.isReadOnly = true) → stRo.store.heapAllocs = 0) := by
  intro st0 stHeap stRo
  have hinv0 : PerceusStateInv st0 := initState_PerceusStateInv table numRegs hregs
  have heq0 : StateObsEquiv st0 st0 := stateObsEquiv_refl hinv0
  have htable : st0.store.rodataBound = table.length ∧
      ∀ i cs, table[i]? = some cs → st0.store.objs i = some (mkRodataObj cs) := by
    refine ⟨rfl, fun i cs hi => ?_⟩
    simp [st0, Store.initWithRodata, hi]
  have ⟨heq, hinvH, hinvR, hrw⟩ := promoteProg_sound table prog st0 st0 hinv0 hinv0 heq0 htable
  have ⟨_, himm, _, _⟩ := exec_preserves_PerceusStateInv (ops := promoteProg table prog) hinv0
  refine ⟨heq, hinvH, hinvR, hrw, himm, fun hro => ?_⟩
  exact exec_readOnly_zero_heap_alloc hro

/-! ### Executable Kernel-Checked End-to-End Witnesses (via `rfl` / `decide`, zero `native_decide`) -/

/-- Witness 1: Read-only constant array program (`mkArrLit` + `dupInto` + `arrLen` + `arrGet` + `dropReg` x2)
    executes with 0 heap allocations and 0 heap frees after `.rodata` promotion, vs. 1 heap alloc + 1 heap free unoptimized,
    producing identical scalar outputs (`len = 3`, `arr[1] = 20`). -/
theorem witness_readonly_zero_alloc_and_exact_results :
    let table : List (List ConstElem) := [[.cInt 10, .cInt 20, .cInt 30]]
    let prog : List Op :=
      [ .mkArrLit 0 [.cInt 10, .cInt 20, .cInt 30]
      , .dupInto 1 0
      , .arrLen 2 1
      , .arrGet 3 0 1
      , .dropReg 1
      , .dropReg 0
      ]
    let st0 : State :=
      { store := Store.initWithRodata table, regs := List.replicate 4 .vUnit, trapped := false }
    let stH := exec prog st0
    let stR := exec (promoteProg table prog) st0
    stH.trapped = false ∧ stR.trapped = false ∧
    stH.regs = [.vUnit, .vUnit, .vInt 3, .vInt 20] ∧
    stR.regs = [.vUnit, .vUnit, .vInt 3, .vInt 20] ∧
    stH.store.heapAllocs = 1 ∧ stH.store.heapFrees = 1 ∧
    stR.store.heapAllocs = 0 ∧ stR.store.heapFrees = 0 ∧
    stR.store.rodataWrites = 0 := by
  decide

/-- Witness 2: COW mutation (`arrSet`) on a promoted `.rodata` array safely clones to heap
    without writing to `.rodata`, leaving `.rodata` slot 0 intact (`[10, 20]`) while producing
    `[99, 20]` in the result register, identical to the unoptimized heap execution. -/
theorem witness_cow_set_on_promoted_rodata_safe :
    let table : List (List ConstElem) := [[.cInt 10, .cInt 20]]
    let prog : List Op :=
      [ .mkArrLit 0 [.cInt 10, .cInt 20]
      , .movConst 1 (.cInt 99)
      , .arrSet 0 0 0 1
      , .arrGet 2 0 0
      , .arrGet 3 0 1
      , .dropReg 0
      ]
    let st0 : State :=
      { store := Store.initWithRodata table, regs := List.replicate 4 .vUnit, trapped := false }
    let stH := exec prog st0
    let stR := exec (promoteProg table prog) st0
    stH.trapped = false ∧ stR.trapped = false ∧
    stH.regs = [.vUnit, .vInt 99, .vInt 99, .vInt 20] ∧
    stR.regs = [.vUnit, .vInt 99, .vInt 99, .vInt 20] ∧
    stR.store.rodataWrites = 0 ∧
    stR.store.objs 0 = some (mkRodataObj [.cInt 10, .cInt 20]) := by
  decide

end ZedVerify.ConstArrRodataImmortalSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.storeDup_immortal_noop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.storeDup_immortal_noop

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.storeDrop_immortal_noop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.storeDrop_immortal_noop

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.loadRodataArr_zero_heap_alloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.loadRodataArr_zero_heap_alloc

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.storeCowWrite_immortal_clones_to_heap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.storeCowWrite_immortal_clones_to_heap

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.step_rodata_immutable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.step_rodata_immutable

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.step_preserves_PerceusStateInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.step_preserves_PerceusStateInv

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.exec_preserves_PerceusStateInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.exec_preserves_PerceusStateInv

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.zero_heap_leak_when_regs_cleared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.zero_heap_leak_when_regs_cleared

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.mkArrLit_vs_loadRodataArr_bisim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.mkArrLit_vs_loadRodataArr_bisim

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.step_preserves_StateObsEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.step_preserves_StateObsEquiv

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.promoteProg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.promoteProg_sound

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.const_arr_rodata_immortal_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.const_arr_rodata_immortal_master_soundness

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.neg_unguarded_dup_corrupts_rodata_and_wraps_to_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.neg_unguarded_dup_corrupts_rodata_and_wraps_to_zero

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.neg_rodata_without_immortal_rc_freed_on_drop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.neg_rodata_without_immortal_rc_freed_on_drop

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.neg_rodata_without_immortal_rc_corrupted_by_cow_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.neg_rodata_without_immortal_rc_corrupted_by_cow_write

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.neg_dynamic_elem_cannot_be_single_rodata' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.neg_dynamic_elem_cannot_be_single_rodata

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.neg_heap_rc_child_in_immortal_rodata_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.neg_heap_rc_child_in_immortal_rodata_leaks

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.witness_readonly_zero_alloc_and_exact_results' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.witness_readonly_zero_alloc_and_exact_results

/--
info: 'ZedVerify.ConstArrRodataImmortalSound.witness_cow_set_on_promoted_rodata_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstArrRodataImmortalSound.witness_cow_set_on_promoted_rodata_safe
