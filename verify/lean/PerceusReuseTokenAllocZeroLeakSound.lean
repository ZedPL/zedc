/-
  Perceus Reuse-Token In-Place Update & Drop-Specialization Zero-Leak Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/PerceusReuseTokenAllocZeroLeakSound.lean

  Zero-trust Lean 4.36 formalization proving that Perceus reuse tokens
  (`rc == 1` in-place overwrite vs `rc > 1` allocate-and-decrement) combined
  with Perceus drop-specialization and constructor/record field-write
  specialization preserve:
    1. Exact reference-count conservation (`c.rc = totalRefs h roots a ≥ 1` for
       every live cell, `totalRefs h roots a = 0` for every free/token slot).
    2. Zero dangling pointers and zero lingering reuse tokens across arbitrary
       constructor/record rebuild sequences.
    3. Acyclicity (via ghost topological rank witness preserved under both
       fresh allocation and `rc == 1` in-place overwrite) and therefore exact
       zero-leak deallocation (`∀ a, h.slots a = .free`) when all roots are
       dropped.
    4. Exact deep heap denotation equivalence (`DenVal`) between Perceus
       reuse-token + drop-specialized execution and pure reference
       dup + drop + fresh-allocate execution across arbitrary rebuild sequences.
    5. O(1) zero-allocation in-place reuse when `rc == 1` with compatible
       layout, alias preservation when `rc > 1`, selective field-write
       specialization equivalence, and four negative-control counterexamples.
-/

namespace ZedVerify.PerceusReuseTokenAllocZeroLeakSound

/-! ## Section 1: Addresses, Layouts, Values, Cells, Slots & Heap State -/

abbrev Addr := Nat
abbrev Tag := Nat

structure Layout where
  arity : Nat
  align : Nat
  deriving DecidableEq

def layoutCompat (src dst : Layout) : Bool :=
  decide (src.arity = dst.arity ∧ src.align = dst.align)

inductive Val where
  | imm (n : Nat)
  | ptr (a : Addr)
  deriving DecidableEq

structure Cell where
  tag : Tag
  layout : Layout
  fields : List Val
  rc : Nat
  deriving DecidableEq

inductive Slot where
  | free
  | live (c : Cell)
  | token (layout : Layout) (staleTag : Tag) (staleFields : List Val)
  deriving DecidableEq

inductive ReuseToken where
  | none
  | slot (addr : Addr) (layout : Layout)
  deriving DecidableEq

structure Heap where
  slots : Addr → Slot
  nextAddr : Addr

def Heap.empty : Heap :=
  { slots := fun _ => .free, nextAddr := 0 }

def Heap.set (h : Heap) (a : Addr) (s : Slot) : Heap :=
  { h with slots := fun b => if b = a then s else h.slots b }

def Heap.alloc (h : Heap) (tag : Tag) (lay : Layout) (fields : List Val) : Addr × Heap :=
  let a := h.nextAddr
  let c : Cell := { tag := tag, layout := lay, fields := fields, rc := 1 }
  (a, { slots := fun b => if b = a then .live c else h.slots b, nextAddr := a + 1 })

def Heap.incAddr (h : Heap) (a : Addr) : Heap :=
  match h.slots a with
  | .live c => h.set a (.live { c with rc := c.rc + 1 })
  | _ => h

def Heap.incVal (h : Heap) : Val → Heap
  | .imm _ => h
  | .ptr a => h.incAddr a

def Heap.incList (h : Heap) : List Val → Heap
  | [] => h
  | v :: vs => (h.incVal v).incList vs

@[simp] theorem Heap.set_same (h : Heap) (a : Addr) (s : Slot) :
    (h.set a s).slots a = s := by
  simp [Heap.set]

@[simp] theorem Heap.set_other (h : Heap) (a b : Addr) (s : Slot) (hne : b ≠ a) :
    (h.set a s).slots b = h.slots b := by
  simp [Heap.set, hne]

@[simp] theorem Heap.set_nextAddr (h : Heap) (a : Addr) (s : Slot) :
    (h.set a s).nextAddr = h.nextAddr := rfl

@[simp] theorem Heap.incAddr_nextAddr (h : Heap) (a : Addr) :
    (h.incAddr a).nextAddr = h.nextAddr := by
  unfold Heap.incAddr
  cases h.slots a <;> rfl

@[simp] theorem Heap.incVal_nextAddr (h : Heap) (v : Val) :
    (h.incVal v).nextAddr = h.nextAddr := by
  cases v <;> simp [Heap.incVal]

@[simp] theorem Heap.incList_nextAddr (h : Heap) (vs : List Val) :
    (h.incList vs).nextAddr = h.nextAddr := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => simp [Heap.incList, ih]

/-! ## Section 2: Reference-Count Accounting, Acyclicity & Well-Formedness -/

def valRef (a : Addr) : Val → Nat
  | .imm _ => 0
  | .ptr b => if b = a then 1 else 0

def ptrCount (a : Addr) : List Val → Nat
  | [] => 0
  | v :: vs => valRef a v + ptrCount a vs

@[simp] theorem ptrCount_nil (a : Addr) : ptrCount a [] = 0 := rfl

@[simp] theorem ptrCount_cons (a : Addr) (v : Val) (vs : List Val) :
    ptrCount a (v :: vs) = valRef a v + ptrCount a vs := rfl

theorem ptrCount_append (a : Addr) (xs ys : List Val) :
    ptrCount a (xs ++ ys) = ptrCount a xs + ptrCount a ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ptrCount_cons, ih, Nat.add_assoc]

theorem ptrCount_reverse (a : Addr) (xs : List Val) :
    ptrCount a xs.reverse = ptrCount a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, ptrCount_append, ih, Nat.add_comm]

theorem ptrCount_map_imm (a : Addr) (ns : List Nat) :
    ptrCount a (ns.map Val.imm) = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [valRef, ih]

theorem ptrCount_pos_iff_mem (a : Addr) (vs : List Val) :
    0 < ptrCount a vs ↔ Val.ptr a ∈ vs := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    cases v with
    | imm n =>
      simp [valRef, ih]
    | ptr b =>
      by_cases hba : b = a
      · subst hba
        simp only [ptrCount_cons, valRef, ite_true, List.mem_cons, true_or, iff_true]
        omega
      · simp only [ptrCount_cons, valRef, hba, ite_false, Nat.zero_add, List.mem_cons]
        constructor
        · intro h
          exact Or.inr (ih.1 h)
        · intro h
          cases h with
          | inl heq =>
            injection heq with heq'
            exact absurd heq'.symm hba
          | inr hmem => exact ih.2 hmem

theorem ptrCount_eq_zero_iff_not_mem (a : Addr) (vs : List Val) :
    ptrCount a vs = 0 ↔ Val.ptr a ∉ vs := by
  constructor
  · intro h hmem
    have hpos := (ptrCount_pos_iff_mem a vs).2 hmem
    omega
  · intro hnot
    cases h : ptrCount a vs with
    | zero => rfl
    | succ k =>
      have hmem := (ptrCount_pos_iff_mem a vs).1 (by omega)
      exact absurd hmem hnot

def slotRefsTo (s : Slot) (a : Addr) : Nat :=
  match s with
  | .live c => ptrCount a c.fields
  | _ => 0

def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

theorem sumUpTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumUpTo f n = sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_pos_iff {f : Nat → Nat} {n : Nat} :
    0 < sumUpTo f n ↔ ∃ i < n, 0 < f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo]
    constructor
    · intro h
      by_cases hfk : 0 < f k
      · exact ⟨k, Nat.lt_succ_self k, hfk⟩
      · have h1 : 0 < sumUpTo f k := by omega
        rcases ih.1 h1 with ⟨i, hik, hfi⟩
        exact ⟨i, Nat.lt_succ_of_lt hik, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      by_cases hik : i < k
      · have h1 : 0 < sumUpTo f k := ih.2 ⟨i, hik, hfi⟩
        omega
      · have heq : i = k := by omega
        subst heq
        omega

theorem sumUpTo_update (f : Nat → Nat) (n k v : Nat) (hk : k < n) :
    sumUpTo (fun i => if i = k then v else f i) n + f k = sumUpTo f n + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumUpTo]
    by_cases hkm : k = m
    · subst hkm
      have hcongr : sumUpTo (fun i => if i = k then v else f i) k = sumUpTo f k :=
        sumUpTo_congr (fun i hi => by simp [Nat.ne_of_lt hi])
      simp only [ite_true, hcongr]
      omega
    · have hklt : k < m := by omega
      have hih := ih hklt
      have hne : m ≠ k := fun h => hkm h.symm
      simp only [hne, ite_false]
      omega

def heapRefs (h : Heap) (a : Addr) : Nat :=
  sumUpTo (fun b => slotRefsTo (h.slots b) a) h.nextAddr

def totalRefs (h : Heap) (roots : List Val) (a : Addr) : Nat :=
  ptrCount a roots + heapRefs h a

theorem heapRefs_set (h : Heap) (k : Addr) (s : Slot) (a : Addr) (hk : k < h.nextAddr) :
    heapRefs (h.set k s) a + slotRefsTo (h.slots k) a = heapRefs h a + slotRefsTo s a := by
  unfold heapRefs
  simp only [Heap.set_nextAddr]
  have h1 : sumUpTo (fun b => slotRefsTo ((h.set k s).slots b) a) h.nextAddr =
      sumUpTo (fun b => if b = k then slotRefsTo s a else slotRefsTo (h.slots b) a) h.nextAddr := by
    apply sumUpTo_congr
    intro i _
    by_cases hik : i = k
    · subst hik; simp [Heap.set]
    · simp [Heap.set, hik]
  rw [h1]
  exact sumUpTo_update (fun b => slotRefsTo (h.slots b) a) h.nextAddr k (slotRefsTo s a) hk

/-- Ghost topological rank witness for heap acyclicity. -/
def ValidRank (h : Heap) (rank : Addr → Nat) : Prop :=
  ∀ b c p, h.slots b = .live c → Val.ptr p ∈ c.fields → rank p < rank b

def Acyclic (h : Heap) : Prop :=
  ∃ rank : Addr → Nat, ValidRank h rank

def maxRankList (rank : Addr → Nat) : List Val → Nat
  | [] => 0
  | .imm _ :: vs => maxRankList rank vs
  | .ptr a :: vs => max (rank a) (maxRankList rank vs)

theorem rank_le_maxRankList (rank : Addr → Nat) (vs : List Val) (a : Addr)
    (hmem : Val.ptr a ∈ vs) : rank a ≤ maxRankList rank vs := by
  induction vs with
  | nil => cases hmem
  | cons v vs ih =>
    cases hmem with
    | head =>
      simp only [maxRankList]
      exact Nat.le_max_left _ _
    | tail _ htl =>
      cases v with
      | imm _ => exact ih htl
      | ptr b =>
        simp only [maxRankList]
        exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Core heap well-formedness invariant (no active reuse tokens). -/
structure WellFormed (h : Heap) (roots : List Val) : Prop where
  frontier : ∀ a, h.nextAddr ≤ a → h.slots a = .free
  noTokens : ∀ a l t fs, h.slots a ≠ .token l t fs
  arityOk  : ∀ a c, h.slots a = .live c → c.fields.length = c.layout.arity
  rcLive   : ∀ a c, h.slots a = .live c → c.rc = totalRefs h roots a ∧ 1 ≤ c.rc
  rcFree   : ∀ a, h.slots a = .free → totalRefs h roots a = 0
  acyclic  : Acyclic h

/-- Intermediate well-formedness invariant while at most one reuse token `tok` is live. -/
structure WellFormedTok (h : Heap) (roots : List Val) (tok : ReuseToken) : Prop where
  frontier  : ∀ a, h.nextAddr ≤ a → h.slots a = .free
  tokOk     : ∀ a l t fs, h.slots a = .token l t fs → tok = .slot a l
  tokSlot   : ∀ a l, tok = .slot a l → a < h.nextAddr ∧ ∃ t fs, h.slots a = .token l t fs
  arityOk   : ∀ a c, h.slots a = .live c → c.fields.length = c.layout.arity
  rcLive    : ∀ a c, h.slots a = .live c → c.rc = totalRefs h roots a ∧ 1 ≤ c.rc
  rcNonLive : ∀ a, (∀ c, h.slots a ≠ .live c) → totalRefs h roots a = 0
  acyclic   : Acyclic h

theorem wellFormed_empty : WellFormed Heap.empty [] :=
  { frontier := fun _ _ => rfl
    noTokens := fun _ _ _ _ h => by cases h
    arityOk := fun _ _ h => by cases h
    rcLive := fun _ _ h => by cases h
    rcFree := fun _ _ => by simp [totalRefs, heapRefs, Heap.empty, sumUpTo]
    acyclic := ⟨fun _ => 0, fun _ _ _ h => by cases h⟩ }

theorem wellFormed_to_tokNone {h : Heap} {roots : List Val} (hwf : WellFormed h roots) :
    WellFormedTok h roots .none :=
  { frontier := hwf.frontier
    tokOk := fun a l t fs htok => absurd htok (hwf.noTokens a l t fs)
    tokSlot := fun _ _ h => by cases h
    arityOk := hwf.arityOk
    rcLive := hwf.rcLive
    rcNonLive := fun a hnl => by
      cases hs : h.slots a with
      | free => exact hwf.rcFree a hs
      | live c => exact absurd hs (hnl c)
      | token l t fs => exact absurd hs (hwf.noTokens a l t fs)
    acyclic := hwf.acyclic }

theorem wellFormedTok_none_to_wf {h : Heap} {roots : List Val}
    (hwf : WellFormedTok h roots .none) : WellFormed h roots :=
  { frontier := hwf.frontier
    noTokens := fun a l t fs htok => by
      have h := hwf.tokOk a l t fs htok
      cases h
    arityOk := hwf.arityOk
    rcLive := hwf.rcLive
    rcFree := fun a hfree => hwf.rcNonLive a (fun c hc => by rw [hfree] at hc; cases hc)
    acyclic := hwf.acyclic }

theorem live_lt_nextAddr {h : Heap} {roots : List Val}
    (hwf : WellFormed h roots) {a : Addr} {c : Cell} (hs : h.slots a = .live c) :
    a < h.nextAddr :=
  match Nat.lt_or_ge a h.nextAddr with
  | Or.inl hlt => hlt
  | Or.inr hge => by
    have hfree := hwf.frontier a hge
    rw [hfree] at hs
    cases hs

theorem live_lt_nextAddr_tok {h : Heap} {roots : List Val} {tok : ReuseToken}
    (hwf : WellFormedTok h roots tok) {a : Addr} {c : Cell} (hs : h.slots a = .live c) :
    a < h.nextAddr :=
  match Nat.lt_or_ge a h.nextAddr with
  | Or.inl hlt => hlt
  | Or.inr hge => by
    have hfree := hwf.frontier a hge
    rw [hfree] at hs
    cases hs

theorem wellFormedTok_roots_perm {h : Heap} {r1 r2 : List Val} {tok : ReuseToken}
    (hwf : WellFormedTok h r1 tok) (hcnt : ∀ a, ptrCount a r1 = ptrCount a r2) :
    WellFormedTok h r2 tok :=
  { frontier := hwf.frontier
    tokOk := hwf.tokOk
    tokSlot := hwf.tokSlot
    arityOk := hwf.arityOk
    rcLive := fun a c hs => by
      have ⟨h1, h2⟩ := hwf.rcLive a c hs
      simp only [totalRefs, ← hcnt a]
      exact ⟨h1, h2⟩
    rcNonLive := fun a hnl => by
      simp only [totalRefs, ← hcnt a]
      exact hwf.rcNonLive a hnl
    acyclic := hwf.acyclic }

theorem wellFormed_roots_perm {h : Heap} {r1 r2 : List Val}
    (hwf : WellFormed h r1) (hcnt : ∀ a, ptrCount a r1 = ptrCount a r2) :
    WellFormed h r2 :=
  wellFormedTok_none_to_wf (wellFormedTok_roots_perm (wellFormed_to_tokNone hwf) hcnt)

/-- Zero dangling pointers: every root pointer and every child pointer of a live cell
    points to a live cell. -/
theorem zero_dangling_roots {h : Heap} {roots : List Val} (hwf : WellFormed h roots)
    {a : Addr} (hmem : Val.ptr a ∈ roots) :
    ∃ c, h.slots a = .live c := by
  cases hs : h.slots a with
  | live c => exact ⟨c, rfl⟩
  | free =>
    have hz := hwf.rcFree a hs
    have hpos : 0 < ptrCount a roots := (ptrCount_pos_iff_mem a roots).2 hmem
    simp [totalRefs] at hz
    omega
  | token l t fs => exact absurd hs (hwf.noTokens a l t fs)

theorem zero_dangling_fields {h : Heap} {roots : List Val} (hwf : WellFormed h roots)
    {b a : Addr} {cb : Cell} (hsb : h.slots b = .live cb) (hmem : Val.ptr a ∈ cb.fields) :
    ∃ ca, h.slots a = .live ca := by
  cases hsa : h.slots a with
  | live ca => exact ⟨ca, rfl⟩
  | free =>
    have hz := hwf.rcFree a hsa
    have hblt : b < h.nextAddr := live_lt_nextAddr hwf hsb
    have hpos : 0 < ptrCount a cb.fields := (ptrCount_pos_iff_mem a cb.fields).2 hmem
    have hhref : 0 < heapRefs h a :=
      sumUpTo_pos_iff.2 ⟨b, hblt, by simp [slotRefsTo, hsb, hpos]⟩
    simp [totalRefs] at hz
    omega
  | token l t fs => exact absurd hsa (hwf.noTokens a l t fs)

theorem heapRefs_eq_zero_no_incoming {h : Heap} {roots : List Val} {tok : ReuseToken}
    (hwf : WellFormedTok h roots tok) {a : Addr} (hz : heapRefs h a = 0) :
    ∀ b c, h.slots b = .live c → Val.ptr a ∉ c.fields := by
  intro b c hsb hmem
  have hblt : b < h.nextAddr := live_lt_nextAddr_tok hwf hsb
  have hpos : 0 < ptrCount a c.fields := (ptrCount_pos_iff_mem a c.fields).2 hmem
  have hhref : 0 < heapRefs h a :=
    sumUpTo_pos_iff.2 ⟨b, hblt, by simp [slotRefsTo, hsb, hpos]⟩
  omega

/-- Auxiliary lemma: in any finite range `[0, n)`, if there is a live cell,
    there is a live cell of maximum rank. -/
theorem exists_max_rank_live (h : Heap) (rank : Addr → Nat) (n : Nat) :
    (∃ a < n, ∃ c, h.slots a = .live c) →
    ∃ a < n, (∃ c, h.slots a = .live c) ∧
      ∀ b < n, (∃ cb, h.slots b = .live cb) → rank b ≤ rank a := by
  induction n with
  | zero =>
    rintro ⟨a, ha, _⟩
    omega
  | succ k ih =>
    rintro ⟨a, ha, ca, hsa⟩
    by_cases hexk : ∃ x < k, ∃ cx, h.slots x = .live cx
    · rcases ih hexk with ⟨m, hmk, hmLive, hmMax⟩
      cases hsk : h.slots k with
      | live ck =>
        by_cases hle : rank m ≤ rank k
        · refine ⟨k, Nat.lt_succ_self k, ⟨ck, hsk⟩, ?_⟩
          intro b hb hbLive
          by_cases hbk : b < k
          · exact Nat.le_trans (hmMax b hbk hbLive) hle
          · have heq : b = k := by omega
            subst heq; exact Nat.le_refl _
        · refine ⟨m, Nat.lt_succ_of_lt hmk, hmLive, ?_⟩
          intro b hb hbLive
          by_cases hbk : b < k
          · exact hmMax b hbk hbLive
          · have heq : b = k := by omega
            subst heq; omega
      | free =>
        refine ⟨m, Nat.lt_succ_of_lt hmk, hmLive, ?_⟩
        intro b hb hbLive
        by_cases hbk : b < k
        · exact hmMax b hbk hbLive
        · have heq : b = k := by omega
          subst heq
          rcases hbLive with ⟨cb, hcb⟩
          rw [hsk] at hcb; cases hcb
      | token l t fs =>
        refine ⟨m, Nat.lt_succ_of_lt hmk, hmLive, ?_⟩
        intro b hb hbLive
        by_cases hbk : b < k
        · exact hmMax b hbk hbLive
        · have heq : b = k := by omega
          subst heq
          rcases hbLive with ⟨cb, hcb⟩
          rw [hsk] at hcb; cases hcb
    · have hak : a = k := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with
        | inl hlt => exact absurd ⟨a, hlt, ca, hsa⟩ hexk
        | inr heq => exact heq
      subst hak
      refine ⟨a, Nat.lt_succ_self a, ⟨ca, hsa⟩, ?_⟩
      intro b hb hbLive
      by_cases hba : b < a
      · exact absurd ⟨b, hba, hbLive⟩ hexk
      · have heq : b = a := by omega
        subst heq; exact Nat.le_refl _

/-- Theorem (Zero Leaks): When all roots are empty, an acyclic RC-balanced heap
    has zero live cells and zero tokens — every single slot is `.free`. -/
theorem zero_leaks_when_roots_empty {h : Heap} (hwf : WellFormed h []) :
    ∀ a, h.slots a = .free := by
  intro a
  cases hs : h.slots a with
  | free => rfl
  | token l t fs => exact absurd hs (hwf.noTokens a l t fs)
  | live ca =>
    exfalso
    rcases hwf.acyclic with ⟨rank, hrank⟩
    have halt : a < h.nextAddr := live_lt_nextAddr hwf hs
    rcases exists_max_rank_live h rank h.nextAddr ⟨a, halt, ca, hs⟩ with
      ⟨m, hmlt, ⟨cm, hsm⟩, hmMax⟩
    have ⟨hrcEq, hrcPos⟩ := hwf.rcLive m cm hsm
    have hhrefPos : 0 < heapRefs h m := by
      simp [totalRefs] at hrcEq
      omega
    rcases sumUpTo_pos_iff.1 hhrefPos with ⟨b, hblt, hpos⟩
    cases hsb : h.slots b with
    | free => simp [slotRefsTo, hsb] at hpos
    | token l t fs => simp [slotRefsTo, hsb] at hpos
    | live cb =>
      simp [slotRefsTo, hsb] at hpos
      have hmem : Val.ptr m ∈ cb.fields := (ptrCount_pos_iff_mem m cb.fields).1 hpos
      have hlt : rank m < rank b := hrank b cb m hsb hmem
      have hle : rank b ≤ rank m := hmMax b hblt ⟨cb, hsb⟩
      omega

/-! ## Section 3: Deep Heap Denotation & Frame Invariance -/

inductive DenVal where
  | imm (n : Nat)
  | node (tag : Tag) (lay : Layout) (children : List DenVal)
  | dangling
  | fuelOut

def denote : Nat → Heap → Val → DenVal
  | _, _, .imm n => .imm n
  | 0, _, .ptr _ => .fuelOut
  | fuel + 1, h, .ptr a =>
      match h.slots a with
      | .live c => .node c.tag c.layout (c.fields.map (denote fuel h))
      | _ => .dangling

def DenVal.noDangling : DenVal → Prop
  | .imm _ => True
  | .fuelOut => True
  | .dangling => False
  | .node _ _ cs => ∀ d ∈ cs, DenVal.noDangling d

theorem denote_noDangling {h : Heap} {roots : List Val} (hwf : WellFormed h roots)
    (fuel : Nat) :
    ∀ v, (∀ a, v = .ptr a → ∃ c, h.slots a = .live c) →
      DenVal.noDangling (denote fuel h v) := by
  induction fuel with
  | zero =>
    intro v _
    cases v <;> simp [denote, DenVal.noDangling]
  | succ k ih =>
    intro v hv
    cases v with
    | imm n => simp [denote, DenVal.noDangling]
    | ptr a =>
      rcases hv a rfl with ⟨c, hsc⟩
      simp only [denote, hsc, DenVal.noDangling, List.mem_map]
      rintro d ⟨u, hu, rfl⟩
      apply ih u
      intro p hp
      subst hp
      exact zero_dangling_fields hwf hsc hu

theorem denote_root_noDangling {h : Heap} {roots : List Val} (hwf : WellFormed h roots)
    (fuel : Nat) {v : Val} (hmem : v ∈ roots) :
    DenVal.noDangling (denote fuel h v) := by
  apply denote_noDangling hwf fuel v
  intro a ha
  subst ha
  exact zero_dangling_roots hwf hmem

/-- Two heaps that agree on all slots modulo reference counts produce identical denotations. -/
def SameContent (h1 h2 : Heap) : Prop :=
  ∀ a, match h1.slots a, h2.slots a with
    | .live c1, .live c2 => c1.tag = c2.tag ∧ c1.layout = c2.layout ∧ c1.fields = c2.fields
    | s1, s2 => s1 = s2

theorem sameContent_refl (h : Heap) : SameContent h h := by
  intro a
  cases h.slots a <;> simp

theorem sameContent_trans {h1 h2 h3 : Heap} (h12 : SameContent h1 h2) (h23 : SameContent h2 h3) :
    SameContent h1 h3 := by
  intro a
  have s1 := h12 a
  have s2 := h23 a
  cases hs1 : h1.slots a <;> cases hs2 : h2.slots a <;> cases hs3 : h3.slots a <;>
    simp [hs1, hs2, hs3] at s1 s2 ⊢
  · exact ⟨s1.1.trans s2.1, s1.2.1.trans s2.2.1, s1.2.2.trans s2.2.2⟩
  · exact ⟨s1.1.trans s2.1, s1.2.1.trans s2.2.1, s1.2.2.trans s2.2.2⟩

theorem denote_sameContent {h1 h2 : Heap} (hEq : SameContent h1 h2) (fuel : Nat) :
    ∀ v, denote fuel h1 v = denote fuel h2 v := by
  induction fuel with
  | zero =>
    intro v; cases v <;> rfl
  | succ k ih =>
    intro v
    cases v with
    | imm n => rfl
    | ptr a =>
      have ha := hEq a
      cases hs1 : h1.slots a <;> cases hs2 : h2.slots a <;>
        simp [hs1, hs2] at ha <;> simp [denote, hs1, hs2]
      rcases ha with ⟨ht, hl, hf⟩
      refine ⟨ht, hl, ?_⟩
      rw [hf]
      exact List.map_congr_left (fun u _ => ih u)

/-- Frame lemma: modifying a single address `a` that has no incoming pointers from any
    live cell in `h1` preserves `denote` for every value `v ≠ .ptr a`. -/
theorem denote_frame_single {h1 h2 : Heap} {a : Addr}
    (hOther : ∀ b, b ≠ a → h2.slots b = h1.slots b)
    (hNoIn : ∀ b c, h1.slots b = .live c → Val.ptr a ∉ c.fields)
    (fuel : Nat) :
    ∀ v, v ≠ Val.ptr a → denote fuel h2 v = denote fuel h1 v := by
  induction fuel with
  | zero =>
    intro v _; cases v <;> rfl
  | succ k ih =>
    intro v hne
    cases v with
    | imm n => rfl
    | ptr b =>
      have hba : b ≠ a := fun h => hne (by rw [h])
      have hsb := hOther b hba
      simp only [denote, hsb]
      cases hs1 : h1.slots b with
      | free => rfl
      | token _ _ _ => rfl
      | live c =>
        simp only []
        congr 1
        apply List.map_congr_left
        intro u hu
        apply ih u
        intro hua
        subst hua
        exact hNoIn b c hs1 hu

/-! ## Section 4: Reference-Count Increment (`incList`) & Total Fuel-Free Recursive Drop (`dropList`) -/

theorem incVal_preserves_wfTok {h : Heap} {roots : List Val} {tok : ReuseToken}
    (hwf : WellFormedTok h roots tok) (v : Val)
    (hLive : ∀ a, v = .ptr a → ∃ c, h.slots a = .live c) :
    WellFormedTok (h.incVal v) (v :: roots) tok ∧ SameContent h (h.incVal v) := by
  cases v with
  | imm n =>
    refine ⟨?_, sameContent_refl h⟩
    exact wellFormedTok_roots_perm hwf (fun a => by simp [valRef])
  | ptr a =>
    rcases hLive a rfl with ⟨ca, hsca⟩
    have halt : a < h.nextAddr := live_lt_nextAddr_tok hwf hsca
    have hSame : SameContent h (h.incVal (.ptr a)) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simp [Heap.incVal, Heap.incAddr, hsca]
      · simp [Heap.incVal, Heap.incAddr, hsca, hba]
        cases h.slots b <;> simp
    have hHeapRefs : ∀ x, heapRefs (h.incVal (.ptr a)) x = heapRefs h x := by
      intro x
      simp only [Heap.incVal, Heap.incAddr, hsca]
      have hup := heapRefs_set h a (.live { ca with rc := ca.rc + 1 }) x halt
      simp only [slotRefsTo, hsca] at hup
      omega
    refine ⟨?_, hSame⟩
    refine
      { frontier := fun b hge => by
          simp only [Heap.incVal_nextAddr] at hge
          have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
          simp [Heap.incVal, Heap.incAddr, hsca, hne, hwf.frontier b hge]
        tokOk := fun b l t fs htok => by
          by_cases hba : b = a
          · subst hba; simp [Heap.incVal, Heap.incAddr, hsca] at htok
          · simp [Heap.incVal, Heap.incAddr, hsca, hba] at htok
            exact hwf.tokOk b l t fs htok
        tokSlot := fun b l htok => by
          rcases hwf.tokSlot b l htok with ⟨hlt, t, fs, hs⟩
          have hba : b ≠ a := by
            intro heq; subst heq; rw [hsca] at hs; cases hs
          exact ⟨by simp [hlt], t, fs, by simp [Heap.incVal, Heap.incAddr, hsca, hba, hs]⟩
        arityOk := fun b cb hsb => by
          by_cases hba : b = a
          · subst hba
            simp [Heap.incVal, Heap.incAddr, hsca] at hsb
            subst hsb
            exact hwf.arityOk b ca hsca
          · simp [Heap.incVal, Heap.incAddr, hsca, hba] at hsb
            exact hwf.arityOk b cb hsb
        rcLive := fun b cb hsb => by
          have href := hHeapRefs b
          by_cases hba : b = a
          · subst hba
            simp [Heap.incVal, Heap.incAddr, hsca] at hsb
            subst hsb
            have ⟨h1, h2⟩ := hwf.rcLive b ca hsca
            simp only [totalRefs, ptrCount_cons, valRef, ite_true, href]
            simp only [totalRefs] at h1
            omega
          · simp [Heap.incVal, Heap.incAddr, hsca, hba] at hsb
            have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
            have hab : a ≠ b := fun heq => hba heq.symm
            simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add, href]
            exact ⟨h1, h2⟩
        rcNonLive := fun b hnl => by
          have hba : b ≠ a := by
            intro heq; subst heq
            exact hnl { ca with rc := ca.rc + 1 } (by simp [Heap.incVal, Heap.incAddr, hsca])
          have hnl' : ∀ c, h.slots b ≠ .live c := fun c hc =>
            hnl c (by simp [Heap.incVal, Heap.incAddr, hsca, hba, hc])
          have hz := hwf.rcNonLive b hnl'
          have hab : a ≠ b := fun heq => hba heq.symm
          have href := hHeapRefs b
          simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add, href]
          exact hz
        acyclic := by
          rcases hwf.acyclic with ⟨rank, hrank⟩
          refine ⟨rank, fun b cb p hsb hmem => ?_⟩
          by_cases hba : b = a
          · subst hba
            simp [Heap.incVal, Heap.incAddr, hsca] at hsb
            subst hsb
            exact hrank b ca p hsca hmem
          · simp [Heap.incVal, Heap.incAddr, hsca, hba] at hsb
            exact hrank b cb p hsb hmem }

theorem incList_preserves_wfTok {h : Heap} {roots : List Val} {tok : ReuseToken}
    (hwf : WellFormedTok h roots tok) (vs : List Val)
    (hLive : ∀ v ∈ vs, ∀ a, v = .ptr a → ∃ c, h.slots a = .live c) :
    WellFormedTok (h.incList vs) (vs ++ roots) tok ∧ SameContent h (h.incList vs) := by
  induction vs generalizing h roots with
  | nil =>
    exact ⟨hwf, sameContent_refl h⟩
  | cons v vs ih =>
    have hvLive : ∀ a, v = .ptr a → ∃ c, h.slots a = .live c :=
      hLive v List.mem_cons_self
    rcases incVal_preserves_wfTok hwf v hvLive with ⟨hwf1, hSame1⟩
    have hvsLive : ∀ u ∈ vs, ∀ a, u = .ptr a → ∃ c, (h.incVal v).slots a = .live c := by
      intro u hu a hua
      rcases hLive u (List.mem_cons_of_mem v hu) a hua with ⟨c, hsc⟩
      have hsc' := hSame1 a
      cases hs2 : (h.incVal v).slots a with
      | live c2 => exact ⟨c2, rfl⟩
      | free => simp [hsc, hs2] at hsc'
      | token _ _ _ => simp [hsc, hs2] at hsc'
    rcases ih hwf1 hvsLive with ⟨hwf2, hSame2⟩
    refine ⟨?_, sameContent_trans hSame1 hSame2⟩
    apply wellFormedTok_roots_perm hwf2
    intro a
    simp [ptrCount_append, ptrCount_cons]
    omega

/-- Potential function guaranteeing unconditional termination of `dropList` without fuel. -/
def slotWeight : Slot → Nat
  | .live c => c.fields.length + 1
  | _ => 0

def heapWeight (h : Heap) : Nat :=
  sumUpTo (fun b => slotWeight (h.slots b)) h.nextAddr

def dropBudget (h : Heap) (work : List Val) : Nat :=
  work.length + heapWeight h

theorem heapWeight_set (h : Heap) (k : Addr) (s : Slot) (hk : k < h.nextAddr) :
    heapWeight (h.set k s) + slotWeight (h.slots k) = heapWeight h + slotWeight s := by
  unfold heapWeight
  simp only [Heap.set_nextAddr]
  have h1 : sumUpTo (fun b => slotWeight ((h.set k s).slots b)) h.nextAddr =
      sumUpTo (fun b => if b = k then slotWeight s else slotWeight (h.slots b)) h.nextAddr := by
    apply sumUpTo_congr
    intro i _
    by_cases hik : i = k
    · subst hik; simp [Heap.set]
    · simp [Heap.set, hik]
  rw [h1]
  exact sumUpTo_update (fun b => slotWeight (h.slots b)) h.nextAddr k (slotWeight s) hk

/-- Total, fuel-free recursive Perceus drop over a worklist of values. -/
def dropList (h : Heap) (work : List Val) : Heap :=
  match work with
  | [] => h
  | .imm _ :: vs => dropList h vs
  | .ptr a :: vs =>
      if _ha : a < h.nextAddr then
        match _hs : h.slots a with
        | .live c =>
            if c.rc ≤ 1 then
              dropList (h.set a .free) (c.fields ++ vs)
            else
              dropList (h.set a (.live { c with rc := c.rc - 1 })) vs
        | _ => dropList h vs
      else
        dropList h vs
termination_by dropBudget h work
decreasing_by
  · simp [dropBudget]
  · have hw := heapWeight_set h a .free _ha
    simp only [slotWeight, _hs] at hw
    simp only [dropBudget, List.length_append, List.length_cons]
    omega
  · have hw := heapWeight_set h a (.live { c with rc := c.rc - 1 }) _ha
    simp only [slotWeight, _hs] at hw
    simp only [dropBudget, List.length_cons]
    omega
  · simp [dropBudget]
  · simp [dropBudget]

theorem dropList_nextAddr (h : Heap) (work : List Val) :
    (dropList h work).nextAddr = h.nextAddr := by
  match work with
  | [] => simp [dropList]
  | .imm _ :: vs =>
    simp only [dropList]
    exact dropList_nextAddr h vs
  | .ptr a :: vs =>
    conv => lhs; unfold dropList
    by_cases ha : a < h.nextAddr
    · simp only [ha, dite_true]
      cases hs : h.slots a with
      | free => exact dropList_nextAddr h vs
      | live c =>
        by_cases hrc : c.rc ≤ 1
        · simp only [hrc, ite_true]
          exact dropList_nextAddr (h.set a .free) (c.fields ++ vs)
        · simp only [hrc, ite_false]
          exact dropList_nextAddr (h.set a (.live { c with rc := c.rc - 1 })) vs
      | token _ _ _ => exact dropList_nextAddr h vs
    · simp only [ha, dite_false]
      exact dropList_nextAddr h vs
termination_by dropBudget h work
decreasing_by
  · simp [dropBudget]
  · simp [dropBudget]
  · have hw := heapWeight_set h a .free ha
    simp only [slotWeight, hs] at hw
    simp only [dropBudget, List.length_append, List.length_cons]
    omega
  · have hw := heapWeight_set h a (.live { c with rc := c.rc - 1 }) ha
    simp only [slotWeight, hs] at hw
    simp only [dropBudget, List.length_cons]
    omega
  · simp [dropBudget]
  · simp [dropBudget]

theorem dropList_unfold_live_unique {h : Heap} {a : Addr} {vs : List Val} {c : Cell}
    (halt : a < h.nextAddr) (hsca : h.slots a = .live c) (hrc : c.rc ≤ 1) :
    dropList h (Val.ptr a :: vs) = dropList (h.set a .free) (c.fields ++ vs) := by
  conv => lhs; unfold dropList
  simp only [halt, dite_true]
  split
  · rename_i c' hc'
    rw [hsca] at hc'
    injection hc' with hcEq
    subst hcEq
    simp only [hrc, ite_true]
  · rename_i hne
    exact absurd hsca (hne c)

theorem dropList_unfold_live_shared {h : Heap} {a : Addr} {vs : List Val} {c : Cell}
    (halt : a < h.nextAddr) (hsca : h.slots a = .live c) (hrc : ¬ c.rc ≤ 1) :
    dropList h (Val.ptr a :: vs) = dropList (h.set a (.live { c with rc := c.rc - 1 })) vs := by
  conv => lhs; unfold dropList
  simp only [halt, dite_true]
  split
  · rename_i c' hc'
    rw [hsca] at hc'
    injection hc' with hcEq
    subst hcEq
    simp only [hrc, ite_false]
  · rename_i hne
    exact absurd hsca (hne c)

/-- `dropList` preserves `WellFormedTok` and leaves denotations of all remaining roots invariant. -/
theorem dropList_sound (h : Heap) (work : List Val) (rest : List Val) (tok : ReuseToken)
    (hwf : WellFormedTok h (work ++ rest) tok) :
    WellFormedTok (dropList h work) rest tok ∧
    (∀ fuel v, v ∈ rest → denote fuel (dropList h work) v = denote fuel h v) := by
  match work with
  | [] =>
    rw [List.nil_append] at hwf
    refine ⟨?_, fun _ _ _ => by simp [dropList]⟩
    simpa [dropList] using hwf
  | .imm n :: vs =>
    simp only [dropList]
    have hwf' : WellFormedTok h (vs ++ rest) tok :=
      wellFormedTok_roots_perm hwf (fun a => by simp [valRef])
    exact dropList_sound h vs rest tok hwf'
  | .ptr a :: vs =>
    have haLive : ∃ c, h.slots a = .live c := by
      cases hs : h.slots a with
      | live c => exact ⟨c, rfl⟩
      | free =>
        have hz := hwf.rcNonLive a (fun c hc => by rw [hs] at hc; cases hc)
        simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, ite_true] at hz
        omega
      | token _ _ _ =>
        have hz := hwf.rcNonLive a (fun c hc => by rw [hs] at hc; cases hc)
        simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, ite_true] at hz
        omega
    rcases haLive with ⟨ca, hsca⟩
    have halt : a < h.nextAddr := live_lt_nextAddr_tok hwf hsca
    by_cases hrc : ca.rc ≤ 1
    · -- Unique cell (`rc == 1`): free `a` and recursively drop `ca.fields`.
      rw [dropList_unfold_live_unique halt hsca hrc]
      have ⟨hrcEq, hrcPos⟩ := hwf.rcLive a ca hsca
      have hZeroRest : ptrCount a (vs ++ rest) = 0 ∧ heapRefs h a = 0 := by
        simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, ite_true] at hrcEq
        omega
      have hNoIn : ∀ b cb, h.slots b = .live cb → Val.ptr a ∉ cb.fields :=
        heapRefs_eq_zero_no_incoming hwf hZeroRest.2
      have hNotInFields : Val.ptr a ∉ ca.fields := hNoIn a ca hsca
      have hFieldsCntA : ptrCount a ca.fields = 0 :=
        (ptrCount_eq_zero_iff_not_mem a ca.fields).2 hNotInFields
      have hHeapRefsFree : ∀ x, heapRefs (h.set a .free) x + ptrCount x ca.fields = heapRefs h x := by
        intro x
        have hup := heapRefs_set h a .free x halt
        simp only [slotRefsTo, hsca] at hup
        omega
      have hwfFree : WellFormedTok (h.set a .free) ((ca.fields ++ vs) ++ rest) tok :=
        { frontier := fun b hge => by
            simp only [Heap.set_nextAddr] at hge
            have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
            simp [hne, hwf.frontier b hge]
          tokOk := fun b l t fs htok => by
            by_cases hba : b = a
            · subst hba; simp at htok
            · simp [hba] at htok; exact hwf.tokOk b l t fs htok
          tokSlot := fun b l htok => by
            rcases hwf.tokSlot b l htok with ⟨hlt, t, fs, hs⟩
            have hba : b ≠ a := by
              intro heq; subst heq; rw [hsca] at hs; cases hs
            exact ⟨hlt, t, fs, by simp [hba, hs]⟩
          arityOk := fun b cb hsb => by
            by_cases hba : b = a
            · subst hba; simp at hsb
            · simp [hba] at hsb; exact hwf.arityOk b cb hsb
          rcLive := fun b cb hsb => by
            have hba : b ≠ a := by
              intro heq; subst heq; simp at hsb
            simp [hba] at hsb
            have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
            have hhr := hHeapRefsFree b
            have hab : a ≠ b := fun heq => hba heq.symm
            simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, hab, ite_false,
              Nat.zero_add, ptrCount_append] at h1 ⊢
            omega
          rcNonLive := fun b hnl => by
            by_cases hba : b = a
            · subst hba
              have hhr := hHeapRefsFree b
              simp only [totalRefs, ptrCount_append]
              have hvr := hZeroRest.1
              simp only [ptrCount_append] at hvr
              omega
            · have hnl' : ∀ c, h.slots b ≠ .live c := fun c hc =>
                hnl c (by simp [hba, hc])
              have hz := hwf.rcNonLive b hnl'
              have hhr := hHeapRefsFree b
              have hab : a ≠ b := fun heq => hba heq.symm
              simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, hab, ite_false,
                Nat.zero_add, ptrCount_append] at hz ⊢
              omega
          acyclic := by
            rcases hwf.acyclic with ⟨rank, hrank⟩
            refine ⟨rank, fun b cb p hsb hmem => ?_⟩
            by_cases hba : b = a
            · subst hba; simp at hsb
            · simp [hba] at hsb; exact hrank b cb p hsb hmem }
      have hRec := dropList_sound (h.set a .free) (ca.fields ++ vs) rest tok hwfFree
      refine ⟨hRec.1, fun fuel v hv => ?_⟩
      rw [hRec.2 fuel v hv]
      apply denote_frame_single (a := a)
      · intro b hba; simp [hba]
      · exact hNoIn
      · intro hva
        subst hva
        have hpos : 0 < ptrCount a (vs ++ rest) :=
          (ptrCount_pos_iff_mem a (vs ++ rest)).2 (List.mem_append_right vs hv)
        omega
    · -- Shared cell (`rc > 1`): decrement `rc` in place; no recursion on fields.
      rw [dropList_unfold_live_shared halt hsca hrc]
      have hHeapRefsDec : ∀ x, heapRefs (h.set a (.live { ca with rc := ca.rc - 1 })) x = heapRefs h x := by
        intro x
        have hup := heapRefs_set h a (.live { ca with rc := ca.rc - 1 }) x halt
        simp only [slotRefsTo, hsca] at hup
        omega
      have hSame : SameContent h (h.set a (.live { ca with rc := ca.rc - 1 })) := by
        intro b
        by_cases hba : b = a
        · subst hba; simp [hsca]
        · simp [hba]; cases h.slots b <;> simp
      have hwfDec : WellFormedTok (h.set a (.live { ca with rc := ca.rc - 1 })) (vs ++ rest) tok :=
        { frontier := fun b hge => by
            simp only [Heap.set_nextAddr] at hge
            have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
            simp [hne, hwf.frontier b hge]
          tokOk := fun b l t fs htok => by
            by_cases hba : b = a
            · subst hba; simp at htok
            · simp [hba] at htok; exact hwf.tokOk b l t fs htok
          tokSlot := fun b l htok => by
            rcases hwf.tokSlot b l htok with ⟨hlt, t, fs, hs⟩
            have hba : b ≠ a := by
              intro heq; subst heq; rw [hsca] at hs; cases hs
            exact ⟨hlt, t, fs, by simp [hba, hs]⟩
          arityOk := fun b cb hsb => by
            by_cases hba : b = a
            · subst hba; simp at hsb; subst hsb; exact hwf.arityOk b ca hsca
            · simp [hba] at hsb; exact hwf.arityOk b cb hsb
          rcLive := fun b cb hsb => by
            have hhr := hHeapRefsDec b
            by_cases hba : b = a
            · subst hba
              simp at hsb; subst hsb
              have ⟨h1, h2⟩ := hwf.rcLive b ca hsca
              simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, ite_true] at h1
              simp only [totalRefs, hhr]
              omega
            · simp [hba] at hsb
              have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
              have hab : a ≠ b := fun heq => hba heq.symm
              simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, hab, ite_false,
                Nat.zero_add] at h1
              simp only [totalRefs, hhr]
              exact ⟨h1, h2⟩
          rcNonLive := fun b hnl => by
            have hba : b ≠ a := by
              intro heq; subst heq
              exact hnl { ca with rc := ca.rc - 1 } (by simp)
            have hnl' : ∀ c, h.slots b ≠ .live c := fun c hc =>
              hnl c (by simp [hba, hc])
            have hz := hwf.rcNonLive b hnl'
            have hhr := hHeapRefsDec b
            have hab : a ≠ b := fun heq => hba heq.symm
            simp only [totalRefs, List.cons_append, ptrCount_cons, valRef, hab, ite_false,
              Nat.zero_add] at hz
            simp only [totalRefs, hhr]
            exact hz
          acyclic := by
            rcases hwf.acyclic with ⟨rank, hrank⟩
            refine ⟨rank, fun b cb p hsb hmem => ?_⟩
            by_cases hba : b = a
            · subst hba; simp at hsb; subst hsb; exact hrank b ca p hsca hmem
            · simp [hba] at hsb; exact hrank b cb p hsb hmem }
      have hRec := dropList_sound (h.set a (.live { ca with rc := ca.rc - 1 })) vs rest tok hwfDec
      refine ⟨hRec.1, fun fuel v hv => ?_⟩
      rw [hRec.2 fuel v hv]
      exact (denote_sameContent hSame fuel v).symm
termination_by dropBudget h work
decreasing_by
  · simp [dropBudget]
  · have hw := heapWeight_set h a .free halt
    simp only [slotWeight, hsca] at hw
    simp only [dropBudget, List.length_append, List.length_cons]
    omega
  · have hw := heapWeight_set h a (.live { ca with rc := ca.rc - 1 }) halt
    simp only [slotWeight, hsca] at hw
    simp only [dropBudget, List.length_cons]
    omega

/-- Dropping all roots from any well-formed heap leaves every slot `.free` (zero leaks). -/
theorem dropList_all_zero_leaks {h : Heap} {roots : List Val} (hwf : WellFormed h roots) :
    ∀ a, (dropList h roots).slots a = .free := by
  have hwfTok : WellFormedTok h (roots ++ []) .none := by
    rw [List.append_nil]
    exact wellFormed_to_tokNone hwf
  have hRes := (dropList_sound h roots [] .none hwfTok).1
  exact zero_leaks_when_roots_empty (wellFormedTok_none_to_wf hRes)

/-! ## Section 5: Perceus Drop-Specialization, Reuse-Token Allocation & Field-Write Specialization -/

def filterMask (keep : Nat → Bool) : Nat → List Val → List Val
  | _, [] => []
  | i, v :: vs =>
      if keep i then v :: filterMask keep (i + 1) vs else filterMask keep (i + 1) vs

def keptFields (keep : Nat → Bool) (fs : List Val) : List Val :=
  filterMask keep 0 fs

def unkeptFields (keep : Nat → Bool) (fs : List Val) : List Val :=
  filterMask (fun i => !keep i) 0 fs

theorem filterMask_mem {keep : Nat → Bool} {i : Nat} {fs : List Val} {v : Val}
    (hmem : v ∈ filterMask keep i fs) : v ∈ fs := by
  induction fs generalizing i with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [filterMask] at hmem
    split at hmem
    · cases hmem with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem x (ih htl)
    · exact List.mem_cons_of_mem x (ih hmem)

theorem ptrCount_filterMask_partition (a : Addr) (keep : Nat → Bool) (i : Nat) (fs : List Val) :
    ptrCount a (filterMask keep i fs) + ptrCount a (filterMask (fun j => !keep j) i fs) =
    ptrCount a fs := by
  induction fs generalizing i with
  | nil => simp [filterMask]
  | cons v vs ih =>
    simp only [filterMask]
    by_cases hk : keep i = true
    · simp only [hk, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ptrCount_cons]
      have hih := ih (i + 1)
      omega
    · have hkf : keep i = false := Bool.eq_false_iff.2 hk
      simp only [hkf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, ptrCount_cons]
      have hih := ih (i + 1)
      omega

theorem ptrCount_kept_unkept (a : Addr) (keep : Nat → Bool) (fs : List Val) :
    ptrCount a (keptFields keep fs) + ptrCount a (unkeptFields keep fs) = ptrCount a fs :=
  ptrCount_filterMask_partition a keep 0 fs

/-- Perceus drop-specialization (`reset` with selective field retention):
    - On `rc == 1`: detaches slot `a` as a reuse token, moves kept fields with ZERO `inc`,
      and recursively drops only unkept fields.
    - On `rc > 1`: decrements `rc`, `inc`s kept fields, leaves unkept fields untouched,
      and returns `ReuseToken.none`. -/
def dropSpecialize (h : Heap) (a : Addr) (keep : Nat → Bool) :
    ReuseToken × List Val × Heap :=
  match h.slots a with
  | .live c =>
      let kept := keptFields keep c.fields
      let unkept := unkeptFields keep c.fields
      if c.rc ≤ 1 then
        let hTok := h.set a (.token c.layout c.tag c.fields)
        let hDropped := dropList hTok unkept
        (.slot a c.layout, kept, hDropped)
      else
        let hDec := h.set a (.live { c with rc := c.rc - 1 })
        let hInc := hDec.incList kept
        (.none, kept, hInc)
  | _ => (.none, [], h)

theorem dropSpecialize_sound {h : Heap} {a : Addr} {rest : List Val}
    (hwf : WellFormed h (Val.ptr a :: rest)) (keep : Nat → Bool) :
    WellFormedTok (dropSpecialize h a keep).2.2 ((dropSpecialize h a keep).2.1 ++ rest)
      (dropSpecialize h a keep).1 ∧
    (∀ fuel v, v ∈ (dropSpecialize h a keep).2.1 ++ rest →
      denote fuel (dropSpecialize h a keep).2.2 v = denote fuel h v) ∧
    (dropSpecialize h a keep).2.2.nextAddr = h.nextAddr := by
  have ⟨ca, hsca⟩ := zero_dangling_roots hwf List.mem_cons_self
  have halt : a < h.nextAddr := live_lt_nextAddr hwf hsca
  dsimp only [dropSpecialize]
  rw [hsca]
  by_cases hrc : ca.rc ≤ 1
  · -- Unique path (`rc == 1`): detach reuse token, move kept fields with 0 `inc`, drop unkept.
    simp only [hrc, ite_true]
    have ⟨hrcEq, hrcPos⟩ := hwf.rcLive a ca hsca
    have hZeroRest : ptrCount a rest = 0 ∧ heapRefs h a = 0 := by
      simp only [totalRefs, ptrCount_cons, valRef, ite_true] at hrcEq
      omega
    have hwfTok0 := wellFormed_to_tokNone hwf
    have hNoIn : ∀ b cb, h.slots b = .live cb → Val.ptr a ∉ cb.fields :=
      heapRefs_eq_zero_no_incoming hwfTok0 hZeroRest.2
    have hNotInFields : Val.ptr a ∉ ca.fields := hNoIn a ca hsca
    have hFieldsCntA : ptrCount a ca.fields = 0 :=
      (ptrCount_eq_zero_iff_not_mem a ca.fields).2 hNotInFields
    let hTok := h.set a (.token ca.layout ca.tag ca.fields)
    have hHeapRefsTok : ∀ x, heapRefs hTok x + ptrCount x ca.fields = heapRefs h x := by
      intro x
      have hup := heapRefs_set h a (.token ca.layout ca.tag ca.fields) x halt
      simp only [slotRefsTo, hsca] at hup
      omega
    have hwfTok : WellFormedTok hTok (unkeptFields keep ca.fields ++ (keptFields keep ca.fields ++ rest))
        (.slot a ca.layout) :=
      { frontier := fun b hge => by
          simp only [hTok, Heap.set_nextAddr] at hge
          have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
          simp [hTok, hne, hwf.frontier b hge]
        tokOk := fun b l t fs htok => by
          by_cases hba : b = a
          · subst hba
            simp [hTok] at htok
            rw [htok.1]
          · simp [hTok, hba] at htok
            exact absurd htok (hwf.noTokens b l t fs)
        tokSlot := fun b l hEq => by
          injection hEq with hba hlay
          subst hba; subst hlay
          exact ⟨halt, ca.tag, ca.fields, by simp [hTok]⟩
        arityOk := fun b cb hsb => by
          by_cases hba : b = a
          · subst hba; simp [hTok] at hsb
          · simp [hTok, hba] at hsb; exact hwf.arityOk b cb hsb
        rcLive := fun b cb hsb => by
          have hba : b ≠ a := by
            intro heq; subst heq; simp [hTok] at hsb
          simp [hTok, hba] at hsb
          have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
          have hhr := hHeapRefsTok b
          have hpart := ptrCount_kept_unkept b keep ca.fields
          have hab : a ≠ b := fun heq => hba heq.symm
          simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add] at h1
          simp only [totalRefs, ptrCount_append]
          omega
        rcNonLive := fun b hnl => by
          have hhr := hHeapRefsTok b
          have hpart := ptrCount_kept_unkept b keep ca.fields
          by_cases hba : b = a
          · subst hba
            simp only [totalRefs, ptrCount_append]
            omega
          · have hfree : h.slots b = .free := by
              cases hs : h.slots b with
              | free => rfl
              | live c => exact absurd (by simp [hTok, hba, hs]) (hnl c)
              | token l t fs => exact absurd hs (hwf.noTokens b l t fs)
            have hz := hwf.rcFree b hfree
            have hab : a ≠ b := fun heq => hba heq.symm
            simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add] at hz
            simp only [totalRefs, ptrCount_append]
            omega
        acyclic := by
          rcases hwf.acyclic with ⟨rank, hrank⟩
          refine ⟨rank, fun b cb p hsb hmem => ?_⟩
          by_cases hba : b = a
          · subst hba; simp [hTok] at hsb
          · simp [hTok, hba] at hsb; exact hrank b cb p hsb hmem }
    have hDrop := dropList_sound hTok (unkeptFields keep ca.fields)
      (keptFields keep ca.fields ++ rest) (.slot a ca.layout) hwfTok
    refine ⟨hDrop.1, fun fuel v hv => ?_, ?_⟩
    · rw [hDrop.2 fuel v hv]
      apply denote_frame_single (a := a)
      · intro b hba; simp [hTok, hba]
      · exact hNoIn
      · intro hva
        subst hva
        cases List.mem_append.1 hv with
        | inl hkept => exact hNotInFields (filterMask_mem hkept)
        | inr hrest =>
          have hpos : 0 < ptrCount a rest := (ptrCount_pos_iff_mem a rest).2 hrest
          omega
    · exact dropList_nextAddr hTok (unkeptFields keep ca.fields)
  · -- Shared path (`rc > 1`): decrement `rc`, `incList` kept fields, return `.none`.
    simp only [hrc, ite_false]
    let hDec := h.set a (.live { ca with rc := ca.rc - 1 })
    have hHeapRefsDec : ∀ x, heapRefs hDec x = heapRefs h x := by
      intro x
      have hup := heapRefs_set h a (.live { ca with rc := ca.rc - 1 }) x halt
      simp only [slotRefsTo, hsca] at hup
      exact Nat.add_right_cancel hup
    have hSameDec : SameContent h hDec := by
      intro b
      by_cases hba : b = a
      · subst hba; simp [hDec, hsca]
      · simp [hDec, hba]; cases h.slots b <;> simp
    have hwfDec : WellFormedTok hDec rest .none :=
      { frontier := fun b hge => by
          simp only [hDec, Heap.set_nextAddr] at hge
          have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
          simp [hDec, hne, hwf.frontier b hge]
        tokOk := fun b l t fs htok => by
          by_cases hba : b = a
          · subst hba; simp [hDec] at htok
          · simp [hDec, hba] at htok; exact absurd htok (hwf.noTokens b l t fs)
        tokSlot := fun _ _ hEq => by cases hEq
        arityOk := fun b cb hsb => by
          by_cases hba : b = a
          · subst hba; simp [hDec] at hsb; subst hsb; exact hwf.arityOk b ca hsca
          · simp [hDec, hba] at hsb; exact hwf.arityOk b cb hsb
        rcLive := fun b cb hsb => by
          have hhr := hHeapRefsDec b
          by_cases hba : b = a
          · subst hba
            simp [hDec] at hsb; subst hsb
            have ⟨h1, h2⟩ := hwf.rcLive b ca hsca
            simp only [totalRefs, ptrCount_cons, valRef, ite_true] at h1
            simp only [totalRefs, hhr]
            omega
          · simp [hDec, hba] at hsb
            have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
            have hab : a ≠ b := fun heq => hba heq.symm
            simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add] at h1
            simp only [totalRefs, hhr]
            exact ⟨h1, h2⟩
        rcNonLive := fun b hnl => by
          have hba : b ≠ a := by
            intro heq; subst heq
            exact hnl { ca with rc := ca.rc - 1 } (by simp [hDec])
          have hfree : h.slots b = .free := by
            cases hs : h.slots b with
            | free => rfl
            | live c => exact absurd (by simp [hDec, hba, hs]) (hnl c)
            | token l t fs => exact absurd hs (hwf.noTokens b l t fs)
          have hz := hwf.rcFree b hfree
          have hhr := hHeapRefsDec b
          have hab : a ≠ b := fun heq => hba heq.symm
          simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add] at hz
          simp only [totalRefs, hhr]
          exact hz
        acyclic := by
          rcases hwf.acyclic with ⟨rank, hrank⟩
          refine ⟨rank, fun b cb p hsb hmem => ?_⟩
          by_cases hba : b = a
          · subst hba; simp [hDec] at hsb; subst hsb; exact hrank b ca p hsca hmem
          · simp [hDec, hba] at hsb; exact hrank b cb p hsb hmem }
    have hKeptLive : ∀ v ∈ keptFields keep ca.fields, ∀ p, v = .ptr p → ∃ c, hDec.slots p = .live c := by
      intro v hv p hp
      subst hp
      have hmem : Val.ptr p ∈ ca.fields := filterMask_mem hv
      rcases zero_dangling_fields hwf hsca hmem with ⟨cp, hsp⟩
      by_cases hpa : p = a
      · subst hpa; exact ⟨{ ca with rc := ca.rc - 1 }, by simp [hDec]⟩
      · exact ⟨cp, by simp [hDec, hpa, hsp]⟩
    rcases incList_preserves_wfTok hwfDec (keptFields keep ca.fields) hKeptLive with ⟨hwfInc, hSameInc⟩
    have hSameAll : SameContent h (hDec.incList (keptFields keep ca.fields)) :=
      sameContent_trans hSameDec hSameInc
    refine ⟨hwfInc, fun fuel v _ => (denote_sameContent hSameAll fuel v).symm, ?_⟩
    simp

/-- Fresh allocation soundness (`Heap.alloc`). -/
theorem alloc_sound {h : Heap} {newFields rest : List Val}
    (hwf : WellFormed h (newFields ++ rest))
    (tag : Tag) (lay : Layout) (hArity : newFields.length = lay.arity) :
    WellFormed (h.alloc tag lay newFields).2 (Val.ptr (h.alloc tag lay newFields).1 :: rest) ∧
    (h.alloc tag lay newFields).2.slots (h.alloc tag lay newFields).1 =
      .live { tag := tag, layout := lay, fields := newFields, rc := 1 } ∧
    (∀ fuel v, v ∈ newFields ++ rest → denote fuel (h.alloc tag lay newFields).2 v = denote fuel h v) := by
  let a' := h.nextAddr
  let c' : Cell := { tag := tag, layout := lay, fields := newFields, rc := 1 }
  let h' : Heap := { slots := fun b => if b = a' then .live c' else h.slots b, nextAddr := a' + 1 }
  have hAllocEq : h.alloc tag lay newFields = (a', h') := rfl
  rw [hAllocEq]
  have hFreeA' : h.slots a' = .free := hwf.frontier a' (Nat.le_refl _)
  have hZeroA' : totalRefs h (newFields ++ rest) a' = 0 := hwf.rcFree a' hFreeA'
  have hNoInA' : ∀ b cb, h.slots b = .live cb → Val.ptr a' ∉ cb.fields := by
    have hhref : heapRefs h a' = 0 := by simp [totalRefs] at hZeroA'; omega
    exact heapRefs_eq_zero_no_incoming (wellFormed_to_tokNone hwf) hhref
  have hHeapRefsAlloc : ∀ x, heapRefs h' x = heapRefs h x + ptrCount x newFields := by
    intro x
    unfold heapRefs
    show sumUpTo (fun b => slotRefsTo (if b = a' then .live c' else h.slots b) x) (a' + 1) =
         sumUpTo (fun b => slotRefsTo (h.slots b) x) a' + ptrCount x newFields
    simp only [sumUpTo, ite_true]
    have hcongr : sumUpTo (fun b => slotRefsTo (if b = a' then .live c' else h.slots b) x) a' =
        sumUpTo (fun b => slotRefsTo (h.slots b) x) a' :=
      sumUpTo_congr (fun i hi => by simp [Nat.ne_of_lt hi])
    rw [hcongr]
    rfl
  have hNotMemA' : Val.ptr a' ∉ newFields ++ rest :=
    (ptrCount_eq_zero_iff_not_mem a' (newFields ++ rest)).1 (by simp [totalRefs] at hZeroA'; omega)
  have hwf' : WellFormed h' (Val.ptr a' :: rest) :=
    { frontier := fun b hge => by
        have hge' : a' + 1 ≤ b := hge
        have hne : b ≠ a' := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self a') hge')
        have hge0 : h.nextAddr ≤ b := Nat.le_trans (Nat.le_succ a') hge'
        show (if b = a' then .live c' else h.slots b) = .free
        simp [hne, hwf.frontier b hge0]
      noTokens := fun b l t fs htok => by
        by_cases hba : b = a'
        · subst hba; simp [h'] at htok
        · simp [h', hba] at htok; exact hwf.noTokens b l t fs htok
      arityOk := fun b cb hsb => by
        by_cases hba : b = a'
        · subst hba; simp [h'] at hsb; subst hsb; exact hArity
        · simp [h', hba] at hsb; exact hwf.arityOk b cb hsb
      rcLive := fun b cb hsb => by
        have hhr := hHeapRefsAlloc b
        by_cases hba : b = a'
        · subst hba
          simp [h'] at hsb; subst hsb
          have hcnt : ptrCount a' newFields = 0 ∧ ptrCount a' rest = 0 := by
            simp [totalRefs, ptrCount_append] at hZeroA'
            omega
          have hhr0 : heapRefs h a' = 0 := by simp [totalRefs] at hZeroA'; omega
          simp only [totalRefs, ptrCount_cons, valRef, ite_true, hhr, hcnt.1, hhr0, c']
          omega
        · simp [h', hba] at hsb
          have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
          have hab : a' ≠ b := fun heq => hba heq.symm
          simp only [totalRefs, ptrCount_append] at h1
          simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add, hhr]
          omega
      rcFree := fun b hfree => by
        have hba : b ≠ a' := by
          intro heq; subst heq; simp [h'] at hfree
        simp [h', hba] at hfree
        have hz := hwf.rcFree b hfree
        have hhr := hHeapRefsAlloc b
        have hab : a' ≠ b := fun heq => hba heq.symm
        simp only [totalRefs, ptrCount_append] at hz
        simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add, hhr]
        omega
      acyclic := by
        rcases hwf.acyclic with ⟨rank, hrank⟩
        let rank' : Addr → Nat := fun x => if x = a' then maxRankList rank newFields + 1 else rank x
        refine ⟨rank', fun b cb p hsb hmem => ?_⟩
        by_cases hba : b = a'
        · subst hba
          simp [h'] at hsb; subst hsb
          have hpa : p ≠ a' := fun heq => by
            subst heq
            exact hNotMemA' (List.mem_append_left rest hmem)
          have hle : rank p ≤ maxRankList rank newFields := rank_le_maxRankList rank newFields p hmem
          simp only [rank', hpa, ite_false, ite_true]
          omega
        · simp [h', hba] at hsb
          have hpa : p ≠ a' := fun heq => by
            subst heq
            exact hNoInA' b cb hsb hmem
          simp only [rank', hpa, hba, ite_false]
          exact hrank b cb p hsb hmem }
  refine ⟨hwf', ?_, fun fuel v hv => ?_⟩
  · show (if a' = a' then .live c' else h.slots a') = .live c'
    simp
  · apply denote_frame_single (a := a')
    · intro b hba
      show (if b = a' then .live c' else h.slots b) = h.slots b
      simp [hba]
    · exact hNoInA'
    · intro hva; subst hva; exact hNotMemA' hv

/-- Perceus reuse-token allocation:
    - `.slot a srcLay` + `layoutCompat srcLay newLay`: O(1) zero-allocation in-place overwrite.
    - `.slot a srcLay` + layout mismatch: free `a` and fresh-allocate.
    - `.none`: fresh-allocate. -/
def reuse (h : Heap) (tok : ReuseToken) (newTag : Tag) (newLay : Layout) (newFields : List Val) :
    Addr × Heap :=
  match tok with
  | .none => h.alloc newTag newLay newFields
  | .slot a srcLay =>
      if layoutCompat srcLay newLay then
        (a, h.set a (.live { tag := newTag, layout := newLay, fields := newFields, rc := 1 }))
      else
        (h.set a .free).alloc newTag newLay newFields

/-- Helper: freeing an unused `.token` slot turns `WellFormedTok` into `WellFormed`. -/
theorem freeToken_to_wf {h : Heap} {roots : List Val} {a : Addr} {srcLay : Layout}
    (hwf : WellFormedTok h roots (.slot a srcLay)) :
    WellFormed (h.set a .free) roots ∧
    (∀ fuel v, v ∈ roots → denote fuel (h.set a .free) v = denote fuel h v) := by
  rcases hwf.tokSlot a srcLay rfl with ⟨halt, staleTag, staleFields, hsTok⟩
  have hZeroA : totalRefs h roots a = 0 :=
    hwf.rcNonLive a (fun c hc => by rw [hsTok] at hc; cases hc)
  have hNoInA : ∀ b cb, h.slots b = .live cb → Val.ptr a ∉ cb.fields :=
    heapRefs_eq_zero_no_incoming hwf (by simp [totalRefs] at hZeroA; omega)
  have hNotMemA : Val.ptr a ∉ roots :=
    (ptrCount_eq_zero_iff_not_mem a roots).1 (by simp [totalRefs] at hZeroA; omega)
  have hHeapRefs : ∀ x, heapRefs (h.set a .free) x = heapRefs h x := by
    intro x
    have hup := heapRefs_set h a .free x halt
    simp only [slotRefsTo, hsTok] at hup
    omega
  have hwf' : WellFormed (h.set a .free) roots :=
    { frontier := fun b hge => by
        simp only [Heap.set_nextAddr] at hge
        have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
        simp [hne, hwf.frontier b hge]
      noTokens := fun b l t fs htok => by
        by_cases hba : b = a
        · subst hba; simp at htok
        · simp [hba] at htok
          have hEq := hwf.tokOk b l t fs htok
          injection hEq with hab'
          exact hba hab'.symm
      arityOk := fun b cb hsb => by
        by_cases hba : b = a
        · subst hba; simp at hsb
        · simp [hba] at hsb; exact hwf.arityOk b cb hsb
      rcLive := fun b cb hsb => by
        have hba : b ≠ a := by
          intro heq; subst heq; simp at hsb
        simp [hba] at hsb
        have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
        simp only [totalRefs, hHeapRefs b]
        exact ⟨h1, h2⟩
      rcFree := fun b hfree => by
        by_cases hba : b = a
        · subst hba
          simp only [totalRefs, hHeapRefs b]
          exact hZeroA
        · simp [hba] at hfree
          have hz := hwf.rcNonLive b (fun c hc => by rw [hfree] at hc; cases hc)
          simp only [totalRefs, hHeapRefs b]
          exact hz
      acyclic := by
        rcases hwf.acyclic with ⟨rank, hrank⟩
        refine ⟨rank, fun b cb p hsb hmem => ?_⟩
        by_cases hba : b = a
        · subst hba; simp at hsb
        · simp [hba] at hsb; exact hrank b cb p hsb hmem }
  refine ⟨hwf', fun fuel v hv => ?_⟩
  apply denote_frame_single (a := a)
  · intro b hba; simp [hba]
  · exact hNoInA
  · intro hva; subst hva; exact hNotMemA hv

theorem reuse_sound {h : Heap} {newFields rest : List Val} {tok : ReuseToken}
    (hwf : WellFormedTok h (newFields ++ rest) tok)
    (newTag : Tag) (newLay : Layout) (hArity : newFields.length = newLay.arity) :
    WellFormed (reuse h tok newTag newLay newFields).2
      (Val.ptr (reuse h tok newTag newLay newFields).1 :: rest) ∧
    (reuse h tok newTag newLay newFields).2.slots (reuse h tok newTag newLay newFields).1 =
      .live { tag := newTag, layout := newLay, fields := newFields, rc := 1 } ∧
    (∀ fuel v, v ∈ newFields ++ rest →
      denote fuel (reuse h tok newTag newLay newFields).2 v = denote fuel h v) := by
  cases tok with
  | none =>
    exact alloc_sound (wellFormedTok_none_to_wf hwf) newTag newLay hArity
  | slot a srcLay =>
    by_cases hcompat : layoutCompat srcLay newLay = true
    · -- In-place overwrite at `a`!
      have hReuseEq : reuse h (.slot a srcLay) newTag newLay newFields =
          (a, h.set a (.live { tag := newTag, layout := newLay, fields := newFields, rc := 1 })) := by
        simp [reuse, hcompat]
      rw [hReuseEq]
      rcases hwf.tokSlot a srcLay rfl with ⟨halt, staleTag, staleFields, hsTok⟩
      have hZeroA : totalRefs h (newFields ++ rest) a = 0 :=
        hwf.rcNonLive a (fun c hc => by rw [hsTok] at hc; cases hc)
      have hNoInA : ∀ b cb, h.slots b = .live cb → Val.ptr a ∉ cb.fields :=
        heapRefs_eq_zero_no_incoming hwf (by simp [totalRefs] at hZeroA; omega)
      have hNotMemA : Val.ptr a ∉ newFields ++ rest :=
        (ptrCount_eq_zero_iff_not_mem a (newFields ++ rest)).1 (by simp [totalRefs] at hZeroA; omega)
      let c' : Cell := { tag := newTag, layout := newLay, fields := newFields, rc := 1 }
      let h' := h.set a (.live c')
      have hHeapRefs : ∀ x, heapRefs h' x = heapRefs h x + ptrCount x newFields := by
        intro x
        have hup := heapRefs_set h a (.live c') x halt
        simp only [slotRefsTo, hsTok, c'] at hup
        omega
      have hwf' : WellFormed h' (Val.ptr a :: rest) :=
        { frontier := fun b hge => by
            simp only [h', Heap.set_nextAddr] at hge
            have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
            simp [h', hne, hwf.frontier b hge]
          noTokens := fun b l t fs htok => by
            by_cases hba : b = a
            · subst hba; simp [h'] at htok
            · simp [h', hba] at htok
              have hEq := hwf.tokOk b l t fs htok
              injection hEq with hab'
              exact hba hab'.symm
          arityOk := fun b cb hsb => by
            by_cases hba : b = a
            · subst hba; simp [h'] at hsb; subst hsb; exact hArity
            · simp [h', hba] at hsb; exact hwf.arityOk b cb hsb
          rcLive := fun b cb hsb => by
            have hhr := hHeapRefs b
            by_cases hba : b = a
            · subst hba
              simp [h'] at hsb; subst hsb
              have hcnt : ptrCount b newFields = 0 ∧ ptrCount b rest = 0 := by
                simp [totalRefs, ptrCount_append] at hZeroA
                omega
              have hhr0 : heapRefs h b = 0 := by simp [totalRefs] at hZeroA; omega
              simp only [totalRefs, ptrCount_cons, valRef, ite_true, hhr, hcnt.1, hhr0, c']
              omega
            · simp [h', hba] at hsb
              have ⟨h1, h2⟩ := hwf.rcLive b cb hsb
              have hab : a ≠ b := fun heq => hba heq.symm
              simp only [totalRefs, ptrCount_append] at h1
              simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add, hhr]
              omega
          rcFree := fun b hfree => by
            have hba : b ≠ a := by
              intro heq; subst heq; simp [h'] at hfree
            simp [h', hba] at hfree
            have hz := hwf.rcNonLive b (fun c hc => by rw [hfree] at hc; cases hc)
            have hhr := hHeapRefs b
            have hab : a ≠ b := fun heq => hba heq.symm
            simp only [totalRefs, ptrCount_append] at hz
            simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add, hhr]
            omega
          acyclic := by
            rcases hwf.acyclic with ⟨rank, hrank⟩
            let rank' : Addr → Nat := fun x => if x = a then maxRankList rank newFields + 1 else rank x
            refine ⟨rank', fun b cb p hsb hmem => ?_⟩
            by_cases hba : b = a
            · subst hba
              simp [h'] at hsb; subst hsb
              have hpa : p ≠ b := fun heq => by
                subst heq
                exact hNotMemA (List.mem_append_left rest hmem)
              have hle : rank p ≤ maxRankList rank newFields := rank_le_maxRankList rank newFields p hmem
              simp only [rank', hpa, ite_false, ite_true]
              omega
            · simp [h', hba] at hsb
              have hpa : p ≠ a := fun heq => by
                subst heq
                exact hNoInA b cb hsb hmem
              simp only [rank', hpa, hba, ite_false]
              exact hrank b cb p hsb hmem }
      refine ⟨hwf', ?_, fun fuel v hv => ?_⟩
      · show (h.set a (.live c')).slots a = .live c'
        simp
      · apply denote_frame_single (a := a)
        · intro b hba
          show (h.set a (.live c')).slots b = h.slots b
          simp [hba]
        · exact hNoInA
        · intro hva; subst hva; exact hNotMemA hv
    · -- Layout mismatch: free token slot `a`, then fresh-allocate.
      have hReuseEq : reuse h (.slot a srcLay) newTag newLay newFields =
          (h.set a .free).alloc newTag newLay newFields := by
        simp [reuse, hcompat]
      rw [hReuseEq]
      rcases freeToken_to_wf hwf with ⟨hwfFree, hDenFree⟩
      rcases alloc_sound hwfFree newTag newLay hArity with ⟨hwfAlloc, hSlot, hDenAlloc⟩
      refine ⟨hwfAlloc, hSlot, fun fuel v hv => ?_⟩
      rw [hDenAlloc fuel v hv, hDenFree fuel v hv]

/-- O(1) zero-allocation theorem: when `rc == 1` and layout matches, `dropSpecialize` + `reuse`
    reuses the exact address `a` and does not advance `nextAddr`. -/
theorem perceus_rc1_zero_alloc {h : Heap} {a : Addr} {c : Cell}
    (hsca : h.slots a = .live c) (hrc : c.rc = 1)
    (keep : Nat → Bool) (newTag : Tag) (newLay : Layout) (newFields : List Val)
    (hcompat : layoutCompat c.layout newLay = true) :
    let res := dropSpecialize h a keep
    let out := reuse res.2.2 res.1 newTag newLay newFields
    out.1 = a ∧ out.2.nextAddr = h.nextAddr := by
  have hle : c.rc ≤ 1 := by omega
  have hDs : dropSpecialize h a keep =
      (.slot a c.layout, keptFields keep c.fields,
       dropList (h.set a (.token c.layout c.tag c.fields)) (unkeptFields keep c.fields)) := by
    simp only [dropSpecialize, hsca, hle, ite_true]
  dsimp only
  rw [hDs]
  simp only [reuse, hcompat, ite_true, Heap.set_nextAddr]
  exact ⟨trivial, dropList_nextAddr (h.set a (.token c.layout c.tag c.fields)) (unkeptFields keep c.fields)⟩

/-- Alias preservation theorem: when `rc > 1`, `dropSpecialize` + `reuse` leaves the original
    cell `a` live with unchanged tag/layout/fields and unchanged deep denotation. -/
theorem perceus_rcGt1_preserves_alias {h : Heap} {a : Addr} {rest : List Val} {c : Cell}
    (hwf : WellFormed h (Val.ptr a :: rest))
    (hsca : h.slots a = .live c) (hrc : 2 ≤ c.rc)
    (keep : Nat → Bool) (newTag : Tag) (newLay : Layout) (newFields : List Val)
    (hFieldsCnt : ∀ x, ptrCount x newFields = ptrCount x (keptFields keep c.fields))
    (_hArity : newFields.length = newLay.arity) :
    let res := dropSpecialize h a keep
    let out := reuse res.2.2 res.1 newTag newLay newFields
    out.1 = h.nextAddr ∧
    (∃ c', out.2.slots a = .live c' ∧ c'.tag = c.tag ∧ c'.layout = c.layout ∧ c'.fields = c.fields) ∧
    (∀ fuel, denote fuel out.2 (Val.ptr a) = denote fuel h (Val.ptr a)) := by
  have hnotle : ¬ c.rc ≤ 1 := by omega
  have hDs := dropSpecialize_sound hwf keep
  have hResEq : dropSpecialize h a keep =
      (.none, keptFields keep c.fields,
       (h.set a (.live { c with rc := c.rc - 1 })).incList (keptFields keep c.fields)) := by
    simp only [dropSpecialize, hsca, hnotle, ite_false]
  let h1 := (h.set a (.live { c with rc := c.rc - 1 })).incList (keptFields keep c.fields)
  have hDs1 : WellFormedTok h1 (keptFields keep c.fields ++ rest) .none := by
    rw [hResEq] at hDs; exact hDs.1
  have hwfPerm : WellFormedTok h1 (newFields ++ rest) .none :=
    wellFormedTok_roots_perm hDs1 (fun x => by simp [ptrCount_append, hFieldsCnt x])
  have halt : a < h.nextAddr := live_lt_nextAddr hwf hsca
  have hNext1 : h1.nextAddr = h.nextAddr := by simp [h1]
  have hKeptLive : ∀ v ∈ keptFields keep c.fields, ∀ p, v = .ptr p →
      ∃ cp, (h.set a (.live { c with rc := c.rc - 1 })).slots p = .live cp := by
    intro v hv p hp; subst hp
    rcases zero_dangling_fields hwf hsca (filterMask_mem hv) with ⟨cp, hsp⟩
    by_cases hpa : p = a
    · subst hpa; exact ⟨{ c with rc := c.rc - 1 }, by simp⟩
    · exact ⟨cp, by simp [hpa, hsp]⟩
  have hwfDec : WellFormedTok (h.set a (.live { c with rc := c.rc - 1 })) rest .none := by
    have ⟨hrcEq, _⟩ := hwf.rcLive a c hsca
    have hHeapRefsDec : ∀ x, heapRefs (h.set a (.live { c with rc := c.rc - 1 })) x = heapRefs h x := by
      intro x
      have hup := heapRefs_set h a (.live { c with rc := c.rc - 1 }) x halt
      simp only [slotRefsTo, hsca] at hup
      exact Nat.add_right_cancel hup
    exact
      { frontier := fun b hge => by
          simp only [Heap.set_nextAddr] at hge
          have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hge)
          simp [hne, hwf.frontier b hge]
        tokOk := fun b l t fs htok => by
          by_cases hba : b = a
          · subst hba; simp at htok
          · simp [hba] at htok; exact absurd htok (hwf.noTokens b l t fs)
        tokSlot := fun _ _ hEq => by cases hEq
        arityOk := fun b cb hsb => by
          by_cases hba : b = a
          · subst hba; simp at hsb; subst hsb; exact hwf.arityOk b c hsca
          · simp [hba] at hsb; exact hwf.arityOk b cb hsb
        rcLive := fun b cb hsb => by
          have hhr := hHeapRefsDec b
          by_cases hba : b = a
          · subst hba; simp at hsb; subst hsb
            simp only [totalRefs, ptrCount_cons, valRef, ite_true] at hrcEq
            simp only [totalRefs, hhr]; omega
          · simp [hba] at hsb
            have ⟨h1', h2'⟩ := hwf.rcLive b cb hsb
            have hab : a ≠ b := fun heq => hba heq.symm
            simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add] at h1'
            simp only [totalRefs, hhr]; exact ⟨h1', h2'⟩
        rcNonLive := fun b hnl => by
          have hba : b ≠ a := by
            intro heq; subst heq; exact hnl { c with rc := c.rc - 1 } (by simp)
          have hfree : h.slots b = .free := by
            cases hs : h.slots b with
            | free => rfl
            | live cb => exact absurd (by simp [hba, hs]) (hnl cb)
            | token l t fs => exact absurd hs (hwf.noTokens b l t fs)
          have hz := hwf.rcFree b hfree
          have hab : a ≠ b := fun heq => hba heq.symm
          simp only [totalRefs, ptrCount_cons, valRef, hab, ite_false, Nat.zero_add] at hz
          simp only [totalRefs, hHeapRefsDec b]; exact hz
        acyclic := by
          rcases hwf.acyclic with ⟨rank, hrank⟩
          refine ⟨rank, fun b cb p hsb hmem => ?_⟩
          by_cases hba : b = a
          · subst hba; simp at hsb; subst hsb; exact hrank b c p hsca hmem
          · simp [hba] at hsb; exact hrank b cb p hsb hmem }
  have hSameInc : SameContent (h.set a (.live { c with rc := c.rc - 1 })) h1 :=
    (incList_preserves_wfTok hwfDec (keptFields keep c.fields) hKeptLive).2
  have hSameDec : SameContent h (h.set a (.live { c with rc := c.rc - 1 })) := by
    intro b
    by_cases hba : b = a
    · subst hba; simp [hsca]
    · simp [hba]; cases h.slots b <;> simp
  have hSame1 : SameContent h h1 := sameContent_trans hSameDec hSameInc
  have hSlot1 : ∃ c', h1.slots a = .live c' ∧
      c'.tag = c.tag ∧ c'.layout = c.layout ∧ c'.fields = c.fields := by
    have hsa := hSame1 a
    cases hs : h1.slots a with
    | live c' =>
      simp [hsca, hs] at hsa
      exact ⟨c', rfl, hsa.1.symm, hsa.2.1.symm, hsa.2.2.symm⟩
    | free => simp [hsca, hs] at hsa
    | token _ _ _ => simp [hsca, hs] at hsa
  have hneAddr : a ≠ h1.nextAddr := Nat.ne_of_lt (hNext1.symm ▸ halt)
  dsimp only
  rw [hResEq]
  show (h1.alloc newTag newLay newFields).1 = h.nextAddr ∧
       (∃ c', (h1.alloc newTag newLay newFields).2.slots a = .live c' ∧
         c'.tag = c.tag ∧ c'.layout = c.layout ∧ c'.fields = c.fields) ∧
       (∀ fuel, denote fuel (h1.alloc newTag newLay newFields).2 (Val.ptr a) = denote fuel h (Val.ptr a))
  refine ⟨hNext1, ?_, fun fuel => ?_⟩
  · rcases hSlot1 with ⟨c', hsc', ht, hl, hf⟩
    refine ⟨c', ?_, ht, hl, hf⟩
    show (if a = h1.nextAddr then _ else h1.slots a) = .live c'
    simp [hneAddr, hsc']
  · have hFreeNext : h1.slots h1.nextAddr = .free := hwfPerm.frontier _ (Nat.le_refl _)
    have hZeroNext : totalRefs h1 (newFields ++ rest) h1.nextAddr = 0 :=
      hwfPerm.rcNonLive _ (fun cx hcx => by rw [hFreeNext] at hcx; cases hcx)
    have hHrefNext : heapRefs h1 h1.nextAddr = 0 := by
      simp only [totalRefs] at hZeroNext
      exact Nat.eq_zero_of_add_eq_zero_left hZeroNext
    have hNoInNext : ∀ b cb, h1.slots b = .live cb → Val.ptr h1.nextAddr ∉ cb.fields :=
      heapRefs_eq_zero_no_incoming hwfPerm hHrefNext
    have hFrame := denote_frame_single (a := h1.nextAddr) (h1 := h1)
      (h2 := (h1.alloc newTag newLay newFields).2)
      (fun b hba => by
        show (if b = h1.nextAddr then _ else h1.slots b) = h1.slots b
        simp [hba])
      hNoInNext
      fuel (Val.ptr a) (fun heq => by injection heq with hEq'; exact hneAddr hEq')
    rw [hFrame]
    exact (denote_sameContent hSame1 fuel (Val.ptr a)).symm

/-- Selective field-write constructor specialization (`reuseFieldSpec`):
    elides memory stores for unchanged tags and unchanged fields on in-place reuse. -/
def mergeFields (writeMask : Nat → Bool) : Nat → List Val → List Val → List Val
  | _, [], [] => []
  | i, s :: ss, n :: ns =>
      (if writeMask i then n else s) :: mergeFields writeMask (i + 1) ss ns
  | _, _, ns => ns

theorem mergeFields_eq_new (writeMask : Nat → Bool) (i : Nat) (ss ns : List Val)
    (hlen : ss.length = ns.length)
    (hagree : ∀ k (hk : k < ns.length), writeMask (i + k) = false → ss[k]'(by omega) = ns[k]'hk) :
    mergeFields writeMask i ss ns = ns := by
  induction ss generalizing i ns with
  | nil =>
    cases ns with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns =>
      simp only [mergeFields]
      have h0 : (if writeMask i then n else s) = n := by
        cases hm : writeMask i with
        | true => rfl
        | false =>
          have h := hagree 0 (by simp) (by simpa using hm)
          simpa using h
      rw [h0]
      congr 1
      apply ih (i + 1) ns (by simp at hlen; exact hlen)
      intro k hk hmk
      have hidx : i + (k + 1) = i + 1 + k := by omega
      have h := hagree (k + 1) (by simp; omega) (by rw [hidx]; exact hmk)
      simpa using h

def reuseFieldSpec (h : Heap) (tok : ReuseToken) (writeTag : Bool) (writeMask : Nat → Bool)
    (newTag : Tag) (newLay : Layout) (newFields : List Val) : Addr × Heap :=
  match tok with
  | .slot a srcLay =>
      if layoutCompat srcLay newLay then
        match h.slots a with
        | .token _ staleTag staleFields =>
            let finalTag := if writeTag then newTag else staleTag
            let finalFields := mergeFields writeMask 0 staleFields newFields
            (a, h.set a (.live { tag := finalTag, layout := newLay, fields := finalFields, rc := 1 }))
        | _ => (a, h.set a (.live { tag := newTag, layout := newLay, fields := newFields, rc := 1 }))
      else
        (h.set a .free).alloc newTag newLay newFields
  | .none => h.alloc newTag newLay newFields

theorem reuseFieldSpec_equiv_reuse {h : Heap} {a : Addr} {srcLay newLay : Layout}
    {staleTag newTag : Tag} {staleFields newFields : List Val}
    {writeTag : Bool} {writeMask : Nat → Bool}
    (hsTok : h.slots a = .token srcLay staleTag staleFields)
    (hTag : writeTag = false → staleTag = newTag)
    (hLen : staleFields.length = newFields.length)
    (hFields : ∀ k (hk : k < newFields.length), writeMask k = false →
      staleFields[k]'(by omega) = newFields[k]'hk) :
    reuseFieldSpec h (.slot a srcLay) writeTag writeMask newTag newLay newFields =
    reuse h (.slot a srcLay) newTag newLay newFields := by
  simp only [reuseFieldSpec, reuse, hsTok]
  split
  · have ht : (if writeTag then newTag else staleTag) = newTag := by
      cases writeTag with
      | true => rfl
      | false => exact hTag rfl
    have hf : mergeFields writeMask 0 staleFields newFields = newFields :=
      mergeFields_eq_new writeMask 0 staleFields newFields hLen (fun k hk hmk => by
        rw [Nat.zero_add] at hmk
        exact hFields k hk hmk)
    rw [ht, hf]
  · rfl

/-! ## Section 6: Arbitrary Constructor/Record Rebuild Sequences & Denotational Equivalence -/

def removeAt : Nat → List Val → List Val
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: removeAt n xs

theorem ptrCount_removeAt (a : Addr) (idx : Nat) (xs : List Val) (hi : idx < xs.length) :
    ptrCount a xs = valRef a (xs[idx]'hi) + ptrCount a (removeAt idx xs) := by
  induction xs generalizing idx with
  | nil => simp at hi
  | cons x xs ih =>
    cases idx with
    | zero => simp [removeAt]
    | succ k =>
      simp only [removeAt, ptrCount_cons, List.getElem_cons_succ]
      have hk : k < xs.length := by simp at hi; omega
      have hih := ih k hk
      omega

theorem removeAt_length (idx : Nat) (xs : List Val) (hi : idx < xs.length) :
    (removeAt idx xs).length + 1 = xs.length := by
  induction xs generalizing idx with
  | nil => simp at hi
  | cons x xs ih =>
    cases idx with
    | zero => simp [removeAt]
    | succ k =>
      simp only [removeAt, List.length_cons]
      have hk : k < xs.length := by simp at hi; omega
      have hih := ih k hk
      omega

theorem removeAt_getElem (idx j : Nat) (xs : List Val) (hi : idx < xs.length)
    (hj : j < (removeAt idx xs).length) :
    ∃ k, ∃ (hk : k < xs.length), (removeAt idx xs)[j]'hj = xs[k]'hk ∧
      (if j < idx then k = j else k = j + 1) := by
  induction xs generalizing idx j with
  | nil => simp at hi
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [removeAt] at hj ⊢
      exact ⟨j + 1, by simp; omega, rfl, by simp⟩
    | succ idx' =>
      cases j with
      | zero =>
        simp only [removeAt, List.getElem_cons_zero]
        exact ⟨0, by simp, rfl, by simp⟩
      | succ j' =>
        simp only [removeAt, List.getElem_cons_succ]
        have hi' : idx' < xs.length := by simp at hi; omega
        have hj' : j' < (removeAt idx' xs).length := by simp [removeAt] at hj; omega
        rcases ih idx' j' hi' hj' with ⟨k, hk, hget, hcond⟩
        refine ⟨k + 1, by simp; omega, hget, ?_⟩
        by_cases hlt : j' < idx'
        · simp [hlt] at hcond ⊢; omega
        · simp [hlt] at hcond ⊢; omega

def buildFields (prefixImms suffixImms : List Nat) (revKept : Bool) (kept : List Val) : List Val :=
  prefixImms.map Val.imm ++ (if revKept then kept.reverse else kept) ++ suffixImms.map Val.imm

theorem ptrCount_buildFields (a : Addr) (pre suf : List Nat) (rev : Bool) (kept : List Val) :
    ptrCount a (buildFields pre suf rev kept) = ptrCount a kept := by
  unfold buildFields
  simp only [ptrCount_append, ptrCount_map_imm, Nat.zero_add, Nat.add_zero]
  cases rev with
  | true => exact ptrCount_reverse a kept
  | false => rfl

/-- Arbitrary constructor/record rebuild & reference-management operation. -/
inductive RebuildOp where
  | allocImm (tag : Tag) (align : Nat) (imms : List Nat)
  | dupRoot (idx : Nat)
  | dropRoot (idx : Nat)
  | rebuildRoot (idx : Nat) (keep : Nat → Bool) (newTag : Tag) (newAlign : Nat)
      (prefixImms : List Nat) (suffixImms : List Nat) (revKept : Bool)

/-- Perceus execution step: uses `dropSpecialize` + `reuse` (in-place overwrite on `rc == 1`,
    allocate-and-decrement on `rc > 1`). -/
def stepPerceus (h : Heap) (roots : List Val) (op : RebuildOp) : Heap × List Val :=
  match op with
  | .allocImm tag align imms =>
      let fs := imms.map Val.imm
      let (a', h') := h.alloc tag { arity := fs.length, align := align } fs
      (h', Val.ptr a' :: roots)
  | .dupRoot idx =>
      if hi : idx < roots.length then
        let v := roots[idx]'hi
        (h.incVal v, v :: roots)
      else
        (h, roots)
  | .dropRoot idx =>
      if hi : idx < roots.length then
        let v := roots[idx]'hi
        (dropList h [v], removeAt idx roots)
      else
        (h, roots)
  | .rebuildRoot idx keep newTag newAlign pre suf rev =>
      if hi : idx < roots.length then
        match roots[idx]'hi with
        | .ptr a =>
            let rest := removeAt idx roots
            let (tok, kept, h1) := dropSpecialize h a keep
            let newFields := buildFields pre suf rev kept
            let newLay : Layout := { arity := newFields.length, align := newAlign }
            let (a', h2) := reuse h1 tok newTag newLay newFields
            (h2, Val.ptr a' :: rest)
        | .imm _ => (h, roots)
      else
        (h, roots)

/-- Reference (pure functional) execution step: naive `incList` of kept fields, full `dropList`,
    and unconditional fresh `Heap.alloc`. -/
def stepRef (h : Heap) (roots : List Val) (op : RebuildOp) : Heap × List Val :=
  match op with
  | .allocImm tag align imms =>
      let fs := imms.map Val.imm
      let (a', h') := h.alloc tag { arity := fs.length, align := align } fs
      (h', Val.ptr a' :: roots)
  | .dupRoot idx =>
      if hi : idx < roots.length then
        let v := roots[idx]'hi
        (h.incVal v, v :: roots)
      else
        (h, roots)
  | .dropRoot idx =>
      if hi : idx < roots.length then
        let v := roots[idx]'hi
        (dropList h [v], removeAt idx roots)
      else
        (h, roots)
  | .rebuildRoot idx keep newTag newAlign pre suf rev =>
      if hi : idx < roots.length then
        match roots[idx]'hi with
        | .ptr a =>
            match h.slots a with
            | .live c =>
                let rest := removeAt idx roots
                let kept := keptFields keep c.fields
                let h1 := h.incList kept
                let h2 := dropList h1 [Val.ptr a]
                let newFields := buildFields pre suf rev kept
                let newLay : Layout := { arity := newFields.length, align := newAlign }
                let (a', h3) := h2.alloc newTag newLay newFields
                (h3, Val.ptr a' :: rest)
            | _ => (h, roots)
        | .imm _ => (h, roots)
      else
        (h, roots)

def runPerceusSeq (ops : List RebuildOp) (h : Heap) (roots : List Val) : Heap × List Val :=
  match ops with
  | [] => (h, roots)
  | op :: rest =>
      let (h1, r1) := stepPerceus h roots op
      runPerceusSeq rest h1 r1

def runRefSeq (ops : List RebuildOp) (h : Heap) (roots : List Val) : Heap × List Val :=
  match ops with
  | [] => (h, roots)
  | op :: rest =>
      let (h1, r1) := stepRef h roots op
      runRefSeq rest h1 r1

/-- Root-wise deep denotational equivalence across all fuels. -/
def RootsEquiv (h1 : Heap) (r1 : List Val) (h2 : Heap) (r2 : List Val) : Prop :=
  ∀ fuel, r1.map (denote fuel h1) = r2.map (denote fuel h2)

theorem rootsEquiv_refl (h : Heap) (r : List Val) : RootsEquiv h r h r :=
  fun _ => rfl

theorem rootsEquiv_length {h1 h2 : Heap} {r1 r2 : List Val} (heq : RootsEquiv h1 r1 h2 r2) :
    r1.length = r2.length := by
  have h0 := congrArg List.length (heq 0)
  simpa using h0

theorem rootsEquiv_getElem {h1 h2 : Heap} {r1 r2 : List Val} (heq : RootsEquiv h1 r1 h2 r2)
    (fuel idx : Nat) (hi1 : idx < r1.length) (hi2 : idx < r2.length) :
    denote fuel h1 (r1[idx]'hi1) = denote fuel h2 (r2[idx]'hi2) := by
  have hf := heq fuel
  have hget := congrArg (fun l => l[idx]?) hf
  simp [hi1, hi2] at hget
  exact hget

theorem rootsEquiv_removeAt {h1 h2 : Heap} {r1 r2 : List Val}
    (heq : RootsEquiv h1 r1 h2 r2) (idx : Nat) (hi1 : idx < r1.length) (hi2 : idx < r2.length) :
    RootsEquiv h1 (removeAt idx r1) h2 (removeAt idx r2) := by
  intro fuel
  have hlen1 := removeAt_length idx r1 hi1
  have hlen2 := removeAt_length idx r2 hi2
  have hlenEq : (removeAt idx r1).length = (removeAt idx r2).length := by
    have := rootsEquiv_length heq; omega
  apply List.ext_getElem
  · simp [hlenEq]
  · intro j hj1 hj2
    simp only [List.getElem_map]
    have hj1' : j < (removeAt idx r1).length := by simpa using hj1
    have hj2' : j < (removeAt idx r2).length := by simpa using hj2
    rcases removeAt_getElem idx j r1 hi1 hj1' with ⟨k1, hk1, hget1, hcond1⟩
    rcases removeAt_getElem idx j r2 hi2 hj2' with ⟨k2, hk2, hget2, hcond2⟩
    have hkEq : k1 = k2 := by
      by_cases hlt : j < idx
      · simp [hlt] at hcond1 hcond2; omega
      · simp [hlt] at hcond1 hcond2; omega
    subst hkEq
    rw [hget1, hget2]
    exact rootsEquiv_getElem heq fuel k1 hk1 hk2

theorem filterMask_map_denote (keep : Nat → Bool) (i fuel : Nat)
    (h1 h2 : Heap) (fs1 fs2 : List Val)
    (hmap : fs1.map (denote fuel h1) = fs2.map (denote fuel h2)) :
    (filterMask keep i fs1).map (denote fuel h1) =
    (filterMask keep i fs2).map (denote fuel h2) := by
  induction fs1 generalizing i fs2 with
  | nil =>
    cases fs2 with
    | nil => rfl
    | cons _ _ => cases hmap
  | cons x1 xs1 ih =>
    cases fs2 with
    | nil => cases hmap
    | cons x2 xs2 =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      simp only [filterMask]
      cases keep i with
      | true =>
        simp only [ite_true, List.map_cons, hmap.1, ih (i + 1) xs2 hmap.2]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ih (i + 1) xs2 hmap.2

theorem map_imm_denote_eq (imms : List Nat) (fuel : Nat) (h1 h2 : Heap) :
    (imms.map Val.imm).map (denote fuel h1) = (imms.map Val.imm).map (denote fuel h2) := by
  induction imms with
  | nil => rfl
  | cons n ns ih => simp [denote, ih]

theorem buildFields_map_denote (pre suf : List Nat) (rev : Bool) (fuel : Nat)
    (h1 h2 : Heap) (k1 k2 : List Val)
    (hmap : k1.map (denote fuel h1) = k2.map (denote fuel h2)) :
    (buildFields pre suf rev k1).map (denote fuel h1) =
    (buildFields pre suf rev k2).map (denote fuel h2) := by
  unfold buildFields
  simp only [List.map_append]
  rw [map_imm_denote_eq pre fuel h1 h2, map_imm_denote_eq suf fuel h1 h2]
  cases rev with
  | true =>
    simp only [ite_true, List.map_reverse, hmap]
  | false =>
    simp only [Bool.false_eq_true, ite_false, hmap]

/-- Single-step soundness & bisimulation: `stepPerceus` and `stepRef` both preserve `WellFormed`
    and preserve exact deep `RootsEquiv` across all fuels. -/
theorem step_bisimulation {h1 h2 : Heap} {r1 r2 : List Val} (op : RebuildOp)
    (hwf1 : WellFormed h1 r1) (hwf2 : WellFormed h2 r2)
    (heq : RootsEquiv h1 r1 h2 r2) :
    let (h1', r1') := stepPerceus h1 r1 op
    let (h2', r2') := stepRef h2 r2 op
    WellFormed h1' r1' ∧ WellFormed h2' r2' ∧ RootsEquiv h1' r1' h2' r2' := by
  cases op with
  | allocImm tag align imms =>
    dsimp only [stepPerceus, stepRef]
    let fs := imms.map Val.imm
    let lay : Layout := { arity := fs.length, align := align }
    have hwf1' : WellFormed h1 (fs ++ r1) :=
      wellFormed_roots_perm hwf1 (fun a => by simp [fs, ptrCount_append, ptrCount_map_imm])
    have hwf2' : WellFormed h2 (fs ++ r2) :=
      wellFormed_roots_perm hwf2 (fun a => by simp [fs, ptrCount_append, ptrCount_map_imm])
    rcases alloc_sound hwf1' tag lay rfl with ⟨w1, s1, d1⟩
    rcases alloc_sound hwf2' tag lay rfl with ⟨w2, s2, d2⟩
    refine ⟨w1, w2, fun fuel => ?_⟩
    simp only [List.map_cons]
    congr 1
    · cases fuel with
      | zero => rfl
      | succ k =>
        simp only [denote]
        rw [s1, s2]
        simp only [DenVal.node.injEq, true_and]
        exact map_imm_denote_eq imms k (h1.alloc tag lay fs).2 (h2.alloc tag lay fs).2
    · have h1r : r1.map (denote fuel (h1.alloc tag lay fs).2) = r1.map (denote fuel h1) :=
        List.map_congr_left (fun v hv => d1 fuel v (List.mem_append_right fs hv))
      have h2r : r2.map (denote fuel (h2.alloc tag lay fs).2) = r2.map (denote fuel h2) :=
        List.map_congr_left (fun v hv => d2 fuel v (List.mem_append_right fs hv))
      rw [h1r, h2r, heq fuel]
  | dupRoot idx =>
    dsimp only [stepPerceus, stepRef]
    have hlen := rootsEquiv_length heq
    by_cases hi1 : idx < r1.length
    · have hi2 : idx < r2.length := by omega
      simp only [hi1, hi2, dite_true]
      have hv1Live : ∀ a, r1[idx]'hi1 = .ptr a → ∃ c, h1.slots a = .live c := fun a ha =>
        zero_dangling_roots hwf1 (ha ▸ List.getElem_mem hi1)
      have hv2Live : ∀ a, r2[idx]'hi2 = .ptr a → ∃ c, h2.slots a = .live c := fun a ha =>
        zero_dangling_roots hwf2 (ha ▸ List.getElem_mem hi2)
      rcases incVal_preserves_wfTok (wellFormed_to_tokNone hwf1) (r1[idx]'hi1) hv1Live with ⟨w1, s1⟩
      rcases incVal_preserves_wfTok (wellFormed_to_tokNone hwf2) (r2[idx]'hi2) hv2Live with ⟨w2, s2⟩
      refine ⟨wellFormedTok_none_to_wf w1, wellFormedTok_none_to_wf w2, fun fuel => ?_⟩
      simp only [List.map_cons]
      have hd1 : ∀ v, denote fuel (h1.incVal (r1[idx]'hi1)) v = denote fuel h1 v :=
        fun v => (denote_sameContent s1 fuel v).symm
      have hd2 : ∀ v, denote fuel (h2.incVal (r2[idx]'hi2)) v = denote fuel h2 v :=
        fun v => (denote_sameContent s2 fuel v).symm
      rw [hd1, hd2, rootsEquiv_getElem heq fuel idx hi1 hi2]
      congr 1
      rw [List.map_congr_left (fun v _ => hd1 v), List.map_congr_left (fun v _ => hd2 v), heq fuel]
    · have hi2 : ¬ idx < r2.length := by omega
      simp only [hi1, hi2, dite_false]
      exact ⟨hwf1, hwf2, heq⟩
  | dropRoot idx =>
    dsimp only [stepPerceus, stepRef]
    have hlen := rootsEquiv_length heq
    by_cases hi1 : idx < r1.length
    · have hi2 : idx < r2.length := by omega
      simp only [hi1, hi2, dite_true]
      have hwf1Perm : WellFormedTok h1 ([r1[idx]'hi1] ++ removeAt idx r1) .none :=
        wellFormedTok_roots_perm (wellFormed_to_tokNone hwf1)
          (fun a => by simpa [ptrCount_cons] using ptrCount_removeAt a idx r1 hi1)
      have hwf2Perm : WellFormedTok h2 ([r2[idx]'hi2] ++ removeAt idx r2) .none :=
        wellFormedTok_roots_perm (wellFormed_to_tokNone hwf2)
          (fun a => by simpa [ptrCount_cons] using ptrCount_removeAt a idx r2 hi2)
      rcases dropList_sound h1 [r1[idx]'hi1] (removeAt idx r1) .none hwf1Perm with ⟨w1, d1⟩
      rcases dropList_sound h2 [r2[idx]'hi2] (removeAt idx r2) .none hwf2Perm with ⟨w2, d2⟩
      refine ⟨wellFormedTok_none_to_wf w1, wellFormedTok_none_to_wf w2, fun fuel => ?_⟩
      rw [List.map_congr_left (fun v hv => d1 fuel v hv),
          List.map_congr_left (fun v hv => d2 fuel v hv)]
      exact rootsEquiv_removeAt heq idx hi1 hi2 fuel
    · have hi2 : ¬ idx < r2.length := by omega
      simp only [hi1, hi2, dite_false]
      exact ⟨hwf1, hwf2, heq⟩
  | rebuildRoot idx keep newTag newAlign pre suf rev =>
    dsimp only [stepPerceus, stepRef]
    have hlen := rootsEquiv_length heq
    by_cases hi1 : idx < r1.length
    · have hi2 : idx < r2.length := by omega
      simp only [hi1, hi2, dite_true]
      have hDen0 := rootsEquiv_getElem heq 0 idx hi1 hi2
      cases hv1 : r1[idx]'hi1 with
      | imm n =>
        cases hv2 : r2[idx]'hi2 with
        | imm m => exact ⟨hwf1, hwf2, heq⟩
        | ptr a2 =>
          rw [hv1, hv2] at hDen0
          simp [denote] at hDen0
      | ptr a1 =>
        cases hv2 : r2[idx]'hi2 with
        | imm m =>
          rw [hv1, hv2] at hDen0
          simp [denote] at hDen0
        | ptr a2 =>
          have ⟨c1, hsc1⟩ := zero_dangling_roots hwf1 (hv1 ▸ List.getElem_mem hi1)
          have ⟨c2, hsc2⟩ := zero_dangling_roots hwf2 (hv2 ▸ List.getElem_mem hi2)
          simp only [hsc2]
          -- Perceus side: `dropSpecialize` + `reuse`
          have hwf1Perm : WellFormed h1 (Val.ptr a1 :: removeAt idx r1) :=
            wellFormed_roots_perm hwf1
              (fun a => by simpa [hv1, ptrCount_cons] using ptrCount_removeAt a idx r1 hi1)
          rcases dropSpecialize_sound hwf1Perm keep with ⟨hwf1Tok, hDen1Ds, _⟩
          let ds1 := dropSpecialize h1 a1 keep
          have hKept1Eq : ds1.2.1 = keptFields keep c1.fields := by
            simp only [ds1, dropSpecialize, hsc1]
            split <;> rfl
          let nf1 := buildFields pre suf rev ds1.2.1
          let nl1 : Layout := { arity := nf1.length, align := newAlign }
          have hwf1TokNf : WellFormedTok ds1.2.2 (nf1 ++ removeAt idx r1) ds1.1 :=
            wellFormedTok_roots_perm hwf1Tok
              (fun a => by
                show ptrCount a (ds1.2.1 ++ removeAt idx r1) = ptrCount a (nf1 ++ removeAt idx r1)
                simp [nf1, ptrCount_append, ptrCount_buildFields])
          rcases reuse_sound hwf1TokNf newTag nl1 rfl with ⟨hwf1Final, hSlot1, hDen1Reuse⟩
          -- Reference side: `incList kept` + `dropList [.ptr a2]` + `alloc`
          have hwf2Perm : WellFormed h2 (Val.ptr a2 :: removeAt idx r2) :=
            wellFormed_roots_perm hwf2
              (fun a => by simpa [hv2, ptrCount_cons] using ptrCount_removeAt a idx r2 hi2)
          let kept2 := keptFields keep c2.fields
          have hKept2Live : ∀ v ∈ kept2, ∀ p, v = .ptr p → ∃ cp, h2.slots p = .live cp := by
            intro v hv p hp; subst hp
            exact zero_dangling_fields hwf2 hsc2 (filterMask_mem hv)
          rcases incList_preserves_wfTok (wellFormed_to_tokNone hwf2Perm) kept2 hKept2Live with
            ⟨hwf2Inc, hSame2Inc⟩
          have hwf2IncPerm : WellFormedTok (h2.incList kept2) ([Val.ptr a2] ++ (kept2 ++ removeAt idx r2)) .none :=
            wellFormedTok_roots_perm hwf2Inc
              (fun a => by simp [ptrCount_append, ptrCount_cons]; omega)
          rcases dropList_sound (h2.incList kept2) [Val.ptr a2] (kept2 ++ removeAt idx r2) .none hwf2IncPerm with
            ⟨hwf2Drop, hDen2Drop⟩
          let nf2 := buildFields pre suf rev kept2
          let nl2 : Layout := { arity := nf2.length, align := newAlign }
          have hwf2DropNf : WellFormed (dropList (h2.incList kept2) [Val.ptr a2]) (nf2 ++ removeAt idx r2) :=
            wellFormed_roots_perm (wellFormedTok_none_to_wf hwf2Drop)
              (fun a => by simp [nf2, ptrCount_append, ptrCount_buildFields])
          rcases alloc_sound hwf2DropNf newTag nl2 rfl with ⟨hwf2Final, hSlot2, hDen2Alloc⟩
          -- Exact denotational equivalence of rebuilt nodes and all surviving roots
          refine ⟨hwf1Final, hwf2Final, fun fuel => ?_⟩
          simp only [List.map_cons]
          have hRest1 : ∀ k, (removeAt idx r1).map (denote k (reuse ds1.2.2 ds1.1 newTag nl1 nf1).2) =
              (removeAt idx r1).map (denote k h1) := fun k =>
            List.map_congr_left (fun v hv => by
              rw [hDen1Reuse k v (List.mem_append_right nf1 hv),
                  hDen1Ds k v (List.mem_append_right ds1.2.1 hv)])
          have hRest2 : ∀ k, (removeAt idx r2).map (denote k ((dropList (h2.incList kept2) [Val.ptr a2]).alloc newTag nl2 nf2).2) =
              (removeAt idx r2).map (denote k h2) := fun k =>
            List.map_congr_left (fun v hv => by
              rw [hDen2Alloc k v (List.mem_append_right nf2 hv),
                  hDen2Drop k v (List.mem_append_right kept2 hv),
                  (denote_sameContent hSame2Inc k v).symm])
          have hKeptDenEq : ∀ k, ds1.2.1.map (denote k h1) = kept2.map (denote k h2) := by
            intro k
            have hNodeEq := rootsEquiv_getElem heq (k + 1) idx hi1 hi2
            rw [hv1, hv2] at hNodeEq
            simp only [denote, hsc1, hsc2, DenVal.node.injEq] at hNodeEq
            rw [hKept1Eq]
            exact filterMask_map_denote keep 0 k h1 h2 c1.fields c2.fields hNodeEq.2.2
          have hKeptLenEq : ds1.2.1.length = kept2.length := by
            have := congrArg List.length (hKeptDenEq 0)
            simpa using this
          have hNlEq : nl1 = nl2 := by
            simp only [nl1, nl2, nf1, nf2, buildFields, List.length_append, List.length_map]
            cases rev <;> simp [hKeptLenEq]
          congr 1
          · cases fuel with
            | zero => rfl
            | succ k =>
              show denote (k + 1) (reuse ds1.2.2 ds1.1 newTag nl1 nf1).2
                     (Val.ptr (reuse ds1.2.2 ds1.1 newTag nl1 nf1).1) =
                   denote (k + 1) ((dropList (h2.incList kept2) [Val.ptr a2]).alloc newTag nl2 nf2).2
                     (Val.ptr ((dropList (h2.incList kept2) [Val.ptr a2]).alloc newTag nl2 nf2).1)
              simp only [denote]
              rw [hSlot1, hSlot2]
              have hNf1Den : nf1.map (denote k (reuse ds1.2.2 ds1.1 newTag nl1 nf1).2) =
                  nf1.map (denote k h1) :=
                List.map_congr_left (fun v hv => by
                  rw [hDen1Reuse k v (List.mem_append_left (removeAt idx r1) hv)]
                  simp only [nf1, buildFields, List.mem_append, List.mem_map] at hv
                  rcases hv with (⟨n, _, rfl⟩ | hrev) | ⟨n, _, rfl⟩
                  · simp [denote]
                  · have hmem : v ∈ ds1.2.1 := by
                      cases rev with
                      | true => simpa using hrev
                      | false => exact hrev
                    exact hDen1Ds k v (List.mem_append_left (removeAt idx r1) hmem)
                  · simp [denote])
              have hNf2Den : nf2.map (denote k ((dropList (h2.incList kept2) [Val.ptr a2]).alloc newTag nl2 nf2).2) =
                  nf2.map (denote k h2) :=
                List.map_congr_left (fun v hv => by
                  rw [hDen2Alloc k v (List.mem_append_left (removeAt idx r2) hv)]
                  simp only [nf2, buildFields, List.mem_append, List.mem_map] at hv
                  rcases hv with (⟨n, _, rfl⟩ | hrev) | ⟨n, _, rfl⟩
                  · simp [denote]
                  · have hmem : v ∈ kept2 := by
                      cases rev with
                      | true => simpa using hrev
                      | false => exact hrev
                    rw [hDen2Drop k v (List.mem_append_left (removeAt idx r2) hmem)]
                    exact (denote_sameContent hSame2Inc k v).symm
                  · simp [denote])
              simp only [DenVal.node.injEq, true_and]
              exact ⟨hNlEq, by rw [hNf1Den, hNf2Den]; exact buildFields_map_denote pre suf rev k h1 h2 ds1.2.1 kept2 (hKeptDenEq k)⟩
          · rw [hRest1 fuel, hRest2 fuel]
            exact rootsEquiv_removeAt heq idx hi1 hi2 fuel
    · have hi2 : ¬ idx < r2.length := by omega
      simp only [hi1, hi2, dite_false]
      exact ⟨hwf1, hwf2, heq⟩

/-- Multi-step bisimulation across arbitrary constructor/record rebuild sequences `ops`. -/
theorem runRebuildSeq_bisimulation (ops : List RebuildOp) {h1 h2 : Heap} {r1 r2 : List Val}
    (hwf1 : WellFormed h1 r1) (hwf2 : WellFormed h2 r2)
    (heq : RootsEquiv h1 r1 h2 r2) :
    let (h1', r1') := runPerceusSeq ops h1 r1
    let (h2', r2') := runRefSeq ops h2 r2
    WellFormed h1' r1' ∧ WellFormed h2' r2' ∧ RootsEquiv h1' r1' h2' r2' := by
  induction ops generalizing h1 h2 r1 r2 with
  | nil => exact ⟨hwf1, hwf2, heq⟩
  | cons op rest ih =>
    dsimp only [runPerceusSeq, runRefSeq]
    rcases step_bisimulation op hwf1 hwf2 heq with ⟨w1, w2, heq1⟩
    exact ih w1 w2 heq1

/-- Corollary: starting from any well-formed `(h, roots)`, any arbitrary rebuild sequence `ops`
    under Perceus reuse-token + drop-specialization preserves:
    1. `WellFormed` (exact RC balance, zero dangling pointers, zero lingering tokens, acyclicity),
    2. Exact deep heap denotation equivalence to pure reference execution,
    3. Zero dangling denotations for every surviving root, and
    4. Exact zero-leak deallocation (`∀ a, h_final.slots a = .free`) when all roots are dropped. -/
theorem runPerceusSeq_zero_leak_and_denote_equiv (ops : List RebuildOp) {h : Heap} {roots : List Val}
    (hwf : WellFormed h roots) :
    let (hP, rP) := runPerceusSeq ops h roots
    let (hR, rR) := runRefSeq ops h roots
    WellFormed hP rP ∧
    RootsEquiv hP rP hR rR ∧
    (∀ fuel v, v ∈ rP → DenVal.noDangling (denote fuel hP v)) ∧
    (∀ a, (dropList hP rP).slots a = .free) := by
  rcases runRebuildSeq_bisimulation ops hwf hwf (rootsEquiv_refl h roots) with ⟨hwfP, _, heq⟩
  refine ⟨hwfP, heq, fun fuel v hv => denote_root_noDangling hwfP fuel hv,
    dropList_all_zero_leaks hwfP⟩

/-! ## Section 7: Negative Controls (Counterexamples Proving Guard Necessity) -/

/-- CE1: Overwriting a shared cell (`rc = 2`) in place corrupts the live alias's denotation,
    whereas Perceus `dropSpecialize` + `reuse` preserves the alias cleanly. -/
theorem neg_ce1_inplace_when_rc_gt_1_corrupts_alias :
    let lay : Layout := { arity := 1, align := 8 }
    let orig : Cell := { tag := 1, layout := lay, fields := [.imm 42], rc := 2 }
    let h : Heap := { slots := fun a => if a = 0 then .live orig else .free, nextAddr := 1 }
    let hUnsafe := h.set 0 (.live { tag := 2, layout := lay, fields := [.imm 99], rc := 1 })
    let res := dropSpecialize h 0 (fun _ => false)
    let (_, hSafe) := reuse res.2.2 res.1 2 lay [.imm 99]
    denote 2 hUnsafe (.ptr 0) ≠ denote 2 hSafe (.ptr 0) := by
  dsimp only
  intro hEq
  simp [denote, Heap.set, dropSpecialize, reuse, Heap.alloc, Heap.incList,
    keptFields, filterMask] at hEq

/-- CE2: Reusing a unique cell (`rc = 1`) in place without dropping its unkept pointer child
    leaks the child (the child remains `.live` even after all roots are dropped), whereas
    Perceus `dropSpecialize` + `reuse` reclaims the child cleanly to `.free`. -/
theorem neg_ce2_missing_unkept_drop_leaks_child :
    let lay : Layout := { arity := 1, align := 8 }
    let child : Cell := { tag := 10, layout := { arity := 0, align := 8 }, fields := [], rc := 1 }
    let parent : Cell := { tag := 1, layout := lay, fields := [.ptr 0], rc := 1 }
    let h : Heap := {
      slots := fun a => if a = 0 then .live child else if a = 1 then .live parent else .free,
      nextAddr := 2
    }
    let hBuggy := h.set 1 (.live { tag := 2, layout := lay, fields := [.imm 7], rc := 1 })
    let hBuggyDropped := dropList hBuggy [.ptr 1]
    let res := dropSpecialize h 1 (fun _ => false)
    let (a', hSafe) := reuse res.2.2 res.1 2 lay [.imm 7]
    let hSafeDropped := dropList hSafe [.ptr a']
    hBuggyDropped.slots 0 = .live child ∧ hSafeDropped.slots 0 = .free := by
  intro lay child parent h hBuggy hBuggyDropped res
  constructor
  · show (dropList hBuggy [.ptr 1]).slots 0 = .live child
    rw [dropList_unfold_live_unique (c := { tag := 2, layout := lay, fields := [.imm 7], rc := 1 })
          (by decide) (by simp [hBuggy]) (by decide)]
    simp [dropList, hBuggy, h, Heap.set]
  · have hRes : res = (.slot 1 lay, [], (h.set 1 (.token lay 1 [.ptr 0])).set 0 .free) := by
      have hs1 : h.slots 1 = .live parent := rfl
      simp only [res, dropSpecialize, hs1, keptFields, unkeptFields, filterMask,
        parent, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Nat.le_refl]
      rw [dropList_unfold_live_unique (c := child) (by decide) (by simp [h, Heap.set]) (by decide)]
      simp [dropList, child]
    change (dropList (reuse res.2.2 res.1 2 lay [.imm 7]).2
             [.ptr (reuse res.2.2 res.1 2 lay [.imm 7]).1]).slots 0 = .free
    rw [hRes]
    have hComp : layoutCompat lay lay = true := by decide
    simp only [reuse, hComp, ite_true]
    rw [dropList_unfold_live_unique (c := { tag := 2, layout := lay, fields := [.imm 7], rc := 1 })
          (by decide) (by simp [Heap.set]) (by decide)]
    simp [dropList, Heap.set]

/-- CE3: Omitting the layout compatibility guard on reuse violates layout arity soundness,
    whereas `reuse` detects the mismatch, frees slot 0, and fresh-allocates at address 1. -/
theorem neg_ce3_missing_layout_guard_violates_arity :
    let smallLay : Layout := { arity := 1, align := 8 }
    let bigLay : Layout := { arity := 2, align := 8 }
    let h : Heap := {
      slots := fun a => if a = 0 then .token smallLay 1 [.imm 10] else .free,
      nextAddr := 1
    }
    layoutCompat smallLay bigLay = false ∧
    (reuse h (.slot 0 smallLay) 2 bigLay [.imm 20, .imm 30]).1 = 1 ∧
    (reuse h (.slot 0 smallLay) 2 bigLay [.imm 20, .imm 30]).2.slots 0 = .free := by
  decide

/-- CE4: Leaving a reuse token unconsumed (neither reused nor freed) leaks a non-free `.token`
    slot after `dropSpecialize`. -/
theorem neg_ce4_unconsumed_token_leaks_slot :
    let lay : Layout := { arity := 1, align := 8 }
    let cell : Cell := { tag := 1, layout := lay, fields := [.imm 5], rc := 1 }
    let h : Heap := { slots := fun a => if a = 0 then .live cell else .free, nextAddr := 1 }
    let res := dropSpecialize h 0 (fun _ => false)
    res.1 = .slot 0 lay ∧
    res.2.2.slots 0 ≠ .free := by
  dsimp only
  simp [dropSpecialize, keptFields, unkeptFields, filterMask, dropList, Heap.set]

/-! ## Section 8: Master Soundness Theorem & Axiom Audit -/

/-- Master Soundness Theorem (`perceus_reuse_token_alloc_zero_leak_master_sound`):
    Unifies all core guarantees for Perceus reuse-token in-place update and drop-specialization:
    (1) Arbitrary rebuild sequences preserve `WellFormed` (exact RC conservation, zero dangling
        pointers, zero lingering reuse tokens, acyclicity).
    (2) Exact deep heap denotation equivalence to pure reference dup+drop+alloc execution.
    (3) Zero dangling denotations for every surviving root at every fuel depth.
    (4) Exact zero-leak reclamation (`∀ a, h.slots a = .free`) when all roots are dropped.
    (5) O(1) zero-allocation in-place overwrite on `rc == 1` with compatible layout.
    (6) Alias denotation preservation on `rc > 1`.
    (7) Selective field-write constructor specialization equivalence. -/
theorem perceus_reuse_token_alloc_zero_leak_master_sound :
    (∀ (ops : List RebuildOp) (h : Heap) (roots : List Val),
      WellFormed h roots →
      let (hP, rP) := runPerceusSeq ops h roots
      let (hR, rR) := runRefSeq ops h roots
      WellFormed hP rP ∧
      RootsEquiv hP rP hR rR ∧
      (∀ fuel v, v ∈ rP → DenVal.noDangling (denote fuel hP v)) ∧
      (∀ a, (dropList hP rP).slots a = .free)) ∧
    (∀ (h : Heap) (a : Addr) (c : Cell) (keep : Nat → Bool)
       (newTag : Tag) (newLay : Layout) (newFields : List Val),
      h.slots a = .live c → c.rc = 1 → layoutCompat c.layout newLay = true →
      let res := dropSpecialize h a keep
      let out := reuse res.2.2 res.1 newTag newLay newFields
      out.1 = a ∧ out.2.nextAddr = h.nextAddr) ∧
    (∀ (h : Heap) (a : Addr) (rest : List Val) (c : Cell) (keep : Nat → Bool)
       (newTag : Tag) (newLay : Layout) (newFields : List Val),
      WellFormed h (Val.ptr a :: rest) → h.slots a = .live c → 2 ≤ c.rc →
      (∀ x, ptrCount x newFields = ptrCount x (keptFields keep c.fields)) →
      newFields.length = newLay.arity →
      let res := dropSpecialize h a keep
      let out := reuse res.2.2 res.1 newTag newLay newFields
      out.1 = h.nextAddr ∧
      (∃ c', out.2.slots a = .live c' ∧ c'.tag = c.tag ∧ c'.layout = c.layout ∧ c'.fields = c.fields) ∧
      (∀ fuel, denote fuel out.2 (Val.ptr a) = denote fuel h (Val.ptr a))) ∧
    (∀ (h : Heap) (a : Addr) (srcLay newLay : Layout)
       (staleTag newTag : Tag) (staleFields newFields : List Val)
       (writeTag : Bool) (writeMask : Nat → Bool),
      h.slots a = .token srcLay staleTag staleFields →
      (writeTag = false → staleTag = newTag) →
      (hLen : staleFields.length = newFields.length) →
      (∀ k (hk : k < newFields.length), writeMask k = false →
        staleFields[k]'(by omega) = newFields[k]'hk) →
      reuseFieldSpec h (.slot a srcLay) writeTag writeMask newTag newLay newFields =
      reuse h (.slot a srcLay) newTag newLay newFields) :=
  ⟨fun ops _ _ hwf => runPerceusSeq_zero_leak_and_denote_equiv ops hwf,
   fun _ _ _ keep newTag newLay newFields hsca hrc hcompat =>
     perceus_rc1_zero_alloc hsca hrc keep newTag newLay newFields hcompat,
   fun _ _ _ _ keep newTag newLay newFields hwf hsca hrc hcnt hArity =>
     perceus_rcGt1_preserves_alias hwf hsca hrc keep newTag newLay newFields hcnt hArity,
   fun _ _ _ _ _ _ _ _ _ _ hsTok hTag hLen hFields =>
     reuseFieldSpec_equiv_reuse hsTok hTag hLen hFields⟩

#print axioms perceus_reuse_token_alloc_zero_leak_master_sound

end ZedVerify.PerceusReuseTokenAllocZeroLeakSound
