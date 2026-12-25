/-
  Beyond-Perceus Wave 43 — Formal Zero-Trust Lean 4.36 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusScalarTupleRegPairAbiSound.lean

  Formalizes the 2-word scalarized struct/tuple register-pair ABI (`rax`/`rdx`)
  and tagged `S1Word` union layout (`typedef struct S1Word { int64_t tag; int64_t val; }`):
    1. Exact `S1Word` <-> `(rax, rdx)` register-pair isomorphism and all 9 ZedC
       `S1_PAIR_*` per-word RC kind policies (`none`, `w0Rc`, `w1Rc`, `bothRc`,
       `tagZero`, `tagNz`, `tagEq`, `tagIn`, `tagNotIn`).
    2. Zero heap boxing for 2-word scalarized structs/tuples and tagged `S1Word`
       unions, contrasted formally against the boxed heap-pair ABI.
    3. Exact Perceus reference-counting invariants (`ExactRc`, `FreshAbove`,
       `NoFaults`, leak-freedom, UAF-freedom) preserved by per-word and pair-level
       RC dup, drop, projection, and scalar retagging operations.
    4. Preservation of all Perceus invariants, zero boxing, and constant stack
       frame depth across direct calls (owned & borrowed), single tail calls,
       and arbitrary-length tail-call chains.
    5. Six fail-closed negative-control counterexample theorems proving that
       misclassifying word RC kinds, choosing the wrong `S1Word` tag policy,
       omitting dead-local drops before a tail call, or double-dropping an
       owned direct-call argument breaks Perceus invariants (leaks or UAF faults).

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusScalarTupleRegPairAbiSound.lean
-/

namespace ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound

/-! ## Section 1: 2-Word Register-Pair (`rax`/`rdx`), `S1Word`, and `PairRcPolicy` -/

/-- Exact per-word Perceus reference-counting classification for a 64-bit register word. -/
inductive WordKind where
  | scalar
  | rcPtr
  deriving DecidableEq, Repr

/-- Exact formalization of all 9 ZedC `S1_PAIR_*` policies from `rt_shim.c` and `rt_abi_spec.zed`. -/
inductive PairRcPolicy where
  | none
  | w0Rc
  | w1Rc
  | bothRc
  | tagZero
  | tagNz
  | tagEq (target : Int)
  | tagIn (tags : List Int)
  | tagNotIn (tags : List Int)
  deriving DecidableEq, Repr

/-- Predicate identifying the 5 tag-discriminated `S1Word` union RC policies. -/
def isTaggedPolicy : PairRcPolicy → Bool
  | .tagZero    => true
  | .tagNz      => true
  | .tagEq _    => true
  | .tagIn _    => true
  | .tagNotIn _ => true
  | _           => false

/-- Per-word RC kind of word 0 (`rax` / `S1Word.tag`) under a `PairRcPolicy`. -/
def word0Kind : PairRcPolicy → WordKind
  | .w0Rc   => .rcPtr
  | .bothRc => .rcPtr
  | _       => .scalar

/-- Per-word RC kind of word 1 (`rdx` / `S1Word.val`) under a `PairRcPolicy`,
    matching `s1_pair_w1_is_rc` in `zed/selfhost/stage1_driver/rt_shim.c`. -/
def word1Kind (pol : PairRcPolicy) (w0 : Int) : WordKind :=
  match pol with
  | .none        => .scalar
  | .w0Rc        => .scalar
  | .w1Rc        => .rcPtr
  | .bothRc      => .rcPtr
  | .tagZero     => if w0 == 0 then .rcPtr else .scalar
  | .tagNz       => if w0 != 0 then .rcPtr else .scalar
  | .tagEq t     => if w0 == t then .rcPtr else .scalar
  | .tagIn ts    => if ts.contains w0 then .rcPtr else .scalar
  | .tagNotIn ts => if !ts.contains w0 then .rcPtr else .scalar

/-- SysV x86-64 2-word register pair (`rax` = word 0, `rdx` = word 1). -/
structure RegPair where
  rax : Int
  rdx : Int
  deriving DecidableEq, Repr

/-- Tagged 2-word union layout matching `typedef struct S1Word { int64_t tag; int64_t val; }`. -/
structure S1Word where
  tag : Int
  val : Int
  deriving DecidableEq, Repr

/-- Lower an `S1Word` directly into `(rax, rdx)` without heap boxing. -/
def s1WordToRegPair (w : S1Word) : RegPair :=
  { rax := w.tag, rdx := w.val }

/-- Recover an `S1Word` directly from `(rax, rdx)`. -/
def regPairToS1Word (p : RegPair) : S1Word :=
  { tag := p.rax, val := p.rdx }

/-- A register pair paired with its static `PairRcPolicy`. -/
structure TypedRegPair where
  pair   : RegPair
  policy : PairRcPolicy
  deriving DecidableEq, Repr

/-- A single typed 64-bit root word. -/
abbrev TypedWord := WordKind × Int

/-- Extract the exact 2-word typed root list for a `TypedRegPair`. -/
def pairRoots (tp : TypedRegPair) : List TypedWord :=
  [(word0Kind tp.policy, tp.pair.rax), (word1Kind tp.policy tp.pair.rax, tp.pair.rdx)]

/-! ### Theorems 1–10: Layout Isomorphism and Exact Per-Word RC Policy Semantics -/

/-- Theorem 1: Lowering an `S1Word` to `(rax, rdx)` and recovering it is exact. -/
theorem s1Word_regPair_roundtrip (w : S1Word) :
    regPairToS1Word (s1WordToRegPair w) = w := by
  cases w
  rfl

/-- Theorem 2: Recovering an `S1Word` from `(rax, rdx)` and re-lowering it is exact. -/
theorem regPair_s1Word_roundtrip (p : RegPair) :
    s1WordToRegPair (regPairToS1Word p) = p := by
  cases p
  rfl

/-- Theorem 3: For every tag-discriminated `S1Word` union policy, `rax` (the tag word)
    is strictly `.scalar` and never tracked as an RC heap pointer. -/
theorem tagged_policy_word0_always_scalar (pol : PairRcPolicy)
    (h : isTaggedPolicy pol = true) :
    word0Kind pol = .scalar := by
  cases pol <;> simp_all [isTaggedPolicy, word0Kind]

/-- Theorem 4: Under `S1_PAIR_TAG_ZERO`, `rdx` is `.rcPtr` iff `rax = 0`. -/
theorem word1Kind_tagZero_iff (w0 : Int) :
    word1Kind .tagZero w0 = .rcPtr ↔ w0 = 0 := by
  simp [word1Kind]

/-- Theorem 5: Under `S1_PAIR_TAG_NZ`, `rdx` is `.rcPtr` iff `rax ≠ 0`. -/
theorem word1Kind_tagNz_iff (w0 : Int) :
    word1Kind .tagNz w0 = .rcPtr ↔ w0 ≠ 0 := by
  simp [word1Kind]

/-- Theorem 6: Under `S1_PAIR_TAG_EQ t`, `rdx` is `.rcPtr` iff `rax = t`. -/
theorem word1Kind_tagEq_iff (t w0 : Int) :
    word1Kind (.tagEq t) w0 = .rcPtr ↔ w0 = t := by
  simp [word1Kind]

/-- Theorem 7: Under `S1_PAIR_TAG_IN ts`, `rdx` is `.rcPtr` iff `rax ∈ ts`. -/
theorem word1Kind_tagIn_iff (ts : List Int) (w0 : Int) :
    word1Kind (.tagIn ts) w0 = .rcPtr ↔ w0 ∈ ts := by
  simp [word1Kind]

/-- Theorem 8: Under `S1_PAIR_TAG_NOTIN ts`, `rdx` is `.rcPtr` iff `rax ∉ ts`. -/
theorem word1Kind_tagNotIn_iff (ts : List Int) (w0 : Int) :
    word1Kind (.tagNotIn ts) w0 = .rcPtr ↔ w0 ∉ ts := by
  simp [word1Kind]

/-- Theorem 9: `S1_PAIR_TAG_IN` and `S1_PAIR_TAG_NOTIN` are exact logical complements
    on word 1 (`rdx`) for every tag list and discriminant value. -/
theorem tagIn_tagNotIn_complement (ts : List Int) (w0 : Int) :
    word1Kind (.tagIn ts) w0 = .rcPtr ↔ word1Kind (.tagNotIn ts) w0 = .scalar := by
  simp [word1Kind]

/-- Theorem 10: `pairRoots` always yields exactly 2 typed words matching `rax` and `rdx`. -/
theorem pairRoots_exact_length (tp : TypedRegPair) :
    (pairRoots tp).length = 2 ∧
    pairRoots tp = [(word0Kind tp.policy, tp.pair.rax),
                    (word1Kind tp.policy tp.pair.rax, tp.pair.rdx)] := by
  exact ⟨rfl, rfl⟩

/-! ## Section 2: Perceus Heap Machine & Exact Reference-Counting Invariants -/

/-- Perceus heap and register-pair execution state.
    `heap a = 0` denotes an unallocated/freed address; `heap a = k > 0` denotes a live
    heap object at address `a` with exact reference count `k`. Address `0` is reserved
    as non-pointer / null. -/
structure MachineState where
  heap       : Nat → Nat
  nextAddr   : Nat
  allocCount : Nat
  freeCount  : Nat
  rcIncCount : Nat
  rcDecCount : Nat
  uafFault   : Bool
  frameDepth : Nat

/-- Update a single heap address's reference count. -/
def updateHeap (h : Nat → Nat) (a : Nat) (v : Nat) : Nat → Nat :=
  fun x => if x == a then v else h x

/-- Decode a valid positive heap address (`≥ 1`) from a 64-bit word. -/
def wordAsAddr (w : Int) : Option Nat :=
  match w with
  | Int.ofNat n => if n == 0 then Option.none else Option.some n
  | Int.negSucc _ => Option.none

/-- Count how many live `.rcPtr` roots in `roots` reference heap address `a`. -/
def rootCount (a : Nat) : List TypedWord → Nat
  | [] => 0
  | (k, w) :: rest =>
      let here := match k, wordAsAddr w with
        | .rcPtr, Option.some b => if b == a then 1 else 0
        | _, _ => 0
      here + rootCount a rest

/-- Well-formedness of a typed word: every `.rcPtr` word encodes a positive heap address. -/
def WordWellTyped (tw : TypedWord) : Prop :=
  tw.1 = .rcPtr → ∃ a, wordAsAddr tw.2 = Option.some a

/-- Well-formedness of a list of typed roots. -/
def RootsWellTyped (roots : List TypedWord) : Prop :=
  ∀ tw, tw ∈ roots → WordWellTyped tw

/-- Core Perceus invariant 1 (`ExactRc`): every heap address's runtime RC equals
    the exact multiplicity of `.rcPtr` roots pointing to it. -/
def ExactRc (st : MachineState) (roots : List TypedWord) : Prop :=
  ∀ a : Nat, st.heap a = rootCount a roots

/-- Core Perceus invariant 2 (`FreshAbove`): all addresses at or above `nextAddr`
    are unallocated (`rc = 0`), and `nextAddr ≥ 1` (address 0 is never allocated). -/
def FreshAbove (st : MachineState) : Prop :=
  st.nextAddr ≥ 1 ∧ ∀ a : Nat, a ≥ st.nextAddr → st.heap a = 0

/-- Core Perceus invariant 3 (`NoFaults`): no use-after-free or wild-pointer fault occurred. -/
def NoFaults (st : MachineState) : Prop :=
  st.uafFault = false

/-- Bundled Perceus safety invariant for a machine state and active root multiset. -/
def PerceusInv (st : MachineState) (roots : List TypedWord) : Prop :=
  ExactRc st roots ∧ FreshAbove st ∧ NoFaults st ∧ RootsWellTyped roots

/-! ### Helper Lemmas for `rootCount` and `updateHeap` -/

theorem rootCount_append (a : Nat) (xs ys : List TypedWord) :
    rootCount a (xs ++ ys) = rootCount a xs + rootCount a ys := by
  induction xs with
  | nil => simp [rootCount]
  | cons hd tl ih =>
      simp only [List.cons_append, rootCount, ih]
      omega

theorem rootCount_nil (a : Nat) : rootCount a [] = 0 := rfl

theorem rootCount_pos_of_wordAsAddr_some (w : Int) (b : Nat)
    (h : wordAsAddr w = Option.some b) : b ≥ 1 := by
  cases w with
  | ofNat n =>
      simp [wordAsAddr] at h
      omega
  | negSucc _ =>
      simp [wordAsAddr] at h

theorem updateHeap_self (h : Nat → Nat) (a v : Nat) :
    updateHeap h a v a = v := by
  simp [updateHeap]

theorem updateHeap_other (h : Nat → Nat) (a x v : Nat) (hne : x ≠ a) :
    updateHeap h a v x = h x := by
  simp [updateHeap, hne]

/-! ## Section 3: Zero Heap Boxing vs. Boxed Heap-Pair ABI -/

/-- Construct a scalarized 2-word struct/tuple in `(rax, rdx)` (zero heap allocations). -/
def constructScalarPair (st : MachineState) (w0 w1 : Int) (pol : PairRcPolicy) :
    MachineState × TypedRegPair :=
  (st, { pair := { rax := w0, rdx := w1 }, policy := pol })

/-- Construct a tagged `S1Word` union directly in `(rax, rdx)` (zero heap allocations). -/
def constructS1Word (st : MachineState) (tag val : Int) (pol : PairRcPolicy) :
    MachineState × TypedRegPair :=
  (st, { pair := s1WordToRegPair { tag := tag, val := val }, policy := pol })

/-- Reference boxed heap-pair constructor: allocates a 2-word heap box at `st.nextAddr`
    with RC = 1, incrementing `allocCount` and `nextAddr`. -/
def constructBoxedPair (st : MachineState) (_w0 _w1 : Int) : MachineState × Nat :=
  let boxAddr := st.nextAddr
  let st' : MachineState :=
    { st with
      heap       := updateHeap st.heap boxAddr 1
      nextAddr   := st.nextAddr + 1
      allocCount := st.allocCount + 1 }
  (st', boxAddr)

/-- Repeat `n` scalarized pair constructions starting from `st`. -/
def repeatScalarConstruct (st : MachineState) (n : Nat) (w0 w1 : Int) (pol : PairRcPolicy) :
    MachineState :=
  match n with
  | 0 => st
  | k + 1 =>
      let (st1, _) := constructScalarPair st w0 w1 pol
      repeatScalarConstruct st1 k w0 w1 pol

/-- Repeat `n` boxed heap-pair constructions starting from `st`. -/
def repeatBoxedConstruct (st : MachineState) (n : Nat) (w0 w1 : Int) : MachineState :=
  match n with
  | 0 => st
  | k + 1 =>
      let (st1, _) := constructBoxedPair st w0 w1
      repeatBoxedConstruct st1 k w0 w1

/-! ### Theorems 11–14: Zero Heap Boxing and Allocation Savings -/

/-- Theorem 11: Constructing a 2-word scalarized struct/tuple in `(rax, rdx)` performs
    zero heap allocations and leaves the heap and allocator pointer completely unchanged. -/
theorem scalarPair_construct_zero_alloc (st : MachineState) (w0 w1 : Int) (pol : PairRcPolicy) :
    let (st', tp) := constructScalarPair st w0 w1 pol
    st'.allocCount = st.allocCount ∧
    st'.heap = st.heap ∧
    st'.nextAddr = st.nextAddr ∧
    tp.pair = { rax := w0, rdx := w1 } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 12: Constructing a tagged `S1Word` union in `(rax, rdx)` performs zero heap
    allocations and preserves `ExactRc`, `FreshAbove`, and `NoFaults`. -/
theorem s1Word_construct_zero_alloc (st : MachineState) (roots : List TypedWord)
    (tag val : Int) (pol : PairRcPolicy) (hinv : PerceusInv st roots) :
    let (st', tp) := constructS1Word st tag val pol
    st'.allocCount = st.allocCount ∧
    PerceusInv st' roots ∧
    regPairToS1Word tp.pair = { tag := tag, val := val } := by
  exact ⟨rfl, hinv, rfl⟩

/-- Theorem 13: Constructing a boxed heap pair increments `allocCount` by 1, advances
    `nextAddr` by 1, and initializes the fresh box cell to `rc = 1`. -/
theorem boxedPair_construct_allocates_one (st : MachineState) (w0 w1 : Int) :
    let (st', boxAddr) := constructBoxedPair st w0 w1
    st'.allocCount = st.allocCount + 1 ∧
    st'.nextAddr = st.nextAddr + 1 ∧
    boxAddr = st.nextAddr ∧
    st'.heap boxAddr = 1 := by
  simp [constructBoxedPair, updateHeap]

theorem repeatScalarConstruct_allocCount (st : MachineState) (n : Nat) (w0 w1 : Int)
    (pol : PairRcPolicy) :
    (repeatScalarConstruct st n w0 w1 pol).allocCount = st.allocCount := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
      simp only [repeatScalarConstruct, constructScalarPair]
      exact ih st

theorem repeatBoxedConstruct_allocCount (st : MachineState) (n : Nat) (w0 w1 : Int) :
    (repeatBoxedConstruct st n w0 w1).allocCount = st.allocCount + n := by
  induction n generalizing st with
  | zero => simp [repeatBoxedConstruct]
  | succ k ih =>
      simp only [repeatBoxedConstruct, constructBoxedPair]
      rw [ih]
      dsimp only
      omega

/-- Theorem 14: Across any `n ≥ 1` 2-word pair constructions, the scalarized register-pair
    ABI allocates strictly fewer heap boxes than the boxed ABI (`0` vs `n`). -/
theorem scalarPair_strictly_fewer_allocs_than_boxed (st : MachineState) (n : Nat) (hn : n ≥ 1)
    (w0 w1 : Int) (pol : PairRcPolicy) :
    (repeatScalarConstruct st n w0 w1 pol).allocCount = st.allocCount ∧
    (repeatBoxedConstruct st n w0 w1).allocCount = st.allocCount + n ∧
    (repeatScalarConstruct st n w0 w1 pol).allocCount <
      (repeatBoxedConstruct st n w0 w1).allocCount := by
  have h1 := repeatScalarConstruct_allocCount st n w0 w1 pol
  have h2 := repeatBoxedConstruct_allocCount st n w0 w1
  omega

/-! ## Section 4: Per-Word & Register-Pair Perceus RC Operations -/

/-- Perceus `dup` on a single 64-bit register word using its exact `WordKind`. -/
def dupWord (st : MachineState) (k : WordKind) (w : Int) : MachineState :=
  match k with
  | .scalar => st
  | .rcPtr =>
      match wordAsAddr w with
      | Option.none => { st with uafFault := true }
      | Option.some a =>
          let rc := st.heap a
          if rc == 0 then
            { st with uafFault := true }
          else
            { st with
              heap       := updateHeap st.heap a (rc + 1)
              rcIncCount := st.rcIncCount + 1 }

/-- Perceus `drop` on a single 64-bit register word using its exact `WordKind`. -/
def dropWord (st : MachineState) (k : WordKind) (w : Int) : MachineState :=
  match k with
  | .scalar => st
  | .rcPtr =>
      match wordAsAddr w with
      | Option.none => { st with uafFault := true }
      | Option.some a =>
          let rc := st.heap a
          if rc == 0 then
            { st with uafFault := true }
          else
            let newRc := rc - 1
            { st with
              heap       := updateHeap st.heap a newRc
              rcDecCount := st.rcDecCount + 1
              freeCount  := if newRc == 0 then st.freeCount + 1 else st.freeCount }

/-- Perceus `dup` on a 2-word `TypedRegPair` (`rax` then `rdx`). -/
def dupRegPair (st : MachineState) (tp : TypedRegPair) : MachineState :=
  let st1 := dupWord st (word0Kind tp.policy) tp.pair.rax
  dupWord st1 (word1Kind tp.policy tp.pair.rax) tp.pair.rdx

/-- Perceus `drop` on a 2-word `TypedRegPair` (`rax` then `rdx`). -/
def dropRegPair (st : MachineState) (tp : TypedRegPair) : MachineState :=
  let st1 := dropWord st (word0Kind tp.policy) tp.pair.rax
  dropWord st1 (word1Kind tp.policy tp.pair.rax) tp.pair.rdx

/-- Drop a list of typed roots in order. -/
def dropRoots (st : MachineState) : List TypedWord → MachineState
  | [] => st
  | (k, w) :: rest => dropRoots (dropWord st k w) rest

/-! ### Frame-Depth Invariance Helpers -/

theorem dupWord_frameDepth (st : MachineState) (k : WordKind) (w : Int) :
    (dupWord st k w).frameDepth = st.frameDepth := by
  cases k with
  | scalar => rfl
  | rcPtr =>
      simp only [dupWord]
      cases wordAsAddr w with
      | none => rfl
      | some a =>
          dsimp only
          split <;> rfl

theorem dropWord_frameDepth (st : MachineState) (k : WordKind) (w : Int) :
    (dropWord st k w).frameDepth = st.frameDepth := by
  cases k with
  | scalar => rfl
  | rcPtr =>
      simp only [dropWord]
      cases wordAsAddr w with
      | none => rfl
      | some a =>
          dsimp only
          split <;> rfl

theorem dupRegPair_frameDepth (st : MachineState) (tp : TypedRegPair) :
    (dupRegPair st tp).frameDepth = st.frameDepth := by
  simp only [dupRegPair]
  rw [dupWord_frameDepth, dupWord_frameDepth]

theorem dropRegPair_frameDepth (st : MachineState) (tp : TypedRegPair) :
    (dropRegPair st tp).frameDepth = st.frameDepth := by
  simp only [dropRegPair]
  rw [dropWord_frameDepth, dropWord_frameDepth]

theorem dropRoots_frameDepth (st : MachineState) (dead : List TypedWord) :
    (dropRoots st dead).frameDepth = st.frameDepth := by
  induction dead generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [dropRoots]
      rw [ih, dropWord_frameDepth]

/-! ### Theorems 15–23: Perceus Invariant Preservation (Leak-Freedom, UAF-Freedom, Dup/Drop/Project) -/

/-- Theorem 15: Leak-freedom — when all roots are dropped (`roots = []`), `ExactRc`
    guarantees every heap object has reference count 0 (zero leaked memory). -/
theorem exactRc_implies_no_leak (st : MachineState) (h : ExactRc st []) :
    ∀ a : Nat, st.heap a = 0 := by
  intro a
  exact h a

/-- Theorem 16: UAF-freedom — every live `.rcPtr` root in `roots` points to a heap
    object with `rc ≥ 1`. -/
theorem exactRc_implies_live_root (st : MachineState) (roots : List TypedWord)
    (h : ExactRc st roots) (w : Int) (a : Nat)
    (hmem : (.rcPtr, w) ∈ roots) (haddr : wordAsAddr w = Option.some a) :
    st.heap a ≥ 1 := by
  rw [h a]
  clear h
  induction roots with
  | nil => cases hmem
  | cons hd tl ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · simp [rootCount, haddr]
      · have htl' := ih htl
        simp only [rootCount]
        omega

/-- Theorem 17: `dupWord` on an already-live typed word in `roots` preserves `ExactRc`,
    `FreshAbove`, `NoFaults`, `RootsWellTyped`, and performs zero heap allocations. -/
theorem dupWord_preserves_exactRc (st : MachineState) (roots : List TypedWord)
    (k : WordKind) (w : Int)
    (hinv : PerceusInv st roots)
    (hmem : (k, w) ∈ roots) :
    let st' := dupWord st k w
    PerceusInv st' ((k, w) :: roots) ∧ st'.allocCount = st.allocCount := by
  rcases hinv with ⟨hexact, ⟨hnext, hfresh⟩, hnofault, hwt⟩
  cases k with
  | scalar =>
      refine ⟨⟨?_, ⟨hnext, hfresh⟩, hnofault, ?_⟩, rfl⟩
      · intro a
        simp [dupWord, rootCount, hexact a]
      · intro tw htw
        simp only [List.mem_cons] at htw
        rcases htw with rfl | htl
        · intro hc; cases hc
        · exact hwt tw htl
  | rcPtr =>
      have htw : WordWellTyped (.rcPtr, w) := hwt (.rcPtr, w) hmem
      rcases htw rfl with ⟨a, haddr⟩
      have hlive : st.heap a ≥ 1 := exactRc_implies_live_root st roots hexact w a hmem haddr
      have hrcnz : (st.heap a == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      have ha_lt : a < st.nextAddr :=
        match Nat.lt_or_ge a st.nextAddr with
        | Or.inl hlt => hlt
        | Or.inr hge => absurd (hfresh a hge) (by omega)
      simp only [dupWord, haddr, hrcnz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨?_, ⟨hnext, ?_⟩, hnofault, ?_⟩, trivial⟩
      · intro x
        by_cases hxa : x = a
        · subst hxa
          simp [updateHeap, rootCount, haddr, hexact x]
          omega
        · have hax : (a == x) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq
            exact hxa heq.symm
          simp [updateHeap, hxa, rootCount, haddr, hax, hexact x]
      · intro x hx
        dsimp only at hx
        have hxa : x ≠ a := by omega
        simp [updateHeap, hxa, hfresh x hx]
      · intro tw htw'
        simp only [List.mem_cons] at htw'
        rcases htw' with rfl | htl
        · exact htw
        · exact hwt tw htl

/-- Theorem 18: `dropWord` on the head word of `(k, w) :: rest` preserves `ExactRc st' rest`,
    `FreshAbove`, `NoFaults`, `RootsWellTyped`, and performs zero heap allocations. -/
theorem dropWord_preserves_exactRc (st : MachineState) (rest : List TypedWord)
    (k : WordKind) (w : Int)
    (hinv : PerceusInv st ((k, w) :: rest)) :
    let st' := dropWord st k w
    PerceusInv st' rest ∧ st'.allocCount = st.allocCount := by
  rcases hinv with ⟨hexact, ⟨hnext, hfresh⟩, hnofault, hwt⟩
  have hwt_rest : RootsWellTyped rest := fun tw htw => hwt tw (List.mem_cons_of_mem _ htw)
  cases k with
  | scalar =>
      refine ⟨⟨?_, ⟨hnext, hfresh⟩, hnofault, hwt_rest⟩, rfl⟩
      intro a
      have ha := hexact a
      simp [dropWord, rootCount] at ha ⊢
      exact ha
  | rcPtr =>
      have htw : WordWellTyped (.rcPtr, w) := hwt (.rcPtr, w) (List.mem_cons_self ..)
      rcases htw rfl with ⟨a, haddr⟩
      have hlive : st.heap a ≥ 1 :=
        exactRc_implies_live_root st ((.rcPtr, w) :: rest) hexact w a (List.mem_cons_self ..) haddr
      have hrcnz : (st.heap a == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      have ha_lt : a < st.nextAddr :=
        match Nat.lt_or_ge a st.nextAddr with
        | Or.inl hlt => hlt
        | Or.inr hge => absurd (hfresh a hge) (by omega)
      simp only [dropWord, haddr, hrcnz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨?_, ⟨hnext, ?_⟩, hnofault, hwt_rest⟩, trivial⟩
      · intro x
        have hx := hexact x
        by_cases hxa : x = a
        · subst hxa
          simp only [rootCount, haddr, beq_self_eq_true, ↓reduceIte] at hx
          simp only [updateHeap, beq_self_eq_true, ↓reduceIte]
          omega
        · have hax : (a == x) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq
            exact hxa heq.symm
          simp only [rootCount, haddr, hax, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hx
          simp [updateHeap, hxa, hx]
      · intro x hx
        dsimp only at hx
        have hxa : x ≠ a := by omega
        simp [updateHeap, hxa, hfresh x hx]

/-- Helper: `dropRoots` preserves `PerceusInv` and `allocCount` over any prefix of roots. -/
theorem dropRoots_preserves_exactRc (st : MachineState) (dead live : List TypedWord)
    (hinv : PerceusInv st (dead ++ live)) :
    let st' := dropRoots st dead
    PerceusInv st' live ∧ st'.allocCount = st.allocCount := by
  induction dead generalizing st with
  | nil => exact ⟨hinv, rfl⟩
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [List.cons_append] at hinv
      have h1 := dropWord_preserves_exactRc st (tl ++ live) k w hinv
      have h2 := ih (dropWord st k w) h1.1
      refine ⟨h2.1, ?_⟩
      rw [dropRoots]
      rw [h2.2, h1.2]

/-- Theorem 19: `dupRegPair` on a live `TypedRegPair` (whose words belong to `roots`)
    preserves `PerceusInv` with `pairRoots tp` added (word 1 then word 0),
    and performs zero heap allocations. -/
theorem dupRegPair_preserves_exactRc (st : MachineState) (roots : List TypedWord)
    (tp : TypedRegPair)
    (hinv : PerceusInv st roots)
    (hm0 : (word0Kind tp.policy, tp.pair.rax) ∈ roots)
    (hm1 : (word1Kind tp.policy tp.pair.rax, tp.pair.rdx) ∈ roots) :
    let st' := dupRegPair st tp
    PerceusInv st' ((word1Kind tp.policy tp.pair.rax, tp.pair.rdx) ::
                    (word0Kind tp.policy, tp.pair.rax) :: roots) ∧
    st'.allocCount = st.allocCount := by
  have h1 := dupWord_preserves_exactRc st roots (word0Kind tp.policy) tp.pair.rax hinv hm0
  have hm1' : (word1Kind tp.policy tp.pair.rax, tp.pair.rdx) ∈
      (word0Kind tp.policy, tp.pair.rax) :: roots := List.mem_cons_of_mem _ hm1
  have h2 := dupWord_preserves_exactRc (dupWord st (word0Kind tp.policy) tp.pair.rax)
      ((word0Kind tp.policy, tp.pair.rax) :: roots)
      (word1Kind tp.policy tp.pair.rax) tp.pair.rdx h1.1 hm1'
  refine ⟨h2.1, ?_⟩
  simp only [dupRegPair]
  rw [h2.2, h1.2]

/-- Theorem 20: `dropRegPair` on `pairRoots tp ++ rest` preserves `PerceusInv st' rest`
    and performs zero heap allocations. -/
theorem dropRegPair_preserves_exactRc (st : MachineState) (rest : List TypedWord)
    (tp : TypedRegPair)
    (hinv : PerceusInv st (pairRoots tp ++ rest)) :
    let st' := dropRegPair st tp
    PerceusInv st' rest ∧ st'.allocCount = st.allocCount := by
  simp only [pairRoots, List.cons_append, List.nil_append] at hinv
  have h1 := dropWord_preserves_exactRc st ((word1Kind tp.policy tp.pair.rax, tp.pair.rdx) :: rest)
      (word0Kind tp.policy) tp.pair.rax hinv
  have h2 := dropWord_preserves_exactRc (dropWord st (word0Kind tp.policy) tp.pair.rax)
      rest (word1Kind tp.policy tp.pair.rax) tp.pair.rdx h1.1
  refine ⟨h2.1, ?_⟩
  simp only [dropRegPair]
  rw [h2.2, h1.2]

/-- Helper: `PerceusInv` is invariant under swapping the top two roots. -/
theorem perceusInv_swap_top2 (st : MachineState) (x y : TypedWord) (rest : List TypedWord)
    (hinv : PerceusInv st (x :: y :: rest)) :
    PerceusInv st (y :: x :: rest) := by
  rcases hinv with ⟨hexact, hfresh, hnofault, hwt⟩
  refine ⟨?_, hfresh, hnofault, ?_⟩
  · intro a
    have ha := hexact a
    simp only [rootCount] at ha ⊢
    omega
  · intro tw htw
    simp only [List.mem_cons] at htw
    rcases htw with h1 | h2 | htl
    · rw [h1]; exact hwt y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [h2]; exact hwt x (List.mem_cons_self ..)
    · exact hwt tw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl))

/-- Theorem 21: Duplicating then immediately dropping a live `TypedRegPair` restores the
    exact heap (`st'.heap = st.heap`), preserves `PerceusInv st' roots`, and allocates 0 boxes. -/
theorem dup_then_drop_regPair_heap_id (st : MachineState) (roots : List TypedWord)
    (tp : TypedRegPair)
    (hinv : PerceusInv st roots)
    (hm0 : (word0Kind tp.policy, tp.pair.rax) ∈ roots)
    (hm1 : (word1Kind tp.policy tp.pair.rax, tp.pair.rdx) ∈ roots) :
    let st1 := dupRegPair st tp
    let st2 := dropRegPair st1 tp
    st2.heap = st.heap ∧ PerceusInv st2 roots ∧ st2.allocCount = st.allocCount := by
  have hdup := dupRegPair_preserves_exactRc st roots tp hinv hm0 hm1
  have hswap := perceusInv_swap_top2 (dupRegPair st tp)
      (word1Kind tp.policy tp.pair.rax, tp.pair.rdx)
      (word0Kind tp.policy, tp.pair.rax) roots hdup.1
  have hdrop := dropRegPair_preserves_exactRc (dupRegPair st tp) roots tp hswap
  refine ⟨?_, hdrop.1, ?_⟩
  · funext a
    rw [hdrop.1.1 a, hinv.1 a]
  · rw [hdrop.2, hdup.2]

/-- Theorem 22: Projecting word 0 (`rax`) from a `TypedRegPair` and dropping word 1 (`rdx`)
    preserves `PerceusInv` on `[(word0Kind, rax)] ++ rest` with zero heap allocations. -/
theorem project_word0_drop_word1_preserves_exactRc (st : MachineState) (rest : List TypedWord)
    (tp : TypedRegPair)
    (hinv : PerceusInv st (pairRoots tp ++ rest)) :
    let st' := dropWord st (word1Kind tp.policy tp.pair.rax) tp.pair.rdx
    PerceusInv st' ((word0Kind tp.policy, tp.pair.rax) :: rest) ∧
    st'.allocCount = st.allocCount := by
  simp only [pairRoots, List.cons_append, List.nil_append] at hinv
  have hswap := perceusInv_swap_top2 st
      (word0Kind tp.policy, tp.pair.rax)
      (word1Kind tp.policy tp.pair.rax, tp.pair.rdx) rest hinv
  exact dropWord_preserves_exactRc st ((word0Kind tp.policy, tp.pair.rax) :: rest)
      (word1Kind tp.policy tp.pair.rax) tp.pair.rdx hswap

/-- Theorem 23: Projecting word 1 (`rdx`) from a `TypedRegPair` and dropping word 0 (`rax`)
    preserves `PerceusInv` on `[(word1Kind, rdx)] ++ rest` with zero heap allocations. -/
theorem project_word1_drop_word0_preserves_exactRc (st : MachineState) (rest : List TypedWord)
    (tp : TypedRegPair)
    (hinv : PerceusInv st (pairRoots tp ++ rest)) :
    let st' := dropWord st (word0Kind tp.policy) tp.pair.rax
    PerceusInv st' ((word1Kind tp.policy tp.pair.rax, tp.pair.rdx) :: rest) ∧
    st'.allocCount = st.allocCount := by
  simp only [pairRoots, List.cons_append, List.nil_append] at hinv
  exact dropWord_preserves_exactRc st ((word1Kind tp.policy tp.pair.rax, tp.pair.rdx) :: rest)
      (word0Kind tp.policy) tp.pair.rax hinv

/-! ## Section 5: Direct Calls, Tail Calls, and `S1Word` Retagging -/

/-- Callee body operations on an owned 2-word register-pair argument `(rax, rdx)`,
    returning a 2-word `TypedRegPair` directly in `(rax, rdx)`. -/
inductive CalleeBody where
  /-- Passthrough: returns `(rax, rdx)` unchanged with the same policy. -/
  | passthrough
  /-- Drops incoming pair and returns a fresh all-scalar `(w0, w1)` pair. -/
  | dropAndConstScalar (w0 w1 : Int)
  /-- Drops word 1 (`rdx`), keeps word 0 (`rax`), and pairs with scalar `c`. -/
  | keepW0PairScalar (c : Int)
  /-- Drops word 0 (`rax`), keeps word 1 (`rdx`), and tags it with `S1_PAIR_TAG_ZERO` (`tag = 0`
      when word 1 was `.rcPtr`, or `tag = 1` when word 1 was `.scalar`). -/
  | wrapW1AsTagZero
  deriving DecidableEq, Repr

/-- Execute a `CalleeBody` on an owned `TypedRegPair` in `(rax, rdx)`. -/
def execCalleeBody (st : MachineState) (arg : TypedRegPair) (body : CalleeBody) :
    MachineState × TypedRegPair :=
  match body with
  | .passthrough => (st, arg)
  | .dropAndConstScalar w0 w1 =>
      let st1 := dropRegPair st arg
      constructScalarPair st1 w0 w1 .none
  | .keepW0PairScalar c =>
      let st1 := dropWord st (word1Kind arg.policy arg.pair.rax) arg.pair.rdx
      let outPol := match word0Kind arg.policy with
        | .rcPtr  => PairRcPolicy.w0Rc
        | .scalar => PairRcPolicy.none
      constructScalarPair st1 arg.pair.rax c outPol
  | .wrapW1AsTagZero =>
      let st1 := dropWord st (word0Kind arg.policy) arg.pair.rax
      let tag : Int := match word1Kind arg.policy arg.pair.rax with
        | .rcPtr  => 0
        | .scalar => 1
      constructS1Word st1 tag arg.pair.rdx .tagZero

/-- Helper: every `CalleeBody` preserves `PerceusInv`, `allocCount`, and `frameDepth`
    when given an owned `TypedRegPair` ahead of `callerRoots`. -/
theorem execCalleeBody_preserves_inv (st : MachineState) (callerRoots : List TypedWord)
    (arg : TypedRegPair) (body : CalleeBody)
    (hinv : PerceusInv st (pairRoots arg ++ callerRoots)) :
    let (st', ret) := execCalleeBody st arg body
    PerceusInv st' (pairRoots ret ++ callerRoots) ∧
    st'.allocCount = st.allocCount ∧
    st'.frameDepth = st.frameDepth := by
  cases body with
  | passthrough =>
      exact ⟨hinv, rfl, rfl⟩
  | dropAndConstScalar w0 w1 =>
      have hdrop := dropRegPair_preserves_exactRc st callerRoots arg hinv
      rcases hdrop with ⟨⟨hexact, hfresh, hnofault, hwt⟩, halloc⟩
      have hdepth := dropRegPair_frameDepth st arg
      refine ⟨⟨?_, hfresh, hnofault, ?_⟩, halloc, hdepth⟩
      · intro a
        simp [pairRoots, word0Kind, word1Kind, rootCount, hexact a]
      · intro tw htw
        simp only [pairRoots, word0Kind, word1Kind, List.cons_append, List.nil_append,
          List.mem_cons] at htw
        rcases htw with rfl | rfl | htl
        · intro hc; cases hc
        · intro hc; cases hc
        · exact hwt tw htl
  | keepW0PairScalar c =>
      have hproj := project_word0_drop_word1_preserves_exactRc st callerRoots arg hinv
      rcases hproj with ⟨⟨hexact, hfresh, hnofault, hwt⟩, halloc⟩
      have hdepth := dropWord_frameDepth st (word1Kind arg.policy arg.pair.rax) arg.pair.rdx
      cases hk0 : word0Kind arg.policy with
      | scalar =>
          dsimp only [execCalleeBody, constructScalarPair]
          rw [hk0]
          dsimp only
          refine ⟨⟨?_, hfresh, hnofault, ?_⟩, halloc, hdepth⟩
          · intro a
            have ha := hexact a
            rw [hk0] at ha
            simp only [rootCount, Nat.zero_add] at ha
            simp only [pairRoots, word0Kind, word1Kind, List.cons_append, List.nil_append,
              rootCount, Nat.zero_add]
            exact ha
          · intro tw htw
            simp only [pairRoots, word0Kind, word1Kind, List.cons_append, List.nil_append,
              List.mem_cons] at htw
            rcases htw with rfl | rfl | htl
            · intro hc; cases hc
            · intro hc; cases hc
            · exact hwt tw (List.mem_cons_of_mem _ htl)
      | rcPtr =>
          dsimp only [execCalleeBody, constructScalarPair]
          rw [hk0]
          dsimp only
          refine ⟨⟨?_, hfresh, hnofault, ?_⟩, halloc, hdepth⟩
          · intro a
            have ha := hexact a
            rw [hk0] at ha
            simp only [pairRoots, word0Kind, word1Kind, List.cons_append, List.nil_append,
              rootCount] at ha ⊢
            omega
          · intro tw htw
            simp only [pairRoots, word0Kind, word1Kind, List.cons_append, List.nil_append,
              List.mem_cons] at htw
            rcases htw with rfl | rfl | htl
            · exact hwt (.rcPtr, arg.pair.rax) (by rw [← hk0]; exact List.mem_cons_self ..)
            · intro hc; cases hc
            · exact hwt tw (List.mem_cons_of_mem _ htl)
  | wrapW1AsTagZero =>
      have hproj := project_word1_drop_word0_preserves_exactRc st callerRoots arg hinv
      rcases hproj with ⟨⟨hexact, hfresh, hnofault, hwt⟩, halloc⟩
      have hdepth := dropWord_frameDepth st (word0Kind arg.policy) arg.pair.rax
      cases hk1 : word1Kind arg.policy arg.pair.rax with
      | scalar =>
          dsimp only [execCalleeBody, constructS1Word, s1WordToRegPair]
          rw [hk1]
          dsimp only
          refine ⟨⟨?_, hfresh, hnofault, ?_⟩, halloc, hdepth⟩
          · intro a
            have ha := hexact a
            rw [hk1] at ha
            simp only [rootCount, Nat.zero_add] at ha
            have h10 : ((1 : Int) == 0) = false := rfl
            simp only [pairRoots, word0Kind, word1Kind, h10, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, rootCount, Nat.zero_add]
            exact ha
          · intro tw htw
            have h10 : ((1 : Int) == 0) = false := rfl
            simp only [pairRoots, word0Kind, word1Kind, h10, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.mem_cons] at htw
            rcases htw with rfl | rfl | htl
            · intro hc; cases hc
            · intro hc; cases hc
            · exact hwt tw (List.mem_cons_of_mem _ htl)
      | rcPtr =>
          dsimp only [execCalleeBody, constructS1Word, s1WordToRegPair]
          rw [hk1]
          dsimp only
          refine ⟨⟨?_, hfresh, hnofault, ?_⟩, halloc, hdepth⟩
          · intro a
            have ha := hexact a
            rw [hk1] at ha
            simp only [pairRoots, word0Kind, word1Kind, beq_self_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, rootCount] at ha ⊢
            omega
          · intro tw htw
            simp only [pairRoots, word0Kind, word1Kind, beq_self_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.mem_cons] at htw
            rcases htw with rfl | rfl | htl
            · intro hc; cases hc
            · exact hwt (.rcPtr, arg.pair.rdx) (by rw [← hk1]; exact List.mem_cons_self ..)
            · exact hwt tw (List.mem_cons_of_mem _ htl)

/-- Direct call passing an **owned** 2-word `TypedRegPair` in `(rax, rdx)`:
    pushes a call frame (`frameDepth + 1`), executes `body`, and pops the frame on return. -/
def execDirectCallOwned (st : MachineState) (arg : TypedRegPair) (body : CalleeBody) :
    MachineState × TypedRegPair :=
  let stEnter := { st with frameDepth := st.frameDepth + 1 }
  let (stBody, ret) := execCalleeBody stEnter arg body
  let stExit := { stBody with frameDepth := stBody.frameDepth - 1 }
  (stExit, ret)

/-- Direct call passing a **borrowed** 2-word `TypedRegPair` in `(rax, rdx)`:
    caller retains ownership of `arg` (dups for the callee's owned view so caller
    keeps `pairRoots arg` live across the call). -/
def execDirectCallBorrowed (st : MachineState) (arg : TypedRegPair) (body : CalleeBody) :
    MachineState × TypedRegPair :=
  let stDup := dupRegPair st arg
  execDirectCallOwned stDup arg body

/-- Tail call (`jmp` in register-pair ABI):
    drops all dead caller-local roots BEFORE jumping, transfers the owned `TypedRegPair`
    directly in `(rax, rdx)` with ZERO frame push/pop (`frameDepth` strictly constant),
    and returns the callee's `TypedRegPair` directly to the original caller. -/
def execTailCall (st : MachineState) (deadLocals : List TypedWord)
    (arg : TypedRegPair) (body : CalleeBody) : MachineState × TypedRegPair :=
  let stClean := dropRoots st deadLocals
  execCalleeBody stClean arg body

/-- Execute a chain of `n` consecutive tail calls, each with its own dead caller locals
    and callee body, passing the `(rax, rdx)` register pair directly from stage to stage. -/
def execTailCallChain (st : MachineState) (arg : TypedRegPair) :
    List (List TypedWord × CalleeBody) → MachineState × TypedRegPair
  | [] => (st, arg)
  | (dead, body) :: rest =>
      let (st1, ret1) := execTailCall st dead arg body
      execTailCallChain st1 ret1 rest

/-- Retag an `S1Word` from one scalar-payload tag to another scalar-payload tag in place. -/
def retagS1WordScalar (st : MachineState) (w : S1Word) (newTag : Int) (pol : PairRcPolicy) :
    MachineState × TypedRegPair :=
  (st, { pair := s1WordToRegPair { tag := newTag, val := w.val }, policy := pol })

/-! ### Theorems 24–28: Direct Calls, Tail Calls, Tail-Call Chains, and Scalar Retagging -/

/-- Theorem 24: Direct call with an owned 2-word `TypedRegPair` preserves `PerceusInv`,
    restores `frameDepth`, and performs zero heap box allocations. -/
theorem directCall_owned_preserves_exactRc_and_zero_boxing
    (st : MachineState) (callerRoots : List TypedWord)
    (arg : TypedRegPair) (body : CalleeBody)
    (hinv : PerceusInv st (pairRoots arg ++ callerRoots)) :
    let (st', ret) := execDirectCallOwned st arg body
    PerceusInv st' (pairRoots ret ++ callerRoots) ∧
    st'.allocCount = st.allocCount ∧
    st'.frameDepth = st.frameDepth := by
  have hEnter : PerceusInv { st with frameDepth := st.frameDepth + 1 }
      (pairRoots arg ++ callerRoots) := hinv
  have hBody := execCalleeBody_preserves_inv { st with frameDepth := st.frameDepth + 1 }
      callerRoots arg body hEnter
  dsimp only [execDirectCallOwned]
  rcases hBody with ⟨hinv', halloc', hdepth'⟩
  refine ⟨hinv', halloc', ?_⟩
  change (execCalleeBody { st with frameDepth := st.frameDepth + 1 } arg body).1.frameDepth =
    st.frameDepth + 1 at hdepth'
  change (execCalleeBody { st with frameDepth := st.frameDepth + 1 } arg body).1.frameDepth - 1 =
    st.frameDepth
  omega

/-- Theorem 25: Direct call with a borrowed 2-word `TypedRegPair` preserves both the
    returned `TypedRegPair` and the caller's original `pairRoots arg` in `PerceusInv`,
    restores `frameDepth`, and performs zero heap box allocations. -/
theorem directCall_borrowed_preserves_exactRc_and_zero_boxing
    (st : MachineState) (callerRoots : List TypedWord)
    (arg : TypedRegPair) (body : CalleeBody)
    (hinv : PerceusInv st (pairRoots arg ++ callerRoots)) :
    let (st', ret) := execDirectCallBorrowed st arg body
    PerceusInv st' (pairRoots ret ++ pairRoots arg ++ callerRoots) ∧
    st'.allocCount = st.allocCount ∧
    st'.frameDepth = st.frameDepth := by
  have hm0 : (word0Kind arg.policy, arg.pair.rax) ∈ pairRoots arg ++ callerRoots := by
    simp [pairRoots]
  have hm1 : (word1Kind arg.policy arg.pair.rax, arg.pair.rdx) ∈ pairRoots arg ++ callerRoots := by
    simp [pairRoots]
  have hdup := dupRegPair_preserves_exactRc st (pairRoots arg ++ callerRoots) arg hinv hm0 hm1
  have hswap := perceusInv_swap_top2 (dupRegPair st arg)
      (word1Kind arg.policy arg.pair.rax, arg.pair.rdx)
      (word0Kind arg.policy, arg.pair.rax) (pairRoots arg ++ callerRoots) hdup.1
  have hcall := directCall_owned_preserves_exactRc_and_zero_boxing
      (dupRegPair st arg) (pairRoots arg ++ callerRoots) arg body hswap
  have hdepthDup := dupRegPair_frameDepth st arg
  dsimp only [execDirectCallBorrowed]
  rcases hcall with ⟨hinv', halloc', hdepth'⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc]
    exact hinv'
  · exact halloc'.trans hdup.2
  · exact hdepth'.trans hdepthDup

/-- Theorem 26: Tail call (`execTailCall`) drops dead caller locals, preserves `PerceusInv`
    across the register-pair handoff, keeps `frameDepth` strictly constant (no stack growth),
    and performs zero heap box allocations. -/
theorem tailCall_preserves_exactRc_and_zero_boxing
    (st : MachineState) (deadLocals callerRoots : List TypedWord)
    (arg : TypedRegPair) (body : CalleeBody)
    (hinv : PerceusInv st (deadLocals ++ pairRoots arg ++ callerRoots)) :
    let (st', ret) := execTailCall st deadLocals arg body
    PerceusInv st' (pairRoots ret ++ callerRoots) ∧
    st'.allocCount = st.allocCount ∧
    st'.frameDepth = st.frameDepth := by
  have hinv' : PerceusInv st (deadLocals ++ (pairRoots arg ++ callerRoots)) := by
    simpa [List.append_assoc] using hinv
  have hclean := dropRoots_preserves_exactRc st deadLocals (pairRoots arg ++ callerRoots) hinv'
  have hdepthClean := dropRoots_frameDepth st deadLocals
  have hbody := execCalleeBody_preserves_inv (dropRoots st deadLocals) callerRoots arg body hclean.1
  dsimp only [execTailCall]
  rcases hbody with ⟨hinv2, halloc2, hdepth2⟩
  exact ⟨hinv2, halloc2.trans hclean.2, hdepth2.trans hdepthClean⟩

/-- Theorem 27: Inductive preservation across an arbitrary-length chain of tail calls.
    Every hop maintains `PerceusInv`, constant `frameDepth`, and zero heap boxing. -/
theorem tailCallChain_preserves_invariants
    (st : MachineState) (callerRoots : List TypedWord)
    (arg : TypedRegPair) (bodies : List CalleeBody)
    (hinv : PerceusInv st (pairRoots arg ++ callerRoots)) :
    let chain := bodies.map (fun b => ([], b))
    let (st', ret) := execTailCallChain st arg chain
    PerceusInv st' (pairRoots ret ++ callerRoots) ∧
    st'.allocCount = st.allocCount ∧
    st'.frameDepth = st.frameDepth := by
  induction bodies generalizing st arg with
  | nil =>
      exact ⟨hinv, rfl, rfl⟩
  | cons b bs ih =>
      have hstep := tailCall_preserves_exactRc_and_zero_boxing st [] callerRoots arg b hinv
      rcases hstep with ⟨hinv1, halloc1, hdepth1⟩
      have hrest := ih (execTailCall st [] arg b).1 (execTailCall st [] arg b).2 hinv1
      dsimp only [List.map_cons, execTailCallChain]
      rcases hrest with ⟨hinv2, halloc2, hdepth2⟩
      exact ⟨hinv2, halloc2.trans halloc1, hdepth2.trans hdepth1⟩

/-- Theorem 28: Retagging an `S1Word` between two scalar-payload tags (where `word1Kind = .scalar`
    both before and after) performs zero RC inc/dec ops, zero heap allocations, and preserves
    `PerceusInv`. -/
theorem s1Word_retag_scalar_to_scalar_zero_rc
    (st : MachineState) (rest : List TypedWord)
    (w : S1Word) (newTag : Int) (pol : PairRcPolicy)
    (htagged : isTaggedPolicy pol = true)
    (hOldScalar : word1Kind pol w.tag = .scalar)
    (hNewScalar : word1Kind pol newTag = .scalar)
    (hinv : PerceusInv st (pairRoots { pair := s1WordToRegPair w, policy := pol } ++ rest)) :
    let (st', tp') := retagS1WordScalar st w newTag pol
    PerceusInv st' (pairRoots tp' ++ rest) ∧
    st'.rcIncCount = st.rcIncCount ∧
    st'.rcDecCount = st.rcDecCount ∧
    st'.allocCount = st.allocCount := by
  have hw0 : word0Kind pol = .scalar := tagged_policy_word0_always_scalar pol htagged
  rcases hinv with ⟨hexact, hfresh, hnofault, hwt⟩
  dsimp only [retagS1WordScalar, s1WordToRegPair]
  refine ⟨⟨?_, hfresh, hnofault, ?_⟩, rfl, rfl, rfl⟩
  · intro a
    have ha := hexact a
    simp only [pairRoots, s1WordToRegPair, hw0, hOldScalar, List.cons_append, List.nil_append,
      rootCount] at ha
    simp only [pairRoots, hw0, hNewScalar, List.cons_append, List.nil_append, rootCount]
    exact ha
  · intro tw htw
    simp only [pairRoots, hw0, hNewScalar, List.cons_append, List.nil_append, List.mem_cons] at htw
    rcases htw with rfl | rfl | htl
    · intro hc; cases hc
    · intro hc; cases hc
    · exact hwt tw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl))

/-! ## Section 6: Fail-Closed Negative-Control Counterexample Theorems -/

/-- Helper state with a single live heap object at address 1 (`rc = 1`). -/
def stateOneLive : MachineState :=
  { heap       := fun a => if a == 1 then 1 else 0
    nextAddr   := 2
    allocCount := 1
    freeCount  := 0
    rcIncCount := 0
    rcDecCount := 0
    uafFault   := false
    frameDepth := 0 }

/-- Helper state with two live heap objects at addresses 1 and 2 (`rc = 1` each). -/
def stateTwoLive : MachineState :=
  { heap       := fun a => if a == 1 || a == 2 then 1 else 0
    nextAddr   := 3
    allocCount := 2
    freeCount  := 0
    rcIncCount := 0
    rcDecCount := 0
    uafFault   := false
    frameDepth := 0 }

/-- Theorem 29 (Negative Control 1): Misclassifying a register pair whose `rdx` holds an
    owned heap pointer (addr 1) as `.none` instead of `.w1Rc` leaks addr 1 upon drop
    (`heap 1 = 1 ≠ 0`, violating `ExactRc st' []`). -/
theorem neg_misclassify_rcPtr_as_scalar_leaks :
    let wrongTp : TypedRegPair := { pair := { rax := 7, rdx := 1 }, policy := .none }
    let st' := dropRegPair stateOneLive wrongTp
    st'.heap 1 = 1 ∧ ¬ ExactRc st' [] := by
  constructor
  · rfl
  · intro h
    have h1 := h 1
    simp [dropRegPair, dropWord, word0Kind, word1Kind, stateOneLive, rootCount] at h1

/-- Theorem 30 (Negative Control 2): Misclassifying a scalar immediate (`rdx = 42`, unallocated)
    as `.w1Rc` instead of `.none` triggers a UAF/wild-pointer fault on drop (`uafFault = true`). -/
theorem neg_misclassify_scalar_as_rcPtr_wild_fault :
    let wrongTp : TypedRegPair := { pair := { rax := 0, rdx := 42 }, policy := .w1Rc }
    let st' := dropRegPair stateOneLive wrongTp
    st'.uafFault = true ∧ ¬ NoFaults st' := by
  constructor
  · rfl
  · intro h
    simp [NoFaults, dropRegPair, dropWord, word0Kind, word1Kind, wordAsAddr, stateOneLive] at h

/-- Theorem 31 (Negative Control 3): Dropping an `S1Word { tag := 0, val := 1 }` (where
    `tag = 0` carries an owned `RC_PTR` at addr 1) under `.tagNz` instead of `.tagZero`
    fails to decrement addr 1, leaking it (`heap 1 = 1 ≠ 0`). -/
theorem neg_wrong_s1Word_tag_policy_leaks_on_tagZero :
    let wrongTp : TypedRegPair :=
      { pair := s1WordToRegPair { tag := 0, val := 1 }, policy := .tagNz }
    let st' := dropRegPair stateOneLive wrongTp
    st'.heap 1 = 1 ∧ ¬ ExactRc st' [] := by
  constructor
  · rfl
  · intro h
    have h1 := h 1
    simp [dropRegPair, dropWord, s1WordToRegPair, word0Kind, word1Kind, stateOneLive,
      rootCount] at h1

/-- Theorem 32 (Negative Control 4): Dropping an error-tagged `S1Word { tag := 1, val := 0 }`
    (scalar error payload 0) under `.w1Rc` instead of `.tagZero` triggers a UAF/null-deref
    fault (`uafFault = true`). -/
theorem neg_wrong_s1Word_tag_policy_uaf_on_error_tag :
    let wrongTp : TypedRegPair :=
      { pair := s1WordToRegPair { tag := 1, val := 0 }, policy := .w1Rc }
    let st' := dropRegPair stateOneLive wrongTp
    st'.uafFault = true ∧ ¬ NoFaults st' := by
  constructor
  · rfl
  · intro h
    simp [NoFaults, dropRegPair, dropWord, s1WordToRegPair, word0Kind, word1Kind,
      wordAsAddr, stateOneLive] at h

/-- Theorem 33 (Negative Control 5): A buggy tail call that forgets to drop a dead
    caller-local RC pointer (addr 2) before jumping leaves addr 2 leaked after the callee
    returns a scalar pair (`heap 2 = 1 ≠ 0`, violating `ExactRc st' (pairRoots ret)`). -/
theorem neg_tailCall_forgetting_dead_local_drop_leaks :
    let arg : TypedRegPair := { pair := { rax := 0, rdx := 1 }, policy := .tagZero }
    -- Buggy tail call passes `deadLocals := []` instead of `[(.rcPtr, 2)]`.
    let (st', ret) := execTailCall stateTwoLive [] arg (.dropAndConstScalar 9 9)
    st'.heap 2 = 1 ∧ ¬ ExactRc st' (pairRoots ret) := by
  constructor
  · rfl
  · intro h
    have h2 := h 2
    simp [dropRoots, dropRegPair, dropWord, pairRoots, word0Kind, word1Kind, wordAsAddr,
      updateHeap, stateTwoLive, rootCount] at h2

/-- Theorem 34 (Negative Control 6): Double-dropping an `.owned` argument after a direct
    call whose callee already consumed it triggers a double-free/UAF fault (`uafFault = true`). -/
theorem neg_double_drop_owned_arg_after_directCall_uaf :
    let arg : TypedRegPair := { pair := { rax := 0, rdx := 1 }, policy := .tagZero }
    let (stAfterCall, _) := execDirectCallOwned stateOneLive arg (.dropAndConstScalar 5 6)
    let stDoubleDrop := dropRegPair stAfterCall arg
    stDoubleDrop.uafFault = true ∧ ¬ NoFaults stDoubleDrop := by
  constructor
  · rfl
  · intro h
    simp [NoFaults, dropRegPair, dropWord, word0Kind, word1Kind, wordAsAddr, updateHeap,
      stateOneLive] at h

end ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound

#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.s1Word_regPair_roundtrip
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.tagged_policy_word0_always_scalar
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.scalarPair_strictly_fewer_allocs_than_boxed
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.dupRegPair_preserves_exactRc
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.dropRegPair_preserves_exactRc
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.dup_then_drop_regPair_heap_id
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.directCall_owned_preserves_exactRc_and_zero_boxing
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.directCall_borrowed_preserves_exactRc_and_zero_boxing
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.tailCall_preserves_exactRc_and_zero_boxing
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.tailCallChain_preserves_invariants
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.s1Word_retag_scalar_to_scalar_zero_rc
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.neg_misclassify_rcPtr_as_scalar_leaks
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.neg_misclassify_scalar_as_rcPtr_wild_fault
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.neg_wrong_s1Word_tag_policy_leaks_on_tagZero
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.neg_wrong_s1Word_tag_policy_uaf_on_error_tag
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.neg_tailCall_forgetting_dead_local_drop_leaks
#print axioms ZedVerify.BeyondPerceusScalarTupleRegPairAbiSound.neg_double_drop_owned_arg_after_directCall_uaf
