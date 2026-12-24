/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus #7 / Risav Karna #1 Opt-In `@inPlace` (`fip`) Contract Verifier
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/InPlaceContractFipSound.lean

  Self-contained, zero-import, zero-`sorry`, zero-`admit`, zero-custom-axiom
  formal soundness proof for the opt-in `@inPlace` (`fip` / Fully In-Place)
  static contract verifier over a typed functional / Low-ZIR calculus with
  static linearity/uniqueness (`Card == 1`), borrowed read-only references,
  and typed `TryReuse` token matching:

    Part 1 — Heap Model, Pure Values, UniqueTree / ReadOnlyTree Ownership & Frames
      * `uniqueTree_rc_one`
      * `uniqueTree_nodup`
      * `uniqueTree_frame`
      * `readOnlyTree_frame`
      * `uniqueTree_readBack`
      * `heapOccupiedCount_eq_of_pointwise`
      * `heapLiveCount_eq_of_pointwise`

    Part 2 — Typed Functional / Low-ZIR Calculus, Static `@inPlace` Verifier & Semantics
      * Static cardinality lattice (`Card`: `scalar`, `unique`, `borrowed`, `shared`)
      * Linear `TryReuse` token context (`TokCtx`) with size-class matching (`SizeClass`)
      * Computable `@inPlace` verifier (`checkFipExpr`, `checkFipFn`)
      * Pure immutable evaluator (`evalPure`, `evalPureFn`)
      * Low-ZIR FIP operational evaluator (`evalFip`, `evalFipFn`) with explicit
        `allocs`, `frees`, `cowCopies`, `reuses`, and `inPlaceUpdates` counters

    Part 3 — Core Soundness: Zero Heap Growth, Zero COW Copies & Bit-Identical Pure Semantics
      * `fip_expr_sound`
      * `fip_fn_sound`
      * `fip_fn_zero_alloc_and_zero_cow`
      * `fip_fn_zero_heap_growth`
      * `fip_fn_pure_bit_identical`
      * `fip_fn_composition_sound`

    Part 4 — Verified Concrete `@inPlace` Programs (Executable Kernel Checks)
      * `bumpLeafFn_verified` (in-place `Card == 1` payload update)
      * `mapTreeInPlaceFn_verified` (recursive `Dismantle` + `TryReuse` across all 3 size classes)
      * `mirrorTreeInPlaceFn_verified` (recursive binary tree mirror with child swap in place)

    Part 5 — Fail-Closed Negative-Control Counterexample Theorems
      * `neg_shared_dismantle_triggers_cow`
      * `neg_shared_dismantle_rejected_by_verifier`
      * `neg_size_mismatch_reuse_rejected_and_allocates`
      * `neg_fresh_alloc_rejected_and_grows_heap`
      * `neg_duplicate_unique_var_rejected`
      * `neg_leaked_reuse_token_rejected`
      * `neg_branch_imbalance_rejected`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/InPlaceContractFipSound.lean
-/

namespace ZedVerify.InPlaceContractFipSound

/-! ============================================================================
    Part 1: Heap Model, Pure Values, UniqueTree / ReadOnlyTree Ownership & Frames
    ============================================================================ -/

/-- Heap cell address. -/
abbrev Addr := Nat

/-- Size class of a heap-allocated constructor/record cell:
    - `s0`: leaf/record (0 child pointers + tag + scalar payload)
    - `s1`: unary node (1 child pointer + tag + scalar payload, e.g. `List.cons`)
    - `s2`: binary node (2 child pointers + tag + scalar payload, e.g. `Tree.node`) -/
inductive SizeClass where
  | s0
  | s1
  | s2
  deriving DecidableEq, Repr

/-- Pure immutable mathematical value (reference denotation with zero heap/mutation). -/
inductive PureVal where
  | scalar (n : Int)
  | node0  (tag payload : Int)
  | node1  (tag payload : Int) (c0 : PureVal)
  | node2  (tag payload : Int) (c0 c1 : PureVal)
  deriving DecidableEq, Repr

/-- Runtime value held in a register / variable slot. -/
inductive Val where
  | scalar (n : Int)
  | ptr    (a : Addr)
  deriving DecidableEq, Repr

/-- Constructor body stored in a heap cell, matching a `SizeClass`. -/
inductive CellBody where
  | body0 (tag payload : Int)
  | body1 (tag payload : Int) (c0 : Addr)
  | body2 (tag payload : Int) (c0 c1 : Addr)
  deriving DecidableEq, Repr

/-- Extract the size class of a constructor cell body. -/
def CellBody.sizeClass : CellBody → SizeClass
  | .body0 _ _ => .s0
  | .body1 _ _ _ => .s1
  | .body2 _ _ _ _ => .s2

/-- Extract the constructor tag of a cell body. -/
def CellBody.tag : CellBody → Int
  | .body0 t _ => t
  | .body1 t _ _ => t
  | .body2 t _ _ _ => t

/-- Extract the scalar payload of a cell body. -/
def CellBody.payload : CellBody → Int
  | .body0 _ p => p
  | .body1 _ p _ => p
  | .body2 _ p _ _ => p

/-- Replace only the scalar payload of a cell body, preserving tag, size class, and children. -/
def CellBody.withPayload (b : CellBody) (p' : Int) : CellBody :=
  match b with
  | .body0 t _ => .body0 t p'
  | .body1 t _ c0 => .body1 t p' c0
  | .body2 t _ c0 c1 => .body2 t p' c0 c1

/-- Live heap cell with explicit Perceus reference count header `rc`. -/
structure Cell where
  rc   : Nat
  body : CellBody
  deriving DecidableEq, Repr

/-- Heap slot state:
    - `free`    : unallocated or freed slot
    - `live c`  : live heap-allocated cell `c`
    - `token s` : dismantled reuse token slot of size class `s` awaiting `TryReuse` -/
inductive Slot where
  | free
  | live  (c : Cell)
  | token (s : SizeClass)
  deriving DecidableEq, Repr

/-- Total heap map from address to slot state. -/
abbrev Heap := Addr → Slot

/-- Empty heap where every address is free. -/
def emptyHeap : Heap := fun _ => .free

/-- Pointwise heap update at address `a`. -/
def heapSet (h : Heap) (a : Addr) (s : Slot) : Heap :=
  fun q => if q = a then s else h q

theorem heapSet_self (h : Heap) (a : Addr) (s : Slot) :
    heapSet h a s a = s := by
  simp [heapSet]

theorem heapSet_other (h : Heap) (a q : Addr) (s : Slot) (hne : q ≠ a) :
    heapSet h a s q = h q := by
  simp [heapSet, hne]

/-- Whether a slot is occupied (either live or held as a reuse token). -/
def Slot.isOccupied : Slot → Bool
  | .free => false
  | .live _ => true
  | .token _ => true

/-- Whether a slot holds a live heap cell. -/
def Slot.isLive : Slot → Bool
  | .live _ => true
  | _ => false

/-- Number of occupied slots in `[0, limit)`. -/
def heapOccupiedCount (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => heapOccupiedCount h n + (if (h n).isOccupied then 1 else 0)

/-- Number of live heap cells in `[0, limit)`. -/
def heapLiveCount (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => heapLiveCount h n + (if (h n).isLive then 1 else 0)

theorem heapOccupiedCount_eq_of_pointwise (h1 h2 : Heap) (limit : Nat)
    (heq : ∀ q, q < limit → (h1 q).isOccupied = (h2 q).isOccupied) :
    heapOccupiedCount h1 limit = heapOccupiedCount h2 limit := by
  induction limit with
  | zero => rfl
  | succ n ih =>
      simp only [heapOccupiedCount]
      have h1n : (h1 n).isOccupied = (h2 n).isOccupied := heq n (Nat.lt_succ_self n)
      have hih := ih (fun q hq => heq q (Nat.lt_trans hq (Nat.lt_succ_self n)))
      rw [hih, h1n]

theorem heapLiveCount_eq_of_pointwise (h1 h2 : Heap) (limit : Nat)
    (heq : ∀ q, q < limit → (h1 q).isLive = (h2 q).isLive) :
    heapLiveCount h1 limit = heapLiveCount h2 limit := by
  induction limit with
  | zero => rfl
  | succ n ih =>
      simp only [heapLiveCount]
      have h1n : (h1 n).isLive = (h2 n).isLive := heq n (Nat.lt_succ_self n)
      have hih := ih (fun q hq => heq q (Nat.lt_trans hq (Nat.lt_succ_self n)))
      rw [hih, h1n]

/-- List disjointness predicate. -/
def Disjoint (xs ys : List Addr) : Prop :=
  ∀ q, q ∈ xs → q ∉ ys

theorem disjoint_symm {xs ys : List Addr} (h : Disjoint xs ys) : Disjoint ys xs :=
  fun q hqy hqx => h q hqx hqy

theorem disjoint_nil_left (ys : List Addr) : Disjoint [] ys := by
  intro q hq; cases hq

theorem disjoint_nil_right (xs : List Addr) : Disjoint xs [] := by
  intro q _ hq; cases hq

theorem disjoint_append_left {xs ys zs : List Addr} :
    Disjoint (xs ++ ys) zs ↔ Disjoint xs zs ∧ Disjoint ys zs := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (List.mem_append_left ys hq),
           fun q hq => h q (List.mem_append_right xs hq)⟩
  · rintro ⟨h1, h2⟩ q hq
    rcases List.mem_append.mp hq with hqx | hqy
    · exact h1 q hqx
    · exact h2 q hqy

theorem disjoint_append_right {xs ys zs : List Addr} :
    Disjoint xs (ys ++ zs) ↔ Disjoint xs ys ∧ Disjoint xs zs := by
  constructor
  · intro h
    exact ⟨fun q hqx hqy => h q hqx (List.mem_append_left zs hqy),
           fun q hqx hqz => h q hqx (List.mem_append_right ys hqz)⟩
  · rintro ⟨h1, h2⟩ q hqx hyz
    rcases List.mem_append.mp hyz with hqy | hqz
    · exact h1 q hqx hqy
    · exact h2 q hqx hqz

theorem disjoint_cons_left {a : Addr} {xs ys : List Addr} :
    Disjoint (a :: xs) ys ↔ a ∉ ys ∧ Disjoint xs ys := by
  constructor
  · intro h
    exact ⟨h a (List.Mem.head xs), fun q hq => h q (List.Mem.tail a hq)⟩
  · rintro ⟨ha, hxs⟩ q hq
    cases hq with
    | head => exact ha
    | tail _ hq' => exact hxs q hq'

theorem disjoint_cons_right {a : Addr} {xs ys : List Addr} :
    Disjoint xs (a :: ys) ↔ a ∉ xs ∧ Disjoint xs ys := by
  constructor
  · intro h
    exact ⟨fun ha => h a ha (List.Mem.head ys), fun q hqx hqy => h q hqx (List.Mem.tail a hqy)⟩
  · rintro ⟨ha, hxs⟩ q hqx hqy
    cases hqy with
    | head => exact ha hqx
    | tail _ hqy' => exact hxs q hqx hqy'

theorem disjoint_of_subset_left {xs xs' ys : List Addr}
    (hsub : ∀ q, q ∈ xs → q ∈ xs') (hd : Disjoint xs' ys) : Disjoint xs ys :=
  fun q hq => hd q (hsub q hq)

theorem disjoint_of_subset_right {xs ys ys' : List Addr}
    (hsub : ∀ q, q ∈ ys → q ∈ ys') (hd : Disjoint xs ys') : Disjoint xs ys :=
  fun q hqx hqy => hd q hqx (hsub q hqy)

/-- `UniqueTree h a v S`:
    Address `a` in heap `h` is the root of a deeply-unique (`rc = 1`), acyclic,
    alias-free tree with exact memory footprint `S` representing `PureVal` `v`. -/
inductive UniqueTree (h : Heap) : Addr → PureVal → List Addr → Prop where
  | node0 {a tag p} :
      h a = .live { rc := 1, body := .body0 tag p } →
      UniqueTree h a (.node0 tag p) [a]
  | node1 {a tag p c0 v0 S0} :
      h a = .live { rc := 1, body := .body1 tag p c0 } →
      UniqueTree h c0 v0 S0 →
      a ∉ S0 →
      UniqueTree h a (.node1 tag p v0) (a :: S0)
  | node2 {a tag p c0 c1 v0 v1 S0 S1} :
      h a = .live { rc := 1, body := .body2 tag p c0 c1 } →
      UniqueTree h c0 v0 S0 →
      UniqueTree h c1 v1 S1 →
      a ∉ S0 →
      a ∉ S1 →
      Disjoint S0 S1 →
      UniqueTree h a (.node2 tag p v0 v1) (a :: (S0 ++ S1))

/-- `ReadOnlyTree h a v S`:
    Address `a` in heap `h` is a valid live (`rc ≥ 1`) read-only value (possibly shared)
    with cell footprint `S` representing `PureVal` `v`. -/
inductive ReadOnlyTree (h : Heap) : Addr → PureVal → List Addr → Prop where
  | node0 {a rc tag p} :
      rc ≥ 1 →
      h a = .live { rc := rc, body := .body0 tag p } →
      ReadOnlyTree h a (.node0 tag p) [a]
  | node1 {a rc tag p c0 v0 S0} :
      rc ≥ 1 →
      h a = .live { rc := rc, body := .body1 tag p c0 } →
      ReadOnlyTree h c0 v0 S0 →
      ReadOnlyTree h a (.node1 tag p v0) (a :: S0)
  | node2 {a rc tag p c0 c1 v0 v1 S0 S1} :
      rc ≥ 1 →
      h a = .live { rc := rc, body := .body2 tag p c0 c1 } →
      ReadOnlyTree h c0 v0 S0 →
      ReadOnlyTree h c1 v1 S1 →
      ReadOnlyTree h a (.node2 tag p v0 v1) (a :: (S0 ++ S1))

/-- Every `UniqueTree` is also a valid `ReadOnlyTree`. -/
theorem uniqueTree_to_readOnly {h a v S} (ht : UniqueTree h a v S) :
    ReadOnlyTree h a v S := by
  induction ht with
  | node0 ha => exact .node0 (Nat.le_refl 1) ha
  | node1 ha _ _ ih => exact .node1 (Nat.le_refl 1) ha ih
  | node2 ha _ _ _ _ _ ih0 ih1 => exact .node2 (Nat.le_refl 1) ha ih0 ih1

/-- Every address in a `UniqueTree` footprint is live with `rc = 1`. -/
theorem uniqueTree_rc_one {h a v S} (ht : UniqueTree h a v S) :
    ∀ q ∈ S, ∃ b : CellBody, h q = .live { rc := 1, body := b } := by
  induction ht with
  | node0 ha =>
      intro q hq
      cases hq with
      | head => exact ⟨_, ha⟩
      | tail _ h => cases h
  | node1 ha _ _ ih =>
      intro q hq
      cases hq with
      | head => exact ⟨_, ha⟩
      | tail _ hq' => exact ih q hq'
  | node2 ha _ _ _ _ _ ih0 ih1 =>
      intro q hq
      cases hq with
      | head => exact ⟨_, ha⟩
      | tail _ hq' =>
          rcases List.mem_append.mp hq' with h0 | h1
          · exact ih0 q h0
          · exact ih1 q h1

/-- The root address of a `UniqueTree` is always in its footprint. -/
theorem uniqueTree_root_mem {h a v S} (ht : UniqueTree h a v S) : a ∈ S := by
  cases ht <;> exact List.Mem.head _

/-- A `UniqueTree` footprint has no duplicate addresses (acyclic & alias-free). -/
theorem uniqueTree_nodup {h a v S} (ht : UniqueTree h a v S) : S.Nodup := by
  induction ht with
  | node0 _ =>
      simp
  | node1 _ _ hna ih =>
      exact List.nodup_cons.mpr ⟨hna, ih⟩
  | node2 _ _ _ hna0 hna1 hdisj ih0 ih1 =>
      apply List.nodup_cons.mpr
      constructor
      · intro hmem
        rcases List.mem_append.mp hmem with h0 | h1
        · exact hna0 h0
        · exact hna1 h1
      · exact List.nodup_append.mpr ⟨ih0, ih1, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩

/-- Frame invariance for `UniqueTree`: if `h'` agrees with `h` on `S`, `UniqueTree` is preserved. -/
theorem uniqueTree_frame {h h' : Heap} {a v S}
    (ht : UniqueTree h a v S)
    (heq : ∀ q ∈ S, h' q = h q) :
    UniqueTree h' a v S := by
  induction ht with
  | node0 ha =>
      exact .node0 ((heq _ (List.Mem.head _)).trans ha)
  | node1 ha _ hna ih =>
      exact .node1
        ((heq _ (List.Mem.head _)).trans ha)
        (ih (fun q hq => heq q (List.Mem.tail _ hq)))
        hna
  | node2 ha _ _ hna0 hna1 hdisj ih0 ih1 =>
      exact .node2
        ((heq _ (List.Mem.head _)).trans ha)
        (ih0 (fun q hq => heq q (List.Mem.tail _ (List.mem_append_left _ hq))))
        (ih1 (fun q hq => heq q (List.Mem.tail _ (List.mem_append_right _ hq))))
        hna0 hna1 hdisj

/-- Frame invariance for `ReadOnlyTree`: if `h'` agrees with `h` on `S`, `ReadOnlyTree` is preserved. -/
theorem readOnlyTree_frame {h h' : Heap} {a v S}
    (ht : ReadOnlyTree h a v S)
    (heq : ∀ q ∈ S, h' q = h q) :
    ReadOnlyTree h' a v S := by
  induction ht with
  | node0 hrc ha =>
      exact .node0 hrc ((heq _ (List.Mem.head _)).trans ha)
  | node1 hrc ha _ ih =>
      exact .node1 hrc
        ((heq _ (List.Mem.head _)).trans ha)
        (ih (fun q hq => heq q (List.Mem.tail _ hq)))
  | node2 hrc ha _ _ ih0 ih1 =>
      exact .node2 hrc
        ((heq _ (List.Mem.head _)).trans ha)
        (ih0 (fun q hq => heq q (List.Mem.tail _ (List.mem_append_left _ hq))))
        (ih1 (fun q hq => heq q (List.Mem.tail _ (List.mem_append_right _ hq))))

/-- Computable fuel-indexed read-back of a heap pointer to a `PureVal`. -/
def readBackAddr (h : Heap) : Nat → Addr → Option PureVal
  | 0, _ => none
  | fuel + 1, a =>
      match h a with
      | .live c =>
          match c.body with
          | .body0 tag p => some (.node0 tag p)
          | .body1 tag p c0 =>
              match readBackAddr h fuel c0 with
              | some v0 => some (.node1 tag p v0)
              | none => none
          | .body2 tag p c0 c1 =>
              match readBackAddr h fuel c0, readBackAddr h fuel c1 with
              | some v0, some v1 => some (.node2 tag p v0 v1)
              | _, _ => none
      | _ => none

/-- Any `UniqueTree` reads back deterministically to its exact `PureVal` for any `fuel ≥ S.length`. -/
theorem uniqueTree_readBack {h a v S} (ht : UniqueTree h a v S) :
    ∀ fuel, S.length ≤ fuel → readBackAddr h fuel a = some v := by
  induction ht with
  | node0 ha =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f => simp [readBackAddr, ha]
  | node1 ha _ _ ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          simp only [List.length_cons] at hfuel
          have hf : _ ≤ f := Nat.le_of_succ_le_succ hfuel
          simp [readBackAddr, ha, ih f hf]
  | node2 ha _ _ _ _ _ ih0 ih1 =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          simp only [List.length_cons, List.length_append] at hfuel
          have hf0 : _ ≤ f := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ hfuel)
          have hf1 : _ ≤ f := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hfuel)
          simp [readBackAddr, ha, ih0 f hf0, ih1 f hf1]

/-- Pure payload update helper on `PureVal`. -/
def PureVal.withPayload (v : PureVal) (p' : Int) : PureVal :=
  match v with
  | .scalar n => .scalar n
  | .node0 t _ => .node0 t p'
  | .node1 t _ c0 => .node1 t p' c0
  | .node2 t _ c0 c1 => .node2 t p' c0 c1

/-- Pure payload read helper on `PureVal`. -/
def PureVal.getPayload : PureVal → Option Int
  | .scalar _ => none
  | .node0 _ p => some p
  | .node1 _ p _ => some p
  | .node2 _ p _ _ => some p

/-- Updating the scalar payload of the root of a `UniqueTree` in place preserves
    `UniqueTree` with the exact same footprint `S` and updates the pure value via `withPayload`. -/
theorem uniqueTree_updatePayload {h a v S} (ht : UniqueTree h a v S) (p' : Int) :
    ∃ b : CellBody,
      h a = .live { rc := 1, body := b } ∧
      UniqueTree (heapSet h a (.live { rc := 1, body := b.withPayload p' })) a (v.withPayload p') S := by
  cases ht with
  | node0 ha =>
      refine ⟨_, ha, .node0 ?_⟩
      simp [heapSet_self, CellBody.withPayload]
  | node1 ha ht0 hna =>
      refine ⟨_, ha, .node1 ?_ (uniqueTree_frame ht0 ?_) hna⟩
      · simp [heapSet_self, CellBody.withPayload]
      · intro q hq
        exact heapSet_other h a q _ (fun hqa => hna (hqa ▸ hq))
  | node2 ha ht0 ht1 hna0 hna1 hdisj =>
      refine ⟨_, ha, .node2 ?_ (uniqueTree_frame ht0 ?_) (uniqueTree_frame ht1 ?_) hna0 hna1 hdisj⟩
      · simp [heapSet_self, CellBody.withPayload]
      · intro q hq
        exact heapSet_other h a q _ (fun hqa => hna0 (hqa ▸ hq))
      · intro q hq
        exact heapSet_other h a q _ (fun hqa => hna1 (hqa ▸ hq))

/-! ============================================================================
    Part 2: Typed Functional / Low-ZIR Calculus, Static `@inPlace` Verifier
            & Dual (Pure vs. Low-ZIR FIP) Operational Semantics
    ============================================================================ -/

/-- Variable identifier in the typed functional / Low-ZIR calculus. -/
abbrev Var := Nat

/-- Linear reuse-token identifier. -/
abbrev TokId := Nat

/-- Static ownership / cardinality lattice (`Card`):
    - `scalar`   : unboxed scalar (`Int`), unrestricted (copyable/droppable, zero heap)
    - `unique`   : `Card == 1` linearly owned heap tree (`rc == 1` guaranteed)
    - `borrowed` : read-only borrowed heap reference (unrestricted reads, never dismantled/mutated)
    - `shared`   : `Card > 1` / dynamically shared heap reference (cannot dismantle without COW) -/
inductive Card where
  | scalar
  | unique
  | borrowed
  | shared
  deriving DecidableEq, Repr

/-- Return cardinality of an `@inPlace` expression. -/
inductive RetCard where
  | retScalar
  | retUnique
  deriving DecidableEq, Repr

def RetCard.toCard : RetCard → Card
  | .retScalar => .scalar
  | .retUnique => .unique

/-- Binary scalar operators. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

def evalBinOp : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Typed functional / Low-ZIR expression language with Perceus `matchDismantle`,
    `tryReuse0/1/2`, `updatePayload`, `freshAlloc0`, `letBind`, `ifPos`, and
    recursive `callSelf`. -/
inductive Expr where
  | lit (n : Int)
  | var (x : Var)
  | binOp (op : BinOp) (x y : Var)
  | readPayload (x : Var)
  | updatePayload (x v : Var)
  | tryReuse0 (tok : TokId) (tagVar pVar : Var)
  | tryReuse1 (tok : TokId) (tagVar pVar c0Var : Var)
  | tryReuse2 (tok : TokId) (tagVar pVar c0Var c1Var : Var)
  | freshAlloc0 (tagVar pVar : Var)
  | letBind (x : Var) (e1 e2 : Expr)
  | ifPos (cond : Var) (eThen eElse : Expr)
  | matchDismantle (scrut : Var) (tok : TokId) (tagVar pVar c0Var c1Var : Var)
      (b0 b1 b2 : Expr)
  | callSelf (arg sArg bArg : Var)
  deriving DecidableEq, Repr

/-- A single-function `@inPlace` definition taking:
    - `uniqParam`  : `Card.unique` (`Card == 1`) owned heap tree parameter
    - `scalarParam`: `Card.scalar` unboxed integer parameter
    - `borrowParam`: `Card.borrowed` read-only heap reference parameter
    and returning a `Card.unique` heap tree. -/
structure FnDef where
  uniqParam   : Var
  scalarParam : Var
  borrowParam : Var
  body        : Expr
  deriving DecidableEq, Repr

/-- Static variable typing context `Γ`. -/
abbrev VarCtx := List (Var × Card)

/-- Static linear reuse-token context `Δ`. -/
abbrev TokCtx := List (TokId × SizeClass)

def lookupVar : VarCtx → Var → Option Card
  | [], _ => none
  | (y, c) :: rest, x => if y == x then some c else lookupVar rest x

def removeVar : VarCtx → Var → VarCtx
  | [], _ => []
  | (y, c) :: rest, x => if y == x then removeVar rest x else (y, c) :: removeVar rest x

def lookupTok : TokCtx → TokId → Option SizeClass
  | [], _ => none
  | (t, s) :: rest, tok => if t == tok then some s else lookupTok rest tok

def removeTok : TokCtx → TokId → TokCtx
  | [], _ => []
  | (t, s) :: rest, tok => if t == tok then removeTok rest tok else (t, s) :: removeTok rest tok

/-- Returns `true` iff no `Card.unique` variables remain unconsumed in `Γ`. -/
def hasNoUnique : VarCtx → Bool
  | [] => true
  | (_, .unique) :: _ => false
  | (_, _) :: rest => hasNoUnique rest

/-- Computable, decidable static `@inPlace` (`fip`) Contract Verifier using
    input-output linear context threading for `Card == 1` variables and `TryReuse` tokens. -/
def checkFipExpr (Γ : VarCtx) (Δ : TokCtx) : Expr → Option (RetCard × VarCtx × TokCtx)
  | .lit _ =>
      some (.retScalar, Γ, Δ)
  | .var x =>
      match lookupVar Γ x with
      | some .scalar => some (.retScalar, Γ, Δ)
      | some .unique => some (.retUnique, removeVar Γ x, Δ)
      | _ => none
  | .binOp _ x y =>
      match lookupVar Γ x, lookupVar Γ y with
      | some .scalar, some .scalar => some (.retScalar, Γ, Δ)
      | _, _ => none
  | .readPayload x =>
      match lookupVar Γ x with
      | some .borrowed => some (.retScalar, Γ, Δ)
      | _ => none
  | .updatePayload x v =>
      match lookupVar Γ x, lookupVar Γ v with
      | some .unique, some .scalar => some (.retUnique, removeVar Γ x, Δ)
      | _, _ => none
  | .tryReuse0 tok tagVar pVar =>
      match lookupTok Δ tok, lookupVar Γ tagVar, lookupVar Γ pVar with
      | some .s0, some .scalar, some .scalar =>
          some (.retUnique, Γ, removeTok Δ tok)
      | _, _, _ => none
  | .tryReuse1 tok tagVar pVar c0Var =>
      match lookupTok Δ tok, lookupVar Γ tagVar, lookupVar Γ pVar, lookupVar Γ c0Var with
      | some .s1, some .scalar, some .scalar, some .unique =>
          some (.retUnique, removeVar Γ c0Var, removeTok Δ tok)
      | _, _, _, _ => none
  | .tryReuse2 tok tagVar pVar c0Var c1Var =>
      if c0Var == c1Var then none
      else
        match lookupTok Δ tok, lookupVar Γ tagVar, lookupVar Γ pVar,
              lookupVar Γ c0Var, lookupVar Γ c1Var with
        | some .s2, some .scalar, some .scalar, some .unique, some .unique =>
            some (.retUnique, removeVar (removeVar Γ c0Var) c1Var, removeTok Δ tok)
        | _, _, _, _, _ => none
  | .freshAlloc0 _ _ =>
      -- Unbacked heap allocation is statically forbidden in `@inPlace` functions.
      none
  | .letBind x e1 e2 =>
      match checkFipExpr Γ Δ e1 with
      | none => none
      | some (rc1, Γ1, Δ1) =>
          match lookupVar Γ1 x with
          | some _ => none
          | none =>
              match checkFipExpr ((x, rc1.toCard) :: Γ1) Δ1 e2 with
              | none => none
              | some (rc2, Γ2, Δ2) =>
                  match rc1 with
                  | .retUnique =>
                      match lookupVar Γ2 x with
                      | none => some (rc2, Γ2, Δ2)
                      | some _ => none
                  | .retScalar =>
                      some (rc2, removeVar Γ2 x, Δ2)
  | .ifPos cond eThen eElse =>
      match lookupVar Γ cond with
      | some .scalar =>
          match checkFipExpr Γ Δ eThen, checkFipExpr Γ Δ eElse with
          | some (rc1, Γ1, Δ1), some (rc2, Γ2, Δ2) =>
              if rc1 == rc2 && Γ1 == Γ2 && Δ1 == Δ2 then
                some (rc1, Γ1, Δ1)
              else none
          | _, _ => none
      | _ => none
  | .matchDismantle scrut tok tagVar pVar c0Var c1Var b0 b1 b2 =>
      match lookupVar Γ scrut, lookupTok Δ tok with
      | some .unique, none =>
          let Γ' := removeVar Γ scrut
          if tagVar == pVar || tagVar == c0Var || tagVar == c1Var ||
             pVar == c0Var || pVar == c1Var || c0Var == c1Var then
            none
          else
            match lookupVar Γ' tagVar, lookupVar Γ' pVar,
                  lookupVar Γ' c0Var, lookupVar Γ' c1Var with
            | none, none, none, none =>
                match checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) :: Γ')
                                   ((tok, .s0) :: Δ) b0,
                      checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) :: (c0Var, .unique) :: Γ')
                                   ((tok, .s1) :: Δ) b1,
                      checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) ::
                                    (c0Var, .unique) :: (c1Var, .unique) :: Γ')
                                   ((tok, .s2) :: Δ) b2 with
                | some (rc0, Γ0, Δ0), some (rc1, Γ1, Δ1), some (rc2, Γ2, Δ2) =>
                    match lookupTok Δ0 tok, lookupTok Δ1 tok, lookupTok Δ2 tok,
                          lookupVar Γ1 c0Var, lookupVar Γ2 c0Var, lookupVar Γ2 c1Var with
                    | none, none, none, none, none, none =>
                        let Γ0' := removeVar (removeVar Γ0 tagVar) pVar
                        let Γ1' := removeVar (removeVar Γ1 tagVar) pVar
                        let Γ2' := removeVar (removeVar Γ2 tagVar) pVar
                        if rc0 == rc1 && rc1 == rc2 &&
                           Γ0' == Γ1' && Γ1' == Γ2' &&
                           Δ0 == Δ1 && Δ1 == Δ2 then
                          some (rc0, Γ0', Δ0)
                        else none
                    | _, _, _, _, _, _ => none
                | _, _, _ => none
            | _, _, _, _ => none
      | _, _ => none
  | .callSelf arg sArg bArg =>
      match lookupVar Γ arg, lookupVar Γ sArg, lookupVar Γ bArg with
      | some .unique, some .scalar, some .borrowed =>
          some (.retUnique, removeVar Γ arg, Δ)
      | _, _, _ => none

/-- Top-level `@inPlace` (`fip`) function contract verifier:
    - Parameter names are pairwise distinct.
    - Body checks in `[(uniqParam, .unique), (scalarParam, .scalar), (borrowParam, .borrowed)]`
      with empty initial token context `[]`.
    - Returns `.retUnique`, consumes every `Card.unique` binding (`hasNoUnique Γ_out = true`),
      and leaves zero unconsumed reuse tokens (`Δ_out = []`). -/
def checkFipFn (fn : FnDef) : Bool :=
  if fn.uniqParam == fn.scalarParam ||
     fn.uniqParam == fn.borrowParam ||
     fn.scalarParam == fn.borrowParam then
    false
  else
    let Γ0 : VarCtx := [
      (fn.uniqParam, .unique),
      (fn.scalarParam, .scalar),
      (fn.borrowParam, .borrowed)
    ]
    match checkFipExpr Γ0 [] fn.body with
    | some (.retUnique, Γ_out, []) => hasNoUnique Γ_out
    | _ => false

/-! ### Pure Immutable Evaluation Semantics (`evalPure`, `evalPureFn`) -/

/-- Pure environment mapping variables to pure immutable values. -/
abbrev PureEnv := Var → Option PureVal

def emptyPureEnv : PureEnv := fun _ => none

def pEnvSet (ρ : PureEnv) (x : Var) (v : PureVal) : PureEnv :=
  fun y => if y = x then some v else ρ y

/-- Fuel-indexed pure immutable big-step evaluator (no heap, no mutation, no tokens). -/
def evalPure (fn : FnDef) : Nat → PureEnv → Expr → Option PureVal
  | 0, _, _ => none
  | fuel + 1, ρ, e =>
      match e with
      | .lit n => some (.scalar n)
      | .var x => ρ x
      | .binOp op x y =>
          match ρ x, ρ y with
          | some (.scalar a), some (.scalar b) => some (.scalar (evalBinOp op a b))
          | _, _ => none
      | .readPayload x =>
          match ρ x with
          | some v =>
              match v.getPayload with
              | some p => some (.scalar p)
              | none => none
          | none => none
      | .updatePayload x v =>
          match ρ x, ρ v with
          | some vx, some (.scalar p') =>
              match vx with
              | .scalar _ => none
              | _ => some (vx.withPayload p')
          | _, _ => none
      | .tryReuse0 _ tagVar pVar =>
          match ρ tagVar, ρ pVar with
          | some (.scalar t), some (.scalar p) => some (.node0 t p)
          | _, _ => none
      | .tryReuse1 _ tagVar pVar c0Var =>
          match ρ tagVar, ρ pVar, ρ c0Var with
          | some (.scalar t), some (.scalar p), some v0 => some (.node1 t p v0)
          | _, _, _ => none
      | .tryReuse2 _ tagVar pVar c0Var c1Var =>
          match ρ tagVar, ρ pVar, ρ c0Var, ρ c1Var with
          | some (.scalar t), some (.scalar p), some v0, some v1 => some (.node2 t p v0 v1)
          | _, _, _, _ => none
      | .freshAlloc0 tagVar pVar =>
          match ρ tagVar, ρ pVar with
          | some (.scalar t), some (.scalar p) => some (.node0 t p)
          | _, _ => none
      | .letBind x e1 e2 =>
          match evalPure fn fuel ρ e1 with
          | some v1 => evalPure fn fuel (pEnvSet ρ x v1) e2
          | none => none
      | .ifPos cond eThen eElse =>
          match ρ cond with
          | some (.scalar c) =>
              if c > 0 then evalPure fn fuel ρ eThen else evalPure fn fuel ρ eElse
          | _ => none
      | .matchDismantle scrut _ tagVar pVar c0Var c1Var b0 b1 b2 =>
          match ρ scrut with
          | some (.node0 t p) =>
              let ρ' := pEnvSet (pEnvSet ρ pVar (.scalar p)) tagVar (.scalar t)
              evalPure fn fuel ρ' b0
          | some (.node1 t p v0) =>
              let ρ' := pEnvSet (pEnvSet (pEnvSet ρ c0Var v0) pVar (.scalar p)) tagVar (.scalar t)
              evalPure fn fuel ρ' b1
          | some (.node2 t p v0 v1) =>
              let ρ' := pEnvSet (pEnvSet (pEnvSet (pEnvSet ρ c1Var v1) c0Var v0)
                          pVar (.scalar p)) tagVar (.scalar t)
              evalPure fn fuel ρ' b2
          | _ => none
      | .callSelf arg sArg bArg =>
          match ρ arg, ρ sArg, ρ bArg with
          | some va, some vs, some vb =>
              let ρCall := pEnvSet (pEnvSet (pEnvSet emptyPureEnv
                            fn.borrowParam vb) fn.scalarParam vs) fn.uniqParam va
              evalPure fn fuel ρCall fn.body
          | _, _, _ => none

/-- Pure top-level function evaluation. -/
def evalPureFn (fn : FnDef) (fuel : Nat) (arg : PureVal) (sArg : Int) (bArg : PureVal) :
    Option PureVal :=
  let ρ0 := pEnvSet (pEnvSet (pEnvSet emptyPureEnv
              fn.borrowParam bArg) fn.scalarParam (.scalar sArg)) fn.uniqParam arg
  evalPure fn fuel ρ0 fn.body

/-! ### Low-ZIR FIP Operational Semantics (`evalFip`, `evalFipFn`) -/

/-- Runtime variable environment. -/
abbrev ValEnv := Var → Option Val

/-- Runtime reuse-token environment mapping `TokId` to a heap slot address. -/
abbrev TokEnv := TokId → Option Addr

def emptyValEnv : ValEnv := fun _ => none
def emptyTokEnv : TokEnv := fun _ => none

def vEnvSet (ρ : ValEnv) (x : Var) (v : Val) : ValEnv :=
  fun y => if y = x then some v else ρ y

def tEnvSet (τ : TokEnv) (t : TokId) (a : Addr) : TokEnv :=
  fun u => if u = t then some a else τ u

/-- Explicit runtime allocation & COW instrumentation counters. -/
structure AllocMetrics where
  allocs         : Nat := 0
  frees          : Nat := 0
  cowCopies      : Nat := 0
  reuses         : Nat := 0
  inPlaceUpdates : Nat := 0
  deriving DecidableEq, Repr

/-- Low-ZIR FIP machine state. -/
structure FipState where
  heap     : Heap
  nextAddr : Nat
  metrics  : AllocMetrics

/-- Fuel-indexed Low-ZIR FIP evaluator with explicit `rc == 1` checks, COW fallbacks,
    `TryReuse` size-class checks, and allocation/COW instrumentation. -/
def evalFip (fn : FnDef) : Nat → FipState → ValEnv → TokEnv → Expr → Option (Val × FipState)
  | 0, _, _, _, _ => none
  | fuel + 1, st, vEnv, tEnv, e =>
      match e with
      | .lit n => some (.scalar n, st)
      | .var x =>
          match vEnv x with
          | some v => some (v, st)
          | none => none
      | .binOp op x y =>
          match vEnv x, vEnv y with
          | some (.scalar a), some (.scalar b) => some (.scalar (evalBinOp op a b), st)
          | _, _ => none
      | .readPayload x =>
          match vEnv x with
          | some (.ptr a) =>
              match st.heap a with
              | .live c => some (.scalar c.body.payload, st)
              | _ => none
          | _ => none
      | .updatePayload x v =>
          match vEnv x, vEnv v with
          | some (.ptr a), some (.scalar p') =>
              match st.heap a with
              | .live c =>
                  if c.rc == 1 then
                    let h' := heapSet st.heap a (.live { rc := 1, body := c.body.withPayload p' })
                    let m' := { st.metrics with inPlaceUpdates := st.metrics.inPlaceUpdates + 1 }
                    some (.ptr a, { st with heap := h', metrics := m' })
                  else
                    -- Shared cell (`rc ≠ 1`): COW copy allocates a fresh cell at `nextAddr`!
                    let h1 := heapSet st.heap a (.live { c with rc := c.rc - 1 })
                    let fresh := st.nextAddr
                    let h2 := heapSet h1 fresh (.live { rc := 1, body := c.body.withPayload p' })
                    let m' := { st.metrics with
                                  allocs := st.metrics.allocs + 1,
                                  cowCopies := st.metrics.cowCopies + 1 }
                    some (.ptr fresh, { heap := h2, nextAddr := fresh + 1, metrics := m' })
              | _ => none
          | _, _ => none
      | .tryReuse0 tok tagVar pVar =>
          match tEnv tok, vEnv tagVar, vEnv pVar with
          | some a, some (.scalar t), some (.scalar p) =>
              match st.heap a with
              | .token s =>
                  if s == .s0 then
                    let h' := heapSet st.heap a (.live { rc := 1, body := .body0 t p })
                    let m' := { st.metrics with reuses := st.metrics.reuses + 1 }
                    some (.ptr a, { st with heap := h', metrics := m' })
                  else
                    -- Size-class mismatch fallback: free token, allocate fresh cell!
                    let h1 := heapSet st.heap a .free
                    let fresh := st.nextAddr
                    let h2 := heapSet h1 fresh (.live { rc := 1, body := .body0 t p })
                    let m' := { st.metrics with
                                  allocs := st.metrics.allocs + 1,
                                  frees := st.metrics.frees + 1 }
                    some (.ptr fresh, { heap := h2, nextAddr := fresh + 1, metrics := m' })
              | _ => none
          | _, _, _ => none
      | .tryReuse1 tok tagVar pVar c0Var =>
          match tEnv tok, vEnv tagVar, vEnv pVar, vEnv c0Var with
          | some a, some (.scalar t), some (.scalar p), some (.ptr c0) =>
              match st.heap a with
              | .token s =>
                  if s == .s1 then
                    let h' := heapSet st.heap a (.live { rc := 1, body := .body1 t p c0 })
                    let m' := { st.metrics with reuses := st.metrics.reuses + 1 }
                    some (.ptr a, { st with heap := h', metrics := m' })
                  else
                    let h1 := heapSet st.heap a .free
                    let fresh := st.nextAddr
                    let h2 := heapSet h1 fresh (.live { rc := 1, body := .body1 t p c0 })
                    let m' := { st.metrics with
                                  allocs := st.metrics.allocs + 1,
                                  frees := st.metrics.frees + 1 }
                    some (.ptr fresh, { heap := h2, nextAddr := fresh + 1, metrics := m' })
              | _ => none
          | _, _, _, _ => none
      | .tryReuse2 tok tagVar pVar c0Var c1Var =>
          match tEnv tok, vEnv tagVar, vEnv pVar, vEnv c0Var, vEnv c1Var with
          | some a, some (.scalar t), some (.scalar p), some (.ptr c0), some (.ptr c1) =>
              match st.heap a with
              | .token s =>
                  if s == .s2 then
                    let h' := heapSet st.heap a (.live { rc := 1, body := .body2 t p c0 c1 })
                    let m' := { st.metrics with reuses := st.metrics.reuses + 1 }
                    some (.ptr a, { st with heap := h', metrics := m' })
                  else
                    let h1 := heapSet st.heap a .free
                    let fresh := st.nextAddr
                    let h2 := heapSet h1 fresh (.live { rc := 1, body := .body2 t p c0 c1 })
                    let m' := { st.metrics with
                                  allocs := st.metrics.allocs + 1,
                                  frees := st.metrics.frees + 1 }
                    some (.ptr fresh, { heap := h2, nextAddr := fresh + 1, metrics := m' })
              | _ => none
          | _, _, _, _, _ => none
      | .freshAlloc0 tagVar pVar =>
          match vEnv tagVar, vEnv pVar with
          | some (.scalar t), some (.scalar p) =>
              let fresh := st.nextAddr
              let h' := heapSet st.heap fresh (.live { rc := 1, body := .body0 t p })
              let m' := { st.metrics with allocs := st.metrics.allocs + 1 }
              some (.ptr fresh, { heap := h', nextAddr := fresh + 1, metrics := m' })
          | _, _ => none
      | .letBind x e1 e2 =>
          match evalFip fn fuel st vEnv tEnv e1 with
          | some (v1, st1) => evalFip fn fuel st1 (vEnvSet vEnv x v1) tEnv e2
          | none => none
      | .ifPos cond eThen eElse =>
          match vEnv cond with
          | some (.scalar c) =>
              if c > 0 then evalFip fn fuel st vEnv tEnv eThen
              else evalFip fn fuel st vEnv tEnv eElse
          | _ => none
      | .matchDismantle scrut tok tagVar pVar c0Var c1Var b0 b1 b2 =>
          match vEnv scrut with
          | some (.ptr a) =>
              match st.heap a with
              | .live c =>
                  let (tokAddr, st1) :=
                    if c.rc == 1 then
                      -- Fast in-place dismantle: zero alloc, zero COW!
                      (a, { st with heap := heapSet st.heap a (.token c.body.sizeClass) })
                    else
                      -- Shared (`rc ≠ 1`) COW fallback: decrement rc, allocate fresh token slot!
                      let h1 := heapSet st.heap a (.live { c with rc := c.rc - 1 })
                      let fresh := st.nextAddr
                      let h2 := heapSet h1 fresh (.token c.body.sizeClass)
                      let m' := { st.metrics with
                                    allocs := st.metrics.allocs + 1,
                                    cowCopies := st.metrics.cowCopies + 1 }
                      (fresh, { heap := h2, nextAddr := fresh + 1, metrics := m' })
                  let tEnv' := tEnvSet tEnv tok tokAddr
                  match c.body with
                  | .body0 t p =>
                      let vEnv' := vEnvSet (vEnvSet vEnv pVar (.scalar p)) tagVar (.scalar t)
                      evalFip fn fuel st1 vEnv' tEnv' b0
                  | .body1 t p c0 =>
                      let vEnv' := vEnvSet (vEnvSet (vEnvSet vEnv c0Var (.ptr c0))
                                    pVar (.scalar p)) tagVar (.scalar t)
                      evalFip fn fuel st1 vEnv' tEnv' b1
                  | .body2 t p c0 c1 =>
                      let vEnv' := vEnvSet (vEnvSet (vEnvSet (vEnvSet vEnv c1Var (.ptr c1))
                                    c0Var (.ptr c0)) pVar (.scalar p)) tagVar (.scalar t)
                      evalFip fn fuel st1 vEnv' tEnv' b2
              | _ => none
          | _ => none
      | .callSelf arg sArg bArg =>
          match vEnv arg, vEnv sArg, vEnv bArg with
          | some va, some vs, some vb =>
              let vCall := vEnvSet (vEnvSet (vEnvSet emptyValEnv
                            fn.borrowParam vb) fn.scalarParam vs) fn.uniqParam va
              evalFip fn fuel st vCall emptyTokEnv fn.body
          | _, _, _ => none

/-- Low-ZIR FIP top-level function evaluation. -/
def evalFipFn (fn : FnDef) (fuel : Nat) (st : FipState)
    (argAddr : Addr) (sArg : Int) (bAddr : Addr) : Option (Val × FipState) :=
  let v0 := vEnvSet (vEnvSet (vEnvSet emptyValEnv
              fn.borrowParam (.ptr bAddr)) fn.scalarParam (.scalar sArg)) fn.uniqParam (.ptr argAddr)
  evalFip fn fuel st v0 emptyTokEnv fn.body


/-! ============================================================================
    Part 3: Core Soundness — Environment Relations, Footprint Conservation,
            Zero Heap Growth, Zero COW Copies & Bit-Identical Pure Semantics
    ============================================================================ -/

theorem lookupVar_removeVar_self (Γ : VarCtx) (x : Var) :
    lookupVar (removeVar Γ x) x = none := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨y, c⟩
      simp only [removeVar]
      by_cases hyx : (y == x) = true
      · simp [hyx, ih]
      · simp [hyx, lookupVar, ih]

theorem lookupVar_removeVar_other (Γ : VarCtx) (x z : Var) (hne : z ≠ x) :
    lookupVar (removeVar Γ x) z = lookupVar Γ z := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨y, c⟩
      simp only [removeVar, lookupVar]
      by_cases hyx : y = x
      · subst hyx
        have hzx : (y == z) = false := beq_false_of_ne (Ne.symm hne)
        simp [hzx, ih]
      · have hbyx : (y == x) = false := beq_false_of_ne hyx
        simp only [hbyx, Bool.false_eq_true, ↓reduceIte, lookupVar]
        by_cases hyz : (y == z) = true
        · simp [hyz]
        · simp [hyz, ih]

theorem removeVar_eq_self_of_lookup_none {Γ : VarCtx} {x : Var}
    (h : lookupVar Γ x = none) : removeVar Γ x = Γ := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨y, c⟩
      simp only [lookupVar] at h
      by_cases hyx : (y == x) = true
      · simp [hyx] at h
      · simp only [hyx, Bool.false_eq_true, ↓reduceIte] at h
        simp [removeVar, hyx, ih h]

theorem lookupTok_removeTok_self (Δ : TokCtx) (tok : TokId) :
    lookupTok (removeTok Δ tok) tok = none := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨t, s⟩
      simp only [removeTok]
      by_cases hteq : (t == tok) = true
      · simp [hteq, ih]
      · simp [hteq, lookupTok, ih]

theorem lookupTok_removeTok_other (Δ : TokCtx) (tok z : TokId) (hne : z ≠ tok) :
    lookupTok (removeTok Δ tok) z = lookupTok Δ z := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨t, s⟩
      simp only [removeTok, lookupTok]
      by_cases htt : t = tok
      · subst htt
        have hzt : (t == z) = false := beq_false_of_ne (Ne.symm hne)
        simp [hzt, ih]
      · have hb : (t == tok) = false := beq_false_of_ne htt
        simp only [hb, Bool.false_eq_true, ↓reduceIte, lookupTok]
        by_cases htz : (t == z) = true
        · simp [htz]
        · simp [htz, ih]

theorem removeTok_eq_self_of_lookup_none {Δ : TokCtx} {tok : TokId}
    (h : lookupTok Δ tok = none) : removeTok Δ tok = Δ := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨t, s⟩
      simp only [lookupTok] at h
      by_cases hteq : (t == tok) = true
      · simp [hteq] at h
      · simp only [hteq, Bool.false_eq_true, ↓reduceIte] at h
        simp [removeTok, hteq, ih h]

/-- Static variable context monotonicity: `checkFipExpr` only consumes bindings
    and never mutates a variable's cardinality or introduces escaping bindings. -/
theorem checkFipExpr_var_sub {Γ Δ Γ' Δ' rc e}
    (hchk : checkFipExpr Γ Δ e = some (rc, Γ', Δ')) :
    ∀ y c, lookupVar Γ' y = some c → lookupVar Γ y = some c := by
  induction e generalizing Γ Δ Γ' Δ' rc with
  | lit _ =>
      simp [checkFipExpr] at hchk
      rcases hchk with ⟨_, rfl, _⟩
      intro y c hy; exact hy
  | var x =>
      simp only [checkFipExpr] at hchk
      cases hx : lookupVar Γ x with
      | none => simp [hx] at hchk
      | some cx =>
          cases cx with
          | scalar =>
              simp [hx] at hchk
              rcases hchk with ⟨_, rfl, _⟩
              intro y c hy; exact hy
          | unique =>
              simp [hx] at hchk
              rcases hchk with ⟨_, rfl, _⟩
              intro y c hy
              by_cases hyx : y = x
              · subst hyx; rw [lookupVar_removeVar_self] at hy; cases hy
              · rw [lookupVar_removeVar_other _ _ _ hyx] at hy; exact hy
          | borrowed => simp [hx] at hchk
          | shared => simp [hx] at hchk
  | binOp _ x y =>
      simp only [checkFipExpr] at hchk
      cases hx : lookupVar Γ x <;> cases hy : lookupVar Γ y <;> simp [hx, hy] at hchk
      rename_i cx cy
      cases cx <;> cases cy <;> simp at hchk
      rcases hchk with ⟨_, rfl, _⟩
      intro z c hz; exact hz
  | readPayload x =>
      simp only [checkFipExpr] at hchk
      cases hx : lookupVar Γ x <;> simp [hx] at hchk
      rename_i cx
      cases cx <;> simp at hchk
      rcases hchk with ⟨_, rfl, _⟩
      intro z c hz; exact hz
  | updatePayload x v =>
      simp only [checkFipExpr] at hchk
      cases hx : lookupVar Γ x <;> cases hv : lookupVar Γ v <;> simp [hx, hv] at hchk
      rename_i cx cv
      cases cx <;> cases cv <;> simp at hchk
      rcases hchk with ⟨_, rfl, _⟩
      intro z c hz
      by_cases hzx : z = x
      · subst hzx; rw [lookupVar_removeVar_self] at hz; cases hz
      · rw [lookupVar_removeVar_other _ _ _ hzx] at hz; exact hz
  | tryReuse0 tok tagVar pVar =>
      simp only [checkFipExpr] at hchk
      cases ht : lookupTok Δ tok <;> cases htg : lookupVar Γ tagVar <;>
        cases hp : lookupVar Γ pVar <;> simp [ht, htg, hp] at hchk
      rename_i st ctg cp
      cases st <;> cases ctg <;> cases cp <;> simp at hchk
      rcases hchk with ⟨_, rfl, _⟩
      intro z c hz; exact hz
  | tryReuse1 tok tagVar pVar c0Var =>
      simp only [checkFipExpr] at hchk
      cases ht : lookupTok Δ tok <;> cases htg : lookupVar Γ tagVar <;>
        cases hp : lookupVar Γ pVar <;> cases hc0 : lookupVar Γ c0Var <;>
        simp [ht, htg, hp, hc0] at hchk
      rename_i st ctg cp cc0
      cases st <;> cases ctg <;> cases cp <;> cases cc0 <;> simp at hchk
      rcases hchk with ⟨_, rfl, _⟩
      intro z c hz
      by_cases hzc : z = c0Var
      · subst hzc; rw [lookupVar_removeVar_self] at hz; cases hz
      · rw [lookupVar_removeVar_other _ _ _ hzc] at hz; exact hz
  | tryReuse2 tok tagVar pVar c0Var c1Var =>
      simp only [checkFipExpr] at hchk
      by_cases hsame : (c0Var == c1Var) = true
      · simp [hsame] at hchk
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hchk
        cases ht : lookupTok Δ tok <;> cases htg : lookupVar Γ tagVar <;>
          cases hp : lookupVar Γ pVar <;> cases hc0 : lookupVar Γ c0Var <;>
          cases hc1 : lookupVar Γ c1Var <;> simp [ht, htg, hp, hc0, hc1] at hchk
        rename_i st ctg cp cc0 cc1
        cases st <;> cases ctg <;> cases cp <;> cases cc0 <;> cases cc1 <;> simp at hchk
        rcases hchk with ⟨_, rfl, _⟩
        intro z c hz
        by_cases hzc1 : z = c1Var
        · subst hzc1; rw [lookupVar_removeVar_self] at hz; cases hz
        · rw [lookupVar_removeVar_other _ _ _ hzc1] at hz
          by_cases hzc0 : z = c0Var
          · subst hzc0; rw [lookupVar_removeVar_self] at hz; cases hz
          · rw [lookupVar_removeVar_other _ _ _ hzc0] at hz; exact hz
  | freshAlloc0 _ _ =>
      simp [checkFipExpr] at hchk
  | letBind x e1 e2 ih1 ih2 =>
      simp only [checkFipExpr] at hchk
      cases h1 : checkFipExpr Γ Δ e1 with
      | none => simp [h1] at hchk
      | some r1 =>
          rcases r1 with ⟨rc1, Γ1, Δ1⟩
          simp only [h1] at hchk
          cases hfx : lookupVar Γ1 x with
          | some _ => simp [hfx] at hchk
          | none =>
              simp only [hfx] at hchk
              cases h2 : checkFipExpr ((x, rc1.toCard) :: Γ1) Δ1 e2 with
              | none => simp [h2] at hchk
              | some r2 =>
                  rcases r2 with ⟨rc2, Γ2, Δ2⟩
                  simp only [h2] at hchk
                  cases rc1 with
                  | retUnique =>
                      cases hx2 : lookupVar Γ2 x with
                      | some _ => simp [hx2] at hchk
                      | none =>
                          simp [hx2] at hchk
                          rcases hchk with ⟨_, rfl, _⟩
                          intro z c hz
                          have hzy := ih2 h2 z c hz
                          by_cases hzx : z = x
                          · subst hzx; rw [hx2] at hz; cases hz
                          · have hbx : (x == z) = false := beq_false_of_ne (Ne.symm hzx)
                            simp [lookupVar, hbx] at hzy
                            exact ih1 h1 z c hzy
                  | retScalar =>
                      simp at hchk
                      rcases hchk with ⟨_, rfl, _⟩
                      intro z c hz
                      by_cases hzx : z = x
                      · subst hzx; rw [lookupVar_removeVar_self] at hz; cases hz
                      · rw [lookupVar_removeVar_other _ _ _ hzx] at hz
                        have hzy := ih2 h2 z c hz
                        have hbx : (x == z) = false := beq_false_of_ne (Ne.symm hzx)
                        simp [lookupVar, hbx] at hzy
                        exact ih1 h1 z c hzy
  | ifPos cond eThen eElse ihThen _ =>
      simp only [checkFipExpr] at hchk
      cases hc : lookupVar Γ cond with
      | none => simp [hc] at hchk
      | some cc =>
          cases cc <;> simp [hc] at hchk
          cases h1 : checkFipExpr Γ Δ eThen with
          | none => simp [h1] at hchk
          | some r1 =>
              rcases r1 with ⟨rc1, Γ1, Δ1⟩
              cases h2 : checkFipExpr Γ Δ eElse with
              | none => simp [h1, h2] at hchk
              | some r2 =>
                  rcases r2 with ⟨rc2, Γ2, Δ2⟩
                  simp [h1, h2] at hchk
                  rcases hchk with ⟨_, _, rfl, _⟩
                  exact ihThen h1
  | matchDismantle scrut tok tagVar pVar c0Var c1Var b0 b1 b2 ih0 _ _ =>
      simp only [checkFipExpr] at hchk
      cases hs : lookupVar Γ scrut <;> cases ht : lookupTok Δ tok <;> simp [hs, ht] at hchk
      rename_i cs
      cases cs <;> simp at hchk
      rcases hchk with ⟨_, hchk⟩
      cases htg : lookupVar (removeVar Γ scrut) tagVar <;>
        cases hp : lookupVar (removeVar Γ scrut) pVar <;>
        cases hc0 : lookupVar (removeVar Γ scrut) c0Var <;>
        cases hc1 : lookupVar (removeVar Γ scrut) c1Var <;>
        simp [htg, hp, hc0, hc1] at hchk
      cases hb0 : checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) :: removeVar Γ scrut)
                      ((tok, .s0) :: Δ) b0 with
        | none => simp [hb0] at hchk
        | some r0 =>
            rcases r0 with ⟨rc0, Γ0, Δ0⟩
            cases hb1 : checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) ::
                          (c0Var, .unique) :: removeVar Γ scrut) ((tok, .s1) :: Δ) b1 with
            | none => simp [hb0, hb1] at hchk
            | some r1 =>
                rcases r1 with ⟨rc1, Γ1, Δ1⟩
                cases hb2 : checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) ::
                              (c0Var, .unique) :: (c1Var, .unique) :: removeVar Γ scrut)
                              ((tok, .s2) :: Δ) b2 with
                | none => simp [hb0, hb1, hb2] at hchk
                | some r2 =>
                    rcases r2 with ⟨rc2, Γ2, Δ2⟩
                    simp only [hb0, hb1, hb2] at hchk
                    cases hd0 : lookupTok Δ0 tok <;> cases hd1 : lookupTok Δ1 tok <;>
                      cases hd2 : lookupTok Δ2 tok <;> cases h1c0 : lookupVar Γ1 c0Var <;>
                      cases h2c0 : lookupVar Γ2 c0Var <;> cases h2c1 : lookupVar Γ2 c1Var <;>
                      simp [hd0, hd1, hd2, h1c0, h2c0, h2c1] at hchk
                    rcases hchk with ⟨_, _, rfl, _⟩
                    intro z c hz
                    by_cases hzp : z = pVar
                    · subst hzp; rw [lookupVar_removeVar_self] at hz; cases hz
                    · rw [lookupVar_removeVar_other _ _ _ hzp] at hz
                      by_cases hzt : z = tagVar
                      · subst hzt; rw [lookupVar_removeVar_self] at hz; cases hz
                      · rw [lookupVar_removeVar_other _ _ _ hzt] at hz
                        have hz0 := ih0 hb0 z c hz
                        have hbt : (tagVar == z) = false := beq_false_of_ne (Ne.symm hzt)
                        have hbp : (pVar == z) = false := beq_false_of_ne (Ne.symm hzp)
                        simp [lookupVar, hbt, hbp] at hz0
                        by_cases hzs : z = scrut
                        · subst hzs; rw [lookupVar_removeVar_self] at hz0; cases hz0
                        · rw [lookupVar_removeVar_other _ _ _ hzs] at hz0; exact hz0
  | callSelf arg sArg bArg =>
      simp only [checkFipExpr] at hchk
      cases ha : lookupVar Γ arg <;> cases hs : lookupVar Γ sArg <;>
        cases hb : lookupVar Γ bArg <;> simp [ha, hs, hb] at hchk
      rename_i ca cs cb
      cases ca <;> cases cs <;> cases cb <;> simp at hchk
      rcases hchk with ⟨_, rfl, _⟩
      intro z c hz
      by_cases hza : z = arg
      · subst hza; rw [lookupVar_removeVar_self] at hz; cases hz
      · rw [lookupVar_removeVar_other _ _ _ hza] at hz; exact hz

/-- Inductive relation connecting a static variable context `Γ` to runtime `(h, vEnv)`
    and pure `pEnv`, partitioning footprints into owned `Card.unique` addresses `U`
    and read-only `Card.borrowed`/`Card.shared` addresses `B`. -/
inductive CtxRel (h : Heap) (limit : Nat) (vEnv : ValEnv) (pEnv : PureEnv) :
    VarCtx → List Addr → List Addr → Prop where
  | nil :
      CtxRel h limit vEnv pEnv [] [] []
  | consScalar {x n Γ U B} :
      lookupVar Γ x = none →
      vEnv x = some (.scalar n) →
      pEnv x = some (.scalar n) →
      CtxRel h limit vEnv pEnv Γ U B →
      CtxRel h limit vEnv pEnv ((x, .scalar) :: Γ) U B
  | consUnique {x a v S Γ U B} :
      lookupVar Γ x = none →
      vEnv x = some (.ptr a) →
      pEnv x = some v →
      UniqueTree h a v S →
      (∀ q ∈ S, q < limit) →
      Disjoint S U →
      CtxRel h limit vEnv pEnv Γ U B →
      CtxRel h limit vEnv pEnv ((x, .unique) :: Γ) (S ++ U) B
  | consBorrowed {x a v S Γ U B} :
      lookupVar Γ x = none →
      vEnv x = some (.ptr a) →
      pEnv x = some v →
      ReadOnlyTree h a v S →
      (∀ q ∈ S, q < limit) →
      CtxRel h limit vEnv pEnv Γ U B →
      CtxRel h limit vEnv pEnv ((x, .borrowed) :: Γ) U (S ++ B)
  | consShared {x a v S Γ U B} :
      lookupVar Γ x = none →
      vEnv x = some (.ptr a) →
      pEnv x = some v →
      ReadOnlyTree h a v S →
      (∀ q ∈ S, q < limit) →
      CtxRel h limit vEnv pEnv Γ U B →
      CtxRel h limit vEnv pEnv ((x, .shared) :: Γ) U (S ++ B)

/-- Inductive relation connecting a static reuse-token context `Δ` to `(h, tEnv)`
    with pairwise-distinct token addresses `T`. -/
inductive TokRel (h : Heap) (limit : Nat) (tEnv : TokEnv) :
    TokCtx → List Addr → Prop where
  | nil :
      TokRel h limit tEnv [] []
  | cons {tok s a Δ T} :
      lookupTok Δ tok = none →
      tEnv tok = some a →
      h a = .token s →
      a < limit →
      a ∉ T →
      TokRel h limit tEnv Δ T →
      TokRel h limit tEnv ((tok, s) :: Δ) (a :: T)

/-- Complete invariant relating runtime Low-ZIR state to pure evaluation state. -/
structure StateRel (h : Heap) (limit : Nat) (vEnv : ValEnv) (tEnv : TokEnv) (pEnv : PureEnv)
    (Γ : VarCtx) (Δ : TokCtx) (U B T F : List Addr) : Prop where
  frontier : ∀ a, limit ≤ a → h a = .free
  ctxRel   : CtxRel h limit vEnv pEnv Γ U B
  tokRel   : TokRel h limit tEnv Δ T
  disjUT   : Disjoint U T
  disjUB   : Disjoint U B
  disjTB   : Disjoint T B
  disjUF   : Disjoint U F
  disjTF   : Disjoint T F

theorem ctxRel_all_lt {h limit vEnv pEnv Γ U B}
    (hc : CtxRel h limit vEnv pEnv Γ U B) :
    (∀ q ∈ U, q < limit) ∧ (∀ q ∈ B, q < limit) := by
  induction hc with
  | nil => exact ⟨(fun _ hq => by cases hq), (fun _ hq => by cases hq)⟩
  | consScalar _ _ _ _ ih => exact ih
  | consUnique _ _ _ _ hlt _ _ ih =>
      refine ⟨?_, ih.2⟩
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hlt q h1
      · exact ih.1 q h2
  | consBorrowed _ _ _ _ hlt _ ih =>
      refine ⟨ih.1, ?_⟩
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hlt q h1
      · exact ih.2 q h2
  | consShared _ _ _ _ hlt _ ih =>
      refine ⟨ih.1, ?_⟩
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hlt q h1
      · exact ih.2 q h2

theorem ctxRel_all_live {h limit vEnv pEnv Γ U B}
    (hc : CtxRel h limit vEnv pEnv Γ U B) :
    ∀ q ∈ U, (h q).isLive = true := by
  induction hc with
  | nil => intro _ hq; cases hq
  | consScalar _ _ _ _ ih => exact ih
  | consUnique _ _ _ ht _ _ _ ih =>
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · rcases uniqueTree_rc_one ht q h1 with ⟨_, hlive⟩
        simp [hlive, Slot.isLive]
      · exact ih q h2
  | consBorrowed _ _ _ _ _ _ ih => exact ih
  | consShared _ _ _ _ _ _ ih => exact ih

theorem tokRel_all_lt {h limit tEnv Δ T}
    (ht : TokRel h limit tEnv Δ T) :
    ∀ q ∈ T, q < limit := by
  induction ht with
  | nil => intro _ hq; cases hq
  | cons _ _ _ hlt _ _ ih =>
      intro q hq
      cases hq with
      | head => exact hlt
      | tail _ hq' => exact ih q hq'

theorem tokRel_all_token {h limit tEnv Δ T}
    (ht : TokRel h limit tEnv Δ T) :
    ∀ q ∈ T, ∃ s, h q = .token s := by
  induction ht with
  | nil => intro _ hq; cases hq
  | cons _ _ htok _ _ _ ih =>
      intro q hq
      cases hq with
      | head => exact ⟨_, htok⟩
      | tail _ hq' => exact ih q hq'

theorem ctxRel_frame {h h' limit vEnv pEnv Γ U B}
    (hc : CtxRel h limit vEnv pEnv Γ U B)
    (heqU : ∀ q ∈ U, h' q = h q)
    (heqB : ∀ q ∈ B, h' q = h q) :
    CtxRel h' limit vEnv pEnv Γ U B := by
  induction hc with
  | nil => exact .nil
  | consScalar hnone hv hp _ ih =>
      exact .consScalar hnone hv hp (ih heqU heqB)
  | consUnique hnone hv hp ht hlt hdisj _ ih =>
      exact .consUnique hnone hv hp
        (uniqueTree_frame ht (fun q hq => heqU q (List.mem_append_left _ hq)))
        hlt hdisj
        (ih (fun q hq => heqU q (List.mem_append_right _ hq)) heqB)
  | consBorrowed hnone hv hp ht hlt _ ih =>
      exact .consBorrowed hnone hv hp
        (readOnlyTree_frame ht (fun q hq => heqB q (List.mem_append_left _ hq)))
        hlt
        (ih heqU (fun q hq => heqB q (List.mem_append_right _ hq)))
  | consShared hnone hv hp ht hlt _ ih =>
      exact .consShared hnone hv hp
        (readOnlyTree_frame ht (fun q hq => heqB q (List.mem_append_left _ hq)))
        hlt
        (ih heqU (fun q hq => heqB q (List.mem_append_right _ hq)))

theorem tokRel_frame {h h' limit tEnv Δ T}
    (ht : TokRel h limit tEnv Δ T)
    (heq : ∀ q ∈ T, h' q = h q) :
    TokRel h' limit tEnv Δ T := by
  induction ht with
  | nil => exact .nil
  | cons hnone hte htok hlt hna _ ih =>
      exact .cons hnone hte ((heq _ (List.Mem.head _)).trans htok) hlt hna
        (ih (fun q hq => heq q (List.Mem.tail _ hq)))

theorem ctxRel_env_eq {h limit vEnv vEnv' pEnv pEnv' Γ U B}
    (hc : CtxRel h limit vEnv pEnv Γ U B)
    (hv : ∀ y, lookupVar Γ y ≠ none → vEnv' y = vEnv y)
    (hp : ∀ y, lookupVar Γ y ≠ none → pEnv' y = pEnv y) :
    CtxRel h limit vEnv' pEnv' Γ U B := by
  induction hc with
  | nil => exact .nil
  | @consScalar x n Γ' U' B' hnone hvx hpx _ ih =>
      have hne : lookupVar ((x, .scalar) :: Γ') x ≠ none := by simp [lookupVar]
      refine .consScalar hnone ((hv x hne).trans hvx) ((hp x hne).trans hpx) (ih ?_ ?_)
      · intro y hy
        apply hv y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]
      · intro y hy
        apply hp y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]
  | @consUnique x a v S Γ' U' B' hnone hvx hpx ht hlt hdisj _ ih =>
      have hne : lookupVar ((x, .unique) :: Γ') x ≠ none := by simp [lookupVar]
      refine .consUnique hnone ((hv x hne).trans hvx) ((hp x hne).trans hpx) ht hlt hdisj (ih ?_ ?_)
      · intro y hy
        apply hv y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]
      · intro y hy
        apply hp y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]
  | @consBorrowed x a v S Γ' U' B' hnone hvx hpx ht hlt _ ih =>
      have hne : lookupVar ((x, .borrowed) :: Γ') x ≠ none := by simp [lookupVar]
      refine .consBorrowed hnone ((hv x hne).trans hvx) ((hp x hne).trans hpx) ht hlt (ih ?_ ?_)
      · intro y hy
        apply hv y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]
      · intro y hy
        apply hp y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]
  | @consShared x a v S Γ' U' B' hnone hvx hpx ht hlt _ ih =>
      have hne : lookupVar ((x, .shared) :: Γ') x ≠ none := by simp [lookupVar]
      refine .consShared hnone ((hv x hne).trans hvx) ((hp x hne).trans hpx) ht hlt (ih ?_ ?_)
      · intro y hy
        apply hv y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]
      · intro y hy
        apply hp y
        simp only [lookupVar]
        by_cases hxy : (x == y) = true <;> simp [hxy, hy]

theorem tokRel_env_eq {h limit tEnv tEnv' Δ T}
    (ht : TokRel h limit tEnv Δ T)
    (heq : ∀ tok, lookupTok Δ tok ≠ none → tEnv' tok = tEnv tok) :
    TokRel h limit tEnv' Δ T := by
  induction ht with
  | nil => exact .nil
  | @cons tok s a Δ' T' hnone hte htok hlt hna _ ih =>
      have hne : lookupTok ((tok, s) :: Δ') tok ≠ none := by simp [lookupTok]
      refine .cons hnone ((heq tok hne).trans hte) htok hlt hna (ih ?_)
      intro t ht'
      apply heq t
      simp only [lookupTok]
      by_cases hteq : (tok == t) = true <;> simp [hteq, ht']

theorem ctxRel_lookup_scalar {h limit vEnv pEnv Γ U B x}
    (hc : CtxRel h limit vEnv pEnv Γ U B)
    (hlk : lookupVar Γ x = some .scalar) :
    ∃ n : Int, vEnv x = some (.scalar n) ∧ pEnv x = some (.scalar n) := by
  induction hc with
  | nil => simp [lookupVar] at hlk
  | @consScalar y n Γ' U' B' _ hvy hpy _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : y = x
      · subst hyx; exact ⟨n, hvy, hpy⟩
      · have hb : (y == x) = false := beq_false_of_ne hyx
        simp [hb] at hlk
        exact ih hlk
  | @consUnique y _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp [hyx] at hlk; exact ih hlk
  | @consBorrowed y _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp [hyx] at hlk; exact ih hlk
  | @consShared y _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp [hyx] at hlk; exact ih hlk

theorem ctxRel_lookup_borrowed {h limit vEnv pEnv Γ U B x}
    (hc : CtxRel h limit vEnv pEnv Γ U B)
    (hlk : lookupVar Γ x = some .borrowed) :
    ∃ a v S, vEnv x = some (.ptr a) ∧ pEnv x = some v ∧
      ReadOnlyTree h a v S ∧ (∀ q ∈ S, q < limit) ∧ (∀ q ∈ S, q ∈ B) := by
  induction hc with
  | nil => simp [lookupVar] at hlk
  | @consScalar y _ _ _ _ _ _ _ _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp [hyx] at hlk; exact ih hlk
  | @consUnique y _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp [hyx] at hlk; exact ih hlk
  | @consBorrowed y a v S Γ' U' B' _ hvy hpy ht hlt _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : y = x
      · subst hyx
        exact ⟨a, v, S, hvy, hpy, ht, hlt, fun q hq => List.mem_append_left B' hq⟩
      · have hb : (y == x) = false := beq_false_of_ne hyx
        simp [hb] at hlk
        rcases ih hlk with ⟨a', v', S', hv', hp', ht', hlt', hsub'⟩
        exact ⟨a', v', S', hv', hp', ht', hlt', fun q hq => List.mem_append_right S (hsub' q hq)⟩
  | @consShared y _ _ S _ _ _ _ _ _ _ _ _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp [hyx] at hlk
        rcases ih hlk with ⟨a', v', S', hv', hp', ht', hlt', hsub'⟩
        exact ⟨a', v', S', hv', hp', ht', hlt', fun q hq => List.mem_append_right S (hsub' q hq)⟩

theorem ctxRel_take_unique {h limit vEnv pEnv Γ U B x}
    (hc : CtxRel h limit vEnv pEnv Γ U B)
    (hlk : lookupVar Γ x = some .unique) :
    ∃ a v S U',
      vEnv x = some (.ptr a) ∧
      pEnv x = some v ∧
      UniqueTree h a v S ∧
      (∀ q ∈ S, q < limit) ∧
      Disjoint S U' ∧
      (∀ q, q ∈ S ++ U' ↔ q ∈ U) ∧
      CtxRel h limit vEnv pEnv (removeVar Γ x) U' B := by
  induction hc with
  | nil => simp [lookupVar] at hlk
  | @consScalar y n Γ' U' B' hnone hvy hpy _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp only [hyx, Bool.false_eq_true, ↓reduceIte] at hlk
        rcases ih hlk with ⟨a, v, S, U'', hv, hp, ht, hlt, hdisj, hmem, hcrem⟩
        have hne : y ≠ x := fun heq => hyx (by simp [heq])
        refine ⟨a, v, S, U'', hv, hp, ht, hlt, hdisj, hmem, ?_⟩
        simp only [removeVar, hyx, Bool.false_eq_true, ↓reduceIte]
        exact .consScalar (by rw [lookupVar_removeVar_other _ _ _ hne]; exact hnone) hvy hpy hcrem
  | @consUnique y ay vy Sy Γ' U_rest B' hnone hvy hpy hty hlty hdisjy hrest ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : y = x
      · subst hyx
        refine ⟨ay, vy, Sy, U_rest, hvy, hpy, hty, hlty, hdisjy, fun _ => Iff.rfl, ?_⟩
        simp only [removeVar, beq_self_eq_true, ↓reduceIte]
        rw [removeVar_eq_self_of_lookup_none hnone]
        exact hrest
      · have hb : (y == x) = false := beq_false_of_ne hyx
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlk
        rcases ih hlk with ⟨a, v, S, U'', hv, hp, ht, hlt, hdisj, hmem, hcrem⟩
        have hdisjSyS : Disjoint Sy S :=
          disjoint_of_subset_right (fun q hq => (hmem q).mp (List.mem_append_left U'' hq)) hdisjy
        have hdisjSyU'' : Disjoint Sy U'' :=
          disjoint_of_subset_right (fun q hq => (hmem q).mp (List.mem_append_right S hq)) hdisjy
        refine ⟨a, v, S, Sy ++ U'', hv, hp, ht, hlt,
          disjoint_append_right.mpr ⟨disjoint_symm hdisjSyS, hdisj⟩, ?_, ?_⟩
        · intro q
          simp only [List.mem_append]
          constructor
          · rintro (hS | (hSy | hU''))
            · exact Or.inr ((hmem q).mp (List.mem_append_left U'' hS))
            · exact Or.inl hSy
            · exact Or.inr ((hmem q).mp (List.mem_append_right S hU''))
          · rintro (hSy | hUr)
            · exact Or.inr (Or.inl hSy)
            · rcases List.mem_append.mp ((hmem q).mpr hUr) with hS | hU''
              · exact Or.inl hS
              · exact Or.inr (Or.inr hU'')
        · simp only [removeVar, hb, Bool.false_eq_true, ↓reduceIte]
          exact .consUnique (by rw [lookupVar_removeVar_other _ _ _ hyx]; exact hnone)
            hvy hpy hty hlty hdisjSyU'' hcrem
  | @consBorrowed y ay vy Sy Γ' U' B' hnone hvy hpy hty hlty _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp only [hyx, Bool.false_eq_true, ↓reduceIte] at hlk
        rcases ih hlk with ⟨a, v, S, U'', hv, hp, ht, hlt, hdisj, hmem, hcrem⟩
        have hne : y ≠ x := fun heq => hyx (by simp [heq])
        refine ⟨a, v, S, U'', hv, hp, ht, hlt, hdisj, hmem, ?_⟩
        simp only [removeVar, hyx, Bool.false_eq_true, ↓reduceIte]
        exact .consBorrowed (by rw [lookupVar_removeVar_other _ _ _ hne]; exact hnone)
          hvy hpy hty hlty hcrem
  | @consShared y ay vy Sy Γ' U' B' hnone hvy hpy hty hlty _ ih =>
      simp only [lookupVar] at hlk
      by_cases hyx : (y == x) = true
      · simp [hyx] at hlk
      · simp only [hyx, Bool.false_eq_true, ↓reduceIte] at hlk
        rcases ih hlk with ⟨a, v, S, U'', hv, hp, ht, hlt, hdisj, hmem, hcrem⟩
        have hne : y ≠ x := fun heq => hyx (by simp [heq])
        refine ⟨a, v, S, U'', hv, hp, ht, hlt, hdisj, hmem, ?_⟩
        simp only [removeVar, hyx, Bool.false_eq_true, ↓reduceIte]
        exact .consShared (by rw [lookupVar_removeVar_other _ _ _ hne]; exact hnone)
          hvy hpy hty hlty hcrem

theorem ctxRel_remove_scalar_or_none {h limit vEnv pEnv Γ U B x}
    (hc : CtxRel h limit vEnv pEnv Γ U B)
    (hsn : lookupVar Γ x = some .scalar ∨ lookupVar Γ x = none) :
    CtxRel h limit vEnv pEnv (removeVar Γ x) U B := by
  induction hc with
  | nil => exact .nil
  | @consScalar y n Γ' U' B' hnone hvy hpy hrest ih =>
      by_cases hyx : y = x
      · subst hyx
        simp only [removeVar, beq_self_eq_true, ↓reduceIte]
        rw [removeVar_eq_self_of_lookup_none hnone]
        exact hrest
      · have hb : (y == x) = false := beq_false_of_ne hyx
        simp only [lookupVar, hb, Bool.false_eq_true, ↓reduceIte] at hsn
        simp only [removeVar, hb, Bool.false_eq_true, ↓reduceIte]
        exact .consScalar (by rw [lookupVar_removeVar_other _ _ _ hyx]; exact hnone) hvy hpy (ih hsn)
  | @consUnique y ay vy Sy Γ' U' B' hnone hvy hpy hty hlty hdisjy _ ih =>
      have hyx : y ≠ x := by
        intro heq; subst heq; simp [lookupVar] at hsn
      have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [lookupVar, hb, Bool.false_eq_true, ↓reduceIte] at hsn
      simp only [removeVar, hb, Bool.false_eq_true, ↓reduceIte]
      exact .consUnique (by rw [lookupVar_removeVar_other _ _ _ hyx]; exact hnone)
        hvy hpy hty hlty hdisjy (ih hsn)
  | @consBorrowed y ay vy Sy Γ' U' B' hnone hvy hpy hty hlty _ ih =>
      have hyx : y ≠ x := by
        intro heq; subst heq; simp [lookupVar] at hsn
      have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [lookupVar, hb, Bool.false_eq_true, ↓reduceIte] at hsn
      simp only [removeVar, hb, Bool.false_eq_true, ↓reduceIte]
      exact .consBorrowed (by rw [lookupVar_removeVar_other _ _ _ hyx]; exact hnone)
        hvy hpy hty hlty (ih hsn)
  | @consShared y ay vy Sy Γ' U' B' hnone hvy hpy hty hlty _ ih =>
      have hyx : y ≠ x := by
        intro heq; subst heq; simp [lookupVar] at hsn
      have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [lookupVar, hb, Bool.false_eq_true, ↓reduceIte] at hsn
      simp only [removeVar, hb, Bool.false_eq_true, ↓reduceIte]
      exact .consShared (by rw [lookupVar_removeVar_other _ _ _ hyx]; exact hnone)
        hvy hpy hty hlty (ih hsn)

theorem ctxRel_no_unique_empty {h limit vEnv pEnv Γ U B}
    (hc : CtxRel h limit vEnv pEnv Γ U B)
    (hnu : hasNoUnique Γ = true) : U = [] := by
  induction hc with
  | nil => rfl
  | consScalar _ _ _ _ ih => exact ih hnu
  | consUnique _ _ _ _ _ _ _ _ => simp [hasNoUnique] at hnu
  | consBorrowed _ _ _ _ _ _ ih => exact ih hnu
  | consShared _ _ _ _ _ _ ih => exact ih hnu

theorem tokRel_take {h limit tEnv Δ T tok s}
    (ht : TokRel h limit tEnv Δ T)
    (hlk : lookupTok Δ tok = some s) :
    ∃ a T',
      tEnv tok = some a ∧
      h a = .token s ∧
      a < limit ∧
      a ∉ T' ∧
      (∀ q, q ∈ a :: T' ↔ q ∈ T) ∧
      TokRel h limit tEnv (removeTok Δ tok) T' := by
  induction ht with
  | nil => simp [lookupTok] at hlk
  | @cons t st at_ Δ' T_rest hnone hte htok hlt hna hrest ih =>
      simp only [lookupTok] at hlk
      by_cases hteq : t = tok
      · subst hteq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk
        subst hlk
        refine ⟨at_, T_rest, hte, htok, hlt, hna, fun _ => Iff.rfl, ?_⟩
        simp only [removeTok, beq_self_eq_true, ↓reduceIte]
        rw [removeTok_eq_self_of_lookup_none hnone]
        exact hrest
      · have hb : (t == tok) = false := beq_false_of_ne hteq
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlk
        rcases ih hlk with ⟨a, T', hta, hta_tok, hta_lt, ha_not, hmem, htrem⟩
        have ha_ne_at : a ≠ at_ := fun heq => hna ((hmem at_).mp (heq ▸ List.Mem.head T'))
        have hat_not_T' : at_ ∉ T' := fun h => hna ((hmem at_).mp (List.Mem.tail a h))
        refine ⟨a, at_ :: T', hta, hta_tok, hta_lt, ?_, ?_, ?_⟩
        · intro hmem'
          cases hmem' with
          | head => exact ha_ne_at rfl
          | tail _ h => exact ha_not h
        · intro q
          constructor
          · intro hq
            cases hq with
            | head => exact List.Mem.tail at_ ((hmem a).mp (List.Mem.head T'))
            | tail _ hq' =>
                cases hq' with
                | head => exact List.Mem.head T_rest
                | tail _ hq'' => exact List.Mem.tail at_ ((hmem q).mp (List.Mem.tail a hq''))
          · intro hq
            cases hq with
            | head => exact List.Mem.tail a (List.Mem.head T')
            | tail _ hq' =>
                cases (hmem q).mpr hq' with
                | head => exact List.Mem.head (at_ :: T')
                | tail _ hq'' => exact List.Mem.tail a (List.Mem.tail at_ hq'')
        · simp only [removeTok, hb, Bool.false_eq_true, ↓reduceIte]
          have hnone' : lookupTok (removeTok Δ' tok) t = none := by
            rw [lookupTok_removeTok_other _ _ _ hteq]
            exact hnone
          exact .cons hnone' hte htok hlt hat_not_T' htrem


/-- Value relation for the result of evaluating an expression with return cardinality `rc`. -/
def RetValRel (h : Heap) (limit : Nat) (rc : RetCard) (v : Val) (pv : PureVal) (R : List Addr) : Prop :=
  match rc with
  | .retScalar => ∃ n : Int, v = .scalar n ∧ pv = .scalar n ∧ R = []
  | .retUnique => ∃ a : Addr, v = .ptr a ∧ UniqueTree h a pv R ∧ (∀ q ∈ R, q < limit)

/-- Unpack `checkFipFn fn = true` into parameter distinctness and body check result. -/
theorem checkFipFn_spec {fn : FnDef} (hfn : checkFipFn fn = true) :
    fn.uniqParam ≠ fn.scalarParam ∧
    fn.uniqParam ≠ fn.borrowParam ∧
    fn.scalarParam ≠ fn.borrowParam ∧
    ∃ Γ_out,
      checkFipExpr [(fn.uniqParam, .unique), (fn.scalarParam, .scalar), (fn.borrowParam, .borrowed)]
                   [] fn.body = some (.retUnique, Γ_out, []) ∧
      hasNoUnique Γ_out = true := by
  unfold checkFipFn at hfn
  by_cases h1 : fn.uniqParam == fn.scalarParam
  · simp [h1] at hfn
  · by_cases h2 : fn.uniqParam == fn.borrowParam
    · simp [h1, h2] at hfn
    · by_cases h3 : fn.scalarParam == fn.borrowParam
      · simp [h1, h2, h3] at hfn
      · simp only [h1, h2, h3, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hfn
        have hne1 : fn.uniqParam ≠ fn.scalarParam := fun heq => h1 (by simp [heq])
        have hne2 : fn.uniqParam ≠ fn.borrowParam := fun heq => h2 (by simp [heq])
        have hne3 : fn.scalarParam ≠ fn.borrowParam := fun heq => h3 (by simp [heq])
        cases hchk : checkFipExpr [(fn.uniqParam, .unique), (fn.scalarParam, .scalar),
                                   (fn.borrowParam, .borrowed)] [] fn.body with
        | none => simp [hchk] at hfn
        | some res =>
            rcases res with ⟨rc, Γ_out, Δ_out⟩
            cases rc with
            | retScalar => simp [hchk] at hfn
            | retUnique =>
                cases Δ_out with
                | nil =>
                    simp only [hchk] at hfn
                    exact ⟨hne1, hne2, hne3, Γ_out, rfl, hfn⟩
                | cons _ _ => simp [hchk] at hfn

/-- Main inductive soundness theorem for `@inPlace` (`fip`) expressions:
    Every expression accepted by `checkFipExpr` executes with zero heap frontier growth,
    zero fresh allocations, zero frees, zero COW copies, exact owned-footprint conservation,
    frame preservation for all borrowed/external heap cells, and bit-identical semantics to
    pure immutable evaluation. -/
theorem fip_expr_sound (fn : FnDef) (hfn : checkFipFn fn = true) :
    ∀ (fuel : Nat) {st : FipState} {vEnv : ValEnv} {tEnv : TokEnv} {pEnv : PureEnv}
      {Γ Γ_out : VarCtx} {Δ Δ_out : TokCtx} {rc : RetCard}
      {U B T F : List Addr} {e : Expr} {pureRes : PureVal},
      checkFipExpr Γ Δ e = some (rc, Γ_out, Δ_out) →
      StateRel st.heap st.nextAddr vEnv tEnv pEnv Γ Δ U B T F →
      evalPure fn fuel pEnv e = some pureRes →
      ∃ (resVal : Val) (st' : FipState) (R U_out T_out : List Addr),
        evalFip fn fuel st vEnv tEnv e = some (resVal, st') ∧
        st'.nextAddr = st.nextAddr ∧
        st'.metrics.allocs = st.metrics.allocs ∧
        st'.metrics.frees = st.metrics.frees ∧
        st'.metrics.cowCopies = st.metrics.cowCopies ∧
        RetValRel st'.heap st.nextAddr rc resVal pureRes R ∧
        StateRel st'.heap st.nextAddr vEnv tEnv pEnv Γ_out Δ_out U_out B T_out (R ++ F) ∧
        (∀ q, q ∈ R ++ U_out ++ T_out ↔ q ∈ U ++ T) ∧
        (∀ q, q ∉ U ++ T → st'.heap q = st.heap q) := by
  intro fuel
  induction fuel with
  | zero =>
      intro st vEnv tEnv pEnv Γ Γ_out Δ Δ_out rc U B T F e pureRes _ _ hpure
      simp [evalPure] at hpure
  | succ f ih =>
      intro st vEnv tEnv pEnv Γ Γ_out Δ Δ_out rc U B T F e pureRes hchk hrel hpure
      cases e with
      | lit n =>
          simp only [checkFipExpr, Option.some.injEq, Prod.mk.injEq] at hchk
          rcases hchk with ⟨rfl, rfl, rfl⟩
          simp only [evalPure, Option.some.injEq] at hpure
          subst hpure
          refine ⟨.scalar n, st, [], U, T, rfl, rfl, rfl, rfl, rfl,
            ⟨n, rfl, rfl, rfl⟩, ?_, fun _ => Iff.rfl, fun _ _ => rfl⟩
          exact { hrel with disjUF := hrel.disjUF, disjTF := hrel.disjTF }
      | var x =>
          simp only [checkFipExpr] at hchk
          cases hx : lookupVar Γ x with
          | none => simp [hx] at hchk
          | some cx =>
              cases cx with
              | scalar =>
                  simp only [hx, Option.some.injEq, Prod.mk.injEq] at hchk
                  rcases hchk with ⟨rfl, rfl, rfl⟩
                  rcases ctxRel_lookup_scalar hrel.ctxRel hx with ⟨n, hvn, hpn⟩
                  simp only [evalPure, hpn, Option.some.injEq] at hpure
                  subst hpure
                  refine ⟨.scalar n, st, [], U, T, ?_, rfl, rfl, rfl, rfl,
                    ⟨n, rfl, rfl, rfl⟩, hrel, fun _ => Iff.rfl, fun _ _ => rfl⟩
                  simp [evalFip, hvn]
              | unique =>
                  simp only [hx, Option.some.injEq, Prod.mk.injEq] at hchk
                  rcases hchk with ⟨rfl, rfl, rfl⟩
                  rcases ctxRel_take_unique hrel.ctxRel hx with
                    ⟨a, v, S, U', hva, hpv, ht, hlt, hdisjSU', hmemU, hcrem⟩
                  simp only [evalPure, hpv, Option.some.injEq] at hpure
                  subst hpure
                  have hU'_sub : ∀ q, q ∈ U' → q ∈ U := fun q hq =>
                    (hmemU q).mp (List.mem_append_right S hq)
                  have hS_sub : ∀ q, q ∈ S → q ∈ U := fun q hq =>
                    (hmemU q).mp (List.mem_append_left U' hq)
                  refine ⟨.ptr a, st, S, U', T, ?_, rfl, rfl, rfl, rfl,
                    ⟨a, rfl, ht, hlt⟩, ?_, ?_, fun _ _ => rfl⟩
                  · simp [evalFip, hva]
                  · exact {
                      frontier := hrel.frontier
                      ctxRel := hcrem
                      tokRel := hrel.tokRel
                      disjUT := disjoint_of_subset_left hU'_sub hrel.disjUT
                      disjUB := disjoint_of_subset_left hU'_sub hrel.disjUB
                      disjTB := hrel.disjTB
                      disjUF := disjoint_append_right.mpr
                        ⟨disjoint_symm hdisjSU', disjoint_of_subset_left hU'_sub hrel.disjUF⟩
                      disjTF := disjoint_append_right.mpr
                        ⟨disjoint_symm (disjoint_of_subset_left hS_sub hrel.disjUT), hrel.disjTF⟩
                    }
                  · intro q
                    simp only [List.mem_append]
                    constructor
                    · rintro ((hS | hU') | hT)
                      · exact Or.inl (hS_sub q hS)
                      · exact Or.inl (hU'_sub q hU')
                      · exact Or.inr hT
                    · rintro (hU | hT)
                      · rcases List.mem_append.mp ((hmemU q).mpr hU) with hS | hU'
                        · exact Or.inl (Or.inl hS)
                        · exact Or.inl (Or.inr hU')
                      · exact Or.inr hT
              | borrowed => simp [hx] at hchk
              | shared => simp [hx] at hchk
      | binOp op x y =>
          simp only [checkFipExpr] at hchk
          cases hx : lookupVar Γ x <;> cases hy : lookupVar Γ y <;> simp [hx, hy] at hchk
          rename_i cx cy
          cases cx <;> cases cy <;> simp at hchk
          rcases hchk with ⟨rfl, rfl, rfl⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel hx with ⟨nx, hvx, hpx⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel hy with ⟨ny, hvy, hpy⟩
          simp only [evalPure, hpx, hpy, Option.some.injEq] at hpure
          subst hpure
          refine ⟨.scalar (evalBinOp op nx ny), st, [], U, T, ?_, rfl, rfl, rfl, rfl,
            ⟨evalBinOp op nx ny, rfl, rfl, rfl⟩, hrel, fun _ => Iff.rfl, fun _ _ => rfl⟩
          simp [evalFip, hvx, hvy]
      | readPayload x =>
          simp only [checkFipExpr] at hchk
          cases hx : lookupVar Γ x <;> simp [hx] at hchk
          rename_i cx
          cases cx <;> simp at hchk
          rcases hchk with ⟨rfl, rfl, rfl⟩
          rcases ctxRel_lookup_borrowed hrel.ctxRel hx with ⟨a, v, S, hva, hpv, hro, _, _⟩
          cases hro with
          | node0 _ hha =>
              simp only [evalPure, hpv, PureVal.getPayload, Option.some.injEq] at hpure
              subst hpure
              refine ⟨.scalar _, st, [], U, T, ?_, rfl, rfl, rfl, rfl,
                ⟨_, rfl, rfl, rfl⟩, hrel, fun _ => Iff.rfl, fun _ _ => rfl⟩
              simp [evalFip, hva, hha, CellBody.payload]
          | node1 _ hha _ =>
              simp only [evalPure, hpv, PureVal.getPayload, Option.some.injEq] at hpure
              subst hpure
              refine ⟨.scalar _, st, [], U, T, ?_, rfl, rfl, rfl, rfl,
                ⟨_, rfl, rfl, rfl⟩, hrel, fun _ => Iff.rfl, fun _ _ => rfl⟩
              simp [evalFip, hva, hha, CellBody.payload]
          | node2 _ hha _ _ =>
              simp only [evalPure, hpv, PureVal.getPayload, Option.some.injEq] at hpure
              subst hpure
              refine ⟨.scalar _, st, [], U, T, ?_, rfl, rfl, rfl, rfl,
                ⟨_, rfl, rfl, rfl⟩, hrel, fun _ => Iff.rfl, fun _ _ => rfl⟩
              simp [evalFip, hva, hha, CellBody.payload]
      | updatePayload x v =>
          simp only [checkFipExpr] at hchk
          cases hx : lookupVar Γ x <;> cases hv : lookupVar Γ v <;> simp [hx, hv] at hchk
          rename_i cx cv
          cases cx <;> cases cv <;> simp at hchk
          rcases hchk with ⟨rfl, rfl, rfl⟩
          rcases ctxRel_take_unique hrel.ctxRel hx with
            ⟨a, vx, S, U', hva, hpvx, ht, hlt, hdisjSU', hmemU, hcrem⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel hv with ⟨p', hvv, hpv⟩
          rcases uniqueTree_updatePayload ht p' with ⟨b, hha, ht'⟩
          have haS : a ∈ S := uniqueTree_root_mem ht
          have haU : a ∈ U := (hmemU a).mp (List.mem_append_left U' haS)
          have hS_sub : ∀ q, q ∈ S → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_left U' hq)
          have hU'_sub : ∀ q, q ∈ U' → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_right S hq)
          have ha_not_U' : a ∉ U' := hdisjSU' a haS
          have ha_not_B : a ∉ B := hrel.disjUB a haU
          have ha_not_T : a ∉ T := hrel.disjUT a haU
          have hp_eq : pureRes = vx.withPayload p' := by
            cases ht <;> simp [evalPure, hpvx, hpv] at hpure <;> exact hpure.symm
          subst hp_eq
          let h' := heapSet st.heap a (.live { rc := 1, body := b.withPayload p' })
          let st' : FipState := { st with
            heap := h',
            metrics := { st.metrics with inPlaceUpdates := st.metrics.inPlaceUpdates + 1 } }
          refine ⟨.ptr a, st', S, U', T, ?_, rfl, rfl, rfl, rfl,
            ⟨a, rfl, ht', hlt⟩, ?_, ?_, ?_⟩
          · simp [evalFip, hva, hvv, hha, st', h']
          · exact {
              frontier := fun q hq => by
                have hqa : q ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le (hlt a haS) hq)
                exact (heapSet_other st.heap a q _ hqa).trans (hrel.frontier q hq)
              ctxRel := ctxRel_frame hcrem
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_U' (heq ▸ hq)))
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_B (heq ▸ hq)))
              tokRel := tokRel_frame hrel.tokRel
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_T (heq ▸ hq)))
              disjUT := disjoint_of_subset_left hU'_sub hrel.disjUT
              disjUB := disjoint_of_subset_left hU'_sub hrel.disjUB
              disjTB := hrel.disjTB
              disjUF := disjoint_append_right.mpr
                ⟨disjoint_symm hdisjSU', disjoint_of_subset_left hU'_sub hrel.disjUF⟩
              disjTF := disjoint_append_right.mpr
                ⟨disjoint_symm (disjoint_of_subset_left hS_sub hrel.disjUT), hrel.disjTF⟩
            }
          · intro q
            simp only [List.mem_append]
            constructor
            · rintro ((hS | hU') | hT)
              · exact Or.inl (hS_sub q hS)
              · exact Or.inl (hU'_sub q hU')
              · exact Or.inr hT
            · rintro (hU | hT)
              · rcases List.mem_append.mp ((hmemU q).mpr hU) with hS | hU'
                · exact Or.inl (Or.inl hS)
                · exact Or.inl (Or.inr hU')
              · exact Or.inr hT
          · intro q hq
            have hqa : q ≠ a := fun heq => hq (List.mem_append_left T (heq ▸ haU))
            exact heapSet_other st.heap a q _ hqa
      | tryReuse0 tok tagVar pVar =>
          simp only [checkFipExpr] at hchk
          cases htok : lookupTok Δ tok <;> cases htg : lookupVar Γ tagVar <;>
            cases hp : lookupVar Γ pVar <;> simp [htok, htg, hp] at hchk
          rename_i st_s ctg cp
          cases st_s <;> cases ctg <;> cases cp <;> simp at hchk
          rcases hchk with ⟨rfl, rfl, rfl⟩
          rcases tokRel_take hrel.tokRel htok with ⟨a, T', hta, hha, halt, ha_not_T', hmemT, htrem⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel htg with ⟨t, hvt, hpt⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel hp with ⟨p, hvp, hpp⟩
          simp only [evalPure, hpt, hpp, Option.some.injEq] at hpure
          subst hpure
          have haT : a ∈ T := (hmemT a).mp (List.Mem.head T')
          have hT'_sub : ∀ q, q ∈ T' → q ∈ T := fun q hq => (hmemT q).mp (List.Mem.tail a hq)
          have ha_not_U : a ∉ U := fun h => hrel.disjUT a h haT
          have ha_not_B : a ∉ B := hrel.disjTB a haT
          let h' := heapSet st.heap a (.live { rc := 1, body := .body0 t p })
          let st' : FipState := { st with
            heap := h',
            metrics := { st.metrics with reuses := st.metrics.reuses + 1 } }
          refine ⟨.ptr a, st', [a], U, T', ?_, rfl, rfl, rfl, rfl,
            ⟨a, rfl, .node0 (heapSet_self st.heap a _), fun q hq => by
              cases hq with
              | head => exact halt
              | tail _ h => cases h⟩, ?_, ?_, ?_⟩
          · simp [evalFip, hta, hvt, hvp, hha, st', h']
          · exact {
              frontier := fun q hq => by
                have hqa : q ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hq)
                exact (heapSet_other st.heap a q _ hqa).trans (hrel.frontier q hq)
              ctxRel := ctxRel_frame hrel.ctxRel
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_U (heq ▸ hq)))
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_B (heq ▸ hq)))
              tokRel := tokRel_frame htrem
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_T' (heq ▸ hq)))
              disjUT := disjoint_of_subset_right hT'_sub hrel.disjUT
              disjUB := hrel.disjUB
              disjTB := disjoint_of_subset_left hT'_sub hrel.disjTB
              disjUF := disjoint_append_right.mpr
                ⟨disjoint_cons_right.mpr ⟨ha_not_U, disjoint_nil_right U⟩, hrel.disjUF⟩
              disjTF := disjoint_append_right.mpr
                ⟨disjoint_cons_right.mpr ⟨ha_not_T', disjoint_nil_right T'⟩,
                 disjoint_of_subset_left hT'_sub hrel.disjTF⟩
            }
          · intro q
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ((rfl | hU) | hT')
              · exact Or.inr haT
              · exact Or.inl hU
              · exact Or.inr (hT'_sub q hT')
            · rintro (hU | hT)
              · exact Or.inl (Or.inr hU)
              · cases (hmemT q).mpr hT with
                | head => exact Or.inl (Or.inl rfl)
                | tail _ hT' => exact Or.inr hT'
          · intro q hq
            have hqa : q ≠ a := fun heq => hq (List.mem_append_right U (heq ▸ haT))
            exact heapSet_other st.heap a q _ hqa
      | tryReuse1 tok tagVar pVar c0Var =>
          simp only [checkFipExpr] at hchk
          cases htok : lookupTok Δ tok <;> cases htg : lookupVar Γ tagVar <;>
            cases hp : lookupVar Γ pVar <;> cases hc0 : lookupVar Γ c0Var <;>
            simp [htok, htg, hp, hc0] at hchk
          rename_i st_s ctg cp cc0
          cases st_s <;> cases ctg <;> cases cp <;> cases cc0 <;> simp at hchk
          rcases hchk with ⟨rfl, rfl, rfl⟩
          rcases tokRel_take hrel.tokRel htok with ⟨a, T', hta, hha, halt, ha_not_T', hmemT, htrem⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel htg with ⟨t, hvt, hpt⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel hp with ⟨p, hvp, hpp⟩
          rcases ctxRel_take_unique hrel.ctxRel hc0 with
            ⟨c0, v0, S0, U', hvc0, hpv0, ht0, hlt0, hdisjS0U', hmemU, hcrem⟩
          simp only [evalPure, hpt, hpp, hpv0, Option.some.injEq] at hpure
          subst hpure
          have haT : a ∈ T := (hmemT a).mp (List.Mem.head T')
          have hT'_sub : ∀ q, q ∈ T' → q ∈ T := fun q hq => (hmemT q).mp (List.Mem.tail a hq)
          have hS0_sub : ∀ q, q ∈ S0 → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_left U' hq)
          have hU'_sub : ∀ q, q ∈ U' → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_right S0 hq)
          have ha_not_U : a ∉ U := fun h => hrel.disjUT a h haT
          have ha_not_S0 : a ∉ S0 := fun h => ha_not_U (hS0_sub a h)
          have ha_not_U' : a ∉ U' := fun h => ha_not_U (hU'_sub a h)
          have ha_not_B : a ∉ B := hrel.disjTB a haT
          let h' := heapSet st.heap a (.live { rc := 1, body := .body1 t p c0 })
          let st' : FipState := { st with
            heap := h',
            metrics := { st.metrics with reuses := st.metrics.reuses + 1 } }
          have ht0' : UniqueTree h' c0 v0 S0 :=
            uniqueTree_frame ht0 (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_S0 (heq ▸ hq)))
          refine ⟨.ptr a, st', a :: S0, U', T', ?_, rfl, rfl, rfl, rfl,
            ⟨a, rfl, .node1 (heapSet_self st.heap a _) ht0' ha_not_S0, fun q hq => by
              cases hq with
              | head => exact halt
              | tail _ hq' => exact hlt0 q hq'⟩, ?_, ?_, ?_⟩
          · simp [evalFip, hta, hvt, hvp, hvc0, hha, st', h']
          · exact {
              frontier := fun q hq => by
                have hqa : q ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hq)
                exact (heapSet_other st.heap a q _ hqa).trans (hrel.frontier q hq)
              ctxRel := ctxRel_frame hcrem
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_U' (heq ▸ hq)))
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_B (heq ▸ hq)))
              tokRel := tokRel_frame htrem
                (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_T' (heq ▸ hq)))
              disjUT := disjoint_of_subset_left hU'_sub (disjoint_of_subset_right hT'_sub hrel.disjUT)
              disjUB := disjoint_of_subset_left hU'_sub hrel.disjUB
              disjTB := disjoint_of_subset_left hT'_sub hrel.disjTB
              disjUF := disjoint_append_right.mpr
                ⟨disjoint_cons_right.mpr ⟨ha_not_U', disjoint_symm hdisjS0U'⟩,
                 disjoint_of_subset_left hU'_sub hrel.disjUF⟩
              disjTF := disjoint_append_right.mpr
                ⟨disjoint_cons_right.mpr ⟨ha_not_T',
                   disjoint_symm (disjoint_of_subset_left hS0_sub
                     (disjoint_of_subset_right hT'_sub hrel.disjUT))⟩,
                 disjoint_of_subset_left hT'_sub hrel.disjTF⟩
            }
          · intro q
            simp only [List.mem_append, List.mem_cons]
            constructor
            · rintro (((rfl | hS0) | hU') | hT')
              · exact Or.inr haT
              · exact Or.inl (hS0_sub q hS0)
              · exact Or.inl (hU'_sub q hU')
              · exact Or.inr (hT'_sub q hT')
            · rintro (hU | hT)
              · rcases List.mem_append.mp ((hmemU q).mpr hU) with hS0 | hU'
                · exact Or.inl (Or.inl (Or.inr hS0))
                · exact Or.inl (Or.inr hU')
              · cases (hmemT q).mpr hT with
                | head => exact Or.inl (Or.inl (Or.inl rfl))
                | tail _ hT' => exact Or.inr hT'
          · intro q hq
            have hqa : q ≠ a := fun heq => hq (List.mem_append_right U (heq ▸ haT))
            exact heapSet_other st.heap a q _ hqa
      | tryReuse2 tok tagVar pVar c0Var c1Var =>
          simp only [checkFipExpr] at hchk
          by_cases hsame : (c0Var == c1Var) = true
          · simp [hsame] at hchk
          · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hchk
            have hc01_ne : c1Var ≠ c0Var := fun heq => hsame (by simp [heq])
            cases htok : lookupTok Δ tok <;> cases htg : lookupVar Γ tagVar <;>
              cases hp : lookupVar Γ pVar <;> cases hc0 : lookupVar Γ c0Var <;>
              cases hc1 : lookupVar Γ c1Var <;> simp [htok, htg, hp, hc0, hc1] at hchk
            rename_i st_s ctg cp cc0 cc1
            cases st_s <;> cases ctg <;> cases cp <;> cases cc0 <;> cases cc1 <;> simp at hchk
            rcases hchk with ⟨rfl, rfl, rfl⟩
            rcases tokRel_take hrel.tokRel htok with ⟨a, T', hta, hha, halt, ha_not_T', hmemT, htrem⟩
            rcases ctxRel_lookup_scalar hrel.ctxRel htg with ⟨t, hvt, hpt⟩
            rcases ctxRel_lookup_scalar hrel.ctxRel hp with ⟨p, hvp, hpp⟩
            rcases ctxRel_take_unique hrel.ctxRel hc0 with
              ⟨c0, v0, S0, U1, hvc0, hpv0, ht0, hlt0, hdisjS0U1, hmemU1, hcrem1⟩
            have hc1' : lookupVar (removeVar Γ c0Var) c1Var = some .unique := by
              rw [lookupVar_removeVar_other _ _ _ hc01_ne]; exact hc1
            rcases ctxRel_take_unique hcrem1 hc1' with
              ⟨c1, v1, S1, U2, hvc1, hpv1, ht1, hlt1, hdisjS1U2, hmemU2, hcrem2⟩
            simp only [evalPure, hpt, hpp, hpv0, hpv1, Option.some.injEq] at hpure
            subst hpure
            have haT : a ∈ T := (hmemT a).mp (List.Mem.head T')
            have hT'_sub : ∀ q, q ∈ T' → q ∈ T := fun q hq => (hmemT q).mp (List.Mem.tail a hq)
            have hS0_sub : ∀ q, q ∈ S0 → q ∈ U := fun q hq => (hmemU1 q).mp (List.mem_append_left U1 hq)
            have hS1_sub : ∀ q, q ∈ S1 → q ∈ U := fun q hq =>
              (hmemU1 q).mp (List.mem_append_right S0 ((hmemU2 q).mp (List.mem_append_left U2 hq)))
            have hU2_sub : ∀ q, q ∈ U2 → q ∈ U := fun q hq =>
              (hmemU1 q).mp (List.mem_append_right S0 ((hmemU2 q).mp (List.mem_append_right S1 hq)))
            have ha_not_U : a ∉ U := fun h => hrel.disjUT a h haT
            have ha_not_S0 : a ∉ S0 := fun h => ha_not_U (hS0_sub a h)
            have ha_not_S1 : a ∉ S1 := fun h => ha_not_U (hS1_sub a h)
            have ha_not_U2 : a ∉ U2 := fun h => ha_not_U (hU2_sub a h)
            have ha_not_B : a ∉ B := hrel.disjTB a haT
            have hdisjS0S1 : Disjoint S0 S1 :=
              disjoint_of_subset_right (fun q hq => (hmemU2 q).mp (List.mem_append_left U2 hq)) hdisjS0U1
            have hdisjS0U2 : Disjoint S0 U2 :=
              disjoint_of_subset_right (fun q hq => (hmemU2 q).mp (List.mem_append_right S1 hq)) hdisjS0U1
            let h' := heapSet st.heap a (.live { rc := 1, body := .body2 t p c0 c1 })
            let st' : FipState := { st with
              heap := h',
              metrics := { st.metrics with reuses := st.metrics.reuses + 1 } }
            have ht0' : UniqueTree h' c0 v0 S0 :=
              uniqueTree_frame ht0 (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_S0 (heq ▸ hq)))
            have ht1' : UniqueTree h' c1 v1 S1 :=
              uniqueTree_frame ht1 (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_S1 (heq ▸ hq)))
            refine ⟨.ptr a, st', a :: (S0 ++ S1), U2, T', ?_, rfl, rfl, rfl, rfl,
              ⟨a, rfl, .node2 (heapSet_self st.heap a _) ht0' ht1' ha_not_S0 ha_not_S1 hdisjS0S1,
                fun q hq => by
                  cases hq with
                  | head => exact halt
                  | tail _ hq' =>
                      rcases List.mem_append.mp hq' with h0 | h1
                      · exact hlt0 q h0
                      · exact hlt1 q h1⟩, ?_, ?_, ?_⟩
            · simp [evalFip, hta, hvt, hvp, hvc0, hvc1, hha, st', h']
            · exact {
                frontier := fun q hq => by
                  have hqa : q ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hq)
                  exact (heapSet_other st.heap a q _ hqa).trans (hrel.frontier q hq)
                ctxRel := ctxRel_frame hcrem2
                  (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_U2 (heq ▸ hq)))
                  (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_B (heq ▸ hq)))
                tokRel := tokRel_frame htrem
                  (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_T' (heq ▸ hq)))
                disjUT := disjoint_of_subset_left hU2_sub (disjoint_of_subset_right hT'_sub hrel.disjUT)
                disjUB := disjoint_of_subset_left hU2_sub hrel.disjUB
                disjTB := disjoint_of_subset_left hT'_sub hrel.disjTB
                disjUF := disjoint_append_right.mpr
                  ⟨disjoint_cons_right.mpr ⟨ha_not_U2,
                     disjoint_append_right.mpr ⟨disjoint_symm hdisjS0U2, disjoint_symm hdisjS1U2⟩⟩,
                   disjoint_of_subset_left hU2_sub hrel.disjUF⟩
                disjTF := disjoint_append_right.mpr
                  ⟨disjoint_cons_right.mpr ⟨ha_not_T',
                     disjoint_append_right.mpr
                       ⟨disjoint_symm (disjoint_of_subset_left hS0_sub
                          (disjoint_of_subset_right hT'_sub hrel.disjUT)),
                        disjoint_symm (disjoint_of_subset_left hS1_sub
                          (disjoint_of_subset_right hT'_sub hrel.disjUT))⟩⟩,
                   disjoint_of_subset_left hT'_sub hrel.disjTF⟩
              }
            · intro q
              simp only [List.mem_append, List.mem_cons]
              constructor
              · rintro (((rfl | (hS0 | hS1)) | hU2) | hT')
                · exact Or.inr haT
                · exact Or.inl (hS0_sub q hS0)
                · exact Or.inl (hS1_sub q hS1)
                · exact Or.inl (hU2_sub q hU2)
                · exact Or.inr (hT'_sub q hT')
              · rintro (hU | hT)
                · rcases List.mem_append.mp ((hmemU1 q).mpr hU) with hS0 | hU1
                  · exact Or.inl (Or.inl (Or.inr (Or.inl hS0)))
                  · rcases List.mem_append.mp ((hmemU2 q).mpr hU1) with hS1 | hU2
                    · exact Or.inl (Or.inl (Or.inr (Or.inr hS1)))
                    · exact Or.inl (Or.inr hU2)
                · cases (hmemT q).mpr hT with
                  | head => exact Or.inl (Or.inl (Or.inl rfl))
                  | tail _ hT' => exact Or.inr hT'
            · intro q hq
              have hqa : q ≠ a := fun heq => hq (List.mem_append_right U (heq ▸ haT))
              exact heapSet_other st.heap a q _ hqa
      | freshAlloc0 _ _ =>
          simp [checkFipExpr] at hchk
      | letBind x e1 e2 =>
          simp only [checkFipExpr] at hchk
          cases h1 : checkFipExpr Γ Δ e1 with
          | none => simp [h1] at hchk
          | some r1 =>
              rcases r1 with ⟨rc1, Γ1, Δ1⟩
              simp only [h1] at hchk
              cases hfx : lookupVar Γ1 x with
              | some _ => simp [hfx] at hchk
              | none =>
                  simp only [hfx] at hchk
                  cases h2 : checkFipExpr ((x, rc1.toCard) :: Γ1) Δ1 e2 with
                  | none => simp [h2] at hchk
                  | some r2 =>
                      rcases r2 with ⟨rc2, Γ2, Δ2⟩
                      simp only [h2] at hchk
                      simp only [evalPure] at hpure
                      cases hp1 : evalPure fn f pEnv e1 with
                      | none => simp [hp1] at hpure
                      | some pv1 =>
                          simp only [hp1] at hpure
                          rcases ih h1 hrel hp1 with
                            ⟨v1, st1, R1, U1, T1, hf1, hnext1, halloc1, hfree1, hcow1,
                             hret1, hrel1, hcons1, hframe1⟩
                          have hrel1' : StateRel st1.heap st1.nextAddr
                              (vEnvSet vEnv x v1) tEnv (pEnvSet pEnv x pv1)
                              ((x, rc1.toCard) :: Γ1) Δ1 (R1 ++ U1) B T1 F := by
                            rw [hnext1]
                            have hctx1_env : CtxRel st1.heap st.nextAddr
                                (vEnvSet vEnv x v1) (pEnvSet pEnv x pv1) Γ1 U1 B :=
                              ctxRel_env_eq hrel1.ctxRel
                                (fun y hy => by
                                  have hyx : y ≠ x := fun heq => hy (heq ▸ hfx)
                                  simp [vEnvSet, hyx])
                                (fun y hy => by
                                  have hyx : y ≠ x := fun heq => hy (heq ▸ hfx)
                                  simp [pEnvSet, hyx])
                            have hR1_sub : ∀ q, q ∈ R1 → q ∈ U ++ T := fun q hq =>
                              (hcons1 q).mp (List.mem_append_left T1 (List.mem_append_left U1 hq))
                            have hR1B : Disjoint R1 B :=
                              disjoint_of_subset_left hR1_sub (disjoint_append_left.mpr ⟨hrel.disjUB, hrel.disjTB⟩)
                            have hR1F : Disjoint R1 F :=
                              disjoint_of_subset_left hR1_sub (disjoint_append_left.mpr ⟨hrel.disjUF, hrel.disjTF⟩)
                            cases rc1 with
                            | retScalar =>
                                rcases hret1 with ⟨n1, rfl, rfl, rfl⟩
                                exact {
                                  frontier := hrel1.frontier
                                  ctxRel := .consScalar (n := n1) hfx (by simp [vEnvSet]) (by simp [pEnvSet]) hctx1_env
                                  tokRel := hrel1.tokRel
                                  disjUT := hrel1.disjUT
                                  disjUB := hrel1.disjUB
                                  disjTB := hrel1.disjTB
                                  disjUF := (disjoint_append_right.mp hrel1.disjUF).2
                                  disjTF := (disjoint_append_right.mp hrel1.disjTF).2
                                }
                            | retUnique =>
                                rcases hret1 with ⟨a1, rfl, ht1, hlt1⟩
                                have hdisjR1U1 : Disjoint R1 U1 :=
                                  disjoint_symm (disjoint_append_right.mp hrel1.disjUF).1
                                have hdisjR1T1 : Disjoint R1 T1 :=
                                  disjoint_symm (disjoint_append_right.mp hrel1.disjTF).1
                                exact {
                                  frontier := hrel1.frontier
                                  ctxRel := .consUnique hfx (by simp [vEnvSet]) (by simp [pEnvSet])
                                    ht1 hlt1 hdisjR1U1 hctx1_env
                                  tokRel := hrel1.tokRel
                                  disjUT := disjoint_append_left.mpr ⟨hdisjR1T1, hrel1.disjUT⟩
                                  disjUB := disjoint_append_left.mpr ⟨hR1B, hrel1.disjUB⟩
                                  disjTB := hrel1.disjTB
                                  disjUF := disjoint_append_left.mpr
                                    ⟨hR1F, (disjoint_append_right.mp hrel1.disjUF).2⟩
                                  disjTF := (disjoint_append_right.mp hrel1.disjTF).2
                                }
                          rcases ih h2 hrel1' hpure with
                            ⟨v2, st2, R2, U2, T2, hf2, hnext2, halloc2, hfree2, hcow2,
                             hret2, hrel2, hcons2, hframe2⟩
                          rw [hnext1] at hnext2 hret2 hrel2
                          have hcons_all : ∀ q, q ∈ R2 ++ U2 ++ T2 ↔ q ∈ U ++ T := fun q => by
                            rw [hcons2 q]
                            exact hcons1 q
                          have hframe_all : ∀ q, q ∉ U ++ T → st2.heap q = st.heap q := fun q hq => by
                            have hq1 : q ∉ (R1 ++ U1) ++ T1 := fun h => hq ((hcons1 q).mp h)
                            exact (hframe2 q hq1).trans (hframe1 q hq)
                          cases rc1 with
                          | retUnique =>
                              cases hx2 : lookupVar Γ2 x with
                              | some _ => simp [hx2] at hchk
                              | none =>
                                  simp only [hx2, Option.some.injEq, Prod.mk.injEq] at hchk
                                  rcases hchk with ⟨rfl, rfl, rfl⟩
                                  have hctx2_orig : CtxRel st2.heap st.nextAddr vEnv pEnv Γ2 U2 B :=
                                    ctxRel_env_eq hrel2.ctxRel
                                      (fun y hy => by
                                        have hyx : y ≠ x := fun heq => hy (heq ▸ hx2)
                                        simp [vEnvSet, hyx])
                                      (fun y hy => by
                                        have hyx : y ≠ x := fun heq => hy (heq ▸ hx2)
                                        simp [pEnvSet, hyx])
                                  refine ⟨v2, st2, R2, U2, T2, ?_, hnext2,
                                    halloc2.trans halloc1, hfree2.trans hfree1, hcow2.trans hcow1,
                                    hret2, { hrel2 with ctxRel := hctx2_orig }, hcons_all, hframe_all⟩
                                  simp [evalFip, hf1, hf2]
                          | retScalar =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hchk
                              rcases hchk with ⟨rfl, rfl, rfl⟩
                              have hx2_sn : lookupVar Γ2 x = some .scalar ∨ lookupVar Γ2 x = none := by
                                cases hx2 : lookupVar Γ2 x with
                                | none => exact Or.inr rfl
                                | some cx =>
                                    have hsub := checkFipExpr_var_sub h2 x cx hx2
                                    simp [lookupVar, RetCard.toCard] at hsub
                                    exact Or.inl (by rw [← hsub])
                              have hctx2_rem := ctxRel_remove_scalar_or_none hrel2.ctxRel hx2_sn
                              have hctx2_orig : CtxRel st2.heap st.nextAddr vEnv pEnv (removeVar Γ2 x) U2 B :=
                                ctxRel_env_eq hctx2_rem
                                  (fun y hy => by
                                    have hyx : y ≠ x := fun heq => hy (heq ▸ lookupVar_removeVar_self Γ2 x)
                                    simp [vEnvSet, hyx])
                                  (fun y hy => by
                                    have hyx : y ≠ x := fun heq => hy (heq ▸ lookupVar_removeVar_self Γ2 x)
                                    simp [pEnvSet, hyx])
                              refine ⟨v2, st2, R2, U2, T2, ?_, hnext2,
                                halloc2.trans halloc1, hfree2.trans hfree1, hcow2.trans hcow1,
                                hret2, { hrel2 with ctxRel := hctx2_orig }, hcons_all, hframe_all⟩
                              simp [evalFip, hf1, hf2]
      | ifPos cond eThen eElse =>
          simp only [checkFipExpr] at hchk
          cases hc : lookupVar Γ cond with
          | none => simp [hc] at hchk
          | some cc =>
              cases cc <;> simp [hc] at hchk
              cases h1 : checkFipExpr Γ Δ eThen with
              | none => simp [h1] at hchk
              | some r1 =>
                  rcases r1 with ⟨rc1, Γ1, Δ1⟩
                  cases h2 : checkFipExpr Γ Δ eElse with
                  | none => simp [h1, h2] at hchk
                  | some r2 =>
                      rcases r2 with ⟨rc2, Γ2, Δ2⟩
                      simp only [h1, h2, Option.ite_none_right_eq_some,
                                 Option.some.injEq, Prod.mk.injEq] at hchk
                      rcases hchk with ⟨⟨⟨hrc_eq, hΓ_eq⟩, hΔ_eq⟩, rfl, rfl, rfl⟩
                      rcases ctxRel_lookup_scalar hrel.ctxRel hc with ⟨cv, hvc, hpc⟩
                      simp only [evalPure, hpc] at hpure
                      by_cases hpos : cv > 0
                      · simp only [hpos, ↓reduceIte] at hpure
                        rcases ih h1 hrel hpure with
                          ⟨v, st', R, U', T', hf, hnext, halloc, hfree, hcow, hret, hrel', hcons, hframe⟩
                        refine ⟨v, st', R, U', T', ?_, hnext, halloc, hfree, hcow, hret, hrel', hcons, hframe⟩
                        simp [evalFip, hvc, hpos, hf]
                      · simp only [hpos, ↓reduceIte] at hpure
                        rw [← hrc_eq, ← hΓ_eq, ← hΔ_eq] at h2
                        rcases ih h2 hrel hpure with
                          ⟨v, st', R, U', T', hf, hnext, halloc, hfree, hcow, hret, hrel', hcons, hframe⟩
                        refine ⟨v, st', R, U', T', ?_, hnext, halloc, hfree, hcow, hret, hrel', hcons, hframe⟩
                        simp [evalFip, hvc, hpos, hf]
      | matchDismantle scrut tok tagVar pVar c0Var c1Var b0 b1 b2 =>
          simp only [checkFipExpr] at hchk
          cases hs : lookupVar Γ scrut <;> cases ht : lookupTok Δ tok <;> simp [hs, ht] at hchk
          rename_i cs
          cases cs <;> simp at hchk
          rcases hchk with ⟨hdist, hchk⟩
          rcases hdist with ⟨⟨⟨⟨⟨htp, htc0⟩, htc1⟩, hpc0⟩, hpc1⟩, hc01⟩
          cases htg : lookupVar (removeVar Γ scrut) tagVar <;>
            cases hp : lookupVar (removeVar Γ scrut) pVar <;>
            cases hc0 : lookupVar (removeVar Γ scrut) c0Var <;>
            cases hc1 : lookupVar (removeVar Γ scrut) c1Var <;>
            simp [htg, hp, hc0, hc1] at hchk
          cases hb0 : checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) :: removeVar Γ scrut)
                        ((tok, .s0) :: Δ) b0 with
          | none => simp [hb0] at hchk
          | some r0 =>
              rcases r0 with ⟨rc0, Γ0, Δ0⟩
              cases hb1 : checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) ::
                            (c0Var, .unique) :: removeVar Γ scrut) ((tok, .s1) :: Δ) b1 with
              | none => simp [hb0, hb1] at hchk
              | some r1 =>
                  rcases r1 with ⟨rc1, Γ1, Δ1⟩
                  cases hb2 : checkFipExpr ((tagVar, .scalar) :: (pVar, .scalar) ::
                                (c0Var, .unique) :: (c1Var, .unique) :: removeVar Γ scrut)
                                ((tok, .s2) :: Δ) b2 with
                  | none => simp [hb0, hb1, hb2] at hchk
                  | some r2 =>
                      rcases r2 with ⟨rc2, Γ2, Δ2⟩
                      simp only [hb0, hb1, hb2] at hchk
                      cases hd0 : lookupTok Δ0 tok <;> cases hd1 : lookupTok Δ1 tok <;>
                        cases hd2 : lookupTok Δ2 tok <;> cases h1c0 : lookupVar Γ1 c0Var <;>
                        cases h2c0 : lookupVar Γ2 c0Var <;> cases h2c1 : lookupVar Γ2 c1Var <;>
                        simp [hd0, hd1, hd2, h1c0, h2c0, h2c1] at hchk
                      rcases hchk with ⟨⟨⟨⟨⟨⟨hrc01, hrc12⟩, hΓ01⟩, hΓ12⟩, hΔ01⟩, hΔ12⟩, rfl, rfl, rfl⟩
                      -- Take the unique scrutinee from `Γ`
                      rcases ctxRel_take_unique hrel.ctxRel hs with
                        ⟨a, vScrut, S, U', hva, hpv, htScrut, hltS, hdisjSU', hmemU, hcrem⟩
                      have hS_sub : ∀ q, q ∈ S → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_left U' hq)
                      have hU'_sub : ∀ q, q ∈ U' → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_right S hq)
                      have haS : a ∈ S := uniqueTree_root_mem htScrut
                      have haU : a ∈ U := hS_sub a haS
                      have halt : a < st.nextAddr := hltS a haS
                      have ha_not_U' : a ∉ U' := hdisjSU' a haS
                      have ha_not_T : a ∉ T := hrel.disjUT a haU
                      have ha_not_B : a ∉ B := hrel.disjUB a haU
                      have ha_not_F : a ∉ F := hrel.disjUF a haU
                      cases htScrut with
                      | @node0 _ tagVal pVal hha =>
                          simp only [evalPure, hpv] at hpure
                          let h1 := heapSet st.heap a (.token .s0)
                          let st1 : FipState := { st with heap := h1 }
                          let vEnv' := vEnvSet (vEnvSet vEnv pVar (.scalar pVal)) tagVar (.scalar tagVal)
                          let pEnv' := pEnvSet (pEnvSet pEnv pVar (.scalar pVal)) tagVar (.scalar tagVal)
                          let tEnv' := tEnvSet tEnv tok a
                          have hcrem_f : CtxRel h1 st.nextAddr vEnv' pEnv' (removeVar Γ scrut) U' B := by
                            apply ctxRel_env_eq (ctxRel_frame hcrem
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_U' (heq ▸ hq)))
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_B (heq ▸ hq))))
                            · intro y hy
                              have hyt : y ≠ tagVar := fun heq => hy (heq ▸ htg)
                              have hyp : y ≠ pVar := fun heq => hy (heq ▸ hp)
                              simp [vEnv', vEnvSet, hyt, hyp]
                            · intro y hy
                              have hyt : y ≠ tagVar := fun heq => hy (heq ▸ htg)
                              have hyp : y ≠ pVar := fun heq => hy (heq ▸ hp)
                              simp [pEnv', pEnvSet, hyt, hyp]
                          have htrem_f : TokRel h1 st.nextAddr tEnv' Δ T := by
                            apply tokRel_env_eq (tokRel_frame hrel.tokRel
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_T (heq ▸ hq))))
                            intro t htn
                            have hne : t ≠ tok := fun heq => htn (heq ▸ ht)
                            simp [tEnv', tEnvSet, hne]
                          have hrel1 : StateRel st1.heap st1.nextAddr vEnv' tEnv' pEnv'
                              ((tagVar, .scalar) :: (pVar, .scalar) :: removeVar Γ scrut)
                              ((tok, .s0) :: Δ) U' B (a :: T) F := {
                            frontier := fun q hq => by
                              have hqa : q ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hq)
                              exact (heapSet_other st.heap a q _ hqa).trans (hrel.frontier q hq)
                            ctxRel := .consScalar (n := tagVal) (by simp [lookupVar, beq_false_of_ne (Ne.symm htp), htg])
                              (by simp [vEnv', vEnvSet]) (by simp [pEnv', pEnvSet])
                              (.consScalar (n := pVal) hp (by simp [vEnv', vEnvSet, Ne.symm htp])
                                (by simp [pEnv', pEnvSet, Ne.symm htp]) hcrem_f)
                            tokRel := .cons ht (by simp [tEnv', tEnvSet]) (heapSet_self st.heap a _)
                              halt ha_not_T htrem_f
                            disjUT := disjoint_cons_right.mpr
                              ⟨ha_not_U', disjoint_of_subset_left hU'_sub hrel.disjUT⟩
                            disjUB := disjoint_of_subset_left hU'_sub hrel.disjUB
                            disjTB := disjoint_cons_left.mpr ⟨ha_not_B, hrel.disjTB⟩
                            disjUF := disjoint_of_subset_left hU'_sub hrel.disjUF
                            disjTF := disjoint_cons_left.mpr ⟨ha_not_F, hrel.disjTF⟩
                          }
                          rcases ih hb0 hrel1 hpure with
                            ⟨vRes, st2, R, U_out, T_out, hf0, hnext2, halloc2, hfree2, hcow2,
                             hret2, hrel2, hcons2, hframe2⟩
                          -- Clean up local scalar vars `tagVar`, `pVar` and token `tok`
                          have htg_sn : lookupVar Γ0 tagVar = some .scalar ∨ lookupVar Γ0 tagVar = none := by
                            cases h : lookupVar Γ0 tagVar with
                            | none => exact Or.inr rfl
                            | some c =>
                                have hsub := checkFipExpr_var_sub hb0 tagVar c h
                                simp [lookupVar] at hsub
                                exact Or.inl (by rw [← hsub])
                          have hp_sn : lookupVar (removeVar Γ0 tagVar) pVar = some .scalar ∨
                                       lookupVar (removeVar Γ0 tagVar) pVar = none := by
                            rw [lookupVar_removeVar_other _ _ _ (Ne.symm htp)]
                            cases h : lookupVar Γ0 pVar with
                            | none => exact Or.inr rfl
                            | some c =>
                                have hsub := checkFipExpr_var_sub hb0 pVar c h
                                simp [lookupVar, beq_false_of_ne htp] at hsub
                                exact Or.inl (by rw [← hsub])
                          have hctx2_rem := ctxRel_remove_scalar_or_none
                            (ctxRel_remove_scalar_or_none hrel2.ctxRel htg_sn) hp_sn
                          have hctx2_orig : CtxRel st2.heap st.nextAddr vEnv pEnv
                              (removeVar (removeVar Γ0 tagVar) pVar) U_out B :=
                            ctxRel_env_eq hctx2_rem
                              (fun y hy => by
                                have hyp : y ≠ pVar := fun heq => by rw [heq, lookupVar_removeVar_self] at hy; exact hy rfl
                                have hyt : y ≠ tagVar := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ htp, lookupVar_removeVar_self] at hy
                                  exact hy rfl
                                simp [vEnv', vEnvSet, hyp, hyt])
                              (fun y hy => by
                                have hyp : y ≠ pVar := fun heq => by rw [heq, lookupVar_removeVar_self] at hy; exact hy rfl
                                have hyt : y ≠ tagVar := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ htp, lookupVar_removeVar_self] at hy
                                  exact hy rfl
                                simp [pEnv', pEnvSet, hyp, hyt])
                          have htok2_orig : TokRel st2.heap st.nextAddr tEnv Δ0 T_out :=
                            tokRel_env_eq hrel2.tokRel (fun t htn => by
                              have hne : t ≠ tok := fun heq => htn (heq ▸ hd0)
                              simp [tEnv', tEnvSet, hne])
                          have hcons_all : ∀ q, q ∈ R ++ U_out ++ T_out ↔ q ∈ U ++ T := fun q => by
                            rw [hcons2 q]
                            have hmq := hmemU q
                            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmq ⊢
                            constructor
                            · rintro (hU' | (rfl | hT))
                              · exact Or.inl (hmq.mp (Or.inr hU'))
                              · exact Or.inl (hmq.mp (Or.inl rfl))
                              · exact Or.inr hT
                            · rintro (hU | hT)
                              · rcases hmq.mpr hU with rfl | hU'
                                · exact Or.inr (Or.inl rfl)
                                · exact Or.inl hU'
                              · exact Or.inr (Or.inr hT)
                          have hframe_all : ∀ q, q ∉ U ++ T → st2.heap q = st.heap q := fun q hq => by
                            have hq1 : q ∉ U' ++ (a :: T) := by
                              intro h
                              have hmq := hmemU q
                              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h hmq hq
                              rcases h with hU' | (rfl | hT)
                              · exact hq (Or.inl (hmq.mp (Or.inr hU')))
                              · exact hq (Or.inl (hmq.mp (Or.inl rfl)))
                              · exact hq (Or.inr hT)
                            have hqa : q ≠ a := fun heq => hq (List.mem_append_left T (heq ▸ haU))
                            exact (hframe2 q hq1).trans (heapSet_other st.heap a q _ hqa)
                          refine ⟨vRes, st2, R, U_out, T_out, ?_, hnext2, halloc2, hfree2, hcow2,
                            hret2, { hrel2 with ctxRel := hctx2_orig, tokRel := htok2_orig },
                            hcons_all, hframe_all⟩
                          simp [evalFip, hva, hha, CellBody.sizeClass, st1, h1, vEnv', tEnv', hf0]
                      | @node1 _ tagVal pVal c0 v0 S0 hha ht0 hna0 =>
                          simp only [evalPure, hpv] at hpure
                          let h1 := heapSet st.heap a (.token .s1)
                          let st1 : FipState := { st with heap := h1 }
                          let vEnv' := vEnvSet (vEnvSet (vEnvSet vEnv c0Var (.ptr c0))
                                        pVar (.scalar pVal)) tagVar (.scalar tagVal)
                          let pEnv' := pEnvSet (pEnvSet (pEnvSet pEnv c0Var v0)
                                        pVar (.scalar pVal)) tagVar (.scalar tagVal)
                          let tEnv' := tEnvSet tEnv tok a
                          have hS0_sub : ∀ q, q ∈ S0 → q ∈ U := fun q hq =>
                            hS_sub q (List.Mem.tail a hq)
                          have hltS0 : ∀ q ∈ S0, q < st.nextAddr := fun q hq =>
                            hltS q (List.Mem.tail a hq)
                          have hdisjS0U' : Disjoint S0 U' :=
                            disjoint_of_subset_left (fun q hq => List.Mem.tail a hq) hdisjSU'
                          have ht0' : UniqueTree h1 c0 v0 S0 :=
                            uniqueTree_frame ht0 (fun q hq => heapSet_other st.heap a q _ (fun heq => hna0 (heq ▸ hq)))
                          have hcrem_f : CtxRel h1 st.nextAddr vEnv' pEnv' (removeVar Γ scrut) U' B := by
                            apply ctxRel_env_eq (ctxRel_frame hcrem
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_U' (heq ▸ hq)))
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_B (heq ▸ hq))))
                            · intro y hy
                              have hyt : y ≠ tagVar := fun heq => hy (heq ▸ htg)
                              have hyp : y ≠ pVar := fun heq => hy (heq ▸ hp)
                              have hyc0 : y ≠ c0Var := fun heq => hy (heq ▸ hc0)
                              simp [vEnv', vEnvSet, hyt, hyp, hyc0]
                            · intro y hy
                              have hyt : y ≠ tagVar := fun heq => hy (heq ▸ htg)
                              have hyp : y ≠ pVar := fun heq => hy (heq ▸ hp)
                              have hyc0 : y ≠ c0Var := fun heq => hy (heq ▸ hc0)
                              simp [pEnv', pEnvSet, hyt, hyp, hyc0]
                          have htrem_f : TokRel h1 st.nextAddr tEnv' Δ T := by
                            apply tokRel_env_eq (tokRel_frame hrel.tokRel
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_T (heq ▸ hq))))
                            intro t htn
                            have hne : t ≠ tok := fun heq => htn (heq ▸ ht)
                            simp [tEnv', tEnvSet, hne]
                          have hrel1 : StateRel st1.heap st1.nextAddr vEnv' tEnv' pEnv'
                              ((tagVar, .scalar) :: (pVar, .scalar) :: (c0Var, .unique) :: removeVar Γ scrut)
                              ((tok, .s1) :: Δ) (S0 ++ U') B (a :: T) F := {
                            frontier := fun q hq => by
                              have hqa : q ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hq)
                              exact (heapSet_other st.heap a q _ hqa).trans (hrel.frontier q hq)
                            ctxRel := .consScalar (n := tagVal)
                              (by simp [lookupVar, beq_false_of_ne (Ne.symm htp),
                                        beq_false_of_ne (Ne.symm htc0), htg])
                              (by simp [vEnv', vEnvSet]) (by simp [pEnv', pEnvSet])
                              (.consScalar (n := pVal)
                                (by simp [lookupVar, beq_false_of_ne (Ne.symm hpc0), hp])
                                (by simp [vEnv', vEnvSet, Ne.symm htp])
                                (by simp [pEnv', pEnvSet, Ne.symm htp])
                                (.consUnique hc0
                                  (by simp [vEnv', vEnvSet, Ne.symm htc0, Ne.symm hpc0])
                                  (by simp [pEnv', pEnvSet, Ne.symm htc0, Ne.symm hpc0])
                                  ht0' hltS0 hdisjS0U' hcrem_f))
                            tokRel := .cons ht (by simp [tEnv', tEnvSet]) (heapSet_self st.heap a _)
                              halt ha_not_T htrem_f
                            disjUT := disjoint_cons_right.mpr
                              ⟨fun h => by
                                rcases List.mem_append.mp h with h0 | h1
                                · exact hna0 h0
                                · exact ha_not_U' h1,
                               disjoint_append_left.mpr
                                 ⟨disjoint_of_subset_left hS0_sub hrel.disjUT,
                                  disjoint_of_subset_left hU'_sub hrel.disjUT⟩⟩
                            disjUB := disjoint_append_left.mpr
                              ⟨disjoint_of_subset_left hS0_sub hrel.disjUB,
                               disjoint_of_subset_left hU'_sub hrel.disjUB⟩
                            disjTB := disjoint_cons_left.mpr ⟨ha_not_B, hrel.disjTB⟩
                            disjUF := disjoint_append_left.mpr
                              ⟨disjoint_of_subset_left hS0_sub hrel.disjUF,
                               disjoint_of_subset_left hU'_sub hrel.disjUF⟩
                            disjTF := disjoint_cons_left.mpr ⟨ha_not_F, hrel.disjTF⟩
                          }
                          rcases ih hb1 hrel1 hpure with
                            ⟨vRes, st2, R, U_out, T_out, hf1, hnext2, halloc2, hfree2, hcow2,
                             hret2, hrel2, hcons2, hframe2⟩
                          have htg_sn : lookupVar Γ1 tagVar = some .scalar ∨ lookupVar Γ1 tagVar = none := by
                            cases h : lookupVar Γ1 tagVar with
                            | none => exact Or.inr rfl
                            | some c =>
                                have hsub := checkFipExpr_var_sub hb1 tagVar c h
                                simp [lookupVar] at hsub
                                exact Or.inl (by rw [← hsub])
                          have hp_sn : lookupVar (removeVar Γ1 tagVar) pVar = some .scalar ∨
                                       lookupVar (removeVar Γ1 tagVar) pVar = none := by
                            rw [lookupVar_removeVar_other _ _ _ (Ne.symm htp)]
                            cases h : lookupVar Γ1 pVar with
                            | none => exact Or.inr rfl
                            | some c =>
                                have hsub := checkFipExpr_var_sub hb1 pVar c h
                                simp [lookupVar, beq_false_of_ne htp] at hsub
                                exact Or.inl (by rw [← hsub])
                          have hctx2_rem := ctxRel_remove_scalar_or_none
                            (ctxRel_remove_scalar_or_none hrel2.ctxRel htg_sn) hp_sn
                          have hctx2_orig : CtxRel st2.heap st.nextAddr vEnv pEnv
                              (removeVar (removeVar Γ1 tagVar) pVar) U_out B :=
                            ctxRel_env_eq hctx2_rem
                              (fun y hy => by
                                have hyp : y ≠ pVar := fun heq => by rw [heq, lookupVar_removeVar_self] at hy; exact hy rfl
                                have hyt : y ≠ tagVar := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ htp, lookupVar_removeVar_self] at hy
                                  exact hy rfl
                                have hyc0 : y ≠ c0Var := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ (Ne.symm hpc0),
                                      lookupVar_removeVar_other _ _ _ (Ne.symm htc0), h1c0] at hy
                                  exact hy rfl
                                simp [vEnv', vEnvSet, hyp, hyt, hyc0])
                              (fun y hy => by
                                have hyp : y ≠ pVar := fun heq => by rw [heq, lookupVar_removeVar_self] at hy; exact hy rfl
                                have hyt : y ≠ tagVar := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ htp, lookupVar_removeVar_self] at hy
                                  exact hy rfl
                                have hyc0 : y ≠ c0Var := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ (Ne.symm hpc0),
                                      lookupVar_removeVar_other _ _ _ (Ne.symm htc0), h1c0] at hy
                                  exact hy rfl
                                simp [pEnv', pEnvSet, hyp, hyt, hyc0])
                          have htok2_orig : TokRel st2.heap st.nextAddr tEnv Δ1 T_out :=
                            tokRel_env_eq hrel2.tokRel (fun t htn => by
                              have hne : t ≠ tok := fun heq => htn (heq ▸ hd1)
                              simp [tEnv', tEnvSet, hne])
                          have hcons_all : ∀ q, q ∈ R ++ U_out ++ T_out ↔ q ∈ U ++ T := fun q => by
                            rw [hcons2 q]
                            have hmq := hmemU q
                            simp only [List.mem_append, List.mem_cons] at hmq ⊢
                            constructor
                            · rintro ((hS0 | hU') | (rfl | hT))
                              · exact Or.inl (hmq.mp (Or.inl (Or.inr hS0)))
                              · exact Or.inl (hmq.mp (Or.inr hU'))
                              · exact Or.inl (hmq.mp (Or.inl (Or.inl rfl)))
                              · exact Or.inr hT
                            · rintro (hU | hT)
                              · rcases hmq.mpr hU with (rfl | hS0) | hU'
                                · exact Or.inr (Or.inl rfl)
                                · exact Or.inl (Or.inl hS0)
                                · exact Or.inl (Or.inr hU')
                              · exact Or.inr (Or.inr hT)
                          have hframe_all : ∀ q, q ∉ U ++ T → st2.heap q = st.heap q := fun q hq => by
                            have hq1 : q ∉ (S0 ++ U') ++ (a :: T) := by
                              intro h
                              have hmq := hmemU q
                              simp only [List.mem_append, List.mem_cons] at h hmq hq
                              rcases h with (hS0 | hU') | (rfl | hT)
                              · exact hq (Or.inl (hmq.mp (Or.inl (Or.inr hS0))))
                              · exact hq (Or.inl (hmq.mp (Or.inr hU')))
                              · exact hq (Or.inl (hmq.mp (Or.inl (Or.inl rfl))))
                              · exact hq (Or.inr hT)
                            have hqa : q ≠ a := fun heq => hq (List.mem_append_left T (heq ▸ haU))
                            exact (hframe2 q hq1).trans (heapSet_other st.heap a q _ hqa)
                          rw [← hrc01] at hret2
                          rw [← hΓ01] at hctx2_orig
                          rw [← hΔ01] at htok2_orig
                          refine ⟨vRes, st2, R, U_out, T_out, ?_, hnext2, halloc2, hfree2, hcow2,
                            hret2, { hrel2 with ctxRel := hctx2_orig, tokRel := htok2_orig },
                            hcons_all, hframe_all⟩
                          simp [evalFip, hva, hha, CellBody.sizeClass, st1, h1, vEnv', tEnv', hf1]
                      | @node2 _ tagVal pVal c0 c1 v0 v1 S0 S1 hha ht0 ht1 hna0 hna1 hdisjS01 =>
                          simp only [evalPure, hpv] at hpure
                          let h1 := heapSet st.heap a (.token .s2)
                          let st1 : FipState := { st with heap := h1 }
                          let vEnv' := vEnvSet (vEnvSet (vEnvSet (vEnvSet vEnv c1Var (.ptr c1))
                                        c0Var (.ptr c0)) pVar (.scalar pVal)) tagVar (.scalar tagVal)
                          let pEnv' := pEnvSet (pEnvSet (pEnvSet (pEnvSet pEnv c1Var v1)
                                        c0Var v0) pVar (.scalar pVal)) tagVar (.scalar tagVal)
                          let tEnv' := tEnvSet tEnv tok a
                          have hS0_sub : ∀ q, q ∈ S0 → q ∈ U := fun q hq =>
                            hS_sub q (List.Mem.tail a (List.mem_append_left S1 hq))
                          have hS1_sub : ∀ q, q ∈ S1 → q ∈ U := fun q hq =>
                            hS_sub q (List.Mem.tail a (List.mem_append_right S0 hq))
                          have hltS0 : ∀ q ∈ S0, q < st.nextAddr := fun q hq =>
                            hltS q (List.Mem.tail a (List.mem_append_left S1 hq))
                          have hltS1 : ∀ q ∈ S1, q < st.nextAddr := fun q hq =>
                            hltS q (List.Mem.tail a (List.mem_append_right S0 hq))
                          have hdisjS0U' : Disjoint S0 U' :=
                            disjoint_of_subset_left (fun q hq => List.Mem.tail a (List.mem_append_left S1 hq)) hdisjSU'
                          have hdisjS1U' : Disjoint S1 U' :=
                            disjoint_of_subset_left (fun q hq => List.Mem.tail a (List.mem_append_right S0 hq)) hdisjSU'
                          have ht0' : UniqueTree h1 c0 v0 S0 :=
                            uniqueTree_frame ht0 (fun q hq => heapSet_other st.heap a q _ (fun heq => hna0 (heq ▸ hq)))
                          have ht1' : UniqueTree h1 c1 v1 S1 :=
                            uniqueTree_frame ht1 (fun q hq => heapSet_other st.heap a q _ (fun heq => hna1 (heq ▸ hq)))
                          have hcrem_f : CtxRel h1 st.nextAddr vEnv' pEnv' (removeVar Γ scrut) U' B := by
                            apply ctxRel_env_eq (ctxRel_frame hcrem
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_U' (heq ▸ hq)))
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_B (heq ▸ hq))))
                            · intro y hy
                              have hyt : y ≠ tagVar := fun heq => hy (heq ▸ htg)
                              have hyp : y ≠ pVar := fun heq => hy (heq ▸ hp)
                              have hyc0 : y ≠ c0Var := fun heq => hy (heq ▸ hc0)
                              have hyc1 : y ≠ c1Var := fun heq => hy (heq ▸ hc1)
                              simp [vEnv', vEnvSet, hyt, hyp, hyc0, hyc1]
                            · intro y hy
                              have hyt : y ≠ tagVar := fun heq => hy (heq ▸ htg)
                              have hyp : y ≠ pVar := fun heq => hy (heq ▸ hp)
                              have hyc0 : y ≠ c0Var := fun heq => hy (heq ▸ hc0)
                              have hyc1 : y ≠ c1Var := fun heq => hy (heq ▸ hc1)
                              simp [pEnv', pEnvSet, hyt, hyp, hyc0, hyc1]
                          have htrem_f : TokRel h1 st.nextAddr tEnv' Δ T := by
                            apply tokRel_env_eq (tokRel_frame hrel.tokRel
                              (fun q hq => heapSet_other st.heap a q _ (fun heq => ha_not_T (heq ▸ hq))))
                            intro t htn
                            have hne : t ≠ tok := fun heq => htn (heq ▸ ht)
                            simp [tEnv', tEnvSet, hne]
                          have hrel1 : StateRel st1.heap st1.nextAddr vEnv' tEnv' pEnv'
                              ((tagVar, .scalar) :: (pVar, .scalar) :: (c0Var, .unique) ::
                               (c1Var, .unique) :: removeVar Γ scrut)
                              ((tok, .s2) :: Δ) (S0 ++ (S1 ++ U')) B (a :: T) F := {
                            frontier := fun q hq => by
                              have hqa : q ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le halt hq)
                              exact (heapSet_other st.heap a q _ hqa).trans (hrel.frontier q hq)
                            ctxRel := .consScalar (n := tagVal)
                              (by simp [lookupVar, beq_false_of_ne (Ne.symm htp),
                                        beq_false_of_ne (Ne.symm htc0),
                                        beq_false_of_ne (Ne.symm htc1), htg])
                              (by simp [vEnv', vEnvSet]) (by simp [pEnv', pEnvSet])
                              (.consScalar (n := pVal)
                                (by simp [lookupVar, beq_false_of_ne (Ne.symm hpc0),
                                          beq_false_of_ne (Ne.symm hpc1), hp])
                                (by simp [vEnv', vEnvSet, Ne.symm htp])
                                (by simp [pEnv', pEnvSet, Ne.symm htp])
                                (.consUnique
                                  (by simp [lookupVar, beq_false_of_ne (Ne.symm hc01), hc0])
                                  (by simp [vEnv', vEnvSet, Ne.symm htc0, Ne.symm hpc0])
                                  (by simp [pEnv', pEnvSet, Ne.symm htc0, Ne.symm hpc0])
                                  ht0' hltS0 (disjoint_append_right.mpr ⟨hdisjS01, hdisjS0U'⟩)
                                  (.consUnique hc1
                                    (by simp [vEnv', vEnvSet, Ne.symm htc1, Ne.symm hpc1, Ne.symm hc01])
                                    (by simp [pEnv', pEnvSet, Ne.symm htc1, Ne.symm hpc1, Ne.symm hc01])
                                    ht1' hltS1 hdisjS1U' hcrem_f)))
                            tokRel := .cons ht (by simp [tEnv', tEnvSet]) (heapSet_self st.heap a _)
                              halt ha_not_T htrem_f
                            disjUT := disjoint_cons_right.mpr
                              ⟨fun h => by
                                simp only [List.mem_append] at h
                                rcases h with h0 | (h1 | h2)
                                · exact hna0 h0
                                · exact hna1 h1
                                · exact ha_not_U' h2,
                               disjoint_append_left.mpr
                                 ⟨disjoint_of_subset_left hS0_sub hrel.disjUT,
                                  disjoint_append_left.mpr
                                    ⟨disjoint_of_subset_left hS1_sub hrel.disjUT,
                                     disjoint_of_subset_left hU'_sub hrel.disjUT⟩⟩⟩
                            disjUB := disjoint_append_left.mpr
                              ⟨disjoint_of_subset_left hS0_sub hrel.disjUB,
                               disjoint_append_left.mpr
                                 ⟨disjoint_of_subset_left hS1_sub hrel.disjUB,
                                  disjoint_of_subset_left hU'_sub hrel.disjUB⟩⟩
                            disjTB := disjoint_cons_left.mpr ⟨ha_not_B, hrel.disjTB⟩
                            disjUF := disjoint_append_left.mpr
                              ⟨disjoint_of_subset_left hS0_sub hrel.disjUF,
                               disjoint_append_left.mpr
                                 ⟨disjoint_of_subset_left hS1_sub hrel.disjUF,
                                  disjoint_of_subset_left hU'_sub hrel.disjUF⟩⟩
                            disjTF := disjoint_cons_left.mpr ⟨ha_not_F, hrel.disjTF⟩
                          }
                          rcases ih hb2 hrel1 hpure with
                            ⟨vRes, st2, R, U_out, T_out, hf2, hnext2, halloc2, hfree2, hcow2,
                             hret2, hrel2, hcons2, hframe2⟩
                          have htg_sn : lookupVar Γ2 tagVar = some .scalar ∨ lookupVar Γ2 tagVar = none := by
                            cases h : lookupVar Γ2 tagVar with
                            | none => exact Or.inr rfl
                            | some c =>
                                have hsub := checkFipExpr_var_sub hb2 tagVar c h
                                simp [lookupVar] at hsub
                                exact Or.inl (by rw [← hsub])
                          have hp_sn : lookupVar (removeVar Γ2 tagVar) pVar = some .scalar ∨
                                       lookupVar (removeVar Γ2 tagVar) pVar = none := by
                            rw [lookupVar_removeVar_other _ _ _ (Ne.symm htp)]
                            cases h : lookupVar Γ2 pVar with
                            | none => exact Or.inr rfl
                            | some c =>
                                have hsub := checkFipExpr_var_sub hb2 pVar c h
                                simp [lookupVar, beq_false_of_ne htp] at hsub
                                exact Or.inl (by rw [← hsub])
                          have hctx2_rem := ctxRel_remove_scalar_or_none
                            (ctxRel_remove_scalar_or_none hrel2.ctxRel htg_sn) hp_sn
                          have hctx2_orig : CtxRel st2.heap st.nextAddr vEnv pEnv
                              (removeVar (removeVar Γ2 tagVar) pVar) U_out B :=
                            ctxRel_env_eq hctx2_rem
                              (fun y hy => by
                                have hyp : y ≠ pVar := fun heq => by rw [heq, lookupVar_removeVar_self] at hy; exact hy rfl
                                have hyt : y ≠ tagVar := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ htp, lookupVar_removeVar_self] at hy
                                  exact hy rfl
                                have hyc0 : y ≠ c0Var := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ (Ne.symm hpc0),
                                      lookupVar_removeVar_other _ _ _ (Ne.symm htc0), h2c0] at hy
                                  exact hy rfl
                                have hyc1 : y ≠ c1Var := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ (Ne.symm hpc1),
                                      lookupVar_removeVar_other _ _ _ (Ne.symm htc1), h2c1] at hy
                                  exact hy rfl
                                simp [vEnv', vEnvSet, hyp, hyt, hyc0, hyc1])
                              (fun y hy => by
                                have hyp : y ≠ pVar := fun heq => by rw [heq, lookupVar_removeVar_self] at hy; exact hy rfl
                                have hyt : y ≠ tagVar := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ htp, lookupVar_removeVar_self] at hy
                                  exact hy rfl
                                have hyc0 : y ≠ c0Var := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ (Ne.symm hpc0),
                                      lookupVar_removeVar_other _ _ _ (Ne.symm htc0), h2c0] at hy
                                  exact hy rfl
                                have hyc1 : y ≠ c1Var := fun heq => by
                                  rw [heq, lookupVar_removeVar_other _ _ _ (Ne.symm hpc1),
                                      lookupVar_removeVar_other _ _ _ (Ne.symm htc1), h2c1] at hy
                                  exact hy rfl
                                simp [pEnv', pEnvSet, hyp, hyt, hyc0, hyc1])
                          have htok2_orig : TokRel st2.heap st.nextAddr tEnv Δ2 T_out :=
                            tokRel_env_eq hrel2.tokRel (fun t htn => by
                              have hne : t ≠ tok := fun heq => htn (heq ▸ hd2)
                              simp [tEnv', tEnvSet, hne])
                          have hcons_all : ∀ q, q ∈ R ++ U_out ++ T_out ↔ q ∈ U ++ T := fun q => by
                            rw [hcons2 q]
                            have hmq := hmemU q
                            simp only [List.mem_append, List.mem_cons] at hmq ⊢
                            constructor
                            · rintro ((hS0 | (hS1 | hU')) | (rfl | hT))
                              · exact Or.inl (hmq.mp (Or.inl (Or.inr (Or.inl hS0))))
                              · exact Or.inl (hmq.mp (Or.inl (Or.inr (Or.inr hS1))))
                              · exact Or.inl (hmq.mp (Or.inr hU'))
                              · exact Or.inl (hmq.mp (Or.inl (Or.inl rfl)))
                              · exact Or.inr hT
                            · rintro (hU | hT)
                              · rcases hmq.mpr hU with (rfl | (hS0 | hS1)) | hU'
                                · exact Or.inr (Or.inl rfl)
                                · exact Or.inl (Or.inl hS0)
                                · exact Or.inl (Or.inr (Or.inl hS1))
                                · exact Or.inl (Or.inr (Or.inr hU'))
                              · exact Or.inr (Or.inr hT)
                          have hframe_all : ∀ q, q ∉ U ++ T → st2.heap q = st.heap q := fun q hq => by
                            have hq1 : q ∉ (S0 ++ (S1 ++ U')) ++ (a :: T) := by
                              intro h
                              have hmq := hmemU q
                              simp only [List.mem_append, List.mem_cons] at h hmq hq
                              rcases h with (hS0 | (hS1 | hU')) | (rfl | hT)
                              · exact hq (Or.inl (hmq.mp (Or.inl (Or.inr (Or.inl hS0)))))
                              · exact hq (Or.inl (hmq.mp (Or.inl (Or.inr (Or.inr hS1)))))
                              · exact hq (Or.inl (hmq.mp (Or.inr hU')))
                              · exact hq (Or.inl (hmq.mp (Or.inl (Or.inl rfl))))
                              · exact hq (Or.inr hT)
                            have hqa : q ≠ a := fun heq => hq (List.mem_append_left T (heq ▸ haU))
                            exact (hframe2 q hq1).trans (heapSet_other st.heap a q _ hqa)
                          rw [← hrc12, ← hrc01] at hret2
                          rw [← hΓ12, ← hΓ01] at hctx2_orig
                          rw [← hΔ12, ← hΔ01] at htok2_orig
                          refine ⟨vRes, st2, R, U_out, T_out, ?_, hnext2, halloc2, hfree2, hcow2,
                            hret2, { hrel2 with ctxRel := hctx2_orig, tokRel := htok2_orig },
                            hcons_all, hframe_all⟩
                          simp [evalFip, hva, hha, CellBody.sizeClass, st1, h1, vEnv', tEnv', hf2]
      | callSelf arg sArg bArg =>
          simp only [checkFipExpr] at hchk
          cases ha : lookupVar Γ arg <;> cases hs : lookupVar Γ sArg <;>
            cases hb : lookupVar Γ bArg <;> simp [ha, hs, hb] at hchk
          rename_i ca cs cb
          cases ca <;> cases cs <;> cases cb <;> simp at hchk
          rcases hchk with ⟨rfl, rfl, rfl⟩
          rcases checkFipFn_spec hfn with ⟨hne_us, hne_ub, hne_sb, Γ_body, hbody, hnu_body⟩
          rcases ctxRel_take_unique hrel.ctxRel ha with
            ⟨aArg, pvArg, S, U', hvArg, hpArg, htArg, hltS, hdisjSU', hmemU, hcrem⟩
          rcases ctxRel_lookup_scalar hrel.ctxRel hs with ⟨sVal, hvS, hpS⟩
          rcases ctxRel_lookup_borrowed hrel.ctxRel hb with ⟨bAddr, pvB, SB, hvB, hpB, hroB, hltSB, hSB_sub⟩
          simp only [evalPure, hpArg, hpS, hpB] at hpure
          have hS_sub : ∀ q, q ∈ S → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_left U' hq)
          have hU'_sub : ∀ q, q ∈ U' → q ∈ U := fun q hq => (hmemU q).mp (List.mem_append_right S hq)
          let vCall := vEnvSet (vEnvSet (vEnvSet emptyValEnv
                        fn.borrowParam (.ptr bAddr)) fn.scalarParam (.scalar sVal)) fn.uniqParam (.ptr aArg)
          let pCall := pEnvSet (pEnvSet (pEnvSet emptyPureEnv
                        fn.borrowParam pvB) fn.scalarParam (.scalar sVal)) fn.uniqParam pvArg
          have hctx_call : CtxRel st.heap st.nextAddr vCall pCall
              [(fn.uniqParam, .unique), (fn.scalarParam, .scalar), (fn.borrowParam, .borrowed)] S SB := by
            have hraw : CtxRel st.heap st.nextAddr vCall pCall
                [(fn.uniqParam, .unique), (fn.scalarParam, .scalar), (fn.borrowParam, .borrowed)]
                (S ++ []) (SB ++ []) :=
              .consUnique
                (by simp [lookupVar, beq_false_of_ne (Ne.symm hne_us), beq_false_of_ne (Ne.symm hne_ub)])
                (by simp [vCall, vEnvSet]) (by simp [pCall, pEnvSet])
                htArg hltS (disjoint_nil_right S)
                (.consScalar (n := sVal)
                  (by simp [lookupVar, beq_false_of_ne (Ne.symm hne_sb)])
                  (by simp [vCall, vEnvSet, Ne.symm hne_us])
                  (by simp [pCall, pEnvSet, Ne.symm hne_us])
                  (.consBorrowed (by simp [lookupVar])
                    (by simp [vCall, vEnvSet, Ne.symm hne_ub, Ne.symm hne_sb])
                    (by simp [pCall, pEnvSet, Ne.symm hne_ub, Ne.symm hne_sb])
                    hroB hltSB .nil))
            simpa using hraw
          have hrel_call : StateRel st.heap st.nextAddr vCall emptyTokEnv pCall
              [(fn.uniqParam, .unique), (fn.scalarParam, .scalar), (fn.borrowParam, .borrowed)]
              [] S SB [] (U' ++ T ++ B ++ F) := {
            frontier := hrel.frontier
            ctxRel := hctx_call
            tokRel := .nil
            disjUT := disjoint_nil_right S
            disjUB := disjoint_of_subset_right hSB_sub (disjoint_of_subset_left hS_sub hrel.disjUB)
            disjTB := disjoint_nil_left SB
            disjUF := disjoint_append_right.mpr
              ⟨disjoint_append_right.mpr
                ⟨disjoint_append_right.mpr
                  ⟨hdisjSU', disjoint_of_subset_left hS_sub hrel.disjUT⟩,
                 disjoint_of_subset_left hS_sub hrel.disjUB⟩,
               disjoint_of_subset_left hS_sub hrel.disjUF⟩
            disjTF := disjoint_nil_left _
          }
          rcases ih hbody hrel_call hpure with
            ⟨resVal, st', R, U_body, T_body, hf_call, hnext', halloc', hfree', hcow',
             hret', hrel_body, hcons_body, hframe_body⟩
          have hUb_nil : U_body = [] := ctxRel_no_unique_empty hrel_body.ctxRel hnu_body
          have hTb_nil : T_body = [] := by cases hrel_body.tokRel; rfl
          subst hUb_nil; subst hTb_nil
          have hR_iff_S : ∀ q, q ∈ R ↔ q ∈ S := fun q => by
            have h := hcons_body q
            simp only [List.append_nil] at h
            exact h
          have hcrem' : CtxRel st'.heap st.nextAddr vEnv pEnv (removeVar Γ arg) U' B :=
            ctxRel_frame hcrem
              (fun q hq => hframe_body q (by simp only [List.append_nil]; exact fun h => hdisjSU' q h hq))
              (fun q hq => hframe_body q (by simp only [List.append_nil]; exact fun h => hrel.disjUB q (hS_sub q h) hq))
          have htok' : TokRel st'.heap st.nextAddr tEnv Δ T :=
            tokRel_frame hrel.tokRel
              (fun q hq => hframe_body q (by simp only [List.append_nil]; exact fun h => hrel.disjUT q (hS_sub q h) hq))
          refine ⟨resVal, st', R, U', T, ?_, hnext', halloc', hfree', hcow',
            hret', ?_, ?_, ?_⟩
          · simp [evalFip, hvArg, hvS, hvB, vCall, hf_call]
          · exact {
              frontier := hrel_body.frontier
              ctxRel := hcrem'
              tokRel := htok'
              disjUT := disjoint_of_subset_left hU'_sub hrel.disjUT
              disjUB := disjoint_of_subset_left hU'_sub hrel.disjUB
              disjTB := hrel.disjTB
              disjUF := disjoint_append_right.mpr
                ⟨disjoint_symm (disjoint_of_subset_left (fun q hq => (hR_iff_S q).mp hq) hdisjSU'),
                 disjoint_of_subset_left hU'_sub hrel.disjUF⟩
              disjTF := disjoint_append_right.mpr
                ⟨disjoint_symm (disjoint_of_subset_left (fun q hq => hS_sub q ((hR_iff_S q).mp hq)) hrel.disjUT),
                 hrel.disjTF⟩
            }
          · intro q
            simp only [List.mem_append]
            constructor
            · rintro ((hR | hU') | hT)
              · exact Or.inl (hS_sub q ((hR_iff_S q).mp hR))
              · exact Or.inl (hU'_sub q hU')
              · exact Or.inr hT
            · rintro (hU | hT)
              · rcases List.mem_append.mp ((hmemU q).mpr hU) with hS | hU'
                · exact Or.inl (Or.inl ((hR_iff_S q).mpr hS))
                · exact Or.inl (Or.inr hU')
              · exact Or.inr hT
          · intro q hq
            exact hframe_body q (by
              simp only [List.append_nil]
              exact fun hS => hq (List.mem_append_left T (hS_sub q hS)))


/-! ### Top-Level `@inPlace` (`fip`) Function Soundness & Composition Theorems -/

/-- Master function-level soundness theorem for `@inPlace` (`fip`) Contract Verifier:
    For EVERY function `fn` accepted by `checkFipFn fn = true`, any well-formed initial
    heap state with a deeply-unique (`Card == 1`) input tree `argAddr` (footprint `S`) and
    disjoint read-only borrowed input `bAddr` (footprint `SB`), and any external frame `F`,
    whenever pure immutable evaluation `evalPureFn fn fuel pvArg sArg pvB = some pureRes`:
    1. Low-ZIR FIP evaluation succeeds with `(.ptr resAddr, st')`.
    2. ZERO heap frontier growth (`st'.nextAddr = st.nextAddr`).
    3. ZERO fresh allocations, ZERO frees, ZERO COW copies:
       `st'.metrics.allocs = st.metrics.allocs`,
       `st'.metrics.frees = st.metrics.frees`,
       `st'.metrics.cowCopies = st.metrics.cowCopies`.
    4. ZERO net heap growth (both `heapOccupiedCount` and `heapLiveCount` are unchanged!).
    5. Bit-identical semantics to pure immutable evaluation (`UniqueTree st'.heap resAddr pureRes R`
       and `readBackAddr st'.heap R.length resAddr = some pureRes`).
    6. Exact slot conservation (`∀ q, q ∈ R ↔ q ∈ S`) and full frame preservation for all
       borrowed and untouched heap cells (`∀ q, q ∉ S → st'.heap q = st.heap q`, so
       `ReadOnlyTree st'.heap bAddr pvB SB` is bit-identically preserved!). -/
theorem fip_fn_sound (fn : FnDef) (hfn : checkFipFn fn = true)
    (fuel : Nat) (st : FipState)
    (argAddr bAddr : Addr) (pvArg pvB pureRes : PureVal) (sArg : Int)
    (S SB F : List Addr)
    (hfront : ∀ a, st.nextAddr ≤ a → st.heap a = .free)
    (htArg : UniqueTree st.heap argAddr pvArg S)
    (hltS : ∀ q ∈ S, q < st.nextAddr)
    (hroB : ReadOnlyTree st.heap bAddr pvB SB)
    (hltSB : ∀ q ∈ SB, q < st.nextAddr)
    (hdisjSB : Disjoint S SB)
    (hdisjSF : Disjoint S F)
    (hpure : evalPureFn fn fuel pvArg sArg pvB = some pureRes) :
    ∃ (resAddr : Addr) (st' : FipState) (R : List Addr),
      evalFipFn fn fuel st argAddr sArg bAddr = some (.ptr resAddr, st') ∧
      st'.nextAddr = st.nextAddr ∧
      st'.metrics.allocs = st.metrics.allocs ∧
      st'.metrics.frees = st.metrics.frees ∧
      st'.metrics.cowCopies = st.metrics.cowCopies ∧
      heapOccupiedCount st'.heap st'.nextAddr = heapOccupiedCount st.heap st.nextAddr ∧
      heapLiveCount st'.heap st'.nextAddr = heapLiveCount st.heap st.nextAddr ∧
      UniqueTree st'.heap resAddr pureRes R ∧
      readBackAddr st'.heap R.length resAddr = some pureRes ∧
      ReadOnlyTree st'.heap bAddr pvB SB ∧
      (∀ q, q ∈ R ↔ q ∈ S) ∧
      (∀ q, q ∉ S → st'.heap q = st.heap q) := by
  rcases checkFipFn_spec hfn with ⟨hne_us, hne_ub, hne_sb, Γ_out, hbody, hnu⟩
  let v0 := vEnvSet (vEnvSet (vEnvSet emptyValEnv
              fn.borrowParam (.ptr bAddr)) fn.scalarParam (.scalar sArg)) fn.uniqParam (.ptr argAddr)
  let p0 := pEnvSet (pEnvSet (pEnvSet emptyPureEnv
              fn.borrowParam pvB) fn.scalarParam (.scalar sArg)) fn.uniqParam pvArg
  have hctx0 : CtxRel st.heap st.nextAddr v0 p0
      [(fn.uniqParam, .unique), (fn.scalarParam, .scalar), (fn.borrowParam, .borrowed)] S SB := by
    have hraw : CtxRel st.heap st.nextAddr v0 p0
        [(fn.uniqParam, .unique), (fn.scalarParam, .scalar), (fn.borrowParam, .borrowed)]
        (S ++ []) (SB ++ []) :=
      .consUnique
        (by simp [lookupVar, beq_false_of_ne (Ne.symm hne_us), beq_false_of_ne (Ne.symm hne_ub)])
        (by simp [v0, vEnvSet]) (by simp [p0, pEnvSet])
        htArg hltS (disjoint_nil_right S)
        (.consScalar (n := sArg)
          (by simp [lookupVar, beq_false_of_ne (Ne.symm hne_sb)])
          (by simp [v0, vEnvSet, Ne.symm hne_us])
          (by simp [p0, pEnvSet, Ne.symm hne_us])
          (.consBorrowed (by simp [lookupVar])
            (by simp [v0, vEnvSet, Ne.symm hne_ub, Ne.symm hne_sb])
            (by simp [p0, pEnvSet, Ne.symm hne_ub, Ne.symm hne_sb])
            hroB hltSB .nil))
    simpa using hraw
  have hrel0 : StateRel st.heap st.nextAddr v0 emptyTokEnv p0
      [(fn.uniqParam, .unique), (fn.scalarParam, .scalar), (fn.borrowParam, .borrowed)]
      [] S SB [] F := {
    frontier := hfront
    ctxRel := hctx0
    tokRel := .nil
    disjUT := disjoint_nil_right S
    disjUB := hdisjSB
    disjTB := disjoint_nil_left SB
    disjUF := hdisjSF
    disjTF := disjoint_nil_left F
  }
  rcases fip_expr_sound fn hfn fuel hbody hrel0 hpure with
    ⟨resVal, st', R, U_out, T_out, hfip, hnext, halloc, hfree, hcow, hret, hrel', hcons, hframe⟩
  have hU_nil : U_out = [] := ctxRel_no_unique_empty hrel'.ctxRel hnu
  have hT_nil : T_out = [] := by cases hrel'.tokRel; rfl
  subst hU_nil; subst hT_nil
  rcases hret with ⟨resAddr, rfl, htRes, _⟩
  have hR_iff_S : ∀ q, q ∈ R ↔ q ∈ S := fun q => by
    have h := hcons q
    simp only [List.append_nil] at h
    exact h
  have hframeS : ∀ q, q ∉ S → st'.heap q = st.heap q := fun q hq =>
    hframe q (by simp [hq])
  have hpoint_live : ∀ q, q < st.nextAddr → (st'.heap q).isLive = (st.heap q).isLive := by
    intro q _
    by_cases hqS : q ∈ S
    · have hqR : q ∈ R := (hR_iff_S q).mpr hqS
      rcases uniqueTree_rc_one htArg q hqS with ⟨_, hlive1⟩
      rcases uniqueTree_rc_one htRes q hqR with ⟨_, hlive2⟩
      simp [hlive1, hlive2, Slot.isLive]
    · rw [hframeS q hqS]
  have hpoint_occ : ∀ q, q < st.nextAddr → (st'.heap q).isOccupied = (st.heap q).isOccupied := by
    intro q _
    by_cases hqS : q ∈ S
    · have hqR : q ∈ R := (hR_iff_S q).mpr hqS
      rcases uniqueTree_rc_one htArg q hqS with ⟨_, hlive1⟩
      rcases uniqueTree_rc_one htRes q hqR with ⟨_, hlive2⟩
      simp [hlive1, hlive2, Slot.isOccupied]
    · rw [hframeS q hqS]
  have hroB' : ReadOnlyTree st'.heap bAddr pvB SB :=
    readOnlyTree_frame hroB (fun q hq => hframeS q (fun hqS => hdisjSB q hqS hq))
  refine ⟨resAddr, st', R, hfip, hnext, halloc, hfree, hcow, ?_, ?_,
    htRes, uniqueTree_readBack htRes R.length (Nat.le_refl _), hroB', hR_iff_S, hframeS⟩
  · rw [hnext]
    exact heapOccupiedCount_eq_of_pointwise st'.heap st.heap st.nextAddr hpoint_occ
  · rw [hnext]
    exact heapLiveCount_eq_of_pointwise st'.heap st.heap st.nextAddr hpoint_live

/-- Corollary 1: Every verified `@inPlace` function executes with ZERO fresh allocations,
    ZERO frees, and ZERO COW copies. -/
theorem fip_fn_zero_alloc_and_zero_cow (fn : FnDef) (hfn : checkFipFn fn = true)
    (fuel : Nat) (st : FipState) (argAddr bAddr : Addr) (pvArg pvB pureRes : PureVal)
    (sArg : Int) (S SB F : List Addr)
    (hfront : ∀ a, st.nextAddr ≤ a → st.heap a = .free)
    (htArg : UniqueTree st.heap argAddr pvArg S)
    (hltS : ∀ q ∈ S, q < st.nextAddr)
    (hroB : ReadOnlyTree st.heap bAddr pvB SB)
    (hltSB : ∀ q ∈ SB, q < st.nextAddr)
    (hdisjSB : Disjoint S SB)
    (hdisjSF : Disjoint S F)
    (hpure : evalPureFn fn fuel pvArg sArg pvB = some pureRes) :
    ∃ (resAddr : Addr) (st' : FipState),
      evalFipFn fn fuel st argAddr sArg bAddr = some (.ptr resAddr, st') ∧
      st'.metrics.allocs = st.metrics.allocs ∧
      st'.metrics.frees = st.metrics.frees ∧
      st'.metrics.cowCopies = st.metrics.cowCopies := by
  rcases fip_fn_sound fn hfn fuel st argAddr bAddr pvArg pvB pureRes sArg S SB F
      hfront htArg hltS hroB hltSB hdisjSB hdisjSF hpure with
    ⟨resAddr, st', _, hfip, _, halloc, hfree, hcow, _, _, _, _, _, _, _⟩
  exact ⟨resAddr, st', hfip, halloc, hfree, hcow⟩

/-- Corollary 2: Every verified `@inPlace` function executes with ZERO heap growth
    (frontier `nextAddr`, `heapOccupiedCount`, and `heapLiveCount` are all invariant). -/
theorem fip_fn_zero_heap_growth (fn : FnDef) (hfn : checkFipFn fn = true)
    (fuel : Nat) (st : FipState) (argAddr bAddr : Addr) (pvArg pvB pureRes : PureVal)
    (sArg : Int) (S SB F : List Addr)
    (hfront : ∀ a, st.nextAddr ≤ a → st.heap a = .free)
    (htArg : UniqueTree st.heap argAddr pvArg S)
    (hltS : ∀ q ∈ S, q < st.nextAddr)
    (hroB : ReadOnlyTree st.heap bAddr pvB SB)
    (hltSB : ∀ q ∈ SB, q < st.nextAddr)
    (hdisjSB : Disjoint S SB)
    (hdisjSF : Disjoint S F)
    (hpure : evalPureFn fn fuel pvArg sArg pvB = some pureRes) :
    ∃ (resAddr : Addr) (st' : FipState),
      evalFipFn fn fuel st argAddr sArg bAddr = some (.ptr resAddr, st') ∧
      st'.nextAddr = st.nextAddr ∧
      heapOccupiedCount st'.heap st'.nextAddr = heapOccupiedCount st.heap st.nextAddr ∧
      heapLiveCount st'.heap st'.nextAddr = heapLiveCount st.heap st.nextAddr := by
  rcases fip_fn_sound fn hfn fuel st argAddr bAddr pvArg pvB pureRes sArg S SB F
      hfront htArg hltS hroB hltSB hdisjSB hdisjSF hpure with
    ⟨resAddr, st', _, hfip, hnext, _, _, _, hocc, hlive, _, _, _, _, _⟩
  exact ⟨resAddr, st', hfip, hnext, hocc, hlive⟩

/-- Corollary 3: Every verified `@inPlace` function produces a heap value whose
    deterministic read-back is bit-identically equal to pure immutable evaluation. -/
theorem fip_fn_pure_bit_identical (fn : FnDef) (hfn : checkFipFn fn = true)
    (fuel : Nat) (st : FipState) (argAddr bAddr : Addr) (pvArg pvB pureRes : PureVal)
    (sArg : Int) (S SB F : List Addr)
    (hfront : ∀ a, st.nextAddr ≤ a → st.heap a = .free)
    (htArg : UniqueTree st.heap argAddr pvArg S)
    (hltS : ∀ q ∈ S, q < st.nextAddr)
    (hroB : ReadOnlyTree st.heap bAddr pvB SB)
    (hltSB : ∀ q ∈ SB, q < st.nextAddr)
    (hdisjSB : Disjoint S SB)
    (hdisjSF : Disjoint S F)
    (hpure : evalPureFn fn fuel pvArg sArg pvB = some pureRes) :
    ∃ (resAddr : Addr) (st' : FipState) (R : List Addr),
      evalFipFn fn fuel st argAddr sArg bAddr = some (.ptr resAddr, st') ∧
      readBackAddr st'.heap R.length resAddr = some pureRes ∧
      ReadOnlyTree st'.heap bAddr pvB SB := by
  rcases fip_fn_sound fn hfn fuel st argAddr bAddr pvArg pvB pureRes sArg S SB F
      hfront htArg hltS hroB hltSB hdisjSB hdisjSF hpure with
    ⟨resAddr, st', R, hfip, _, _, _, _, _, _, _, hrb, hroB', _, _⟩
  exact ⟨resAddr, st', R, hfip, hrb, hroB'⟩

/-- Composition theorem: Sequential composition `fn2 ∘ fn1` of two verified `@inPlace`
    functions executes with ZERO heap growth, ZERO fresh allocations, ZERO COW copies,
    and bit-identical semantics to pure immutable composition! -/
theorem fip_fn_composition_sound (fn1 fn2 : FnDef)
    (hfn1 : checkFipFn fn1 = true) (hfn2 : checkFipFn fn2 = true)
    (fuel1 fuel2 : Nat) (st : FipState)
    (argAddr bAddr : Addr) (pvArg pvMid pvFinal pvB : PureVal) (s1 s2 : Int)
    (S SB F : List Addr)
    (hfront : ∀ a, st.nextAddr ≤ a → st.heap a = .free)
    (htArg : UniqueTree st.heap argAddr pvArg S)
    (hltS : ∀ q ∈ S, q < st.nextAddr)
    (hroB : ReadOnlyTree st.heap bAddr pvB SB)
    (hltSB : ∀ q ∈ SB, q < st.nextAddr)
    (hdisjSB : Disjoint S SB)
    (hdisjSF : Disjoint S F)
    (hpure1 : evalPureFn fn1 fuel1 pvArg s1 pvB = some pvMid)
    (hpure2 : evalPureFn fn2 fuel2 pvMid s2 pvB = some pvFinal) :
    ∃ (midAddr finalAddr : Addr) (st1 st2 : FipState) (R2 : List Addr),
      evalFipFn fn1 fuel1 st argAddr s1 bAddr = some (.ptr midAddr, st1) ∧
      evalFipFn fn2 fuel2 st1 midAddr s2 bAddr = some (.ptr finalAddr, st2) ∧
      st2.nextAddr = st.nextAddr ∧
      st2.metrics.allocs = st.metrics.allocs ∧
      st2.metrics.frees = st.metrics.frees ∧
      st2.metrics.cowCopies = st.metrics.cowCopies ∧
      heapLiveCount st2.heap st2.nextAddr = heapLiveCount st.heap st.nextAddr ∧
      readBackAddr st2.heap R2.length finalAddr = some pvFinal := by
  rcases fip_fn_sound fn1 hfn1 fuel1 st argAddr bAddr pvArg pvB pvMid s1 S SB F
      hfront htArg hltS hroB hltSB hdisjSB hdisjSF hpure1 with
    ⟨midAddr, st1, R1, hfip1, hnext1, halloc1, hfree1, hcow1, _, hlive1,
     htMid, _, hroB1, hR1_iff, hframe1⟩
  have hfront1 : ∀ a, st1.nextAddr ≤ a → st1.heap a = .free := by
    intro a ha
    rw [hnext1] at ha
    have ha_not_S : a ∉ S := fun h => Nat.not_lt.mpr ha (hltS a h)
    exact (hframe1 a ha_not_S).trans (hfront a ha)
  have hltR1 : ∀ q ∈ R1, q < st1.nextAddr := fun q hq => by
    rw [hnext1]; exact hltS q ((hR1_iff q).mp hq)
  have hltSB1 : ∀ q ∈ SB, q < st1.nextAddr := fun q hq => by
    rw [hnext1]; exact hltSB q hq
  have hdisjR1B : Disjoint R1 SB :=
    disjoint_of_subset_left (fun q hq => (hR1_iff q).mp hq) hdisjSB
  have hdisjR1F : Disjoint R1 F :=
    disjoint_of_subset_left (fun q hq => (hR1_iff q).mp hq) hdisjSF
  rcases fip_fn_sound fn2 hfn2 fuel2 st1 midAddr bAddr pvMid pvB pvFinal s2 R1 SB F
      hfront1 htMid hltR1 hroB1 hltSB1 hdisjR1B hdisjR1F hpure2 with
    ⟨finalAddr, st2, R2, hfip2, hnext2, halloc2, hfree2, hcow2, _, hlive2,
     _, hrb2, _, _, _⟩
  exact ⟨midAddr, finalAddr, st1, st2, R2, hfip1, hfip2,
    hnext2.trans hnext1, halloc2.trans halloc1, hfree2.trans hfree1,
    hcow2.trans hcow1, hlive2.trans hlive1, hrb2⟩

/-! ============================================================================
    Part 4: Verified Concrete `@inPlace` Programs (Executable Kernel Checks)
    ============================================================================ -/

/-- Example 1: In-place `Card == 1` payload update reading a `Card.borrowed` offset
    and adding a scalar argument (`p' = borrowed.payload + sArg`). -/
def bumpLeafFn : FnDef := {
  uniqParam := 0
  scalarParam := 1
  borrowParam := 2
  body :=
    .letBind 10 (.readPayload 2)
      (.letBind 11 (.binOp .add 10 1)
        (.updatePayload 0 11))
}

theorem bumpLeafFn_verified : checkFipFn bumpLeafFn = true := rfl

/-- Example 2: Recursive `@inPlace` tree/list map (`payload' = payload + sArg`)
    dismantling every constructor size class (`s0`, `s1`, `s2`) and restituting
    each cell via matching `tryReuse0` / `tryReuse1` / `tryReuse2`. -/
def mapTreeInPlaceFn : FnDef := {
  uniqParam := 0
  scalarParam := 1
  borrowParam := 2
  body :=
    .matchDismantle 0 0 10 11 12 13
      (.letBind 20 (.binOp .add 11 1)
        (.tryReuse0 0 10 20))
      (.letBind 20 (.binOp .add 11 1)
        (.letBind 21 (.callSelf 12 1 2)
          (.tryReuse1 0 10 20 21)))
      (.letBind 20 (.binOp .add 11 1)
        (.letBind 21 (.callSelf 12 1 2)
          (.letBind 22 (.callSelf 13 1 2)
            (.tryReuse2 0 10 20 21 22))))
}

theorem mapTreeInPlaceFn_verified : checkFipFn mapTreeInPlaceFn = true := rfl

/-- Example 3: Recursive `@inPlace` binary tree mirror swapping left and right
    subtrees (`c0`, `c1`) in place via `tryReuse2` with zero heap allocations. -/
def mirrorTreeInPlaceFn : FnDef := {
  uniqParam := 0
  scalarParam := 1
  borrowParam := 2
  body :=
    .matchDismantle 0 0 10 11 12 13
      (.tryReuse0 0 10 11)
      (.letBind 20 (.callSelf 12 1 2)
        (.tryReuse1 0 10 11 20))
      (.letBind 20 (.callSelf 12 1 2)
        (.letBind 21 (.callSelf 13 1 2)
          (.tryReuse2 0 10 11 21 20)))
}

theorem mirrorTreeInPlaceFn_verified : checkFipFn mirrorTreeInPlaceFn = true := rfl

/-! ============================================================================
    Part 5: Fail-Closed Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Negative Control 1: Dismantling a shared (`rc = 2`) heap cell in `evalFip`
    triggers a COW copy (`cowCopies = 1 > 0`), allocates a fresh slot (`allocs = 1 > 0`),
    and grows the heap frontier (`nextAddr = 2 > 1`). -/
theorem neg_shared_dismantle_triggers_cow :
    ∃ (resVal : Val) (st' : FipState),
      let h0 := heapSet emptyHeap 0 (.live { rc := 2, body := .body0 7 42 })
      let st0 : FipState := { heap := h0, nextAddr := 1, metrics := {} }
      let vEnv := vEnvSet emptyValEnv 0 (.ptr 0)
      let expr := Expr.matchDismantle 0 0 10 11 12 13
                    (.tryReuse0 0 10 11)
                    (.tryReuse0 0 10 11)
                    (.tryReuse0 0 10 11)
      evalFip bumpLeafFn 4 st0 vEnv emptyTokEnv expr = some (resVal, st') ∧
      st'.metrics.cowCopies = 1 ∧
      st'.metrics.allocs = 1 ∧
      st'.nextAddr = 2 := by
  refine ⟨.ptr 1, _, rfl, rfl, rfl, rfl⟩

/-- Negative Control 2: The static `@inPlace` verifier rejects dismantling a
    `Card.shared` or `Card.borrowed` variable (`checkFipExpr = none`). -/
theorem neg_shared_dismantle_rejected_by_verifier :
    let expr := Expr.matchDismantle 0 0 10 11 12 13
                  (.tryReuse0 0 10 11)
                  (.tryReuse1 0 10 11 12)
                  (.tryReuse2 0 10 11 12 13)
    checkFipExpr [(0, .shared)] [] expr = none ∧
    checkFipExpr [(0, .borrowed)] [] expr = none := by
  exact ⟨rfl, rfl⟩

/-- Negative Control 3: Reusing a size-class `s0` token to construct an `s1` node
    is statically rejected by `checkFipExpr`, and if executed unchecked in `evalFip`,
    falls back to a fresh allocation (`allocs = 1 > 0`, `nextAddr` grows). -/
theorem neg_size_mismatch_reuse_rejected_and_allocates :
    let Γ : VarCtx := [(10, .scalar), (11, .scalar), (12, .unique)]
    let Δ : TokCtx := [(0, .s0)]
    let expr := Expr.tryReuse1 0 10 11 12
    let h0 := heapSet (heapSet emptyHeap 0 (.token .s0)) 1 (.live { rc := 1, body := .body0 1 2 })
    let st0 : FipState := { heap := h0, nextAddr := 2, metrics := {} }
    let vEnv := vEnvSet (vEnvSet (vEnvSet emptyValEnv 12 (.ptr 1)) 11 (.scalar 99)) 10 (.scalar 1)
    let tEnv := tEnvSet emptyTokEnv 0 0
    checkFipExpr Γ Δ expr = none ∧
    ∃ (resVal : Val) (st' : FipState),
      evalFip bumpLeafFn 2 st0 vEnv tEnv expr = some (resVal, st') ∧
      st'.metrics.allocs = 1 ∧
      st'.nextAddr = 3 := by
  exact ⟨rfl, .ptr 2, _, rfl, rfl, rfl⟩

/-- Negative Control 4: An unbacked `freshAlloc0` is statically rejected by
    `checkFipExpr`, and executing it unchecked strictly grows `heapLiveCount` and `allocs`. -/
theorem neg_fresh_alloc_rejected_and_grows_heap :
    let Γ : VarCtx := [(10, .scalar), (11, .scalar)]
    let expr := Expr.freshAlloc0 10 11
    let st0 : FipState := { heap := emptyHeap, nextAddr := 0, metrics := {} }
    let vEnv := vEnvSet (vEnvSet emptyValEnv 11 (.scalar 5)) 10 (.scalar 1)
    checkFipExpr Γ [] expr = none ∧
    ∃ (resVal : Val) (st' : FipState),
      evalFip bumpLeafFn 2 st0 vEnv emptyTokEnv expr = some (resVal, st') ∧
      st'.metrics.allocs = 1 ∧
      heapLiveCount st'.heap st'.nextAddr = heapLiveCount st0.heap st0.nextAddr + 1 := by
  exact ⟨rfl, .ptr 0, _, rfl, rfl, rfl⟩

/-- Negative Control 5: Duplicating a linear `Card.unique` variable in `tryReuse2`
    is statically rejected (`checkFipExpr = none`), preventing aliasing/use-after-reuse. -/
theorem neg_duplicate_unique_var_rejected :
    let Γ : VarCtx := [(10, .scalar), (11, .scalar), (12, .unique)]
    let Δ : TokCtx := [(0, .s2)]
    checkFipExpr Γ Δ (.tryReuse2 0 10 11 12 12) = none := rfl

/-- Negative Control 6: Leaking a reuse token (dismantling without matching `TryReuse`)
    is statically rejected by `checkFipFn`. -/
theorem neg_leaked_reuse_token_rejected :
    let badFn : FnDef := {
      uniqParam := 0, scalarParam := 1, borrowParam := 2,
      body := .matchDismantle 0 0 10 11 12 13
        (.tryReuse0 0 10 11)
        (.var 12) -- leaks reuse token `0` in `node1` branch!
        (.tryReuse2 0 10 11 12 13)
    }
    checkFipFn badFn = false := rfl

/-- Negative Control 7: Branch imbalance (consuming a reuse token in only one branch
    of `ifPos`) is statically rejected (`checkFipExpr = none`). -/
theorem neg_branch_imbalance_rejected :
    let Γ : VarCtx := [(1, .scalar), (10, .scalar), (11, .scalar), (12, .unique)]
    let Δ : TokCtx := [(0, .s0)]
    let expr := Expr.ifPos 1 (.tryReuse0 0 10 11) (.var 12)
    checkFipExpr Γ Δ expr = none := rfl


/-! ============================================================================
    Part 6: Zero-Trust Kernel Axiom Guards (`#print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.InPlaceContractFipSound.uniqueTree_rc_one' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.uniqueTree_rc_one

/--
info: 'ZedVerify.InPlaceContractFipSound.uniqueTree_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.uniqueTree_nodup

/--
info: 'ZedVerify.InPlaceContractFipSound.uniqueTree_frame' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.uniqueTree_frame

/--
info: 'ZedVerify.InPlaceContractFipSound.readOnlyTree_frame' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.readOnlyTree_frame

/--
info: 'ZedVerify.InPlaceContractFipSound.uniqueTree_readBack' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.uniqueTree_readBack

/--
info: 'ZedVerify.InPlaceContractFipSound.heapOccupiedCount_eq_of_pointwise' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.heapOccupiedCount_eq_of_pointwise

/--
info: 'ZedVerify.InPlaceContractFipSound.heapLiveCount_eq_of_pointwise' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.heapLiveCount_eq_of_pointwise

/--
info: 'ZedVerify.InPlaceContractFipSound.fip_expr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.fip_expr_sound

/--
info: 'ZedVerify.InPlaceContractFipSound.fip_fn_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.fip_fn_sound

/--
info: 'ZedVerify.InPlaceContractFipSound.fip_fn_zero_alloc_and_zero_cow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.fip_fn_zero_alloc_and_zero_cow

/--
info: 'ZedVerify.InPlaceContractFipSound.fip_fn_zero_heap_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.fip_fn_zero_heap_growth

/--
info: 'ZedVerify.InPlaceContractFipSound.fip_fn_pure_bit_identical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.fip_fn_pure_bit_identical

/--
info: 'ZedVerify.InPlaceContractFipSound.fip_fn_composition_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.fip_fn_composition_sound

/--
info: 'ZedVerify.InPlaceContractFipSound.bumpLeafFn_verified' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.bumpLeafFn_verified

/--
info: 'ZedVerify.InPlaceContractFipSound.mapTreeInPlaceFn_verified' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.mapTreeInPlaceFn_verified

/--
info: 'ZedVerify.InPlaceContractFipSound.mirrorTreeInPlaceFn_verified' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.mirrorTreeInPlaceFn_verified

/--
info: 'ZedVerify.InPlaceContractFipSound.neg_shared_dismantle_triggers_cow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.neg_shared_dismantle_triggers_cow

/--
info: 'ZedVerify.InPlaceContractFipSound.neg_shared_dismantle_rejected_by_verifier' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.neg_shared_dismantle_rejected_by_verifier

/--
info: 'ZedVerify.InPlaceContractFipSound.neg_size_mismatch_reuse_rejected_and_allocates' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.neg_size_mismatch_reuse_rejected_and_allocates

/--
info: 'ZedVerify.InPlaceContractFipSound.neg_fresh_alloc_rejected_and_grows_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.neg_fresh_alloc_rejected_and_grows_heap

/--
info: 'ZedVerify.InPlaceContractFipSound.neg_duplicate_unique_var_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.neg_duplicate_unique_var_rejected

/--
info: 'ZedVerify.InPlaceContractFipSound.neg_leaked_reuse_token_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.neg_leaked_reuse_token_rejected

/--
info: 'ZedVerify.InPlaceContractFipSound.neg_branch_imbalance_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InPlaceContractFipSound.neg_branch_imbalance_rejected

end ZedVerify.InPlaceContractFipSound
