/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Wasm32 Perceus `rc == 1` In-Place Reuse & Size-Classed Slab Free-List Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WasmPerceusSlabReuseSound.lean
  Mirrors:
    - zed/backend/wasm_full/ump_elide.zed (Wasm32 Perceus RC header & unique reuse lowering)
    - zed/backend/wasm_full/wasm_opt_bump_hoist.zed (Wasm32 linear-memory bump allocation)
    - zed/selfhost/stage1_driver/rt_shim.c (size-classed slab free-list allocator)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) establishing:

    Part 1 — Wasm32 Linear Memory, Power-of-Two Size Classes (`2^(k+4)`), & Disjoint Ranges
      - `WASM32_MEM_LIMIT`, `WASM32_PAGE_BYTES`, `SLAB_MIN_SHIFT`, `PERCEUS_HDR_BYTES`
      - `classSize k := 2 ^ (k + 4)`, `sizeClassFor`, `sizeClassFor_fits`,
        `sizeClassFor_minimal`, `sizeClassFor_bounded_waste`
      - `AddrRange`, `AddrRange.disjoint`, `AddrRange.contains`, `disjoint_no_shared_addr`

    Part 2 — Wasm32 Slab Allocator & Size-Class Segregation Invariant
      - `ObjKind` (`box` / `arr`), `Block`, `SlabState`, `SlabSegregationInv`
      - Exact segregation properties:
          (a) every block in `freeLists k` has `size >= 2 ^ (k + 4)`
          (b) every block in `freeLists k` is address-disjoint from all live allocations
          (c) pairwise disjointness across all live and free blocks (intra- and cross-class)
      - `slabAlloc` (free-list pop fast path vs bump slow path) & `slabFree`
      - Full invariant preservation (`slabAlloc_preserves_inv`, `slabFree_preserves_inv`)

    Part 3 — Perceus `rc == 1` Uniqueness, In-Place Reuse & Observational Equivalence
      - `PerceusState`, `NoDupVars`, `RcBalanced`, `PerceusInv`, `obsVar`, `ObsEquiv`
      - `perceus_rc1_unique_owner`: `rc = 1` implies no other variable aliases the block
      - `updateInPlace` vs `updatePure` (general, box overwrite, array element set)
      - `perceus_inPlace_obsEquiv_pure`, `perceus_box_inPlace_obsEquiv`,
        `perceus_arr_set_inPlace_obsEquiv`, `perceus_update_obsEquiv_pure`
      - Zero-leak theorems (`perceusInv_sumRc_eq_env_len`, `perceusInv_empty_env_zero_live`,
        `dropAllRoots_zero_leak`)
      - Bounded peak memory (`updateInPlace_iter_constant_peak`, `slabCycle_bounded_peak`)

    Part 4 — Multi-Step Operational Semantics (`PerceusOp` / `execOps`) & Master Theorems
      - `execOp`, `execOps`, `execOps_preserves_inv`
      - `master_slab_segregation_sound`
      - `master_perceus_rc1_reuse_sound`
      - `master_zero_leak_on_scope_exit`
      - `master_dropAllRoots_zero_leak`
      - `master_inPlace_loop_constant_peak_memory`
      - `master_slab_cycle_bounded_peak_memory`

    Part 5 — Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
      - `neg_inPlace_overwrite_when_rc_gt_1_unsound`
      - `neg_wrong_size_class_freelist_violates_segregation`
      - `neg_overlapping_free_and_live_violates_segregation`
      - Executable `decide` witnesses

    Part 6 — Zero-Trust `#guard_msgs in` / `#print axioms` Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WasmPerceusSlabReuseSound.lean
-/

namespace ZedVerify.WasmPerceusSlabReuseSound

/-! ============================================================================
    Part 1: Wasm32 Linear Memory, Power-of-Two Size Classes & Address Ranges
    ============================================================================ -/

/-- Wasm32 linear memory address space ceiling (4 GiB = `2^32` bytes). -/
def WASM32_MEM_LIMIT : Nat := 2 ^ 32

/-- Wasm32 linear memory page size (64 KiB). -/
def WASM32_PAGE_BYTES : Nat := 65536

/-- Minimum slab size-class exponent: class `k` has minimum block size `2^(k + 4)`. -/
def SLAB_MIN_SHIFT : Nat := 4

/-- Perceus object header size in Wasm32 linear memory (8-byte `rc` + 8-byte `len`/`tag`). -/
def PERCEUS_HDR_BYTES : Nat := 16

/-- Minimum byte size of size class `k`: `2^(k + 4)` (16, 32, 64, 128, ...). -/
def classSize (k : Nat) : Nat := 2 ^ (k + SLAB_MIN_SHIFT)

theorem classSize_eq (k : Nat) : classSize k = 2 ^ (k + 4) := rfl

theorem classSize_zero : classSize 0 = 16 := rfl

theorem classSize_succ (k : Nat) : classSize (k + 1) = 2 * classSize k := by
  unfold classSize SLAB_MIN_SHIFT
  have h : k + 1 + 4 = (k + 4) + 1 := by omega
  rw [h, Nat.pow_succ, Nat.mul_comm]

theorem classSize_ge_16 (k : Nat) : 16 ≤ classSize k := by
  induction k with
  | zero => exact Nat.le_refl 16
  | succ k ih =>
    rw [classSize_succ]
    omega

theorem classSize_pos (k : Nat) : 0 < classSize k := by
  have h := classSize_ge_16 k
  omega

theorem classSize_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) : classSize k₁ ≤ classSize k₂ := by
  unfold classSize
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem classSize_strict_mono {k₁ k₂ : Nat} (h : k₁ < k₂) : classSize k₁ < classSize k₂ := by
  unfold classSize
  exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem nat_lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem req_le_classSize_self (req : Nat) : req ≤ classSize req := by
  unfold classSize SLAB_MIN_SHIFT
  have h1 : req < 2 ^ req := nat_lt_pow2 req
  have h2 : 2 ^ req ≤ 2 ^ (req + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Structurally recursive helper selecting the smallest class `k ≥ cur` with `req ≤ 2^(k+4)`. -/
def sizeClassForAux (req cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if req ≤ classSize cur then cur
    else sizeClassForAux req (cur + 1) fuel

/-- Smallest size class `k` such that `req ≤ 2^(k + 4)`. -/
def sizeClassFor (req : Nat) : Nat := sizeClassForAux req 0 req

theorem sizeClassForAux_fits (req cur fuel : Nat)
    (hbound : req ≤ classSize (cur + fuel)) :
    req ≤ classSize (sizeClassForAux req cur fuel) := by
  induction fuel generalizing cur with
  | zero =>
    simp only [sizeClassForAux]
    simpa using hbound
  | succ fuel ih =>
    simp only [sizeClassForAux]
    split
    · assumption
    · apply ih (cur + 1)
      have hEq : cur + 1 + fuel = cur + (fuel + 1) := by omega
      rw [hEq]
      exact hbound

theorem sizeClassFor_fits (req : Nat) : req ≤ classSize (sizeClassFor req) := by
  unfold sizeClassFor
  apply sizeClassForAux_fits
  simpa using req_le_classSize_self req

theorem sizeClassForAux_minimal (req cur fuel : Nat)
    (hprev : ∀ j, j < cur → classSize j < req) :
    ∀ j, j < sizeClassForAux req cur fuel → classSize j < req := by
  induction fuel generalizing cur with
  | zero =>
    intro j hj
    simp only [sizeClassForAux] at hj
    exact hprev j hj
  | succ fuel ih =>
    intro j hj
    simp only [sizeClassForAux] at hj
    split at hj
    · exact hprev j hj
    · rename_i hgt
      have hcur : classSize cur < req := Nat.lt_of_not_ge hgt
      apply ih (cur + 1) _ j hj
      intro m hm
      by_cases hmc : m < cur
      · exact hprev m hmc
      · have hmeq : m = cur := by omega
        subst hmeq
        exact hcur

theorem sizeClassFor_minimal (req k : Nat) (hk : k < sizeClassFor req) :
    classSize k < req := by
  unfold sizeClassFor at hk
  exact sizeClassForAux_minimal req 0 req (fun _ hj => absurd hj (Nat.not_lt_zero _)) k hk

theorem sizeClassFor_le_16 {req : Nat} (h : req ≤ 16) : sizeClassFor req = 0 := by
  cases req with
  | zero => rfl
  | succ n =>
    unfold sizeClassFor sizeClassForAux
    have hfit : n + 1 ≤ classSize 0 := by
      rw [classSize_zero]
      exact h
    simp [hfit]

/-- Internal fragmentation bound: for any request `≥ 16` bytes, `classSize (sizeClassFor req) < 2 * req`. -/
theorem sizeClassFor_bounded_waste {req : Nat} (h16 : 16 ≤ req) :
    classSize (sizeClassFor req) < 2 * req := by
  cases hk : sizeClassFor req with
  | zero =>
    rw [classSize_zero]
    omega
  | succ k =>
    have hlt : k < sizeClassFor req := by rw [hk]; omega
    have hmin : classSize k < req := sizeClassFor_minimal req k hlt
    rw [classSize_succ]
    omega

/-- A half-open byte interval `[base, base + size)` in Wasm32 linear memory. -/
structure AddrRange where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Exclusive upper byte address of `r`. -/
def AddrRange.endAddr (r : AddrRange) : Nat := r.base + r.size

/-- Non-empty interval fitting within Wasm32's 4 GiB linear memory. -/
def AddrRange.validWasm32 (r : AddrRange) : Prop :=
  0 < r.size ∧ r.endAddr ≤ WASM32_MEM_LIMIT

/-- Half-open address disjointness: `[a.base, a.endAddr) ∩ [b.base, b.endAddr) = ∅`. -/
def AddrRange.disjoint (a b : AddrRange) : Prop :=
  a.endAddr ≤ b.base ∨ b.endAddr ≤ a.base

/-- Byte membership `addr ∈ [r.base, r.endAddr)`. -/
def AddrRange.contains (r : AddrRange) (addr : Nat) : Prop :=
  r.base ≤ addr ∧ addr < r.endAddr

theorem AddrRange.disjoint_symm {a b : AddrRange} (h : a.disjoint b) : b.disjoint a := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem AddrRange.disjoint_no_shared_addr {a b : AddrRange} {addr : Nat}
    (h : a.disjoint b) (ha : a.contains addr) : ¬ b.contains addr := by
  intro hb
  unfold AddrRange.contains at ha hb
  cases h with
  | inl h1 => omega
  | inr h2 => omega

theorem AddrRange.disjoint_self_false {a : AddrRange} (hpos : 0 < a.size) :
    ¬ a.disjoint a := by
  intro h
  unfold AddrRange.disjoint AddrRange.endAddr at h
  omega

theorem AddrRange.disjoint_of_end_le_base {a b : AddrRange} (h : a.endAddr ≤ b.base) :
    a.disjoint b := Or.inl h

/-! ============================================================================
    Part 2: Wasm32 Slab Allocator & Size-Class Segregation Invariant
    ============================================================================ -/

/-- Perceus heap object kind (boxed scalar/struct or dynamic array). -/
inductive ObjKind where
  | box
  | arr
  deriving DecidableEq, Repr

/-- A single slab-allocated block in Wasm32 linear memory. -/
structure Block where
  id        : Nat
  range     : AddrRange
  sizeClass : Nat
  rc        : Nat
  kind      : ObjKind
  payload   : List Int
  deriving DecidableEq, Repr

/-- Pairwise disjoint address ranges and distinct block IDs across a list of blocks. -/
def PairwiseSep : List Block → Prop
  | [] => True
  | b :: bs =>
    (∀ b' ∈ bs, b.range.disjoint b'.range ∧ b.id ≠ b'.id) ∧ PairwiseSep bs

theorem pairwiseSep_cons_iff {b : Block} {bs : List Block} :
    PairwiseSep (b :: bs) ↔
      (∀ b' ∈ bs, b.range.disjoint b'.range ∧ b.id ≠ b'.id) ∧ PairwiseSep bs := Iff.rfl

theorem pairwiseSep_id_eq {bs : List Block} (hp : PairwiseSep bs)
    {b₁ b₂ : Block} (h1 : b₁ ∈ bs) (h2 : b₂ ∈ bs) (hid : b₁.id = b₂.id) :
    b₁ = b₂ := by
  induction bs with
  | nil => cases h1
  | cons x xs ih =>
    rcases hp with ⟨hx, hxs⟩
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd hid (hx b₂ h2').2
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd hid.symm (hx b₁ h1').2
      · exact ih hxs h1' h2'

theorem pairwiseSep_disjoint_of_ne_id {bs : List Block} (hp : PairwiseSep bs)
    {b₁ b₂ : Block} (h1 : b₁ ∈ bs) (h2 : b₂ ∈ bs) (hne : b₁.id ≠ b₂.id) :
    b₁.range.disjoint b₂.range := by
  induction bs with
  | nil => cases h1
  | cons x xs ih =>
    rcases hp with ⟨hx, hxs⟩
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact (hx b₂ h2').1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact AddrRange.disjoint_symm (hx b₁ h1').1
      · exact ih hxs h1' h2'

/-- Remove the first block with matching `id` from a block list. -/
def removeBlockById (id : Nat) : List Block → List Block
  | [] => []
  | b :: bs => if b.id == id then bs else b :: removeBlockById id bs

/-- Lookup the first block with matching `id` in a block list. -/
def findBlockById (id : Nat) : List Block → Option Block
  | [] => none
  | b :: bs => if b.id == id then some b else findBlockById id bs

/-- Update a block's fields in place in a block list (preserving `id`, `range`, `sizeClass`). -/
def updateBlockById (id : Nat) (f : Block → Block) : List Block → List Block
  | [] => []
  | b :: bs => if b.id == id then f b :: bs else b :: updateBlockById id f bs

/-- Total bytes occupied by a list of blocks. -/
def sumBlockBytes : List Block → Nat
  | [] => 0
  | b :: bs => b.range.size + sumBlockBytes bs

theorem mem_removeBlockById_imp {id : Nat} {bs : List Block} {x : Block}
    (hx : x ∈ removeBlockById id bs) : x ∈ bs := by
  induction bs with
  | nil => cases hx
  | cons b bs ih =>
    simp only [removeBlockById] at hx
    split at hx
    · exact List.mem_cons_of_mem b hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih hx')

theorem removeBlockById_ne_id {id : Nat} {bs : List Block} (hp : PairwiseSep bs)
    {x : Block} (hx : x ∈ removeBlockById id bs) : x.id ≠ id := by
  induction bs with
  | nil => cases hx
  | cons b bs ih =>
    rcases hp with ⟨hb, hbs⟩
    simp only [removeBlockById] at hx
    split at hx
    · rename_i heq
      have hbid : b.id = id := eq_of_beq heq
      have hne := (hb x hx).2
      omega
    · rename_i hneq
      rcases List.mem_cons.mp hx with rfl | hx'
      · intro hxeq
        have : (x.id == id) = true := beq_iff_eq.mpr hxeq
        exact hneq this
      · exact ih hbs hx'

theorem mem_removeBlockById_of_ne {id : Nat} {bs : List Block} {x : Block}
    (hx : x ∈ bs) (hne : x.id ≠ id) : x ∈ removeBlockById id bs := by
  induction bs with
  | nil => cases hx
  | cons b bs ih =>
    simp only [removeBlockById]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hbeq : (x.id == id) = false := beq_false_of_ne hne
      simp [hbeq]
    · split
      · exact hx'
      · exact List.mem_cons_of_mem b (ih hx')

theorem pairwiseSep_removeBlockById {id : Nat} {bs : List Block} (hp : PairwiseSep bs) :
    PairwiseSep (removeBlockById id bs) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    rcases hp with ⟨hb, hbs⟩
    simp only [removeBlockById]
    split
    · exact hbs
    · refine ⟨fun b' hb' => hb b' (mem_removeBlockById_imp hb'), ih hbs⟩

theorem findBlockById_some_mem {id : Nat} {bs : List Block} {b : Block}
    (h : findBlockById id bs = some b) : b ∈ bs ∧ b.id = id := by
  induction bs with
  | nil => simp [findBlockById] at h
  | cons x xs ih =>
    simp only [findBlockById] at h
    split at h
    · rename_i heq
      injection h with hxb
      subst hxb
      exact ⟨List.mem_cons_self, eq_of_beq heq⟩
    · have ⟨hm, hid⟩ := ih h
      exact ⟨List.mem_cons_of_mem x hm, hid⟩

theorem findBlockById_of_mem {bs : List Block} (hp : PairwiseSep bs)
    {b : Block} (hm : b ∈ bs) : findBlockById b.id bs = some b := by
  induction bs with
  | nil => cases hm
  | cons x xs ih =>
    rcases hp with ⟨hx, hxs⟩
    simp only [findBlockById]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · have hne : x.id ≠ b.id := (hx b hm').2
      have hbeq : (x.id == b.id) = false := beq_false_of_ne hne
      simp [hbeq, ih hxs hm']

theorem findBlockById_none_of_not_mem {id : Nat} {bs : List Block}
    (h : ∀ b ∈ bs, b.id ≠ id) : findBlockById id bs = none := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [findBlockById]
    have hne : x.id ≠ id := h x List.mem_cons_self
    have hbeq : (x.id == id) = false := beq_false_of_ne hne
    simp [hbeq, ih (fun b hb => h b (List.mem_cons_of_mem x hb))]

theorem findBlockById_removeBlockById_ne {id id' : Nat} {bs : List Block}
    (hp : PairwiseSep bs) (hne : id' ≠ id) :
    findBlockById id' (removeBlockById id bs) = findBlockById id' bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rcases hp with ⟨hx, hxs⟩
    simp only [removeBlockById]
    split
    · rename_i hxeq
      have hxe : x.id = id := eq_of_beq hxeq
      have hne' : x.id ≠ id' := by omega
      have hbeq' : (x.id == id') = false := beq_false_of_ne hne'
      simp [findBlockById, hbeq']
    · simp only [findBlockById]
      split
      · rfl
      · exact ih hxs

theorem findBlockById_removeBlockById_eq {id : Nat} {bs : List Block} (hp : PairwiseSep bs) :
    findBlockById id (removeBlockById id bs) = none := by
  apply findBlockById_none_of_not_mem
  intro b hb
  exact removeBlockById_ne_id hp hb

theorem sumBlockBytes_removeBlockById {id : Nat} {bs : List Block} {b : Block}
    (hf : findBlockById id bs = some b) :
    sumBlockBytes bs = b.range.size + sumBlockBytes (removeBlockById id bs) := by
  induction bs with
  | nil => simp [findBlockById] at hf
  | cons x xs ih =>
    simp only [findBlockById] at hf
    simp only [removeBlockById, sumBlockBytes]
    split at hf
    · rename_i hxeq
      injection hf with hxb
      subst hxb
      simp [hxeq]
    · rename_i hneq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, sumBlockBytes]
      have hsub := ih hf
      omega

theorem updateBlockById_mem_iff {id : Nat} {f : Block → Block}
    {bs : List Block} (hp : PairwiseSep bs) {y : Block} :
    y ∈ updateBlockById id f bs ↔
      (y ∈ bs ∧ y.id ≠ id) ∨ (∃ b ∈ bs, b.id = id ∧ y = f b) := by
  induction bs with
  | nil =>
    simp [updateBlockById]
  | cons x xs ih =>
    rcases hp with ⟨hx, hxs⟩
    simp only [updateBlockById]
    split
    · rename_i hxeq
      have hxe : x.id = id := eq_of_beq hxeq
      constructor
      · intro hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inr ⟨x, List.mem_cons_self, hxe, rfl⟩
        · have hne : y.id ≠ id := by
            have := (hx y hy').2
            omega
          exact Or.inl ⟨List.mem_cons_of_mem x hy', hne⟩
      · intro h
        rcases h with ⟨hy, hne⟩ | ⟨b, hb, hbid, rfl⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd hxe hne
          · exact List.mem_cons_of_mem _ hy'
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact List.mem_cons_self
          · have := (hx b hb').2
            omega
    · rename_i hneq
      have hxne : x.id ≠ id := fun h => hneq (beq_iff_eq.mpr h)
      constructor
      · intro hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl ⟨List.mem_cons_self, hxne⟩
        · rcases (ih hxs).mp hy' with ⟨hym, hyne⟩ | ⟨b, hb, hbid, rfl⟩
          · exact Or.inl ⟨List.mem_cons_of_mem x hym, hyne⟩
          · exact Or.inr ⟨b, List.mem_cons_of_mem x hb, hbid, rfl⟩
      · intro h
        rcases h with ⟨hy, hne⟩ | ⟨b, hb, hbid, rfl⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x ((ih hxs).mpr (Or.inl ⟨hy', hne⟩))
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd hbid hxne
          · exact List.mem_cons_of_mem x ((ih hxs).mpr (Or.inr ⟨b, hb', hbid, rfl⟩))

theorem pairwiseSep_updateBlockById {id : Nat} (f : Block → Block)
    (hf_id : ∀ b, (f b).id = b.id) (hf_range : ∀ b, (f b).range = b.range)
    {bs : List Block} (hp : PairwiseSep bs) :
    PairwiseSep (updateBlockById id f bs) := by
  induction bs with
  | nil => trivial
  | cons x xs ih =>
    rcases hp with ⟨hx, hxs⟩
    simp only [updateBlockById]
    split
    · refine ⟨fun b' hb' => ?_, hxs⟩
      rw [hf_range, hf_id]
      exact hx b' hb'
    · refine ⟨fun b' hb' => ?_, ih hxs⟩
      rcases (updateBlockById_mem_iff hxs).mp hb' with ⟨hm, _⟩ | ⟨b, hb, _, rfl⟩
      · exact hx b' hm
      · rw [hf_range, hf_id]
        exact hx b hb

theorem findBlockById_updateBlockById_eq {id : Nat} (f : Block → Block)
    (hf_id : ∀ b, (f b).id = b.id) {bs : List Block} {b : Block}
    (h : findBlockById id bs = some b) :
    findBlockById id (updateBlockById id f bs) = some (f b) := by
  induction bs with
  | nil => simp [findBlockById] at h
  | cons x xs ih =>
    simp only [findBlockById] at h
    simp only [updateBlockById]
    split at h
    · rename_i hxeq
      injection h with hxb
      subst hxb
      have hfid : ((f x).id == id) = true := by rw [hf_id]; exact hxeq
      simp [hxeq, findBlockById, hfid]
    · rename_i hneq
      simp [hneq, findBlockById, ih h]

theorem findBlockById_updateBlockById_ne {id id' : Nat} (f : Block → Block)
    (hf_id : ∀ b, (f b).id = b.id) {bs : List Block} (hne : id' ≠ id) :
    findBlockById id' (updateBlockById id f bs) = findBlockById id' bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [updateBlockById]
    split
    · rename_i hxeq
      have hxe : x.id = id := eq_of_beq hxeq
      have hne1 : x.id ≠ id' := by omega
      have hne2 : (f x).id ≠ id' := by rw [hf_id]; omega
      have hbeq1 : (x.id == id') = false := beq_false_of_ne hne1
      have hbeq2 : ((f x).id == id') = false := beq_false_of_ne hne2
      simp [findBlockById, hbeq1, hbeq2]
    · simp only [findBlockById]
      split
      · rfl
      · exact ih

theorem sumBlockBytes_updateBlockById {id : Nat} (f : Block → Block)
    (hf_range : ∀ b, (f b).range = b.range) (bs : List Block) :
    sumBlockBytes (updateBlockById id f bs) = sumBlockBytes bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [updateBlockById]
    split
    · simp [sumBlockBytes, hf_range]
    · simp [sumBlockBytes, ih]

/-- Wasm32 slab allocator state with segregated size-class free lists. -/
structure SlabState where
  live      : List Block
  freeLists : Nat → List Block
  bumpPtr   : Nat
  nextId    : Nat

/-- Update a single free list `k` in `freeLists`. -/
def setFreeList (fl : Nat → List Block) (k : Nat) (xs : List Block) : Nat → List Block :=
  fun j => if j == k then xs else fl j

theorem setFreeList_eq (fl : Nat → List Block) (k : Nat) (xs : List Block) :
    setFreeList fl k xs k = xs := by
  simp [setFreeList]

theorem setFreeList_ne (fl : Nat → List Block) {k j : Nat} (xs : List Block) (hne : j ≠ k) :
    setFreeList fl k xs j = fl j := by
  have hbeq : (j == k) = false := beq_false_of_ne hne
  simp [setFreeList, hbeq]

/-- Empty initial Wasm32 slab allocator state. -/
def emptySlabState : SlabState :=
  { live := [], freeLists := fun _ => [], bumpPtr := 0, nextId := 0 }

/--
  **Size-Class Segregation Invariant (`SlabSegregationInv`)**:
  1. `liveSep`: All live blocks have pairwise disjoint address ranges and distinct IDs.
  2. `liveValid`: Every live block has `rc ≥ 1`, `size ≥ 2^(sizeClass + 4)`,
     `range.endAddr ≤ bumpPtr`, and `id < nextId`.
  3. `freeSep`: Within each free list `k`, all blocks have pairwise disjoint ranges and distinct IDs.
  4. `freeCrossSep`: Across distinct free lists `k₁ ≠ k₂`, blocks are address-disjoint and ID-distinct.
  5. `freeValid`: Every block in free list `k` has `size ≥ 2^(k + 4)`, `sizeClass = k`, `rc = 0`,
     `range.endAddr ≤ bumpPtr`, and `id < nextId`.
  6. `freeLiveDisjoint`: Every block in any free list `k` has a disjoint address range and
     distinct ID from every live block.
-/
structure SlabSegregationInv (s : SlabState) : Prop where
  liveSep : PairwiseSep s.live
  liveValid : ∀ b ∈ s.live,
    1 ≤ b.rc ∧ classSize b.sizeClass ≤ b.range.size ∧
    b.range.endAddr ≤ s.bumpPtr ∧ b.id < s.nextId
  freeSep : ∀ k, PairwiseSep (s.freeLists k)
  freeCrossSep : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ b₁ ∈ s.freeLists k₁, ∀ b₂ ∈ s.freeLists k₂,
    b₁.range.disjoint b₂.range ∧ b₁.id ≠ b₂.id
  freeValid : ∀ k, ∀ b ∈ s.freeLists k,
    classSize k ≤ b.range.size ∧ b.sizeClass = k ∧ b.rc = 0 ∧
    b.range.endAddr ≤ s.bumpPtr ∧ b.id < s.nextId
  freeLiveDisjoint : ∀ k, ∀ f ∈ s.freeLists k, ∀ l ∈ s.live,
    f.range.disjoint l.range ∧ f.id ≠ l.id

theorem emptySlabState_inv : SlabSegregationInv emptySlabState := by
  refine ⟨trivial, ?_, fun _ => trivial, ?_, ?_, ?_⟩
  · intro b hb; cases hb
  · intro _ _ _ b₁ hb₁; cases hb₁
  · intro _ b hb; cases hb
  · intro _ f hf; cases hf

/-- Direct Requirement 1 corollary: every block in free list `k` has size `≥ 2^(k+4)`. -/
theorem segregation_freelist_size_ge_pow2 {s : SlabState} (hinv : SlabSegregationInv s)
    (k : Nat) (b : Block) (hb : b ∈ s.freeLists k) :
    b.range.size ≥ 2 ^ (k + 4) := by
  have hv := (hinv.freeValid k b hb).1
  simpa [classSize, SLAB_MIN_SHIFT] using hv

/-- Direct Requirement 1 corollary: every block in free list `k` is disjoint from all live allocations. -/
theorem segregation_freelist_disjoint_live {s : SlabState} (hinv : SlabSegregationInv s)
    (k : Nat) (f l : Block) (hf : f ∈ s.freeLists k) (hl : l ∈ s.live) :
    f.range.disjoint l.range :=
  (hinv.freeLiveDisjoint k f hf l hl).1

/-- Byte-level corollary: no address in a free-list block can belong to any live block. -/
theorem segregation_freelist_no_addr_overlap_live {s : SlabState} (hinv : SlabSegregationInv s)
    (k : Nat) (f l : Block) (addr : Nat)
    (hf : f ∈ s.freeLists k) (hl : l ∈ s.live) (hfa : f.range.contains addr) :
    ¬ l.range.contains addr :=
  AddrRange.disjoint_no_shared_addr (segregation_freelist_disjoint_live hinv k f l hf hl) hfa

/--
  Allocate a block of size class `k` (size `≥ 2^(k+4)`) with `rc = 1`:
  - Fast path: pop the head block from `freeLists k` (zero bump-pointer growth).
  - Slow path: carve a fresh `2^(k+4)`-byte block at `bumpPtr` and advance `bumpPtr`.
-/
def slabAlloc (s : SlabState) (k : Nat) (kind : ObjKind) (payload : List Int) :
    SlabState × Block :=
  match s.freeLists k with
  | b :: rest =>
    let b' : Block := { b with rc := 1, kind := kind, payload := payload }
    let s' : SlabState :=
      { s with
        live := b' :: s.live
        freeLists := setFreeList s.freeLists k rest }
    (s', b')
  | [] =>
    let sz := classSize k
    let b' : Block :=
      { id := s.nextId
        range := { base := s.bumpPtr, size := sz }
        sizeClass := k
        rc := 1
        kind := kind
        payload := payload }
    let s' : SlabState :=
      { s with
        live := b' :: s.live
        bumpPtr := s.bumpPtr + sz
        nextId := s.nextId + 1 }
    (s', b')

/-- Fast-path slab allocation leaves `bumpPtr` completely unchanged (zero linear-memory growth). -/
theorem slabAlloc_fast_path_zero_bump {s : SlabState} {k : Nat} {kind : ObjKind}
    {payload : List Int} {b : Block} {rest : List Block}
    (hfl : s.freeLists k = b :: rest) :
    (slabAlloc s k kind payload).1.bumpPtr = s.bumpPtr := by
  simp [slabAlloc, hfl]

/-- Slow-path slab allocation advances `bumpPtr` by exactly `2^(k+4)` bytes. -/
theorem slabAlloc_slow_path_bump {s : SlabState} {k : Nat} {kind : ObjKind}
    {payload : List Int} (hfl : s.freeLists k = []) :
    (slabAlloc s k kind payload).1.bumpPtr = s.bumpPtr + classSize k := by
  simp [slabAlloc, hfl]

/-- `slabAlloc` always yields a live block with `rc = 1`, `size ≥ 2^(k+4)`, and requested payload. -/
theorem slabAlloc_block_props {s : SlabState} (hinv : SlabSegregationInv s)
    (k : Nat) (kind : ObjKind) (payload : List Int) :
    let res := slabAlloc s k kind payload
    res.2 ∈ res.1.live ∧ res.2.rc = 1 ∧ res.2.kind = kind ∧
    res.2.payload = payload ∧ res.2.sizeClass = k ∧ classSize k ≤ res.2.range.size := by
  dsimp only [slabAlloc]
  cases hfl : s.freeLists k with
  | nil =>
    simp
  | cons b rest =>
    have hmem : b ∈ s.freeLists k := by rw [hfl]; exact List.mem_cons_self
    have hv := hinv.freeValid k b hmem
    simp [hv.1, hv.2.1]

/-- `slabAlloc` preserves the full `SlabSegregationInv` (both free-list fast path and bump slow path). -/
theorem slabAlloc_preserves_inv {s : SlabState} (hinv : SlabSegregationInv s)
    (k : Nat) (kind : ObjKind) (payload : List Int) :
    SlabSegregationInv (slabAlloc s k kind payload).1 := by
  unfold slabAlloc
  cases hfl : s.freeLists k with
  | nil =>
    dsimp only
    let sz := classSize k
    let b' : Block :=
      { id := s.nextId, range := { base := s.bumpPtr, size := sz },
        sizeClass := k, rc := 1, kind := kind, payload := payload }
    have hb'_disj_lt : ∀ x : Block, x.range.endAddr ≤ s.bumpPtr → x.id < s.nextId →
        b'.range.disjoint x.range ∧ b'.id ≠ x.id := by
      intro x hxend hxid
      refine ⟨Or.inr hxend, by show s.nextId ≠ x.id; omega⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun l hl => ?_, hinv.liveSep⟩
      have hlv := hinv.liveValid l hl
      exact hb'_disj_lt l hlv.2.2.1 hlv.2.2.2
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · refine ⟨Nat.le_refl 1, Nat.le_refl sz, ?_, Nat.lt_succ_self s.nextId⟩
        simp [AddrRange.endAddr]
      · dsimp only
        have hlv := hinv.liveValid b hb'
        refine ⟨hlv.1, hlv.2.1, by omega, by omega⟩
    · exact hinv.freeSep
    · exact hinv.freeCrossSep
    · intro j f hf
      dsimp only
      have hfv := hinv.freeValid j f hf
      refine ⟨hfv.1, hfv.2.1, hfv.2.2.1, by omega, by omega⟩
    · intro j f hf l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · have hfv := hinv.freeValid j f hf
        have h := hb'_disj_lt f hfv.2.2.2.1 hfv.2.2.2.2
        exact ⟨AddrRange.disjoint_symm h.1, h.2.symm⟩
      · exact hinv.freeLiveDisjoint j f hf l hl'
  | cons b rest =>
    dsimp only
    have hb_mem : b ∈ s.freeLists k := by rw [hfl]; exact List.mem_cons_self
    have hbv := hinv.freeValid k b hb_mem
    have hfk_sep : PairwiseSep (b :: rest) := by rw [← hfl]; exact hinv.freeSep k
    rcases hfk_sep with ⟨hb_rest, hrest_sep⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun l hl => ?_, hinv.liveSep⟩
      exact hinv.freeLiveDisjoint k b hb_mem l hl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨Nat.le_refl 1, ?_, hbv.2.2.2.1, hbv.2.2.2.2⟩
        simp [hbv.2.1, hbv.1]
      · exact hinv.liveValid x hx'
    · intro j
      dsimp only
      by_cases hjk : j = k
      · subst hjk; rw [setFreeList_eq]; exact hrest_sep
      · rw [setFreeList_ne _ _ hjk]; exact hinv.freeSep j
    · intro k₁ k₂ hne b₁ hb₁ b₂ hb₂
      dsimp only at hb₁ hb₂
      have hb₁_orig : b₁ ∈ s.freeLists k₁ := by
        by_cases h1 : k₁ = k
        · subst h1; rw [setFreeList_eq] at hb₁; rw [hfl]; exact List.mem_cons_of_mem b hb₁
        · rw [setFreeList_ne _ _ h1] at hb₁; exact hb₁
      have hb₂_orig : b₂ ∈ s.freeLists k₂ := by
        by_cases h2 : k₂ = k
        · subst h2; rw [setFreeList_eq] at hb₂; rw [hfl]; exact List.mem_cons_of_mem b hb₂
        · rw [setFreeList_ne _ _ h2] at hb₂; exact hb₂
      exact hinv.freeCrossSep k₁ k₂ hne b₁ hb₁_orig b₂ hb₂_orig
    · intro j f hf
      dsimp only at hf ⊢
      have hf_orig : f ∈ s.freeLists j := by
        by_cases hjk : j = k
        · subst hjk; rw [setFreeList_eq] at hf; rw [hfl]; exact List.mem_cons_of_mem b hf
        · rw [setFreeList_ne _ _ hjk] at hf; exact hf
      exact hinv.freeValid j f hf_orig
    · intro j f hf l hl
      dsimp only at hf hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · by_cases hjk : j = k
        · subst hjk
          rw [setFreeList_eq] at hf
          have h := hb_rest f hf
          exact ⟨AddrRange.disjoint_symm h.1, h.2.symm⟩
        · rw [setFreeList_ne _ _ hjk] at hf
          exact hinv.freeCrossSep j k hjk f hf b hb_mem
      · have hf_orig : f ∈ s.freeLists j := by
          by_cases hjk : j = k
          · subst hjk; rw [setFreeList_eq] at hf; rw [hfl]; exact List.mem_cons_of_mem b hf
          · rw [setFreeList_ne _ _ hjk] at hf; exact hf
        exact hinv.freeLiveDisjoint j f hf_orig l hl'

/--
  Return a live block `id` (whose Perceus `rc` dropped to `0`) to its segregated
  size-class free list `freeLists b.sizeClass`.
-/
def slabFree (s : SlabState) (id : Nat) : SlabState :=
  match findBlockById id s.live with
  | none => s
  | some b =>
    let b' : Block := { b with rc := 0 }
    let k := b.sizeClass
    { s with
      live := removeBlockById id s.live
      freeLists := setFreeList s.freeLists k (b' :: s.freeLists k) }

theorem slabFree_preserves_bumpPtr (s : SlabState) (id : Nat) :
    (slabFree s id).bumpPtr = s.bumpPtr := by
  unfold slabFree
  cases findBlockById id s.live <;> rfl

/-- `slabFree` preserves `SlabSegregationInv`. -/
theorem slabFree_preserves_inv {s : SlabState} (hinv : SlabSegregationInv s) (id : Nat) :
    SlabSegregationInv (slabFree s id) := by
  unfold slabFree
  cases hf : findBlockById id s.live with
  | none => exact hinv
  | some b =>
    dsimp only
    have ⟨hb_mem, hb_id⟩ := findBlockById_some_mem hf
    have hbv := hinv.liveValid b hb_mem
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact pairwiseSep_removeBlockById hinv.liveSep
    · intro l hl
      exact hinv.liveValid l (mem_removeBlockById_imp hl)
    · intro j
      dsimp only
      by_cases hjk : j = b.sizeClass
      · subst hjk
        rw [setFreeList_eq]
        refine ⟨fun f hf' => ?_, hinv.freeSep b.sizeClass⟩
        have h := hinv.freeLiveDisjoint b.sizeClass f hf' b hb_mem
        exact ⟨AddrRange.disjoint_symm h.1, h.2.symm⟩
      · rw [setFreeList_ne _ _ hjk]
        exact hinv.freeSep j
    · intro k₁ k₂ hne b₁ hb₁ b₂ hb₂
      dsimp only at hb₁ hb₂
      by_cases h1 : k₁ = b.sizeClass
      · subst h1
        rw [setFreeList_eq] at hb₁
        rw [setFreeList_ne _ _ hne.symm] at hb₂
        rcases List.mem_cons.mp hb₁ with rfl | hb₁'
        · have h := hinv.freeLiveDisjoint k₂ b₂ hb₂ b hb_mem
          exact ⟨AddrRange.disjoint_symm h.1, h.2.symm⟩
        · exact hinv.freeCrossSep b.sizeClass k₂ hne b₁ hb₁' b₂ hb₂
      · rw [setFreeList_ne _ _ h1] at hb₁
        by_cases h2 : k₂ = b.sizeClass
        · subst h2
          rw [setFreeList_eq] at hb₂
          rcases List.mem_cons.mp hb₂ with rfl | hb₂'
          · exact hinv.freeLiveDisjoint k₁ b₁ hb₁ b hb_mem
          · exact hinv.freeCrossSep k₁ b.sizeClass hne b₁ hb₁ b₂ hb₂'
        · rw [setFreeList_ne _ _ h2] at hb₂
          exact hinv.freeCrossSep k₁ k₂ hne b₁ hb₁ b₂ hb₂
    · intro j f hf'
      dsimp only at hf' ⊢
      by_cases hjk : j = b.sizeClass
      · subst hjk
        rw [setFreeList_eq] at hf'
        rcases List.mem_cons.mp hf' with rfl | hf''
        · exact ⟨hbv.2.1, rfl, rfl, hbv.2.2.1, hbv.2.2.2⟩
        · exact hinv.freeValid b.sizeClass f hf''
      · rw [setFreeList_ne _ _ hjk] at hf'
        exact hinv.freeValid j f hf'
    · intro j f hf' l hl
      dsimp only at hf' hl
      have hl_mem : l ∈ s.live := mem_removeBlockById_imp hl
      have hl_ne_id : l.id ≠ id := removeBlockById_ne_id hinv.liveSep hl
      by_cases hjk : j = b.sizeClass
      · subst hjk
        rw [setFreeList_eq] at hf'
        rcases List.mem_cons.mp hf' with rfl | hf''
        · have hne_bl : b.id ≠ l.id := by omega
          show b.range.disjoint l.range ∧ b.id ≠ l.id
          exact ⟨pairwiseSep_disjoint_of_ne_id hinv.liveSep hb_mem hl_mem hne_bl, hne_bl⟩
        · exact hinv.freeLiveDisjoint b.sizeClass f hf'' l hl_mem
      · rw [setFreeList_ne _ _ hjk] at hf'
        exact hinv.freeLiveDisjoint j f hf' l hl_mem

/-- After freeing `b`, `b` sits at the head of `freeLists b.sizeClass`, has size `≥ 2^(k+4)`,
    and is disjoint from all remaining live blocks. -/
theorem slabFree_places_in_segregated_freelist {s : SlabState} (hinv : SlabSegregationInv s)
    {id : Nat} {b : Block} (hf : findBlockById id s.live = some b) :
    let s' := slabFree s id
    let b0 := { b with rc := 0 }
    b0 ∈ s'.freeLists b.sizeClass ∧
    b0.range.size ≥ 2 ^ (b.sizeClass + 4) ∧
    (∀ l ∈ s'.live, b0.range.disjoint l.range) := by
  have hinv' := slabFree_preserves_inv hinv id
  have hmem : { b with rc := 0 } ∈ (slabFree s id).freeLists b.sizeClass := by
    simp [slabFree, hf, setFreeList_eq]
  refine ⟨hmem, segregation_freelist_size_ge_pow2 hinv' b.sizeClass _ hmem, ?_⟩
  intro l hl
  exact segregation_freelist_disjoint_live hinv' b.sizeClass _ l hmem hl

/-! ============================================================================
    Part 3: Perceus `rc == 1` Uniqueness, In-Place Reuse & Observational Equivalence
    ============================================================================ -/

/-- Variable environment mapping variable names (`Nat`) to live block IDs (`Nat`). -/
abbrev Env := List (Nat × Nat)

/-- Lookup variable `x` in `env`. -/
def lookupEnv (env : Env) (x : Nat) : Option Nat :=
  match env with
  | [] => none
  | (y, id) :: rest => if y == x then some id else lookupEnv rest x

/-- Remove variable `x` from `env`. -/
def removeEnv (env : Env) (x : Nat) : Env :=
  match env with
  | [] => []
  | (y, id) :: rest => if y == x then rest else (y, id) :: removeEnv rest x

/-- Bind or rebind variable `x` to `id` in `env`. -/
def bindEnv (env : Env) (x : Nat) (id : Nat) : Env :=
  (x, id) :: removeEnv env x

/-- Number of root bindings in `env` pointing to block `id`. -/
def refCount (env : Env) (id : Nat) : Nat :=
  match env with
  | [] => 0
  | (_, bid) :: rest => (if bid == id then 1 else 0) + refCount rest id

/-- Each variable name appears at most once in `env`. -/
def NoDupVars : Env → Prop
  | [] => True
  | (x, _) :: rest => (∀ p ∈ rest, p.1 ≠ x) ∧ NoDupVars rest

theorem lookupEnv_some_mem {env : Env} {x id : Nat} (h : lookupEnv env x = some id) :
    (x, id) ∈ env := by
  induction env with
  | nil => simp [lookupEnv] at h
  | cons p rest ih =>
    rcases p with ⟨y, bid⟩
    simp only [lookupEnv] at h
    split at h
    · rename_i heq
      have hyx : y = x := eq_of_beq heq
      injection h with hbid
      subst hyx; subst hbid
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookupEnv_of_mem {env : Env} (hnd : NoDupVars env) {x id : Nat}
    (hm : (x, id) ∈ env) : lookupEnv env x = some id := by
  induction env with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨y, bid⟩
    rcases hnd with ⟨hy, hrest⟩
    simp only [lookupEnv]
    rcases List.mem_cons.mp hm with heq | hm'
    · injection heq with h1 h2
      subst h1; subst h2
      simp
    · have hne : y ≠ x := (hy (x, id) hm').symm
      have hbeq : (y == x) = false := beq_false_of_ne hne
      simp [hbeq, ih hrest hm']

theorem lookupEnv_none_iff {env : Env} {x : Nat} :
    lookupEnv env x = none ↔ ∀ p ∈ env, p.1 ≠ x := by
  induction env with
  | nil => simp [lookupEnv]
  | cons p rest ih =>
    rcases p with ⟨y, bid⟩
    simp only [lookupEnv]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i hne
        have hyx : y ≠ x := fun heq => hne (beq_iff_eq.mpr heq)
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hyx
        · exact ih.mp h q hq'
    · intro h
      have hyx : y ≠ x := h (y, bid) List.mem_cons_self
      have hbeq : (y == x) = false := beq_false_of_ne hyx
      simp [hbeq]
      exact ih.mpr (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem mem_removeEnv_imp {env : Env} {x : Nat} {p : Nat × Nat}
    (hp : p ∈ removeEnv env x) : p ∈ env := by
  induction env with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨y, bid⟩
    simp only [removeEnv] at hp
    split at hp
    · exact List.mem_cons_of_mem _ hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hp')

theorem removeEnv_ne_var {env : Env} (hnd : NoDupVars env) {x : Nat} {p : Nat × Nat}
    (hp : p ∈ removeEnv env x) : p.1 ≠ x := by
  induction env with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨y, bid⟩
    rcases hnd with ⟨hy, hrest⟩
    simp only [removeEnv] at hp
    split at hp
    · rename_i heq
      have hyx : y = x := eq_of_beq heq
      have hne := hy p hp
      omega
    · rename_i hneq
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro hpx
        exact hneq (beq_iff_eq.mpr hpx)
      · exact ih hrest hp'

theorem noDupVars_removeEnv {env : Env} (hnd : NoDupVars env) (x : Nat) :
    NoDupVars (removeEnv env x) := by
  induction env with
  | nil => trivial
  | cons q rest ih =>
    rcases q with ⟨y, bid⟩
    rcases hnd with ⟨hy, hrest⟩
    simp only [removeEnv]
    split
    · exact hrest
    · exact ⟨fun p hp => hy p (mem_removeEnv_imp hp), ih hrest⟩

theorem noDupVars_bindEnv {env : Env} (hnd : NoDupVars env) (x id : Nat) :
    NoDupVars (bindEnv env x id) :=
  ⟨fun _ hp => removeEnv_ne_var hnd hp, noDupVars_removeEnv hnd x⟩

theorem lookupEnv_removeEnv_ne {env : Env} {x y : Nat} (hne : y ≠ x) :
    lookupEnv (removeEnv env x) y = lookupEnv env y := by
  induction env with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨z, bid⟩
    simp only [removeEnv]
    split
    · rename_i hzx
      have hze : z = x := eq_of_beq hzx
      have hzy : z ≠ y := by omega
      have hbeq : (z == y) = false := beq_false_of_ne hzy
      simp [lookupEnv, hbeq]
    · simp only [lookupEnv]
      split
      · rfl
      · exact ih

theorem lookupEnv_removeEnv_eq {env : Env} (hnd : NoDupVars env) (x : Nat) :
    lookupEnv (removeEnv env x) x = none :=
  lookupEnv_none_iff.mpr (fun _ hp => removeEnv_ne_var hnd hp)

theorem lookupEnv_bindEnv_eq (env : Env) (x id : Nat) :
    lookupEnv (bindEnv env x id) x = some id := by
  simp [bindEnv, lookupEnv]

theorem lookupEnv_bindEnv_ne (env : Env) {x y : Nat} (id : Nat) (hne : y ≠ x) :
    lookupEnv (bindEnv env x id) y = lookupEnv env y := by
  have hbeq : (x == y) = false := beq_false_of_ne hne.symm
  simp [bindEnv, lookupEnv, hbeq, lookupEnv_removeEnv_ne hne]

theorem refCount_pos_of_mem {env : Env} {x id : Nat} (hm : (x, id) ∈ env) :
    1 ≤ refCount env id := by
  induction env with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨y, bid⟩
    simp only [refCount]
    rcases List.mem_cons.mp hm with heq | hm'
    · injection heq with _ h2
      subst h2
      simp
    · have := ih hm'
      omega

theorem refCount_removeEnv_some {env : Env} (hnd : NoDupVars env) {x oldId id : Nat}
    (hl : lookupEnv env x = some oldId) :
    refCount env id = (if oldId == id then 1 else 0) + refCount (removeEnv env x) id := by
  induction env with
  | nil => simp [lookupEnv] at hl
  | cons p rest ih =>
    rcases p with ⟨y, bid⟩
    rcases hnd with ⟨_, hrest⟩
    simp only [lookupEnv] at hl
    simp only [removeEnv, refCount]
    split at hl
    · rename_i hyx
      injection hl with hbid
      subst hbid
      simp [hyx]
    · rename_i hyx
      simp only [hyx, Bool.false_eq_true, ↓reduceIte, refCount]
      have hsub := ih hrest hl
      omega

theorem removeEnv_eq_of_none {env : Env} {x : Nat} (hl : lookupEnv env x = none) :
    removeEnv env x = env := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, bid⟩
    simp only [lookupEnv] at hl
    split at hl
    · cases hl
    · rename_i hyx
      simp [removeEnv, hyx, ih hl]

theorem refCount_ge_two_of_two_bindings {env : Env} (hnd : NoDupVars env)
    {x y id : Nat} (hne : x ≠ y)
    (hx : lookupEnv env x = some id) (hy : lookupEnv env y = some id) :
    2 ≤ refCount env id := by
  have hrm := refCount_removeEnv_some hnd (id := id) hx
  have hy' : lookupEnv (removeEnv env x) y = some id := by
    rw [lookupEnv_removeEnv_ne hne.symm]
    exact hy
  have hpos : 1 ≤ refCount (removeEnv env x) id :=
    refCount_pos_of_mem (lookupEnv_some_mem hy')
  simp at hrm
  omega

/-- Key Perceus uniqueness theorem: if `refCount env id = 1` and `x` holds `id`,
    then NO other variable `y ≠ x` holds `id`. -/
theorem refCount_eq_one_unique_owner {env : Env} (hnd : NoDupVars env)
    {x id : Nat} (hx : lookupEnv env x = some id) (hrc : refCount env id = 1) :
    ∀ y, y ≠ x → lookupEnv env y ≠ some id := by
  intro y hne hy
  have hge2 := refCount_ge_two_of_two_bindings hnd hne.symm hx hy
  omega

/-- Sum of reference counts across all blocks in a list. -/
def sumRc : List Block → Nat
  | [] => 0
  | b :: bs => b.rc + sumRc bs

/-- Full Perceus runtime state combining the segregated slab heap and root environment. -/
structure PerceusState where
  slab : SlabState
  env  : Env

/-- Empty initial Perceus state. -/
def emptyPerceusState : PerceusState :=
  { slab := emptySlabState, env := [] }

/-- Exact Perceus reference-count balance and no-dangling-pointer invariant. -/
structure RcBalanced (s : PerceusState) : Prop where
  rcExact : ∀ b ∈ s.slab.live, b.rc = refCount s.env b.id
  noDangling : ∀ p ∈ s.env, ∃ b ∈ s.slab.live, b.id = p.2

/-- Master invariant for the Wasm32 Perceus slab runtime. -/
structure PerceusInv (s : PerceusState) : Prop where
  slabInv : SlabSegregationInv s.slab
  nodup   : NoDupVars s.env
  rcBal   : RcBalanced s

theorem emptyPerceusState_inv : PerceusInv emptyPerceusState := by
  refine ⟨emptySlabState_inv, trivial, ⟨?_, ?_⟩⟩
  · intro b hb; cases hb
  · intro p hp; cases hp

/-- Observable value of variable `x` (pointer-address-independent). -/
def obsVar (s : PerceusState) (x : Nat) : Option (ObjKind × List Int) :=
  match lookupEnv s.env x with
  | none => none
  | some id =>
    match findBlockById id s.slab.live with
    | none => none
    | some b => some (b.kind, b.payload)

/-- Observational equivalence between two Perceus states: every variable observes the same value. -/
def ObsEquiv (s₁ s₂ : PerceusState) : Prop :=
  ∀ x, obsVar s₁ x = obsVar s₂ x

theorem obsEquiv_refl (s : PerceusState) : ObsEquiv s s := fun _ => rfl

theorem obsEquiv_symm {s₁ s₂ : PerceusState} (h : ObsEquiv s₁ s₂) : ObsEquiv s₂ s₁ :=
  fun x => (h x).symm

theorem obsEquiv_trans {s₁ s₂ s₃ : PerceusState}
    (h12 : ObsEquiv s₁ s₂) (h23 : ObsEquiv s₂ s₃) : ObsEquiv s₁ s₃ :=
  fun x => (h12 x).trans (h23 x)

/-- Perceus `rc = 1` uniqueness at the state level: no other variable `y ≠ x` points to `b.id`. -/
theorem perceus_rc1_unique_owner {s : PerceusState} (hinv : PerceusInv s)
    {x id : Nat} {b : Block}
    (hx : lookupEnv s.env x = some id)
    (hb : findBlockById id s.slab.live = some b)
    (hrc : b.rc = 1) :
    ∀ y, y ≠ x → lookupEnv s.env y ≠ some id := by
  have ⟨hb_mem, hb_id⟩ := findBlockById_some_mem hb
  have hcount : refCount s.env id = 1 := by
    have h1 := hinv.rcBal.rcExact b hb_mem
    rw [hb_id] at h1
    omega
  exact refCount_eq_one_unique_owner hinv.nodup hx hcount

/-! ### Helper primitives: `incRcLive`, `decRcOrFree`, `perceusDrop`, `perceusAlloc`, `perceusDup` -/

/-- Increment the reference count of live block `id` by 1. -/
def incRcLive (s : SlabState) (id : Nat) : SlabState :=
  { s with live := updateBlockById id (fun b => { b with rc := b.rc + 1 }) s.live }

/-- Decrement the reference count of live block `id`; if `rc = 1`, return it to its slab free list. -/
def decRcOrFree (s : SlabState) (id : Nat) : SlabState :=
  match findBlockById id s.live with
  | none => s
  | some b =>
    if b.rc ≤ 1 then
      slabFree s id
    else
      { s with live := updateBlockById id (fun blk => { blk with rc := blk.rc - 1 }) s.live }

theorem incRcLive_preserves_inv {s : SlabState} (hinv : SlabSegregationInv s) (id : Nat) :
    SlabSegregationInv (incRcLive s id) := by
  unfold incRcLive
  refine ⟨pairwiseSep_updateBlockById (fun b => { b with rc := b.rc + 1 })
            (fun _ => rfl) (fun _ => rfl) hinv.liveSep,
          ?_, hinv.freeSep, hinv.freeCrossSep, hinv.freeValid, ?_⟩
  · intro y hy
    rcases (updateBlockById_mem_iff hinv.liveSep).mp hy with ⟨hm, _⟩ | ⟨b, hb, _, rfl⟩
    · exact hinv.liveValid y hm
    · dsimp only
      have hv := hinv.liveValid b hb
      exact ⟨by omega, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  · intro k f hf l hl
    rcases (updateBlockById_mem_iff hinv.liveSep).mp hl with ⟨hm, _⟩ | ⟨b, hb, _, rfl⟩
    · exact hinv.freeLiveDisjoint k f hf l hm
    · exact hinv.freeLiveDisjoint k f hf b hb

theorem decRcOrFree_preserves_inv {s : SlabState} (hinv : SlabSegregationInv s) (id : Nat) :
    SlabSegregationInv (decRcOrFree s id) := by
  unfold decRcOrFree
  cases hf : findBlockById id s.live with
  | none => exact hinv
  | some b =>
    dsimp only
    by_cases hle : b.rc ≤ 1
    · simp only [hle, ↓reduceIte]
      exact slabFree_preserves_inv hinv id
    · simp only [hle, ↓reduceIte]
      have ⟨hb_mem, hb_id⟩ := findBlockById_some_mem hf
      refine ⟨pairwiseSep_updateBlockById (fun blk => { blk with rc := blk.rc - 1 })
                (fun _ => rfl) (fun _ => rfl) hinv.liveSep,
              ?_, hinv.freeSep, hinv.freeCrossSep, hinv.freeValid, ?_⟩
      · intro y hy
        rcases (updateBlockById_mem_iff hinv.liveSep).mp hy with ⟨hm, _⟩ | ⟨b', hb', hb'id, rfl⟩
        · exact hinv.liveValid y hm
        · dsimp only
          have hbe : b' = b := pairwiseSep_id_eq hinv.liveSep hb' hb_mem (by omega)
          subst hbe
          have hv := hinv.liveValid b' hb'
          exact ⟨by omega, hv.2.1, hv.2.2.1, hv.2.2.2⟩
      · intro k f hf' l hl
        rcases (updateBlockById_mem_iff hinv.liveSep).mp hl with ⟨hm, _⟩ | ⟨b', hb', _, rfl⟩
        · exact hinv.freeLiveDisjoint k f hf' l hm
        · exact hinv.freeLiveDisjoint k f hf' b' hb'

theorem decRcOrFree_preserves_bumpPtr (s : SlabState) (id : Nat) :
    (decRcOrFree s id).bumpPtr = s.bumpPtr := by
  unfold decRcOrFree
  cases findBlockById id s.live with
  | none => rfl
  | some b =>
    dsimp only
    by_cases hle : b.rc ≤ 1
    · simp only [hle, ↓reduceIte]; exact slabFree_preserves_bumpPtr s id
    · simp only [hle, ↓reduceIte]

/-- Drop variable `x` from `s`, decrementing its block's `rc` (and freeing to slab if `rc = 1`). -/
def perceusDrop (s : PerceusState) (x : Nat) : PerceusState :=
  match lookupEnv s.env x with
  | none => s
  | some id =>
    { slab := decRcOrFree s.slab id
      env := removeEnv s.env x }

theorem perceusDrop_eq_of_none {s : PerceusState} {x : Nat} (hx : lookupEnv s.env x = none) :
    perceusDrop s x = s := by
  simp [perceusDrop, hx]

theorem perceusDrop_preserves_inv {s : PerceusState} (hinv : PerceusInv s) (x : Nat) :
    PerceusInv (perceusDrop s x) := by
  unfold perceusDrop
  cases hx : lookupEnv s.env x with
  | none => exact hinv
  | some id =>
    dsimp only
    refine ⟨decRcOrFree_preserves_inv hinv.slabInv id,
            noDupVars_removeEnv hinv.nodup x,
            ⟨?_, ?_⟩⟩
    · -- rcExact
      intro b hb
      have hrm := refCount_removeEnv_some hinv.nodup (id := b.id) hx
      unfold decRcOrFree at hb
      cases hf : findBlockById id s.slab.live with
      | none =>
        have ⟨b0, hb0, hb0id⟩ := hinv.rcBal.noDangling (x, id) (lookupEnv_some_mem hx)
        have hfind := findBlockById_of_mem hinv.slabInv.liveSep hb0
        rw [hb0id] at hfind
        rw [hf] at hfind
        cases hfind
      | some b0 =>
        rw [hf] at hb
        dsimp only at hb
        by_cases hle : b0.rc ≤ 1
        · simp only [hle, ↓reduceIte] at hb
          have hb_live : b ∈ removeBlockById id s.slab.live := by
            simpa [slabFree, hf] using hb
          have hb_orig : b ∈ s.slab.live := mem_removeBlockById_imp hb_live
          have hb_ne : b.id ≠ id := removeBlockById_ne_id hinv.slabInv.liveSep hb_live
          have hbeq : (id == b.id) = false := beq_false_of_ne hb_ne.symm
          have hrc_orig := hinv.rcBal.rcExact b hb_orig
          simp [hbeq] at hrm
          dsimp only
          omega
        · simp only [hle, ↓reduceIte] at hb
          rcases (updateBlockById_mem_iff hinv.slabInv.liveSep).mp hb with
            ⟨hm, hne⟩ | ⟨b1, hb1, hb1id, rfl⟩
          · have hbeq : (id == b.id) = false := beq_false_of_ne hne.symm
            have hrc_orig := hinv.rcBal.rcExact b hm
            simp [hbeq] at hrm
            dsimp only
            omega
          · have hbeq : (id == b1.id) = true := beq_iff_eq.mpr hb1id.symm
            have hrc_orig := hinv.rcBal.rcExact b1 hb1
            have hrm' := refCount_removeEnv_some hinv.nodup (id := b1.id) hx
            simp [hbeq] at hrm'
            show b1.rc - 1 = refCount (removeEnv s.env x) b1.id
            omega
    · -- noDangling
      intro p hp
      have hp_orig : p ∈ s.env := mem_removeEnv_imp hp
      have ⟨b, hb_mem, hbid⟩ := hinv.rcBal.noDangling p hp_orig
      unfold decRcOrFree
      cases hf : findBlockById id s.slab.live with
      | none => exact ⟨b, hb_mem, hbid⟩
      | some b0 =>
        dsimp only
        have ⟨hb0_mem, hb0_id⟩ := findBlockById_some_mem hf
        by_cases hle : b0.rc ≤ 1
        · simp only [hle, ↓reduceIte]
          have hne_pid : p.2 ≠ id := by
            intro heq
            have hrc0 := hinv.rcBal.rcExact b0 hb0_mem
            rw [hb0_id] at hrc0
            have hrm := refCount_removeEnv_some hinv.nodup (id := id) hx
            have hp_pos : 1 ≤ refCount (removeEnv s.env x) id :=
              refCount_pos_of_mem (x := p.1) (by rw [← heq]; exact hp)
            simp at hrm
            omega
          refine ⟨b, ?_, hbid⟩
          simp only [slabFree, hf]
          exact mem_removeBlockById_of_ne hb_mem (by omega)
        · simp only [hle, ↓reduceIte]
          by_cases hbid_eq : b.id = id
          · refine ⟨{ b with rc := b.rc - 1 }, ?_, hbid⟩
            exact (updateBlockById_mem_iff hinv.slabInv.liveSep).mpr
              (Or.inr ⟨b, hb_mem, hbid_eq, rfl⟩)
          · refine ⟨b, ?_, hbid⟩
            exact (updateBlockById_mem_iff hinv.slabInv.liveSep).mpr
              (Or.inl ⟨hb_mem, hbid_eq⟩)

/-- Allocate a new block of class `k` and bind variable `x` to it (dropping any prior binding of `x`). -/
def perceusAlloc (s : PerceusState) (x k : Nat) (kind : ObjKind) (payload : List Int) :
    PerceusState :=
  let s0 := perceusDrop s x
  let res := slabAlloc s0.slab k kind payload
  { slab := res.1, env := (x, res.2.id) :: s0.env }

theorem perceusAlloc_preserves_inv {s : PerceusState} (hinv : PerceusInv s)
    (x k : Nat) (kind : ObjKind) (payload : List Int) :
    PerceusInv (perceusAlloc s x k kind payload) := by
  unfold perceusAlloc
  dsimp only
  let s0 := perceusDrop s x
  have hinv0 : PerceusInv s0 := perceusDrop_preserves_inv hinv x
  have hx_none : lookupEnv s0.env x = none := by
    simp only [s0, perceusDrop]
    cases hx : lookupEnv s.env x with
    | none => exact hx
    | some _ => exact lookupEnv_removeEnv_eq hinv.nodup x
  have hx_not_in : ∀ p ∈ s0.env, p.1 ≠ x := lookupEnv_none_iff.mp hx_none
  have hAllocInv := slabAlloc_preserves_inv hinv0.slabInv k kind payload
  have hAllocProps := slabAlloc_block_props hinv0.slabInv k kind payload
  let res := slabAlloc s0.slab k kind payload
  have hres_live : res.1.live = res.2 :: s0.slab.live := by
    simp only [res, slabAlloc]
    cases s0.slab.freeLists k <;> rfl
  have hfresh_id : ∀ b ∈ s0.slab.live, res.2.id ≠ b.id := by
    intro b hb
    have hsep := hAllocInv.liveSep
    rw [hres_live] at hsep
    exact (hsep.1 b hb).2
  have hrc0_zero : refCount s0.env res.2.id = 0 := by
    cases hrc : refCount s0.env res.2.id with
    | zero => rfl
    | succ m =>
      exfalso
      have hpos : 1 ≤ refCount s0.env res.2.id := by rw [hrc]; omega
      have hex : ∀ (env : Env), 1 ≤ refCount env res.2.id → ∃ p ∈ env, p.2 = res.2.id := by
        intro env hge
        induction env with
        | nil => simp [refCount] at hge
        | cons q qs ih =>
          rcases q with ⟨y, bid⟩
          simp only [refCount] at hge
          split at hge
          · rename_i heq
            exact ⟨(y, bid), List.mem_cons_self, eq_of_beq heq⟩
          · have ⟨p, hp, hp2⟩ := ih (by omega)
            exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
      have hex0 := hex s0.env hpos
      rcases hex0 with ⟨p, hp, hp2⟩
      have ⟨b, hb, hbid⟩ := hinv0.rcBal.noDangling p hp
      exact hfresh_id b hb (by omega)
  refine ⟨hAllocInv, ⟨hx_not_in, hinv0.nodup⟩, ⟨?_, ?_⟩⟩
  · intro b hb
    rw [hres_live] at hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · dsimp only
      show res.2.rc = refCount ((x, res.2.id) :: s0.env) res.2.id
      simp only [refCount, beq_self_eq_true, ↓reduceIte, hrc0_zero]
      exact hAllocProps.2.1
    · dsimp only
      show b.rc = refCount ((x, res.2.id) :: s0.env) b.id
      have hne : res.2.id ≠ b.id := hfresh_id b hb'
      have hbeq : (res.2.id == b.id) = false := beq_false_of_ne hne
      simp only [refCount, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact hinv0.rcBal.rcExact b hb'
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨res.2, by rw [hres_live]; exact List.mem_cons_self, rfl⟩
    · have ⟨b, hb, hbid⟩ := hinv0.rcBal.noDangling p hp'
      exact ⟨b, by rw [hres_live]; exact List.mem_cons_of_mem _ hb, hbid⟩

/-- Duplicate a reference: bind `dst` to the same block as `src` and increment `rc`. -/
def perceusDup (s : PerceusState) (dst src : Nat) : PerceusState :=
  if dst == src then s
  else
    let s0 := perceusDrop s dst
    match lookupEnv s0.env src with
    | none => s0
    | some id =>
      { slab := incRcLive s0.slab id
        env := (dst, id) :: s0.env }

theorem perceusDup_preserves_inv {s : PerceusState} (hinv : PerceusInv s) (dst src : Nat) :
    PerceusInv (perceusDup s dst src) := by
  unfold perceusDup
  split
  · exact hinv
  · dsimp only
    let s0 := perceusDrop s dst
    have hinv0 : PerceusInv s0 := perceusDrop_preserves_inv hinv dst
    have hdst_none : lookupEnv s0.env dst = none := by
      simp only [s0, perceusDrop]
      cases hx : lookupEnv s.env dst with
      | none => exact hx
      | some _ => exact lookupEnv_removeEnv_eq hinv.nodup dst
    cases hsrc : lookupEnv s0.env src with
    | none => exact hinv0
    | some id =>
      dsimp only
      refine ⟨incRcLive_preserves_inv hinv0.slabInv id,
              ⟨lookupEnv_none_iff.mp hdst_none, hinv0.nodup⟩,
              ⟨?_, ?_⟩⟩
      · intro b hb
        rcases (updateBlockById_mem_iff hinv0.slabInv.liveSep).mp hb with
          ⟨hm, hne⟩ | ⟨b0, hb0, hb0id, rfl⟩
        · have hbeq : (id == b.id) = false := beq_false_of_ne hne.symm
          have hrc_b := hinv0.rcBal.rcExact b hm
          dsimp only [s0] at hrc_b
          simp [refCount, hbeq, hrc_b]
        · have hbeq : (id == b0.id) = true := beq_iff_eq.mpr hb0id.symm
          have hrc0 := hinv0.rcBal.rcExact b0 hb0
          dsimp only [s0] at hrc0
          simp [refCount, hbeq, hrc0]
          omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · have ⟨b, hb, hbid⟩ := hinv0.rcBal.noDangling (src, id) (lookupEnv_some_mem hsrc)
          refine ⟨{ b with rc := b.rc + 1 }, ?_, hbid⟩
          exact (updateBlockById_mem_iff hinv0.slabInv.liveSep).mpr
            (Or.inr ⟨b, hb, hbid, rfl⟩)
        · have ⟨b, hb, hbid⟩ := hinv0.rcBal.noDangling p hp'
          by_cases heq : b.id = id
          · refine ⟨{ b with rc := b.rc + 1 }, ?_, hbid⟩
            exact (updateBlockById_mem_iff hinv0.slabInv.liveSep).mpr
              (Or.inr ⟨b, hb, heq, rfl⟩)
          · refine ⟨b, ?_, hbid⟩
            exact (updateBlockById_mem_iff hinv0.slabInv.liveSep).mpr
              (Or.inl ⟨hb, heq⟩)

/-! ### Perceus `rc == 1` In-Place Reuse vs Pure Functional Update -/

/--
  **Pure Functional / Copy-on-Write Update (`updatePure`)**:
  Allocates a block of the same size class & kind with `newPayload`, rebinds `x`,
  and drops the old reference to `x`.
-/
def updatePure (s : PerceusState) (x : Nat) (newPayload : List Int) : PerceusState :=
  match lookupEnv s.env x with
  | none => s
  | some id =>
    match findBlockById id s.slab.live with
    | none => s
    | some b =>
      perceusAlloc s x b.sizeClass b.kind newPayload

/--
  **Perceus `rc == 1` In-Place Overwrite (`updateInPlace`)**:
  Overwrites `b.payload := newPayload` directly in place at the exact same address `b.range`
  and block `b.id`, without allocating, freeing, or advancing `bumpPtr`.
-/
def updateInPlace (s : PerceusState) (x : Nat) (newPayload : List Int) : PerceusState :=
  match lookupEnv s.env x with
  | none => s
  | some id =>
    { s with
      slab := { s.slab with
        live := updateBlockById id (fun b => { b with payload := newPayload }) s.slab.live } }

/--
  **Full Perceus Reuse Dispatch (`updatePerceus`)**:
  Uses `updateInPlace` whenever `b.rc == 1` (unique owner), falling back to `updatePure`
  (copy-on-write) when `b.rc > 1`.
-/
def updatePerceus (s : PerceusState) (x : Nat) (newPayload : List Int) : PerceusState :=
  match lookupEnv s.env x with
  | none => s
  | some id =>
    match findBlockById id s.slab.live with
    | none => s
    | some b =>
      if b.rc == 1 then
        updateInPlace s x newPayload
      else
        updatePure s x newPayload

/-- Functional list element update (`arr[idx] := val`). -/
def listSetInt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetInt xs n v

/-- Perceus `rc == 1` in-place box overwrite (`box := val`). -/
def boxUpdateInPlace (s : PerceusState) (x : Nat) (val : Int) : PerceusState :=
  updateInPlace s x [val]

/-- Pure functional box overwrite (`box := val`). -/
def boxUpdatePure (s : PerceusState) (x : Nat) (val : Int) : PerceusState :=
  updatePure s x [val]

/-- Perceus `rc == 1` in-place array element set (`arr[idx] := val`). -/
def arrSetInPlace (s : PerceusState) (x idx : Nat) (val : Int) : PerceusState :=
  match lookupEnv s.env x with
  | none => s
  | some id =>
    match findBlockById id s.slab.live with
    | none => s
    | some b => updateInPlace s x (listSetInt b.payload idx val)

/-- Pure functional array element set (`arr[idx] := val`). -/
def arrSetPure (s : PerceusState) (x idx : Nat) (val : Int) : PerceusState :=
  match lookupEnv s.env x with
  | none => s
  | some id =>
    match findBlockById id s.slab.live with
    | none => s
    | some b => updatePure s x (listSetInt b.payload idx val)

/-- Full Perceus array element set (in-place when `rc == 1`, COW otherwise). -/
def arrSetPerceus (s : PerceusState) (x idx : Nat) (val : Int) : PerceusState :=
  match lookupEnv s.env x with
  | none => s
  | some id =>
    match findBlockById id s.slab.live with
    | none => s
    | some b => updatePerceus s x (listSetInt b.payload idx val)

/-- `updateInPlace` preserves `PerceusInv` unconditionally (address, size, `rc`, and `env` unchanged). -/
theorem updateInPlace_preserves_inv {s : PerceusState} (hinv : PerceusInv s)
    (x : Nat) (newPayload : List Int) :
    PerceusInv (updateInPlace s x newPayload) := by
  unfold updateInPlace
  cases hx : lookupEnv s.env x with
  | none => exact hinv
  | some id =>
    dsimp only
    refine ⟨?_, hinv.nodup, ⟨?_, ?_⟩⟩
    · refine ⟨pairwiseSep_updateBlockById (fun b => { b with payload := newPayload })
                (fun _ => rfl) (fun _ => rfl) hinv.slabInv.liveSep,
              ?_, hinv.slabInv.freeSep, hinv.slabInv.freeCrossSep, hinv.slabInv.freeValid, ?_⟩
      · intro y hy
        rcases (updateBlockById_mem_iff hinv.slabInv.liveSep).mp hy with
          ⟨hm, _⟩ | ⟨b, hb, _, rfl⟩
        · exact hinv.slabInv.liveValid y hm
        · exact hinv.slabInv.liveValid b hb
      · intro k f hf l hl
        rcases (updateBlockById_mem_iff hinv.slabInv.liveSep).mp hl with
          ⟨hm, _⟩ | ⟨b, hb, _, rfl⟩
        · exact hinv.slabInv.freeLiveDisjoint k f hf l hm
        · exact hinv.slabInv.freeLiveDisjoint k f hf b hb
    · intro b hb
      rcases (updateBlockById_mem_iff hinv.slabInv.liveSep).mp hb with
        ⟨hm, _⟩ | ⟨b0, hb0, _, rfl⟩
      · exact hinv.rcBal.rcExact b hm
      · exact hinv.rcBal.rcExact b0 hb0
    · intro p hp
      have ⟨b, hb, hbid⟩ := hinv.rcBal.noDangling p hp
      by_cases heq : b.id = id
      · refine ⟨{ b with payload := newPayload }, ?_, hbid⟩
        exact (updateBlockById_mem_iff hinv.slabInv.liveSep).mpr
          (Or.inr ⟨b, hb, heq, rfl⟩)
      · refine ⟨b, ?_, hbid⟩
        exact (updateBlockById_mem_iff hinv.slabInv.liveSep).mpr
          (Or.inl ⟨hb, heq⟩)

theorem updatePure_preserves_inv {s : PerceusState} (hinv : PerceusInv s)
    (x : Nat) (newPayload : List Int) :
    PerceusInv (updatePure s x newPayload) := by
  unfold updatePure
  cases lookupEnv s.env x with
  | none => exact hinv
  | some id =>
    dsimp only
    cases findBlockById id s.slab.live with
    | none => exact hinv
    | some b => exact perceusAlloc_preserves_inv hinv x b.sizeClass b.kind newPayload

theorem updatePerceus_preserves_inv {s : PerceusState} (hinv : PerceusInv s)
    (x : Nat) (newPayload : List Int) :
    PerceusInv (updatePerceus s x newPayload) := by
  unfold updatePerceus
  cases lookupEnv s.env x with
  | none => exact hinv
  | some id =>
    dsimp only
    cases findBlockById id s.slab.live with
    | none => exact hinv
    | some b =>
      dsimp only
      split
      · exact updateInPlace_preserves_inv hinv x newPayload
      · exact updatePure_preserves_inv hinv x newPayload

/-- Observable value of any variable `y ≠ x` after `perceusDrop s x`. -/
theorem obsVar_perceusDrop_ne {s : PerceusState} (hinv : PerceusInv s)
    {x y : Nat} (hne : y ≠ x) :
    obsVar (perceusDrop s x) y = obsVar s y := by
  unfold perceusDrop obsVar
  cases hx : lookupEnv s.env x with
  | none => rfl
  | some id =>
    dsimp only
    rw [lookupEnv_removeEnv_ne hne]
    cases hy : lookupEnv s.env y with
    | none => rfl
    | some idy =>
      dsimp only
      unfold decRcOrFree
      cases hf : findBlockById id s.slab.live with
      | none => rfl
      | some b0 =>
        dsimp only
        have ⟨hb0_mem, hb0_id⟩ := findBlockById_some_mem hf
        by_cases hle : b0.rc ≤ 1
        · simp only [hle, ↓reduceIte]
          have hne_id : idy ≠ id := by
            intro heq
            subst heq
            have hge2 := refCount_ge_two_of_two_bindings hinv.nodup hne.symm hx hy
            have hrc0 := hinv.rcBal.rcExact b0 hb0_mem
            rw [hb0_id] at hrc0
            omega
          simp only [slabFree, hf]
          rw [findBlockById_removeBlockById_ne hinv.slabInv.liveSep hne_id]
        · simp only [hle, ↓reduceIte]
          by_cases heq : idy = id
          · subst heq
            rw [findBlockById_updateBlockById_eq (fun blk => { blk with rc := blk.rc - 1 })
                  (fun _ => rfl) hf, hf]
          · rw [findBlockById_updateBlockById_ne (fun blk => { blk with rc := blk.rc - 1 })
                  (fun _ => rfl) heq]

/-- Observable value of `x` after `perceusAlloc s x k kind payload`. -/
theorem obsVar_perceusAlloc_eq {s : PerceusState} (hinv : PerceusInv s)
    (x k : Nat) (kind : ObjKind) (payload : List Int) :
    obsVar (perceusAlloc s x k kind payload) x = some (kind, payload) := by
  unfold perceusAlloc obsVar
  dsimp only
  let s0 := perceusDrop s x
  have hinv0 := perceusDrop_preserves_inv hinv x
  have hProps := slabAlloc_block_props hinv0.slabInv k kind payload
  let res := slabAlloc s0.slab k kind payload
  have hres_live : res.1.live = res.2 :: s0.slab.live := by
    simp only [res, slabAlloc]
    cases s0.slab.freeLists k <;> rfl
  change (match lookupEnv ((x, res.2.id) :: s0.env) x with
    | none => none
    | some id => match findBlockById id res.1.live with
      | none => none
      | some b => some (b.kind, b.payload)) = some (kind, payload)
  rw [hres_live]
  simp only [lookupEnv, beq_self_eq_true, ↓reduceIte, findBlockById]
  exact congrArg some (Prod.ext hProps.2.2.1 hProps.2.2.2.1)

/-- Observable value of `y ≠ x` is preserved by `perceusAlloc s x k kind payload`. -/
theorem obsVar_perceusAlloc_ne {s : PerceusState} (hinv : PerceusInv s)
    {x y : Nat} (k : Nat) (kind : ObjKind) (payload : List Int) (hne : y ≠ x) :
    obsVar (perceusAlloc s x k kind payload) y = obsVar s y := by
  rw [← obsVar_perceusDrop_ne hinv hne]
  unfold perceusAlloc obsVar
  dsimp only
  let s0 := perceusDrop s x
  have hinv0 := perceusDrop_preserves_inv hinv x
  have hAllocInv := slabAlloc_preserves_inv hinv0.slabInv k kind payload
  let res := slabAlloc s0.slab k kind payload
  have hres_live : res.1.live = res.2 :: s0.slab.live := by
    simp only [res, slabAlloc]
    cases s0.slab.freeLists k <;> rfl
  have hbeq : (x == y) = false := beq_false_of_ne hne.symm
  change (match lookupEnv ((x, res.2.id) :: s0.env) y with
    | none => none
    | some id => match findBlockById id res.1.live with
      | none => none
      | some b => some (b.kind, b.payload)) =
    (match lookupEnv s0.env y with
    | none => none
    | some id => match findBlockById id s0.slab.live with
      | none => none
      | some b => some (b.kind, b.payload))
  simp only [lookupEnv, hbeq, Bool.false_eq_true, ↓reduceIte]
  cases hy : lookupEnv s0.env y with
  | none => rfl
  | some idy =>
    dsimp only
    have ⟨b, hb, hbid⟩ := hinv0.rcBal.noDangling (y, idy) (lookupEnv_some_mem hy)
    have hsep := hAllocInv.liveSep
    rw [hres_live] at hsep
    have hne_id : res.2.id ≠ idy := by
      have := (hsep.1 b hb).2
      omega
    have hbeq_id : (res.2.id == idy) = false := beq_false_of_ne hne_id
    rw [hres_live]
    simp only [findBlockById, hbeq_id, Bool.false_eq_true, ↓reduceIte]

/--
  **Core Perceus `rc == 1` In-Place Reuse Observational Equivalence Theorem**:
  When `x` points to a unique block (`b.rc = 1`), overwriting `b` in place via
  `updateInPlace` is 100% observationally equivalent to `updatePure` (allocate + copy + drop).
-/
theorem perceus_inPlace_obsEquiv_pure {s : PerceusState} (hinv : PerceusInv s)
    {x id : Nat} {b : Block} (newPayload : List Int)
    (hx : lookupEnv s.env x = some id)
    (hb : findBlockById id s.slab.live = some b)
    (hrc : b.rc = 1) :
    ObsEquiv (updateInPlace s x newPayload) (updatePure s x newPayload) := by
  intro y
  by_cases hyx : y = x
  · subst hyx
    have hlhs : obsVar (updateInPlace s y newPayload) y = some (b.kind, newPayload) := by
      unfold updateInPlace obsVar
      rw [hx]
      dsimp only
      rw [hx]
      dsimp only
      rw [findBlockById_updateBlockById_eq (fun blk => { blk with payload := newPayload })
            (fun _ => rfl) hb]
    have hrhs : obsVar (updatePure s y newPayload) y = some (b.kind, newPayload) := by
      unfold updatePure
      rw [hx]
      dsimp only
      rw [hb]
      exact obsVar_perceusAlloc_eq hinv y b.sizeClass b.kind newPayload
    rw [hlhs, hrhs]
  · have hno_alias : lookupEnv s.env y ≠ some id :=
      perceus_rc1_unique_owner hinv hx hb hrc y hyx
    have hlhs : obsVar (updateInPlace s x newPayload) y = obsVar s y := by
      unfold updateInPlace obsVar
      rw [hx]
      dsimp only
      cases hy : lookupEnv s.env y with
      | none => rfl
      | some idy =>
        dsimp only
        have hne_id : idy ≠ id := fun heq => hno_alias (by rw [hy, heq])
        rw [findBlockById_updateBlockById_ne (fun blk => { blk with payload := newPayload })
              (fun _ => rfl) hne_id]
    have hrhs : obsVar (updatePure s x newPayload) y = obsVar s y := by
      unfold updatePure
      rw [hx]
      dsimp only
      rw [hb]
      exact obsVar_perceusAlloc_ne hinv b.sizeClass b.kind newPayload hyx
    rw [hlhs, hrhs]

/-- Specialized Theorem: Perceus `rc == 1` in-place box overwrite preserves observational equivalence. -/
theorem perceus_box_inPlace_obsEquiv {s : PerceusState} (hinv : PerceusInv s)
    {x id : Nat} {b : Block} (val : Int)
    (hx : lookupEnv s.env x = some id)
    (hb : findBlockById id s.slab.live = some b)
    (hrc : b.rc = 1) :
    ObsEquiv (boxUpdateInPlace s x val) (boxUpdatePure s x val) :=
  perceus_inPlace_obsEquiv_pure hinv [val] hx hb hrc

/-- Specialized Theorem: Perceus `rc == 1` in-place array set preserves observational equivalence. -/
theorem perceus_arr_set_inPlace_obsEquiv {s : PerceusState} (hinv : PerceusInv s)
    {x id : Nat} {b : Block} (idx : Nat) (val : Int)
    (hx : lookupEnv s.env x = some id)
    (hb : findBlockById id s.slab.live = some b)
    (hrc : b.rc = 1) :
    ObsEquiv (arrSetInPlace s x idx val) (arrSetPure s x idx val) := by
  unfold arrSetInPlace arrSetPure
  rw [hx]
  dsimp only
  rw [hb]
  exact perceus_inPlace_obsEquiv_pure hinv (listSetInt b.payload idx val) hx hb hrc

/-- Full Perceus dispatch (`updatePerceus`) is ALWAYS observationally equivalent to `updatePure`. -/
theorem perceus_update_obsEquiv_pure {s : PerceusState} (hinv : PerceusInv s)
    (x : Nat) (newPayload : List Int) :
    ObsEquiv (updatePerceus s x newPayload) (updatePure s x newPayload) := by
  unfold updatePerceus
  cases hx : lookupEnv s.env x with
  | none =>
    dsimp only
    unfold updatePure
    rw [hx]
    exact obsEquiv_refl s
  | some id =>
    dsimp only
    cases hb : findBlockById id s.slab.live with
    | none =>
      dsimp only
      unfold updatePure
      rw [hx]
      dsimp only
      rw [hb]
      exact obsEquiv_refl s
    | some b =>
      dsimp only
      by_cases hrc1 : (b.rc == 1) = true
      · simp only [hrc1]
        exact perceus_inPlace_obsEquiv_pure hinv newPayload hx hb (eq_of_beq hrc1)
      · simp only [hrc1]
        exact obsEquiv_refl _

/-- Full Perceus array element set (`arrSetPerceus`) is ALWAYS observationally equivalent to `arrSetPure`. -/
theorem perceus_arr_set_obsEquiv_pure {s : PerceusState} (hinv : PerceusInv s)
    (x idx : Nat) (val : Int) :
    ObsEquiv (arrSetPerceus s x idx val) (arrSetPure s x idx val) := by
  unfold arrSetPerceus arrSetPure
  cases hx : lookupEnv s.env x with
  | none => exact obsEquiv_refl s
  | some id =>
    dsimp only
    cases hb : findBlockById id s.slab.live with
    | none => exact obsEquiv_refl s
    | some b => exact perceus_update_obsEquiv_pure hinv x (listSetInt b.payload idx val)

/-! ### Zero-Leak Conservation & Scope-Exit Theorems -/

/-- Exact accounting helper: sum of `refCount env b.id` over a `PairwiseSep` list of blocks
    containing all IDs referenced by `env` equals `env.length`. -/
def sumRefCountOver (env : Env) : List Block → Nat
  | [] => 0
  | b :: bs => refCount env b.id + sumRefCountOver env bs

theorem sumRefCountOver_cons_env (p : Nat × Nat) (env : Env) (bs : List Block)
    (hp : PairwiseSep bs) (hmem : ∃ b ∈ bs, b.id = p.2) :
    sumRefCountOver (p :: env) bs = 1 + sumRefCountOver env bs := by
  induction bs with
  | nil =>
    rcases hmem with ⟨_, hb, _⟩
    cases hb
  | cons b bs ih =>
    rcases hp with ⟨hb_sep, hbs_sep⟩
    simp only [sumRefCountOver, refCount]
    by_cases heq : p.2 = b.id
    · have hbeq : (p.2 == b.id) = true := beq_iff_eq.mpr heq
      have hzero : ∀ b' ∈ bs, (p.2 == b'.id) = false := by
        intro b' hb'
        have hne := (hb_sep b' hb').2
        exact beq_false_of_ne (by omega)
      have hrest : sumRefCountOver (p :: env) bs = sumRefCountOver env bs := by
        clear ih hmem hbeq hb_sep
        induction bs with
        | nil => rfl
        | cons x xs ihx =>
          simp only [sumRefCountOver, refCount]
          have hx0 : (p.2 == x.id) = false := hzero x List.mem_cons_self
          simp only [hx0, Bool.false_eq_true, ↓reduceIte]
          have hsub := ihx hbs_sep.2 (fun y hy => hzero y (List.mem_cons_of_mem x hy))
          omega
      simp only [hbeq, ↓reduceIte, hrest]
      omega
    · have hbeq : (p.2 == b.id) = false := beq_false_of_ne heq
      have hmem' : ∃ b' ∈ bs, b'.id = p.2 := by
        rcases hmem with ⟨b', hb', hbid⟩
        rcases List.mem_cons.mp hb' with rfl | hb''
        · exact absurd hbid.symm heq
        · exact ⟨b', hb'', hbid⟩
      have hsub := ih hbs_sep hmem'
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      omega

theorem sumRefCountOver_nil_env (bs : List Block) :
    sumRefCountOver [] bs = 0 := by
  induction bs with
  | nil => rfl
  | cons _ bs ih => simp [sumRefCountOver, refCount, ih]

theorem sumRefCountOver_eq_env_length {env : Env} {bs : List Block}
    (hp : PairwiseSep bs) (hnd : ∀ p ∈ env, ∃ b ∈ bs, b.id = p.2) :
    sumRefCountOver env bs = env.length := by
  induction env with
  | nil => exact sumRefCountOver_nil_env bs
  | cons p rest ih =>
    rw [sumRefCountOver_cons_env p rest bs hp (hnd p List.mem_cons_self)]
    rw [ih (fun q hq => hnd q (List.mem_cons_of_mem p hq))]
    simp [Nat.add_comm]

theorem sumRc_eq_sumRefCountOver {env : Env} {bs : List Block}
    (h : ∀ b ∈ bs, b.rc = refCount env b.id) :
    sumRc bs = sumRefCountOver env bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [sumRc, sumRefCountOver]
    rw [h b List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem b hx))]

/--
  **Zero-Leak RC Conservation Theorem**:
  Under `PerceusInv s`, the sum of reference counts across all live blocks equals
  the exact number of root bindings `s.env.length`, and every live block has `rc ≥ 1`
  (so `s.slab.live.length ≤ s.env.length`: zero unreachable/leaked live blocks!).
-/
theorem perceusInv_sumRc_eq_env_len {s : PerceusState} (hinv : PerceusInv s) :
    sumRc s.slab.live = s.env.length := by
  rw [sumRc_eq_sumRefCountOver hinv.rcBal.rcExact]
  exact sumRefCountOver_eq_env_length hinv.slabInv.liveSep hinv.rcBal.noDangling

theorem length_le_sumRc {bs : List Block} (hpos : ∀ b ∈ bs, 1 ≤ b.rc) :
    bs.length ≤ sumRc bs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    simp only [List.length_cons, sumRc]
    have h1 := hpos b List.mem_cons_self
    have h2 := ih (fun x hx => hpos x (List.mem_cons_of_mem b hx))
    omega

/-- **Zero-Leak Scope-Exit Theorem**: when all roots are dropped (`s.env = []`), zero live blocks remain! -/
theorem perceusInv_empty_env_zero_live {s : PerceusState} (hinv : PerceusInv s)
    (hempty : s.env = []) :
    s.slab.live = [] := by
  have hsum := perceusInv_sumRc_eq_env_len hinv
  rw [hempty] at hsum
  have hlen : s.slab.live.length ≤ sumRc s.slab.live :=
    length_le_sumRc (fun b hb => (hinv.slabInv.liveValid b hb).1)
  have hzero : s.slab.live.length = 0 := by simp at hsum; omega
  exact List.eq_nil_of_length_eq_zero hzero

/-- Drop all root variables listed in `xs` from `s`. -/
def dropAllRootsAux : List Nat → PerceusState → PerceusState
  | [], s => s
  | x :: xs, s => dropAllRootsAux xs (perceusDrop s x)

/-- Drop every root variable currently bound in `s.env`. -/
def dropAllRoots (s : PerceusState) : PerceusState :=
  dropAllRootsAux (s.env.map Prod.fst) s

theorem dropAllRootsAux_preserves_inv (xs : List Nat) {s : PerceusState} (hinv : PerceusInv s) :
    PerceusInv (dropAllRootsAux xs s) := by
  induction xs generalizing s with
  | nil => exact hinv
  | cons x xs ih => exact ih (perceusDrop_preserves_inv hinv x)

theorem dropAllRootsAux_removes_all (xs : List Nat) {s : PerceusState} (hinv : PerceusInv s)
    (hcov : ∀ p ∈ s.env, p.1 ∈ xs) :
    (dropAllRootsAux xs s).env = [] := by
  induction xs generalizing s with
  | nil =>
    simp only [dropAllRootsAux]
    cases h_env : s.env with
    | nil => rfl
    | cons p _ =>
      have := hcov p (by rw [h_env]; exact List.mem_cons_self)
      cases this
  | cons x xs ih =>
    apply ih (perceusDrop_preserves_inv hinv x)
    intro p hp
    unfold perceusDrop at hp
    cases hx : lookupEnv s.env x with
    | none =>
      rw [hx] at hp
      have hmem := hcov p hp
      rcases List.mem_cons.mp hmem with hpx | hpxs
      · exact absurd hpx (lookupEnv_none_iff.mp hx p hp)
      · exact hpxs
    | some _ =>
      rw [hx] at hp
      dsimp only at hp
      have hp_orig := mem_removeEnv_imp hp
      have hp_ne : p.1 ≠ x := removeEnv_ne_var hinv.nodup hp
      have hmem := hcov p hp_orig
      rcases List.mem_cons.mp hmem with hpx | hpxs
      · exact absurd hpx hp_ne
      · exact hpxs

/-- **Automatic Scope-Exit Zero-Leak Theorem**: dropping all roots from ANY valid state
    leaves zero live blocks while preserving `SlabSegregationInv`. -/
theorem dropAllRoots_zero_leak {s : PerceusState} (hinv : PerceusInv s) :
    PerceusInv (dropAllRoots s) ∧ (dropAllRoots s).slab.live = [] := by
  have hinv' : PerceusInv (dropAllRoots s) := dropAllRootsAux_preserves_inv _ hinv
  have hempty : (dropAllRoots s).env = [] := by
    apply dropAllRootsAux_removes_all _ hinv
    intro p hp
    exact List.mem_map_of_mem hp
  exact ⟨hinv', perceusInv_empty_env_zero_live hinv' hempty⟩

/-! ### Bounded Peak Memory Theorems -/

/-- Single `updateInPlace` leaves both `bumpPtr` and `sumBlockBytes s.slab.live` invariant. -/
theorem updateInPlace_constant_memory (s : PerceusState) (x : Nat) (newPayload : List Int) :
    (updateInPlace s x newPayload).slab.bumpPtr = s.slab.bumpPtr ∧
    sumBlockBytes (updateInPlace s x newPayload).slab.live = sumBlockBytes s.slab.live := by
  unfold updateInPlace
  cases lookupEnv s.env x with
  | none => exact ⟨rfl, rfl⟩
  | some id =>
    dsimp only
    exact ⟨rfl, sumBlockBytes_updateBlockById (fun b => { b with payload := newPayload })
                  (fun _ => rfl) s.slab.live⟩

/-- Iterate `n` consecutive `rc == 1` in-place updates on variable `x` with payloads `f 0, ..., f (n-1)`. -/
def iterUpdateInPlace (s : PerceusState) (x : Nat) (f : Nat → List Int) : Nat → PerceusState
  | 0 => s
  | n + 1 => updateInPlace (iterUpdateInPlace s x f n) x (f n)

/-- Iterate `n` consecutive pure updates on variable `x` with payloads `f 0, ..., f (n-1)`. -/
def iterUpdatePure (s : PerceusState) (x : Nat) (f : Nat → List Int) : Nat → PerceusState
  | 0 => s
  | n + 1 => updatePure (iterUpdatePure s x f n) x (f n)

/--
  **Constant Peak Memory for `n` Perceus `rc == 1` In-Place Updates**:
  Iterating `n` in-place updates preserves `PerceusInv`, keeps `bumpPtr` strictly CONSTANT
  (`= s.slab.bumpPtr`, zero linear memory growth for any `n`), and keeps `liveBytes` constant.
-/
theorem updateInPlace_iter_constant_peak {s : PerceusState} (hinv : PerceusInv s)
    (x : Nat) (f : Nat → List Int) (n : Nat) :
    PerceusInv (iterUpdateInPlace s x f n) ∧
    (iterUpdateInPlace s x f n).slab.bumpPtr = s.slab.bumpPtr ∧
    sumBlockBytes (iterUpdateInPlace s x f n).slab.live = sumBlockBytes s.slab.live := by
  induction n with
  | zero => exact ⟨hinv, rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨hinv_n, hbump_n, hbytes_n⟩
    have hstep := updateInPlace_constant_memory (iterUpdateInPlace s x f n) x (f n)
    refine ⟨updateInPlace_preserves_inv hinv_n x (f n),
            hstep.1.trans hbump_n,
            hstep.2.trans hbytes_n⟩

/-- `updateInPlace` preserves `x`'s binding and `rc = 1` status across iterations. -/
theorem updateInPlace_preserves_unique_binding {s : PerceusState}
    {x id : Nat} {b : Block} (newPayload : List Int)
    (hx : lookupEnv s.env x = some id)
    (hb : findBlockById id s.slab.live = some b)
    (hrc : b.rc = 1) :
    lookupEnv (updateInPlace s x newPayload).env x = some id ∧
    findBlockById id (updateInPlace s x newPayload).slab.live = some { b with payload := newPayload } ∧
    ({ b with payload := newPayload } : Block).rc = 1 := by
  unfold updateInPlace
  rw [hx]
  dsimp only
  refine ⟨hx, ?_, hrc⟩
  exact findBlockById_updateBlockById_eq (fun blk => { blk with payload := newPayload }) (fun _ => rfl) hb

/-- `ObsEquiv` is preserved by `updatePure` on two valid states that agree on `x`'s kind/value. -/
theorem updatePure_preserves_obsEquiv {s₁ s₂ : PerceusState}
    (hinv₁ : PerceusInv s₁) (hinv₂ : PerceusInv s₂)
    (heq : ObsEquiv s₁ s₂) (x : Nat) (newPayload : List Int) :
    ObsEquiv (updatePure s₁ x newPayload) (updatePure s₂ x newPayload) := by
  intro y
  have hobsx := heq x
  unfold obsVar at hobsx
  unfold updatePure
  cases hx₁ : lookupEnv s₁.env x with
  | none =>
    rw [hx₁] at hobsx
    cases hx₂ : lookupEnv s₂.env x with
    | none => exact heq y
    | some id₂ =>
      rw [hx₂] at hobsx
      dsimp only at hobsx
      have ⟨b₂, hb₂, hbid₂⟩ := hinv₂.rcBal.noDangling (x, id₂) (lookupEnv_some_mem hx₂)
      have hf₂ := findBlockById_of_mem hinv₂.slabInv.liveSep hb₂
      rw [hbid₂] at hf₂
      rw [hf₂] at hobsx
      cases hobsx
  | some id₁ =>
    rw [hx₁] at hobsx
    dsimp only at hobsx
    have ⟨b₁, hb₁, hbid₁⟩ := hinv₁.rcBal.noDangling (x, id₁) (lookupEnv_some_mem hx₁)
    have hf₁ := findBlockById_of_mem hinv₁.slabInv.liveSep hb₁
    rw [hbid₁] at hf₁
    rw [hf₁] at hobsx
    cases hx₂ : lookupEnv s₂.env x with
    | none =>
      rw [hx₂] at hobsx
      cases hobsx
    | some id₂ =>
      rw [hx₂] at hobsx
      dsimp only at hobsx
      have ⟨b₂, hb₂, hbid₂⟩ := hinv₂.rcBal.noDangling (x, id₂) (lookupEnv_some_mem hx₂)
      have hf₂ := findBlockById_of_mem hinv₂.slabInv.liveSep hb₂
      rw [hbid₂] at hf₂
      rw [hf₂] at hobsx
      dsimp only
      rw [hf₁, hf₂]
      dsimp only
      injection hobsx with hpair
      have hkind : b₁.kind = b₂.kind := congrArg Prod.fst hpair
      by_cases hyx : y = x
      · subst hyx
        rw [obsVar_perceusAlloc_eq hinv₁ y b₁.sizeClass b₁.kind newPayload,
            obsVar_perceusAlloc_eq hinv₂ y b₂.sizeClass b₂.kind newPayload, hkind]
      · rw [obsVar_perceusAlloc_ne hinv₁ b₁.sizeClass b₁.kind newPayload hyx,
            obsVar_perceusAlloc_ne hinv₂ b₂.sizeClass b₂.kind newPayload hyx]
        exact heq y

/--
  **Multi-Step `rc == 1` In-Place Loop Observational Equivalence & Constant Peak Memory**:
  For ANY `n : Nat`, iterating `n` consecutive `rc == 1` in-place overwrites on a unique
  array/box `x` is 100% observationally equivalent to `n` pure functional updates,
  preserves `PerceusInv`, and keeps `bumpPtr` and `liveBytes` strictly constant!
-/
theorem iterUpdateInPlace_obsEquiv_iterUpdatePure {s : PerceusState} (hinv : PerceusInv s)
    {x id : Nat} {b : Block} (f : Nat → List Int)
    (hx : lookupEnv s.env x = some id)
    (hb : findBlockById id s.slab.live = some b)
    (hrc : b.rc = 1) (n : Nat) :
    ObsEquiv (iterUpdateInPlace s x f n) (iterUpdatePure s x f n) ∧
    (iterUpdateInPlace s x f n).slab.bumpPtr = s.slab.bumpPtr := by
  suffices h : ∀ m,
      PerceusInv (iterUpdateInPlace s x f m) ∧
      PerceusInv (iterUpdatePure s x f m) ∧
      ObsEquiv (iterUpdateInPlace s x f m) (iterUpdatePure s x f m) ∧
      (iterUpdateInPlace s x f m).slab.bumpPtr = s.slab.bumpPtr ∧
      lookupEnv (iterUpdateInPlace s x f m).env x = some id ∧
      ∃ bm, findBlockById id (iterUpdateInPlace s x f m).slab.live = some bm ∧ bm.rc = 1 by
    have ⟨_, _, hobs, hbump, _, _⟩ := h n
    exact ⟨hobs, hbump⟩
  intro m
  induction m with
  | zero =>
    exact ⟨hinv, hinv, obsEquiv_refl s, rfl, hx, ⟨b, hb, hrc⟩⟩
  | succ m ih =>
    rcases ih with ⟨hinvI, hinvP, hobs, hbump, hxm, ⟨bm, hbm, hrcm⟩⟩
    let sI := iterUpdateInPlace s x f m
    let sP := iterUpdatePure s x f m
    have hstepObs1 : ObsEquiv (updateInPlace sI x (f m)) (updatePure sI x (f m)) :=
      perceus_inPlace_obsEquiv_pure hinvI (f m) hxm hbm hrcm
    have hstepObs2 : ObsEquiv (updatePure sI x (f m)) (updatePure sP x (f m)) :=
      updatePure_preserves_obsEquiv hinvI hinvP hobs x (f m)
    have hstepMem := updateInPlace_constant_memory sI x (f m)
    have hstepUniq := updateInPlace_preserves_unique_binding (f m) hxm hbm hrcm
    refine ⟨updateInPlace_preserves_inv hinvI x (f m),
            updatePure_preserves_inv hinvP x (f m),
            obsEquiv_trans hstepObs1 hstepObs2,
            hstepMem.1.trans hbump,
            hstepUniq.1,
            ⟨{ bm with payload := f m }, hstepUniq.2.1, hstepUniq.2.2⟩⟩

/--
  One slab alloc-then-drop cycle on variable `x` and size class `k`:
  allocates a block of class `k` into `x`, then immediately drops `x` (returning the block
  to `freeLists k`).
-/
def slabAllocDropCycle (s : PerceusState) (x k : Nat) (kind : ObjKind) (payload : List Int) :
    PerceusState :=
  perceusDrop (perceusAlloc s x k kind payload) x

/-- Iterate `n` slab alloc-then-drop cycles on size class `k`. -/
def iterSlabCycle (s : PerceusState) (x k : Nat) (kind : ObjKind) (f : Nat → List Int) :
    Nat → PerceusState
  | 0 => s
  | n + 1 => slabAllocDropCycle (iterSlabCycle s x k kind f n) x k kind (f n)

/-- After one `slabAllocDropCycle`, `freeLists k` is non-empty! -/
theorem slabAllocDropCycle_populates_freelist {s : PerceusState} (hinv : PerceusInv s)
    (x k : Nat) (kind : ObjKind) (payload : List Int) :
    ∃ b rest, (slabAllocDropCycle s x k kind payload).slab.freeLists k = b :: rest := by
  unfold slabAllocDropCycle perceusDrop perceusAlloc
  dsimp only
  let s0 := perceusDrop s x
  have hinv0 := perceusDrop_preserves_inv hinv x
  have hProps := slabAlloc_block_props hinv0.slabInv k kind payload
  let res := slabAlloc s0.slab k kind payload
  have hres_live : res.1.live = res.2 :: s0.slab.live := by
    simp only [res, slabAlloc]
    cases s0.slab.freeLists k <;> rfl
  have hlook : lookupEnv ((x, res.2.id) :: s0.env) x = some res.2.id := by
    simp [lookupEnv]
  have hfind : findBlockById res.2.id res.1.live = some res.2 := by
    rw [hres_live]; simp [findBlockById]
  have hrc1 : res.2.rc ≤ 1 := Nat.le_of_eq hProps.2.1
  have hsc : res.2.sizeClass = k := hProps.2.2.2.2.1
  have hstep : (decRcOrFree res.1 res.2.id).freeLists k = { res.2 with rc := 0 } :: res.1.freeLists k := by
    unfold decRcOrFree
    rw [hfind]
    simp only [hrc1, ↓reduceIte, slabFree, hfind, hsc, setFreeList_eq]
  refine ⟨{ res.2 with rc := 0 }, res.1.freeLists k, ?_⟩
  change (match lookupEnv ((x, res.2.id) :: s0.env) x with
    | none => ({ slab := res.1, env := (x, res.2.id) :: s0.env } : PerceusState)
    | some id => ({ slab := decRcOrFree res.1 id, env := removeEnv ((x, res.2.id) :: s0.env) x } : PerceusState)).slab.freeLists k = _
  rw [hlook]
  exact hstep

/-- When `x` is not bound in `s.env` and `freeLists k` is non-empty, `slabAllocDropCycle`
    adds ZERO bytes to `bumpPtr`! -/
theorem slabAllocDropCycle_zero_bump_when_freelist_nonempty {s : PerceusState}
    {x k : Nat} {kind : ObjKind} {payload : List Int} {b : Block} {rest : List Block}
    (hx : lookupEnv s.env x = none)
    (hfl : s.slab.freeLists k = b :: rest) :
    (slabAllocDropCycle s x k kind payload).slab.bumpPtr = s.slab.bumpPtr := by
  unfold slabAllocDropCycle perceusDrop perceusAlloc
  dsimp only
  rw [perceusDrop_eq_of_none hx]
  have hfast := slabAlloc_fast_path_zero_bump (kind := kind) (payload := payload) hfl
  simp only [lookupEnv, beq_self_eq_true, ↓reduceIte]
  rw [decRcOrFree_preserves_bumpPtr]
  exact hfast

/-- After any `slabAllocDropCycle`, `x` is unbound in `env`. -/
theorem slabAllocDropCycle_unbinds_x {s : PerceusState} (hinv : PerceusInv s)
    (x k : Nat) (kind : ObjKind) (payload : List Int) :
    lookupEnv (slabAllocDropCycle s x k kind payload).env x = none := by
  have hinv_alloc := perceusAlloc_preserves_inv hinv x k kind payload
  unfold slabAllocDropCycle perceusDrop
  have hx : lookupEnv (perceusAlloc s x k kind payload).env x =
      some (slabAlloc (perceusDrop s x).slab k kind payload).2.id := by
    simp [perceusAlloc, lookupEnv]
  rw [hx]
  exact lookupEnv_removeEnv_eq hinv_alloc.nodup x

/--
  **Slab Free-List Bounded Peak Memory Theorem**:
  Starting from any valid state where `x` is unbound, `n` consecutive alloc-then-drop cycles
  of size class `k` grow `bumpPtr` by AT MOST `classSize k = 2^(k+4)` bytes total —
  completely independent of `n`!
-/
theorem slabCycle_bounded_peak {s : PerceusState} (hinv : PerceusInv s)
    (x k : Nat) (kind : ObjKind) (f : Nat → List Int)
    (hx : lookupEnv s.env x = none) (n : Nat) :
    PerceusInv (iterSlabCycle s x k kind f n) ∧
    (iterSlabCycle s x k kind f n).slab.bumpPtr ≤ s.slab.bumpPtr + classSize k := by
  cases n with
  | zero =>
    exact ⟨hinv, Nat.le_add_right _ _⟩
  | succ m =>
    suffices h : ∀ t,
        PerceusInv (iterSlabCycle s x k kind f (t + 1)) ∧
        (iterSlabCycle s x k kind f (t + 1)).slab.bumpPtr ≤ s.slab.bumpPtr + classSize k ∧
        lookupEnv (iterSlabCycle s x k kind f (t + 1)).env x = none ∧
        ∃ b rest, (iterSlabCycle s x k kind f (t + 1)).slab.freeLists k = b :: rest by
      have ⟨h1, h2, _, _⟩ := h m
      exact ⟨h1, h2⟩
    intro t
    induction t with
    | zero =>
      simp only [iterSlabCycle]
      have hinv1 : PerceusInv (slabAllocDropCycle s x k kind (f 0)) :=
        perceusDrop_preserves_inv (perceusAlloc_preserves_inv hinv x k kind (f 0)) x
      have hbump1 : (slabAllocDropCycle s x k kind (f 0)).slab.bumpPtr ≤
          s.slab.bumpPtr + classSize k := by
        cases hfl : s.slab.freeLists k with
        | nil =>
          unfold slabAllocDropCycle perceusDrop perceusAlloc
          dsimp only
          rw [perceusDrop_eq_of_none hx]
          simp only [lookupEnv, beq_self_eq_true, ↓reduceIte]
          rw [decRcOrFree_preserves_bumpPtr, slabAlloc_slow_path_bump hfl]
          exact Nat.le_refl _
        | cons b rest =>
          rw [slabAllocDropCycle_zero_bump_when_freelist_nonempty hx hfl]
          exact Nat.le_add_right _ _
      exact ⟨hinv1, hbump1, slabAllocDropCycle_unbinds_x hinv x k kind (f 0),
             slabAllocDropCycle_populates_freelist hinv x k kind (f 0)⟩
    | succ t ih =>
      rcases ih with ⟨hinv_t, hbump_t, hx_t, ⟨b, rest, hfl_t⟩⟩
      let st := iterSlabCycle s x k kind f (t + 1)
      change PerceusInv (slabAllocDropCycle st x k kind (f (t + 1))) ∧
             (slabAllocDropCycle st x k kind (f (t + 1))).slab.bumpPtr ≤ s.slab.bumpPtr + classSize k ∧
             lookupEnv (slabAllocDropCycle st x k kind (f (t + 1))).env x = none ∧
             ∃ b' rest', (slabAllocDropCycle st x k kind (f (t + 1))).slab.freeLists k = b' :: rest'
      have hinv' := perceusDrop_preserves_inv
        (perceusAlloc_preserves_inv hinv_t x k kind (f (t + 1))) x
      have hbump' :
          (slabAllocDropCycle st x k kind (f (t + 1))).slab.bumpPtr = st.slab.bumpPtr :=
        slabAllocDropCycle_zero_bump_when_freelist_nonempty hx_t hfl_t
      have hbump_le : (slabAllocDropCycle st x k kind (f (t + 1))).slab.bumpPtr ≤
          s.slab.bumpPtr + classSize k := by
        rw [hbump']
        exact hbump_t
      refine ⟨hinv', hbump_le,
              slabAllocDropCycle_unbinds_x hinv_t x k kind (f (t + 1)),
              slabAllocDropCycle_populates_freelist hinv_t x k kind (f (t + 1))⟩

/-! ============================================================================
    Part 4: Multi-Step Operational Semantics (`PerceusOp`) & Master Theorems
    ============================================================================ -/

/-- Small-step Perceus + Wasm32 slab allocator instructions. -/
inductive PerceusOp where
  | alloc (x k : Nat) (kind : ObjKind) (payload : List Int)
  | dup (dst src : Nat)
  | drop (x : Nat)
  | reuseUpdate (x : Nat) (payload : List Int)
  | arrSet (x idx : Nat) (val : Int)
  deriving DecidableEq, Repr

/-- Execute a single `PerceusOp`. -/
def execOp (s : PerceusState) : PerceusOp → PerceusState
  | .alloc x k kind payload => perceusAlloc s x k kind payload
  | .dup dst src            => perceusDup s dst src
  | .drop x                 => perceusDrop s x
  | .reuseUpdate x payload  => updatePerceus s x payload
  | .arrSet x idx val       => arrSetPerceus s x idx val

/-- Execute a sequence of `PerceusOp`s left-to-right. -/
def execOps (s : PerceusState) : List PerceusOp → PerceusState
  | [] => s
  | op :: ops => execOps (execOp s op) ops

theorem execOp_preserves_inv {s : PerceusState} (hinv : PerceusInv s) (op : PerceusOp) :
    PerceusInv (execOp s op) := by
  cases op with
  | alloc x k kind payload => exact perceusAlloc_preserves_inv hinv x k kind payload
  | dup dst src            => exact perceusDup_preserves_inv hinv dst src
  | drop x                 => exact perceusDrop_preserves_inv hinv x
  | reuseUpdate x payload  => exact updatePerceus_preserves_inv hinv x payload
  | arrSet x idx val       =>
    simp only [execOp, arrSetPerceus]
    cases lookupEnv s.env x with
    | none => exact hinv
    | some id =>
      dsimp only
      cases findBlockById id s.slab.live with
      | none => exact hinv
      | some b => exact updatePerceus_preserves_inv hinv x (listSetInt b.payload idx val)

theorem execOps_preserves_inv {s : PerceusState} (hinv : PerceusInv s) (ops : List PerceusOp) :
    PerceusInv (execOps s ops) := by
  induction ops generalizing s with
  | nil => exact hinv
  | cons op ops ih => exact ih (execOp_preserves_inv hinv op)

/--
  **Master Theorem 1 — Wasm32 Slab Size-Class Segregation Soundness**:
  For any program `ops` executed from `emptyPerceusState`, every block in free list `k`
  has size `≥ 2^(k + 4)` and a strictly disjoint address range from every live allocation.
-/
theorem master_slab_segregation_sound (ops : List PerceusOp) :
    let s := execOps emptyPerceusState ops
    (∀ k b, b ∈ s.slab.freeLists k → b.range.size ≥ 2 ^ (k + 4)) ∧
    (∀ k f l, f ∈ s.slab.freeLists k → l ∈ s.slab.live → f.range.disjoint l.range) := by
  have hinv := execOps_preserves_inv emptyPerceusState_inv ops
  exact ⟨fun k b hb => segregation_freelist_size_ge_pow2 hinv.slabInv k b hb,
         fun k f l hf hl => segregation_freelist_disjoint_live hinv.slabInv k f l hf hl⟩

/--
  **Master Theorem 2 — Perceus `rc == 1` In-Place Reuse Soundness**:
  In any reachable state `s = execOps emptyPerceusState ops`, overwriting a unique (`rc = 1`)
  array or box in place preserves observational equivalence with pure functional copy-on-write,
  preserves all slab and RC invariants, leaves `bumpPtr` unchanged, and maintains zero leaks.
-/
theorem master_perceus_rc1_reuse_sound (ops : List PerceusOp)
    {x id : Nat} {b : Block} (newPayload : List Int)
    (hx : lookupEnv (execOps emptyPerceusState ops).env x = some id)
    (hb : findBlockById id (execOps emptyPerceusState ops).slab.live = some b)
    (hrc : b.rc = 1) :
    let s := execOps emptyPerceusState ops
    let s' := updateInPlace s x newPayload
    ObsEquiv s' (updatePure s x newPayload) ∧
    PerceusInv s' ∧
    s'.slab.bumpPtr = s.slab.bumpPtr ∧
    sumRc s'.slab.live = s'.env.length := by
  have hinv := execOps_preserves_inv emptyPerceusState_inv ops
  have hinv' := updateInPlace_preserves_inv hinv x newPayload
  have hmem := updateInPlace_constant_memory (execOps emptyPerceusState ops) x newPayload
  exact ⟨perceus_inPlace_obsEquiv_pure hinv newPayload hx hb hrc,
         hinv', hmem.1, perceusInv_sumRc_eq_env_len hinv'⟩

/--
  **Master Theorem 3 — Zero Leaks on Scope Exit**:
  If a program `ops` drops all root bindings before exit (`env = []`), then zero live blocks
  remain in the Wasm32 slab heap.
-/
theorem master_zero_leak_on_scope_exit (ops : List PerceusOp)
    (hempty : (execOps emptyPerceusState ops).env = []) :
    (execOps emptyPerceusState ops).slab.live = [] :=
  perceusInv_empty_env_zero_live (execOps_preserves_inv emptyPerceusState_inv ops) hempty

/--
  **Master Theorem 4 — Automatic Scope-Exit Zero-Leak Drain**:
  Dropping all remaining roots after any program `ops` always leaves zero live blocks
  while preserving `SlabSegregationInv`.
-/
theorem master_dropAllRoots_zero_leak (ops : List PerceusOp) :
    let s := dropAllRoots (execOps emptyPerceusState ops)
    PerceusInv s ∧ s.slab.live = [] :=
  dropAllRoots_zero_leak (execOps_preserves_inv emptyPerceusState_inv ops)

/--
  **Master Theorem 5 — Constant Peak Memory for `n`-Step `rc == 1` In-Place Loops**:
  In any reachable state, `n` consecutive in-place overwrites on a unique array/box incur
  zero `bumpPtr` growth and constant live bytes.
-/
theorem master_inPlace_loop_constant_peak_memory (ops : List PerceusOp)
    (x : Nat) (f : Nat → List Int) (n : Nat) :
    let s := execOps emptyPerceusState ops
    PerceusInv (iterUpdateInPlace s x f n) ∧
    (iterUpdateInPlace s x f n).slab.bumpPtr = s.slab.bumpPtr ∧
    sumBlockBytes (iterUpdateInPlace s x f n).slab.live = sumBlockBytes s.slab.live :=
  updateInPlace_iter_constant_peak (execOps_preserves_inv emptyPerceusState_inv ops) x f n

/--
  **Master Theorem 6 — Bounded Peak Memory for `n`-Step Slab Alloc/Free Cycles**:
  Starting from `emptyPerceusState`, `n` alloc-then-drop cycles of size class `k`
  never exceed `2^(k + 4)` bytes of linear memory (`bumpPtr ≤ 2^(k + 4)`).
-/
theorem master_slab_cycle_bounded_peak_memory (x k : Nat) (kind : ObjKind)
    (f : Nat → List Int) (n : Nat) :
    PerceusInv (iterSlabCycle emptyPerceusState x k kind f n) ∧
    (iterSlabCycle emptyPerceusState x k kind f n).slab.bumpPtr ≤ 2 ^ (k + 4) := by
  have h := slabCycle_bounded_peak emptyPerceusState_inv x k kind f rfl n
  simpa [emptyPerceusState, emptySlabState, classSize, SLAB_MIN_SHIFT] using h

/-! ============================================================================
    Part 5: Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
    ============================================================================ -/

/--
  **Negative Control 1**: Overwriting a shared (`rc = 2`) block in place is UNSOUND —
  it mutates the aliased variable `y = 1`, violating `ObsEquiv` with `updatePure`.
-/
theorem neg_inPlace_overwrite_when_rc_gt_1_unsound :
    let s0 := execOps emptyPerceusState
      [ .alloc 0 1 .arr [10, 20],
        .dup 1 0 ]
    ¬ ObsEquiv (updateInPlace s0 0 [99, 20]) (updatePure s0 0 [99, 20]) := by
  intro s0 hEq
  have hy := hEq 1
  simp [s0, execOps, execOp, perceusAlloc, perceusDup, perceusDrop, slabAlloc,
        incRcLive, updateInPlace, updatePure, obsVar, lookupEnv, removeEnv,
        findBlockById, updateBlockById, decRcOrFree, emptyPerceusState, emptySlabState,
        classSize, SLAB_MIN_SHIFT] at hy

/--
  **Negative Control 2**: Placing a 16-byte block into free list `k = 1` (requiring `≥ 32` bytes)
  violates `SlabSegregationInv`.
-/
theorem neg_wrong_size_class_freelist_violates_segregation :
    let badBlock : Block :=
      { id := 0, range := { base := 0, size := 16 }, sizeClass := 1,
        rc := 0, kind := .box, payload := [0] }
    let badSlab : SlabState :=
      { live := [], freeLists := setFreeList (fun _ => []) 1 [badBlock],
        bumpPtr := 16, nextId := 1 }
    ¬ SlabSegregationInv badSlab := by
  intro badBlock badSlab hinv
  have hsz := segregation_freelist_size_ge_pow2 hinv 1 badBlock (by simp [badSlab, setFreeList])
  simp [badBlock] at hsz

/--
  **Negative Control 3**: A free-list block whose address range overlaps a live allocation
  violates `SlabSegregationInv`.
-/
theorem neg_overlapping_free_and_live_violates_segregation :
    let liveBlk : Block :=
      { id := 0, range := { base := 0, size := 32 }, sizeClass := 1,
        rc := 1, kind := .arr, payload := [1, 2] }
    let freeBlk : Block :=
      { id := 1, range := { base := 16, size := 32 }, sizeClass := 1,
        rc := 0, kind := .arr, payload := [] }
    let badSlab : SlabState :=
      { live := [liveBlk], freeLists := setFreeList (fun _ => []) 1 [freeBlk],
        bumpPtr := 48, nextId := 2 }
    ¬ SlabSegregationInv badSlab := by
  intro liveBlk freeBlk badSlab hinv
  have hdisj := segregation_freelist_disjoint_live hinv 1 freeBlk liveBlk
    (by simp [badSlab, setFreeList]) (by simp [badSlab])
  unfold AddrRange.disjoint AddrRange.endAddr at hdisj
  simp [liveBlk, freeBlk] at hdisj

/-- Executable witness 1: size-class routing for Wasm32 slab sizes. -/
theorem witness_sizeClassFor :
    sizeClassFor 0 = 0 ∧ sizeClassFor 16 = 0 ∧ sizeClassFor 17 = 1 ∧
    sizeClassFor 32 = 1 ∧ sizeClassFor 33 = 2 ∧ sizeClassFor 64 = 2 ∧
    classSize 0 = 16 ∧ classSize 1 = 32 ∧ classSize 2 = 64 := by
  decide

/-- Executable witness 2: `rc == 1` array in-place update produces expected value with zero bump growth. -/
theorem witness_rc1_arr_inPlace :
    let s1 := execOps emptyPerceusState [.alloc 0 1 .arr [10, 20, 30]]
    let s2 := execOp s1 (.arrSet 0 1 77)
    obsVar s2 0 = some (.arr, [10, 77, 30]) ∧ s2.slab.bumpPtr = 32 := by
  decide

/-- Executable witness 3: 3 slab alloc/drop cycles on class `k = 2` (64 bytes) stay at `bumpPtr = 64`. -/
theorem witness_slab_cycle_peak_64 :
    let s := iterSlabCycle emptyPerceusState 0 2 .arr (fun i => [Int.ofNat i]) 3
    s.slab.bumpPtr = 64 ∧ s.slab.live = [] := by
  decide

/-! ============================================================================
    Part 6: Zero-Trust `#guard_msgs in` / `#print axioms` Audit
    ============================================================================ -/

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.sizeClassFor_fits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.sizeClassFor_fits

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.sizeClassFor_minimal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.sizeClassFor_minimal

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.sizeClassFor_bounded_waste' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.sizeClassFor_bounded_waste

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.segregation_freelist_size_ge_pow2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.segregation_freelist_size_ge_pow2

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.segregation_freelist_disjoint_live' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.segregation_freelist_disjoint_live

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.slabAlloc_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.slabAlloc_preserves_inv

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.slabFree_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.slabFree_preserves_inv

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.perceus_inPlace_obsEquiv_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.perceus_inPlace_obsEquiv_pure

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.perceus_box_inPlace_obsEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.perceus_box_inPlace_obsEquiv

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.perceus_arr_set_inPlace_obsEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.perceus_arr_set_inPlace_obsEquiv

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.perceus_update_obsEquiv_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.perceus_update_obsEquiv_pure

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.perceusInv_empty_env_zero_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.perceusInv_empty_env_zero_live

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.master_slab_segregation_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.master_slab_segregation_sound

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.master_perceus_rc1_reuse_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.master_perceus_rc1_reuse_sound

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.master_zero_leak_on_scope_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.master_zero_leak_on_scope_exit

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.master_dropAllRoots_zero_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.master_dropAllRoots_zero_leak

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.master_inPlace_loop_constant_peak_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.master_inPlace_loop_constant_peak_memory

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.master_slab_cycle_bounded_peak_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.master_slab_cycle_bounded_peak_memory

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.neg_inPlace_overwrite_when_rc_gt_1_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.neg_inPlace_overwrite_when_rc_gt_1_unsound

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.neg_wrong_size_class_freelist_violates_segregation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.neg_wrong_size_class_freelist_violates_segregation

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.neg_overlapping_free_and_live_violates_segregation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.neg_overlapping_free_and_live_violates_segregation

/--
info: 'ZedVerify.WasmPerceusSlabReuseSound.iterUpdateInPlace_obsEquiv_iterUpdatePure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmPerceusSlabReuseSound.iterUpdateInPlace_obsEquiv_iterUpdatePure

end ZedVerify.WasmPerceusSlabReuseSound
