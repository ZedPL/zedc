/-
  ZedPL v0.9.1 — Zero-Trust Formal Proof of Wasm32 Linear-Memory `(ptr, len) -> i64`
  Packed-Slice Safety (`verify/lean/wasm_linmem_bounds_proof.lean`).

  Standalone Lean 4 formalization (`Init` only; zero Mathlib, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `implemented_by`, zero `partial`, zero `native_decide`).

  Mechanizes and proves:
  1. Bit-exact `(ptr : BitVec 32, len : BitVec 32) -> BitVec 64` slice packing:
     concatenation equivalence, arithmetic bridge (`ptr * 2^32 + len`), left/right inverse
     round-trip, injectivity, and full bijection characterization for 32-bit addresses.
  2. Non-overlapping linear-memory allocation regions:
     half-open interval disjointness, inductive `RegionChain` pairwise disjointness,
     8-byte aligned bump allocator invariant preservation (`BumpValid`), distinct handles
     on non-empty sequential allocations, and `memory.grow` invariant preservation.
  3. Bounds-checked linear-memory reads and writes within `[0, memSize)`:
     in-bounds address guarantee, guaranteed success for valid slices, fail-closed trapping
     on out-of-bounds offset or memory overrun, read-after-write consistency, intra-slice
     frame preservation, cross-region non-interference (isolation) across disjoint regions,
     multi-byte span bounds safety, and checked sub-slice safety.
  4. Negative-control counterexamples (`CE1`–`CE4`) proving that 32-bit wraparound,
     overlapping regions, naive 16-bit shift packing, and off-by-one offsets fail safety.
-/

namespace ZedVerify.WasmLinMemBounds

/-! ## 1. Wasm32 Linear-Memory Constants & `(ptr, len) -> i64` Packed-Slice Bijection -/

/-- Wasm32 linear-memory page size: 64 KiB (`2^16` bytes). -/
def WASM32_PAGE_SIZE : Nat := 65536

/-- Maximum Wasm32 linear-memory page count: `2^16` pages (4 GiB address space). -/
def WASM32_MAX_PAGES : Nat := 65536

/-- Wasm32 32-bit byte address space limit: `2^32 = 4294967296`. -/
def WASM32_ADDR_LIMIT : Nat := 2 ^ 32

theorem wasm32_pages_times_size : WASM32_MAX_PAGES * WASM32_PAGE_SIZE = WASM32_ADDR_LIMIT := by
  decide

/-- A Wasm32 linear-memory slice descriptor `(ptr, len)` using 32-bit unsigned addresses. -/
structure WasmSlice where
  ptr : BitVec 32
  len : BitVec 32
  deriving DecidableEq, Repr

/-- Natural-number base byte offset of a slice (`< 2^32`). -/
def WasmSlice.baseNat (s : WasmSlice) : Nat := s.ptr.toNat

/-- Natural-number byte length of a slice (`< 2^32`). -/
def WasmSlice.lenNat (s : WasmSlice) : Nat := s.len.toNat

/-- Natural-number exclusive end byte offset `ptr + len` (unwrapped in `Nat`). -/
def WasmSlice.endNat (s : WasmSlice) : Nat := s.ptr.toNat + s.len.toNat

/-- Pack a Wasm32 `(ptr, len)` slice into a single 64-bit `i64` register:
    high 32 bits = `ptr`, low 32 bits = `len`. -/
def packSlice (s : WasmSlice) : BitVec 64 :=
  (s.ptr.zeroExtend 64 <<< 32) ||| s.len.zeroExtend 64

/-- Unpack the 32-bit base pointer from the high 32 bits of a packed `i64` slice. -/
def unpackPtr (w : BitVec 64) : BitVec 32 :=
  (w >>> 32).truncate 32

/-- Unpack the 32-bit byte length from the low 32 bits of a packed `i64` slice. -/
def unpackLen (w : BitVec 64) : BitVec 32 :=
  w.truncate 32

/-- Unpack a packed `i64` word back into a `WasmSlice`. -/
def unpackSlice (w : BitVec 64) : WasmSlice :=
  { ptr := unpackPtr w, len := unpackLen w }

/-- Bitwise `packSlice` is bit-for-bit identical to 32-bit vector concatenation `ptr ++ len`. -/
theorem packSlice_eq_append (s : WasmSlice) : packSlice s = s.ptr ++ s.len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold packSlice
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  change (decide (i < 64) && !decide (i < 32) && (s.ptr.setWidth 64).getLsbD (i - 32) ||
      (s.len.setWidth 64).getLsbD i) =
    if i < 32 then s.len.getLsbD i else s.ptr.getLsbD (i - 32)
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp [hi, h32]
  · have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 64 := by omega
    have hlen_false : s.len.getLsbD i = false := BitVec.getLsbD_of_ge s.len i hge
    simp [hi, h32, hsub, hlen_false]

/-- Theorem 1 (Arithmetic Bridge): Bitwise `packSlice` equals `ptr * 2^32 + len` in `Nat`. -/
theorem packSlice_toNat (s : WasmSlice) :
    (packSlice s).toNat = s.ptr.toNat * 2 ^ 32 + s.len.toNat := by
  rw [packSlice_eq_append, BitVec.toNat_append]
  have hlen : s.len.toNat < 2 ^ 32 := s.len.isLt
  rw [Nat.shiftLeft_eq]
  have h1 : s.ptr.toNat * 2 ^ 32 ||| s.len.toNat = s.ptr.toNat * 2 ^ 32 + s.len.toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    by_cases hk : k < 32
    · have hlo : (s.ptr.toNat * 2 ^ 32).testBit k = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [Nat.not_le_of_lt hk]
      have hadd : (s.ptr.toNat * 2 ^ 32 + s.len.toNat).testBit k = s.len.toNat.testBit k := by
        rw [Nat.testBit, Nat.testBit]
        have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨q, hq⟩
        have hmul : s.ptr.toNat * 2 ^ 32 = (s.ptr.toNat * q) * 2 ^ k := by
          rw [hq, Nat.mul_assoc, Nat.mul_comm (2 ^ k) q, ← Nat.mul_assoc]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hmul,
          Nat.mul_comm (s.ptr.toNat * q) (2 ^ k), Nat.mul_add_div hpos]
        have hqeven : 2 ∣ q := by
          have hk1 : k + 1 ≤ 32 := by omega
          have h2 : 2 ^ (k + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk1
          rcases h2 with ⟨r, hr⟩
          rw [Nat.pow_succ 2 k] at hr
          have heq : 2 ^ k * q = 2 ^ k * (2 * r) := by
            rw [← hq, hr, Nat.mul_assoc]
          have hqeq : q = 2 * r := Nat.eq_of_mul_eq_mul_left hpos heq
          exact ⟨r, hqeq⟩
        rcases hqeven with ⟨r, rfl⟩
        have hmod : (s.ptr.toNat * (2 * r) + s.len.toNat / 2 ^ k) % 2 =
            (s.len.toNat / 2 ^ k) % 2 := by
          have h2mul : s.ptr.toNat * (2 * r) = 2 * (s.ptr.toNat * r) := by
            rw [← Nat.mul_assoc, Nat.mul_comm s.ptr.toNat 2, Nat.mul_assoc]
          rw [h2mul, Nat.mul_add_mod]
        simp [hmod]
      rw [hlo, Bool.false_or, hadd]
    · have hge : 32 ≤ k := by omega
      have hlen_false : s.len.toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlen (Nat.pow_le_pow_right (by decide) hge))
      have hhi : (s.ptr.toNat * 2 ^ 32).testBit k = s.ptr.toNat.testBit (k - 32) := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [hge]
      have hadd : (s.ptr.toNat * 2 ^ 32 + s.len.toNat).testBit k =
          s.ptr.toNat.testBit (k - 32) := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hpos32 : 0 < 2 ^ 32 := by decide
        rw [Nat.mul_comm s.ptr.toNat (2 ^ 32), Nat.mul_add_div hpos32,
          Nat.div_eq_of_lt hlen, Nat.add_zero]
      rw [hlen_false, Bool.or_false, hhi, hadd]
  exact h1

/-- Theorem 2 (Pointer Round-Trip): `unpackPtr (packSlice s) = s.ptr`. -/
theorem unpackPtr_packSlice (s : WasmSlice) : unpackPtr (packSlice s) = s.ptr := by
  apply BitVec.eq_of_toNat_eq
  unfold unpackPtr
  change ((packSlice s >>> 32).setWidth 32).toNat = s.ptr.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, packSlice_toNat]
  have hptr : s.ptr.toNat < 2 ^ 32 := s.ptr.isLt
  have hlen : s.len.toNat < 2 ^ 32 := s.len.isLt
  rw [Nat.shiftRight_eq_div_pow]
  have hdiv : (s.ptr.toNat * 2 ^ 32 + s.len.toNat) / 2 ^ 32 = s.ptr.toNat := by
    have hpos : 0 < 2 ^ 32 := by decide
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlen, Nat.add_zero]
  rw [hdiv]
  exact Nat.mod_eq_of_lt hptr

/-- Theorem 3 (Length Round-Trip): `unpackLen (packSlice s) = s.len`. -/
theorem unpackLen_packSlice (s : WasmSlice) : unpackLen (packSlice s) = s.len := by
  apply BitVec.eq_of_toNat_eq
  unfold unpackLen
  change ((packSlice s).setWidth 32).toNat = s.len.toNat
  rw [BitVec.toNat_setWidth, packSlice_toNat]
  have hlen : s.len.toNat < 2 ^ 32 := s.len.isLt
  rw [Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hlen

/-- Theorem 4 (Left Inverse): Unpacking a packed slice recovers the exact `WasmSlice`. -/
theorem unpackSlice_packSlice (s : WasmSlice) : unpackSlice (packSlice s) = s := by
  cases s with
  | mk p l =>
    unfold unpackSlice
    simp only [unpackPtr_packSlice, unpackLen_packSlice]

/-- Theorem 5 (Right Inverse / Surjectivity): Every 64-bit word is the packing of its unpack. -/
theorem packSlice_unpackSlice (w : BitVec 64) : packSlice (unpackSlice w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [packSlice_toNat]
  unfold unpackSlice unpackPtr unpackLen
  change ((w >>> 32).setWidth 32).toNat * 2 ^ 32 + (w.setWidth 32).toNat = w.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hw : w.toNat < 2 ^ 64 := w.isLt
  have hdiv_lt : w.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hdiv_lt]
  have hdm := Nat.div_add_mod w.toNat (2 ^ 32)
  omega

/-- Theorem 6 (Injectivity): `packSlice` is injective on 32-bit `(ptr, len)` pairs. -/
theorem packSlice_injective {s₁ s₂ : WasmSlice} (h : packSlice s₁ = packSlice s₂) : s₁ = s₂ := by
  have h' := congrArg unpackSlice h
  rw [unpackSlice_packSlice, unpackSlice_packSlice] at h'
  exact h'

/-- Theorem 7 (Exact Bijection Characterization): Packed `i64` equality iff component equality. -/
theorem packSlice_eq_iff (s₁ s₂ : WasmSlice) :
    packSlice s₁ = packSlice s₂ ↔ s₁.ptr = s₂.ptr ∧ s₁.len = s₂.len := by
  constructor
  · intro h
    have heq := packSlice_injective h
    cases heq
    exact ⟨rfl, rfl⟩
  · intro ⟨hp, hl⟩
    cases s₁
    cases s₂
    simp only at hp hl
    subst hp
    subst hl
    rfl

/-! ## 2. Half-Open Regions, Non-Overlapping Chains & Bump Allocator Safety -/

/-- Byte membership in the half-open region `[s.baseNat, s.endNat)`. -/
def WasmSlice.contains (s : WasmSlice) (addr : Nat) : Prop :=
  s.baseNat ≤ addr ∧ addr < s.endNat

/-- Non-overlapping half-open intervals `[s₁.baseNat, s₁.endNat)` and `[s₂.baseNat, s₂.endNat)`. -/
def WasmSlice.disjoint (s₁ s₂ : WasmSlice) : Prop :=
  s₁.endNat ≤ s₂.baseNat ∨ s₂.endNat ≤ s₁.baseNat

/-- A slice lies wholly within linear memory `[0, memSize)` with no 32-bit wraparound. -/
def WasmSlice.inBounds (s : WasmSlice) (memSize : Nat) : Prop :=
  s.endNat ≤ memSize

theorem slice_disjoint_symm {s₁ s₂ : WasmSlice} (h : s₁.disjoint s₂) : s₂.disjoint s₁ := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

/-- Theorem 8 (Disjointness Excludes Common Addresses):
    Disjoint slices share no byte address in linear memory. -/
theorem slice_disjoint_no_common_addr {s₁ s₂ : WasmSlice} (h : s₁.disjoint s₂) :
    ∀ addr, ¬(s₁.contains addr ∧ s₂.contains addr) := by
  intro addr ⟨h1, h2⟩
  unfold WasmSlice.contains WasmSlice.baseNat WasmSlice.endNat at h1 h2
  unfold WasmSlice.disjoint WasmSlice.baseNat WasmSlice.endNat at h
  omega

/-- Inductive witness that a list of regions is strictly ordered and non-overlapping. -/
inductive RegionChain : List WasmSlice → Prop where
  | nil : RegionChain []
  | single (s : WasmSlice) : RegionChain [s]
  | cons {s₁ s₂ : WasmSlice} {rest : List WasmSlice}
      (hsep : s₁.endNat ≤ s₂.baseNat) (htail : RegionChain (s₂ :: rest)) :
      RegionChain (s₁ :: s₂ :: rest)

private theorem regionChain_le_all {s : WasmSlice} {xs : List WasmSlice}
    (h : RegionChain (s :: xs)) : ∀ t ∈ xs, s.endNat ≤ t.baseNat := by
  induction xs generalizing s with
  | nil =>
    intro t ht
    cases ht
  | cons s₂ rest ih =>
    cases h with
    | cons hsep htail =>
      intro t ht
      cases ht with
      | head => exact hsep
      | tail _ hmem =>
        have h2 := ih htail t hmem
        unfold WasmSlice.baseNat WasmSlice.endNat at hsep h2 ⊢
        omega

/-- Theorem 9 (Chain-Ordered Regions are Pairwise Disjoint):
    Adjacent non-overlap across a `RegionChain` implies full pairwise disjointness. -/
theorem regionChain_pairwise_disjoint {rs : List WasmSlice} (h : RegionChain rs) :
    List.Pairwise WasmSlice.disjoint rs := by
  induction h with
  | nil => exact List.Pairwise.nil
  | single _ => exact List.Pairwise.cons (by intro t ht; cases ht) List.Pairwise.nil
  | @cons s₁ s₂ rest hsep htail ih =>
    refine List.Pairwise.cons ?_ ih
    intro t ht
    exact Or.inl (regionChain_le_all (RegionChain.cons hsep htail) t ht)

/-- 8-byte alignment helper used by the Wasm32 bump allocator. -/
def alignUp8 (n : Nat) : Nat := ((n + 7) / 8) * 8

theorem alignUp8_ge (n : Nat) : n ≤ alignUp8 n := by
  unfold alignUp8
  omega

theorem alignUp8_mod_8 (n : Nat) : alignUp8 n % 8 = 0 := by
  unfold alignUp8
  rw [Nat.mul_comm]
  exact Nat.mul_mod_right 8 ((n + 7) / 8)

/-- Linear-memory bump-allocator state tracking `memSize`, high-water `bump`, and allocated regions. -/
structure AllocState where
  memSize : Nat
  bump : Nat
  regions : List WasmSlice
  deriving DecidableEq, Repr

/-- Core safety invariant for a Wasm32 linear-memory bump allocator. -/
structure BumpValid (st : AllocState) : Prop where
  hMemLim : st.memSize ≤ WASM32_ADDR_LIMIT
  hBumpLeMem : st.bump ≤ st.memSize
  hAllBelowBump : ∀ r ∈ st.regions, r.endNat ≤ st.bump
  hPairwise : List.Pairwise WasmSlice.disjoint st.regions

/-- Result of a fail-closed bump allocation returning a packed `i64` slice handle. -/
inductive AllocResult where
  | ok (packed : BitVec 64) (next : AllocState)
  | oom
  deriving DecidableEq, Repr

/-- Fail-closed 8-byte aligned bump allocation returning `(ptr, len)` packed into `BitVec 64`. -/
def bumpAlloc (st : AllocState) (reqLen : Nat) : AllocResult :=
  let base := alignUp8 st.bump
  if base + reqLen ≤ st.memSize ∧ base < WASM32_ADDR_LIMIT ∧ reqLen < WASM32_ADDR_LIMIT then
    let s : WasmSlice := { ptr := BitVec.ofNat 32 base, len := BitVec.ofNat 32 reqLen }
    .ok (packSlice s) { memSize := st.memSize, bump := base + reqLen, regions := s :: st.regions }
  else
    .oom

/-- Initial empty allocator state for a given page count `pages ≤ WASM32_MAX_PAGES`. -/
def initAllocState (pages : Nat) : AllocState :=
  { memSize := pages * WASM32_PAGE_SIZE, bump := 0, regions := [] }

theorem initAllocState_valid {pages : Nat} (hp : pages ≤ WASM32_MAX_PAGES) :
    BumpValid (initAllocState pages) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold initAllocState WASM32_PAGE_SIZE WASM32_MAX_PAGES WASM32_ADDR_LIMIT at *
    dsimp only
    omega
  · unfold initAllocState
    dsimp only
    omega
  · intro r hr
    cases hr
  · exact List.Pairwise.nil

/-- Theorem 10 (Bump Allocation Preserves Non-Overlap & Bounds):
    Any successful `bumpAlloc` preserves `BumpValid`, places the unpacked slice within
    `[0, memSize)` without 32-bit overflow, and guarantees disjointness from all prior regions. -/
theorem bumpAlloc_preserves_valid {st st' : AllocState} {reqLen : Nat} {packed : BitVec 64}
    (hv : BumpValid st) (halloc : bumpAlloc st reqLen = .ok packed st') :
    BumpValid st' ∧
    (unpackSlice packed).inBounds st'.memSize ∧
    (∀ r ∈ st.regions, (unpackSlice packed).disjoint r) := by
  unfold bumpAlloc at halloc
  dsimp only at halloc
  split at halloc
  · rename_i hcond
    injection halloc with hpack hst'
    subst hpack
    subst hst'
    rcases hcond with ⟨hfit, hbaseLt, hlenLt⟩
    let s : WasmSlice := { ptr := BitVec.ofNat 32 (alignUp8 st.bump), len := BitVec.ofNat 32 reqLen }
    have hs_ptr : s.baseNat = alignUp8 st.bump := by
      unfold s WasmSlice.baseNat
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbaseLt
    have hs_len : s.lenNat = reqLen := by
      unfold s WasmSlice.lenNat
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlenLt
    have hs_end : s.endNat = alignUp8 st.bump + reqLen := by
      unfold WasmSlice.endNat
      have hp' : s.ptr.toNat = alignUp8 st.bump := hs_ptr
      have hl' : s.len.toNat = reqLen := hs_len
      omega
    have hdisj_all : ∀ r ∈ st.regions, s.disjoint r := by
      intro r hr
      have hr_le : r.endNat ≤ st.bump := hv.hAllBelowBump r hr
      have hge : st.bump ≤ alignUp8 st.bump := alignUp8_ge st.bump
      exact Or.inr (by omega)
    have hv' : BumpValid { memSize := st.memSize, bump := alignUp8 st.bump + reqLen,
                           regions := s :: st.regions } := by
      refine ⟨hv.hMemLim, hfit, ?_, ?_⟩
      · intro r hr
        dsimp only
        cases hr with
        | head => omega
        | tail _ hmem =>
          have hr_le := hv.hAllBelowBump r hmem
          have hge := alignUp8_ge st.bump
          omega
      · exact List.Pairwise.cons hdisj_all hv.hPairwise
    have hunpack : unpackSlice (packSlice s) = s := unpackSlice_packSlice s
    refine ⟨hv', ?_, ?_⟩
    · dsimp only
      rw [hunpack]
      unfold WasmSlice.inBounds
      omega
    · intro r hr
      rw [hunpack]
      exact hdisj_all r hr
  · cases halloc

/-- Theorem 11 (Sequential Non-Empty Allocations Produce Distinct Packed Handles):
    Two consecutive non-empty bump allocations yield strictly distinct `i64` handles
    whose unpacked slices are disjoint. -/
theorem bumpAlloc_distinct_handles {st st₁ st₂ : AllocState} {len₁ len₂ : Nat}
    {p₁ p₂ : BitVec 64}
    (hv : BumpValid st) (hlen₁ : 0 < len₁)
    (h1 : bumpAlloc st len₁ = .ok p₁ st₁)
    (h2 : bumpAlloc st₁ len₂ = .ok p₂ st₂) :
    p₁ ≠ p₂ ∧ (unpackSlice p₂).disjoint (unpackSlice p₁) := by
  have ⟨hv₁, _, _⟩ := bumpAlloc_preserves_valid hv h1
  have ⟨_, _, hdisj₂⟩ := bumpAlloc_preserves_valid hv₁ h2
  have hmem₁ : unpackSlice p₁ ∈ st₁.regions := by
    unfold bumpAlloc at h1
    dsimp only at h1
    split at h1
    · injection h1 with hp hst
      subst hp
      subst hst
      rw [unpackSlice_packSlice]
      exact List.Mem.head _
    · cases h1
  have hdisj : (unpackSlice p₂).disjoint (unpackSlice p₁) := hdisj₂ (unpackSlice p₁) hmem₁
  have hlen1_eq : (unpackSlice p₁).lenNat = len₁ := by
    unfold bumpAlloc at h1
    dsimp only at h1
    split at h1
    · rename_i hcond
      injection h1 with hp _
      subst hp
      rw [unpackSlice_packSlice]
      unfold WasmSlice.lenNat
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hcond.2.2
    · cases h1
  have hne : p₁ ≠ p₂ := by
    intro heq
    subst heq
    unfold WasmSlice.disjoint WasmSlice.baseNat WasmSlice.endNat at hdisj
    unfold WasmSlice.lenNat at hlen1_eq
    omega
  exact ⟨hne, hdisj⟩

/-- Wasm `memory.grow` modeled on `AllocState`: extends `memSize` by `deltaPages`
    when within the 4 GiB Wasm32 limit. -/
def memGrow (st : AllocState) (deltaPages : Nat) : Option AllocState :=
  let newSize := st.memSize + deltaPages * WASM32_PAGE_SIZE
  if newSize ≤ WASM32_ADDR_LIMIT then
    some { st with memSize := newSize }
  else
    none

/-- Theorem 12 (`memory.grow` Preserves Allocator Invariant & Existing Region Bounds):
    Growing linear memory preserves `BumpValid` and keeps every existing slice in bounds. -/
theorem memGrow_preserves_valid {st st' : AllocState} {deltaPages : Nat}
    (hv : BumpValid st) (hgrow : memGrow st deltaPages = some st') :
    BumpValid st' ∧ (∀ r ∈ st.regions, r.inBounds st'.memSize) := by
  unfold memGrow at hgrow
  dsimp only at hgrow
  split at hgrow
  · rename_i hlim
    injection hgrow with hst'
    subst hst'
    refine ⟨⟨hlim, ?_, hv.hAllBelowBump, hv.hPairwise⟩, ?_⟩
    · dsimp only
      have := hv.hBumpLeMem
      omega
    · intro r hr
      dsimp only
      unfold WasmSlice.inBounds
      have h1 := hv.hAllBelowBump r hr
      have h2 := hv.hBumpLeMem
      omega
  · cases hgrow

/-! ## 3. Bounds-Checked Linear-Memory Read/Write Safety & Cross-Region Isolation -/

/-- Wasm32 linear memory: byte capacity `memSize` and total byte map `bytes`. -/
structure LinMem where
  memSize : Nat
  bytes : Nat → UInt8

/-- Fail-closed linear-memory operation outcome (`ok` or deterministic Wasm `trap`). -/
inductive MemResult (α : Type) where
  | ok (val : α)
  | trap
  deriving DecidableEq, Repr

/-- Bounds-checked single-byte read through a packed `i64` slice handle at offset `off`. -/
def checkedReadByte (m : LinMem) (packed : BitVec 64) (off : Nat) : MemResult UInt8 :=
  let s := unpackSlice packed
  if s.endNat ≤ m.memSize ∧ off < s.lenNat then
    .ok (m.bytes (s.baseNat + off))
  else
    .trap

/-- Bounds-checked single-byte write through a packed `i64` slice handle at offset `off`. -/
def checkedWriteByte (m : LinMem) (packed : BitVec 64) (off : Nat) (v : UInt8) :
    MemResult LinMem :=
  let s := unpackSlice packed
  if s.endNat ≤ m.memSize ∧ off < s.lenNat then
    .ok { memSize := m.memSize, bytes := fun a => if a = s.baseNat + off then v else m.bytes a }
  else
    .trap

/-- Bounds check for a multi-byte load/store of `width` bytes starting at `off` in a packed slice. -/
def checkedSpanOk (m : LinMem) (packed : BitVec 64) (off width : Nat) : Bool :=
  let s := unpackSlice packed
  decide (s.endNat ≤ m.memSize ∧ off + width ≤ s.lenNat)

/-- Theorem 13 (In-Bounds Read Address Safety):
    Whenever `checkedReadByte` succeeds, the accessed byte address lies strictly inside
    both the slice `[ptr, ptr + len)` and linear memory `[0, memSize)`. -/
theorem checkedReadByte_addr_in_bounds {m : LinMem} {packed : BitVec 64} {off : Nat} {b : UInt8}
    (hok : checkedReadByte m packed off = .ok b) :
    let s := unpackSlice packed
    s.contains (s.baseNat + off) ∧ s.baseNat + off < m.memSize := by
  unfold checkedReadByte at hok
  dsimp only at hok
  split at hok
  · rename_i hcond
    rcases hcond with ⟨hmem, hoff⟩
    dsimp only
    unfold WasmSlice.contains WasmSlice.baseNat WasmSlice.lenNat WasmSlice.endNat at *
    omega
  · cases hok

/-- Theorem 14 (Valid Packed-Slice Read Succeeds):
    Any in-bounds slice and offset reads the exact byte at `ptr + off` without trapping. -/
theorem checkedReadByte_succeeds_of_valid {m : LinMem} {s : WasmSlice} {off : Nat}
    (hin : s.inBounds m.memSize) (hoff : off < s.lenNat) :
    checkedReadByte m (packSlice s) off = .ok (m.bytes (s.baseNat + off)) := by
  unfold checkedReadByte
  rw [unpackSlice_packSlice]
  unfold WasmSlice.inBounds at hin
  simp [hin, hoff]

/-- Theorem 15 (Fail-Closed Out-of-Bounds Traps):
    If either `off ≥ s.lenNat` or `s.endNat > m.memSize`, both `checkedReadByte` and
    `checkedWriteByte` deterministically trap. -/
theorem checkedOps_trap_oob {m : LinMem} {s : WasmSlice} {off : Nat} {v : UInt8}
    (hoob : m.memSize < s.endNat ∨ s.lenNat ≤ off) :
    checkedReadByte m (packSlice s) off = .trap ∧
    checkedWriteByte m (packSlice s) off v = .trap := by
  unfold checkedReadByte checkedWriteByte
  rw [unpackSlice_packSlice]
  have hneg : ¬(s.endNat ≤ m.memSize ∧ off < s.lenNat) := by omega
  simp [hneg]

/-- Theorem 16 (Read-After-Write Consistency):
    Writing byte `v` at a valid offset `off` in `s` and immediately reading back at `off`
    returns `.ok v` and preserves `memSize`. -/
theorem checkedWriteByte_read_same {m m' : LinMem} {s : WasmSlice} {off : Nat} {v : UInt8}
    (hw : checkedWriteByte m (packSlice s) off v = .ok m') :
    m'.memSize = m.memSize ∧ checkedReadByte m' (packSlice s) off = .ok v := by
  unfold checkedWriteByte at hw
  rw [unpackSlice_packSlice] at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    injection hw with hm'
    subst hm'
    refine ⟨rfl, ?_⟩
    unfold checkedReadByte
    rw [unpackSlice_packSlice]
    simp [hcond]
  · cases hw

/-- Theorem 17 (Intra-Slice Frame Preservation):
    Writing at `off₁` leaves every other offset `off₂ ≠ off₁` in the same slice unchanged. -/
theorem checkedWriteByte_read_other_offset {m m' : LinMem} {s : WasmSlice}
    {off₁ off₂ : Nat} {v : UInt8}
    (hw : checkedWriteByte m (packSlice s) off₁ v = .ok m')
    (hne : off₂ ≠ off₁) :
    checkedReadByte m' (packSlice s) off₂ = checkedReadByte m (packSlice s) off₂ := by
  unfold checkedWriteByte at hw
  rw [unpackSlice_packSlice] at hw
  dsimp only at hw
  split at hw
  · injection hw with hm'
    subst hm'
    unfold checkedReadByte
    rw [unpackSlice_packSlice]
    simp [hne]
  · cases hw

/-- Theorem 18 (Cross-Region Non-Interference / Isolation):
    Writing through a packed slice `s₁` leaves every byte read through any disjoint packed
    slice `s₂` completely unchanged. -/
theorem checkedWriteByte_disjoint_isolation {m m' : LinMem} {s₁ s₂ : WasmSlice}
    {off₁ off₂ : Nat} {v : UInt8}
    (hdisj : s₁.disjoint s₂)
    (hw : checkedWriteByte m (packSlice s₁) off₁ v = .ok m') :
    checkedReadByte m' (packSlice s₂) off₂ = checkedReadByte m (packSlice s₂) off₂ := by
  unfold checkedWriteByte at hw
  rw [unpackSlice_packSlice] at hw
  dsimp only at hw
  split at hw
  · rename_i hcond₁
    injection hw with hm'
    subst hm'
    unfold checkedReadByte
    rw [unpackSlice_packSlice]
    by_cases hcond₂ : s₂.endNat ≤ m.memSize ∧ off₂ < s₂.lenNat
    · have haddr_ne : s₂.baseNat + off₂ ≠ s₁.baseNat + off₁ := by
        intro heq
        have hc₁ : s₁.contains (s₁.baseNat + off₁) := by
          unfold WasmSlice.contains WasmSlice.baseNat WasmSlice.lenNat WasmSlice.endNat at *
          omega
        have hc₂ : s₂.contains (s₁.baseNat + off₁) := by
          rw [← heq]
          unfold WasmSlice.contains WasmSlice.baseNat WasmSlice.lenNat WasmSlice.endNat at *
          omega
        exact slice_disjoint_no_common_addr hdisj (s₁.baseNat + off₁) ⟨hc₁, hc₂⟩
      simp [hcond₂, haddr_ne]
    · simp [hcond₂]
  · cases hw

/-- Theorem 19 (Multi-Byte Span Bounds Safety):
    When `checkedSpanOk m (packSlice s) off width = true`, every byte `i < width` of the
    multi-byte access lies strictly within `[0, m.memSize)` and inside `s`. -/
theorem checkedSpanOk_every_byte_in_bounds {m : LinMem} {s : WasmSlice} {off width : Nat}
    (hok : checkedSpanOk m (packSlice s) off width = true) :
    ∀ i, i < width → s.contains (s.baseNat + off + i) ∧ s.baseNat + off + i < m.memSize := by
  unfold checkedSpanOk at hok
  rw [unpackSlice_packSlice] at hok
  have hcond : s.endNat ≤ m.memSize ∧ off + width ≤ s.lenNat := of_decide_eq_true hok
  intro i hi
  unfold WasmSlice.contains WasmSlice.baseNat WasmSlice.lenNat WasmSlice.endNat at *
  omega

/-- Checked sub-slice constructor returning a packed `i64` handle when `[off, off + subLen)`
    fits inside the parent slice and within 32-bit address limits. -/
def checkedSubslice (packed : BitVec 64) (off subLen : Nat) : Option (BitVec 64) :=
  let s := unpackSlice packed
  if off + subLen ≤ s.lenNat ∧ s.baseNat + off < WASM32_ADDR_LIMIT ∧
      subLen < WASM32_ADDR_LIMIT then
    some (packSlice { ptr := BitVec.ofNat 32 (s.baseNat + off), len := BitVec.ofNat 32 subLen })
  else
    none

/-- Theorem 20 (Checked Sub-Slice Preserves Bounds & Disjointness):
    Any valid sub-slice of an in-bounds slice `s` remains in bounds of `memSize` and stays
    disjoint from every region `t` disjoint from `s`. -/
theorem checkedSubslice_preserves_safety {s t : WasmSlice} {memSize off subLen : Nat}
    {subPacked : BitVec 64}
    (hin : s.inBounds memSize) (hdisj : s.disjoint t)
    (hsub : checkedSubslice (packSlice s) off subLen = some subPacked) :
    (unpackSlice subPacked).inBounds memSize ∧ (unpackSlice subPacked).disjoint t := by
  unfold checkedSubslice at hsub
  rw [unpackSlice_packSlice] at hsub
  dsimp only at hsub
  split at hsub
  · rename_i hcond
    rcases hcond with ⟨hfit, hbaseLt, hlenLt⟩
    injection hsub with hp
    subst hp
    rw [unpackSlice_packSlice]
    have hp_val : (BitVec.ofNat 32 (s.baseNat + off)).toNat = s.baseNat + off := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbaseLt
    have hl_val : (BitVec.ofNat 32 subLen).toNat = subLen := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlenLt
    unfold WasmSlice.inBounds WasmSlice.disjoint WasmSlice.baseNat WasmSlice.lenNat
      WasmSlice.endNat at *
    dsimp only
    omega
  · cases hsub

/-! ## 4. Negative-Control Counterexamples (Kernel-Checked Refutations) -/

/-- Naive (buggy) modulo-32 end-address check that wraps `ptr + len` at `2^32`. -/
def naiveWrap32BoundsCheck (s : WasmSlice) (memSize : Nat) : Bool :=
  decide (((s.ptr.toNat + s.len.toNat) % WASM32_ADDR_LIMIT) ≤ memSize)

/-- Negative Control CE1: 32-bit wraparound fools `naiveWrap32BoundsCheck` on a 1-page memory
    (`ptr = 0xFFFFFFE0`, `len = 64`), whereas `checkedReadByte` deterministically traps. -/
theorem ce1_u32_wraparound_breaks_naive_check :
    let s : WasmSlice := { ptr := 0xFFFFFFE0#32, len := 64#32 }
    let m : LinMem := { memSize := WASM32_PAGE_SIZE, bytes := fun _ => 0 }
    naiveWrap32BoundsCheck s m.memSize = true ∧
    m.memSize < s.endNat ∧
    checkedReadByte m (packSlice s) 0 = .trap := by
  refine ⟨by decide, by decide, ?_⟩
  exact (checkedOps_trap_oob (m := { memSize := WASM32_PAGE_SIZE, bytes := fun _ => 0 })
    (s := { ptr := 0xFFFFFFE0#32, len := 64#32 }) (off := 0) (v := 0) (Or.inl (by decide))).1

/-- Negative Control CE2: Overlapping slices `[16, 48)` and `[32, 64)` violate `disjoint`, and
    writing `0xAB` to `s₁` at offset `16` clobbers `s₂` at offset `0`. -/
theorem ce2_overlap_breaks_isolation :
    let s₁ : WasmSlice := { ptr := 16#32, len := 32#32 }
    let s₂ : WasmSlice := { ptr := 32#32, len := 32#32 }
    let m : LinMem := { memSize := 128, bytes := fun _ => 0 }
    ¬s₁.disjoint s₂ ∧
    ∃ m', checkedWriteByte m (packSlice s₁) 16 0xAB = .ok m' ∧
      checkedReadByte m' (packSlice s₂) 0 = .ok 0xAB ∧
      checkedReadByte m (packSlice s₂) 0 = .ok 0 := by
  refine ⟨?_, ?_⟩
  · simp [WasmSlice.disjoint, WasmSlice.baseNat, WasmSlice.endNat]
  · refine ⟨{ memSize := 128, bytes := fun a => if a = 32 then 0xAB else 0 }, ?_, ?_, ?_⟩
    · unfold checkedWriteByte
      rw [unpackSlice_packSlice]
      rfl
    · unfold checkedReadByte
      rw [unpackSlice_packSlice]
      rfl
    · unfold checkedReadByte
      rw [unpackSlice_packSlice]
      rfl

/-- Naive (buggy) 16-bit shift packer that collides 32-bit `(ptr, len)` pairs. -/
def naiveShift16Pack (s : WasmSlice) : BitVec 64 :=
  (s.ptr.zeroExtend 64 <<< 16) ||| s.len.zeroExtend 64

/-- Negative Control CE3: 16-bit shift packing is NOT injective on 32-bit slices
    (`(1, 0)` and `(0, 65536)` collide), whereas `packSlice` separates them. -/
theorem ce3_shift16_pack_not_injective :
    let s₁ : WasmSlice := { ptr := 1#32, len := 0#32 }
    let s₂ : WasmSlice := { ptr := 0#32, len := 65536#32 }
    s₁ ≠ s₂ ∧ naiveShift16Pack s₁ = naiveShift16Pack s₂ ∧ packSlice s₁ ≠ packSlice s₂ := by
  decide

/-- Negative Control CE4: Off-by-one access (`off = s.lenNat`) deterministically traps on both
    read and write. -/
theorem ce4_oob_off_by_one_traps :
    let s : WasmSlice := { ptr := 64#32, len := 16#32 }
    let m : LinMem := { memSize := 1024, bytes := fun _ => 7 }
    checkedReadByte m (packSlice s) 16 = .trap ∧
    checkedWriteByte m (packSlice s) 16 9 = .trap := by
  exact checkedOps_trap_oob (m := { memSize := 1024, bytes := fun _ => 7 })
    (s := { ptr := 64#32, len := 16#32 }) (off := 16) (v := 9) (Or.inr (by decide))

end ZedVerify.WasmLinMemBounds
