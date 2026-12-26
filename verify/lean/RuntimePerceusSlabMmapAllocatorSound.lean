/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Pure-Zed Zero-Libc Perceus Exact-Size Slab / Size-Class Allocator atop Linux `mmap`/`munmap`
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & zero-libc runtime)
  Module: verify/lean/RuntimePerceusSlabMmapAllocatorSound.lean

  Mirrors & Formalizes:
    - `zed/selfhost/rt/alloc_core.zed`:
        `MAGIC_LIVE`, `MAGIC_FREED`, `MAX_RC`, `RtObjKind`, `RtHeader`,
        exact live-object accounting, `@cryptosafe` scrub-before-reuse
    - `zed/selfhost/rt/rc_core.zed`:
        `rc_dup`, `rc_drop`, `rc_is_unique`, `rc_try_reuse` (RC=1 in-place reuse
        vs. RC>1 copy-on-write / fresh-allocation fallback)
    - `zed/backend/arm64_full/clock_syscall.zed`, `zed/backend/mcu_full/rv64_linux_abi.zed`,
      `zed/selfhost/codegen/static_syscall_elf.zed`:
        zero-libc Linux `mmap` / `munmap` raw syscall ABI (`x86_64`, `aarch64`, `riscv64`)

  Complete zero-import (`Init` only; zero Mathlib), zero-trust
  (`lean --trust=0 -DwarningAsError=true` and `leanchecker`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Linux `mmap`/`munmap` ABI, Exact-Size Slab Geometry & Size-Class Routing
    Part 2 — Byte-Interval Geometry, List/Counting Combinators & Perceus Headers
    Part 3 — Virtual Memory (`mmap`/`munmap`) Backing Model & VMA Disjointness
    Part 4 — Exact-Size Slab Allocator State, O(1) Free-List Invariants & Conservation
    Part 5 — Derived Global Memory-Safety Theorems (Disjoint Live Allocations & Zero Leaks)
    Part 6 — Allocator Primitives (`mmap` Slab, O(1) Pop/Push, `munmap` Reclaim, Large Direct,
             Perceus `rcDup`/`rcDrop` & RC=1 In-Place Reuse) with Full Preservation Proofs
    Part 7 — Operational Semantics (`ExecStep`/`ExecSteps`), Environment RC Balance &
             Master Inductive Soundness Theorems (Zero UAF, Zero Double-Free, Zero Leaks)
    Part 8 — Executable Decidable Counterexample Refutation Suite (CE1–CE8)
    Part 9 — Kernel-Checked Executable Positive Lifecycle Witnesses

  Verify with:
    lean --trust=0 -DwarningAsError=true --root=verify/lean \
      -o /tmp/lean_RuntimePerceusSlabMmapAllocatorSound/RuntimePerceusSlabMmapAllocatorSound.olean \
      verify/lean/RuntimePerceusSlabMmapAllocatorSound.lean
    LEAN_PATH=/tmp/lean_RuntimePerceusSlabMmapAllocatorSound \
      leanchecker RuntimePerceusSlabMmapAllocatorSound
-/

namespace ZedVerify.RuntimePerceusSlabMmapAllocatorSound

/-! ============================================================================
    PART 1: LINUX `mmap`/`munmap` ABI, SLAB GEOMETRY & EXACT-SIZE CLASS ROUTING
    ============================================================================ -/

/-- Supported zero-libc Linux ELF target architectures. -/
inductive LinuxArch where
  | x86_64  : LinuxArch
  | aarch64 : LinuxArch
  | riscv64 : LinuxArch
  deriving DecidableEq, Repr

/-- Linux `mmap` syscall number per architecture:
    - x86-64:  `SYS_mmap = 9`
    - aarch64: `SYS_mmap = 222` (asm-generic)
    - riscv64: `SYS_mmap = 222` (asm-generic) -/
def sysMmapNr : LinuxArch → Nat
  | .x86_64  => 9
  | .aarch64 => 222
  | .riscv64 => 222

/-- Linux `munmap` syscall number per architecture:
    - x86-64:  `SYS_munmap = 11`
    - aarch64: `SYS_munmap = 215` (asm-generic)
    - riscv64: `SYS_munmap = 215` (asm-generic) -/
def sysMunmapNr : LinuxArch → Nat
  | .x86_64  => 11
  | .aarch64 => 215
  | .riscv64 => 215

/-- Linux `PROT_*` and `MAP_*` flags for W^X anonymous private heap mappings. -/
def PROT_READ : Nat := 1
def PROT_WRITE : Nat := 2
def PROT_EXEC : Nat := 4
def PROT_RW : Nat := 3          -- PROT_READ | PROT_WRITE (strictly non-executable W^X)
def MAP_PRIVATE : Nat := 2
def MAP_ANONYMOUS : Nat := 32   -- 0x20 on Linux x86_64/aarch64/riscv64
def MAP_PRIV_ANON : Nat := 34   -- MAP_PRIVATE | MAP_ANONYMOUS

theorem sysMmapNr_ne_sysMunmapNr (arch : LinuxArch) :
    sysMmapNr arch ≠ sysMunmapNr arch := by
  cases arch <;> decide

theorem prot_rw_is_non_exec : PROT_RW % 8 < PROT_EXEC := by
  decide

/-- OS virtual memory page size: 4 KiB (`4096` bytes). -/
def PAGE_SIZE : Nat := 4096

/-- Number of 4 KiB pages per exact-size slab (`16` pages = 64 KiB). -/
def SLAB_PAGES : Nat := 16

/-- Total byte span of one `mmap`-backed slab (`65536` bytes = 64 KiB). -/
def SLAB_BYTES : Nat := SLAB_PAGES * PAGE_SIZE

/-- Leading metadata header reserved at the start of every 64 KiB slab page (64 bytes, 16-byte aligned). -/
def SLAB_META_BYTES : Nat := 64

/-- Usable slot payload region inside a 64 KiB slab (`65536 - 64 = 65472` bytes). -/
def SLAB_USABLE_BYTES : Nat := SLAB_BYTES - SLAB_META_BYTES

/-- Minimum object alignment in bytes (`16` bytes, satisfying ABI alignment for all scalar/SIMD types). -/
def ALIGN_BYTES : Nat := 16

/-- Perceus object header size in bytes (`magic` / `rc` / `meta`: 16 bytes). -/
def HDR_BYTES : Nat := 16

/-- Number of exact-size slab classes (`0..15`, covering `1..4096` byte allocations). -/
def NUM_SIZE_CLASSES : Nat := 16

/-- Maximum allocation byte size served from an exact-size slab (`4096` bytes).
    Requests strictly above `MAX_SLAB_OBJ_BYTES` use direct page-aligned `mmap`/`munmap`. -/
def MAX_SLAB_OBJ_BYTES : Nat := 4096

/-- Exact slot size in bytes for each of the 16 slab size classes.
    Every class is a positive multiple of `16`, strictly increasing, and `≤ 4096`. -/
def classSlotSize : Nat → Nat
  | 0  => 16
  | 1  => 32
  | 2  => 48
  | 3  => 64
  | 4  => 80
  | 5  => 96
  | 6  => 128
  | 7  => 160
  | 8  => 192
  | 9  => 256
  | 10 => 384
  | 11 => 512
  | 12 => 768
  | 13 => 1024
  | 14 => 2048
  | 15 => 4096
  | _  => 0

/-- Structurally recursive exact-size class scanner starting from class `idx` with `fuel` classes left. -/
def routeSizeClassLoop (reqBytes idx : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if reqBytes ≤ classSlotSize idx then some idx
    else routeSizeClassLoop reqBytes (idx + 1) fuel

/-- Route a requested total allocation size `reqBytes` (including Perceus header)
    to the minimal exact-size slab class `some c` (`c < NUM_SIZE_CLASSES`),
    or `none` when `reqBytes > MAX_SLAB_OBJ_BYTES` (routed to direct `mmap`). -/
def routeSizeClass (reqBytes : Nat) : Option Nat :=
  routeSizeClassLoop reqBytes 0 NUM_SIZE_CLASSES

/-- Number of fixed-size slots carved out of one 64 KiB slab for class `c`. -/
def slabSlotCount (c : Nat) : Nat :=
  let sz := classSlotSize c
  if sz = 0 then 0 else SLAB_USABLE_BYTES / sz

/-- Starting virtual byte address of slot `idx` inside a slab mapped at `base` for class `c`. -/
def slotByteAddr (base c idx : Nat) : Nat :=
  base + SLAB_META_BYTES + idx * classSlotSize c

/-- Round a byte length up to a positive multiple of `PAGE_SIZE` (`4096` bytes) for `mmap`. -/
def alignUpPage (n : Nat) : Nat :=
  if n = 0 then PAGE_SIZE
  else ((n + PAGE_SIZE - 1) / PAGE_SIZE) * PAGE_SIZE

theorem page_size_pos : PAGE_SIZE > 0 := by decide

theorem slab_bytes_eq : SLAB_BYTES = 65536 := by decide

theorem slab_bytes_page_aligned : SLAB_BYTES % PAGE_SIZE = 0 := by decide

theorem slab_meta_aligned : SLAB_META_BYTES % ALIGN_BYTES = 0 := by decide

theorem classSlotSize_pos {c : Nat} (hc : c < NUM_SIZE_CLASSES) :
    classSlotSize c > 0 := by
  simp only [NUM_SIZE_CLASSES] at hc
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | c + 16 => omega

theorem classSlotSize_aligned16 {c : Nat} (hc : c < NUM_SIZE_CLASSES) :
    classSlotSize c % ALIGN_BYTES = 0 := by
  simp only [NUM_SIZE_CLASSES] at hc
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | c + 16 => omega

theorem classSlotSize_le_max {c : Nat} (hc : c < NUM_SIZE_CLASSES) :
    classSlotSize c ≤ MAX_SLAB_OBJ_BYTES := by
  simp only [NUM_SIZE_CLASSES] at hc
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | c + 16 => omega

theorem classSlotSize_step {c : Nat} (hc : c + 1 < NUM_SIZE_CLASSES) :
    classSlotSize c < classSlotSize (c + 1) := by
  simp only [NUM_SIZE_CLASSES] at hc
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => decide
  | c + 15 => omega

theorem classSlotSize_strictly_mono {c1 c2 : Nat}
    (_h1 : c1 < NUM_SIZE_CLASSES) (h2 : c2 < NUM_SIZE_CLASSES) (hlt : c1 < c2) :
    classSlotSize c1 < classSlotSize c2 := by
  induction c2 with
  | zero => omega
  | succ k ih =>
    by_cases heq : c1 = k
    · subst heq
      exact classSlotSize_step h2
    · have hklt : c1 < k := by omega
      have hk : k < NUM_SIZE_CLASSES := by omega
      exact Nat.lt_trans (ih hk hklt) (classSlotSize_step h2)

theorem classSlotSize_injective {c1 c2 : Nat}
    (h1 : c1 < NUM_SIZE_CLASSES) (h2 : c2 < NUM_SIZE_CLASSES)
    (heq : classSlotSize c1 = classSlotSize c2) : c1 = c2 := by
  by_cases hlt : c1 < c2
  · have := classSlotSize_strictly_mono h1 h2 hlt; omega
  · by_cases hgt : c2 < c1
    · have := classSlotSize_strictly_mono h2 h1 hgt; omega
    · omega

theorem routeSizeClassLoop_bounds {req idx fuel c : Nat}
    (h : routeSizeClassLoop req idx fuel = some c) :
    idx ≤ c ∧ c < idx + fuel ∧ req ≤ classSlotSize c ∧
      (∀ k, idx ≤ k → k < c → classSlotSize k < req) := by
  induction fuel generalizing idx with
  | zero => simp [routeSizeClassLoop] at h
  | succ f ih =>
    unfold routeSizeClassLoop at h
    split at h
    · next hle =>
      injection h with hc
      subst hc
      refine ⟨Nat.le_refl _, by omega, hle, ?_⟩
      intro k hk1 hk2; omega
    · next hgt =>
      have ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨by omega, by omega, h3, ?_⟩
      intro k hk1 hk2
      by_cases heq : k = idx
      · subst heq; omega
      · exact h4 k (by omega) hk2

theorem routeSizeClass_bounds {req c : Nat} (h : routeSizeClass req = some c) :
    c < NUM_SIZE_CLASSES := by
  have ⟨_, h2, _, _⟩ := routeSizeClassLoop_bounds h
  omega

theorem routeSizeClass_fits {req c : Nat} (h : routeSizeClass req = some c) :
    req ≤ classSlotSize c := by
  have ⟨_, _, h3, _⟩ := routeSizeClassLoop_bounds h
  exact h3

theorem routeSizeClass_minimal {req c : Nat} (h : routeSizeClass req = some c) :
    ∀ c', c' < c → classSlotSize c' < req := by
  intro c' hlt
  have ⟨_, _, _, h4⟩ := routeSizeClassLoop_bounds h
  exact h4 c' (Nat.zero_le _) hlt

theorem routeSizeClassLoop_none_iff (req idx fuel : Nat) :
    routeSizeClassLoop req idx fuel = none ↔
      ∀ k, idx ≤ k → k < idx + fuel → classSlotSize k < req := by
  induction fuel generalizing idx with
  | zero =>
    simp only [routeSizeClassLoop, Nat.add_zero, true_iff]
    intro k h1 h2; omega
  | succ f ih =>
    unfold routeSizeClassLoop
    split
    · next hle =>
      constructor
      · intro h; cases h
      · intro hall
        have := hall idx (Nat.le_refl _) (by omega)
        omega
    · next hgt =>
      rw [ih (idx + 1)]
      constructor
      · intro hall k hk1 hk2
        by_cases heq : k = idx
        · subst heq; omega
        · exact hall k (by omega) (by omega)
      · intro hall k hk1 hk2
        exact hall k (by omega) (by omega)

theorem routeSizeClass_none_iff (req : Nat) :
    routeSizeClass req = none ↔ req > MAX_SLAB_OBJ_BYTES := by
  unfold routeSizeClass
  rw [routeSizeClassLoop_none_iff]
  constructor
  · intro hall
    have h15 := hall 15 (by decide) (by decide)
    simp only [classSlotSize] at h15
    simp only [MAX_SLAB_OBJ_BYTES]
    omega
  · intro hgt k _ hk2
    have hle := classSlotSize_le_max (by simp only [NUM_SIZE_CLASSES] at hk2 ⊢; omega)
    omega

theorem routeSizeClass_some_of_le {req : Nat} (h : req ≤ MAX_SLAB_OBJ_BYTES) :
    ∃ c, routeSizeClass req = some c ∧ c < NUM_SIZE_CLASSES ∧ req ≤ classSlotSize c := by
  cases hr : routeSizeClass req with
  | none =>
    have hgt := (routeSizeClass_none_iff req).mp hr
    omega
  | some c =>
    exact ⟨c, rfl, routeSizeClass_bounds hr, routeSizeClass_fits hr⟩

theorem slabSlotCount_pos {c : Nat} (hc : c < NUM_SIZE_CLASSES) :
    slabSlotCount c > 0 := by
  simp only [NUM_SIZE_CLASSES] at hc
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | c + 16 => omega

theorem slabSlotCount_mul_le_usable {c : Nat} (hc : c < NUM_SIZE_CLASSES) :
    slabSlotCount c * classSlotSize c ≤ SLAB_USABLE_BYTES := by
  unfold slabSlotCount
  have hpos : classSlotSize c > 0 := classSlotSize_pos hc
  have hne : classSlotSize c ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [Nat.mul_comm]
  exact Nat.mul_div_le SLAB_USABLE_BYTES (classSlotSize c)

theorem slotByteAddr_aligned16 {base c idx : Nat}
    (hbase : base % PAGE_SIZE = 0) (hc : c < NUM_SIZE_CLASSES) :
    slotByteAddr base c idx % ALIGN_BYTES = 0 := by
  unfold slotByteAddr
  have hbase16 : base % ALIGN_BYTES = 0 := by
    simp only [PAGE_SIZE, ALIGN_BYTES] at hbase ⊢
    omega
  have hmeta16 : SLAB_META_BYTES % ALIGN_BYTES = 0 := slab_meta_aligned
  have hsz16 : classSlotSize c % ALIGN_BYTES = 0 := classSlotSize_aligned16 hc
  have hmul16 : (idx * classSlotSize c) % ALIGN_BYTES = 0 := by
    rw [Nat.mul_mod, hsz16, Nat.mul_zero, Nat.zero_mod]
  simp only [ALIGN_BYTES] at hbase16 hmeta16 hmul16 ⊢
  omega

theorem slot_end_le_slab_end {base c idx : Nat}
    (hc : c < NUM_SIZE_CLASSES) (hidx : idx < slabSlotCount c) :
    slotByteAddr base c idx + classSlotSize c ≤ base + SLAB_BYTES := by
  unfold slotByteAddr
  have hmul : (idx + 1) * classSlotSize c ≤ slabSlotCount c * classSlotSize c :=
    Nat.mul_le_mul_right (classSlotSize c) hidx
  have husable : slabSlotCount c * classSlotSize c ≤ SLAB_USABLE_BYTES :=
    slabSlotCount_mul_le_usable hc
  have hadd : idx * classSlotSize c + classSlotSize c = (idx + 1) * classSlotSize c := by
    rw [Nat.add_mul, Nat.one_mul]
  have hspan : SLAB_META_BYTES + SLAB_USABLE_BYTES = SLAB_BYTES := by decide
  omega

theorem alignUpPage_pos (n : Nat) : alignUpPage n > 0 := by
  unfold alignUpPage
  split
  · decide
  · next hne =>
    have hdiv : (n + PAGE_SIZE - 1) / PAGE_SIZE ≥ 1 := by
      have hge : n + PAGE_SIZE - 1 ≥ PAGE_SIZE := by omega
      exact Nat.div_pos hge page_size_pos
    have hps : PAGE_SIZE > 0 := page_size_pos
    exact Nat.mul_pos hdiv hps

theorem alignUpPage_multiple (n : Nat) : alignUpPage n % PAGE_SIZE = 0 := by
  unfold alignUpPage
  split
  · decide
  · exact Nat.mul_mod_left _ PAGE_SIZE

theorem alignUpPage_ge (n : Nat) : n ≤ alignUpPage n := by
  unfold alignUpPage
  split
  · next h => subst h; decide
  · next hne =>
    have hdm := Nat.div_add_mod (n + PAGE_SIZE - 1) PAGE_SIZE
    have hlt := Nat.mod_lt (n + PAGE_SIZE - 1) page_size_pos
    rw [Nat.mul_comm] at hdm
    omega

theorem alignUpPage_slab_bytes : alignUpPage SLAB_BYTES = SLAB_BYTES := by decide

/-! ============================================================================
    PART 2: BYTE-INTERVAL GEOMETRY, LIST/COUNTING COMBINATORS & PERCEUS HEADERS
    ============================================================================ -/

/-- Half-open virtual address byte interval `[base, base + len)`. -/
structure ByteRange where
  base : Nat
  len  : Nat
  deriving DecidableEq, Repr

/-- Two byte intervals are strictly disjoint (no overlapping byte). -/
def rangesDisjoint (r1 r2 : ByteRange) : Prop :=
  r1.base + r1.len ≤ r2.base ∨ r2.base + r2.len ≤ r1.base

/-- Interval `sub` is contained within interval `sup`. -/
def rangeSub (sub sup : ByteRange) : Prop :=
  sup.base ≤ sub.base ∧ sub.base + sub.len ≤ sup.base + sup.len

instance (r1 r2 : ByteRange) : Decidable (rangesDisjoint r1 r2) := by
  unfold rangesDisjoint; infer_instance

instance (sub sup : ByteRange) : Decidable (rangeSub sub sup) := by
  unfold rangeSub; infer_instance

theorem rangesDisjoint_symm {r1 r2 : ByteRange} (h : rangesDisjoint r1 r2) :
    rangesDisjoint r2 r1 := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem rangesDisjoint_of_sub {a b A B : ByteRange}
    (ha : rangeSub a A) (hb : rangeSub b B) (hAB : rangesDisjoint A B) :
    rangesDisjoint a b := by
  unfold rangeSub at ha hb
  unfold rangesDisjoint at hAB ⊢
  cases hAB with
  | inl h1 => left; omega
  | inr h2 => right; omega

/-- Byte interval occupied by slot `idx` in a slab of class `c` at `base`. -/
def slotByteRange (base c idx : Nat) : ByteRange :=
  { base := slotByteAddr base c idx, len := classSlotSize c }

/-- Byte interval occupied by an entire 64 KiB slab at `base`. -/
def slabByteRange (base : Nat) : ByteRange :=
  { base := base, len := SLAB_BYTES }

theorem slotByteRange_sub_slab {base c idx : Nat}
    (hc : c < NUM_SIZE_CLASSES) (hidx : idx < slabSlotCount c) :
    rangeSub (slotByteRange base c idx) (slabByteRange base) := by
  refine ⟨?_, ?_⟩
  · simp only [slotByteRange, slabByteRange, slotByteAddr]
    omega
  · exact slot_end_le_slab_end hc hidx

/-- Distinct slots within the same slab occupy strictly disjoint byte ranges. -/
theorem slotByteRange_disjoint_same_slab {base c i j : Nat}
    (hne : i ≠ j) :
    rangesDisjoint (slotByteRange base c i) (slotByteRange base c j) := by
  unfold rangesDisjoint slotByteRange slotByteAddr
  simp only
  by_cases hlt : i < j
  · left
    have hle : i + 1 ≤ j := hlt
    have hmul : (i + 1) * classSlotSize c ≤ j * classSlotSize c :=
      Nat.mul_le_mul_right (classSlotSize c) hle
    have hadd : i * classSlotSize c + classSlotSize c = (i + 1) * classSlotSize c := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · right
    have hgt : j < i := by omega
    have hle : j + 1 ≤ i := hgt
    have hmul : (j + 1) * classSlotSize c ≤ i * classSlotSize c :=
      Nat.mul_le_mul_right (classSlotSize c) hle
    have hadd : j * classSlotSize c + classSlotSize c = (j + 1) * classSlotSize c := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Functional list element update at index `i`. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [listSet, ih]

theorem listSet_getElem_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    (listSet xs i v)[i]'(by rw [listSet_length]; exact hi) = v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [listSet, List.getElem_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

theorem listSet_getElem_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hj : j < xs.length) (hne : j ≠ i) :
    (listSet xs i v)[j]'(by rw [listSet_length]; exact hj) = xs[j] := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ ki =>
      cases j with
      | zero => rfl
      | succ kj =>
        simp only [listSet, List.getElem_cons_succ]
        exact ih ki kj (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h))

/-- Duplicate-free list predicate (`NoDup`). -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem NoDup.tail {α : Type} {x : α} {xs : List α} (h : NoDup (x :: xs)) : NoDup xs := by
  cases h with
  | cons _ hxs => exact hxs

theorem NoDup.head_not_mem {α : Type} {x : α} {xs : List α} (h : NoDup (x :: xs)) : x ∉ xs := by
  cases h with
  | cons hnm _ => exact hnm

/-- Decidable `NoDup` check for executable witnesses and counterexamples. -/
def noDupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && noDupBool xs

theorem noDupBool_iff {α : Type} [DecidableEq α] (xs : List α) :
    noDupBool xs = true ↔ NoDup xs := by
  induction xs with
  | nil =>
    constructor
    · intro _; exact NoDup.nil
    · intro _; rfl
  | cons x xs ih =>
    simp only [noDupBool, Bool.and_eq_true, Bool.not_eq_true', ih]
    have helem : (xs.elem x = false) ↔ x ∉ xs := by
      cases h : xs.elem x with
      | false =>
        simp only [true_iff]
        intro hmem
        have ht : xs.elem x = true := List.elem_eq_true_of_mem hmem
        rw [h] at ht; cases ht
      | true =>
        simp only [Bool.true_eq_false, false_iff, Classical.not_not]
        exact List.mem_of_elem_eq_true h
    rw [helem]
    constructor
    · intro ⟨hnm, hnd⟩; exact NoDup.cons hnm hnd
    · intro h; cases h with | cons hnm hnd => exact ⟨hnm, hnd⟩

/-- Count elements of a list satisfying a decidable boolean predicate `p`. -/
def countPred {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countPred p xs

theorem countPred_le_length {α : Type} (p : α → Bool) (xs : List α) :
    countPred p xs ≤ xs.length := by
  induction xs with
  | nil => simp [countPred]
  | cons x xs ih =>
    simp only [countPred, List.length_cons]
    cases p x <;> simp <;> omega

theorem countPred_append {α : Type} (p : α → Bool) (xs ys : List α) :
    countPred p (xs ++ ys) = countPred p xs + countPred p ys := by
  induction xs with
  | nil => simp [countPred]
  | cons x xs ih =>
    simp only [List.cons_append, countPred, ih]
    omega

theorem countPred_listSet {α : Type} (p : α → Bool) (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    countPred p (listSet xs i v) + (if p xs[i] then 1 else 0) =
      countPred p xs + (if p v then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [listSet, countPred, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [listSet, countPred, List.getElem_cons_succ]
      have hsub := ih k (Nat.lt_of_succ_lt_succ hi)
      omega

theorem countPred_zero_iff {α : Type} (p : α → Bool) (xs : List α) :
    countPred p xs = 0 ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil =>
    constructor
    · intro _ x hx; simp at hx
    · intro _; rfl
  | cons x xs ih =>
    simp only [countPred, List.mem_cons]
    constructor
    · intro h y hy
      cases hpx : p x with
      | true => simp [hpx] at h
      | false =>
        simp [hpx] at h
        cases hy with
        | inl heq => subst heq; exact hpx
        | inr hmem => exact ih.mp h y hmem
    · intro hall
      have hpx : p x = false := hall x (Or.inl rfl)
      have hxs : countPred p xs = 0 := ih.mpr (fun y hy => hall y (Or.inr hy))
      simp [hpx, hxs]

theorem countPred_pos_of_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hmem : x ∈ xs) (hp : p x = true) :
    countPred p xs > 0 := by
  induction xs with
  | nil => simp at hmem
  | cons y ys ih =>
    simp only [countPred]
    cases hmem with
    | head => simp only [hp, ↓reduceIte]; omega
    | tail _ htl =>
      have := ih htl
      omega

/-- Sum of a `Nat`-valued projection over a list. -/
def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNat f xs

theorem sumNat_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumNat f (xs ++ ys) = sumNat f xs + sumNat f ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.cons_append, sumNat, ih]
    omega

theorem sumNat_listSet {α : Type} (f : α → Nat) (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    sumNat f (listSet xs i v) + f xs[i] = sumNat f xs + f v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [listSet, sumNat, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [listSet, sumNat, List.getElem_cons_succ]
      have hsub := ih k (Nat.lt_of_succ_lt_succ hi)
      omega

theorem sumNat_zero_iff {α : Type} (f : α → Nat) (xs : List α) :
    sumNat f xs = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil =>
    constructor
    · intro _ x hx; simp at hx
    · intro _; rfl
  | cons x xs ih =>
    simp only [sumNat, List.mem_cons]
    constructor
    · intro h y hy
      have h1 : f x = 0 := by omega
      have h2 : sumNat f xs = 0 := by omega
      cases hy with
      | inl heq => subst heq; exact h1
      | inr hmem => exact ih.mp h2 y hmem
    · intro hall
      have h1 : f x = 0 := hall x (Or.inl rfl)
      have h2 : sumNat f xs = 0 := ih.mpr (fun y hy => hall y (Or.inr hy))
      omega

/-- Build list `[0, 1, ..., n-1]` via `List.range`. -/
theorem sumNat_ge_getElem {α : Type} (f : α → Nat) (xs : List α) (i : Nat) (hi : i < xs.length) :
    f xs[i] ≤ sumNat f xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [sumNat]
    | succ k =>
      simp only [sumNat, List.getElem_cons_succ]
      have := ih k (Nat.lt_of_succ_lt_succ hi)
      omega

theorem mem_range_iff (k n : Nat) : k ∈ List.range n ↔ k < n :=
  List.mem_range

theorem noDup_range (n : Nat) : NoDup (List.range n) := by
  suffices ∀ start len, NoDup (List.range' start len) from by
    rw [List.range_eq_range']
    exact this 0 n
  intro start len
  induction len generalizing start with
  | zero => exact NoDup.nil
  | succ k ih =>
    simp only [List.range'_succ]
    apply NoDup.cons
    · intro hmem
      have := List.mem_range'.mp hmem
      omega
    · exact ih (start + 1)

/-- Perceus header magic sentinels mirroring `zed/selfhost/rt/alloc_core.zed`. -/
def MAGIC_LIVE : Nat := 6504680985912558849
def MAGIC_FREED : Nat := 6504680959958263040
def MAX_RC : Nat := 4611686018427387903

theorem magic_live_ne_freed : MAGIC_LIVE ≠ MAGIC_FREED := by decide

/-- Strongly-typed runtime object kinds mirroring `RtObjKind` in `alloc_core.zed`. -/
inductive RtObjKind where
  | arr     : RtObjKind
  | str     : RtObjKind
  | box     : RtObjKind
  | pair    : RtObjKind
  | mapNode : RtObjKind
  deriving DecidableEq, Repr

/-- Fail-closed error taxonomy for allocator and Perceus RC operations. -/
inductive AllocErr where
  | invalidHandle       : AllocErr
  | useAfterFree        : AllocErr
  | doubleFree          : AllocErr
  | doubleMunmap        : AllocErr
  | slabNotEmpty        : AllocErr
  | rcOverflow          : AllocErr
  | sizeClassMismatch   : AllocErr
  | corruptMagic        : AllocErr
  | outOfSlots          : AllocErr
  deriving DecidableEq, Repr

/-! ============================================================================
    PART 3: LINUX VIRTUAL MEMORY (`mmap`/`munmap`) BACKING MODEL & DISJOINTNESS
    ============================================================================ -/

/-- Purpose tag for a Linux anonymous private `mmap` region. -/
inductive VmaKind where
  | slabPage    (cls : Nat)      : VmaKind
  | largeDirect (reqBytes : Nat) : VmaKind
  deriving DecidableEq, Repr

/-- One virtual memory area (VMA) obtained via Linux `mmap(NULL, len, PROT_RW, MAP_PRIV_ANON, -1, 0)`. -/
structure VmaMapping where
  vmaId    : Nat
  base     : Nat
  len      : Nat
  kind     : VmaKind
  active   : Bool
  prot     : Nat
  flags    : Nat
  deriving DecidableEq, Repr

/-- Byte interval covered by a VMA mapping. -/
def VmaMapping.byteRange (m : VmaMapping) : ByteRange :=
  { base := m.base, len := m.len }

/-- Process virtual address space managed by the zero-libc allocator directly over `mmap`/`munmap`. -/
structure VmSpace where
  mappings     : List VmaMapping
  nextVa       : Nat
  liveMmaps    : Nat
  totalMmaps   : Nat
  totalMunmaps : Nat
  deriving DecidableEq, Repr

/-- Initial empty virtual address space starting at 1 MiB (`0x100000`, page-aligned). -/
def VmSpace.empty : VmSpace :=
  { mappings     := []
    nextVa       := 1048576
    liveMmaps    := 0
    totalMmaps   := 0
    totalMunmaps := 0 }

/-- Well-formedness invariant for the Linux `mmap`/`munmap` VMA table:
    1. `nextVa ≥ PAGE_SIZE` and `nextVa % PAGE_SIZE = 0`.
    2. Every mapping `i` has `vmaId = i`, page-aligned `base ≥ PAGE_SIZE`,
       positive page-aligned `len`, W^X `prot = PROT_RW`, `flags = MAP_PRIV_ANON`,
       and `base + len ≤ nextVa`.
    3. Strictly ascending non-overlapping virtual address ranges (`i < j → m[i].base + m[i].len ≤ m[j].base`).
    4. Exact OS mapping accounting: `liveMmaps = countPred active`, `totalMmaps = liveMmaps + totalMunmaps`. -/
structure VmWellFormed (vm : VmSpace) : Prop where
  nextVa_ge        : PAGE_SIZE ≤ vm.nextVa
  nextVa_aligned   : vm.nextVa % PAGE_SIZE = 0
  id_eq_idx        : ∀ i (hi : i < vm.mappings.length), vm.mappings[i].vmaId = i
  base_ge_page     : ∀ i (hi : i < vm.mappings.length), PAGE_SIZE ≤ vm.mappings[i].base
  base_aligned     : ∀ i (hi : i < vm.mappings.length), vm.mappings[i].base % PAGE_SIZE = 0
  len_pos          : ∀ i (hi : i < vm.mappings.length), vm.mappings[i].len > 0
  len_aligned      : ∀ i (hi : i < vm.mappings.length), vm.mappings[i].len % PAGE_SIZE = 0
  end_le_nextVa    : ∀ i (hi : i < vm.mappings.length),
                       vm.mappings[i].base + vm.mappings[i].len ≤ vm.nextVa
  prot_wx          : ∀ i (hi : i < vm.mappings.length), vm.mappings[i].prot = PROT_RW
  flags_anon       : ∀ i (hi : i < vm.mappings.length), vm.mappings[i].flags = MAP_PRIV_ANON
  strictly_ordered : ∀ i j (hi : i < vm.mappings.length) (hj : j < vm.mappings.length),
                       i < j → vm.mappings[i].base + vm.mappings[i].len ≤ vm.mappings[j].base
  live_eq_count    : vm.liveMmaps = countPred (fun m => m.active) vm.mappings
  total_eq_len     : vm.totalMmaps = vm.mappings.length
  conservation     : vm.totalMmaps = vm.liveMmaps + vm.totalMunmaps

theorem vmSpace_empty_wf : VmWellFormed VmSpace.empty := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  all_goals
    first
    | (intro i hi; simp [VmSpace.empty] at hi)
    | (intro i j hi _ _; simp [VmSpace.empty] at hi)

/-- Fundamental VMA Disjointness Theorem: any two distinct mappings in a well-formed
    `VmSpace` occupy strictly non-overlapping virtual address byte ranges. -/
theorem vmWellFormed_disjoint_vmas {vm : VmSpace} (hwf : VmWellFormed vm)
    {i j : Nat} (hi : i < vm.mappings.length) (hj : j < vm.mappings.length) (hne : i ≠ j) :
    rangesDisjoint vm.mappings[i].byteRange vm.mappings[j].byteRange := by
  unfold rangesDisjoint VmaMapping.byteRange
  simp only
  by_cases hlt : i < j
  · exact Or.inl (hwf.strictly_ordered i j hi hj hlt)
  · have hgt : j < i := by omega
    exact Or.inr (hwf.strictly_ordered j i hj hi hgt)

/-- Linux `mmap` allocation primitive: maps `alignUpPage reqLen` bytes at `vm.nextVa`
    with `PROT_RW` (W^X) and `MAP_PRIV_ANON`, returning `(newVm, newVmaId, baseAddr, mappedLen)`. -/
def vmMmap (vm : VmSpace) (reqLen : Nat) (kind : VmaKind) :
    VmSpace × Nat × Nat × Nat :=
  let mlen := alignUpPage reqLen
  let vid := vm.mappings.length
  let base := vm.nextVa
  let entry : VmaMapping :=
    { vmaId  := vid
      base   := base
      len    := mlen
      kind   := kind
      active := true
      prot   := PROT_RW
      flags  := MAP_PRIV_ANON }
  let vm' : VmSpace :=
    { mappings     := vm.mappings ++ [entry]
      nextVa       := base + mlen
      liveMmaps    := vm.liveMmaps + 1
      totalMmaps   := vm.totalMmaps + 1
      totalMunmaps := vm.totalMunmaps }
  (vm', vid, base, mlen)

/-- Linux `munmap` deallocation primitive: unmaps an active VMA by `vid`.
    Fails closed with `AllocErr.invalidHandle` if out of bounds, or `AllocErr.doubleMunmap`
    if the VMA was already unmapped. -/
def vmMunmap (vm : VmSpace) (vid : Nat) : Except AllocErr VmSpace :=
  if h : vid < vm.mappings.length then
    if vm.mappings[vid].active then
      let m' := { vm.mappings[vid] with active := false }
      Except.ok
        { vm with
          mappings     := listSet vm.mappings vid m'
          liveMmaps    := vm.liveMmaps - 1
          totalMunmaps := vm.totalMunmaps + 1 }
    else
      Except.error .doubleMunmap
  else
    Except.error .invalidHandle

theorem vmMmap_preserves_wf {vm : VmSpace} (hwf : VmWellFormed vm)
    (reqLen : Nat) (kind : VmaKind) :
    VmWellFormed (vmMmap vm reqLen kind).1 := by
  unfold vmMmap
  dsimp only
  have hmlen_pos : alignUpPage reqLen > 0 := alignUpPage_pos reqLen
  have hmlen_alg : alignUpPage reqLen % PAGE_SIZE = 0 := alignUpPage_multiple reqLen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; have := hwf.nextVa_ge; omega
  · dsimp only
    rw [Nat.add_mod, hwf.nextVa_aligned, hmlen_alg]
    decide
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]; exact hwf.id_eq_idx i hlt
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]; exact hwf.base_ge_page i hlt
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp [hwf.nextVa_ge]
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]; exact hwf.base_aligned i hlt
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp [hwf.nextVa_aligned]
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]; exact hwf.len_pos i hlt
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp [hmlen_pos]
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]; exact hwf.len_aligned i hlt
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp [hmlen_alg]
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]
      have := hwf.end_le_nextVa i hlt
      omega
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]; exact hwf.prot_wx i hlt
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
  · intro i hi
    dsimp only at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vm.mappings.length
    · rw [List.getElem_append_left hlt]; exact hwf.flags_anon i hlt
    · have heq : i = vm.mappings.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
  · intro i j hi hj hij
    dsimp only at hi hj ⊢
    simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hjlt : j < vm.mappings.length
    · have hilt : i < vm.mappings.length := Nat.lt_trans hij hjlt
      rw [List.getElem_append_left hilt, List.getElem_append_left hjlt]
      exact hwf.strictly_ordered i j hilt hjlt hij
    · have hjeq : j = vm.mappings.length := by omega
      have hilt : i < vm.mappings.length := by omega
      subst hjeq
      rw [List.getElem_append_left hilt, List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact hwf.end_le_nextVa i hilt
  · dsimp only
    rw [countPred_append]
    simp [countPred, hwf.live_eq_count]
  · dsimp only
    simp [hwf.total_eq_len]
  · dsimp only
    have := hwf.conservation
    omega

theorem vmMunmap_preserves_wf {vm vm' : VmSpace} {vid : Nat}
    (hwf : VmWellFormed vm) (hok : vmMunmap vm vid = Except.ok vm') :
    VmWellFormed vm' := by
  unfold vmMunmap at hok
  split at hok
  · next hvid =>
    split at hok
    · next hact =>
      injection hok with hvm'
      subst hvm'
      have hcnt := countPred_listSet (fun m : VmaMapping => m.active)
        vm.mappings vid { vm.mappings[vid] with active := false } hvid
      simp only [hact, ↓reduceIte, Bool.false_eq_true] at hcnt
      have hlive_pos : vm.liveMmaps ≥ 1 := by
        rw [hwf.live_eq_count]
        have hmem : vm.mappings[vid] ∈ vm.mappings := List.getElem_mem hvid
        exact countPred_pos_of_mem hmem hact
      refine ⟨hwf.nextVa_ge, hwf.nextVa_aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.id_eq_idx i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.id_eq_idx i hi'
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.base_ge_page i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.base_ge_page i hi'
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.base_aligned i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.base_aligned i hi'
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.len_pos i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.len_pos i hi'
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.len_aligned i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.len_aligned i hi'
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.end_le_nextVa i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.end_le_nextVa i hi'
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.prot_wx i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.prot_wx i hi'
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        by_cases heq : i = vid
        · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hwf.flags_anon i hi'
        · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hwf.flags_anon i hi'
      · intro i j hi hj hij
        dsimp only at hi hj ⊢
        have hi' : i < vm.mappings.length := by rw [listSet_length] at hi; exact hi
        have hj' : j < vm.mappings.length := by rw [listSet_length] at hj; exact hj
        have hbi : (listSet vm.mappings vid { vm.mappings[vid] with active := false })[i].base =
            vm.mappings[i].base := by
          by_cases heq : i = vid
          · subst heq; rw [listSet_getElem_eq _ _ _ hi']
          · rw [listSet_getElem_ne _ _ _ _ hi' heq]
        have hli : (listSet vm.mappings vid { vm.mappings[vid] with active := false })[i].len =
            vm.mappings[i].len := by
          by_cases heq : i = vid
          · subst heq; rw [listSet_getElem_eq _ _ _ hi']
          · rw [listSet_getElem_ne _ _ _ _ hi' heq]
        have hbj : (listSet vm.mappings vid { vm.mappings[vid] with active := false })[j].base =
            vm.mappings[j].base := by
          by_cases heq : j = vid
          · subst heq; rw [listSet_getElem_eq _ _ _ hj']
          · rw [listSet_getElem_ne _ _ _ _ hj' heq]
        rw [hbi, hli, hbj]
        exact hwf.strictly_ordered i j hi' hj' hij
      · dsimp only
        rw [hwf.live_eq_count]
        omega
      · dsimp only
        rw [listSet_length]
        exact hwf.total_eq_len
      · dsimp only
        have := hwf.conservation
        omega
    · contradiction
  · contradiction

/-- Calling `vmMunmap` twice on the same VMA always fails closed with `.doubleMunmap`. -/
theorem vmMunmap_no_double_unmap {vm vm' : VmSpace} {vid : Nat}
    (hok : vmMunmap vm vid = Except.ok vm') :
    vmMunmap vm' vid = Except.error .doubleMunmap := by
  unfold vmMunmap at hok
  split at hok
  · next hvid =>
    split at hok
    · next hact =>
      injection hok with hvm'
      subst hvm'
      unfold vmMunmap
      have hvid' : vid < (listSet vm.mappings vid { vm.mappings[vid] with active := false }).length := by
        rw [listSet_length]; exact hvid
      simp only [hvid', ↓reduceDIte]
      rw [listSet_getElem_eq _ _ _ hvid]
      simp
    · contradiction
  · contradiction

/-! ============================================================================
    PART 4: EXACT-SIZE SLAB ALLOCATOR STATE, O(1) FREE-LIST & RC ACCOUNTING
    ============================================================================ -/

/-- Runtime lifecycle status of a single slot inside an exact-size slab. -/
inductive SlotStatus where
  | live (rc : Nat) (kind : RtObjKind) (payload : Nat) (cryptosafe : Bool) : SlotStatus
  | free (scrubbed : Bool) : SlotStatus
  deriving DecidableEq, Repr

/-- One fixed-size slot inside an `mmap`-backed slab page. -/
structure SlabSlot where
  slotIdx  : Nat
  hdrMagic : Nat
  status   : SlotStatus
  deriving DecidableEq, Repr

/-- Boolean predicate: slot is currently live. -/
def SlabSlot.isLive (s : SlabSlot) : Bool :=
  match s.status with
  | .live _ _ _ _ => true
  | .free _       => false

/-- Boolean predicate: slot is currently free. -/
def SlabSlot.isFree (s : SlabSlot) : Bool :=
  match s.status with
  | .live _ _ _ _ => false
  | .free _       => true

theorem slabSlot_isLive_ne_isFree (s : SlabSlot) :
    s.isLive = !s.isFree := by
  cases s with
  | mk _ _ st => cases st <;> rfl

/-- One 64 KiB `mmap`-backed exact-size slab page with an O(1) LIFO intrusive free-list. -/
structure SlabPage where
  vmaId     : Nat
  base      : Nat
  cls       : Nat
  slots     : List SlabSlot
  freeHead  : List Nat
  liveSlots : Nat
  unmapped  : Bool
  deriving DecidableEq, Repr

/-- One direct page-aligned `mmap` allocation for objects strictly larger than 4096 bytes. -/
structure LargeAlloc where
  vmaId      : Nat
  base       : Nat
  reqBytes   : Nat
  mapLen     : Nat
  rc         : Nat
  kind       : RtObjKind
  payload    : Nat
  cryptosafe : Bool
  active     : Bool
  deriving DecidableEq, Repr

/-- Unified handle pointing to either a slab slot or a direct large `mmap` allocation. -/
inductive AllocHandle where
  | slabHandle  (slabIdx : Nat) (slotIdx : Nat) : AllocHandle
  | largeHandle (largeIdx : Nat)                : AllocHandle
  deriving DecidableEq, Repr

/-- Complete state of the zero-libc pure-Zed Perceus slab/mmap allocator. -/
structure AllocatorState where
  vm               : VmSpace
  slabs            : List SlabPage
  larges           : List LargeAlloc
  totalLiveObjects : Nat
  totalReuseHits   : Nat
  totalAllocs      : Nat
  totalFrees       : Nat
  deriving DecidableEq, Repr

/-- Initial empty allocator state (zero slabs, zero large mappings, zero live objects). -/
def AllocatorState.empty : AllocatorState :=
  { vm               := VmSpace.empty
    slabs            := []
    larges           := []
    totalLiveObjects := 0
    totalReuseHits   := 0
    totalAllocs      := 0
    totalFrees       := 0 }

/-- Well-formedness of a single slab slot header and Perceus reference count. -/
def SlabSlotWF (idx : Nat) (s : SlabSlot) : Prop :=
  s.slotIdx = idx ∧
  match s.status with
  | .live rc _ _ _ => s.hdrMagic = MAGIC_LIVE ∧ 1 ≤ rc ∧ rc ≤ MAX_RC
  | .free _        => s.hdrMagic = MAGIC_FREED

/-- Full structural & O(1) free-list invariant for one 64 KiB `mmap`-backed slab page. -/
structure SlabPageWF (vm : VmSpace) (p : SlabPage) : Prop where
  cls_lt                : p.cls < NUM_SIZE_CLASSES
  vma_lt                : p.vmaId < vm.mappings.length
  vma_base              : (vm.mappings[p.vmaId]'vma_lt).base = p.base
  vma_len               : (vm.mappings[p.vmaId]'vma_lt).len = SLAB_BYTES
  vma_kind              : (vm.mappings[p.vmaId]'vma_lt).kind = .slabPage p.cls
  vma_active            : (vm.mappings[p.vmaId]'vma_lt).active = !p.unmapped
  slots_len             : p.slots.length = slabSlotCount p.cls
  slots_wf              : ∀ i (hi : i < p.slots.length), SlabSlotWF i p.slots[i]
  live_eq_count         : p.liveSlots = countPred SlabSlot.isLive p.slots
  freelist_nodup        : NoDup p.freeHead
  freelist_bounds       : ∀ idx ∈ p.freeHead, idx < p.slots.length
  freelist_all_free     : ∀ idx (hmem : idx ∈ p.freeHead),
                            (p.slots[idx]'(freelist_bounds idx hmem)).isFree = true
  freelist_complete     : p.unmapped = false →
                            ∀ i (hi : i < p.slots.length), p.slots[i].isFree = true → i ∈ p.freeHead
  freelist_conservation : p.unmapped = false →
                            p.liveSlots + p.freeHead.length = p.slots.length
  unmapped_empty        : p.unmapped = true → p.liveSlots = 0 ∧ p.freeHead = []

/-- Full structural invariant for one direct page-aligned large `mmap` allocation. -/
structure LargeAllocWF (vm : VmSpace) (l : LargeAlloc) : Prop where
  req_large  : l.reqBytes > MAX_SLAB_OBJ_BYTES
  mapLen_eq  : l.mapLen = alignUpPage l.reqBytes
  vma_lt     : l.vmaId < vm.mappings.length
  vma_base   : (vm.mappings[l.vmaId]'vma_lt).base = l.base
  vma_len    : (vm.mappings[l.vmaId]'vma_lt).len = l.mapLen
  vma_kind   : (vm.mappings[l.vmaId]'vma_lt).kind = .largeDirect l.reqBytes
  vma_active : (vm.mappings[l.vmaId]'vma_lt).active = l.active
  rc_valid   : if l.active then 1 ≤ l.rc ∧ l.rc ≤ MAX_RC else l.rc = 0

/-- Master global allocator invariant combining Linux `mmap`/`munmap` VMA safety,
    exact-size slab O(1) free-list invariants, VMA ownership exclusivity (zero orphaned VMAs),
    and exact Perceus live-object conservation. -/
structure AllocatorInv (st : AllocatorState) : Prop where
  vm_wf              : VmWellFormed st.vm
  slabs_wf           : ∀ si (hsi : si < st.slabs.length), SlabPageWF st.vm st.slabs[si]
  slabs_vma_inj      : ∀ i j (hi : i < st.slabs.length) (hj : j < st.slabs.length),
                         st.slabs[i].vmaId = st.slabs[j].vmaId → i = j
  larges_wf          : ∀ li (hli : li < st.larges.length), LargeAllocWF st.vm st.larges[li]
  larges_vma_inj     : ∀ i j (hi : i < st.larges.length) (hj : j < st.larges.length),
                         st.larges[i].vmaId = st.larges[j].vmaId → i = j
  slab_large_vma_disj : ∀ si li (hsi : si < st.slabs.length) (hli : li < st.larges.length),
                         st.slabs[si].vmaId ≠ st.larges[li].vmaId
  vma_owned          : ∀ vid (hvid : vid < st.vm.mappings.length),
                         st.vm.mappings[vid].active = true →
                         (∃ (si : Nat) (hsi : si < st.slabs.length),
                            st.slabs[si].vmaId = vid ∧ st.slabs[si].unmapped = false) ∨
                         (∃ (li : Nat) (hli : li < st.larges.length),
                            st.larges[li].vmaId = vid ∧ st.larges[li].active = true)
  live_total         : st.totalLiveObjects =
                         sumNat (fun p => p.liveSlots) st.slabs +
                         countPred (fun l => l.active) st.larges
  obj_conservation   : st.totalAllocs = st.totalLiveObjects + st.totalFrees

theorem allocatorState_empty_inv : AllocatorInv AllocatorState.empty := by
  refine ⟨vmSpace_empty_wf, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro si hsi; simp [AllocatorState.empty] at hsi
  · intro i _ hi _ _; simp [AllocatorState.empty] at hi
  · intro li hli; simp [AllocatorState.empty] at hli
  · intro i _ hi _ _; simp [AllocatorState.empty] at hi
  · intro si _ hsi _ ; simp [AllocatorState.empty] at hsi
  · intro vid hvid _; simp [AllocatorState.empty, VmSpace.empty] at hvid

/-- Predicate: handle `h` refers to a currently live allocation in `st`
    (with active backing VMA, `MAGIC_LIVE`, and `rc ≥ 1`). -/
def handleLive (st : AllocatorState) : AllocHandle → Prop
  | .slabHandle si idx =>
      ∃ (hsi : si < st.slabs.length) (hidx : idx < st.slabs[si].slots.length),
        st.slabs[si].unmapped = false ∧ st.slabs[si].slots[idx].isLive = true
  | .largeHandle li =>
      ∃ (hli : li < st.larges.length), st.larges[li].active = true

/-- Virtual address byte interval owned by a handle `h` in state `st`. -/
def handleByteRange (st : AllocatorState) : AllocHandle → Option ByteRange
  | .slabHandle si idx =>
      if hsi : si < st.slabs.length then
        let p := st.slabs[si]
        if idx < p.slots.length then
          some (slotByteRange p.base p.cls idx)
        else none
      else none
  | .largeHandle li =>
      if hli : li < st.larges.length then
        let l := st.larges[li]
        some { base := l.base, len := l.mapLen }
      else none

/-- Current reference count of a handle `h` in state `st` (`0` if invalid or freed). -/
def handleRc (st : AllocatorState) : AllocHandle → Nat
  | .slabHandle si idx =>
      if hsi : si < st.slabs.length then
        let p := st.slabs[si]
        if hidx : idx < p.slots.length then
          if p.unmapped then 0
          else match p.slots[idx].status with
            | .live rc _ _ _ => rc
            | .free _        => 0
        else 0
      else 0
  | .largeHandle li =>
      if hli : li < st.larges.length then
        if st.larges[li].active then st.larges[li].rc else 0
      else 0

/-! ============================================================================
    PART 5: DERIVED GLOBAL MEMORY-SAFETY THEOREMS FROM `AllocatorInv`
    ============================================================================ -/

/-- Any live slab slot lies strictly inside its backing VMA byte range. -/
theorem slabSlot_rangeSub_vma {st : AllocatorState} (hinv : AllocatorInv st)
    {si idx : Nat} (hsi : si < st.slabs.length) (hidx : idx < st.slabs[si].slots.length) :
    let swf := hinv.slabs_wf si hsi
    rangeSub (slotByteRange st.slabs[si].base st.slabs[si].cls idx)
             (st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt).byteRange := by
  intro swf
  have hidx_cnt : idx < slabSlotCount st.slabs[si].cls := by
    rw [← swf.slots_len]; exact hidx
  have hsub := slotByteRange_sub_slab (base := st.slabs[si].base) swf.cls_lt hidx_cnt
  unfold slabByteRange at hsub
  unfold VmaMapping.byteRange
  rw [swf.vma_base, swf.vma_len]
  exact hsub

/-- Any two distinct live slab allocations (same slab or different slabs) occupy
    strictly disjoint virtual address byte intervals. -/
theorem allocatorInv_disjoint_slab_slots {st : AllocatorState} (hinv : AllocatorInv st)
    {si1 idx1 si2 idx2 : Nat}
    (hsi1 : si1 < st.slabs.length) (hidx1 : idx1 < st.slabs[si1].slots.length)
    (hsi2 : si2 < st.slabs.length) (hidx2 : idx2 < st.slabs[si2].slots.length)
    (hne : (si1, idx1) ≠ (si2, idx2)) :
    rangesDisjoint
      (slotByteRange st.slabs[si1].base st.slabs[si1].cls idx1)
      (slotByteRange st.slabs[si2].base st.slabs[si2].cls idx2) := by
  by_cases hsame : si1 = si2
  · subst hsame
    have hne_idx : idx1 ≠ idx2 := fun heq => hne (by rw [heq])
    exact slotByteRange_disjoint_same_slab hne_idx
  · have swf1 := hinv.slabs_wf si1 hsi1
    have swf2 := hinv.slabs_wf si2 hsi2
    have hvma_ne : st.slabs[si1].vmaId ≠ st.slabs[si2].vmaId :=
      fun heq => hsame (hinv.slabs_vma_inj si1 si2 hsi1 hsi2 heq)
    have hvma_disj := vmWellFormed_disjoint_vmas hinv.vm_wf swf1.vma_lt swf2.vma_lt hvma_ne
    exact rangesDisjoint_of_sub
      (slabSlot_rangeSub_vma hinv hsi1 hidx1)
      (slabSlot_rangeSub_vma hinv hsi2 hidx2)
      hvma_disj

/-- Any slab allocation and any large direct `mmap` allocation occupy strictly disjoint
    virtual address byte intervals. -/
theorem allocatorInv_disjoint_slab_vs_large {st : AllocatorState} (hinv : AllocatorInv st)
    {si idx li : Nat}
    (hsi : si < st.slabs.length) (hidx : idx < st.slabs[si].slots.length)
    (hli : li < st.larges.length) :
    rangesDisjoint
      (slotByteRange st.slabs[si].base st.slabs[si].cls idx)
      { base := st.larges[li].base, len := st.larges[li].mapLen } := by
  have swf := hinv.slabs_wf si hsi
  have lwf := hinv.larges_wf li hli
  have hvma_ne : st.slabs[si].vmaId ≠ st.larges[li].vmaId :=
    hinv.slab_large_vma_disj si li hsi hli
  have hvma_disj := vmWellFormed_disjoint_vmas hinv.vm_wf swf.vma_lt lwf.vma_lt hvma_ne
  have hsub_large : rangeSub { base := st.larges[li].base, len := st.larges[li].mapLen }
      (st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt).byteRange := by
    unfold rangeSub VmaMapping.byteRange
    rw [lwf.vma_base, lwf.vma_len]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact rangesDisjoint_of_sub (slabSlot_rangeSub_vma hinv hsi hidx) hsub_large hvma_disj

/-- Any two distinct large direct `mmap` allocations occupy strictly disjoint byte intervals. -/
theorem allocatorInv_disjoint_large_vs_large {st : AllocatorState} (hinv : AllocatorInv st)
    {li1 li2 : Nat}
    (hli1 : li1 < st.larges.length) (hli2 : li2 < st.larges.length) (hne : li1 ≠ li2) :
    rangesDisjoint
      { base := st.larges[li1].base, len := st.larges[li1].mapLen }
      { base := st.larges[li2].base, len := st.larges[li2].mapLen } := by
  have lwf1 := hinv.larges_wf li1 hli1
  have lwf2 := hinv.larges_wf li2 hli2
  have hvma_ne : st.larges[li1].vmaId ≠ st.larges[li2].vmaId :=
    fun heq => hne (hinv.larges_vma_inj li1 li2 hli1 hli2 heq)
  have hvma_disj := vmWellFormed_disjoint_vmas hinv.vm_wf lwf1.vma_lt lwf2.vma_lt hvma_ne
  unfold VmaMapping.byteRange at hvma_disj
  rw [lwf1.vma_base, lwf1.vma_len, lwf2.vma_base, lwf2.vma_len] at hvma_disj
  exact hvma_disj

/-- MASTER DISJOINTNESS THEOREM: For any two distinct live handles `h1 ≠ h2`
    (whether slab-slab in the same slab, slab-slab in different slabs, slab-large,
    or large-large), their virtual address byte intervals exist and are strictly disjoint. -/
theorem allocatorInv_live_allocs_disjoint {st : AllocatorState} (hinv : AllocatorInv st)
    {h1 h2 : AllocHandle} (hl1 : handleLive st h1) (hl2 : handleLive st h2) (hne : h1 ≠ h2) :
    ∃ r1 r2, handleByteRange st h1 = some r1 ∧ handleByteRange st h2 = some r2 ∧
      rangesDisjoint r1 r2 := by
  cases h1 with
  | slabHandle si1 idx1 =>
    rcases hl1 with ⟨hsi1, hidx1, _, _⟩
    cases h2 with
    | slabHandle si2 idx2 =>
      rcases hl2 with ⟨hsi2, hidx2, _, _⟩
      have hne_pair : (si1, idx1) ≠ (si2, idx2) := by
        intro hp
        have h1eq : si1 = si2 := congrArg Prod.fst hp
        have h2eq : idx1 = idx2 := congrArg Prod.snd hp
        exact hne (by rw [h1eq, h2eq])
      refine ⟨slotByteRange st.slabs[si1].base st.slabs[si1].cls idx1,
              slotByteRange st.slabs[si2].base st.slabs[si2].cls idx2,
              ?_, ?_,
              allocatorInv_disjoint_slab_slots hinv hsi1 hidx1 hsi2 hidx2 hne_pair⟩
      · simp [handleByteRange, hsi1, hidx1]
      · simp [handleByteRange, hsi2, hidx2]
    | largeHandle li2 =>
      rcases hl2 with ⟨hli2, _⟩
      refine ⟨slotByteRange st.slabs[si1].base st.slabs[si1].cls idx1,
              { base := st.larges[li2].base, len := st.larges[li2].mapLen },
              ?_, ?_,
              allocatorInv_disjoint_slab_vs_large hinv hsi1 hidx1 hli2⟩
      · simp [handleByteRange, hsi1, hidx1]
      · simp [handleByteRange, hli2]
  | largeHandle li1 =>
    rcases hl1 with ⟨hli1, _⟩
    cases h2 with
    | slabHandle si2 idx2 =>
      rcases hl2 with ⟨hsi2, hidx2, _, _⟩
      refine ⟨{ base := st.larges[li1].base, len := st.larges[li1].mapLen },
              slotByteRange st.slabs[si2].base st.slabs[si2].cls idx2,
              ?_, ?_,
              rangesDisjoint_symm (allocatorInv_disjoint_slab_vs_large hinv hsi2 hidx2 hli1)⟩
      · simp [handleByteRange, hli1]
      · simp [handleByteRange, hsi2, hidx2]
    | largeHandle li2 =>
      rcases hl2 with ⟨hli2, _⟩
      have hne_li : li1 ≠ li2 := fun heq => hne (by rw [heq])
      refine ⟨{ base := st.larges[li1].base, len := st.larges[li1].mapLen },
              { base := st.larges[li2].base, len := st.larges[li2].mapLen },
              ?_, ?_,
              allocatorInv_disjoint_large_vs_large hinv hli1 hli2 hne_li⟩
      · simp [handleByteRange, hli1]
      · simp [handleByteRange, hli2]

/-- Free-list / live-object exclusivity: no live slot ever appears in its slab's O(1) free-list. -/
theorem allocatorInv_live_not_in_freelist {st : AllocatorState} (hinv : AllocatorInv st)
    {si idx : Nat} (hsi : si < st.slabs.length) (hidx : idx < st.slabs[si].slots.length)
    (hlive : st.slabs[si].slots[idx].isLive = true) :
    idx ∉ st.slabs[si].freeHead := by
  intro hmem
  have swf := hinv.slabs_wf si hsi
  have hfree := swf.freelist_all_free idx hmem
  rw [slabSlot_isLive_ne_isFree] at hlive
  rw [hfree] at hlive
  cases hlive

/-- O(1) free-list head validity: whenever `freeHead = idx :: rest`, popping `idx` in O(1)
    yields an in-bounds `.free` slot with `MAGIC_FREED` that cannot occur again in `rest`. -/
theorem allocatorInv_o1_freelist_head_valid {st : AllocatorState} (hinv : AllocatorInv st)
    {si idx : Nat} {rest : List Nat} (hsi : si < st.slabs.length)
    (hhead : st.slabs[si].freeHead = idx :: rest) :
    ∃ (hidx : idx < st.slabs[si].slots.length),
      st.slabs[si].slots[idx].isFree = true ∧
      st.slabs[si].slots[idx].hdrMagic = MAGIC_FREED ∧
      idx ∉ rest ∧
      NoDup rest := by
  have swf := hinv.slabs_wf si hsi
  have hmem : idx ∈ st.slabs[si].freeHead := by rw [hhead]; exact List.Mem.head rest
  have hidx : idx < st.slabs[si].slots.length := swf.freelist_bounds idx hmem
  have hfree : st.slabs[si].slots[idx].isFree = true := swf.freelist_all_free idx hmem
  have hnd : NoDup (idx :: rest) := by rw [← hhead]; exact swf.freelist_nodup
  have ⟨_, hwf_st⟩ := swf.slots_wf idx hidx
  have hmagic : st.slabs[si].slots[idx].hdrMagic = MAGIC_FREED := by
    cases hst : st.slabs[si].slots[idx].status with
    | live _ _ _ _ => simp [SlabSlot.isFree, hst] at hfree
    | free _ => simp [hst] at hwf_st; exact hwf_st
  exact ⟨hidx, hfree, hmagic, hnd.head_not_mem, hnd.tail⟩

/-- Every live handle has `rc ≥ 1`, `rc ≤ MAX_RC`, and an active OS VMA backing it. -/
theorem allocatorInv_live_handle_valid {st : AllocatorState} (hinv : AllocatorInv st)
    {h : AllocHandle} (hl : handleLive st h) :
    1 ≤ handleRc st h ∧ handleRc st h ≤ MAX_RC := by
  cases h with
  | slabHandle si idx =>
    rcases hl with ⟨hsi, hidx, hunmap, hlive⟩
    have swf := hinv.slabs_wf si hsi
    have ⟨_, hwf_st⟩ := swf.slots_wf idx hidx
    unfold handleRc
    simp only [hsi, ↓reduceDIte, hidx, hunmap, Bool.false_eq_true, ↓reduceIte]
    cases hst : st.slabs[si].slots[idx].status with
    | free _ => simp [SlabSlot.isLive, hst] at hlive
    | live rc _ _ _ =>
      simp only [hst] at hwf_st
      exact ⟨hwf_st.2.1, hwf_st.2.2⟩
  | largeHandle li =>
    rcases hl with ⟨hli, hact⟩
    have lwf := hinv.larges_wf li hli
    have hrc := lwf.rc_valid
    simp only [hact, ↓reduceIte] at hrc
    unfold handleRc
    simp only [hli, ↓reduceDIte, hact, ↓reduceIte]
    exact hrc

/-- Zero-leak object theorem: when `totalLiveObjects = 0`, EVERY slab has `liveSlots = 0`,
    EVERY large allocation is inactive (`active = false`), and `totalAllocs = totalFrees`. -/
theorem allocatorInv_zero_live_all_empty {st : AllocatorState} (hinv : AllocatorInv st)
    (hzero : st.totalLiveObjects = 0) :
    (∀ si (hsi : si < st.slabs.length), st.slabs[si].liveSlots = 0) ∧
    (∀ li (hli : li < st.larges.length), st.larges[li].active = false) ∧
    st.totalAllocs = st.totalFrees := by
  have htot := hinv.live_total
  rw [hzero] at htot
  have hsum0 : sumNat (fun p => p.liveSlots) st.slabs = 0 := by omega
  have hcnt0 : countPred (fun l => l.active) st.larges = 0 := by omega
  have hcons := hinv.obj_conservation
  rw [hzero] at hcons
  refine ⟨?_, ?_, by omega⟩
  · intro si hsi
    exact (sumNat_zero_iff _ st.slabs).mp hsum0 st.slabs[si] (List.getElem_mem hsi)
  · intro li hli
    exact (countPred_zero_iff _ st.larges).mp hcnt0 st.larges[li] (List.getElem_mem hli)

/-- Zero-leak OS `mmap`/`munmap` theorem: when `totalLiveObjects = 0` AND all empty slabs
    have been reclaimed (`unmapped = true`), then `vm.liveMmaps = 0` and
    `vm.totalMmaps = vm.totalMunmaps` (every single `mmap` has been balanced by `munmap`). -/
theorem allocatorInv_reclaimed_zero_vmas {st : AllocatorState} (hinv : AllocatorInv st)
    (hzero : st.totalLiveObjects = 0)
    (hrecl : ∀ si (hsi : si < st.slabs.length), st.slabs[si].unmapped = true) :
    st.vm.liveMmaps = 0 ∧ st.vm.totalMmaps = st.vm.totalMunmaps := by
  have ⟨_, hlarges_off, _⟩ := allocatorInv_zero_live_all_empty hinv hzero
  have hall_inactive : ∀ m ∈ st.vm.mappings, m.active = false := by
    intro m hmem
    have ⟨vid, hvid, heq⟩ := List.mem_iff_getElem.mp hmem
    rw [← heq]
    cases hact : st.vm.mappings[vid].active with
    | false => rfl
    | true =>
      rcases hinv.vma_owned vid hvid hact with ⟨si, hsi, _, hunmap⟩ | ⟨li, hli, _, hlact⟩
      · have htrue := hrecl si hsi
        rw [htrue] at hunmap; cases hunmap
      · have hfalse := hlarges_off li hli
        rw [hfalse] at hlact; cases hlact
  have hlive0 : st.vm.liveMmaps = 0 := by
    rw [hinv.vm_wf.live_eq_count]
    exact (countPred_zero_iff _ st.vm.mappings).mpr hall_inactive
  have hcons := hinv.vm_wf.conservation
  exact ⟨hlive0, by omega⟩

/-! ============================================================================
    PART 6: ALLOCATOR PRIMITIVES & FULL `AllocatorInv` PRESERVATION PROOFS
    ============================================================================ -/

/-- Build `n` freshly initialized free slots `[0 .. n-1]` with `MAGIC_FREED` and `scrubbed = true`. -/
def initFreeSlots (n : Nat) : List SlabSlot :=
  (List.range n).map (fun i => { slotIdx := i, hdrMagic := MAGIC_FREED, status := .free true })

theorem initFreeSlots_length (n : Nat) : (initFreeSlots n).length = n := by
  simp [initFreeSlots]

theorem initFreeSlots_getElem (n i : Nat) (hi : i < (initFreeSlots n).length) :
    (initFreeSlots n)[i] = { slotIdx := i, hdrMagic := MAGIC_FREED, status := .free true } := by
  simp [initFreeSlots]

theorem initFreeSlots_live_count (n : Nat) :
    countPred SlabSlot.isLive (initFreeSlots n) = 0 := by
  rw [countPred_zero_iff]
  intro s hs
  unfold initFreeSlots at hs
  rw [List.mem_map] at hs
  rcases hs with ⟨i, _, rfl⟩
  rfl

/-- Helper: preserving `SlabPageWF` when `vmMmap` appends a new VMA at the end of `vm.mappings`. -/
theorem slabPageWF_of_vmMmap {vm : VmSpace} {p : SlabPage} (swf : SlabPageWF vm p)
    (reqLen : Nat) (kind : VmaKind) :
    SlabPageWF (vmMmap vm reqLen kind).1 p := by
  have hvlt : p.vmaId < (vmMmap vm reqLen kind).1.mappings.length := by
    simp [vmMmap]; have := swf.vma_lt; omega
  have hget : (vmMmap vm reqLen kind).1.mappings[p.vmaId]'hvlt = vm.mappings[p.vmaId]'swf.vma_lt := by
    unfold vmMmap; dsimp only
    exact List.getElem_append_left swf.vma_lt
  refine
    { cls_lt                := swf.cls_lt
      vma_lt                := hvlt
      vma_base              := by rw [hget]; exact swf.vma_base
      vma_len               := by rw [hget]; exact swf.vma_len
      vma_kind              := by rw [hget]; exact swf.vma_kind
      vma_active            := by rw [hget]; exact swf.vma_active
      slots_len             := swf.slots_len
      slots_wf              := swf.slots_wf
      live_eq_count         := swf.live_eq_count
      freelist_nodup        := swf.freelist_nodup
      freelist_bounds       := swf.freelist_bounds
      freelist_all_free     := swf.freelist_all_free
      freelist_complete     := swf.freelist_complete
      freelist_conservation := swf.freelist_conservation
      unmapped_empty        := swf.unmapped_empty }

/-- Helper: preserving `LargeAllocWF` when `vmMmap` appends a new VMA at the end of `vm.mappings`. -/
theorem largeAllocWF_of_vmMmap {vm : VmSpace} {l : LargeAlloc} (lwf : LargeAllocWF vm l)
    (reqLen : Nat) (kind : VmaKind) :
    LargeAllocWF (vmMmap vm reqLen kind).1 l := by
  have hvlt : l.vmaId < (vmMmap vm reqLen kind).1.mappings.length := by
    simp [vmMmap]; have := lwf.vma_lt; omega
  have hget : (vmMmap vm reqLen kind).1.mappings[l.vmaId]'hvlt = vm.mappings[l.vmaId]'lwf.vma_lt := by
    unfold vmMmap; dsimp only
    exact List.getElem_append_left lwf.vma_lt
  refine
    { req_large  := lwf.req_large
      mapLen_eq  := lwf.mapLen_eq
      vma_lt     := hvlt
      vma_base   := by rw [hget]; exact lwf.vma_base
      vma_len    := by rw [hget]; exact lwf.vma_len
      vma_kind   := by rw [hget]; exact lwf.vma_kind
      vma_active := by rw [hget]; exact lwf.vma_active
      rc_valid   := lwf.rc_valid }

/-- Helper: preserving `SlabPageWF` when `vmMunmap` unmaps a *different* VMA `vid ≠ p.vmaId`. -/
theorem slabPageWF_of_vmMunmap_ne {vm vm' : VmSpace} {p : SlabPage} {vid : Nat}
    (swf : SlabPageWF vm p) (hok : vmMunmap vm vid = Except.ok vm') (hne : p.vmaId ≠ vid) :
    SlabPageWF vm' p := by
  unfold vmMunmap at hok
  split at hok
  · next hvid =>
    split at hok
    · next hact =>
      injection hok with hvm'
      subst hvm'
      have hvlt : p.vmaId < (listSet vm.mappings vid { vm.mappings[vid] with active := false }).length := by
        rw [listSet_length]; exact swf.vma_lt
      have hget : (listSet vm.mappings vid { vm.mappings[vid] with active := false })[p.vmaId]'hvlt =
          vm.mappings[p.vmaId]'swf.vma_lt :=
        listSet_getElem_ne _ _ _ _ swf.vma_lt hne
      refine
        { cls_lt                := swf.cls_lt
          vma_lt                := hvlt
          vma_base              := by dsimp only; rw [hget]; exact swf.vma_base
          vma_len               := by dsimp only; rw [hget]; exact swf.vma_len
          vma_kind              := by dsimp only; rw [hget]; exact swf.vma_kind
          vma_active            := by dsimp only; rw [hget]; exact swf.vma_active
          slots_len             := swf.slots_len
          slots_wf              := swf.slots_wf
          live_eq_count         := swf.live_eq_count
          freelist_nodup        := swf.freelist_nodup
          freelist_bounds       := swf.freelist_bounds
          freelist_all_free     := swf.freelist_all_free
          freelist_complete     := swf.freelist_complete
          freelist_conservation := swf.freelist_conservation
          unmapped_empty        := swf.unmapped_empty }
    · contradiction
  · contradiction

/-- Helper: preserving `LargeAllocWF` when `vmMunmap` unmaps a *different* VMA `vid ≠ l.vmaId`. -/
theorem largeAllocWF_of_vmMunmap_ne {vm vm' : VmSpace} {l : LargeAlloc} {vid : Nat}
    (lwf : LargeAllocWF vm l) (hok : vmMunmap vm vid = Except.ok vm') (hne : l.vmaId ≠ vid) :
    LargeAllocWF vm' l := by
  unfold vmMunmap at hok
  split at hok
  · next hvid =>
    split at hok
    · next hact =>
      injection hok with hvm'
      subst hvm'
      have hvlt : l.vmaId < (listSet vm.mappings vid { vm.mappings[vid] with active := false }).length := by
        rw [listSet_length]; exact lwf.vma_lt
      have hget : (listSet vm.mappings vid { vm.mappings[vid] with active := false })[l.vmaId]'hvlt =
          vm.mappings[l.vmaId]'lwf.vma_lt :=
        listSet_getElem_ne _ _ _ _ lwf.vma_lt hne
      refine
        { req_large  := lwf.req_large
          mapLen_eq  := lwf.mapLen_eq
          vma_lt     := hvlt
          vma_base   := by dsimp only; rw [hget]; exact lwf.vma_base
          vma_len    := by dsimp only; rw [hget]; exact lwf.vma_len
          vma_kind   := by dsimp only; rw [hget]; exact lwf.vma_kind
          vma_active := by dsimp only; rw [hget]; exact lwf.vma_active
          rc_valid   := lwf.rc_valid }
    · contradiction
  · contradiction

/-- Primitive 1: `slabCreate` — `mmap` a fresh 64 KiB slab for exact-size class `cls`
    and initialize its O(1) free-list `[0, 1, ..., slabSlotCount cls - 1]`. -/
def slabCreate (st : AllocatorState) (cls : Nat) : Except AllocErr (AllocatorState × Nat) :=
  if cls < NUM_SIZE_CLASSES then
    let res := vmMmap st.vm SLAB_BYTES (.slabPage cls)
    let page : SlabPage :=
      { vmaId     := res.2.1
        base      := res.2.2.1
        cls       := cls
        slots     := initFreeSlots (slabSlotCount cls)
        freeHead  := List.range (slabSlotCount cls)
        liveSlots := 0
        unmapped  := false }
    Except.ok ({ st with vm := res.1, slabs := st.slabs ++ [page] }, st.slabs.length)
  else
    Except.error .sizeClassMismatch

theorem slabCreate_preserves_inv {st st' : AllocatorState} {cls si : Nat}
    (hinv : AllocatorInv st) (hok : slabCreate st cls = Except.ok (st', si)) :
    AllocatorInv st' ∧
    ∃ (hsi : si < st'.slabs.length),
      (st'.slabs[si]'hsi).cls = cls ∧
      (st'.slabs[si]'hsi).unmapped = false ∧
      (st'.slabs[si]'hsi).freeHead.length > 0 := by
  unfold slabCreate at hok
  split at hok
  · next hcls =>
    injection hok with hpair
    let vm' := (vmMmap st.vm SLAB_BYTES (.slabPage cls)).1
    let page : SlabPage :=
      { vmaId := st.vm.mappings.length, base := st.vm.nextVa, cls := cls,
        slots := initFreeSlots (slabSlotCount cls), freeHead := List.range (slabSlotCount cls),
        liveSlots := 0, unmapped := false }
    have hst' : st' = { st with vm := vm', slabs := st.slabs ++ [page] } := by
      have hf := congrArg Prod.fst hpair
      dsimp only [vm', page, vmMmap] at hf ⊢
      exact hf.symm
    have hsi : si = st.slabs.length := (congrArg Prod.snd hpair).symm
    subst hst'; subst hsi
    have hvm'_wf : VmWellFormed vm' := vmMmap_preserves_wf hinv.vm_wf SLAB_BYTES (.slabPage cls)
    have hvm'_len : vm'.mappings.length = st.vm.mappings.length + 1 := by
      simp [vm', vmMmap]
    have hpage_wf : SlabPageWF vm' page := by
      have hvlt : page.vmaId < vm'.mappings.length := by
        simp [page, hvm'_len]
      have hget : vm'.mappings[page.vmaId]'hvlt =
          { vmaId := st.vm.mappings.length, base := st.vm.nextVa, len := SLAB_BYTES,
            kind := .slabPage cls, active := true, prot := PROT_RW, flags := MAP_PRIV_ANON } := by
        simp [vm', vmMmap, page, alignUpPage_slab_bytes]
      refine
        { cls_lt                := hcls
          vma_lt                := hvlt
          vma_base              := by rw [hget]
          vma_len               := by rw [hget]
          vma_kind              := by rw [hget]
          vma_active            := by rw [hget]; rfl
          slots_len             := initFreeSlots_length (slabSlotCount cls)
          slots_wf              := by
            intro i hi
            rw [initFreeSlots_getElem]
            exact ⟨rfl, rfl⟩
          live_eq_count         := (initFreeSlots_live_count (slabSlotCount cls)).symm
          freelist_nodup        := noDup_range (slabSlotCount cls)
          freelist_bounds       := by
            intro idx hmem
            rw [initFreeSlots_length]
            exact (mem_range_iff idx (slabSlotCount cls)).mp hmem
          freelist_all_free     := by
            intro idx hmem
            rw [initFreeSlots_getElem]
            rfl
          freelist_complete     := by
            intro _ i hi _
            rw [initFreeSlots_length] at hi
            exact (mem_range_iff i (slabSlotCount cls)).mpr hi
          freelist_conservation := by
            intro _
            simp [page, initFreeSlots_length]
          unmapped_empty        := by intro h; cases h }
    have hinv' : AllocatorInv { st with vm := vm', slabs := st.slabs ++ [page] } := by
      refine ⟨hvm'_wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < st.slabs.length
        · rw [List.getElem_append_left hlt]
          exact slabPageWF_of_vmMmap (hinv.slabs_wf i hlt) SLAB_BYTES (.slabPage cls)
        · have heq : i = st.slabs.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp [hpage_wf]
      · intro i j hi hj heq
        dsimp only at hi hj heq
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hilt : i < st.slabs.length
        · by_cases hjlt : j < st.slabs.length
          · rw [List.getElem_append_left hilt, List.getElem_append_left hjlt] at heq
            exact hinv.slabs_vma_inj i j hilt hjlt heq
          · have hjeq : j = st.slabs.length := by omega
            subst hjeq
            rw [List.getElem_append_left hilt, List.getElem_append_right (Nat.le_refl _)] at heq
            simp only [Nat.sub_self, List.getElem_cons_zero] at heq
            have hvlt := (hinv.slabs_wf i hilt).vma_lt
            simp only [page] at heq; omega
        · have hieq : i = st.slabs.length := by omega
          subst hieq
          by_cases hjlt : j < st.slabs.length
          · rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left hjlt] at heq
            simp only [Nat.sub_self, List.getElem_cons_zero] at heq
            have hvlt := (hinv.slabs_wf j hjlt).vma_lt
            simp only [page] at heq; omega
          · omega
      · intro li hli
        dsimp only at hli ⊢
        exact largeAllocWF_of_vmMmap (hinv.larges_wf li hli) SLAB_BYTES (.slabPage cls)
      · exact hinv.larges_vma_inj
      · intro si' li hsi' hli
        dsimp only at hsi' hli ⊢
        simp only [List.length_append, List.length_singleton] at hsi'
        by_cases hlt : si' < st.slabs.length
        · rw [List.getElem_append_left hlt]
          exact hinv.slab_large_vma_disj si' li hlt hli
        · have heq : si' = st.slabs.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero, page]
          have hvlt := (hinv.larges_wf li hli).vma_lt
          omega
      · intro vid hvid hact
        dsimp only at hvid hact ⊢
        rw [hvm'_len] at hvid
        by_cases hlt : vid < st.vm.mappings.length
        · have hget : vm'.mappings[vid]'(by rw [hvm'_len]; omega) = st.vm.mappings[vid] := by
            unfold vm' vmMmap; dsimp only; exact List.getElem_append_left hlt
          rw [hget] at hact
          rcases hinv.vma_owned vid hlt hact with ⟨si', hsi', hv, hu⟩ | ⟨li', hli', hv, ha⟩
          · left
            refine ⟨si', by simp; omega, ?_, ?_⟩
            · rw [List.getElem_append_left hsi']; exact hv
            · rw [List.getElem_append_left hsi']; exact hu
          · right
            exact ⟨li', hli', hv, ha⟩
        · have heq : vid = st.vm.mappings.length := by omega
          subst heq
          left
          refine ⟨st.slabs.length, by simp, ?_, ?_⟩
          · simp [page]
          · simp [page]
      · dsimp only
        rw [sumNat_append]
        simp [sumNat, page, hinv.live_total]
      · exact hinv.obj_conservation
    refine ⟨hinv', ⟨by simp, ?_, ?_, ?_⟩⟩
    · simp [page]
    · simp [page]
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, page, List.length_range]
      exact slabSlotCount_pos hcls
  · contradiction

/-- Primitive 2: `slabPopAlloc` — O(1) allocation by popping the head of `freeHead`
    from an active slab `si`, stamping `MAGIC_LIVE` and `rc = 1`. -/
def slabPopAlloc (st : AllocatorState) (si : Nat)
    (kind : RtObjKind) (payload : Nat) (cryptosafe : Bool) :
    Except AllocErr (AllocatorState × AllocHandle) :=
  if hsi : si < st.slabs.length then
    if st.slabs[si].unmapped then
      Except.error .useAfterFree
    else
      match st.slabs[si].freeHead with
      | [] => Except.error .outOfSlots
      | idx :: rest =>
        if idx < st.slabs[si].slots.length then
          let newSlot : SlabSlot :=
            { slotIdx  := idx
              hdrMagic := MAGIC_LIVE
              status   := .live 1 kind payload cryptosafe }
          let p' : SlabPage :=
            { st.slabs[si] with
              slots     := listSet st.slabs[si].slots idx newSlot
              freeHead  := rest
              liveSlots := st.slabs[si].liveSlots + 1 }
          Except.ok
            ({ st with
               slabs            := listSet st.slabs si p'
               totalLiveObjects := st.totalLiveObjects + 1
               totalAllocs      := st.totalAllocs + 1 },
             .slabHandle si idx)
        else
          Except.error .invalidHandle
  else
    Except.error .invalidHandle

theorem slabPopAlloc_preserves_inv {st st' : AllocatorState} {si : Nat}
    {kind : RtObjKind} {payload : Nat} {cryptosafe : Bool} {h : AllocHandle}
    (hinv : AllocatorInv st)
    (hok : slabPopAlloc st si kind payload cryptosafe = Except.ok (st', h)) :
    AllocatorInv st' ∧ handleLive st' h ∧ handleRc st' h = 1 := by
  unfold slabPopAlloc at hok
  split at hok
  · next hsi =>
    split at hok
    · contradiction
    · next hunmap =>
      have hunmap_f : st.slabs[si].unmapped = false := by
        cases hu : st.slabs[si].unmapped <;> simp_all
      cases hfh : st.slabs[si].freeHead with
      | nil => simp [hfh] at hok
      | cons idx rest =>
        simp only [hfh] at hok
        split at hok
        · next hidx =>
          injection hok with hpair
          let newSlot : SlabSlot :=
            { slotIdx := idx, hdrMagic := MAGIC_LIVE, status := .live 1 kind payload cryptosafe }
          let p' : SlabPage :=
            { st.slabs[si] with
              slots := listSet st.slabs[si].slots idx newSlot,
              freeHead := rest,
              liveSlots := st.slabs[si].liveSlots + 1 }
          have hst' : st' = { st with
              slabs := listSet st.slabs si p',
              totalLiveObjects := st.totalLiveObjects + 1,
              totalAllocs := st.totalAllocs + 1 } := (congrArg Prod.fst hpair).symm
          have hh : h = .slabHandle si idx := (congrArg Prod.snd hpair).symm
          subst hst'; subst hh
          have swf := hinv.slabs_wf si hsi
          have ⟨_, hfree_idx, _, hidx_not_rest, hnd_rest⟩ :=
            allocatorInv_o1_freelist_head_valid hinv hsi hfh
          have hlive_idx_f : st.slabs[si].slots[idx].isLive = false := by
            rw [slabSlot_isLive_ne_isFree, hfree_idx]; rfl
          have hp'_wf : SlabPageWF st.vm p' := by
            have hcnt := countPred_listSet SlabSlot.isLive st.slabs[si].slots idx newSlot hidx
            simp only [hlive_idx_f, Bool.false_eq_true, ↓reduceIte] at hcnt
            have hnew_live : newSlot.isLive = true := rfl
            simp only [hnew_live, ↓reduceIte] at hcnt
            refine
              { cls_lt                := swf.cls_lt
                vma_lt                := swf.vma_lt
                vma_base              := swf.vma_base
                vma_len               := swf.vma_len
                vma_kind              := swf.vma_kind
                vma_active            := swf.vma_active
                slots_len             := by dsimp only [p']; rw [listSet_length]; exact swf.slots_len
                slots_wf              := by
                  intro i hi
                  dsimp only [p'] at hi ⊢
                  have hi' : i < st.slabs[si].slots.length := by rw [listSet_length] at hi; exact hi
                  by_cases heq : i = idx
                  · subst heq
                    rw [listSet_getElem_eq _ _ _ hi']
                    exact ⟨rfl, rfl, Nat.le_refl 1, by decide⟩
                  · rw [listSet_getElem_ne _ _ _ _ hi' heq]
                    exact swf.slots_wf i hi'
                live_eq_count         := by
                  dsimp only [p']
                  rw [swf.live_eq_count]; omega
                freelist_nodup        := hnd_rest
                freelist_bounds       := by
                  intro k hmem
                  dsimp only [p']
                  rw [listSet_length]
                  exact swf.freelist_bounds k (by rw [hfh]; exact List.Mem.tail idx hmem)
                freelist_all_free     := by
                  intro k hmem
                  have hk_lt : k < st.slabs[si].slots.length :=
                    swf.freelist_bounds k (by rw [hfh]; exact List.Mem.tail idx hmem)
                  have hne : k ≠ idx := fun heq => hidx_not_rest (heq ▸ hmem)
                  dsimp only [p']
                  rw [listSet_getElem_ne _ _ _ _ hk_lt hne]
                  exact swf.freelist_all_free k (by rw [hfh]; exact List.Mem.tail idx hmem)
                freelist_complete     := by
                  intro _ i hi hfr
                  dsimp only [p'] at hi hfr ⊢
                  have hi' : i < st.slabs[si].slots.length := by rw [listSet_length] at hi; exact hi
                  by_cases heq : i = idx
                  · subst heq
                    rw [listSet_getElem_eq _ _ _ hi'] at hfr
                    cases hfr
                  · rw [listSet_getElem_ne _ _ _ _ hi' heq] at hfr
                    have hmem := swf.freelist_complete hunmap_f i hi' hfr
                    rw [hfh] at hmem
                    cases hmem with
                    | head => exact absurd rfl heq
                    | tail _ htl => exact htl
                freelist_conservation := by
                  intro hu
                  have hcons := swf.freelist_conservation hu
                  rw [hfh, List.length_cons] at hcons
                  dsimp only [p']
                  rw [listSet_length]
                  omega
                unmapped_empty        := by
                  intro hu; dsimp only [p'] at hu; rw [hunmap_f] at hu; cases hu }
          have hsum := sumNat_listSet (fun p : SlabPage => p.liveSlots) st.slabs si p' hsi
          have hinv' : AllocatorInv { st with
              slabs := listSet st.slabs si p',
              totalLiveObjects := st.totalLiveObjects + 1,
              totalAllocs := st.totalAllocs + 1 } := by
            refine ⟨hinv.vm_wf, ?_, ?_, hinv.larges_wf, hinv.larges_vma_inj, ?_, ?_, ?_, ?_⟩
            · intro i hi
              dsimp only at hi ⊢
              have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
              by_cases heq : i = si
              · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hp'_wf
              · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hinv.slabs_wf i hi'
            · intro i j hi hj hvma
              dsimp only at hi hj hvma
              have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
              have hj' : j < st.slabs.length := by rw [listSet_length] at hj; exact hj
              have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
                by_cases heq : i = si
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              have hvj : (listSet st.slabs si p')[j].vmaId = st.slabs[j].vmaId := by
                by_cases heq : j = si
                · subst heq; rw [listSet_getElem_eq _ _ _ hj']
                · rw [listSet_getElem_ne _ _ _ _ hj' heq]
              rw [hvi, hvj] at hvma
              exact hinv.slabs_vma_inj i j hi' hj' hvma
            · intro i li hi hli
              dsimp only at hi hli ⊢
              have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
              have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
                by_cases heq : i = si
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              rw [hvi]; exact hinv.slab_large_vma_disj i li hi' hli
            · intro vid hvid hact
              dsimp only at hvid hact ⊢
              rcases hinv.vma_owned vid hvid hact with ⟨i, hi, hv, hu⟩ | ⟨li, hli, hv, ha⟩
              · left
                refine ⟨i, by rw [listSet_length]; exact hi, ?_, ?_⟩
                · by_cases heq : i = si
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hv
                  · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hv
                · by_cases heq : i = si
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hu
                  · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hu
              · right; exact ⟨li, hli, hv, ha⟩
            · dsimp only
              have htot := hinv.live_total
              have hpl : p'.liveSlots = st.slabs[si].liveSlots + 1 := rfl
              omega
            · dsimp only
              have := hinv.obj_conservation
              omega
          have hsi' : si < (listSet st.slabs si p').length := by rw [listSet_length]; exact hsi
          have hidx' : idx < (listSet st.slabs si p')[si].slots.length := by
            rw [listSet_getElem_eq _ _ _ hsi]
            dsimp only [p']; rw [listSet_length]; exact hidx
          refine ⟨hinv', ?_, ?_⟩
          · refine ⟨hsi', hidx', ?_, ?_⟩
            · dsimp only; rw [listSet_getElem_eq _ _ _ hsi]; exact hunmap_f
            · dsimp only
              simp only [listSet_getElem_eq _ _ _ hsi, p', listSet_getElem_eq _ _ _ hidx]
              rfl
          · unfold handleRc
            dsimp only
            simp only [listSet_length, hsi, ↓reduceDIte, listSet_getElem_eq _ _ _ hsi, p',
                       hunmap_f, Bool.false_eq_true, ↓reduceIte, hidx,
                       listSet_getElem_eq _ _ _ hidx]
            rfl
        · contradiction
  · contradiction

/-- Primitive 3: `slabPushFree` — O(1) deallocation pushing `idx` onto `freeHead`,
    stamping `MAGIC_FREED` and scrubbing payload (`scrubbed = true`).
    Requires `rc = 1`; fails closed with `.doubleFree` on freed slots. -/
def slabPushFree (st : AllocatorState) (si idx : Nat) : Except AllocErr AllocatorState :=
  if hsi : si < st.slabs.length then
    if st.slabs[si].unmapped then
      Except.error .doubleFree
    else if hidx : idx < st.slabs[si].slots.length then
      match st.slabs[si].slots[idx].status with
      | .free _ => Except.error .doubleFree
      | .live rc _ _ _ =>
        if rc = 1 then
          let freedSlot : SlabSlot :=
            { slotIdx  := idx
              hdrMagic := MAGIC_FREED
              status   := .free true }
          let p' : SlabPage :=
            { st.slabs[si] with
              slots     := listSet st.slabs[si].slots idx freedSlot
              freeHead  := idx :: st.slabs[si].freeHead
              liveSlots := st.slabs[si].liveSlots - 1 }
          Except.ok
            { st with
              slabs            := listSet st.slabs si p'
              totalLiveObjects := st.totalLiveObjects - 1
              totalFrees       := st.totalFrees + 1 }
        else
          Except.error .invalidHandle
    else
      Except.error .invalidHandle
  else
    Except.error .invalidHandle

theorem slabPushFree_preserves_inv {st st' : AllocatorState} {si idx : Nat}
    (hinv : AllocatorInv st) (hok : slabPushFree st si idx = Except.ok st') :
    AllocatorInv st' ∧ ¬ handleLive st' (.slabHandle si idx) := by
  unfold slabPushFree at hok
  split at hok
  · next hsi =>
    split at hok
    · contradiction
    · next hunmap =>
      have hunmap_f : st.slabs[si].unmapped = false := by
        cases hu : st.slabs[si].unmapped <;> simp_all
      split at hok
      · next hidx =>
        cases hst_slot : st.slabs[si].slots[idx].status with
        | free _ => simp [hst_slot] at hok
        | live rc kind payload cs =>
          simp only [hst_slot] at hok
          split at hok
          · next hrc1 =>
            injection hok with hst'
            subst hst'
            let freedSlot : SlabSlot :=
              { slotIdx := idx, hdrMagic := MAGIC_FREED, status := .free true }
            let p' : SlabPage :=
              { st.slabs[si] with
                slots := listSet st.slabs[si].slots idx freedSlot,
                freeHead := idx :: st.slabs[si].freeHead,
                liveSlots := st.slabs[si].liveSlots - 1 }
            have swf := hinv.slabs_wf si hsi
            have hlive_idx : st.slabs[si].slots[idx].isLive = true := by
              simp [SlabSlot.isLive, hst_slot]
            have hnot_in_fh : idx ∉ st.slabs[si].freeHead :=
              allocatorInv_live_not_in_freelist hinv hsi hidx hlive_idx
            have hlive_pos : st.slabs[si].liveSlots ≥ 1 := by
              rw [swf.live_eq_count]
              exact countPred_pos_of_mem (List.getElem_mem hidx) hlive_idx
            have hcnt := countPred_listSet SlabSlot.isLive st.slabs[si].slots idx freedSlot hidx
            simp only [hlive_idx, ↓reduceIte] at hcnt
            have hfreed_not_live : freedSlot.isLive = false := rfl
            simp only [hfreed_not_live, Bool.false_eq_true, ↓reduceIte] at hcnt
            have hp'_wf : SlabPageWF st.vm p' := by
              refine
                { cls_lt                := swf.cls_lt
                  vma_lt                := swf.vma_lt
                  vma_base              := swf.vma_base
                  vma_len               := swf.vma_len
                  vma_kind              := swf.vma_kind
                  vma_active            := swf.vma_active
                  slots_len             := by dsimp only [p']; rw [listSet_length]; exact swf.slots_len
                  slots_wf              := by
                    intro i hi
                    dsimp only [p'] at hi ⊢
                    have hi' : i < st.slabs[si].slots.length := by rw [listSet_length] at hi; exact hi
                    by_cases heq : i = idx
                    · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact ⟨rfl, rfl⟩
                    · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact swf.slots_wf i hi'
                  live_eq_count         := by
                    dsimp only [p']; rw [swf.live_eq_count]; omega
                  freelist_nodup        := NoDup.cons hnot_in_fh swf.freelist_nodup
                  freelist_bounds       := by
                    intro k hmem
                    dsimp only [p'] at hmem ⊢
                    rw [listSet_length]
                    cases hmem with
                    | head => exact hidx
                    | tail _ htl => exact swf.freelist_bounds k htl
                  freelist_all_free     := by
                    intro k hmem
                    dsimp only [p'] at hmem ⊢
                    cases hmem with
                    | head =>
                      rw [listSet_getElem_eq _ _ _ hidx]
                      rfl
                    | tail _ htl =>
                      have hk_lt : k < st.slabs[si].slots.length := swf.freelist_bounds k htl
                      have hne : k ≠ idx := fun heq => hnot_in_fh (heq ▸ htl)
                      rw [listSet_getElem_ne _ _ _ _ hk_lt hne]
                      exact swf.freelist_all_free k htl
                  freelist_complete     := by
                    intro _ i hi hfr
                    dsimp only [p'] at hi hfr ⊢
                    have hi' : i < st.slabs[si].slots.length := by rw [listSet_length] at hi; exact hi
                    by_cases heq : i = idx
                    · subst heq; exact List.Mem.head _
                    · rw [listSet_getElem_ne _ _ _ _ hi' heq] at hfr
                      exact List.Mem.tail idx (swf.freelist_complete hunmap_f i hi' hfr)
                  freelist_conservation := by
                    intro hu
                    have hcons := swf.freelist_conservation hu
                    dsimp only [p']
                    rw [listSet_length, List.length_cons]
                    omega
                  unmapped_empty        := by
                    intro hu; dsimp only [p'] at hu; rw [hunmap_f] at hu; cases hu }
            have hsum := sumNat_listSet (fun p : SlabPage => p.liveSlots) st.slabs si p' hsi
            have htot_pos : st.totalLiveObjects ≥ 1 := by
              rw [hinv.live_total]
              have hge := sumNat_ge_getElem (fun p : SlabPage => p.liveSlots) st.slabs si hsi
              omega
            have hinv' : AllocatorInv { st with
                slabs := listSet st.slabs si p',
                totalLiveObjects := st.totalLiveObjects - 1,
                totalFrees := st.totalFrees + 1 } := by
              refine ⟨hinv.vm_wf, ?_, ?_, hinv.larges_wf, hinv.larges_vma_inj, ?_, ?_, ?_, ?_⟩
              · intro i hi
                dsimp only at hi ⊢
                have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
                by_cases heq : i = si
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hp'_wf
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hinv.slabs_wf i hi'
              · intro i j hi hj hvma
                dsimp only at hi hj hvma
                have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
                have hj' : j < st.slabs.length := by rw [listSet_length] at hj; exact hj
                have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
                  by_cases heq : i = si
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                  · rw [listSet_getElem_ne _ _ _ _ hi' heq]
                have hvj : (listSet st.slabs si p')[j].vmaId = st.slabs[j].vmaId := by
                  by_cases heq : j = si
                  · subst heq; rw [listSet_getElem_eq _ _ _ hj']
                  · rw [listSet_getElem_ne _ _ _ _ hj' heq]
                rw [hvi, hvj] at hvma
                exact hinv.slabs_vma_inj i j hi' hj' hvma
              · intro i li hi hli
                dsimp only at hi hli ⊢
                have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
                have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
                  by_cases heq : i = si
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                  · rw [listSet_getElem_ne _ _ _ _ hi' heq]
                rw [hvi]; exact hinv.slab_large_vma_disj i li hi' hli
              · intro vid hvid hact
                dsimp only at hvid hact ⊢
                rcases hinv.vma_owned vid hvid hact with ⟨i, hi, hv, hu⟩ | ⟨li, hli, hv, ha⟩
                · left
                  refine ⟨i, by rw [listSet_length]; exact hi, ?_, ?_⟩
                  · by_cases heq : i = si
                    · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hv
                    · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hv
                  · by_cases heq : i = si
                    · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hu
                    · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hu
                · right; exact ⟨li, hli, hv, ha⟩
              · dsimp only
                have htot := hinv.live_total
                have hpl : p'.liveSlots = st.slabs[si].liveSlots - 1 := rfl
                omega
              · dsimp only
                have := hinv.obj_conservation
                omega
            refine ⟨hinv', ?_⟩
            intro ⟨_, _, _, hlive'⟩
            dsimp only at hlive'
            simp only [listSet_getElem_eq _ _ _ hsi, listSet_getElem_eq _ _ _ hidx] at hlive'
            cases hlive'
          · contradiction
      · contradiction
  · contradiction

/-- Zero double-free theorem: freeing an already-freed slab slot always fails closed with `.doubleFree`. -/
theorem slabPushFree_no_double_free {st st' : AllocatorState} {si idx : Nat}
    (hok : slabPushFree st si idx = Except.ok st') :
    slabPushFree st' si idx = Except.error .doubleFree := by
  unfold slabPushFree at hok
  split at hok
  · next hsi =>
    split at hok
    · contradiction
    · next hunmap =>
      split at hok
      · next hidx =>
        cases hst_slot : st.slabs[si].slots[idx].status with
        | free _ => simp [hst_slot] at hok
        | live rc _ _ _ =>
          simp only [hst_slot] at hok
          split at hok
          · injection hok with hst'
            subst hst'
            unfold slabPushFree
            have hunmap_f : st.slabs[si].unmapped = false := by
              cases hu : st.slabs[si].unmapped <;> simp_all
            simp only [listSet_length, hsi, ↓reduceDIte, listSet_getElem_eq _ _ _ hsi,
                       hunmap_f, Bool.false_eq_true, ↓reduceIte, hidx, listSet_getElem_eq _ _ _ hidx]
          · contradiction
      · contradiction
  · contradiction

/-- Primitive 4: `slabReclaimMunmap` — return an empty (`liveSlots = 0`) slab page to Linux
    via `munmap`, marking `unmapped = true` and clearing `freeHead`.
    Fails closed with `.slabNotEmpty` if any live object still resides in the slab. -/
def slabReclaimMunmap (st : AllocatorState) (si : Nat) : Except AllocErr AllocatorState :=
  if hsi : si < st.slabs.length then
    if st.slabs[si].unmapped then
      Except.error .doubleMunmap
    else if st.slabs[si].liveSlots ≠ 0 then
      Except.error .slabNotEmpty
    else
      match vmMunmap st.vm st.slabs[si].vmaId with
      | Except.error e => Except.error e
      | Except.ok vm' =>
        let p' : SlabPage := { st.slabs[si] with freeHead := [], unmapped := true }
        Except.ok { st with vm := vm', slabs := listSet st.slabs si p' }
  else
    Except.error .invalidHandle

theorem slabReclaimMunmap_preserves_inv {st st' : AllocatorState} {si : Nat}
    (hinv : AllocatorInv st) (hok : slabReclaimMunmap st si = Except.ok st') :
    AllocatorInv st' ∧ st'.vm.liveMmaps + 1 = st.vm.liveMmaps := by
  unfold slabReclaimMunmap at hok
  split at hok
  · next hsi =>
    split at hok
    · contradiction
    · next hunmap =>
      have hunmap_f : st.slabs[si].unmapped = false := by
        cases hu : st.slabs[si].unmapped <;> simp_all
      split at hok
      · contradiction
      · next hzero =>
        have hlive0 : st.slabs[si].liveSlots = 0 := by omega
        cases hmun : vmMunmap st.vm st.slabs[si].vmaId with
        | error e => simp [hmun] at hok
        | ok vm' =>
          simp only [hmun] at hok
          injection hok with hst'
          subst hst'
          let p' : SlabPage := { st.slabs[si] with freeHead := [], unmapped := true }
          have swf := hinv.slabs_wf si hsi
          have hvm'_wf : VmWellFormed vm' := vmMunmap_preserves_wf hinv.vm_wf hmun
          have hvm_unmap_eq : vm' = { st.vm with
              mappings := listSet st.vm.mappings st.slabs[si].vmaId
                { st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt with active := false },
              liveMmaps := st.vm.liveMmaps - 1,
              totalMunmaps := st.vm.totalMunmaps + 1 } := by
            unfold vmMunmap at hmun
            simp only [swf.vma_lt, ↓reduceDIte] at hmun
            have hact : (st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt).active = true := by
              rw [swf.vma_active, hunmap_f]; rfl
            simp only [hact, ↓reduceIte] at hmun
            injection hmun with heq
            exact heq.symm
          have hlive_vma_pos : st.vm.liveMmaps ≥ 1 := by
            rw [hinv.vm_wf.live_eq_count]
            have hact : (st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt).active = true := by
              rw [swf.vma_active, hunmap_f]; rfl
            exact countPred_pos_of_mem (List.getElem_mem swf.vma_lt) hact
          subst hvm_unmap_eq
          have hp'_wf : SlabPageWF { st.vm with
              mappings := listSet st.vm.mappings st.slabs[si].vmaId
                { st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt with active := false },
              liveMmaps := st.vm.liveMmaps - 1,
              totalMunmaps := st.vm.totalMunmaps + 1 } p' := by
            have hvlt : p'.vmaId < (listSet st.vm.mappings st.slabs[si].vmaId
                { st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt with active := false }).length := by
              dsimp only [p']; rw [listSet_length]; exact swf.vma_lt
            have hget : (listSet st.vm.mappings st.slabs[si].vmaId
                { st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt with active := false })[p'.vmaId]'hvlt =
                { st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt with active := false } := by
              dsimp only [p']; exact listSet_getElem_eq _ _ _ swf.vma_lt
            refine
              { cls_lt                := swf.cls_lt
                vma_lt                := hvlt
                vma_base              := by rw [hget]; exact swf.vma_base
                vma_len               := by rw [hget]; exact swf.vma_len
                vma_kind              := by rw [hget]; exact swf.vma_kind
                vma_active            := by rw [hget]; rfl
                slots_len             := swf.slots_len
                slots_wf              := swf.slots_wf
                live_eq_count         := swf.live_eq_count
                freelist_nodup        := NoDup.nil
                freelist_bounds       := by intro idx hmem; cases hmem
                freelist_all_free     := by intro idx hmem; cases hmem
                freelist_complete     := by intro h; cases h
                freelist_conservation := by intro h; cases h
                unmapped_empty        := by intro _; exact ⟨hlive0, rfl⟩ }
          have hsum := sumNat_listSet (fun p : SlabPage => p.liveSlots) st.slabs si p' hsi
          have hinv' : AllocatorInv { st with
              vm := { st.vm with
                mappings := listSet st.vm.mappings st.slabs[si].vmaId
                  { st.vm.mappings[st.slabs[si].vmaId]'swf.vma_lt with active := false },
                liveMmaps := st.vm.liveMmaps - 1,
                totalMunmaps := st.vm.totalMunmaps + 1 },
              slabs := listSet st.slabs si p' } := by
            refine ⟨hvm'_wf, ?_, ?_, ?_, hinv.larges_vma_inj, ?_, ?_, ?_, ?_⟩
            · intro i hi
              dsimp only at hi ⊢
              have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
              by_cases heq : i = si
              · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hp'_wf
              · rw [listSet_getElem_ne _ _ _ _ hi' heq]
                have hvne : st.slabs[i].vmaId ≠ st.slabs[si].vmaId :=
                  fun hveq => heq (hinv.slabs_vma_inj i si hi' hsi hveq)
                exact slabPageWF_of_vmMunmap_ne (hinv.slabs_wf i hi') hmun hvne
            · intro i j hi hj hvma
              dsimp only at hi hj hvma
              have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
              have hj' : j < st.slabs.length := by rw [listSet_length] at hj; exact hj
              have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
                by_cases heq : i = si
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              have hvj : (listSet st.slabs si p')[j].vmaId = st.slabs[j].vmaId := by
                by_cases heq : j = si
                · subst heq; rw [listSet_getElem_eq _ _ _ hj']
                · rw [listSet_getElem_ne _ _ _ _ hj' heq]
              rw [hvi, hvj] at hvma
              exact hinv.slabs_vma_inj i j hi' hj' hvma
            · intro li hli
              dsimp only at hli ⊢
              have hvne : st.larges[li].vmaId ≠ st.slabs[si].vmaId :=
                Ne.symm (hinv.slab_large_vma_disj si li hsi hli)
              exact largeAllocWF_of_vmMunmap_ne (hinv.larges_wf li hli) hmun hvne
            · intro i li hi hli
              dsimp only at hi hli ⊢
              have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
              have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
                by_cases heq : i = si
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              rw [hvi]; exact hinv.slab_large_vma_disj i li hi' hli
            · intro vid hvid hact
              dsimp only at hvid hact ⊢
              have hvid' : vid < st.vm.mappings.length := by
                rw [listSet_length] at hvid; exact hvid
              have hvne : vid ≠ st.slabs[si].vmaId := by
                intro heq; subst heq
                rw [listSet_getElem_eq _ _ _ swf.vma_lt] at hact
                cases hact
              have hact_old : st.vm.mappings[vid].active = true := by
                rw [listSet_getElem_ne _ _ _ _ hvid' hvne] at hact
                exact hact
              rcases hinv.vma_owned vid hvid' hact_old with ⟨i, hi, hv, hu⟩ | ⟨li, hli, hv, ha⟩
              · have hine : i ≠ si := fun heq => by subst heq; exact hvne hv.symm
                left
                refine ⟨i, by rw [listSet_length]; exact hi, ?_, ?_⟩
                · rw [listSet_getElem_ne _ _ _ _ hi hine]; exact hv
                · rw [listSet_getElem_ne _ _ _ _ hi hine]; exact hu
              · right; exact ⟨li, hli, hv, ha⟩
            · dsimp only
              have htot := hinv.live_total
              have hpl : p'.liveSlots = st.slabs[si].liveSlots := rfl
              omega
            · exact hinv.obj_conservation
          refine ⟨hinv', ?_⟩
          dsimp only; omega
  · contradiction

/-- Primitive 5: `largeMmapAlloc` — direct page-aligned `mmap` allocation for requests
    strictly larger than `MAX_SLAB_OBJ_BYTES` (`4096` bytes). -/
def largeMmapAlloc (st : AllocatorState) (reqBytes : Nat)
    (kind : RtObjKind) (payload : Nat) (cryptosafe : Bool) :
    Except AllocErr (AllocatorState × AllocHandle) :=
  if reqBytes > MAX_SLAB_OBJ_BYTES then
    let res := vmMmap st.vm reqBytes (.largeDirect reqBytes)
    let entry : LargeAlloc :=
      { vmaId := res.2.1, base := res.2.2.1, reqBytes := reqBytes, mapLen := res.2.2.2,
        rc := 1, kind := kind, payload := payload, cryptosafe := cryptosafe, active := true }
    Except.ok
      ({ st with
         vm := res.1,
         larges := st.larges ++ [entry],
         totalLiveObjects := st.totalLiveObjects + 1,
         totalAllocs := st.totalAllocs + 1 },
       .largeHandle st.larges.length)
  else
    Except.error .sizeClassMismatch

theorem largeMmapAlloc_preserves_inv {st st' : AllocatorState} {reqBytes : Nat}
    {kind : RtObjKind} {payload : Nat} {cryptosafe : Bool} {h : AllocHandle}
    (hinv : AllocatorInv st)
    (hok : largeMmapAlloc st reqBytes kind payload cryptosafe = Except.ok (st', h)) :
    AllocatorInv st' ∧ handleLive st' h ∧ handleRc st' h = 1 := by
  unfold largeMmapAlloc at hok
  split at hok
  · next hgt =>
    injection hok with hpair
    let vm' := (vmMmap st.vm reqBytes (.largeDirect reqBytes)).1
    let entry : LargeAlloc :=
      { vmaId := st.vm.mappings.length, base := st.vm.nextVa, reqBytes := reqBytes,
        mapLen := alignUpPage reqBytes, rc := 1, kind := kind, payload := payload,
        cryptosafe := cryptosafe, active := true }
    have hst' : st' = { st with
        vm := vm', larges := st.larges ++ [entry],
        totalLiveObjects := st.totalLiveObjects + 1, totalAllocs := st.totalAllocs + 1 } := by
      have hf := congrArg Prod.fst hpair
      dsimp only [vm', entry, vmMmap] at hf ⊢
      exact hf.symm
    have hh : h = .largeHandle st.larges.length := (congrArg Prod.snd hpair).symm
    subst hst'; subst hh
    have hvm'_wf : VmWellFormed vm' := vmMmap_preserves_wf hinv.vm_wf reqBytes (.largeDirect reqBytes)
    have hvm'_len : vm'.mappings.length = st.vm.mappings.length + 1 := by
      simp [vm', vmMmap]
    have hentry_wf : LargeAllocWF vm' entry := by
      have hvlt : entry.vmaId < vm'.mappings.length := by simp [entry, hvm'_len]
      have hget : vm'.mappings[entry.vmaId]'hvlt =
          { vmaId := st.vm.mappings.length, base := st.vm.nextVa, len := alignUpPage reqBytes,
            kind := .largeDirect reqBytes, active := true, prot := PROT_RW, flags := MAP_PRIV_ANON } := by
        simp [vm', vmMmap, entry]
      refine
        { req_large  := hgt
          mapLen_eq  := rfl
          vma_lt     := hvlt
          vma_base   := by rw [hget]
          vma_len    := by rw [hget]
          vma_kind   := by rw [hget]
          vma_active := by rw [hget]
          rc_valid   := by show 1 ≤ 1 ∧ 1 ≤ MAX_RC; exact ⟨Nat.le_refl 1, by decide⟩ }
    have hinv' : AllocatorInv { st with
        vm := vm', larges := st.larges ++ [entry],
        totalLiveObjects := st.totalLiveObjects + 1, totalAllocs := st.totalAllocs + 1 } := by
      refine ⟨hvm'_wf, ?_, hinv.slabs_vma_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro si hsi
        exact slabPageWF_of_vmMmap (hinv.slabs_wf si hsi) reqBytes (.largeDirect reqBytes)
      · intro li hli
        dsimp only at hli ⊢
        simp only [List.length_append, List.length_singleton] at hli
        by_cases hlt : li < st.larges.length
        · rw [List.getElem_append_left hlt]
          exact largeAllocWF_of_vmMmap (hinv.larges_wf li hlt) reqBytes (.largeDirect reqBytes)
        · have heq : li = st.larges.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp [hentry_wf]
      · intro i j hi hj heq
        dsimp only at hi hj heq
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hilt : i < st.larges.length
        · by_cases hjlt : j < st.larges.length
          · rw [List.getElem_append_left hilt, List.getElem_append_left hjlt] at heq
            exact hinv.larges_vma_inj i j hilt hjlt heq
          · have hjeq : j = st.larges.length := by omega
            subst hjeq
            rw [List.getElem_append_left hilt, List.getElem_append_right (Nat.le_refl _)] at heq
            simp only [Nat.sub_self, List.getElem_cons_zero, entry] at heq
            have := (hinv.larges_wf i hilt).vma_lt; omega
        · have hieq : i = st.larges.length := by omega
          subst hieq
          by_cases hjlt : j < st.larges.length
          · rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left hjlt] at heq
            simp only [Nat.sub_self, List.getElem_cons_zero, entry] at heq
            have := (hinv.larges_wf j hjlt).vma_lt; omega
          · omega
      · intro si li hsi hli
        dsimp only at hli ⊢
        simp only [List.length_append, List.length_singleton] at hli
        by_cases hlt : li < st.larges.length
        · rw [List.getElem_append_left hlt]
          exact hinv.slab_large_vma_disj si li hsi hlt
        · have heq : li = st.larges.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero, entry]
          have := (hinv.slabs_wf si hsi).vma_lt; omega
      · intro vid hvid hact
        dsimp only at hvid hact ⊢
        rw [hvm'_len] at hvid
        by_cases hlt : vid < st.vm.mappings.length
        · have hget : vm'.mappings[vid]'(by rw [hvm'_len]; omega) = st.vm.mappings[vid] := by
            unfold vm' vmMmap; dsimp only; exact List.getElem_append_left hlt
          rw [hget] at hact
          rcases hinv.vma_owned vid hlt hact with ⟨si, hsi, hv, hu⟩ | ⟨li, hli, hv, ha⟩
          · left; exact ⟨si, hsi, hv, hu⟩
          · right
            refine ⟨li, by simp; omega, ?_, ?_⟩
            · rw [List.getElem_append_left hli]; exact hv
            · rw [List.getElem_append_left hli]; exact ha
        · have heq : vid = st.vm.mappings.length := by omega
          subst heq
          right
          refine ⟨st.larges.length, by simp, ?_, ?_⟩
          · simp [entry]
          · simp [entry]
      · dsimp only
        rw [countPred_append]
        simp [countPred, entry, hinv.live_total]
        omega
      · dsimp only
        have := hinv.obj_conservation; omega
    have hli' : st.larges.length < (st.larges ++ [entry]).length := by simp
    refine ⟨hinv', ?_, ?_⟩
    · refine ⟨hli', ?_⟩
      dsimp only; simp [entry]
    · unfold handleRc
      dsimp only
      simp only [hli', ↓reduceDIte]
      simp [entry]
  · contradiction

/-- Primitive 6: `largeMunmapFree` — immediately `munmap` a large allocation whose `rc = 1`. -/
def largeMunmapFree (st : AllocatorState) (li : Nat) : Except AllocErr AllocatorState :=
  if hli : li < st.larges.length then
    if !st.larges[li].active then
      Except.error .doubleFree
    else if st.larges[li].rc ≠ 1 then
      Except.error .invalidHandle
    else
      match vmMunmap st.vm st.larges[li].vmaId with
      | Except.error e => Except.error e
      | Except.ok vm' =>
        let l' : LargeAlloc := { st.larges[li] with rc := 0, payload := 0, active := false }
        Except.ok
          { st with
            vm               := vm'
            larges           := listSet st.larges li l'
            totalLiveObjects := st.totalLiveObjects - 1
            totalFrees       := st.totalFrees + 1 }
  else
    Except.error .invalidHandle

theorem largeMunmapFree_preserves_inv {st st' : AllocatorState} {li : Nat}
    (hinv : AllocatorInv st) (hok : largeMunmapFree st li = Except.ok st') :
    AllocatorInv st' ∧ ¬ handleLive st' (.largeHandle li) ∧ st'.vm.liveMmaps + 1 = st.vm.liveMmaps := by
  unfold largeMunmapFree at hok
  split at hok
  · next hli =>
    split at hok
    · contradiction
    · next hact_not =>
      have hact : st.larges[li].active = true := by
        cases ha : st.larges[li].active <;> simp_all
      split at hok
      · contradiction
      · next hrc1 =>
        cases hmun : vmMunmap st.vm st.larges[li].vmaId with
        | error e => simp [hmun] at hok
        | ok vm' =>
          simp only [hmun] at hok
          injection hok with hst'
          subst hst'
          let l' : LargeAlloc := { st.larges[li] with rc := 0, payload := 0, active := false }
          have lwf := hinv.larges_wf li hli
          have hvm'_wf : VmWellFormed vm' := vmMunmap_preserves_wf hinv.vm_wf hmun
          have hvm_unmap_eq : vm' = { st.vm with
              mappings := listSet st.vm.mappings st.larges[li].vmaId
                { st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt with active := false },
              liveMmaps := st.vm.liveMmaps - 1,
              totalMunmaps := st.vm.totalMunmaps + 1 } := by
            unfold vmMunmap at hmun
            simp only [lwf.vma_lt, ↓reduceDIte] at hmun
            have hvact : (st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt).active = true := by
              rw [lwf.vma_active]; exact hact
            simp only [hvact, ↓reduceIte] at hmun
            injection hmun with heq
            exact heq.symm
          have hlive_vma_pos : st.vm.liveMmaps ≥ 1 := by
            rw [hinv.vm_wf.live_eq_count]
            have hvact : (st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt).active = true := by
              rw [lwf.vma_active]; exact hact
            exact countPred_pos_of_mem (List.getElem_mem lwf.vma_lt) hvact
          subst hvm_unmap_eq
          have hl'_wf : LargeAllocWF { st.vm with
              mappings := listSet st.vm.mappings st.larges[li].vmaId
                { st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt with active := false },
              liveMmaps := st.vm.liveMmaps - 1,
              totalMunmaps := st.vm.totalMunmaps + 1 } l' := by
            have hvlt : l'.vmaId < (listSet st.vm.mappings st.larges[li].vmaId
                { st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt with active := false }).length := by
              dsimp only [l']; rw [listSet_length]; exact lwf.vma_lt
            have hget : (listSet st.vm.mappings st.larges[li].vmaId
                { st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt with active := false })[l'.vmaId]'hvlt =
                { st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt with active := false } := by
              dsimp only [l']; exact listSet_getElem_eq _ _ _ lwf.vma_lt
            refine
              { req_large  := lwf.req_large
                mapLen_eq  := lwf.mapLen_eq
                vma_lt     := hvlt
                vma_base   := by rw [hget]; exact lwf.vma_base
                vma_len    := by rw [hget]; exact lwf.vma_len
                vma_kind   := by rw [hget]; exact lwf.vma_kind
                vma_active := by rw [hget]
                rc_valid   := rfl }
          have hcnt := countPred_listSet (fun l : LargeAlloc => l.active) st.larges li l' hli
          have hl'_act : l'.active = false := rfl
          simp only [hact, hl'_act, ↓reduceIte, Bool.false_eq_true] at hcnt
          have htot_pos : st.totalLiveObjects ≥ 1 := by
            rw [hinv.live_total]
            have hpos := countPred_pos_of_mem (p := fun x : LargeAlloc => x.active)
              (List.getElem_mem hli) hact
            omega
          have hinv' : AllocatorInv { st with
              vm := { st.vm with
                mappings := listSet st.vm.mappings st.larges[li].vmaId
                  { st.vm.mappings[st.larges[li].vmaId]'lwf.vma_lt with active := false },
                liveMmaps := st.vm.liveMmaps - 1,
                totalMunmaps := st.vm.totalMunmaps + 1 },
              larges := listSet st.larges li l',
              totalLiveObjects := st.totalLiveObjects - 1, totalFrees := st.totalFrees + 1 } := by
            refine ⟨hvm'_wf, ?_, hinv.slabs_vma_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro si hsi
              have hvne : st.slabs[si].vmaId ≠ st.larges[li].vmaId :=
                hinv.slab_large_vma_disj si li hsi hli
              exact slabPageWF_of_vmMunmap_ne (hinv.slabs_wf si hsi) hmun hvne
            · intro i hi
              dsimp only at hi ⊢
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              by_cases heq : i = li
              · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hl'_wf
              · rw [listSet_getElem_ne _ _ _ _ hi' heq]
                have hvne : st.larges[i].vmaId ≠ st.larges[li].vmaId :=
                  fun hveq => heq (hinv.larges_vma_inj i li hi' hli hveq)
                exact largeAllocWF_of_vmMunmap_ne (hinv.larges_wf i hi') hmun hvne
            · intro i j hi hj hvma
              dsimp only at hi hj hvma
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              have hj' : j < st.larges.length := by rw [listSet_length] at hj; exact hj
              have hvi : (listSet st.larges li l')[i].vmaId = st.larges[i].vmaId := by
                by_cases heq : i = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              have hvj : (listSet st.larges li l')[j].vmaId = st.larges[j].vmaId := by
                by_cases heq : j = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hj']
                · rw [listSet_getElem_ne _ _ _ _ hj' heq]
              rw [hvi, hvj] at hvma
              exact hinv.larges_vma_inj i j hi' hj' hvma
            · intro si i hsi hi
              dsimp only at hi ⊢
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              have hvi : (listSet st.larges li l')[i].vmaId = st.larges[i].vmaId := by
                by_cases heq : i = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              rw [hvi]; exact hinv.slab_large_vma_disj si i hsi hi'
            · intro vid hvid hact'
              dsimp only at hvid hact' ⊢
              have hvid' : vid < st.vm.mappings.length := by rw [listSet_length] at hvid; exact hvid
              have hvne : vid ≠ st.larges[li].vmaId := by
                intro heq; subst heq
                rw [listSet_getElem_eq _ _ _ lwf.vma_lt] at hact'
                cases hact'
              have hact_old : st.vm.mappings[vid].active = true := by
                rw [listSet_getElem_ne _ _ _ _ hvid' hvne] at hact'
                exact hact'
              rcases hinv.vma_owned vid hvid' hact_old with ⟨si, hsi, hv, hu⟩ | ⟨i, hi, hv, ha⟩
              · left; exact ⟨si, hsi, hv, hu⟩
              · have hine : i ≠ li := by intro heq; subst heq; exact hvne hv.symm
                right
                refine ⟨i, by rw [listSet_length]; exact hi, ?_, ?_⟩
                · rw [listSet_getElem_ne _ _ _ _ hi hine]; exact hv
                · rw [listSet_getElem_ne _ _ _ _ hi hine]; exact ha
            · dsimp only
              have htot := hinv.live_total
              omega
            · dsimp only
              have := hinv.obj_conservation
              omega
          refine ⟨hinv', ?_, ?_⟩
          · intro ⟨_, hact_f⟩
            dsimp only at hact_f
            rw [listSet_getElem_eq _ _ _ hli] at hact_f
            cases hact_f
          · dsimp only; omega
  · contradiction

/-- Helper: updating a live slab slot's `rc`/`kind`/`payload`/`cryptosafe` in-place
    (preserving `.live` status and `1 ≤ newRc ≤ MAX_RC`) preserves `AllocatorInv` without
    touching `freeHead`, `liveSlots`, `totalLiveObjects`, or `vm`. -/
def updateLiveSlabSlot (st : AllocatorState) (si idx newRc : Nat)
    (newKind : RtObjKind) (newPayload : Nat) (newCs : Bool) (reuseInc : Nat) : AllocatorState :=
  if hsi : si < st.slabs.length then
    let newSlot : SlabSlot :=
      { slotIdx := idx, hdrMagic := MAGIC_LIVE, status := .live newRc newKind newPayload newCs }
    let p' : SlabPage := { st.slabs[si] with slots := listSet st.slabs[si].slots idx newSlot }
    { st with
      slabs := listSet st.slabs si p'
      totalReuseHits := st.totalReuseHits + reuseInc }
  else st

theorem updateLiveSlabSlot_preserves_inv {st : AllocatorState}
    (hinv : AllocatorInv st) {si idx newRc : Nat}
    (hsi : si < st.slabs.length) (hidx : idx < st.slabs[si].slots.length)
    (hunmap : st.slabs[si].unmapped = false)
    (hlive : st.slabs[si].slots[idx].isLive = true)
    (hrc1 : 1 ≤ newRc) (hrc2 : newRc ≤ MAX_RC)
    (newKind : RtObjKind) (newPayload : Nat) (newCs : Bool) (reuseInc : Nat) :
    AllocatorInv (updateLiveSlabSlot st si idx newRc newKind newPayload newCs reuseInc) := by
  unfold updateLiveSlabSlot
  simp only [hsi, ↓reduceDIte]
  let newSlot : SlabSlot :=
    { slotIdx := idx, hdrMagic := MAGIC_LIVE, status := .live newRc newKind newPayload newCs }
  let p' : SlabPage := { st.slabs[si] with slots := listSet st.slabs[si].slots idx newSlot }
  have swf := hinv.slabs_wf si hsi
  have hnot_fh : idx ∉ st.slabs[si].freeHead := allocatorInv_live_not_in_freelist hinv hsi hidx hlive
  have hcnt := countPred_listSet SlabSlot.isLive st.slabs[si].slots idx newSlot hidx
  have hnew_live : newSlot.isLive = true := rfl
  simp only [hlive, hnew_live, ↓reduceIte] at hcnt
  have hp'_wf : SlabPageWF st.vm p' := by
    refine
      { cls_lt                := swf.cls_lt
        vma_lt                := swf.vma_lt
        vma_base              := swf.vma_base
        vma_len               := swf.vma_len
        vma_kind              := swf.vma_kind
        vma_active            := swf.vma_active
        slots_len             := by dsimp only [p']; rw [listSet_length]; exact swf.slots_len
        slots_wf              := by
          intro i hi
          dsimp only [p'] at hi ⊢
          have hi' : i < st.slabs[si].slots.length := by rw [listSet_length] at hi; exact hi
          by_cases heq : i = idx
          · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact ⟨rfl, rfl, hrc1, hrc2⟩
          · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact swf.slots_wf i hi'
        live_eq_count         := by dsimp only [p']; rw [swf.live_eq_count]; omega
        freelist_nodup        := swf.freelist_nodup
        freelist_bounds       := by
          intro k hmem; dsimp only [p']; rw [listSet_length]; exact swf.freelist_bounds k hmem
        freelist_all_free     := by
          intro k hmem
          have hk_lt : k < st.slabs[si].slots.length := swf.freelist_bounds k hmem
          have hne : k ≠ idx := fun heq => hnot_fh (heq ▸ hmem)
          dsimp only [p']; rw [listSet_getElem_ne _ _ _ _ hk_lt hne]
          exact swf.freelist_all_free k hmem
        freelist_complete     := by
          intro hu i hi hfr
          dsimp only [p'] at hi hfr ⊢
          have hi' : i < st.slabs[si].slots.length := by rw [listSet_length] at hi; exact hi
          by_cases heq : i = idx
          · subst heq; rw [listSet_getElem_eq _ _ _ hi'] at hfr; cases hfr
          · rw [listSet_getElem_ne _ _ _ _ hi' heq] at hfr
            exact swf.freelist_complete hu i hi' hfr
        freelist_conservation := by
          intro hu; dsimp only [p']; rw [listSet_length]; exact swf.freelist_conservation hu
        unmapped_empty        := by
          intro hu; dsimp only [p'] at hu; rw [hunmap] at hu; cases hu }
  have hsum := sumNat_listSet (fun p : SlabPage => p.liveSlots) st.slabs si p' hsi
  refine ⟨hinv.vm_wf, ?_, ?_, hinv.larges_wf, hinv.larges_vma_inj, ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only at hi ⊢
    have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
    by_cases heq : i = si
    · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hp'_wf
    · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hinv.slabs_wf i hi'
  · intro i j hi hj hvma
    dsimp only at hi hj hvma
    have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
    have hj' : j < st.slabs.length := by rw [listSet_length] at hj; exact hj
    have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
      by_cases heq : i = si
      · subst heq; rw [listSet_getElem_eq _ _ _ hi']
      · rw [listSet_getElem_ne _ _ _ _ hi' heq]
    have hvj : (listSet st.slabs si p')[j].vmaId = st.slabs[j].vmaId := by
      by_cases heq : j = si
      · subst heq; rw [listSet_getElem_eq _ _ _ hj']
      · rw [listSet_getElem_ne _ _ _ _ hj' heq]
    rw [hvi, hvj] at hvma
    exact hinv.slabs_vma_inj i j hi' hj' hvma
  · intro i li hi hli
    dsimp only at hi hli ⊢
    have hi' : i < st.slabs.length := by rw [listSet_length] at hi; exact hi
    have hvi : (listSet st.slabs si p')[i].vmaId = st.slabs[i].vmaId := by
      by_cases heq : i = si
      · subst heq; rw [listSet_getElem_eq _ _ _ hi']
      · rw [listSet_getElem_ne _ _ _ _ hi' heq]
    rw [hvi]; exact hinv.slab_large_vma_disj i li hi' hli
  · intro vid hvid hact
    dsimp only at hvid hact ⊢
    rcases hinv.vma_owned vid hvid hact with ⟨i, hi, hv, hu⟩ | ⟨li, hli, hv, ha⟩
    · left
      refine ⟨i, by rw [listSet_length]; exact hi, ?_, ?_⟩
      · by_cases heq : i = si
        · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hv
        · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hv
      · by_cases heq : i = si
        · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hu
        · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hu
    · right; exact ⟨li, hli, hv, ha⟩
  · dsimp only
    have hsum := sumNat_listSet (fun p : SlabPage => p.liveSlots) st.slabs si p' hsi
    have htot := hinv.live_total
    have hpl : p'.liveSlots = st.slabs[si].liveSlots := rfl
    change st.totalLiveObjects = sumNat (fun p => p.liveSlots) (listSet st.slabs si p') +
      countPred (fun l => l.active) st.larges
    omega
  · exact hinv.obj_conservation

/-- Primitive 7: Perceus `rcDup` — increment reference count of a live handle (slab or large).
    Fails closed on freed/unmapped handles (`.useAfterFree`) or saturation (`.rcOverflow`). -/
def rcDup (st : AllocatorState) : AllocHandle → Except AllocErr AllocatorState
  | .slabHandle si idx =>
    if hsi : si < st.slabs.length then
      if st.slabs[si].unmapped then Except.error .useAfterFree
      else if hidx : idx < st.slabs[si].slots.length then
        match st.slabs[si].slots[idx].status with
        | .free _ => Except.error .useAfterFree
        | .live rc kind payload cs =>
          if rc ≥ MAX_RC then Except.error .rcOverflow
          else Except.ok (updateLiveSlabSlot st si idx (rc + 1) kind payload cs 0)
      else Except.error .invalidHandle
    else Except.error .invalidHandle
  | .largeHandle li =>
    if hli : li < st.larges.length then
      if !st.larges[li].active then Except.error .useAfterFree
      else if st.larges[li].rc ≥ MAX_RC then Except.error .rcOverflow
      else
        let l' := { st.larges[li] with rc := st.larges[li].rc + 1 }
        Except.ok { st with larges := listSet st.larges li l' }
    else Except.error .invalidHandle

theorem rcDup_preserves_inv {st st' : AllocatorState} {h : AllocHandle}
    (hinv : AllocatorInv st) (hok : rcDup st h = Except.ok st') :
    AllocatorInv st' ∧ handleRc st' h = handleRc st h + 1 := by
  cases h with
  | slabHandle si idx =>
    simp only [rcDup] at hok
    split at hok
    · next hsi =>
      split at hok
      · contradiction
      · next hunmap =>
        have hunmap_f : st.slabs[si].unmapped = false := by
          cases hu : st.slabs[si].unmapped <;> simp_all
        split at hok
        · next hidx =>
          cases hst_slot : st.slabs[si].slots[idx].status with
          | free _ => simp [hst_slot] at hok
          | live rc kind payload cs =>
            simp only [hst_slot] at hok
            split at hok
            · contradiction
            · next hlt =>
              injection hok with hst'
              subst hst'
              have hlive : st.slabs[si].slots[idx].isLive = true := by
                simp [SlabSlot.isLive, hst_slot]
              have hinv' := updateLiveSlabSlot_preserves_inv hinv (newRc := rc + 1) hsi hidx hunmap_f hlive
                (by omega) (by omega) kind payload cs 0
              refine ⟨hinv', ?_⟩
              unfold handleRc updateLiveSlabSlot
              simp only [hsi, ↓reduceDIte, listSet_length, listSet_getElem_eq _ _ _ hsi,
                         hidx, hunmap_f, Bool.false_eq_true, ↓reduceIte,
                         listSet_getElem_eq _ _ _ hidx, hst_slot]
        · contradiction
    · contradiction
  | largeHandle li =>
    simp only [rcDup] at hok
    split at hok
    · next hli =>
      split at hok
      · contradiction
      · next hact_not =>
        have hact : st.larges[li].active = true := by
          cases ha : st.larges[li].active <;> simp_all
        split at hok
        · contradiction
        · next hlt =>
          injection hok with hst'
          subst hst'
          let l' := { st.larges[li] with rc := st.larges[li].rc + 1 }
          have lwf := hinv.larges_wf li hli
          have hl'_wf : LargeAllocWF st.vm l' :=
            { req_large  := lwf.req_large
              mapLen_eq  := lwf.mapLen_eq
              vma_lt     := lwf.vma_lt
              vma_base   := lwf.vma_base
              vma_len    := lwf.vma_len
              vma_kind   := lwf.vma_kind
              vma_active := lwf.vma_active
              rc_valid   := by
                simp only [l', hact, ↓reduceIte]
                omega }
          have hcnt := countPred_listSet (fun l : LargeAlloc => l.active) st.larges li l' hli
          have hl'_act : l'.active = true := hact
          simp only [hact, hl'_act, ↓reduceIte] at hcnt
          have hinv' : AllocatorInv { st with larges := listSet st.larges li l' } := by
            refine ⟨hinv.vm_wf, hinv.slabs_wf, hinv.slabs_vma_inj, ?_, ?_, ?_, ?_, ?_, hinv.obj_conservation⟩
            · intro i hi
              dsimp only at hi ⊢
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              by_cases heq : i = li
              · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hl'_wf
              · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hinv.larges_wf i hi'
            · intro i j hi hj hvma
              dsimp only at hi hj hvma
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              have hj' : j < st.larges.length := by rw [listSet_length] at hj; exact hj
              have hvi : (listSet st.larges li l')[i].vmaId = st.larges[i].vmaId := by
                by_cases heq : i = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              have hvj : (listSet st.larges li l')[j].vmaId = st.larges[j].vmaId := by
                by_cases heq : j = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hj']
                · rw [listSet_getElem_ne _ _ _ _ hj' heq]
              rw [hvi, hvj] at hvma
              exact hinv.larges_vma_inj i j hi' hj' hvma
            · intro si i hsi hi
              dsimp only at hi ⊢
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              have hvi : (listSet st.larges li l')[i].vmaId = st.larges[i].vmaId := by
                by_cases heq : i = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              rw [hvi]; exact hinv.slab_large_vma_disj si i hsi hi'
            · intro vid hvid hvact
              dsimp only at hvid hvact ⊢
              rcases hinv.vma_owned vid hvid hvact with ⟨si, hsi, hv, hu⟩ | ⟨i, hi, hv, ha⟩
              · left; exact ⟨si, hsi, hv, hu⟩
              · right
                refine ⟨i, by rw [listSet_length]; exact hi, ?_, ?_⟩
                · by_cases heq : i = li
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hv
                  · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hv
                · by_cases heq : i = li
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact ha
                  · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact ha
            · dsimp only; rw [hinv.live_total]; omega
          refine ⟨hinv', ?_⟩
          unfold handleRc
          dsimp only
          simp only [listSet_length, hli, ↓reduceDIte, listSet_getElem_eq _ _ _ hli, hact, ↓reduceIte]
    · contradiction

/-- Primitive 8: Perceus `rcDrop` — decrement reference count of a live handle;
    when `rc = 1`, immediately frees the slab slot (O(1) push) or `munmap`s the large VMA.
    Returns `(newState, wasFreed)`. Fails closed with `.doubleFree` on non-live handles. -/
def rcDrop (st : AllocatorState) : AllocHandle → Except AllocErr (AllocatorState × Bool)
  | .slabHandle si idx =>
    if hsi : si < st.slabs.length then
      if st.slabs[si].unmapped then Except.error .doubleFree
      else if hidx : idx < st.slabs[si].slots.length then
        match st.slabs[si].slots[idx].status with
        | .free _ => Except.error .doubleFree
        | .live rc kind payload cs =>
          if rc ≤ 1 then
            match slabPushFree st si idx with
            | Except.error e => Except.error e
            | Except.ok st' => Except.ok (st', true)
          else
            Except.ok (updateLiveSlabSlot st si idx (rc - 1) kind payload cs 0, false)
      else Except.error .invalidHandle
    else Except.error .invalidHandle
  | .largeHandle li =>
    if hli : li < st.larges.length then
      if !st.larges[li].active then Except.error .doubleFree
      else if st.larges[li].rc ≤ 1 then
        match largeMunmapFree st li with
        | Except.error e => Except.error e
        | Except.ok st' => Except.ok (st', true)
      else
        let l' := { st.larges[li] with rc := st.larges[li].rc - 1 }
        Except.ok ({ st with larges := listSet st.larges li l' }, false)
    else Except.error .invalidHandle

theorem rcDrop_preserves_inv {st st' : AllocatorState} {h : AllocHandle} {freed : Bool}
    (hinv : AllocatorInv st) (hok : rcDrop st h = Except.ok (st', freed)) :
    AllocatorInv st' ∧ (freed = true → ¬ handleLive st' h) := by
  cases h with
  | slabHandle si idx =>
    simp only [rcDrop] at hok
    split at hok
    · next hsi =>
      split at hok
      · contradiction
      · next hunmap =>
        have hunmap_f : st.slabs[si].unmapped = false := by
          cases hu : st.slabs[si].unmapped <;> simp_all
        split at hok
        · next hidx =>
          cases hst_slot : st.slabs[si].slots[idx].status with
          | free _ => simp [hst_slot] at hok
          | live rc kind payload cs =>
            simp only [hst_slot] at hok
            split at hok
            · cases hpf : slabPushFree st si idx with
              | error e => simp [hpf] at hok
              | ok st1 =>
                simp only [hpf] at hok
                injection hok with hpair
                cases hpair
                have ⟨hinv', hnot⟩ := slabPushFree_preserves_inv hinv hpf
                exact ⟨hinv', fun _ => hnot⟩
            · next hgt =>
              injection hok with hpair
              cases hpair
              have swf := hinv.slabs_wf si hsi
              have ⟨_, hwf_st⟩ := swf.slots_wf idx hidx
              simp only [hst_slot] at hwf_st
              have hlive : st.slabs[si].slots[idx].isLive = true := by
                simp [SlabSlot.isLive, hst_slot]
              have ⟨_, _, hrc_le⟩ := hwf_st
              have hinv' := updateLiveSlabSlot_preserves_inv hinv (newRc := rc - 1) hsi hidx hunmap_f hlive
                (by omega) (by omega) kind payload cs 0
              exact ⟨hinv', fun h => by cases h⟩
        · contradiction
    · contradiction
  | largeHandle li =>
    simp only [rcDrop] at hok
    split at hok
    · next hli =>
      split at hok
      · contradiction
      · next hact_not =>
        have hact : st.larges[li].active = true := by
          cases ha : st.larges[li].active <;> simp_all
        split at hok
        · cases hlf : largeMunmapFree st li with
          | error e => simp [hlf] at hok
          | ok st1 =>
            simp only [hlf] at hok
            injection hok with hpair
            cases hpair
            have ⟨hinv', hnot, _⟩ := largeMunmapFree_preserves_inv hinv hlf
            exact ⟨hinv', fun _ => hnot⟩
        · next hgt =>
          injection hok with hpair
          cases hpair
          let l' := { st.larges[li] with rc := st.larges[li].rc - 1 }
          have lwf := hinv.larges_wf li hli
          have hrc_wf := lwf.rc_valid
          simp only [hact, ↓reduceIte] at hrc_wf
          have hl'_wf : LargeAllocWF st.vm l' :=
            { req_large  := lwf.req_large
              mapLen_eq  := lwf.mapLen_eq
              vma_lt     := lwf.vma_lt
              vma_base   := lwf.vma_base
              vma_len    := lwf.vma_len
              vma_kind   := lwf.vma_kind
              vma_active := lwf.vma_active
              rc_valid   := by simp only [l', hact, ↓reduceIte]; omega }
          have hcnt := countPred_listSet (fun l : LargeAlloc => l.active) st.larges li l' hli
          have hl'_act : l'.active = true := hact
          simp only [hact, hl'_act, ↓reduceIte] at hcnt
          have hinv' : AllocatorInv { st with larges := listSet st.larges li l' } := by
            refine ⟨hinv.vm_wf, hinv.slabs_wf, hinv.slabs_vma_inj, ?_, ?_, ?_, ?_, ?_, hinv.obj_conservation⟩
            · intro i hi
              dsimp only at hi ⊢
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              by_cases heq : i = li
              · subst heq; rw [listSet_getElem_eq _ _ _ hi']; exact hl'_wf
              · rw [listSet_getElem_ne _ _ _ _ hi' heq]; exact hinv.larges_wf i hi'
            · intro i j hi hj hvma
              dsimp only at hi hj hvma
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              have hj' : j < st.larges.length := by rw [listSet_length] at hj; exact hj
              have hvi : (listSet st.larges li l')[i].vmaId = st.larges[i].vmaId := by
                by_cases heq : i = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              have hvj : (listSet st.larges li l')[j].vmaId = st.larges[j].vmaId := by
                by_cases heq : j = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hj']
                · rw [listSet_getElem_ne _ _ _ _ hj' heq]
              rw [hvi, hvj] at hvma
              exact hinv.larges_vma_inj i j hi' hj' hvma
            · intro si i hsi hi
              dsimp only at hi ⊢
              have hi' : i < st.larges.length := by rw [listSet_length] at hi; exact hi
              have hvi : (listSet st.larges li l')[i].vmaId = st.larges[i].vmaId := by
                by_cases heq : i = li
                · subst heq; rw [listSet_getElem_eq _ _ _ hi']
                · rw [listSet_getElem_ne _ _ _ _ hi' heq]
              rw [hvi]; exact hinv.slab_large_vma_disj si i hsi hi'
            · intro vid hvid hvact
              dsimp only at hvid hvact ⊢
              rcases hinv.vma_owned vid hvid hvact with ⟨si, hsi, hv, hu⟩ | ⟨i, hi, hv, ha⟩
              · left; exact ⟨si, hsi, hv, hu⟩
              · right
                refine ⟨i, by rw [listSet_length]; exact hi, ?_, ?_⟩
                · by_cases heq : i = li
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact hv
                  · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact hv
                · by_cases heq : i = li
                  · subst heq; rw [listSet_getElem_eq _ _ _ hi]; exact ha
                  · rw [listSet_getElem_ne _ _ _ _ hi heq]; exact ha
            · dsimp only; rw [hinv.live_total]; omega
          exact ⟨hinv', fun h => by cases h⟩
    · contradiction

/-- Primitive 9: Perceus RC=1 In-Place Reuse (`perceusReuseSlabInPlace`).
    Succeeds ONLY when:
      1. Handle `(si, idx)` is live in an active slab,
      2. Its reference count is strictly `rc = 1` (unique ownership — zero aliases!),
      3. `routeSizeClass reqBytes = some p.cls` (exact size-class match, so payload fits
         without overflowing into any adjacent slot).
    Reuses the exact same byte address with zero `mmap`/`munmap` and zero free-list traffic. -/
def perceusReuseSlabInPlace (st : AllocatorState) (si idx reqBytes : Nat)
    (newKind : RtObjKind) (newPayload : Nat) (newCs : Bool) :
    Option AllocatorState :=
  if hsi : si < st.slabs.length then
    if st.slabs[si].unmapped then none
    else if routeSizeClass reqBytes ≠ some st.slabs[si].cls then none
    else if hidx : idx < st.slabs[si].slots.length then
      match st.slabs[si].slots[idx].status with
      | .live rc _ _ _ =>
        if rc = 1 then
          some (updateLiveSlabSlot st si idx 1 newKind newPayload newCs 1)
        else
          none
      | .free _ => none
    else none
  else none

/-- RC=1 IN-PLACE REUSE SAFETY THEOREM:
    1. Preserves `AllocatorInv` completely.
    2. Preserves the exact virtual byte address (`handleByteRange st' h = handleByteRange st h`).
    3. Guarantees `reqBytes ≤ classSlotSize cls` (zero buffer overflow into adjacent slots).
    4. Leaves `vm`, `totalLiveObjects`, `totalAllocs`, and `totalFrees` completely unchanged.
    5. Increments `totalReuseHits` by 1. -/
theorem perceusReuseSlabInPlace_sound {st st' : AllocatorState}
    {si idx reqBytes : Nat} {newKind : RtObjKind} {newPayload : Nat} {newCs : Bool}
    (hinv : AllocatorInv st)
    (hsome : perceusReuseSlabInPlace st si idx reqBytes newKind newPayload newCs = some st') :
    AllocatorInv st' ∧
    handleByteRange st' (.slabHandle si idx) = handleByteRange st (.slabHandle si idx) ∧
    handleRc st' (.slabHandle si idx) = 1 ∧
    st'.vm = st.vm ∧
    st'.totalLiveObjects = st.totalLiveObjects ∧
    st'.totalReuseHits = st.totalReuseHits + 1 ∧
    (∃ (hsi : si < st.slabs.length), reqBytes ≤ classSlotSize st.slabs[si].cls) := by
  unfold perceusReuseSlabInPlace at hsome
  split at hsome
  · next hsi =>
    split at hsome
    · contradiction
    · next hunmap =>
      have hunmap_f : st.slabs[si].unmapped = false := by
        cases hu : st.slabs[si].unmapped <;> simp_all
      split at hsome
      · contradiction
      · next hcls_eq =>
        have hroute : routeSizeClass reqBytes = some st.slabs[si].cls := by
          cases hr : routeSizeClass reqBytes with
          | none => simp [hr] at hcls_eq
          | some c =>
            simp only [hr, ne_eq, Option.some.injEq, Classical.not_not] at hcls_eq
            rw [hcls_eq]
        have hfits : reqBytes ≤ classSlotSize st.slabs[si].cls := routeSizeClass_fits hroute
        split at hsome
        · next hidx =>
          cases hst_slot : st.slabs[si].slots[idx].status with
          | free _ => simp [hst_slot] at hsome
          | live rc _ _ _ =>
            simp only [hst_slot] at hsome
            split at hsome
            · injection hsome with hst'
              subst hst'
              have hlive : st.slabs[si].slots[idx].isLive = true := by
                simp [SlabSlot.isLive, hst_slot]
              have hinv' := updateLiveSlabSlot_preserves_inv hinv hsi hidx hunmap_f hlive
                (Nat.le_refl 1) (by decide) newKind newPayload newCs 1
              refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ⟨hsi, hfits⟩⟩
              · unfold handleByteRange updateLiveSlabSlot
                simp only [hsi, ↓reduceDIte, listSet_length, listSet_getElem_eq _ _ _ hsi,
                           hidx, ↓reduceIte]
              · unfold handleRc updateLiveSlabSlot
                simp only [hsi, ↓reduceDIte, listSet_length, listSet_getElem_eq _ _ _ hsi,
                           hidx, hunmap_f, Bool.false_eq_true, ↓reduceIte,
                           listSet_getElem_eq _ _ _ hidx]
              · unfold updateLiveSlabSlot; simp [hsi]
              · unfold updateLiveSlabSlot; simp [hsi]
              · unfold updateLiveSlabSlot; simp [hsi]
            · contradiction
        · contradiction
  · contradiction

/-- Alias-Protection Theorem: whenever a slab slot has `rc > 1` (shared across aliases),
    `perceusReuseSlabInPlace` MUST return `none`, preventing in-place alias corruption. -/
theorem perceusReuseSlabInPlace_rejects_shared {st : AllocatorState}
    {si idx reqBytes : Nat} {newKind : RtObjKind} {newPayload : Nat} {newCs : Bool}
    (hshared : handleRc st (.slabHandle si idx) > 1) :
    perceusReuseSlabInPlace st si idx reqBytes newKind newPayload newCs = none := by
  unfold handleRc at hshared
  unfold perceusReuseSlabInPlace
  split
  · next hsi =>
    simp only [hsi, ↓reduceDIte] at hshared
    split
    · rfl
    · next hunmap =>
      split
      · rfl
      · split
        · next hidx =>
          simp only [hidx, ↓reduceDIte] at hshared
          have hunmap_f : st.slabs[si].unmapped = false := by
            cases hu : st.slabs[si].unmapped <;> simp_all
          simp only [hunmap_f, Bool.false_eq_true, ↓reduceIte] at hshared
          cases hst_slot : st.slabs[si].slots[idx].status with
          | free _ => simp [hst_slot] at hshared
          | live rc _ _ _ =>
            simp only [hst_slot] at hshared ⊢
            have hne1 : rc ≠ 1 := by omega
            simp [hne1]
        · rfl
  · rfl


-- ============================================================================
-- PART 7: SMALL-STEP & MULTI-STEP OPERATIONAL SEMANTICS + MASTER SOUNDNESS
-- ============================================================================

/-- The initial empty allocator state satisfies `AllocatorInv`. -/
theorem allocatorInv_empty : AllocatorInv AllocatorState.empty := by
  refine ⟨vmSpace_empty_wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro si hsi; simp [AllocatorState.empty] at hsi
  · intro i _ hi; simp [AllocatorState.empty] at hi
  · intro li hli; simp [AllocatorState.empty] at hli
  · intro i _ hi; simp [AllocatorState.empty] at hi
  · intro si _ hsi; simp [AllocatorState.empty] at hsi
  · intro vid hvid; simp [AllocatorState.empty, VmSpace.empty] at hvid
  · rfl
  · rfl

/-- Single-step operational transition of the zero-libc pure-Zed Perceus
    slab + direct-`mmap` allocator. -/
inductive AllocStep : AllocatorState → AllocatorState → Prop where
  | createSlab {st st' : AllocatorState} {cls si : Nat} :
      slabCreate st cls = Except.ok (st', si) → AllocStep st st'
  | popSlab {st st' : AllocatorState} {si : Nat} {kind : RtObjKind}
      {payload : Nat} {cs : Bool} {h : AllocHandle} :
      slabPopAlloc st si kind payload cs = Except.ok (st', h) → AllocStep st st'
  | pushSlab {st st' : AllocatorState} {si idx : Nat} :
      slabPushFree st si idx = Except.ok st' → AllocStep st st'
  | reclaimSlab {st st' : AllocatorState} {si : Nat} :
      slabReclaimMunmap st si = Except.ok st' → AllocStep st st'
  | allocLarge {st st' : AllocatorState} {reqBytes : Nat} {kind : RtObjKind}
      {payload : Nat} {cs : Bool} {h : AllocHandle} :
      largeMmapAlloc st reqBytes kind payload cs = Except.ok (st', h) → AllocStep st st'
  | freeLarge {st st' : AllocatorState} {li : Nat} :
      largeMunmapFree st li = Except.ok st' → AllocStep st st'
  | dup {st st' : AllocatorState} {h : AllocHandle} :
      rcDup st h = Except.ok st' → AllocStep st st'
  | drop {st st' : AllocatorState} {h : AllocHandle} {freed : Bool} :
      rcDrop st h = Except.ok (st', freed) → AllocStep st st'
  | reuseInPlace {st st' : AllocatorState} {si idx reqBytes : Nat}
      {newKind : RtObjKind} {newPayload : Nat} {newCs : Bool} :
      perceusReuseSlabInPlace st si idx reqBytes newKind newPayload newCs = some st' →
      AllocStep st st'

/-- Reflexive-transitive closure of `AllocStep` (arbitrary finite allocator traces). -/
inductive AllocSteps : AllocatorState → AllocatorState → Prop where
  | refl (st : AllocatorState) : AllocSteps st st
  | step {s1 s2 s3 : AllocatorState} :
      AllocStep s1 s2 → AllocSteps s2 s3 → AllocSteps s1 s3

/-- Every single allocator transition preserves `AllocatorInv`. -/
theorem allocStep_preserves_inv {st st' : AllocatorState}
    (hinv : AllocatorInv st) (hstep : AllocStep st st') :
    AllocatorInv st' := by
  cases hstep with
  | createSlab h => exact (slabCreate_preserves_inv hinv h).1
  | popSlab h => exact (slabPopAlloc_preserves_inv hinv h).1
  | pushSlab h => exact (slabPushFree_preserves_inv hinv h).1
  | reclaimSlab h => exact (slabReclaimMunmap_preserves_inv hinv h).1
  | allocLarge h => exact (largeMmapAlloc_preserves_inv hinv h).1
  | freeLarge h => exact (largeMunmapFree_preserves_inv hinv h).1
  | dup h => exact (rcDup_preserves_inv hinv h).1
  | drop h => exact (rcDrop_preserves_inv hinv h).1
  | reuseInPlace h => exact (perceusReuseSlabInPlace_sound hinv h).1

/-- Multi-step inductive preservation of `AllocatorInv` across arbitrary traces. -/
theorem allocSteps_preserves_inv {st st' : AllocatorState}
    (hinv : AllocatorInv st) (hsteps : AllocSteps st st') :
    AllocatorInv st' := by
  induction hsteps with
  | refl _ => exact hinv
  | step h1 _ ih => exact ih (allocStep_preserves_inv hinv h1)

/-- Every state reachable from `AllocatorState.empty` satisfies `AllocatorInv`. -/
theorem allocSteps_from_empty_inv {st : AllocatorState}
    (hreach : AllocSteps AllocatorState.empty st) :
    AllocatorInv st :=
  allocSteps_preserves_inv allocatorInv_empty hreach

/-- MASTER THEOREM 1 (Disjoint Live Allocations):
    In any state reachable from `AllocatorState.empty`, any two distinct live handles
    (same-slab, cross-slab, slab-vs-large, or large-vs-large) occupy strictly disjoint
    virtual byte ranges. -/
theorem allocSteps_disjoint_live_allocations {st : AllocatorState}
    (hreach : AllocSteps AllocatorState.empty st)
    {h1 h2 : AllocHandle} (hne : h1 ≠ h2)
    (hl1 : handleLive st h1) (hl2 : handleLive st h2) :
    ∃ r1 r2,
      handleByteRange st h1 = some r1 ∧
      handleByteRange st h2 = some r2 ∧
      rangesDisjoint r1 r2 :=
  allocatorInv_live_allocs_disjoint (allocSteps_from_empty_inv hreach) hl1 hl2 hne

/-- MASTER THEOREM 2 (O(1) Free-List Invariants):
    In any reachable state and any active slab page `si`, the intrusive free-list
    `freeHead` is acyclic (`NoDup`), bounded, all-free, complete, satisfies exact
    slot conservation `liveSlots + freeHead.length = slots.length`, and its head
    (whenever non-empty) points directly in O(1) to a valid `MAGIC_FREED` slot. -/
theorem allocSteps_o1_freelist_sound {st : AllocatorState}
    (hreach : AllocSteps AllocatorState.empty st)
    {si : Nat} (hsi : si < st.slabs.length) (hunmap : st.slabs[si].unmapped = false) :
    NoDup st.slabs[si].freeHead ∧
    st.slabs[si].liveSlots + st.slabs[si].freeHead.length = st.slabs[si].slots.length ∧
    (∀ idx rest, st.slabs[si].freeHead = idx :: rest →
      ∃ hidx : idx < st.slabs[si].slots.length,
        st.slabs[si].slots[idx].isFree = true ∧
        st.slabs[si].slots[idx].hdrMagic = MAGIC_FREED) := by
  have hinv := allocSteps_from_empty_inv hreach
  have swf := hinv.slabs_wf si hsi
  refine ⟨swf.freelist_nodup, swf.freelist_conservation hunmap, ?_⟩
  intro idx rest hfh
  have ⟨hidx, hfree, hmagic, _, _⟩ := allocatorInv_o1_freelist_head_valid hinv hsi hfh
  exact ⟨hidx, hfree, hmagic⟩

/-- MASTER THEOREM 3 (RC=1 In-Place Reuse Safety & Alias Protection):
    From any reachable state:
    (a) When `perceusReuseSlabInPlace` succeeds on an `rc = 1` exact-size-class slot,
        it preserves `AllocatorInv`, keeps the exact virtual address range, performs
        zero `mmap`/`munmap` syscalls (`st'.vm = st.vm`), preserves `totalLiveObjects`,
        increments `totalReuseHits`, and keeps all distinct live allocations disjoint.
    (b) Whenever a handle is shared (`rc > 1`), `perceusReuseSlabInPlace` returns `none`. -/
theorem allocSteps_rc1_reuse_safety {st st' : AllocatorState}
    (hreach : AllocSteps AllocatorState.empty st)
    {si idx reqBytes : Nat} {newKind : RtObjKind} {newPayload : Nat} {newCs : Bool}
    (hsome : perceusReuseSlabInPlace st si idx reqBytes newKind newPayload newCs = some st') :
    AllocatorInv st' ∧
    handleByteRange st' (.slabHandle si idx) = handleByteRange st (.slabHandle si idx) ∧
    handleRc st' (.slabHandle si idx) = 1 ∧
    st'.vm = st.vm ∧
    st'.totalLiveObjects = st.totalLiveObjects ∧
    st'.totalReuseHits = st.totalReuseHits + 1 ∧
    (∀ h1 h2, h1 ≠ h2 → handleLive st' h1 → handleLive st' h2 →
      ∃ r1 r2, handleByteRange st' h1 = some r1 ∧ handleByteRange st' h2 = some r2 ∧
        rangesDisjoint r1 r2) := by
  have hinv := allocSteps_from_empty_inv hreach
  have ⟨hinv', hrange, hrc, hvm, hlive_eq, hreuse, _⟩ :=
    perceusReuseSlabInPlace_sound hinv hsome
  refine ⟨hinv', hrange, hrc, hvm, hlive_eq, hreuse, ?_⟩
  intro h1 h2 hne hl1 hl2
  exact allocatorInv_live_allocs_disjoint hinv' hl1 hl2 hne

theorem allocSteps_shared_reuse_blocked {st : AllocatorState}
    (_hreach : AllocSteps AllocatorState.empty st)
    {si idx reqBytes : Nat} {newKind : RtObjKind} {newPayload : Nat} {newCs : Bool}
    (hshared : handleRc st (.slabHandle si idx) > 1) :
    perceusReuseSlabInPlace st si idx reqBytes newKind newPayload newCs = none :=
  perceusReuseSlabInPlace_rejects_shared hshared

/-- MASTER THEOREM 4 (Zero Object Leaks & Zero OS VMA Leaks on Teardown):
    In any reachable state:
    (a) Exact object conservation: `st.totalAllocs = st.totalLiveObjects + st.totalFrees`.
    (b) Exact Linux VMA conservation: `st.vm.totalMmaps = st.vm.liveMmaps + st.vm.totalMunmaps`.
    (c) Whenever every allocated object has been freed (`st.totalAllocs = st.totalFrees`)
        and all empty slabs have been reclaimed via `munmap` (`∀ si hsi, st.slabs[si].unmapped = true`),
        there are ZERO live objects (`st.totalLiveObjects = 0`), ZERO live OS VMAs
        (`st.vm.liveMmaps = 0`), and `st.vm.totalMmaps = st.vm.totalMunmaps`. -/
theorem allocSteps_zero_leaks {st : AllocatorState}
    (hreach : AllocSteps AllocatorState.empty st) :
    st.totalAllocs = st.totalLiveObjects + st.totalFrees ∧
    st.vm.totalMmaps = st.vm.liveMmaps + st.vm.totalMunmaps ∧
    (st.totalAllocs = st.totalFrees →
      (∀ si (hsi : si < st.slabs.length), st.slabs[si].unmapped = true) →
      st.totalLiveObjects = 0 ∧
      st.vm.liveMmaps = 0 ∧
      st.vm.totalMmaps = st.vm.totalMunmaps) := by
  have hinv := allocSteps_from_empty_inv hreach
  refine ⟨hinv.obj_conservation, hinv.vm_wf.conservation, ?_⟩
  intro hbal hall_unmap
  have hzero : st.totalLiveObjects = 0 := by
    have := hinv.obj_conservation; omega
  have ⟨hvma0, hmmaps_eq⟩ := allocatorInv_reclaimed_zero_vmas hinv hzero hall_unmap
  exact ⟨hzero, hvma0, hmmaps_eq⟩

-- ============================================================================
-- PART 8: NEGATIVE-CONTROL COUNTEREXAMPLE REFUTATIONS (CE1–CE8)
-- ============================================================================

/-- CE1: Attempting in-place Perceus reuse on a shared (`rc = 2`) slab object
    MUST fail (`none`), preventing silent alias corruption. -/
theorem ce1_shared_rc2_reuse_rejected :
    (match slabCreate AllocatorState.empty 15 with
     | Except.ok (s1, si) =>
       match slabPopAlloc s1 si .box 100 false with
       | Except.ok (s2, .slabHandle si' idx) =>
         match rcDup s2 (.slabHandle si' idx) with
         | Except.ok s3 =>
           (perceusReuseSlabInPlace s3 si' idx 3000 .str 200 false).isNone
         | Except.error _ => false
       | _ => false
     | Except.error _ => false) = true := by
  rfl

/-- CE2: A corrupted free-list containing a duplicate slot index `[0, 1, 0]`
    violates the `NoDup` acyclicity invariant. -/
theorem ce2_duplicate_freelist_violates_nodup :
    ¬ NoDup [0, 1, 0] := by
  intro h
  cases h with
  | cons hnot _ => exact hnot (by simp)

/-- CE3: Calling `slabReclaimMunmap` on a non-empty slab (`liveSlots = 1`)
    MUST fail closed with `Except.error .slabNotEmpty`. -/
theorem ce3_reclaim_nonempty_slab_rejected :
    (match slabCreate AllocatorState.empty 15 with
     | Except.ok (s1, si) =>
       match slabPopAlloc s1 si .arr 42 false with
       | Except.ok (s2, _) =>
         match slabReclaimMunmap s2 si with
         | Except.error .slabNotEmpty => true
         | _ => false
       | Except.error _ => false
     | Except.error _ => false) = true := by
  rfl

/-- CE4: Double-freeing a slab slot MUST fail closed with `Except.error .doubleFree`. -/
theorem ce4_double_free_slab_rejected :
    (match slabCreate AllocatorState.empty 15 with
     | Except.ok (s1, si) =>
       match slabPopAlloc s1 si .box 7 false with
       | Except.ok (s2, .slabHandle si' idx) =>
         match slabPushFree s2 si' idx with
         | Except.ok s3 =>
           match slabPushFree s3 si' idx with
           | Except.error .doubleFree => true
           | _ => false
         | Except.error _ => false
       | _ => false
     | Except.error _ => false) = true := by
  rfl

/-- CE5: Double-freeing a direct-`mmap` large allocation MUST fail closed with
    `Except.error .doubleFree`. -/
theorem ce5_double_free_large_rejected :
    (match largeMmapAlloc AllocatorState.empty 8192 .arr 99 false with
     | Except.ok (s1, .largeHandle li) =>
       match largeMunmapFree s1 li with
       | Except.ok s2 =>
         match largeMunmapFree s2 li with
         | Except.error .doubleFree => true
         | _ => false
       | Except.error _ => false
     | _ => false) = true := by
  rfl

/-- CE6: Double-`munmap` on the same Linux VMA ID MUST fail closed with
    `Except.error .doubleMunmap`. -/
theorem ce6_double_munmap_rejected :
    (let (vm1, vid, _, _) := vmMmap VmSpace.empty SLAB_BYTES (.slabPage 15)
     match vmMunmap vm1 vid with
     | Except.ok vm2 =>
       match vmMunmap vm2 vid with
       | Except.error .doubleMunmap => true
       | _ => false
     | Except.error _ => false) = true := by
  rfl

/-- CE7: Routing a 32-byte object into undersized class 0 (16-byte slots) would
    overflow into adjacent slot 1 (non-disjoint byte ranges), whereas
    `routeSizeClass 32 = some 1` routes it to 32-byte slots. -/
theorem ce7_undersized_class_overflows_adjacent_slot :
    ¬ rangesDisjoint
        { base := slotByteAddr 65536 0 0, len := 32 }
        (slotByteRange 65536 0 1) ∧
    routeSizeClass 32 = some 1 := by
  constructor
  · intro h
    simp [rangesDisjoint, slotByteRange, slotByteAddr, classSlotSize] at h; omega
  · rfl

/-- CE8: Freeing all slab objects without reclaiming the empty slab leaves
    `totalLiveObjects = 0` but leaks 1 OS VMA (`vm.liveMmaps = 1`), showing
    reclamation via `munmap` is necessary for zero OS leaks. -/
theorem ce8_unreclaimed_empty_slab_leaks_vma :
    (match slabCreate AllocatorState.empty 15 with
     | Except.ok (s1, si) =>
       match slabPopAlloc s1 si .pair 11 false with
       | Except.ok (s2, h) =>
         match rcDrop s2 h with
         | Except.ok (s3, true) =>
           (s3.totalLiveObjects == 0) && (s3.vm.liveMmaps == 1)
         | _ => false
       | Except.error _ => false
     | Except.error _ => false) = true := by
  rfl

-- ============================================================================
-- PART 9: KERNEL-CHECKED EXECUTABLE POSITIVE LIFECYCLE WITNESSES
-- ============================================================================

/-- Witness 1: Linux `mmap`/`munmap` syscall ABI constants across x86-64, aarch64, riscv64. -/
theorem witness_linux_syscall_abi :
    sysMmapNr .x86_64 = 9 ∧ sysMunmapNr .x86_64 = 11 ∧
    sysMmapNr .aarch64 = 222 ∧ sysMunmapNr .aarch64 = 215 ∧
    sysMmapNr .riscv64 = 222 ∧ sysMunmapNr .riscv64 = 215 ∧
    PROT_RW = 3 ∧ MAP_PRIV_ANON = 34 := by
  decide

/-- Witness 2: Full Perceus slab lifecycle — `mmap` slab → O(1) pop alloc → `rcDup` (`rc=2`)
    → shared reuse rejected → `rcDrop` (`rc=1`) → unique RC=1 in-place reuse (same VA,
    zero `mmap`/`munmap`) → `rcDrop` (O(1) push free) → `munmap` reclaim — reaching
    zero live objects and zero live OS VMAs. -/
theorem witness_full_slab_perceus_lifecycle_zero_leaks :
    (match slabCreate AllocatorState.empty 15 with
     | Except.ok (s1, si) =>
       match slabPopAlloc s1 si .box 100 false with
       | Except.ok (s2, .slabHandle si' idx) =>
         let vaBefore := handleByteRange s2 (.slabHandle si' idx)
         match rcDup s2 (.slabHandle si' idx) with
         | Except.ok s3 =>
           match perceusReuseSlabInPlace s3 si' idx 3000 .str 200 false with
           | none =>
             match rcDrop s3 (.slabHandle si' idx) with
             | Except.ok (s4, false) =>
               match perceusReuseSlabInPlace s4 si' idx 3000 .str 200 false with
               | some s5 =>
                 let vaAfter := handleByteRange s5 (.slabHandle si' idx)
                 match rcDrop s5 (.slabHandle si' idx) with
                 | Except.ok (s6, true) =>
                   match slabReclaimMunmap s6 si' with
                   | Except.ok s7 =>
                     (vaBefore == vaAfter) &&
                     (s5.vm == s4.vm) &&
                     (s7.totalLiveObjects == 0) &&
                     (s7.vm.liveMmaps == 0) &&
                     (s7.vm.totalMmaps == 1) &&
                     (s7.vm.totalMunmaps == 1) &&
                     (s7.totalReuseHits == 1) &&
                     (s7.totalAllocs == 1) &&
                     (s7.totalFrees == 1)
                   | Except.error _ => false
                 | _ => false
               | none => false
             | _ => false
           | some _ => false
         | Except.error _ => false
       | _ => false
     | Except.error _ => false) = true := by
  rfl

/-- Witness 3: Mixed 4096 B slab allocation + 8192 B direct-`mmap` large allocation —
    verifies strict byte-range disjointness while both are live, followed by full
    teardown reaching zero live objects and zero live OS VMAs. -/
theorem witness_mixed_slab_and_large_disjoint_and_zero_leaks :
    (match slabCreate AllocatorState.empty 15 with
     | Except.ok (s1, si) =>
       match slabPopAlloc s1 si .str 10 false with
       | Except.ok (s2, hSlab) =>
         match largeMmapAlloc s2 8192 .arr 20 false with
         | Except.ok (s3, hLarge) =>
           match handleByteRange s3 hSlab, handleByteRange s3 hLarge with
           | some rSlab, some rLarge =>
             match rcDrop s3 hLarge with
             | Except.ok (s4, true) =>
               match rcDrop s4 hSlab with
               | Except.ok (s5, true) =>
                 match slabReclaimMunmap s5 si with
                 | Except.ok s6 =>
                   (decide (rSlab.base + rSlab.len ≤ rLarge.base ∨
                            rLarge.base + rLarge.len ≤ rSlab.base)) &&
                   (s6.totalLiveObjects == 0) &&
                   (s6.vm.liveMmaps == 0) &&
                   (s6.vm.totalMmaps == 2) &&
                   (s6.vm.totalMunmaps == 2) &&
                   (s6.totalAllocs == 2) &&
                   (s6.totalFrees == 2)
                 | Except.error _ => false
               | _ => false
             | _ => false
           | _, _ => false
         | Except.error _ => false
       | Except.error _ => false
     | Except.error _ => false) = true := by
  rfl

end ZedVerify.RuntimePerceusSlabMmapAllocatorSound
