/-
  Zero-Trust Lean 4 Formal Verification (`w100_lean_11_wasm_bundle_cross_sound`)
  Repository: ZedPL/zedc
  Module: verify/lean/wasm_bundle_cross_sound_proof.lean

  Formalizes `zedc-cross.wasm` module isolation for ZedPL v0.9.1 ZABI v1
  WebAssembly bundles (`zedc-cross.wasm` + `libzed_be_*.wasm` + `libzed_os_*.wasm`):
    1. Canonical module taxonomy and globally injective `.wasm` artifact naming
       with strict cross-axis disjointness between driver, `libzed_be_*`, and
       `libzed_os_*` modules.
    2. ZABI v1 manifest verification (`abiMajor = 1`, strict 3-symbol export
       surface, role-consistent OS policy, and bitvector capability ceilings)
       matching the canonical 12-plugin matrix (`8` ISA backends + `4` OS layers).
    3. Capability bitmask lattice soundness: verified dispatch authorization
       guarantees subset compliance against both declared `capMask` and role
       `allowedCapBound`, fail-closed denial when unverified, bit-level denial
       of escalated capability bits, and monotonic attenuation.
    4. Disjoint Wasm32 linear-memory sandboxes: page-disjoint module slots
       guarantee strictly disjoint active byte address ranges, preserved under
       bounded `memory.grow`.
    5. Multi-module `zedc-cross.wasm` runtime state and operational store step:
       preserves `BundleIsolated`, enforces strict cross-module linear-memory
       non-interference, and traps fail-closed on OOB offsets or unauthorized
       capability requests.
    6. Universal canonical bundle instantiation soundness for all
       `(isa, Option os)` cross-compilation pairs, plus fail-closed negative-
       control counterexamples (`CE1`–`CE4`).

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/wasm_bundle_cross_sound_proof.lean
-/

namespace ZedVerify.WasmBundleCrossSound

/-! ## Section 1: Constants, Module Taxonomy & Canonical WASM Filenames -/

/-- Canonical ZABI v1 major version constant. -/
abbrev ZABI_V1_MAJOR : Nat := 1

/-- Wasm32 linear-memory page size: 64 KiB (`2^16` bytes). -/
abbrev WASM32_PAGE_SIZE : Nat := 65536

/-- Maximum Wasm32 linear-memory page count: `2^16` pages (4 GiB). -/
abbrev WASM32_MAX_PAGES : Nat := 65536

/-- Role of a WebAssembly module inside a `zedc-cross.wasm` bundle. -/
inductive ModuleKind where
  | hostDriver
  | isaBackend
  | osLayer
  deriving DecidableEq, Repr

/-- Supported ZedPL v0.9.1 ZABI v1 ISA backend modules (`libzed_be_*.wasm`). -/
inductive IsaBackend where
  | x64
  | arm64
  | riscv64
  | wasm
  | kintex7
  | ptx
  | spirv
  | mcu
  deriving DecidableEq, Repr

/-- Supported ZedPL v0.9.1 ZABI v1 OS intrinsic modules (`libzed_os_*.wasm`). -/
inductive OsLayer where
  | linux
  | macos
  | windows
  | wasi
  deriving DecidableEq, Repr

/-- Unique identity of any module participating in a `zedc-cross.wasm` bundle. -/
inductive BundleModuleId where
  | driver
  | be (isa : IsaBackend)
  | os (layer : OsLayer)
  deriving DecidableEq, Repr

/-- Canonical `.wasm` filename for each module in the cross-compilation bundle. -/
def moduleWasmFile : BundleModuleId → String
  | .driver      => "zedc-cross.wasm"
  | .be .x64     => "libzed_be_x64.wasm"
  | .be .arm64   => "libzed_be_arm64.wasm"
  | .be .riscv64 => "libzed_be_riscv64.wasm"
  | .be .wasm    => "libzed_be_wasm.wasm"
  | .be .kintex7 => "libzed_be_kintex7.wasm"
  | .be .ptx     => "libzed_be_ptx.wasm"
  | .be .spirv   => "libzed_be_spirv.wasm"
  | .be .mcu     => "libzed_be_mcu.wasm"
  | .os .linux   => "libzed_os_linux.wasm"
  | .os .macos   => "libzed_os_macos.wasm"
  | .os .windows => "libzed_os_windows.wasm"
  | .os .wasi    => "libzed_os_wasi.wasm"

/-- Theorem 1: Canonical `.wasm` filenames are globally injective across the driver,
    all 8 `libzed_be_*.wasm` modules, and all 4 `libzed_os_*.wasm` modules. -/
theorem moduleWasmFile_injective {a b : BundleModuleId}
    (h : moduleWasmFile a = moduleWasmFile b) : a = b := by
  cases a with
  | driver =>
    cases b with
    | driver => rfl
    | be ib => cases ib <;> simp [moduleWasmFile] at h
    | os ob => cases ob <;> simp [moduleWasmFile] at h
  | be ia =>
    cases b with
    | driver => cases ia <;> simp [moduleWasmFile] at h
    | be ib => cases ia <;> cases ib <;> first | rfl | simp [moduleWasmFile] at h
    | os ob => cases ia <;> cases ob <;> simp [moduleWasmFile] at h
  | os oa =>
    cases b with
    | driver => cases oa <;> simp [moduleWasmFile] at h
    | be ib => cases oa <;> cases ib <;> simp [moduleWasmFile] at h
    | os ob => cases oa <;> cases ob <;> first | rfl | simp [moduleWasmFile] at h

/-- Theorem 2: `libzed_be_*.wasm` and `libzed_os_*.wasm` filenames are strictly disjoint
    from each other and from `zedc-cross.wasm`. -/
theorem be_os_driver_wasm_names_disjoint (isa : IsaBackend) (layer : OsLayer) :
    moduleWasmFile (.be isa) ≠ moduleWasmFile (.os layer) ∧
    moduleWasmFile (.be isa) ≠ moduleWasmFile .driver ∧
    moduleWasmFile (.os layer) ≠ moduleWasmFile .driver := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hEq := moduleWasmFile_injective h
    cases hEq
  · intro h
    have hEq := moduleWasmFile_injective h
    cases hEq
  · intro h
    have hEq := moduleWasmFile_injective h
    cases hEq

/-! ## Section 2: ZABI v1 Manifest Verification & Capability Bitmasks -/

/-- ZABI v1 OS-layer binding policy declared in a module manifest. -/
inductive OsPolicy where
  | bareNone        -- 0: bare-metal / hardware (no OS layer)
  | hostedRequired  -- 1: hosted ISA backend (requires compatible OS layer)
  | wasmOptional    -- 2: wasm ISA backend (optional WASI layer)
  | osIntrinsic     -- 3: OS intrinsic layer (`libzed_os_*.wasm`)
  | driverHost      -- host orchestrator (`zedc-cross.wasm`)
  deriving DecidableEq, Repr

/-- ZABI v1 module manifest exported via `__zed_zabi_v1_manifest`. -/
structure ZabiManifest where
  abiMajor          : Nat
  kind              : ModuleKind
  osPolicy          : OsPolicy
  pairMask          : BitVec 16
  capMask           : BitVec 16
  allowedCapBound   : BitVec 16
  exportsOnlyZabiV1 : Bool
  deriving DecidableEq, Repr

/-- Role-consistency check between `ModuleKind` and `OsPolicy`. -/
def policyMatchesKind (k : ModuleKind) (p : OsPolicy) : Bool :=
  match k, p with
  | .hostDriver, .driverHost     => true
  | .isaBackend, .bareNone       => true
  | .isaBackend, .hostedRequired => true
  | .isaBackend, .wasmOptional   => true
  | .osLayer,    .osIntrinsic    => true
  | _,           _               => false

/-- Executable fail-closed ZABI v1 manifest verifier:
    checks ABI major version (`1`), strict 3-symbol export surface,
    role-consistent OS policy, and capability ceiling (`capMask ⊆ allowedCapBound`). -/
def manifestVerified (m : ZabiManifest) : Bool :=
  (m.abiMajor == ZABI_V1_MAJOR) &&
  m.exportsOnlyZabiV1 &&
  policyMatchesKind m.kind m.osPolicy &&
  ((m.capMask &&& ~~~m.allowedCapBound) == 0#16)

/-- Capability ceiling bitmask permitted for ISA backend plugins (`0x0FFF`). -/
abbrev BE_CAP_CEILING : BitVec 16 := 4095#16

/-- Capability ceiling bitmask permitted for OS intrinsic plugins (`0x01FF`). -/
abbrev OS_CAP_CEILING : BitVec 16 := 511#16

/-- Capability ceiling bitmask permitted for the `zedc-cross.wasm` driver (`0xFFFF`). -/
abbrev DRIVER_CAP_CEILING : BitVec 16 := 65535#16

/-- Canonical ZABI v1 manifest table matching ZedPL v0.9.1 `PLUGIN_SPECS`
    (`scripts/build_backend_dynlibs.sh`). -/
def canonicalManifest : BundleModuleId → ZabiManifest
  | .driver =>
      { abiMajor := 1, kind := .hostDriver, osPolicy := .driverHost,
        pairMask := 65535#16, capMask := 65535#16,
        allowedCapBound := DRIVER_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .x64 =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .hostedRequired,
        pairMask := 14#16, capMask := 63#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .arm64 =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .hostedRequired,
        pairMask := 14#16, capMask := 2047#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .riscv64 =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .hostedRequired,
        pairMask := 34#16, capMask := 127#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .wasm =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .wasmOptional,
        pairMask := 48#16, capMask := 511#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .kintex7 =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .bareNone,
        pairMask := 32#16, capMask := 511#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .ptx =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .bareNone,
        pairMask := 32#16, capMask := 63#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .spirv =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .bareNone,
        pairMask := 32#16, capMask := 511#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .be .mcu =>
      { abiMajor := 1, kind := .isaBackend, osPolicy := .bareNone,
        pairMask := 32#16, capMask := 4095#16,
        allowedCapBound := BE_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .os .linux =>
      { abiMajor := 1, kind := .osLayer, osPolicy := .osIntrinsic,
        pairMask := 14#16, capMask := 255#16,
        allowedCapBound := OS_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .os .macos =>
      { abiMajor := 1, kind := .osLayer, osPolicy := .osIntrinsic,
        pairMask := 6#16, capMask := 511#16,
        allowedCapBound := OS_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .os .windows =>
      { abiMajor := 1, kind := .osLayer, osPolicy := .osIntrinsic,
        pairMask := 6#16, capMask := 127#16,
        allowedCapBound := OS_CAP_CEILING, exportsOnlyZabiV1 := true }
  | .os .wasi =>
      { abiMajor := 1, kind := .osLayer, osPolicy := .osIntrinsic,
        pairMask := 16#16, capMask := 15#16,
        allowedCapBound := OS_CAP_CEILING, exportsOnlyZabiV1 := true }

/-- Theorem 3: Every canonical module (`zedc-cross.wasm`, all 8 `libzed_be_*.wasm`,
    and all 4 `libzed_os_*.wasm`) passes `manifestVerified`. -/
theorem canonical_manifests_all_verified (mid : BundleModuleId) :
    manifestVerified (canonicalManifest mid) = true := by
  cases mid with
  | driver => decide
  | be isa => cases isa <;> decide
  | os layer => cases layer <;> decide

/-! ## Section 3: Capability Mask Authorization & Privilege Ceiling Theorems -/

/-- Dispatch-time capability gate: requires a verified manifest and that every bit
    requested in `req` is granted in `m.capMask`. -/
def capAuthorized (m : ZabiManifest) (req : BitVec 16) : Bool :=
  manifestVerified m && ((req &&& ~~~m.capMask) == 0#16)

/-- Bitwise transitivity of mask inclusion on 16-bit capability bitvectors:
    if `a ⊆ b` and `b ⊆ c`, then `a ⊆ c`. -/
theorem bitvec16_mask_subset_trans {a b c : BitVec 16}
    (hab : (a &&& ~~~b) = 0#16)
    (hbc : (b &&& ~~~c) = 0#16) :
    (a &&& ~~~c) = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) hab
  have h2 := congrArg (fun v => v.getLsbD i) hbc
  simp [hi] at h1 h2 ⊢
  cases ha : a[i] <;> cases hb : b[i] <;> cases hc : c[i] <;> simp_all

/-- Theorem 4 (Transitive Capability Ceiling): Any capability request authorized by
    `capAuthorized` is contained in both the module's declared `capMask` and its
    role-enforced `allowedCapBound`. -/
theorem capAuthorized_implies_declared_and_ceiling {m : ZabiManifest} {req : BitVec 16}
    (hAuth : capAuthorized m req = true) :
    (req &&& ~~~m.capMask) = 0#16 ∧ (req &&& ~~~m.allowedCapBound) = 0#16 := by
  unfold capAuthorized at hAuth
  rw [Bool.and_eq_true] at hAuth
  obtain ⟨hVer, hReq⟩ := hAuth
  have hReqEq : (req &&& ~~~m.capMask) = 0#16 := beq_iff_eq.mp hReq
  unfold manifestVerified at hVer
  simp only [Bool.and_eq_true, beq_iff_eq] at hVer
  obtain ⟨⟨⟨_, _⟩, _⟩, hBoundEq⟩ := hVer
  exact ⟨hReqEq, bitvec16_mask_subset_trans hReqEq hBoundEq⟩

/-- Theorem 5 (Fail-Closed Verification): An unverified manifest cannot authorize
    any capability request whatsoever. -/
theorem capAuthorized_false_of_unverified {m : ZabiManifest} (hUnv : manifestVerified m = false)
    (req : BitVec 16) : capAuthorized m req = false := by
  simp [capAuthorized, hUnv]

/-- Theorem 6 (Privilege Escalation Denial): If a request sets any capability bit `i < 16`
    that is absent from `m.capMask`, `capAuthorized` strictly rejects it. -/
theorem capAuthorized_denies_escalated_bit {m : ZabiManifest} {req : BitVec 16} {i : Nat}
    (hi : i < 16) (hReqBit : req.getLsbD i = true) (hCapClear : m.capMask.getLsbD i = false) :
    capAuthorized m req = false := by
  cases h : capAuthorized m req with
  | false => rfl
  | true =>
    have ⟨hSub, _⟩ := capAuthorized_implies_declared_and_ceiling h
    have hBit := congrArg (fun v => v.getLsbD i) hSub
    simp [hi] at hReqBit hCapClear hBit
    simp [hReqBit, hCapClear] at hBit

/-- Attenuate a manifest's capability mask by intersecting it with a restriction mask `r`. -/
def attenuateManifest (m : ZabiManifest) (r : BitVec 16) : ZabiManifest :=
  { m with capMask := m.capMask &&& r }

/-- Theorem 7 (Monotonic Capability Attenuation): Attenuating a verified manifest's
    `capMask` by intersecting with any restriction mask `r` preserves verification and
    never grants any capability not already authorized before attenuation. -/
theorem capAuthorized_attenuate_monotone {m : ZabiManifest} {r req : BitVec 16}
    (hVer : manifestVerified m = true)
    (hAtt : capAuthorized (attenuateManifest m r) req = true) :
    capAuthorized m req = true := by
  unfold capAuthorized at hAtt ⊢
  rw [Bool.and_eq_true] at hAtt ⊢
  obtain ⟨_, hReqAtt⟩ := hAtt
  have hReqAttEq : (req &&& ~~~(m.capMask &&& r)) = 0#16 := beq_iff_eq.mp hReqAtt
  have hSubAtt : ((m.capMask &&& r) &&& ~~~m.capMask) = 0#16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    cases m.capMask[i] <;> simp
  have hReqOrig : (req &&& ~~~m.capMask) = 0#16 :=
    bitvec16_mask_subset_trans hReqAttEq hSubAtt
  exact ⟨hVer, beq_iff_eq.mpr hReqOrig⟩

/-- Attenuating a verified manifest preserves `manifestVerified`. -/
theorem manifestVerified_attenuate {m : ZabiManifest} (r : BitVec 16)
    (hVer : manifestVerified m = true) :
    manifestVerified (attenuateManifest m r) = true := by
  unfold manifestVerified at hVer ⊢
  unfold attenuateManifest
  simp only [Bool.and_eq_true, beq_iff_eq] at hVer ⊢
  obtain ⟨⟨⟨hAbi, hExp⟩, hPol⟩, hBound⟩ := hVer
  refine ⟨⟨⟨hAbi, hExp⟩, hPol⟩, ?_⟩
  have hSubAtt : ((m.capMask &&& r) &&& ~~~m.capMask) = 0#16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    cases m.capMask[i] <;> simp
  exact bitvec16_mask_subset_trans hSubAtt hBound

/-! ## Section 4: Disjoint Wasm32 Linear-Memory Sandboxes -/

/-- A module's dedicated Wasm32 linear-memory region in the host virtual address space. -/
structure LinearMemSlot where
  memId     : Nat
  basePage  : Nat
  pageCount : Nat
  maxPages  : Nat
  deriving DecidableEq, Repr

/-- Active linear-memory base byte address. -/
def LinearMemSlot.byteBase (s : LinearMemSlot) : Nat :=
  s.basePage * WASM32_PAGE_SIZE

/-- Active linear-memory byte length (`pageCount * 65536`). -/
def LinearMemSlot.byteLen (s : LinearMemSlot) : Nat :=
  s.pageCount * WASM32_PAGE_SIZE

/-- Active linear-memory exclusive end byte address (`(basePage + pageCount) * 65536`). -/
def LinearMemSlot.byteEnd (s : LinearMemSlot) : Nat :=
  (s.basePage + s.pageCount) * WASM32_PAGE_SIZE

/-- Reserved linear-memory exclusive ceiling byte address (`(basePage + maxPages) * 65536`). -/
def LinearMemSlot.byteCapEnd (s : LinearMemSlot) : Nat :=
  (s.basePage + s.maxPages) * WASM32_PAGE_SIZE

/-- Well-formedness invariant for a Wasm32 linear-memory slot. -/
def SlotValid (s : LinearMemSlot) : Prop :=
  0 < s.maxPages ∧ s.pageCount ≤ s.maxPages ∧ s.basePage + s.maxPages ≤ WASM32_MAX_PAGES

/-- Two linear-memory slots are strictly disjoint iff they have distinct `memId`s and
    non-overlapping reserved page intervals `[basePage, basePage + maxPages)`. -/
def slotsDisjoint (a b : LinearMemSlot) : Prop :=
  a.memId ≠ b.memId ∧
  (a.basePage + a.maxPages ≤ b.basePage ∨ b.basePage + b.maxPages ≤ a.basePage)

/-- Symmetry of `slotsDisjoint`. -/
theorem slotsDisjoint_symm {a b : LinearMemSlot} (h : slotsDisjoint a b) :
    slotsDisjoint b a := by
  obtain ⟨hId, hOrd⟩ := h
  refine ⟨Ne.symm hId, ?_⟩
  cases hOrd with
  | inl hle => exact Or.inr hle
  | inr hle => exact Or.inl hle

/-- Theorem 8 (Byte-Range Disjointness): If two valid slots `a` and `b` are page-disjoint,
    no global byte address `addr` can lie inside both `a`'s active linear memory
    `[a.byteBase, a.byteEnd)` and `b`'s active linear memory `[b.byteBase, b.byteEnd)`. -/
theorem slotsDisjoint_byte_ranges_disjoint {a b : LinearMemSlot}
    (ha : SlotValid a) (hb : SlotValid b) (hDisj : slotsDisjoint a b)
    (addr : Nat)
    (hInA : a.byteBase ≤ addr ∧ addr < a.byteEnd)
    (hInB : b.byteBase ≤ addr ∧ addr < b.byteEnd) : False := by
  obtain ⟨_, haLe, _⟩ := ha
  obtain ⟨_, hbLe, _⟩ := hb
  obtain ⟨_, hOrd⟩ := hDisj
  unfold LinearMemSlot.byteBase LinearMemSlot.byteEnd at hInA hInB
  cases hOrd with
  | inl hAB =>
    have h1 : (a.basePage + a.pageCount) * WASM32_PAGE_SIZE ≤ b.basePage * WASM32_PAGE_SIZE :=
      Nat.mul_le_mul_right WASM32_PAGE_SIZE (Nat.le_trans (Nat.add_le_add_left haLe a.basePage) hAB)
    omega
  | inr hBA =>
    have h2 : (b.basePage + b.pageCount) * WASM32_PAGE_SIZE ≤ a.basePage * WASM32_PAGE_SIZE :=
      Nat.mul_le_mul_right WASM32_PAGE_SIZE (Nat.le_trans (Nat.add_le_add_left hbLe b.basePage) hBA)
    omega

/-- Bounded `memory.grow` operation on a module's linear-memory slot. -/
def growSlot (s : LinearMemSlot) (delta : Nat) : Option LinearMemSlot :=
  if s.pageCount + delta ≤ s.maxPages then
    some { s with pageCount := s.pageCount + delta }
  else
    none

/-- Theorem 9 (`memory.grow` Isolation Preservation): Growing a valid slot `a` within its
    reserved `maxPages` cap preserves `SlotValid` and preserves `slotsDisjoint` with every
    other slot `b`. -/
theorem growSlot_preserves_valid_and_disjoint {a b a' : LinearMemSlot} {delta : Nat}
    (ha : SlotValid a) (hDisj : slotsDisjoint a b)
    (hGrow : growSlot a delta = some a') :
    SlotValid a' ∧ slotsDisjoint a' b := by
  unfold growSlot at hGrow
  split at hGrow
  · rename_i hLe
    injection hGrow with hEq
    subst hEq
    obtain ⟨hPos, _, hMax⟩ := ha
    exact ⟨⟨hPos, hLe, hMax⟩, hDisj⟩
  · cases hGrow

/-! ## Section 5: Multi-Module `zedc-cross.wasm` Runtime State & Non-Interference -/

/-- A live WebAssembly module instance inside `zedc-cross.wasm` with its own
    verified ZABI v1 manifest, linear-memory slot, and private byte memory. -/
structure ModuleInstance where
  id       : BundleModuleId
  manifest : ZabiManifest
  slot     : LinearMemSlot
  mem      : Nat → UInt8

/-- Pure `Init` pairwise relation on lists (zero Mathlib dependency). -/
inductive ListPairwise {α : Type} (R : α → α → Prop) : List α → Prop where
  | nil : ListPairwise R []
  | cons {x : α} {xs : List α} :
      (∀ y ∈ xs, R x y) → ListPairwise R xs → ListPairwise R (x :: xs)

/-- Two distinct module instances are isolated iff they have distinct module IDs
    and disjoint linear-memory slots. -/
def instancesIsolated (a b : ModuleInstance) : Prop :=
  a.id ≠ b.id ∧ slotsDisjoint a.slot b.slot

/-- Multi-module runtime state of a `zedc-cross.wasm` invocation. -/
structure CrossBundleState where
  instances : List ModuleInstance

/-- Global isolation invariant for a `zedc-cross.wasm` runtime state:
    every loaded module has a verified ZABI v1 manifest and valid linear-memory slot,
    and every pair of loaded modules has distinct IDs and disjoint linear-memory slots. -/
def BundleIsolated (st : CrossBundleState) : Prop :=
  (∀ inst ∈ st.instances, manifestVerified inst.manifest = true ∧ SlotValid inst.slot) ∧
  ListPairwise instancesIsolated st.instances

/-- Lookup a module instance by `BundleModuleId`. -/
def findInstance : List ModuleInstance → BundleModuleId → Option ModuleInstance
  | [], _ => none
  | inst :: rest, target =>
      if inst.id == target then some inst else findInstance rest target

/-- Read a byte from a module's private linear memory if in bounds. -/
def readModuleByte (st : CrossBundleState) (mid : BundleModuleId) (off : Nat) : Option UInt8 :=
  match findInstance st.instances mid with
  | none => none
  | some inst =>
      if off < inst.slot.byteLen then some (inst.mem off) else none

/-- Helper: update the byte memory of the unique matching module instance in a list. -/
def updateInstanceMem (target : BundleModuleId) (reqCap : BitVec 16) (off : Nat) (val : UInt8) :
    List ModuleInstance → Option (List ModuleInstance)
  | [] => none
  | inst :: rest =>
      if inst.id == target then
        if capAuthorized inst.manifest reqCap && decide (off < inst.slot.byteLen) then
          let inst' : ModuleInstance :=
            { inst with mem := fun k => if k == off then val else inst.mem k }
          some (inst' :: rest)
        else
          none
      else
        match updateInstanceMem target reqCap off val rest with
        | none => none
        | some rest' => some (inst :: rest')

/-- Operational store step on `CrossBundleState`: writes `val` at offset `off` inside
    `target`'s private linear memory iff `target` is loaded, `capAuthorized` holds for
    `reqCap`, and `off < target.slot.byteLen`. -/
def storeByteInModule (st : CrossBundleState) (target : BundleModuleId)
    (reqCap : BitVec 16) (off : Nat) (val : UInt8) : Option CrossBundleState :=
  match updateInstanceMem target reqCap off val st.instances with
  | none => none
  | some insts' => some { instances := insts' }

/-- Membership in `updateInstanceMem` output either came from an unchanged instance or
    is the updated instance with identical `id`, `manifest`, and `slot`. -/
theorem mem_updateInstanceMem {target : BundleModuleId} {reqCap : BitVec 16}
    {off : Nat} {val : UInt8} :
    ∀ {xs xs' : List ModuleInstance},
      updateInstanceMem target reqCap off val xs = some xs' →
      ∀ y ∈ xs', ∃ x ∈ xs, y.id = x.id ∧ y.manifest = x.manifest ∧ y.slot = x.slot := by
  intro xs
  induction xs with
  | nil =>
    intro xs' h
    simp [updateInstanceMem] at h
  | cons inst rest ih =>
    intro xs' h y hy
    unfold updateInstanceMem at h
    split at h
    · split at h
      · injection h with hEq
        subst hEq
        cases hy with
        | head => exact ⟨inst, List.Mem.head rest, rfl, rfl, rfl⟩
        | tail _ hyRest => exact ⟨y, List.Mem.tail inst hyRest, rfl, rfl, rfl⟩
      · cases h
    · cases hRec : updateInstanceMem target reqCap off val rest with
      | none => simp [hRec] at h
      | some rest' =>
        simp [hRec] at h
        subst h
        cases hy with
        | head => exact ⟨inst, List.Mem.head rest, rfl, rfl, rfl⟩
        | tail _ hyRest =>
          obtain ⟨x, hx, hId, hMan, hSlot⟩ := ih hRec y hyRest
          exact ⟨x, List.Mem.tail inst hx, hId, hMan, hSlot⟩

/-- `updateInstanceMem` preserves `ListPairwise instancesIsolated`. -/
theorem updateInstanceMem_preserves_pairwise {target : BundleModuleId} {reqCap : BitVec 16}
    {off : Nat} {val : UInt8} :
    ∀ {xs xs' : List ModuleInstance},
      ListPairwise instancesIsolated xs →
      updateInstanceMem target reqCap off val xs = some xs' →
      ListPairwise instancesIsolated xs' := by
  intro xs
  induction xs with
  | nil =>
    intro xs' _ h
    simp [updateInstanceMem] at h
  | cons inst rest ih =>
    intro xs' hPw h
    cases hPw with
    | cons hHead hTail =>
      unfold updateInstanceMem at h
      split at h
      · split at h
        · injection h with hEq
          subst hEq
          exact ListPairwise.cons (fun y hy => hHead y hy) hTail
        · cases h
      · cases hRec : updateInstanceMem target reqCap off val rest with
        | none => simp [hRec] at h
        | some rest' =>
          simp [hRec] at h
          subst h
          refine ListPairwise.cons ?_ (ih hTail hRec)
          intro y hy
          obtain ⟨x, hx, hId, _, hSlot⟩ := mem_updateInstanceMem hRec y hy
          have hIso := hHead x hx
          unfold instancesIsolated at hIso ⊢
          rw [hId, hSlot]
          exact hIso

/-- Theorem 10 (Runtime Isolation Preservation): Every successful `storeByteInModule`
    transition preserves the global `BundleIsolated` invariant. -/
theorem storeByteInModule_preserves_isolation {st st' : CrossBundleState}
    {target : BundleModuleId} {reqCap : BitVec 16} {off : Nat} {val : UInt8}
    (hIso : BundleIsolated st)
    (hStep : storeByteInModule st target reqCap off val = some st') :
    BundleIsolated st' := by
  obtain ⟨hAll, hPw⟩ := hIso
  unfold storeByteInModule at hStep
  cases hUpd : updateInstanceMem target reqCap off val st.instances with
  | none => simp [hUpd] at hStep
  | some insts' =>
    simp [hUpd] at hStep
    subst hStep
    refine ⟨?_, updateInstanceMem_preserves_pairwise hPw hUpd⟩
    intro y hy
    obtain ⟨x, hx, _, hMan, hSlot⟩ := mem_updateInstanceMem hUpd y hy
    rw [hMan, hSlot]
    exact hAll x hx

/-- Lookup of any module `other ≠ target` is completely unaffected by `updateInstanceMem`. -/
theorem findInstance_updateInstanceMem_other {target other : BundleModuleId}
    {reqCap : BitVec 16} {off : Nat} {val : UInt8}
    (hNe : other ≠ target) :
    ∀ {xs xs' : List ModuleInstance},
      updateInstanceMem target reqCap off val xs = some xs' →
      findInstance xs' other = findInstance xs other := by
  intro xs
  induction xs with
  | nil =>
    intro xs' h
    simp [updateInstanceMem] at h
  | cons inst rest ih =>
    intro xs' h
    unfold updateInstanceMem at h
    split at h
    · rename_i hEqT
      have hInstT : inst.id = target := beq_iff_eq.mp hEqT
      have hNotO : (inst.id == other) = false := by
        rw [hInstT]
        exact beq_false_of_ne (Ne.symm hNe)
      split at h
      · injection h with hEq
        subst hEq
        simp [findInstance, hNotO]
      · cases h
    · cases hRec : updateInstanceMem target reqCap off val rest with
      | none => simp [hRec] at h
      | some rest' =>
        simp [hRec] at h
        subst h
        unfold findInstance
        split
        · rfl
        · exact ih hRec

/-- Theorem 11 (Cross-Module Linear-Memory Non-Interference): Writing to module `target`
    leaves every byte in every other module `other ≠ target` bit-for-bit unchanged. -/
theorem storeByteInModule_noninterference {st st' : CrossBundleState}
    {target other : BundleModuleId} {reqCap : BitVec 16} {off readOff : Nat} {val : UInt8}
    (hNe : other ≠ target)
    (hStep : storeByteInModule st target reqCap off val = some st') :
    readModuleByte st' other readOff = readModuleByte st other readOff := by
  unfold storeByteInModule at hStep
  cases hUpd : updateInstanceMem target reqCap off val st.instances with
  | none => simp [hUpd] at hStep
  | some insts' =>
    simp [hUpd] at hStep
    subst hStep
    unfold readModuleByte
    rw [findInstance_updateInstanceMem_other hNe hUpd]

/-- Helper: if `findInstance xs target = some inst` and `xs` has unique IDs, then
    `updateInstanceMem` inspects that exact `inst` and fails if authorization or bounds fail. -/
theorem updateInstanceMem_none_of_guard_false {target : BundleModuleId}
    {reqCap : BitVec 16} {off : Nat} {val : UInt8} {inst : ModuleInstance} :
    ∀ {xs : List ModuleInstance},
      findInstance xs target = some inst →
      (capAuthorized inst.manifest reqCap = false ∨ ¬(off < inst.slot.byteLen)) →
      updateInstanceMem target reqCap off val xs = none := by
  intro xs
  induction xs with
  | nil =>
    intro hFind _
    simp [findInstance] at hFind
  | cons hd tl ih =>
    intro hFind hFail
    unfold findInstance at hFind
    unfold updateInstanceMem
    split at hFind
    · rename_i hEq
      injection hFind with hHd
      subst hHd
      simp only [hEq, ↓reduceIte]
      cases hFail with
      | inl hCap => simp [hCap]
      | inr hOob => simp [hOob]
    · rename_i hNe
      simp [hNe, ih hFind hFail]

/-- Theorem 12 (Fail-Closed OOB and Unauthorized Trapping): `storeByteInModule` returns
    `none` whenever the target module's capability check fails OR the byte offset is
    out of bounds (`off ≥ inst.slot.byteLen`). -/
theorem storeByteInModule_fails_closed {st : CrossBundleState}
    {target : BundleModuleId} {inst : ModuleInstance}
    {reqCap : BitVec 16} {off : Nat} {val : UInt8}
    (hFind : findInstance st.instances target = some inst)
    (hFail : capAuthorized inst.manifest reqCap = false ∨ ¬(off < inst.slot.byteLen)) :
    storeByteInModule st target reqCap off val = none := by
  unfold storeByteInModule
  rw [updateInstanceMem_none_of_guard_false hFind hFail]

/-! ## Section 6: Canonical `zedc-cross.wasm` Bundle Instantiation -/

/-- Dedicated linear-memory slot for `zedc-cross.wasm` driver: pages `[0, 256)`. -/
def driverSlot : LinearMemSlot :=
  { memId := 0, basePage := 0, pageCount := 16, maxPages := 256 }

/-- Dedicated linear-memory slot for `libzed_be_<isa>.wasm`: pages `[256, 512)`. -/
def beSlot : LinearMemSlot :=
  { memId := 1, basePage := 256, pageCount := 16, maxPages := 256 }

/-- Dedicated linear-memory slot for `libzed_os_<os>.wasm`: pages `[512, 768)`. -/
def osSlot : LinearMemSlot :=
  { memId := 2, basePage := 512, pageCount := 16, maxPages := 256 }

/-- Zero-initialized private linear memory. -/
def zeroMem : Nat → UInt8 := fun _ => 0

/-- Instantiate a canonical `zedc-cross.wasm` bundle for any ISA backend and optional OS layer. -/
def buildCrossBundle (isa : IsaBackend) (osOpt : Option OsLayer) : CrossBundleState :=
  let driverInst : ModuleInstance :=
    { id := .driver, manifest := canonicalManifest .driver, slot := driverSlot, mem := zeroMem }
  let beInst : ModuleInstance :=
    { id := .be isa, manifest := canonicalManifest (.be isa), slot := beSlot, mem := zeroMem }
  match osOpt with
  | none =>
      { instances := [driverInst, beInst] }
  | some layer =>
      let osInst : ModuleInstance :=
        { id := .os layer, manifest := canonicalManifest (.os layer), slot := osSlot, mem := zeroMem }
      { instances := [driverInst, beInst, osInst] }

/-- Theorem 13 (Universal Canonical Bundle Isolation): For EVERY `isa : IsaBackend` and
    EVERY `osOpt : Option OsLayer`, `buildCrossBundle isa osOpt` satisfies `BundleIsolated`. -/
theorem canonical_cross_bundle_isolated (isa : IsaBackend) (osOpt : Option OsLayer) :
    BundleIsolated (buildCrossBundle isa osOpt) := by
  have hDriverSlot : SlotValid driverSlot := by unfold SlotValid driverSlot; simp [WASM32_MAX_PAGES]
  have hBeSlot : SlotValid beSlot := by unfold SlotValid beSlot; simp [WASM32_MAX_PAGES]
  have hOsSlot : SlotValid osSlot := by unfold SlotValid osSlot; simp [WASM32_MAX_PAGES]
  have hDisjDB : slotsDisjoint driverSlot beSlot := by unfold slotsDisjoint driverSlot beSlot; simp
  have hDisjDO : slotsDisjoint driverSlot osSlot := by unfold slotsDisjoint driverSlot osSlot; simp
  have hDisjBO : slotsDisjoint beSlot osSlot := by unfold slotsDisjoint beSlot osSlot; simp
  cases osOpt with
  | none =>
    refine ⟨?_, ?_⟩
    · intro inst hMem
      simp [buildCrossBundle] at hMem
      rcases hMem with rfl | rfl
      · exact ⟨canonical_manifests_all_verified .driver, hDriverSlot⟩
      · exact ⟨canonical_manifests_all_verified (.be isa), hBeSlot⟩
    · refine ListPairwise.cons ?_ (ListPairwise.cons ?_ ListPairwise.nil)
      · intro y hy
        simp at hy
        subst hy
        exact ⟨(by intro h; cases h), hDisjDB⟩
      · intro y hy
        cases hy
  | some layer =>
    refine ⟨?_, ?_⟩
    · intro inst hMem
      simp [buildCrossBundle] at hMem
      rcases hMem with rfl | rfl | rfl
      · exact ⟨canonical_manifests_all_verified .driver, hDriverSlot⟩
      · exact ⟨canonical_manifests_all_verified (.be isa), hBeSlot⟩
      · exact ⟨canonical_manifests_all_verified (.os layer), hOsSlot⟩
    · refine ListPairwise.cons ?_ (ListPairwise.cons ?_ (ListPairwise.cons ?_ ListPairwise.nil))
      · intro y hy
        simp at hy
        rcases hy with rfl | rfl
        · exact ⟨(by intro h; cases h), hDisjDB⟩
        · exact ⟨(by intro h; cases h), hDisjDO⟩
      · intro y hy
        simp at hy
        subst hy
        exact ⟨(by intro h; cases h), hDisjBO⟩
      · intro y hy
        cases hy

/-! ## Section 7: Fail-Closed Negative-Control Counterexamples (`CE1`–`CE4`) -/

/-- Theorem 14 (`CE1` — Wrong ZABI Major Version Rejected): A plugin declaring `abiMajor = 2`
    fails `manifestVerified` and cannot authorize even the empty capability mask `0#16`. -/
theorem ce1_wrong_abi_version_rejected :
    let bad := { canonicalManifest (.be .x64) with abiMajor := 2 }
    manifestVerified bad = false ∧ capAuthorized bad 0#16 = false := by
  decide

/-- Theorem 15 (`CE2` — Capability Escalation Rejected): `libzed_os_wasi.wasm` has
    `capMask = 15#16` (bits `0..3`); requesting bit 4 (`16#16`) is strictly denied. -/
theorem ce2_wasi_capability_escalation_rejected :
    capAuthorized (canonicalManifest (.os .wasi)) 16#16 = false := by
  decide

/-- Theorem 16 (`CE3` — Overlapping Linear-Memory Slots Rejected): Two modules assigned
    overlapping page windows `[0, 256)` and `[128, 384)` violate `slotsDisjoint` and
    cannot form a `BundleIsolated` state. -/
theorem ce3_overlapping_slots_not_isolated :
    let overlapSlot : LinearMemSlot := { memId := 1, basePage := 128, pageCount := 16, maxPages := 256 }
    let badBundle : CrossBundleState :=
      { instances :=
          [ { id := .driver, manifest := canonicalManifest .driver, slot := driverSlot, mem := zeroMem },
            { id := .be .x64, manifest := canonicalManifest (.be .x64), slot := overlapSlot, mem := zeroMem } ] }
    ¬ BundleIsolated badBundle := by
  intro overlapSlot badBundle hIso
  obtain ⟨_, hPw⟩ := hIso
  cases hPw with
  | cons hHead _ =>
    have hPair := hHead _ (List.Mem.head [])
    obtain ⟨_, _, hOrd⟩ := hPair
    simp [driverSlot, overlapSlot] at hOrd

/-- Theorem 17 (`CE4` — Excess Non-ZABI Export Surface Rejected): A module with
    `exportsOnlyZabiV1 = false` fails `manifestVerified` and cannot authorize dispatch. -/
theorem ce4_excess_exports_rejected :
    let leaky := { canonicalManifest (.os .linux) with exportsOnlyZabiV1 := false }
    manifestVerified leaky = false ∧ capAuthorized leaky 1#16 = false := by
  decide

end ZedVerify.WasmBundleCrossSound
